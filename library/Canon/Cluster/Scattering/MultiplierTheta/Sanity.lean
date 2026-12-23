import Canon.Cluster.Scattering.ClusterDiagram.Sanity
import Canon.Cluster.Scattering.MultiplierTheta
import Canon.Cluster.Scattering.Theta.Sanity
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines

/-!
# Tests for theta functions with multipliers

For `d = 1` the broken lines and theta functions are those of `Canon.Cluster.Scattering.Theta`.
Broken lines keep their exponents in `M°`.  Only finitely many of them share a final exponent, so
that no coefficient takes the default value of an infinite sum.  In type `B₂` the line `x₁ = 0`
alone gives the theta function `z ^ (-2, 0) + z ^ (-2, 2)` for the exponent `(-2, 0)` of `M°`,
while for `d = 1` it would be its square: the multiplier halves the power of the wall function.  On
the normals `(0, 1)` and `(1, 1)` the generator in `N°` is twice the normal, on `(1, 2)` it is the
normal, and the powers follow it.
-/

namespace Cluster.MultiplierThetaSanity

open Matrix Cluster.WallSanity Cluster.DiagramSanity Cluster.ConsistentSanity
  Cluster.ClassicalConsistentSanity Cluster.BrokenLineSanity Cluster.ClusterDiagramSanity

section One

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {m₀ : ι → ℤ} {Q : ι → ℝ}

omit [DecidableEq ι] in
/-- For `d = 1` the bending rule is that of `Cluster.BrokenLine`. -/
theorem isMultiplierBend_one_iff (x : ι → ℝ) (c : k) (m : ι → ℤ) (c' : k) (m' : ι → ℤ) :
    𝔇.IsMultiplierBend 1 x c m c' m' ↔ 𝔇.IsBend 1 x c m c' m' := by
  have key : ∀ (n : ex →₀ ℕ) (j : ℕ), PowerSeries.coeff j
      (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)),
        W.series ^ (dualNormalPairing 1 n m).natAbs) = 𝔇.bendCoeff 1 x n m j := by
    intro n j
    rw [(multipliers_one (B := B)).2.2 n m, ScatteringDiagram.bendCoeff, one_zpow, Units.val_one,
      one_mul]
    simp only [wallFactor_one_units]
  unfold ScatteringDiagram.IsMultiplierBend ScatteringDiagram.IsBend
  simp only [key]

/-- Link. For `d = 1` a broken line is a broken line in the sense of `Cluster.BrokenLine`, with
the same bends. -/
def equivBrokenLine : MultiplierBrokenLine 𝔇 1 m₀ Q ≃ BrokenLine 𝔇 m₀ Q where
  toFun γ :=
    { bends := γ.bends
      initial_ne_zero := γ.initial_ne_zero
      endpoint_notMem := γ.endpoint_notMem
      times_increasing := γ.times_increasing
      times_neg := γ.times_neg
      bend_rule := γ.bend_rule.imp fun _ _ h => ⟨h.1, (isMultiplierBend_one_iff _ _ _ _ _).1 h.2⟩
      avoids_singularLocus := γ.avoids_singularLocus }
  invFun γ :=
    { bends := γ.bends
      initial_ne_zero := γ.initial_ne_zero
      initial_mem := (multipliers_one (B := B)).2.1 m₀
      hasMultipliers := (multipliers_one (B := B)).1
      endpoint_notMem := γ.endpoint_notMem
      times_increasing := γ.times_increasing
      times_neg := γ.times_neg
      bend_rule := γ.bend_rule.imp fun _ _ h => ⟨h.1, (isMultiplierBend_one_iff _ _ _ _ _).2 h.2⟩
      avoids_singularLocus := γ.avoids_singularLocus }
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq ι] in
/-- The equivalence keeps the final monomials. -/
theorem equivBrokenLine_final (γ : MultiplierBrokenLine 𝔇 1 m₀ Q) :
    (equivBrokenLine γ).finalExponent = γ.finalExponent ∧
      (equivBrokenLine γ).finalCoeff = γ.finalCoeff :=
  ⟨rfl, rfl⟩

omit [DecidableEq ι] in
/-- Link. For `d = 1` the theta function is `Cluster.ScatteringDiagram.theta`. -/
theorem multiplierTheta_one (𝔇 : ScatteringDiagram B k) (Q : ι → ℝ) (m₀ : ι → ℤ) :
    𝔇.multiplierTheta 1 Q m₀ = 𝔇.theta Q m₀ := by
  funext a
  unfold ScatteringDiagram.multiplierTheta ScatteringDiagram.theta
  by_cases hm : m₀ = 0
  · simp [hm]
  · rw [if_neg hm, if_neg hm]
    exact finsum_comp_equiv (equivBrokenLine (𝔇 := 𝔇))
      (f := fun γ : BrokenLine 𝔇 m₀ Q => if γ.finalExponent = a then γ.finalCoeff else 0)

/-- Value. In type `A₂` the theta function of `(0, -1)` at a point of the open first quadrant off
the diagonal is `z ^ (0, -1) + z ^ (-1, -1) + z ^ (-1, 0)`. -/
theorem a2_multiplierTheta {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) (hne : Q 0 ≠ Q 1)
    (a : Fin 2 → ℤ) :
    a2Diagram.multiplierTheta 1 Q ![0, -1] a =
      if a = ![0, -1] ∨ a = ![-1, -1] ∨ a = ![-1, 0] then 1 else 0 := by
  rw [multiplierTheta_one]
  exact ThetaSanity.a2_theta hQ0 hQ1 hne a

end One

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {m₀ : ι → ℤ} {Q : ι → ℝ}

omit [DecidableEq ι] in
/-- The theta function of `0` is `1`; at a point of a wall, for an exponent outside `M°`, or for a
matrix that is no form of fixed data with these multipliers, there is no broken line and every
coefficient of that of a non-zero exponent is `0`. -/
theorem multiplierTheta_defaults (a : ι → ℤ) :
    (𝔇.multiplierTheta d Q 0 a = if a = 0 then 1 else 0) ∧
      (m₀ ≠ 0 → Q ∈ 𝔇.support ∨ ¬ IsMultiplierExponent d m₀ ∨ ¬ HasMultipliers B d →
        𝔇.multiplierTheta d Q m₀ a = 0) := by
  refine ⟨if_pos rfl, fun hm h => ?_⟩
  have : IsEmpty (MultiplierBrokenLine 𝔇 d m₀ Q) :=
    ⟨fun γ => h.elim γ.endpoint_notMem fun h =>
      h.elim (fun h => h γ.initial_mem) fun h => h γ.hasMultipliers⟩
  rw [ScatteringDiagram.multiplierTheta, if_neg hm, finsum_of_isEmpty]

omit [DecidableEq ι] in
/-- There is no broken line for the exponent `0`. -/
theorem isEmpty_multiplierBrokenLine_zero : IsEmpty (MultiplierBrokenLine 𝔇 d 0 Q) :=
  ⟨fun γ => γ.initial_ne_zero rfl⟩

omit [DecidableEq ι] in
/-- From the last bend to the end point the line has the velocity minus its final exponent. -/
theorem brokenPath_last_segment (γ : MultiplierBrokenLine 𝔇 d m₀ Q) {b : ℝ × k × (ι → ℤ)}
    (hb : γ.bends.getLast? = some b) {t : ℝ} (ht : b.1 < t) :
    brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q t = Q - t • fun i => (b.2.2 i : ℝ) := by
  rw [BrokenLineSanity.brokenPath_of_forall_lt _ _ _ _ fun c hc => ?_]
  · simp [List.getLast?_map, hb]
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hb
  have hinc := γ.times_increasing
  rw [hl, List.pairwise_append] at hinc
  rw [hl, List.mem_append] at hc'
  rcases hc' with hc' | hc'
  · exact (hinc.2.2 c' hc' b List.mem_cons_self).trans ht
  · obtain rfl := List.mem_singleton.1 hc'
    exact ht

omit [DecidableEq ι] in
/-- A broken line comes from infinity: it leaves every bounded set. -/
theorem brokenPath_unbounded (γ : MultiplierBrokenLine 𝔇 d m₀ Q) (R : ℝ) :
    ∃ t ≤ 0, ∃ i, R < |brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q t i| := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 γ.initial_ne_zero
  set l := γ.bends.map fun b => (b.1, b.2.2)
  obtain ⟨T, hT, hTl⟩ : ∃ T ≤ (0 : ℝ), ∀ c ∈ l, T ≤ c.1 := by
    refine ⟨-(l.map fun c => |c.1|).sum,
      neg_nonpos.2 (List.sum_nonneg fun x hx => ?_), fun c hc => ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _
    · have h := List.single_le_sum (l := l.map fun c => |c.1|) (fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact abs_nonneg _) _ (List.mem_map_of_mem hc)
      linarith [neg_abs_le c.1]
  have hm : (1 : ℝ) ≤ |((m₀ i : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (show m₀ i ≠ 0 by simpa using hi)
  set c := brokenPath m₀ l Q T i
  have hs : (0 : ℝ) ≤ |R| + |c| + 1 := by positivity
  refine ⟨T - (|R| + |c| + 1), by linarith, i, ?_⟩
  rw [BrokenLineSanity.brokenPath_of_forall_le _ _ _
    (fun b hb => by linarith [hTl b hb]) hTl]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel]
  have h1 := abs_sub_abs_le_abs_sub ((|R| + |c| + 1) * (m₀ i : ℝ)) (-c)
  rw [abs_mul, abs_of_nonneg hs, abs_neg, sub_neg_eq_add,
    add_comm _ (brokenPath m₀ l Q T i)] at h1
  nlinarith [le_abs_self R, mul_le_mul_of_nonneg_left hm hs]

omit [DecidableEq ι] in
/-- A bend takes place on a wall non-trivial to its order, on whose normal the exponent has
non-zero height; the wall gives the normal of the bend. -/
theorem exists_wall_of_isMultiplierBend {x : ι → ℝ} {c c' : k} {m m' : ι → ℤ}
    (h : 𝔇.IsMultiplierBend d x c m c' m') :
    ∃ (W : Wall B k) (j : ℕ), W ∈ 𝔇.walls ∧ x ∈ W.support ∧ 0 < j ∧
      wallHeight W.normal m ≠ 0 ∧ m' = m + j • wallExponent B W.normal ∧
      c' = c * PowerSeries.coeff j
        (∏ᶠ (W' : Wall B k) (_ : W' ∈ 𝔇.walls ∧ x ∈ W'.support ∧
          W'.NontrivialAt (j * W.normal.degree)),
          W'.series ^ (dualNormalPairing d W.normal m).natAbs) := by
  obtain ⟨n, hn, j, hj, hm, hc, hc'⟩ := h
  by_cases hW : ∃ W : Wall B k, W ∈ 𝔇.walls ∧ x ∈ W.support
  · obtain ⟨W, hW, hx⟩ := hW
    obtain rfl := hn W hW hx
    refine ⟨W, j, hW, hx, hj, fun h0 => hc' ?_, hm, hc⟩
    have hp : dualNormalPairing d W.normal m = 0 := by simp [dualNormalPairing, h0]
    have h1 : (∏ᶠ (W' : Wall B k) (_ : W' ∈ 𝔇.walls ∧ x ∈ W'.support ∧
        W'.NontrivialAt (j * W.normal.degree)),
        W'.series ^ (dualNormalPairing d W.normal m).natAbs) = 1 := by
      classical
      refine finprod_eq_one_of_forall_eq_one fun W' => ?_
      rw [finprod_eq_if, hp, Int.natAbs_zero, pow_zero, ite_self]
    rw [hc, h1, PowerSeries.coeff_one, if_neg hj.ne', mul_zero]
  · exfalso
    apply hc'
    have h1 : (∏ᶠ (W' : Wall B k) (_ : W' ∈ 𝔇.walls ∧ x ∈ W'.support ∧
        W'.NontrivialAt (j * n.degree)),
        W'.series ^ (dualNormalPairing d n m).natAbs) = 1 :=
      finprod_eq_one_of_forall_eq_one fun W' => by
        classical
        rw [finprod_eq_if, if_neg fun h => hW ⟨W', h.1, h.2.1⟩]
    rw [hc, h1, PowerSeries.coeff_one, if_neg hj.ne', mul_zero]

omit [DecidableEq ι] in
/-- The exponents of a broken line lie in `m₀ + p*(N)`. -/
theorem exists_eq_add_wallExponent_of_mem_bends (γ : MultiplierBrokenLine 𝔇 d m₀ Q)
    {b : ℝ × k × (ι → ℤ)} (hb : b ∈ γ.bends) :
    ∃ n : ex →₀ ℕ, b.2.2 = m₀ + wallExponent B n := by
  refine List.IsChain.cons_induction
    (fun a : ℝ × k × (ι → ℤ) => ∃ n : ex →₀ ℕ, a.2.2 = m₀ + wallExponent B n) _ γ.bend_rule
    ?_ ⟨0, by rw [wallExponent_zero, add_zero]⟩ b hb
  rintro x y ⟨-, n', -, j, -, hy, -⟩ ⟨n, hn⟩
  refine ⟨n + j • n', ?_⟩
  rw [hy, hn, wallExponent_add, wallExponent_nsmul, add_assoc]

omit [DecidableEq ι] in
/-- The final exponent lies in `m₀ + p*(N)`, and in `M°` for a form with these multipliers. -/
theorem finalExponent_mem (γ : MultiplierBrokenLine 𝔇 d m₀ Q) :
    (∃ n : ex →₀ ℕ, γ.finalExponent = m₀ + wallExponent B n) ∧
      (HasMultipliers B d → IsMultiplierExponent d γ.finalExponent) := by
  have h : ∃ n : ex →₀ ℕ, γ.finalExponent = m₀ + wallExponent B n := by
    unfold MultiplierBrokenLine.finalExponent
    cases hl : γ.bends.getLast? with
    | none => exact ⟨0, by simp [wallExponent_zero]⟩
    | some b =>
      obtain ⟨n, hn⟩ := exists_eq_add_wallExponent_of_mem_bends γ (List.mem_of_getLast? hl)
      exact ⟨n, by simpa using hn⟩
  refine ⟨h, fun hB => ?_⟩
  obtain ⟨n, hn⟩ := h
  rw [hn]
  exact isMultiplierExponent_add_wallExponent hB γ.initial_mem n

omit [DecidableEq ι] in
/-- Two chains of bends along one path with the same times and exponents have the same
coefficients. -/
theorem eq_of_map_fst_snd_eq (P : ℝ → ι → ℝ) (p : ℝ × k × (ι → ℤ))
    (l l' : List (ℝ × k × (ι → ℤ)))
    (he : l.map (fun b => (b.1, b.2.2)) = l'.map (fun b => (b.1, b.2.2)))
    (h : List.IsChain (fun a b => 𝔇.IsMultiplierBend d (P b.1) a.2.1 a.2.2 b.2.1 b.2.2) (p :: l))
    (h' : List.IsChain (fun a b => 𝔇.IsMultiplierBend d (P b.1) a.2.1 a.2.2 b.2.1 b.2.2)
      (p :: l')) :
    l = l' := by
  induction l generalizing p l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons => simp at he
  | cons b l ih =>
    obtain _ | ⟨⟨t', c', e'⟩, l'⟩ := l'
    · simp at he
    obtain ⟨t, c, e⟩ := b
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, hel⟩ := he
    rw [List.isChain_cons_cons] at h h'
    obtain ⟨W, j, -, -, hj, -, hm, hc⟩ := exists_wall_of_isMultiplierBend h.1
    obtain ⟨W', j', -, -, -, -, hm', hc'⟩ := exists_wall_of_isMultiplierBend h'.1
    rw [hm] at hm'
    obtain ⟨rfl, hnn⟩ := eq_of_add_nsmul_eq hj hm'
    rw [← hnn] at hc'
    obtain rfl : c = c' := hc.trans hc'.symm
    rw [ih _ l' hel h.2 h'.2]

omit [DecidableEq ι] in
/-- A broken line is determined by its bends. -/
theorem eq_of_bends_eq {γ γ' : MultiplierBrokenLine 𝔇 d m₀ Q} (h : γ.bends = γ'.bends) :
    γ = γ' := by
  cases γ
  cases γ'
  simp only at h
  subst h
  rfl

omit [DecidableEq ι] in
/-- A broken line is determined by the exponents that it carries. -/
theorem eq_of_map_exponent_eq {γ γ' : MultiplierBrokenLine 𝔇 d m₀ Q}
    (h : γ.bends.map (fun b => b.2.2) = γ'.bends.map (fun b => b.2.2)) : γ = γ' := by
  have hcross : ∀ δ : MultiplierBrokenLine 𝔇 d m₀ Q,
      List.IsChain (fun a b : ℝ × (ι → ℤ) => Crosses 𝔇
          (brokenPath m₀ (δ.bends.map fun b => (b.1, b.2.2)) Q b.1) a.2 b.2)
        ((0, m₀) :: δ.bends.map fun b => (b.1, b.2.2)) ∧
      (δ.bends.map fun b => (b.1, b.2.2)).Pairwise fun a b => a.1 < b.1 := by
    intro δ
    refine ⟨?_, δ.times_increasing.map _ fun a b hab => hab⟩
    have := δ.bend_rule
    rw [← List.map_cons (f := fun b : ℝ × k × (ι → ℤ) => (b.1, b.2.2)) (a := (0, 1, m₀)),
      List.isChain_map]
    refine this.imp ?_
    rintro a b ⟨-, hb⟩
    obtain ⟨W, j, hW, hx, hj, hh, hm, -⟩ := exists_wall_of_isMultiplierBend hb
    exact ⟨W, j, hW, support_subset_wallHyperplane W hx, hj, hh, hm⟩
  have he : γ.bends.map (fun b => (b.1, b.2.2)) = γ'.bends.map (fun b => (b.1, b.2.2)) := by
    refine eq_of_map_snd_eq (0, m₀) _ _ ?_ (hcross γ).2 (hcross γ').2 (0, m₀) rfl (hcross γ).1
      (hcross γ').1
    simpa [List.map_map, Function.comp_def] using h
  apply eq_of_bends_eq
  refine eq_of_map_fst_snd_eq (brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q) (0, 1, m₀)
    _ _ he (γ.bend_rule.imp fun _ _ hab => hab.2) ?_
  rw [he]
  exact γ'.bend_rule.imp fun _ _ hab => hab.2

omit [DecidableEq ι] in
/-- In a chain of bends the exponents grow by exponents `p*(n)`: some `N` gives the sum, and its
degree bounds the length and the degrees of the partial sums. -/
theorem exists_bound_of_isChain {P : ℝ → ι → ℝ} (p : ℝ × k × (ι → ℤ))
    (l : List (ℝ × k × (ι → ℤ)))
    (h : List.IsChain (fun a b => 𝔇.IsMultiplierBend d (P b.1) a.2.1 a.2.2 b.2.1 b.2.2)
      (p :: l)) :
    ∃ N : ex →₀ ℕ, ((l.getLast?.map fun b => b.2.2).getD p.2.2) = p.2.2 + wallExponent B N ∧
      l.length ≤ N.degree ∧
      ∀ b ∈ l, ∃ n : ex →₀ ℕ, b.2.2 = p.2.2 + wallExponent B n ∧ n.degree ≤ N.degree := by
  induction l generalizing p with
  | nil => exact ⟨0, by simp [wallExponent_zero], by simp, by simp⟩
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    obtain ⟨W, j, -, -, hj, -, hm, -⟩ := exists_wall_of_isMultiplierBend h.1
    obtain ⟨N, hN, hlen, hall⟩ := ih b h.2
    have hdeg : 0 < (j • W.normal).degree := by
      rw [map_nsmul, smul_eq_mul]
      exact Nat.mul_pos hj (degree_normal_pos W)
    have hlast : ((b :: l).getLast?.map fun c => c.2.2).getD p.2.2 =
        (l.getLast?.map fun c => c.2.2).getD b.2.2 := by
      cases l with
      | nil => simp
      | cons c l =>
        obtain ⟨e, he⟩ : ∃ e, (c :: l).getLast? = some e :=
          ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil c l)⟩
        simp [List.getLast?_cons_cons, he]
    refine ⟨j • W.normal + N, ?_, ?_, ?_⟩
    · rw [hlast, hN, hm, wallExponent_add, wallExponent_nsmul, add_assoc]
    · rw [List.length_cons, map_add]
      omega
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨j • W.normal, by rw [hm, wallExponent_nsmul], by rw [map_add]; omega⟩
      · obtain ⟨n, hn, hd⟩ := hall c hc
        exact ⟨j • W.normal + n, by rw [hn, hm, wallExponent_add, wallExponent_nsmul, add_assoc],
          by rw [map_add, map_add]; omega⟩

omit [DecidableEq ι] in
/-- Proposition 3.4 of the source: only finitely many broken lines for `m₀` with end point `Q`
have a given final exponent, in every scattering diagram. -/
theorem finite_setOf_finalExponent_eq (a : ι → ℤ) :
    {γ : MultiplierBrokenLine 𝔇 d m₀ Q | γ.finalExponent = a}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty 𝔇.walls with hempty | ⟨W₀, -⟩
  · refine Set.Subsingleton.finite fun γ _ γ' _ => eq_of_bends_eq ?_
    have hnil : ∀ δ : MultiplierBrokenLine 𝔇 d m₀ Q, δ.bends = [] := by
      intro δ
      cases hb : δ.bends with
      | nil => rfl
      | cons b l =>
        have hrule := δ.bend_rule
        rw [hb] at hrule
        obtain ⟨W, -, hW, -⟩ := exists_wall_of_isMultiplierBend (List.isChain_cons_cons.1 hrule).1.2
        exact absurd hW (hempty ▸ Set.notMem_empty W)
    rw [hnil γ, hnil γ']
  by_cases hne : ∃ γ : MultiplierBrokenLine 𝔇 d m₀ Q, γ.finalExponent = a
  swap
  · refine Set.Finite.subset Set.finite_empty fun γ hγ => ?_
    exact absurd ⟨γ, hγ⟩ hne
  obtain ⟨γ₀, hγ₀⟩ := hne
  obtain ⟨N₀, hN₀⟩ := (finalExponent_mem γ₀).1
  rw [hγ₀] at hN₀
  let T : Set (ι → ℤ) := (fun n => m₀ + wallExponent B n) '' {n | n.degree ≤ N₀.degree}
  have hTfin : T.Finite := Set.Finite.image _ (Finsupp.finite_of_degree_le _)
  have hinj : Function.Injective fun γ : MultiplierBrokenLine 𝔇 d m₀ Q =>
      γ.bends.map fun b => b.2.2 := fun γ γ' h => eq_of_map_exponent_eq h
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  have : Finite T := hTfin.to_subtype
  refine ((List.finite_length_le T N₀.degree).image (List.map Subtype.val)).subset ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨N, hN, hlen, hall⟩ := exists_bound_of_isChain
    (P := brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q) (0, 1, m₀) γ.bends
    (γ.bend_rule.imp fun _ _ hab => hab.2)
  have hNN : N = N₀ := by
    apply wallExponent_injective W₀
    have : γ.finalExponent = m₀ + wallExponent B N := hN
    rw [hγ, hN₀] at this
    exact (add_left_cancel this).symm
  subst hNN
  have hmem : ∀ e ∈ γ.bends.map (fun b => b.2.2), e ∈ T := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    obtain ⟨n, hn, hd⟩ := hall b hb
    exact ⟨n, hd, hn.symm⟩
  refine ⟨(γ.bends.map fun b => b.2.2).attach.map fun e => ⟨e.1, hmem e.1 e.2⟩, ?_, ?_⟩
  · simpa using hlen
  · simp [List.map_map, Function.comp_def]

omit [DecidableEq ι] in
/-- No coefficient takes the default value of an infinite sum. -/
theorem multiplierTheta_eq_sum (hm : m₀ ≠ 0) (a : ι → ℤ) :
    𝔇.multiplierTheta d Q m₀ a =
      ∑ γ ∈ (finite_setOf_finalExponent_eq (𝔇 := 𝔇) (d := d) (m₀ := m₀) (Q := Q) a).toFinset,
        γ.finalCoeff := by
  unfold ScatteringDiagram.multiplierTheta
  rw [if_neg hm, finsum_eq_sum_of_support_subset _
    (s := (finite_setOf_finalExponent_eq (𝔇 := 𝔇) (d := d) (m₀ := m₀) (Q := Q) a).toFinset)]
  · refine Finset.sum_congr rfl fun γ hγ => if_pos ?_
    simpa using hγ
  · intro γ hγ
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra h
    exact hγ (if_neg h)

omit [DecidableEq ι] in
/-- If `γ₀` is the only broken line with its final exponent, the coefficient there is its final
coefficient; if no line has the final exponent `a`, the coefficient at `a` is `0`. -/
theorem multiplierTheta_eq_of_unique (hm : m₀ ≠ 0) (a : ι → ℤ) :
    (∀ γ₀ : MultiplierBrokenLine 𝔇 d m₀ Q, γ₀.finalExponent = a →
      (∀ γ : MultiplierBrokenLine 𝔇 d m₀ Q, γ.finalExponent = a → γ = γ₀) →
        𝔇.multiplierTheta d Q m₀ a = γ₀.finalCoeff) ∧
      ((∀ γ : MultiplierBrokenLine 𝔇 d m₀ Q, γ.finalExponent ≠ a) →
        𝔇.multiplierTheta d Q m₀ a = 0) := by
  refine ⟨fun γ₀ h₀ h => ?_, fun h => ?_⟩ <;> rw [ScatteringDiagram.multiplierTheta, if_neg hm]
  · rw [finsum_eq_single _ γ₀ fun γ hγ => if_neg fun hc => hγ (h γ hc), if_pos h₀]
  · exact finsum_eq_zero_of_forall_eq_zero fun γ => if_neg (h γ)

end General

section Line

/-- The bends on the line `x₁ = 0` with the function `1 + X`: the coefficient of `X ^ j` in the
power `|⟨n₀', m⟩|` of `1 + X`. -/
theorem line_isMultiplierBend_iff (d : Fin 2 → ℕ+) {x : Fin 2 → ℝ} (hx : x 0 = 0) (c : ℚ)
    (m : Fin 2 → ℤ) (c' : ℚ) (m' : Fin 2 → ℤ) :
    lineDiagram.IsMultiplierBend d x c m c' m' ↔
      ∃ j : ℕ, 0 < j ∧ m' = m + j • ![0, 1] ∧
        c' = c * ((dualNormalPairing d lineNormal m).natAbs.choose j : ℚ) ∧ c' ≠ 0 := by
  have hxs : x ∈ lineWall.support := (mem_lineWall_support x).2 hx
  have he : wallExponent lineB lineWall.normal = ![0, 1] := by
    funext i
    fin_cases i <;> simp [wallExponent, lineB, lineWall, lineNormal, Matrix.mulVec, dotProduct,
      Finsupp.single_apply]
  have hcoeff : ∀ j : ℕ, 0 < j → PowerSeries.coeff j
      (∏ᶠ (W : Wall lineB ℚ) (_ : W ∈ lineDiagram.walls ∧ x ∈ W.support ∧
          W.NontrivialAt (j * lineWall.normal.degree)),
        W.series ^ (dualNormalPairing d lineWall.normal m).natAbs) =
      ((dualNormalPairing d lineNormal m).natAbs.choose j : ℚ) := by
    intro j hj
    have hp : ∀ W : Wall lineB ℚ, (W ∈ lineDiagram.walls ∧ x ∈ W.support ∧
        W.NontrivialAt (j * lineWall.normal.degree)) = (W ∈ ({lineWall} : Set (Wall lineB ℚ))) :=
      fun W => propext ⟨fun h => h.1, fun h => by
        obtain rfl : W = lineWall := h
        exact ⟨rfl, hxs, 1, one_pos, Nat.mul_le_mul_right _ hj, by simp [lineWall]⟩⟩
    rw [finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl, finprod_mem_singleton]
    exact coeff_one_add_X_pow _ j
  constructor
  · rintro ⟨n, hn, j, hj, hm, hc, hc'⟩
    obtain rfl := hn lineWall rfl hxs
    rw [he] at hm
    rw [hcoeff j hj] at hc
    exact ⟨j, hj, hm, hc, hc'⟩
  · rintro ⟨j, hj, hm, hc, hc'⟩
    refine ⟨lineWall.normal, fun W hW _ => by rw [show W = lineWall from hW], j, hj, ?_, ?_, hc'⟩
    · rw [he, hm]
    · rw [hcoeff j hj, hc]

/-- The multiplier counts: for the multipliers `(1, 2)` the line bends `z ^ (-2, 0)` by
`(1 + X) ^ 1` and not by `(1 + X) ^ 2`, so that no bend leads to `z ^ (-2, 2)`. -/
theorem not_isMultiplierBend_line :
    ¬ lineDiagram.IsMultiplierBend ![1, 2] 0 1 ![-2, 0] 1 ![-2, 2] := by
  intro h
  obtain ⟨j, hj, hm, hc, -⟩ := (line_isMultiplierBend_iff ![1, 2] (x := 0) rfl _ _ _ _).1 h
  have h1 := congrFun hm 1
  simp at h1
  obtain rfl : j = 2 := by omega
  rw [show dualNormalPairing ![1, 2] lineNormal ![-2, 0] = -1 from
    ((dualNormalPairing_b2 ![-2, 0]).1).trans (by norm_num)] at hc
  simp at hc

/-- A broken line that bends: the one for `(-1, 0)` that takes the term `z ^ (-1, 1)` on the
line and ends at `(1, 0)`. -/
theorem exists_bent_line :
    ∃ γ : MultiplierBrokenLine lineDiagram 1 ![-1, 0] ![1, 0], γ.bends ≠ [] := by
  refine ⟨⟨[(-1, 1, ![-1, 1])], fun h => by simpa using congrFun h 0,
    (multipliers_one (B := lineB)).2.1 _, (multipliers_one (B := lineB)).1, ?_,
    List.pairwise_singleton _ _, by simp, ?_, fun t _ => ?_⟩,
    by simp⟩
  · rw [mem_lineDiagram_support]
    simp
  · rw [List.isChain_pair]
    refine ⟨fun h => by simpa using congrFun h 1,
      (line_isMultiplierBend_iff 1 ?_ _ _ _ _).2 ⟨1, one_pos, by simp, ?_, one_ne_zero⟩⟩
    · rw [List.map_singleton, brokenPath_apply_of_forall_eq _ _ _ _ 0 (by simp)]
      simp
    · rw [(multipliers_one (B := lineB)).2.2]
      simp [wallHeight, wallNormal_lineNormal, dotProduct, Fin.sum_univ_two]
  · rw [lineDiagram_singularLocus]
    exact Set.notMem_empty _

/-- The theta functions of the line `x₁ = 0` with the function `1 + X`: that of `0` is the constant
`1`, and that of `(-1, 0)` has the term `z ^ (-1, 1)` on the positive side only. -/
theorem line_multiplierTheta_values :
    lineDiagram.multiplierTheta 1 ![-1, 0] 0 0 = 1 ∧
      lineDiagram.multiplierTheta 1 ![1, 0] ![-1, 0] ![-1, 1] = 1 ∧
      lineDiagram.multiplierTheta 1 ![-1, 0] ![-1, 0] ![-1, 1] = 0 := by
  have hm : (![-1, 0] : Fin 2 → ℤ) ≠ 0 := by simp
  refine ⟨by rw [(multiplierTheta_defaults (m₀ := (0 : Fin 2 → ℤ)) _).1, if_pos rfl], ?_, ?_⟩
  · obtain ⟨hall, -, hb⟩ := lineDiagram_brokenLine_negOne ![1, 0]
    obtain ⟨γ₁, he, hc⟩ := hb (by simp)
    rw [(multiplierTheta_eq_of_unique hm _).1 γ₁ he fun γ hγ => ?_, hc]
    have h : ∀ δ : MultiplierBrokenLine lineDiagram 1 ![-1, 0] ![1, 0],
        δ.finalExponent = ![-1, 1] → δ.bends = [(-(![1, 0] : Fin 2 → ℝ) 0, 1, ![-1, 1])] :=
      fun δ hδ => by
        rcases hall δ with h | ⟨-, h⟩
        · simp [MultiplierBrokenLine.finalExponent, h] at hδ
        · exact h
    exact MultiplierBrokenLine.eq_of_bends ((h γ hγ).trans (h γ₁ he).symm)
  · refine (multiplierTheta_eq_of_unique hm _).2 fun γ hγ => ?_
    rcases (lineDiagram_brokenLine_negOne _).1 γ with h | ⟨h, -⟩
    · simp [MultiplierBrokenLine.finalExponent, h] at hγ
    · exact absurd h (by simp)

end Line

section TypeB2

/-- The wall of type `B₂` on the whole line of a primitive normal, with the function `1 + X`. -/
noncomputable def b2LineWall (n : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ)
    (hn : Finset.univ.gcd n = 1) : Wall b2B ℚ :=
  mkWall b2B b2B_skew b2B_injective n ∅ (1 + PowerSeries.X) hn (by simp) 0
    (by simp [wallHyperplane, intPairing]) (by simp)

/-- The diagram of one line of type `B₂`. -/
noncomputable def b2Line (n : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ)
    (hn : Finset.univ.gcd n = 1) : ScatteringDiagram b2B ℚ :=
  ofFinite {b2LineWall n hn} (Set.toFinite _)

variable {n : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ} {hn : Finset.univ.gcd n = 1}

/-- The wall is the hyperplane of its normal. -/
theorem mem_b2LineWall_support (x : Fin 2 → ℝ) :
    x ∈ (b2LineWall n hn).support ↔ intPairing (wallNormal n) x = 0 := by
  simp [b2LineWall, mkWall, wallHyperplane]

/-- The support of the diagram is the line. -/
theorem mem_b2Line_support (x : Fin 2 → ℝ) :
    x ∈ (b2Line n hn).support ↔ intPairing (wallNormal n) x = 0 := by
  simp [ScatteringDiagram.support, b2Line, ofFinite, mem_b2LineWall_support]

/-- The diagram has no singular point. -/
theorem b2Line_singularLocus : (b2Line n hn).singularLocus = ∅ := by
  have hdim := (b2LineWall n hn).support_dim
  have hne : (Int.cast ∘ wallNormal n : Fin 2 → ℝ) ≠ 0 := fun h =>
    wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn) (funext fun i => by simpa using congrFun h i)
  have hset : (b2LineWall n hn).support = {x : Fin 2 → ℝ |
      (Int.cast ∘ wallNormal n : Fin 2 → ℝ) ⬝ᵥ x = 0 ∧
        ∀ a ∈ (∅ : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
    ext x
    simp [mem_b2LineWall_support, intPairing]
  have hfr : intrinsicFrontier ℝ (b2LineWall n hn).support = ∅ := by
    rw [hset, intrinsicFrontier_polyhedralCone _ ∅ (p := 0) (by simp) (by simp)]
    simp
  ext x
  simp only [ScatteringDiagram.singularLocus, b2Line, ofFinite, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, exists_eq_left, hfr, Set.mem_empty_iff_false, false_or,
    Set.inter_self, iff_false]
  rintro ⟨-, h⟩
  rw [Set.inter_self] at h
  omega

/-- On the line the bend of order `j` takes the coefficient of `X ^ j` in the power
`|⟨n', m⟩|` of `1 + X`, `n'` the generator of the ray of `n` in `N°`. -/
theorem b2Line_isMultiplierBend_iff {x : Fin 2 → ℝ} (hx : intPairing (wallNormal n) x = 0)
    (m : Fin 2 → ℤ) (c' : ℚ) (m' : Fin 2 → ℤ) :
    (b2Line n hn).IsMultiplierBend b2d x 1 m c' m' ↔
      ∃ j : ℕ, 0 < j ∧ m' = m + j • wallExponent b2B n ∧
        c' = ((dualNormalPairing b2d n m).natAbs.choose j : ℚ) ∧ c' ≠ 0 := by
  set W₀ := b2LineWall n hn
  have hxs : x ∈ W₀.support := (mem_b2LineWall_support x).2 hx
  have hcoeff : ∀ j : ℕ, 0 < j → PowerSeries.coeff j
      (∏ᶠ (W : Wall b2B ℚ) (_ : W ∈ (b2Line n hn).walls ∧ x ∈ W.support ∧
          W.NontrivialAt (j * n.degree)),
        W.series ^ (dualNormalPairing b2d n m).natAbs) =
      ((dualNormalPairing b2d n m).natAbs.choose j : ℚ) := by
    intro j hj
    have hp : ∀ W : Wall b2B ℚ, (W ∈ (b2Line n hn).walls ∧ x ∈ W.support ∧
        W.NontrivialAt (j * n.degree)) = (W ∈ ({W₀} : Set (Wall b2B ℚ))) :=
      fun W => propext ⟨fun h => h.1, fun h => by
        obtain rfl : W = W₀ := h
        refine ⟨rfl, hxs, 1, one_pos, ?_, by simp [W₀, b2LineWall, mkWall]⟩
        exact Nat.mul_le_mul_right _ hj⟩
    rw [finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl, finprod_mem_singleton]
    exact coeff_one_add_X_pow _ j
  constructor
  · rintro ⟨n', hn', j, hj, hm, hc, hc'⟩
    obtain rfl : n = n' := hn' W₀ rfl hxs
    rw [one_mul, hcoeff j hj] at hc
    exact ⟨j, hj, hm, hc, hc'⟩
  · rintro ⟨j, hj, hm, hc, hc'⟩
    refine ⟨n, fun W hW _ => by rw [show W = W₀ from hW]; rfl, j, hj, hm, ?_, hc'⟩
    rw [one_mul, hcoeff j hj, hc]

/-- The height over the line moves with constant velocity along a path whose exponents have one
height. -/
theorem intPairing_brokenPath (a m₀ : Fin 2 → ℤ) (l : List (ℝ × (Fin 2 → ℤ))) (Q : Fin 2 → ℝ)
    (t : ℝ) (h : ∀ b ∈ l, b.2 ⬝ᵥ a = m₀ ⬝ᵥ a) :
    intPairing a (brokenPath m₀ l Q t) = intPairing a Q - t * ((m₀ ⬝ᵥ a : ℤ) : ℝ) := by
  induction l generalizing m₀ t with
  | nil =>
    simp only [brokenPath, intPairing_eq_sum, Fin.sum_univ_two, dotProduct, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  | cons b l ih =>
    have hb : b.2 ⬝ᵥ a = m₀ ⬝ᵥ a := h b List.mem_cons_self
    have ih' := fun t => ih b.2 t fun c hc => (h c (List.mem_cons_of_mem _ hc)).trans hb.symm
    by_cases ht : t ≤ b.1
    · have hsplit : intPairing a (brokenPath m₀ (b :: l) Q t) = intPairing a
          (brokenPath b.2 l Q b.1) + (b.1 - t) * ((m₀ ⬝ᵥ a : ℤ) : ℝ) := by
        simp only [brokenPath, if_pos ht, intPairing_eq_sum, Fin.sum_univ_two, dotProduct,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [hsplit, ih' b.1, hb]
      ring
    · simp only [brokenPath, if_neg ht]
      rw [ih' t, hb]

/-- A broken line for the diagram is straight, or bends once on the line and takes a term of
`(1 + X) ^ |⟨n', m₀⟩|`. -/
theorem b2Line_final {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ}
    (γ : MultiplierBrokenLine (b2Line n hn) b2d m₀ Q) :
    (γ.bends = [] ∧ γ.finalExponent = m₀ ∧ γ.finalCoeff = 1) ∨
      ∃ j : ℕ, 0 < j ∧ γ.bends = [(intPairing (wallNormal n) Q / wallHeight n m₀,
          ((dualNormalPairing b2d n m₀).natAbs.choose j : ℚ),
          m₀ + j • wallExponent b2B n)] ∧
        γ.finalExponent = m₀ + j • wallExponent b2B n ∧
        γ.finalCoeff = ((dualNormalPairing b2d n m₀).natAbs.choose j : ℚ) := by
  set h₀ : ℝ := (wallHeight n m₀ : ℝ)
  have hQ : intPairing (wallNormal n) Q ≠ 0 := fun h =>
    γ.endpoint_notMem ((mem_b2Line_support Q).2 h)
  have hconst : ∀ b ∈ γ.bends, wallHeight n b.2.2 = wallHeight n m₀ := by
    intro b hb
    refine List.IsChain.cons_induction
      (fun a : ℝ × ℚ × (Fin 2 → ℤ) => wallHeight n a.2.2 = wallHeight n m₀) _
      γ.bend_rule ?_ rfl b hb
    rintro x y ⟨-, h⟩ hx
    obtain ⟨W, j, hW, -, -, -, hm, -⟩ := exists_wall_of_isMultiplierBend h
    rw [show W.normal = n by rw [show W = b2LineWall n hn from hW]; rfl] at hm
    rw [hm, ← hx]
    rw [wallHeight, wallHeight, add_dotProduct, smul_dotProduct,
      wallExponent_dotProduct_wallNormal b2B_skew, smul_zero, add_zero]
  have hpath : ∀ t, intPairing (wallNormal n)
      (brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q t) =
        intPairing (wallNormal n) Q - t * h₀ := by
    intro t
    refine intPairing_brokenPath _ m₀ _ Q t fun b hb => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact hconst c hc
  have htime : ∀ b ∈ γ.bends, b.1 * h₀ = intPairing (wallNormal n) Q := by
    intro b hb
    obtain ⟨a, -, -, h⟩ := exists_rel_of_isChain_cons γ.bend_rule hb
    obtain ⟨W, -, hW, hx, -⟩ := exists_wall_of_isMultiplierBend h
    rw [show W = b2LineWall n hn from hW, mem_b2LineWall_support, hpath] at hx
    linarith
  have hne : ∀ b ∈ γ.bends, h₀ ≠ 0 := fun b hb h => hQ (by rw [← htime b hb, h, mul_zero])
  cases hb : γ.bends with
  | nil =>
    exact Or.inl ⟨rfl, by simp [MultiplierBrokenLine.finalExponent, hb],
      by simp [MultiplierBrokenLine.finalCoeff, hb]⟩
  | cons b l =>
    right
    have hbm : b ∈ γ.bends := by simp [hb]
    have ht : b.1 = intPairing (wallNormal n) Q / h₀ :=
      (eq_div_iff (hne b hbm)).2 (htime b hbm)
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons c l' =>
        exfalso
        have hinc := γ.times_increasing
        rw [hb, List.pairwise_cons] at hinc
        have h1 := hinc.1 c List.mem_cons_self
        have h2 := mul_right_cancel₀ (hne b hbm) ((htime b hbm).trans (htime c (by simp [hb])).symm)
        linarith
    subst hl
    have hrule := γ.bend_rule
    have hx := hpath b.1
    rw [hb] at hrule hx
    rw [List.isChain_pair] at hrule
    rw [htime b hbm, sub_self] at hx
    obtain ⟨j, hj, hm, hc, -⟩ := (b2Line_isMultiplierBend_iff hx _ _ _).1 hrule.2
    refine ⟨j, hj, congrArg (fun x => [x]) (Prod.ext ht (Prod.ext hc hm)), ?_, ?_⟩
    · simp [MultiplierBrokenLine.finalExponent, hb, hm]
    · simp [MultiplierBrokenLine.finalCoeff, hb, hc]

/-- **The theta functions of one line of type `B₂`.** At a point `Q` on the positive side the
theta function of an exponent `m₀ ∈ M°` on the negative side is
`z ^ m₀ (1 + z ^ p*(n)) ^ |⟨n', m₀⟩|`, with `n'` the generator of the ray of `n` in `N°`. -/
theorem b2Line_multiplierTheta {m₀ : Fin 2 → ℤ} (hm : IsMultiplierExponent b2d m₀)
    (hneg : wallHeight n m₀ < 0) {Q : Fin 2 → ℝ} (hQ : 0 < intPairing (wallNormal n) Q) (j : ℕ) :
    (b2Line n hn).multiplierTheta b2d Q m₀ (m₀ + j • wallExponent b2B n) =
      ((dualNormalPairing b2d n m₀).natAbs.choose j : ℚ) := by
  have hm0 : m₀ ≠ 0 := fun h => by simp [h, wallHeight] at hneg
  have hinj : ∀ {i i' : ℕ}, m₀ + i • wallExponent b2B n = m₀ + i' • wallExponent b2B n →
      i = i' := by
    intro i i' h
    rw [← wallExponent_nsmul, ← wallExponent_nsmul] at h
    have h' := wallExponent_injective (b2LineWall n hn) (add_left_cancel h)
    obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 (ne_zero_of_gcd_eq_one hn)
    simpa [Finsupp.mem_support_iff.1 hl] using congrArg (· l) h'
  have hQs : Q ∉ (b2Line n hn).support := fun h => hQ.ne' ((mem_b2Line_support Q).1 h)
  have hsing : ∀ (l : List (ℝ × (Fin 2 → ℤ))), ∀ t ≤ (0 : ℝ),
      brokenPath m₀ l Q t ∉ (b2Line n hn).singularLocus := fun l t _ => by
    rw [b2Line_singularLocus]
    exact Set.notMem_empty _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · let γ₀ : MultiplierBrokenLine (b2Line n hn) b2d m₀ Q :=
      ⟨[], hm0, hm, hasMultipliers_b2.1, hQs, List.Pairwise.nil,
        fun _ h => absurd h List.not_mem_nil, List.isChain_singleton _, hsing _⟩
    rw [(multiplierTheta_eq_of_unique hm0 _).1 γ₀
      (by simp [γ₀, MultiplierBrokenLine.finalExponent]) fun γ hγ => ?_]
    · simp [γ₀, MultiplierBrokenLine.finalCoeff]
    · rcases b2Line_final γ with ⟨h, -⟩ | ⟨i, hi, -, he, -⟩
      · exact eq_of_bends_eq h
      · exact absurd (hinj (he.symm.trans hγ)) hi.ne'
  · by_cases hc : ((dualNormalPairing b2d n m₀).natAbs.choose j : ℚ) = 0
    · rw [hc]
      refine (multiplierTheta_eq_of_unique hm0 _).2 fun γ hγ => ?_
      rcases b2Line_final γ with ⟨-, he, -⟩ | ⟨i, hi, hb, he, -⟩
      · exact hj.ne (hinj (i := 0) (by simpa using he.symm.trans hγ))
      · obtain rfl := hinj (he.symm.trans hγ)
        have hrule := γ.bend_rule
        rw [hb, List.isChain_pair] at hrule
        obtain ⟨_, -, -, -, -, -, h⟩ := hrule.2
        exact h hc
    · have hne : ((wallHeight n m₀ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hneg.ne
      set τ := intPairing (wallNormal n) Q / (wallHeight n m₀ : ℝ) with hτ
      have ht : τ < 0 := div_neg_of_pos_of_neg hQ (by exact_mod_cast hneg)
      have hx : intPairing (wallNormal n)
          (brokenPath m₀ [(τ, m₀ + j • wallExponent b2B n)] Q τ) = 0 := by
        rw [intPairing_brokenPath _ m₀ _ Q _ fun b hb => by
          obtain rfl := List.mem_singleton.1 hb
          show (m₀ + j • wallExponent b2B n) ⬝ᵥ wallNormal n = m₀ ⬝ᵥ wallNormal n
          rw [add_dotProduct, smul_dotProduct, wallExponent_dotProduct_wallNormal b2B_skew,
            smul_zero, add_zero],
          show ((m₀ ⬝ᵥ wallNormal n : ℤ) : ℝ) = (wallHeight n m₀ : ℝ) from rfl, hτ,
          div_mul_cancel₀ _ hne, sub_self]
      let γ₀ : MultiplierBrokenLine (b2Line n hn) b2d m₀ Q :=
        ⟨[(τ, ((dualNormalPairing b2d n m₀).natAbs.choose j : ℚ),
            m₀ + j • wallExponent b2B n)], hm0, hm, hasMultipliers_b2.1, hQs,
          List.pairwise_singleton _ _, by simpa using ht, by
            rw [List.isChain_pair]
            refine ⟨fun h => hj.ne' (hinj (i' := 0) (by simpa using h)), ?_⟩
            exact (b2Line_isMultiplierBend_iff hx _ _ _).2 ⟨j, hj, rfl, rfl, hc⟩, hsing _⟩
      rw [(multiplierTheta_eq_of_unique hm0 _).1 γ₀
        (by simp [γ₀, MultiplierBrokenLine.finalExponent]) fun γ hγ => ?_]
      · simp [γ₀, MultiplierBrokenLine.finalCoeff]
      · rcases b2Line_final γ with ⟨-, he, -⟩ | ⟨i, hi, hb, he, -⟩
        · exact absurd (hinj (i := 0) (by simpa using he.symm.trans hγ)) hj.ne
        · obtain rfl := hinj (he.symm.trans hγ)
          exact eq_of_bends_eq hb

/-- Values on the line of `(1, 0)`, which is primitive in `N°`: for the multipliers `(1, 2)` the
theta function of `(-2, 0)` is `z ^ (-2, 0) + z ^ (-2, 2)`, and that of `(-4, 0)` has the
coefficient `2` at `(-4, 2)`. -/
theorem b2Line_values (hn₁ : Finset.univ.gcd (a2e 0) = 1) {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) :
    (b2Line (a2e 0) hn₁).multiplierTheta b2d Q ![-2, 0] ![-2, 0] = 1 ∧
      (b2Line (a2e 0) hn₁).multiplierTheta b2d Q ![-2, 0] ![-2, 2] = 1 ∧
      (b2Line (a2e 0) hn₁).multiplierTheta b2d Q ![-2, 0] ![-2, 4] = 0 ∧
      (b2Line (a2e 0) hn₁).multiplierTheta b2d Q ![-4, 0] ![-4, 2] = 2 := by
  have h := fun (s : ℤ) (hs : 2 ∣ s) (hs' : s < 0) (j : ℕ) =>
    b2Line_multiplierTheta (n := a2e 0) (hn := hn₁) (m₀ := ![s, 0])
      ((isMultiplierExponent_b2_iff _).2 (by simpa using hs))
      (by simpa [wallHeight, dotProduct, Fin.sum_univ_two, a2_wallNormal, a2e] using hs')
      (Q := Q) (by simpa [a2_intPairing_wallNormal, a2e] using hQ) j
  simp only [(dualNormalPairing_b2 _).1, b2_wallExponent] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [a2e] using h (-2) (by norm_num) (by norm_num) 0
  · simpa [a2e] using h (-2) (by norm_num) (by norm_num) 1
  · simpa [a2e] using h (-2) (by norm_num) (by norm_num) 2
  · simpa [a2e] using h (-4) (by norm_num) (by norm_num) 1

/-- Values on normals whose generator in `N°` is a proper multiple: on the line of `(0, 1)` it is
`(0, 2)`, so that `z ^ (0, -2)` takes the power `2`, and on that of `(1, 1)` it is `(2, 2)`, so
that `z ^ (-2, 0)` takes the power `2`. -/
theorem b2Line_values_multiple (hn₂ : Finset.univ.gcd (a2e 1) = 1)
    (hn₃ : Finset.univ.gcd (a2e 0 + a2e 1) = 1) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) :
    (b2Line (a2e 1) hn₂).multiplierTheta b2d Q ![0, -2] ![-2, -2] = 2 ∧
      (b2Line (a2e 1) hn₂).multiplierTheta b2d Q ![0, -2] ![-4, -2] = 1 ∧
      (b2Line (a2e 0 + a2e 1) hn₃).multiplierTheta b2d Q ![-2, 0] ![-4, 2] = 2 ∧
      (b2Line (a2e 0 + a2e 1) hn₃).multiplierTheta b2d Q ![-2, 0] ![-6, 4] = 1 := by
  have h2 := b2Line_multiplierTheta (n := a2e 1) (hn := hn₂) (m₀ := ![0, -2])
    ((isMultiplierExponent_b2_iff _).2 (by simp))
    (by simp [wallHeight, dotProduct, Fin.sum_univ_two, a2_wallNormal, a2e])
    (Q := Q) (by simpa [a2_intPairing_wallNormal, a2e] using hQ1)
  have h3 := b2Line_multiplierTheta (n := a2e 0 + a2e 1) (hn := hn₃) (m₀ := ![-2, 0])
    ((isMultiplierExponent_b2_iff _).2 (by simp))
    (by simp [wallHeight, dotProduct, Fin.sum_univ_two, a2_wallNormal, a2e])
    (Q := Q) (by simpa [a2_intPairing_wallNormal, a2e] using add_pos hQ0 hQ1)
  simp only [(dualNormalPairing_b2 _).2.1, b2_wallExponent] at h2
  simp only [(dualNormalPairing_b2 _).2.2.1, b2_wallExponent] at h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [a2e] using h2 1
  · simpa [a2e] using h2 2
  · simpa [a2e] using h3 1
  · simpa [a2e] using h3 2

/-- Values on the normal `(1, 2)`, which is primitive in `N°` although the multiplier `2` occurs
in it: `z ^ (-2, 0)` takes the power `1`, not `2`. -/
theorem b2Line_values_primitive (hn₄ : Finset.univ.gcd ⇑(a2e 0 + 2 • a2e 1) = 1) {Q : Fin 2 → ℝ}
    (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) :
    (b2Line (a2e 0 + 2 • a2e 1) hn₄).multiplierTheta b2d Q ![-2, 0] ![-6, 2] = 1 ∧
      (b2Line (a2e 0 + 2 • a2e 1) hn₄).multiplierTheta b2d Q ![-2, 0] ![-10, 4] = 0 := by
  have h4 := b2Line_multiplierTheta (n := a2e 0 + 2 • a2e 1) (hn := hn₄) (m₀ := ![-2, 0])
    ((isMultiplierExponent_b2_iff _).2 (by simp))
    (by simp [wallHeight, dotProduct, Fin.sum_univ_two, a2_wallNormal, a2e])
    (Q := Q) (by simpa [a2_intPairing_wallNormal, a2e] using by linarith)
  simp only [(dualNormalPairing_b2 _).2.2.2, b2_wallExponent] at h4
  refine ⟨?_, ?_⟩
  · simpa [a2e] using h4 1
  · simpa [a2e] using h4 2

/-- The bends of the diagram of type `B₂` see these generators: at `(1, 0)` on the line of
`(0, 1)` the term `z ^ (-2, -2)` of `z ^ (0, -2)` does not have the coefficient `1`, and at
`(2, -1)` on a wall with the normal `(1, 2)` the term `z ^ (-6, 2)` of `z ^ (-2, 0)` does not have
the coefficient `2`. -/
theorem not_isMultiplierBend_b2 :
    ¬ (ofFinite {b2Wall2} (Set.toFinite _)).IsMultiplierBend b2d ![1, 0] 1 ![0, -2] 1 ![-2, -2] ∧
      ∀ W : Wall b2B ℚ, W.normal = a2e 0 + 2 • a2e 1 → W.series = 1 + PowerSeries.X →
        ![2, -1] ∈ W.support →
        ¬ (ofFinite {W} (Set.toFinite _)).IsMultiplierBend b2d ![2, -1] 1 ![-2, 0] 2 ![-6, 2] := by
  have key : ∀ (W₀ : Wall b2B ℚ) (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) (c' : ℚ) (m' : Fin 2 → ℤ),
      x ∈ W₀.support → W₀.series = 1 + PowerSeries.X →
      m' = m + wallExponent b2B W₀.normal →
      (ofFinite {W₀} (Set.toFinite _)).IsMultiplierBend b2d x 1 m c' m' →
        c' = (dualNormalPairing b2d W₀.normal m).natAbs := by
    rintro W₀ x m c' m' hx hser he ⟨n', hn', j, hj, hm, hc, -⟩
    obtain rfl := hn' W₀ rfl hx
    obtain rfl : j = 1 := by
      rw [he, ← wallExponent_nsmul, ← one_smul ℕ (wallExponent b2B W₀.normal),
        ← wallExponent_nsmul] at hm
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 (ne_zero_of_gcd_eq_one W₀.normal_primitive)
      have := congrArg (· l) (wallExponent_injective W₀ (add_left_cancel hm))
      simpa [Finsupp.mem_support_iff.1 hl, eq_comm] using this
    have hp : ∀ W : Wall b2B ℚ, (W ∈ (ofFinite {W₀} (Set.toFinite _)).walls ∧ x ∈ W.support ∧
        W.NontrivialAt (1 * W₀.normal.degree)) = (W ∈ ({W₀} : Set (Wall b2B ℚ))) :=
      fun W => propext ⟨fun h => h.1, fun h => by
        obtain rfl : W = W₀ := h
        exact ⟨rfl, hx, 1, one_pos, le_rfl, by simp [hser]⟩⟩
    rw [hc, finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl, finprod_mem_singleton,
      one_mul, hser, coeff_one_add_X_pow, Nat.choose_one_right]
  constructor
  · intro h
    have := key b2Wall2 _ _ _ _ ((mem_b2Wall2_support _).2 (by simp)) rfl (by
      rw [show b2Wall2.normal = a2e 1 from rfl, b2_wallExponent]
      simp [a2e]) h
    rw [show b2Wall2.normal = a2e 1 from rfl, (dualNormalPairing_b2 _).2.1] at this
    norm_num at this
  · intro W hWn hWs hWx h
    have := key W _ _ _ _ hWx hWs (by
      rw [hWn, b2_wallExponent]
      simp [a2e]) h
    rw [hWn, (dualNormalPairing_b2 _).2.2.2] at this
    norm_num at this

/-- The singular locus of the cluster scattering diagram of type `B₂` is the origin at most. -/
theorem b2Diagram_singularLocus_subset : b2Diagram.singularLocus ⊆ {0} := by
  intro x hx
  simp only [ScatteringDiagram.singularLocus, b2Diagram, ofFinite, Set.mem_union, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop] at hx
  rcases hx with ⟨W, rfl | rfl | rfl | rfl, hx⟩ | ⟨W₁, -, W₂, -, hx, h⟩
  · rw [show b2Wall1.support = a2Wall1.support from rfl, a2Wall1_intrinsicFrontier] at hx
    exact absurd hx (Set.notMem_empty x)
  · rw [show b2Wall2.support = a2Wall2.support from rfl, a2Wall2_intrinsicFrontier] at hx
    exact absurd hx (Set.notMem_empty x)
  · rwa [show b2Wall3.support = a2Wall3.support from rfl, a2Wall3_intrinsicFrontier] at hx
  · have hset : b2Wall4.support = {x : Fin 2 → ℝ | ![1, 2] ⬝ᵥ x = 0 ∧
        ∀ a ∈ ({![1, 0]} : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
      ext y
      simp [mem_b2Wall4_support, dotProduct, Fin.sum_univ_two]
    rw [hset, intrinsicFrontier_polyhedralCone (p := ![2, -1]) _ _
      (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])] at hx
    obtain ⟨⟨h1, -⟩, a, ha, h2⟩ := hx
    obtain rfl := Finset.mem_singleton.1 ha
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, one_mul, zero_mul,
      add_zero] at h1 h2
    refine Set.mem_singleton_iff.2 (funext fun i => ?_)
    fin_cases i
    · exact h2
    · simp
      linarith
  · exact Set.mem_singleton_iff.2 (eq_zero_of_finrank_span_add_two hx h)

/-- On one wall only, the term of order `1` has the power of the wall function as coefficient. -/
theorem b2Diagram_isMultiplierBend {W : Wall b2B ℚ} (hW : W ∈ b2Diagram.walls)
    (hs : W.series = 1 + PowerSeries.X) {x : Fin 2 → ℝ} (hx : x ∈ W.support)
    (honly : ∀ W' ∈ b2Diagram.walls, x ∈ W'.support → W' = W) {m : Fin 2 → ℤ}
    (hm : dualNormalPairing b2d W.normal m ≠ 0) :
    b2Diagram.IsMultiplierBend b2d x 1 m ((dualNormalPairing b2d W.normal m).natAbs : ℚ)
      (m + wallExponent b2B W.normal) := by
  refine ⟨W.normal, fun W' hW' hx' => by rw [honly W' hW' hx'], 1, one_pos, by rw [one_smul], ?_,
    by simpa using hm⟩
  have hp : ∀ W' : Wall b2B ℚ, (W' ∈ b2Diagram.walls ∧ x ∈ W'.support ∧
      W'.NontrivialAt (1 * W.normal.degree)) = (W' ∈ ({W} : Set (Wall b2B ℚ))) :=
    fun W' => propext ⟨fun h => honly W' h.1 h.2.1, fun h => by
      obtain rfl : W' = W := h
      exact ⟨hW, hx, 1, one_pos, le_rfl, by simp [hs]⟩⟩
  rw [finprod_congr fun W' => finprod_congr_Prop (hp W') fun _ => rfl, finprod_mem_singleton, hs,
    coeff_one_add_X_pow, Nat.choose_one_right, one_mul]

/-- Example. The cluster scattering diagram of type `B₂`, with the multipliers `(1, 2)`, has bent
broken lines at every end point `Q` of the open first quadrant off the diagonal: for the exponent
`(-2, 0)` of `M°` one that takes the term `z ^ (-2, 2)` on the line `x₁ = 0`, and for `(0, -2)` one
that takes the term `2 z ^ (-2, -2)` on the line `x₂ = 0`, whose generator in `N°` is `(0, 2)`. -/
theorem exists_bent_line_b2Diagram {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1)
    (hQ : Q 0 ≠ Q 1) :
    b2Diagram.IsClusterDiagram b2d ∧
      (∃ γ : MultiplierBrokenLine b2Diagram b2d ![-2, 0] Q,
        γ.bends = [(-Q 0 / 2, 1, ![-2, 2])]) ∧
      ∃ γ : MultiplierBrokenLine b2Diagram b2d ![0, -2] Q,
        γ.bends = [(-Q 1 / 2, 2, ![-2, -2])] := by
  have hQs : Q ∉ b2Diagram.support := by
    rw [mem_support_iff]
    rintro ⟨W, rfl | rfl | rfl | rfl, hx⟩
    · exact hQ0.ne' ((mem_b2Wall1_support Q).1 hx)
    · exact hQ1.ne' ((mem_b2Wall2_support Q).1 hx)
    · linarith [((mem_b2Wall3_support Q).1 hx).1]
    · linarith [((mem_b2Wall4_support Q).1 hx).1]
  refine ⟨b2Diagram_isClusterDiagram, ⟨⟨[(-Q 0 / 2, 1, ![-2, 2])], by simp,
    (isMultiplierExponent_b2_iff _).2 (by simp), hasMultipliers_b2.1, hQs,
    List.pairwise_singleton _ _, by simpa using by linarith, ?_, fun t ht h => ?_⟩, rfl⟩,
    ⟨⟨[(-Q 1 / 2, 2, ![-2, -2])], by simp,
    (isMultiplierExponent_b2_iff _).2 (by simp), hasMultipliers_b2.1, hQs,
    List.pairwise_singleton _ _, by simpa using by linarith, ?_, fun t ht h => ?_⟩, rfl⟩⟩
  · rw [List.isChain_pair]
    refine ⟨fun h => by simpa using congrFun h 1, ?_⟩
    have hx : brokenPath ![-2, 0] [(-Q 0 / 2, (![-2, 2] : Fin 2 → ℤ))] Q (-Q 0 / 2) =
        ![0, Q 0 + Q 1] := by
      funext i
      fin_cases i
      · simp [brokenPath]
      · simp [brokenPath]
        ring
    have hp : dualNormalPairing b2d b2Wall1.normal ![-2, 0] = -1 :=
      (dualNormalPairing_b2 _).1.trans (by norm_num)
    have h := b2Diagram_isMultiplierBend (W := b2Wall1) (Or.inl rfl) rfl
      (x := ![0, Q 0 + Q 1]) ((mem_b2Wall1_support _).2 (by simp)) ?_ (m := ![-2, 0]) (by simp [hp])
    · rw [List.map_singleton, hx]
      have he : (![-2, 0] : Fin 2 → ℤ) + wallExponent b2B b2Wall1.normal = ![-2, 2] := by
        rw [show b2Wall1.normal = a2e 0 from rfl, b2_wallExponent]
        simp [a2e]
      rw [hp, he] at h
      simpa using h
    · rintro W (rfl | rfl | rfl | rfl) hW
      · rfl
      · have := (mem_b2Wall2_support _).1 hW
        simp at this
        linarith
      · have := ((mem_b2Wall3_support _).1 hW).1
        simp at this
        linarith
      · have := ((mem_b2Wall4_support _).1 hW).1
        simp at this
        linarith
  · have h' := b2Diagram_singularLocus_subset h
    have h0 := congrFun (Set.mem_singleton_iff.1 h') 0
    have h1 := congrFun (Set.mem_singleton_iff.1 h') 1
    by_cases hlt : t ≤ -Q 0 / 2
    · simp [brokenPath, hlt] at h0 h1
      linarith
    · simp [brokenPath, hlt] at h0 h1
      linarith
  · rw [List.isChain_pair]
    refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
    have hx : brokenPath ![0, -2] [(-Q 1 / 2, (![-2, -2] : Fin 2 → ℤ))] Q (-Q 1 / 2) =
        ![Q 0 - Q 1, 0] := by
      funext i
      fin_cases i <;> simp [brokenPath]
    have hp : dualNormalPairing b2d b2Wall2.normal ![0, -2] = -2 := (dualNormalPairing_b2 _).2.1
    have h := b2Diagram_isMultiplierBend (W := b2Wall2) (Or.inr (Or.inl rfl)) rfl
      (x := ![Q 0 - Q 1, 0]) ((mem_b2Wall2_support _).2 (by simp)) ?_ (m := ![0, -2]) (by simp [hp])
    · rw [List.map_singleton, hx]
      have he : (![0, -2] : Fin 2 → ℤ) + wallExponent b2B b2Wall2.normal = ![-2, -2] := by
        rw [show b2Wall2.normal = a2e 1 from rfl, b2_wallExponent]
        simp [a2e]
      rw [hp, he] at h
      simpa using h
    · have hne : Q 0 - Q 1 ≠ 0 := sub_ne_zero.2 hQ
      rintro W (rfl | rfl | rfl | rfl) hW
      · exact absurd (by simpa using (mem_b2Wall1_support _).1 hW) hne
      · rfl
      · exact absurd (by simpa using ((mem_b2Wall3_support _).1 hW).1) hne
      · exact absurd (by simpa using ((mem_b2Wall4_support _).1 hW).1) hne
  · have h' := b2Diagram_singularLocus_subset h
    have h0 := congrFun (Set.mem_singleton_iff.1 h') 0
    have h1 := congrFun (Set.mem_singleton_iff.1 h') 1
    refine hQ ?_
    by_cases hlt : t ≤ -Q 1 / 2
    · simp [brokenPath, hlt] at h0 h1
      linarith
    · simp [brokenPath, hlt] at h0 h1
      linarith

end TypeB2

end Cluster.MultiplierThetaSanity
