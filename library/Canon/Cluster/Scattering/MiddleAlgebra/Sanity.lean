import Canon.Cluster.Scattering.ClusterDiagram.Sanity
import Canon.Cluster.Scattering.MiddleAlgebra
import Canon.Cluster.Scattering.MultiplierTheta.Sanity
import Canon.Cluster.Scattering.PrincipalCoefficients
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.LineSumUnique
import Canon.Lemmas.Cluster.Scattering.Mutation.PositiveChamber
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.Cluster.Scattering.StructureConstants
import Canon.Lemmas.Cluster.Scattering.ThetaTranslation

/-!
# Tests for `Θ` and the structure constants of theta functions

The sum over the pairs of broken lines is the coefficient of the product of two theta functions;
structure constants are unique; general points exist near every point.  In type `A₁` with one
coefficient every exponent is in `Θ`, and `α((-2, 0), (2, 0), (0, 1)) = 2`,
`α((-1, 0), (-1, 0), (-2, 1)) = 0`, although the pairs at points on the other side of the wall
give `2`, and `ϑ_0` is the unit.  For every cluster scattering diagram with principal coefficients
the `Θ` may be tested at any one general point of `C⁺`, does not depend on the diagram, is stable
under translation by `N` and contains the exponents of the chamber; in type `A₁` it is all of
`M° ⊕ N`.  A line with a geometric series has infinitely many broken lines
on one side and finitely many on the other.
-/

namespace Cluster.MiddleAlgebraSanity

open Filter Topology
open Matrix WallSanity DiagramSanity ConsistentSanity ClassicalConsistentSanity BrokenLineSanity
  ClusterDiagramSanity MultiplierThetaSanity

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {p q r : ι → ℤ} {z : ι → ℝ}

omit [DecidableEq ι] in
/-- A structure constant is unique. -/
theorem hasStructureConstant_unique {c c' : k} (h : 𝔇.HasStructureConstant d p q r c)
    (h' : 𝔇.HasStructureConstant d p q r c') : c = c' := by
  obtain ⟨z, hz, hg⟩ := exists_linearIndependent_mem_nhds (h.and h')
  exact (hz.1 hg).2.symm.trans (hz.2 hg).2

omit [DecidableEq ι] in
/-- The exponents with finitely many lines are points of `M°`, among them `0`, and are antitone in
the set of base points;
without base points it is all of `M°`. -/
theorem finiteThetaExponents_basic (R R' : Set (ι → ℝ)) (hR : R ⊆ R') :
    𝔇.finiteThetaExponents d R ⊆ {m | IsMultiplierExponent d m} ∧
      (0 : ι → ℤ) ∈ 𝔇.finiteThetaExponents d R ∧
      𝔇.finiteThetaExponents d R' ⊆ 𝔇.finiteThetaExponents d R ∧
      𝔇.finiteThetaExponents d ∅ = {m | IsMultiplierExponent d m} := by
  refine ⟨fun m hm => hm.1, ⟨fun i => by simp, fun Q _ _ => ?_⟩,
    fun m hm => ⟨hm.1, fun Q hQ => hm.2 Q (hR hQ)⟩, ?_⟩
  · have := isEmpty_multiplierBrokenLine_zero (𝔇 := 𝔇) (d := d) (Q := Q)
    infer_instance
  · ext m
    exact ⟨fun hm => hm.1, fun hm => ⟨hm, fun Q hQ => absurd hQ (Set.notMem_empty Q)⟩⟩

/-- Finitely many terms of a theta function have a given exponent, and their coefficients add up
to the coefficient of the theta function. -/
theorem thetaTerm_fibre (m a : ι → ℤ) :
    ∃ h : {t : ThetaTerm 𝔇 d m z | t.exponent = a}.Finite,
      ∑ t ∈ h.toFinset, t.coeff = 𝔇.multiplierTheta d z m a := by
  classical
  by_cases hm : m = 0
  · subst hm
    have hE := isEmpty_multiplierBrokenLine_zero (𝔇 := 𝔇) (d := d) (Q := z)
    let u : ThetaTerm 𝔇 d (0 : ι → ℤ) z := Sum.inr ⟨rfl⟩
    have hu : ∀ t : ThetaTerm 𝔇 d (0 : ι → ℤ) z, t = u := fun t => by
      rcases t with t | t
      · exact (hE.false t).elim
      · rfl
    have hfin : {t : ThetaTerm 𝔇 d (0 : ι → ℤ) z | t.exponent = a}.Finite :=
      (Set.finite_singleton u).subset fun t _ => hu t
    refine ⟨hfin, ?_⟩
    rw [ScatteringDiagram.multiplierTheta, if_pos rfl]
    by_cases ha : a = 0
    · rw [if_pos ha, Finset.sum_eq_single u (fun t _ ht => absurd (hu t) ht)]
      · rfl
      · intro h
        exact absurd (hfin.mem_toFinset.2 ha.symm) h
    · rw [if_neg ha, Finset.sum_eq_zero]
      intro t ht
      rw [Set.Finite.mem_toFinset, hu t] at ht
      exact absurd (show (0 : ι → ℤ) = a from ht).symm ha
  · have hfin : {t : ThetaTerm 𝔇 d m z | t.exponent = a}.Finite := by
      refine ((finite_setOf_finalExponent_eq (𝔇 := 𝔇) (d := d) (m₀ := m) (Q := z) a).image
        Sum.inl).subset ?_
      rintro (t | t) ht
      · exact ⟨t, ht, rfl⟩
      · exact absurd t.down hm
    refine ⟨hfin, ?_⟩
    rw [multiplierTheta_eq_sum hm a]
    refine Eq.trans ?_ (Finset.sum_map _ ⟨Sum.inl, Sum.inl_injective⟩
      fun t : ThetaTerm 𝔇 d m z => ThetaTerm.coeff t)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    rcases t with t | t
    · simp [ThetaTerm.exponent]
    · exact absurd t.down hm

/-- Link. Where the exponents of the terms of `ϑ_{z, p}` lie in a finite set `E`, the pairs are
finitely many and their sum is the coefficient of `z ^ r` in the product `ϑ_{z, p} * ϑ_{z, q}`. -/
theorem pairs_sum_eq_product (E : Finset (ι → ℤ))
    (hE : ∀ t : ThetaTerm 𝔇 d p z, t.exponent ∈ E) :
    (𝔇.brokenLinePairs d z p q r).Finite ∧
      ∑ᶠ x ∈ 𝔇.brokenLinePairs d z p q r, x.1.coeff * x.2.coeff =
        ∑ a ∈ E, 𝔇.multiplierTheta d z p a * 𝔇.multiplierTheta d z q (r - a) := by
  classical
  choose hp hps using fun a => thetaTerm_fibre (𝔇 := 𝔇) (d := d) (z := z) p a
  choose hq hqs using fun a => thetaTerm_fibre (𝔇 := 𝔇) (d := d) (z := z) q a
  have hset : 𝔇.brokenLinePairs d z p q r =
      ↑(E.biUnion fun a => (hp a).toFinset ×ˢ (hq (r - a)).toFinset) := by
    ext x
    simp only [ScatteringDiagram.brokenLinePairs, Set.mem_ofPred_eq, Finset.coe_biUnion,
      Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_iUnion, Set.mem_prod, Finset.mem_coe,
      exists_prop]
    exact ⟨fun h => ⟨_, hE x.1, rfl, by rw [← h, add_sub_cancel_left]⟩,
      fun ⟨a, _, h1, h2⟩ => by rw [h1, h2, add_sub_cancel]⟩
  refine ⟨hset ▸ Finset.finite_toSet _, ?_⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_product, ← hps a, ← hqs (r - a), Finset.sum_mul_sum]
  · intro a _ b _ hab
    refine Finset.disjoint_left.2 fun x h1 h2 => hab ?_
    simp only [Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2
    exact h1.1.symm.trans h2.1

end General

section TypeA1

/-- The broken lines of type `A₁` for `d = 1` end with the exponents `m + j (0, 1)`, `j` at most
the absolute value of the first coordinate of `m`. -/
theorem a1_exponent (m : Fin 2 → ℤ) (Q : Fin 2 → ℝ)
    (γ : MultiplierBrokenLine a1Diagram 1 m Q) :
    ∃ j : ℕ, j ≤ (m 0).natAbs ∧ γ.finalExponent = m + j • ![0, 1] := by
  have hfe : (equivBrokenLine γ).finalExponent = γ.finalExponent := rfl
  rcases a1_final 1 (equivBrokenLine γ) with ⟨-, he, -⟩ | ⟨j, -, hb, he, -⟩
  · exact ⟨0, Nat.zero_le _, by simp [← hfe, he]⟩
  · refine ⟨j, ?_, by rw [← hfe, he]⟩
    by_contra hlt
    refine coeff_ne_zero_of_mem_bends (equivBrokenLine γ) (b := (Q 0 / m 0,
      (((1 : ℚˣ) ^ ((j : ℤ) * m 0) : ℚˣ) : ℚ) *
        PowerSeries.coeff j (wallFactor 1 (1 + PowerSeries.X) (m 0)), m + j • ![0, 1]))
      (by rw [hb]; exact List.mem_cons_self) ?_
    rw [wallFactor_one_units, coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Example. In type `A₁` every exponent has finitely many lines, for every set of base points. -/
theorem a1_finiteThetaExponents (R : Set (Fin 2 → ℝ)) :
    a1Diagram.finiteThetaExponents 1 R = Set.univ := by
  refine Set.eq_univ_of_forall fun m => ⟨(multipliers_one (B := a1B)).2.1 m, fun Q _ _ => ?_⟩
  refine Set.finite_univ_iff.1 (((Set.finite_le_nat (m 0).natAbs).biUnion fun j _ =>
    finite_setOf_finalExponent_eq (𝔇 := a1Diagram) (d := 1) (m₀ := m) (Q := Q)
      (m + j • ![0, 1])).subset ?_)
  intro γ _
  obtain ⟨j, hj, he⟩ := a1_exponent m Q γ
  exact Set.mem_biUnion hj he

/-- The theta functions of type `A₁` for `d = 1`. -/
theorem a1_multiplierTheta (Q : Fin 2 → ℝ) (m a : Fin 2 → ℤ) :
    a1Diagram.multiplierTheta 1 Q m a = a1Diagram.quantumTheta 1 Q m a := by
  rw [multiplierTheta_one]
  rfl

/-- A general point of the plane is off the wall of type `A₁`. -/
theorem general_apply_ne_zero {z : Fin 2 → ℝ} (hz : LinearIndependent ℚ z) : z 0 ≠ 0 :=
  hz.ne_zero 0

/-- Value. `α((-2, 0), (2, 0), (0, 1)) = 2`: the middle term of `(1 + z ^ (0, 1)) ^ 2`. -/
theorem a1_structureConstant_two :
    a1Diagram.HasStructureConstant 1 ![-2, 0] ![2, 0] ![0, 1] 2 := by
  refine Filter.Eventually.of_forall fun z hz => ?_
  have hE : ∀ t : ThetaTerm a1Diagram 1 ![-2, 0] z,
      t.exponent ∈ ({![-2, 0], ![-2, 1], ![-2, 2]} : Finset (Fin 2 → ℤ)) := by
    rintro (t | t)
    · obtain ⟨j, hj, he⟩ := a1_exponent _ _ t
      change t.finalExponent ∈ _
      simp at hj
      rw [he]
      interval_cases j <;> simp
    · exact absurd t.down (by simp)
  obtain ⟨hfin, hsum⟩ := pairs_sum_eq_product (q := ![2, 0]) (r := ![0, 1]) _ hE
  refine ⟨hfin, hsum.trans ?_⟩
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [a1_multiplierTheta]
  have h0 : (![-2, 0] : Fin 2 → ℤ) ≠ 0 := by simp
  have h2 : (![2, 0] : Fin 2 → ℤ) ≠ 0 := by simp
  rcases lt_or_gt_of_ne (general_apply_ne_zero hz) with hn | hp
  · have hd0 : 0 ≤ z 0 / (((![-2, 0] : Fin 2 → ℤ) 0 : ℤ) : ℝ) :=
      div_nonneg_of_nonpos hn.le (by simp)
    have hd2 : z 0 / (((![2, 0] : Fin 2 → ℤ) 0 : ℤ) : ℝ) < 0 :=
      div_neg_of_neg_of_pos hn (by simp)
    rw [a1_theta_of_div_nonneg 1 h0 hn.ne hd0, a1_theta_of_div_nonneg 1 h0 hn.ne hd0,
      a1_theta_of_div_nonneg 1 h0 hn.ne hd0,
      show (![0, 1] - ![-2, 0] : Fin 2 → ℤ) = ![2, 0] + 1 • ![0, 1] by simp,
      a1_theta_add_nsmul_of_div_neg 1 hd2 1]
    simp [wallFactor_one_units, coeff_one_add_X_pow]
  · obtain ⟨-, hm, -⟩ := a1_theta_neg_two hp
    rw [a1_theta_of_nonneg 1 h2 (by simp) hp, a1_theta_of_nonneg 1 h2 (by simp) hp,
      a1_theta_of_nonneg 1 h2 (by simp) hp, hm]
    simp [funext_iff, Fin.forall_fin_two]

/-- Value. `α((-1, 0), (-1, 0), (-2, 1)) = 0`: near `(-2, 1)` the theta function of `(-1, 0)` is
a monomial. On the other side of the wall the pairs give `2`, so the point has to be near. -/
theorem a1_structureConstant_zero :
    a1Diagram.HasStructureConstant 1 ![-1, 0] ![-1, 0] ![-2, 1] 0 ∧
      ∀ z : Fin 2 → ℝ, 0 < z 0 →
        ∑ᶠ x ∈ a1Diagram.brokenLinePairs 1 z ![-1, 0] ![-1, 0] ![-2, 1],
          x.1.coeff * x.2.coeff = 2 := by
  have hm : (![-1, 0] : Fin 2 → ℤ) ≠ 0 := by simp
  have hE : ∀ (z : Fin 2 → ℝ) (t : ThetaTerm a1Diagram 1 ![-1, 0] z),
      t.exponent ∈ ({![-1, 0], ![-1, 1]} : Finset (Fin 2 → ℤ)) := by
    intro z
    rintro (t | t)
    · obtain ⟨j, hj, he⟩ := a1_exponent _ _ t
      change t.finalExponent ∈ _
      simp at hj
      rw [he]
      interval_cases j <;> simp
    · exact absurd t.down hm
  refine ⟨?_, fun z hz => ?_⟩
  · have hU : {z : Fin 2 → ℝ | z 0 < 0} ∈ 𝓝 fun i => ((![-2, 1] : Fin 2 → ℤ) i : ℝ) :=
      (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (by simp)
    filter_upwards [hU] with z (hn : z 0 < 0) _
    obtain ⟨hfin, hsum⟩ := pairs_sum_eq_product (q := ![-1, 0]) (r := ![-2, 1]) _ (hE z)
    refine ⟨hfin, hsum.trans (Finset.sum_eq_zero fun a _ => ?_)⟩
    simp only [a1_multiplierTheta, a1_theta_neg_side 1 hn]
    by_cases ha : a = ![-1, 0]
    · subst ha
      simp
    · simp [ha]
  · rw [(pairs_sum_eq_product (q := ![-1, 0]) (r := ![-2, 1]) _ (hE z)).2,
      Finset.sum_pair (by simp)]
    simp only [a1_multiplierTheta, a1_theta_neg_one 1 hz]
    simp [funext_iff, Fin.forall_fin_two]
    norm_num

/-- `ϑ_0` is the unit in type `A₁`: `α(0, q, q) = 1` for `q = (-1, 0)`. -/
theorem a1_structureConstant_unit :
    a1Diagram.HasStructureConstant 1 0 ![-1, 0] ![-1, 0] 1 := by
  have hU : {z : Fin 2 → ℝ | z 0 < 0} ∈ 𝓝 fun i => ((![-1, 0] : Fin 2 → ℤ) i : ℝ) :=
    (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (by simp)
  filter_upwards [hU] with z (hn : z 0 < 0) _
  have hE : ∀ t : ThetaTerm a1Diagram 1 (0 : Fin 2 → ℤ) z,
      t.exponent ∈ ({0} : Finset (Fin 2 → ℤ)) := by
    rintro (t | t)
    · exact (isEmpty_multiplierBrokenLine_zero.false t).elim
    · simp [ThetaTerm.exponent]
  obtain ⟨hfin, hsum⟩ := pairs_sum_eq_product (q := ![-1, 0]) (r := ![-1, 0]) _ hE
  refine ⟨hfin, hsum.trans ?_⟩
  rw [Finset.sum_singleton, sub_zero, (multiplierTheta_defaults (m₀ := ![-1, 0]) 0).1]
  simp [a1_multiplierTheta, a1_theta_neg_side 1 hn]

end TypeA1

section Line

/-- The pairs for `p = 0`: the unit term and a line for `q` with final exponent `r`. -/
theorem pairs_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+}
    {z : ι → ℝ} {q r : ι → ℤ} (hq : q ≠ 0)
    (x : ThetaTerm 𝔇 d 0 z × ThetaTerm 𝔇 d q z) (hx : x ∈ 𝔇.brokenLinePairs d z 0 q r) :
    ∃ γ : MultiplierBrokenLine 𝔇 d q z,
      x = (Sum.inr ⟨rfl⟩, Sum.inl γ) ∧ γ.finalExponent = r := by
  obtain ⟨x | x, y | y⟩ := x
  · exact (isEmpty_multiplierBrokenLine_zero.false x).elim
  · exact (isEmpty_multiplierBrokenLine_zero.false x).elim
  · exact ⟨y, rfl, by
      simpa [ScatteringDiagram.brokenLinePairs, ThetaTerm.exponent] using hx⟩
  · exact absurd y.down hq

/-- Value. On the line `x₁ = 0`, near `q = (-1, 0)` the one pair is the unit and the straight
line: `α(0, q, q) = 1`. -/
theorem line_structureConstant_unit :
    lineDiagram.HasStructureConstant 1 0 ![-1, 0] ![-1, 0] 1 := by
  have hU : {z : Fin 2 → ℝ | z 0 < 0} ∈ 𝓝 fun i => ((![-1, 0] : Fin 2 → ℤ) i : ℝ) :=
    (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (by simp)
  filter_upwards [hU] with z (hn : z 0 < 0) _
  obtain ⟨hall, hex, -⟩ := lineDiagram_brokenLine_negOne z
  obtain ⟨γ₀, h₀⟩ := hex hn.ne
  have he : γ₀.finalExponent = ![-1, 0] ∧ γ₀.finalCoeff = 1 := by
    simp [MultiplierBrokenLine.finalExponent, MultiplierBrokenLine.finalCoeff, h₀]
  have hset : lineDiagram.brokenLinePairs 1 z 0 ![-1, 0] ![-1, 0] =
      {((Sum.inr ⟨rfl⟩, Sum.inl γ₀) :
        ThetaTerm lineDiagram 1 (0 : Fin 2 → ℤ) z × ThetaTerm lineDiagram 1 ![-1, 0] z)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨γ, rfl, -⟩ := pairs_zero_left (by simp) x hx
      rw [Set.mem_singleton_iff]
      have : γ = γ₀ := MultiplierBrokenLine.eq_of_bends
        (((hall γ).resolve_right fun h => (h.1.trans hn).false).trans h₀.symm)
      rw [this]
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      change (0 : Fin 2 → ℤ) + γ₀.finalExponent = ![-1, 0]
      rw [he.1, zero_add]
  rw [hset]
  refine ⟨Set.finite_singleton _, ?_⟩
  rw [finsum_mem_singleton]
  simp [ThetaTerm.coeff, he.2]

/-- Value. `α(0, (-1, 0), (-1, 1)) = 0`: near `(-1, 1)` the line for `(-1, 0)` does not bend,
while near `0`, on the other side, it does. -/
theorem line_structureConstant_unit_bent :
    lineDiagram.HasStructureConstant 1 0 ![-1, 0] ![-1, 1] 0 := by
  have hU : {z : Fin 2 → ℝ | z 0 < 0} ∈ 𝓝 fun i => ((![-1, 1] : Fin 2 → ℤ) i : ℝ) :=
    (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (by simp)
  filter_upwards [hU] with z (hn : z 0 < 0) _
  have hset : lineDiagram.brokenLinePairs 1 z 0 ![-1, 0] ![-1, 1] = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨γ, -, hγ⟩ := pairs_zero_left (by simp) x hx
    rcases (lineDiagram_brokenLine_negOne z).1 γ with h | ⟨h, -⟩
    · simp [MultiplierBrokenLine.finalExponent, h] at hγ
    · exact (h.trans hn).false
  rw [hset]
  exact ⟨Set.finite_empty, finsum_mem_empty⟩

/-- Value. `α(0, (-1, 0), 0) = 0`: the theta function of `(-1, 0)` has no constant term, for
only that of `0` has the term `1`. -/
theorem line_structureConstant_no_constant :
    lineDiagram.HasStructureConstant 1 0 ![-1, 0] 0 0 := by
  refine Filter.Eventually.of_forall fun z _ => ?_
  have hset : lineDiagram.brokenLinePairs 1 z 0 ![-1, 0] 0 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨γ, -, hγ⟩ := pairs_zero_left (by simp) x hx
    rcases (lineDiagram_brokenLine_negOne z).1 γ with h | ⟨-, h⟩ <;>
      simp [MultiplierBrokenLine.finalExponent, h] at hγ
  rw [hset]
  exact ⟨Set.finite_empty, finsum_mem_empty⟩

/-- Non-example. With the geometric series as function `(-1, 0)` has finitely many lines at
the general points of the negative side and infinitely many at those of the positive side. -/
theorem geometric_finiteThetaExponents :
    (![-1, 0] : Fin 2 → ℤ) ∉ geometricLineDiagram.finiteThetaExponents 1 {Q | 0 < Q 0} ∧
      (![-1, 0] : Fin 2 → ℤ) ∈ geometricLineDiagram.finiteThetaExponents 1 {Q | Q 0 < 0} := by
  refine ⟨fun h => ?_, isMultiplierExponent_one_fin_two _, fun Q hQ _ =>
    geometricLineDiagram_finite hQ⟩
  obtain ⟨Q, hQ, hgen⟩ := exists_linearIndependent_mem_nhds (y := ![1, 0])
    ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds
      (show (0 : ℝ) < (![1, 0] : Fin 2 → ℝ) 0 by simp))
  exact geometricLineDiagram_not_finite hQ (h.2 Q hQ hgen)

/-- With the geometric series `(-1, 0)` has infinitely many lines at some general point, although
at some of them only one line ends. -/
theorem geometric_notMem_univ :
    (![-1, 0] : Fin 2 → ℤ) ∉ geometricLineDiagram.finiteThetaExponents 1 Set.univ := fun h =>
  geometric_finiteThetaExponents.1 ((finiteThetaExponents_basic _ _ (Set.subset_univ _)).2.2.1 h)

/-- `Θ` is the set of the exponents finite at the general points of `C⁺`, a condition that is none
of the nearby ones: with the geometric series `(1, 0)` has finitely many lines at the general points
of `C⁺` and infinitely many at some others, and `(-1, 0)` has infinitely many there. -/
theorem thetaIndexSet_chamber_geometric :
    (∀ {B : Matrix (Fin 1) (Finset.univ : Finset (Fin 1)) ℤ}
      {𝔇 : ScatteringDiagram (principalCoefficientMatrix B 1) ℚ}
      (h : 𝔇.IsClusterDiagram (Sum.elim 1 1)),
      𝔇.thetaIndexSet h = 𝔇.chamberThetaExponents (Sum.elim 1 1)) ∧
    (![1, 0] : Fin 2 → ℤ) ∈ geometricLineDiagram.chamberThetaExponents 1 ∧
      (![1, 0] : Fin 2 → ℤ) ∉ geometricLineDiagram.finiteThetaExponents 1 Set.univ ∧
      (![-1, 0] : Fin 2 → ℤ) ∉ geometricLineDiagram.chamberThetaExponents 1 := by
  refine ⟨fun _ => rfl, ?_⟩
  have hsub : ∀ Q ∈ interior (positiveChamber (Finset.univ : Finset (Fin 2))),
      (0 : ℝ) < Q 0 := fun Q hQ => by
    have h0 : Q ∈ interior ((fun x : Fin 2 → ℝ => x 0) ⁻¹' Set.Ici 0) :=
      interior_mono (s := positiveChamber Finset.univ) (fun x hx => hx 0 (Finset.mem_univ 0)) hQ
    rwa [← (isOpenMap_eval (0 : Fin 2)).preimage_interior_eq_interior_preimage (continuous_apply 0),
      interior_Ici] at h0
  refine ⟨⟨isMultiplierExponent_one_fin_two _, fun Q hQ _ => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have hnil : ∀ γ : MultiplierBrokenLine geometricLineDiagram 1 ![1, 0] Q, γ.bends = [] := by
      intro γ
      by_contra hne
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
      have hm : ∀ c ∈ γ.bends, c.2.2 0 = 1 := by
        intro c hc
        refine List.IsChain.cons_induction (fun a : ℝ × ℚ × (Fin 2 → ℤ) => a.2.2 0 = 1) _
          γ.bend_rule ?_ (by simp) c hc
        rintro x y ⟨-, h⟩ hx
        obtain ⟨W, j, hW, -, -, -, hy, -⟩ := exists_wall_of_isMultiplierBend h
        rw [show W.normal = lineNormal by rw [show W = geometricLineWall from hW]; rfl,
          wallExponent_lineNormal] at hy
        simp [hy, hx]
      obtain ⟨a, -, -, hbend⟩ := exists_rel_of_isChain_cons γ.bend_rule hb
      obtain ⟨W, -, hW, hx, -⟩ := exists_wall_of_isMultiplierBend hbend
      have hx0 : brokenPath ![1, 0] (γ.bends.map fun c => (c.1, c.2.2)) Q b.1 0 = 0 :=
        (geometricLineDiagram_support.1 _).1 (Set.mem_biUnion hW hx)
      rw [Cluster.brokenPath_coord _ _ _ _ 0 fun c hc => by
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        simpa using hm c' hc'] at hx0
      simp at hx0
      linarith [γ.times_neg b hb, hsub Q hQ]
    have : Subsingleton (MultiplierBrokenLine geometricLineDiagram 1 ![1, 0] Q) :=
      ⟨fun γ δ => MultiplierBrokenLine.eq_of_bends ((hnil γ).trans (hnil δ).symm)⟩
    infer_instance
  · obtain ⟨Q, hQ, hgen⟩ := exists_linearIndependent_mem_nhds (y := ![-1, 0])
      ((isOpen_lt (continuous_apply 0) continuous_const).mem_nhds
        (show (![-1, 0] : Fin 2 → ℝ) 0 < 0 by simp))
    exact geometricLineDiagram_not_finite_pos hQ (h.2 Q trivial hgen)
  · have hnhds : (positiveChamber (Finset.univ : Finset (Fin 2)) : Set (Fin 2 → ℝ)) ∈
        𝓝 (fun _ => (1 : ℝ)) :=
      mem_of_superset (set_pi_mem_nhds (Set.toFinite Set.univ)
        fun _ _ => Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)) fun x hx j _ => le_of_lt (hx j trivial)
    obtain ⟨Q, hQ, hgen⟩ := exists_linearIndependent_mem_nhds (y := fun _ => (1 : ℝ))
      (interior_mem_nhds.2 hnhds)
    exact geometricLineDiagram_not_finite (hsub Q hQ) (h.2 Q hQ hgen)

end Line

section Principal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates at exchangeable indices are positive inside the positive chamber. -/
theorem pos_of_mem_interior_positiveChamber {Q : ι → ℝ} (hQ : Q ∈ interior (positiveChamber ex))
    {i : ι} (hi : i ∈ ex) : 0 < Q i := by
  have hsub : (positiveChamber ex : Set (ι → ℝ)) ⊆ (fun x : ι → ℝ => x i) ⁻¹' Set.Ici 0 :=
    fun x hx => hx i hi
  have h : Q ∈ interior ((fun x : ι → ℝ => x i) ⁻¹' Set.Ici 0) := interior_mono hsub hQ
  rwa [← (isOpenMap_eval i).preimage_interior_eq_interior_preimage (continuous_apply i),
    interior_Ici] at h

omit [DecidableEq ι] in
/-- A point with coordinates independent over `ℚ` is on no rational hyperplane. -/
theorem isGenericOn_zero_general {Q : ι → ℝ} (hQ : LinearIndependent ℚ Q) : IsGenericOn 0 Q :=
  isGenericOn_zero fun c hc h0 => hc (funext fun i => Int.cast_injective (α := ℚ) (by
    simpa using Fintype.linearIndependent_iff.1 hQ (fun i => (c i : ℚ))
      (by simpa [intPairing, dotProduct, Rat.smul_def] using h0) i))

variable {B : Matrix ι ex ℤ} {d : ι → ℕ+}
variable {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) ℚ}

/-- Behind a general point the sums over broken lines are the coefficients of a transported
series. -/
theorem lineSum_eq_coeff (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {base Q : ι ⊕ ι → ℝ}
    (hbase : IsGenericOn 0 base) (hQ : IsGenericOn 0 Q) (m : ι ⊕ ι → ℤ)
    (ν : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) →₀ ℕ) :
    (𝔇.rescale (Sum.elim d d)).lineSum 1 m Q ν = MvPowerSeries.coeff ν (thetaTransport
      (principalCoefficientMatrix B d) 1 (𝔇.rescale (Sum.elim d d)).wallFunctionAt m base Q) :=
  ScatteringDiagram.lineSum_eq_coeff_thetaTransport h.skew (h.isConsistentFamily_rescale h.skew)
    hbase (hQ.isArrivalPoint _) hQ (hQ.isBehind_self _ _)

/-- The condition may be tested at one general point: with finitely many broken lines at some
general point of the interior of `C⁺` there are finitely many at all of them. -/
theorem thetaIndexSet_eq_some (h : 𝔇.IsClusterDiagram (Sum.elim d d)) :
    𝔇.thetaIndexSet h =
      {m | IsMultiplierExponent (Sum.elim d d) m ∧
        ∃ Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl)),
          LinearIndependent ℚ Q ∧ Finite (MultiplierBrokenLine 𝔇 (Sum.elim d d) m Q)} := by
  have hinj := wallExponent_principal_injective B d
  ext m
  refine ⟨fun hm => ⟨hm.1, ?_⟩, fun ⟨hm, Q₀, hQ₀, hg₀, hfin⟩ => ⟨hm, fun Q hQ hg => ?_⟩⟩
  · have hnhds : (positiveChamber (ex.map Function.Embedding.inl) : Set (ι ⊕ ι → ℝ)) ∈
        𝓝 (fun _ => (1 : ℝ)) :=
      mem_of_superset (set_pi_mem_nhds (Set.toFinite Set.univ)
        fun _ _ => Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)) fun x hx j _ => le_of_lt (hx j trivial)
    obtain ⟨Q, hQ, hg⟩ := exists_linearIndependent_mem_nhds (y := fun _ => (1 : ℝ))
      (interior_mem_nhds.2 hnhds)
    exact ⟨Q, hQ, hg, hm.2 Q hQ hg⟩
  · have hQ₀' := isGenericOn_zero_general hg₀
    have hQ' := isGenericOn_zero_general hg
    rw [h.finite_iff_finite_support_lineSum hinj hQ' hm]
    rw [h.finite_iff_finite_support_lineSum hinj hQ₀' hm] at hfin
    rwa [show (𝔇.rescale (Sum.elim d d)).lineSum 1 m Q =
      (𝔇.rescale (Sum.elim d d)).lineSum 1 m Q₀ from funext fun ν => by
        rw [lineSum_eq_coeff h hQ₀' hQ', lineSum_eq_coeff h hQ₀' hQ₀',
          (h.isConsistentFamily_rescale h.skew).coeff_thetaTransport_eq_of_pos h.skew hQ₀' hQ₀'
            (fun i hi => pos_of_mem_interior_positiveChamber hQ₀ hi) hQ'
            fun i hi => pos_of_mem_interior_positiveChamber hQ hi]]

/-- Example. With principal coefficients the exponents of the positive chamber are in its `Θ`. -/
theorem dualBasisPoint_mem_thetaIndexSet (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    {a : ι ⊕ ι → ℤ} (ha : ∀ i ∈ ex, 0 ≤ a (Sum.inl i)) :
    dualBasisPoint (Sum.elim d d) a ∈ 𝔇.thetaIndexSet h := by
  refine ⟨isMultiplierExponent_dualBasisPoint _ a, fun Q hQ hg => ?_⟩
  have hQ' := isGenericOn_zero_general hg
  rw [h.finite_iff_finite_support_lineSum (wallExponent_principal_injective B d) hQ'
    (isMultiplierExponent_dualBasisPoint _ a)]
  refine (Set.finite_singleton 0).subset fun ν hν => by_contra fun h0 => hν ?_
  have ha' : ∀ i ∈ ex.map Function.Embedding.inl, 0 ≤ a i := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact ha j hj
  rw [lineSum_eq_coeff h hQ' hQ', (h.isConsistentFamily_rescale h.skew).coeff_thetaTransport_of_pos
    (m := dualBasisPoint (Sum.elim d d) a) h.skew hQ' hQ'
    (fun i hi => pos_of_mem_interior_positiveChamber hQ hi)
    fun i hi => mul_nonneg (Int.natCast_nonneg _) (ha' i hi),
    if_neg (show ν ≠ 0 from h0)]

/-- `Θ` does not depend on the diagram that represents the cluster diagram. -/
theorem thetaIndexSet_eq_of_isClusterDiagram
    {𝔇' : ScatteringDiagram (principalCoefficientMatrix B d) ℚ}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) (h' : 𝔇'.IsClusterDiagram (Sum.elim d d)) :
    𝔇.thetaIndexSet h = 𝔇'.thetaIndexSet h' := by
  have hinj := wallExponent_principal_injective B d
  ext m
  refine and_congr_right fun hm => forall₃_congr fun Q _ hQ => ?_
  have hQ' := isGenericOn_zero_general hQ
  rw [h.finite_iff_finite_support_lineSum hinj hQ' hm,
    h'.finite_iff_finite_support_lineSum hinj hQ' hm]
  refine iff_of_eq (congrArg (fun f => Set.Finite (Function.support f)) (funext fun ν => ?_))
  rw [← ScatteringDiagram.coeff_lineSeries, ← ScatteringDiagram.coeff_lineSeries,
    h.lineSeries_eq h' m hQ']

/-- `Θ` is stable under the translations by `N`. -/
theorem thetaIndexSet_add_translation (h : 𝔇.IsClusterDiagram (Sum.elim d d)) (g : ι ⊕ ι → ℤ)
    (n : ι → ℤ) :
    dualBasisPoint (Sum.elim d d) g ∈ 𝔇.thetaIndexSet h ↔
      dualBasisPoint (Sum.elim d d) (g + Sum.elim (0 : ι → ℤ) n) ∈ 𝔇.thetaIndexSet h := by
  have hinj := wallExponent_principal_injective B d
  have hadd : dualBasisPoint (Sum.elim d d) (g + Sum.elim (0 : ι → ℤ) n) =
      dualBasisPoint (Sum.elim d d) g + dualBasisPoint (Sum.elim d d) (Sum.elim (0 : ι → ℤ) n) :=
    map_add (dualBasisHom _) _ _
  refine and_congr (iff_of_true (isMultiplierExponent_dualBasisPoint _ _)
    (isMultiplierExponent_dualBasisPoint _ _)) (forall₃_congr fun Q _ hQ => ?_)
  have hQ' := isGenericOn_zero_general hQ
  rw [h.finite_iff_finite_support_lineSum hinj hQ' (isMultiplierExponent_dualBasisPoint _ _),
    h.finite_iff_finite_support_lineSum hinj hQ' (isMultiplierExponent_dualBasisPoint _ _)]
  refine iff_of_eq (congrArg (fun f => Set.Finite (Function.support f)) (funext fun ν => ?_))
  rw [← ScatteringDiagram.coeff_lineSeries, ← ScatteringDiagram.coeff_lineSeries, hadd,
    ScatteringDiagram.lineSeries_add_of_wallHeight_eq_zero h.skew
      (h.isConsistentFamily_rescale h.skew) (fun p => wallHeight_dualBasisPoint_inr p n) _ hQ']

/-- The initial wall of type `A₁` with principal coefficients. -/
noncomputable def principalA1Wall :
    Wall (principalCoefficientMatrix (0 : Matrix (Fin 1) (Finset.univ : Finset (Fin 1)) ℤ)
      (1 : Fin 1 → ℕ+)) ℚ :=
  mkWall _ (principalCoefficientMatrix_skew (fun i j => by simp))
    (principalCoefficientMatrix_mulVec_injective _ _)
    (Finsupp.single ⟨Sum.inl 0, by simp⟩ 1) ∅ (1 + PowerSeries.X)
    (gcd_single_one _) (by simp) 0 (by simp [wallHyperplane, intPairing]) (by simp)

/-- The diagram of type `A₁` with principal coefficients: the initial wall. -/
noncomputable def principalA1 :
    ScatteringDiagram (principalCoefficientMatrix
      (0 : Matrix (Fin 1) (Finset.univ : Finset (Fin 1)) ℤ) (1 : Fin 1 → ℕ+)) ℚ :=
  ofFinite {principalA1Wall} (Set.toFinite _)

/-- It is a cluster diagram. -/
theorem principalA1_isClusterDiagram :
    principalA1.IsClusterDiagram (Sum.elim (1 : Fin 1 → ℕ+) 1) := by
  rw [show Sum.elim (1 : Fin 1 → ℕ+) 1 = 1 from funext fun i => by cases i <;> rfl]
  refine (isClusterDiagram_one_iff _).2 (isQuantumClusterDiagram_of_walls_eq_singleton _ 1
    (W := principalA1Wall) (j := ⟨Sum.inl 0, by simp⟩) rfl
    ⟨rfl, by simp [principalA1Wall, mkWall], rfl⟩ fun j => Subtype.ext ?_)
  obtain ⟨a, -, ha⟩ := Finset.mem_map.1 j.2
  simp [← ha, Fin.fin_one_eq_zero a]

/-- Example. In type `A₁` with principal coefficients every exponent of `M° ⊕ N` is in `Θ`, also
those outside the positive chamber: a line bends once at most, on the hyperplane of the initial
wall. -/
theorem a1_thetaIndexSet (g : Fin 1 ⊕ Fin 1 → ℤ) :
    dualBasisPoint (Sum.elim (1 : Fin 1 → ℕ+) 1) g ∈
      principalA1.thetaIndexSet principalA1_isClusterDiagram := by
  refine ⟨isMultiplierExponent_dualBasisPoint _ g, fun Q hQ hg => ?_⟩
  set m := dualBasisPoint (Sum.elim (1 : Fin 1 → ℕ+) 1) g
  set n := principalA1Wall.normal
  set p := wallExponent (principalCoefficientMatrix
    (0 : Matrix (Fin 1) (Finset.univ : Finset (Fin 1)) ℤ) (1 : Fin 1 → ℕ+)) n
  set h₀ := (dualNormalPairing (Sum.elim (1 : Fin 1 → ℕ+) 1) n m).natAbs
  have hp : p (Sum.inl 0) = 0 := by
    simp [p, wallExponent, principalCoefficientMatrix, Matrix.mulVec, dotProduct]
  have hQ0 : Q (Sum.inl 0) ≠ 0 := hg.ne_zero _
  refine Set.finite_univ_iff.1 (((Set.finite_le_nat h₀).biUnion fun j _ =>
    finite_setOf_finalExponent_eq (𝔇 := principalA1) (d := Sum.elim (1 : Fin 1 → ℕ+) 1)
      (m₀ := m) (Q := Q) (m + j • p)).subset ?_)
  intro γ _
  have hm : ∀ b ∈ γ.bends, b.2.2 (Sum.inl 0) = m (Sum.inl 0) := by
    intro b hb
    refine List.IsChain.cons_induction
      (fun a : ℝ × ℚ × (Fin 1 ⊕ Fin 1 → ℤ) => a.2.2 (Sum.inl 0) = m (Sum.inl 0)) _
      γ.bend_rule ?_ rfl b hb
    rintro x y ⟨-, h⟩ hx
    obtain ⟨W, j, hW, -, -, -, hy, -⟩ := exists_wall_of_isMultiplierBend h
    obtain rfl : W = principalA1Wall := hW
    simp [hy, hx, p, n, hp]
  have htime : ∀ b ∈ γ.bends, b.1 * (m (Sum.inl 0) : ℝ) = Q (Sum.inl 0) := by
    intro b hb
    obtain ⟨a, -, -, h⟩ := exists_rel_of_isChain_cons γ.bend_rule hb
    obtain ⟨W, -, hW, hx, -⟩ := exists_wall_of_isMultiplierBend h
    obtain rfl : W = principalA1Wall := hW
    have hw : wallNormal principalA1Wall.normal = Pi.single (Sum.inl 0) 1 := by
      funext i
      rcases i with i | i <;> obtain rfl := Fin.fin_one_eq_zero i
      · rw [show wallNormal principalA1Wall.normal (Sum.inl 0) = _ from
          wallNormal_apply_coe _ ⟨Sum.inl 0, by simp⟩]
        simp [principalA1Wall, mkWall]
      · simp [principalA1Wall, mkWall, wallNormal]
    simp [principalA1Wall, mkWall] at hx
    change intPairing (wallNormal principalA1Wall.normal) _ = 0 at hx
    rw [hw] at hx
    simp [intPairing, dotProduct, Pi.single_apply] at hx
    rw [brokenPath_coord m (γ.bends.map fun b => (b.1, b.2.2)) Q b.1 (Sum.inl 0) fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact hm c' hc'] at hx
    linarith
  cases hb : γ.bends with
  | nil =>
    refine Set.mem_biUnion (x := 0) (show 0 ≤ h₀ from Nat.zero_le _) ?_
    simp [MultiplierBrokenLine.finalExponent, hb]
  | cons b l =>
    have hbm : b ∈ γ.bends := by simp [hb]
    have hne : (m (Sum.inl 0) : ℝ) ≠ 0 := fun h => hQ0 (by rw [← htime b hbm, h, mul_zero])
    obtain rfl : l = [] := by
      cases l with
      | nil => rfl
      | cons c l' =>
        exfalso
        have hinc := γ.times_increasing
        rw [hb, List.pairwise_cons] at hinc
        have h1 := hinc.1 c List.mem_cons_self
        have h2 := mul_right_cancel₀ hne ((htime b hbm).trans (htime c (by simp [hb])).symm)
        linarith
    have hrule := γ.bend_rule
    rw [hb, List.isChain_pair] at hrule
    obtain ⟨W, j, hW, hx, hj, -, hmj, hcj⟩ := exists_wall_of_isMultiplierBend hrule.2
    obtain rfl : W = principalA1Wall := hW
    refine Set.mem_biUnion (x := j) ?_ (by simp [MultiplierBrokenLine.finalExponent, hb, hmj, p, n])
    by_contra hlt
    have hW' : ∀ W' : Wall _ ℚ, (W' ∈ principalA1.walls ∧ _ ∈ W'.support ∧
        W'.NontrivialAt (j * principalA1Wall.normal.degree)) =
        (W' ∈ ({principalA1Wall} : Set (Wall _ ℚ))) :=
      fun W' => propext ⟨fun h => h.1, fun h => by
        obtain rfl : W' = principalA1Wall := h
        exact ⟨rfl, hx, 1, one_pos, Nat.mul_le_mul_right _ hj,
          by simp [principalA1Wall, mkWall]⟩⟩
    obtain ⟨-, -, -, -, -, -, hc'⟩ := hrule.2
    refine hc' ?_
    rw [hcj, finprod_congr fun W' => finprod_congr_Prop (hW' W') fun _ => rfl,
      finprod_mem_singleton, show principalA1Wall.series = 1 + PowerSeries.X from rfl, one_mul,
      coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt (show h₀ < j from Nat.lt_of_not_le hlt)]
    simp

/-- Example. For every cluster diagram of type `A₁` with principal coefficients `Θ` is all of
`M° ⊕ N`, also outside the positive chamber. -/
theorem rank_one_thetaIndexSet
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (0 : Matrix (Fin 1) (Finset.univ : Finset (Fin 1)) ℤ) (1 : Fin 1 → ℕ+)) ℚ}
    (h : 𝔇.IsClusterDiagram (Sum.elim (1 : Fin 1 → ℕ+) 1)) (g : Fin 1 ⊕ Fin 1 → ℤ) :
    dualBasisPoint (Sum.elim (1 : Fin 1 → ℕ+) 1) g ∈ 𝔇.thetaIndexSet h := by
  rw [thetaIndexSet_eq_of_isClusterDiagram h principalA1_isClusterDiagram]
  exact a1_thetaIndexSet g

/-- Non-example. For the multipliers `(1, 2)` a point with odd first coordinate is outside `M° ⊕ N`
and so outside `Θ`. -/
theorem b2_notMem_thetaIndexSet {ex : Finset (Fin 2)} {B : Matrix (Fin 2) ex ℤ}
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix B ![1, 2]) ℚ}
    (h : 𝔇.IsClusterDiagram (Sum.elim ![1, 2] ![1, 2])) :
    (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 2 → ℤ) ∉ 𝔇.thetaIndexSet h := fun hm => by
  have hD : multiplierLcm (Sum.elim ![1, 2] ![1, 2] : Fin 2 ⊕ Fin 2 → ℕ+) = 2 := by decide
  have := hm.1 (Sum.inl 0)
  simp [hD] at this

end Principal

end Cluster.MiddleAlgebraSanity
