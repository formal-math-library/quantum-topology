/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Scattering.MultiplierTheta
import Canon.Lemmas.Cluster.Scattering.LinePolynomial

/-!
# Rescaling a diagram with multipliers

For fixed data with multipliers `d` a wall with normal `n` and function `f` acts on `z ^ m`,
`m ∈ M°`, as the wall with the function `f ^ (c / D)` acts at the parameter `1`, where `c` is the
multiplier of `n` and `D` the least common multiple of the `d i`.  The diagram of these walls is
consistent at the parameter `1` on all exponents, and has the broken lines and theta functions of
the diagram with multipliers.

## Main definitions

* `Cluster.Wall.rescale`, `Cluster.ScatteringDiagram.rescale`.

## Main statements

* `Cluster.ScatteringDiagram.IsConsistent.isQuantumConsistent_rescale`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.exists_eq_rescale_of_isIncoming`;
* `Cluster.ScatteringDiagram.multiplierTheta_eq_quantumTheta_rescale`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The least common multiple of the multipliers is not zero. -/
theorem multiplierLcm_ne_zero (d : ι → ℕ+) : multiplierLcm d ≠ 0 :=
  fun h => by
    obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.1 h
    exact (d i).pos.ne' hi

omit [Fintype ι] in
/-- The multiplier of a normal is not zero. -/
theorem normalMultiplier_ne_zero (d : ι → ℕ+) (n : ex →₀ ℕ) : normalMultiplier d n ≠ 0 :=
  fun h => by
    obtain ⟨j, -, hj⟩ := Finset.lcm_eq_zero_iff.1 h
    exact (Nat.div_pos (Nat.gcd_le_right _ (d j).pos) (Nat.gcd_pos_of_pos_right _ (d j).pos)).ne' hj

omit [Fintype ι] in
/-- The multiplier puts the normal in `N°`. -/
theorem dvd_normalMultiplier_mul (d : ι → ℕ+) (n : ex →₀ ℕ) (j : ex) :
    (d j : ℕ) ∣ normalMultiplier d n * n j := by
  have h : (d j : ℕ) / (n j).gcd (d j) ∣ normalMultiplier d n :=
    Finset.dvd_lcm (f := fun j : ex => (d j : ℕ) / (n j).gcd (d j)) (Finset.mem_univ j)
  refine Dvd.dvd.trans ?_ (Nat.mul_dvd_mul h dvd_rfl)
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (n j) (d j)
  refine ⟨a, ?_⟩
  calc (d j : ℕ) / (n j).gcd (d j) * n j = (d j : ℕ) / (n j).gcd (d j) * ((n j).gcd (d j) * a) :=
        congrArg _ ha
    _ = (d j : ℕ) * a := by rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

/-- The pairing with the generator of `N°` on the ray of a normal is exact on `M°`. -/
theorem lcm_mul_dualNormalPairing (d : ι → ℕ+) (n : ex →₀ ℕ) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) :
    (multiplierLcm d : ℤ) * dualNormalPairing d n m =
      (normalMultiplier d n : ℤ) * wallHeight n m := by
  refine Int.mul_ediv_cancel' ?_
  rw [show wallHeight n m = ∑ j : ex, m j * (n j : ℤ) from dotProduct_wallNormal_eq n m,
    Finset.mul_sum]
  refine Finset.dvd_sum fun j _ => ?_
  obtain ⟨a, ha⟩ := dvd_normalMultiplier_mul d n j
  have ha' : (normalMultiplier d n : ℤ) * (n j : ℤ) = (d j : ℕ) * (a : ℤ) := by exact_mod_cast ha
  rw [show (normalMultiplier d n : ℤ) * (m j * (n j : ℤ)) = (a : ℤ) * ((d j : ℕ) * m j) by
    linear_combination (m j) * ha']
  exact (hm j).mul_left _

variable {B : Matrix ι ex ℤ}

/-- Crossings keep the exponents in `M°`. -/
theorem HasMultipliers.add_wallExponent {d : ι → ℕ+} (hB : HasMultipliers B d) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) (ν : ex →₀ ℕ) :
    IsMultiplierExponent d (m + wallExponent B ν) := by
  intro i
  rw [Pi.add_apply, mul_add]
  refine dvd_add (hm i) ?_
  simp only [wallExponent, Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_assoc]
  exact (hB i j).1.mul_right _

/-- Multiples of the least common multiple lie in `M°`. -/
theorem isMultiplierExponent_lcm_smul (d : ι → ℕ+) (m : ι → ℤ) :
    IsMultiplierExponent d ((multiplierLcm d : ℤ) • m) :=
  fun i => ⟨(d i : ℕ) * m i, by rw [Pi.smul_apply, smul_eq_mul]; ring⟩

variable {k : Type*} [Field k] [CharZero k]

/-- The exponent `c / D` of a normal. -/
def rescaleExponent (d : ι → ℕ+) (n : ex →₀ ℕ) : ℚ :=
  (normalMultiplier d n : ℚ) / (multiplierLcm d : ℚ)

/-- The power `f ^ (c / D)` to a multiple of the height on `M°`. -/
theorem ratPower_rescale_pow (d : ι → ℕ+) (n : ex →₀ ℕ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) {m : ι → ℤ} (hm : IsMultiplierExponent d m) :
    ratPower f (rescaleExponent d n) ^ (wallHeight n m).natAbs =
      f ^ (dualNormalPairing d n m).natAbs := by
  have h := congrArg Int.natAbs (lcm_mul_dualNormalPairing d n hm)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  rw [← ratPower_mul_natCast hf, ← ratPower_natCast hf]
  congr 1
  rw [rescaleExponent, div_mul_eq_mul_div,
    div_eq_iff (Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d))]
  exact_mod_cast (h.symm.trans (mul_comm _ _))

/-- The wall with the function `f ^ (c / D)`. -/
def Wall.rescale (d : ι → ℕ+) (W : Wall B k) : Wall B k :=
  { W with
    series := ratPower W.series (rescaleExponent d W.normal)
    series_constantCoeff := constantCoeff_ratPower W.series_constantCoeff _ }

@[simp]
theorem Wall.rescale_normal (d : ι → ℕ+) (W : Wall B k) : (W.rescale d).normal = W.normal := rfl

@[simp]
theorem Wall.rescale_support (d : ι → ℕ+) (W : Wall B k) : (W.rescale d).support = W.support := rfl

/-- The function of a rescaled wall. -/
theorem Wall.rescale_series (d : ι → ℕ+) (W : Wall B k) :
    (W.rescale d).series = ratPower W.series (rescaleExponent d W.normal) := rfl

/-- Rescaling loses no information. -/
theorem Wall.rescale_injective (d : ι → ℕ+) :
    Function.Injective (Wall.rescale (B := B) (k := k) d) := by
  intro W W' h
  obtain ⟨s, n, f, hs, hi, hp, hc, hpo, hd⟩ := W
  obtain ⟨s', n', f', hs', hi', hp', hc', hpo', hd'⟩ := W'
  simp only [Wall.rescale, Wall.mk.injEq] at h ⊢
  obtain ⟨h1, rfl, h3⟩ := h
  exact ⟨h1, rfl, ratPower_injective (normalMultiplier_ne_zero d n) (multiplierLcm_ne_zero d)
    hc hc' h3⟩

/-- Rescaling keeps the orders to which a wall is trivial. -/
theorem Wall.nontrivialAt_rescale_iff (d : ι → ℕ+) (W : Wall B k) (N : ℕ) :
    (W.rescale d).NontrivialAt N ↔ W.NontrivialAt N := by
  have hdeg : 0 < W.normal.degree := Nat.pos_of_ne_zero fun h =>
    ne_zero_of_gcd_eq_one W.normal_primitive ((Finsupp.degree_eq_zero_iff _).1 h)
  have key : ∀ f : PowerSeries k, (∃ j, 0 < j ∧ j * W.normal.degree ≤ N ∧
      PowerSeries.coeff j f ≠ 0) ↔
      ¬ ∀ j, 0 < j → j ≤ N / W.normal.degree → PowerSeries.coeff j f = 0 := fun f => by
    simp only [Nat.le_div_iff_mul_le hdeg]
    push Not
    rfl
  simp only [Wall.NontrivialAt, Wall.rescale_normal, key, Wall.rescale_series, rescaleExponent]
  exact not_congr (coeff_ratPower_eq_zero_iff (normalMultiplier_ne_zero d _)
    (multiplierLcm_ne_zero d) W.series_constantCoeff _)

namespace ScatteringDiagram

variable (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+)

/-- The diagram of the rescaled walls. -/
def rescale : ScatteringDiagram B k where
  walls := Wall.rescale d '' 𝔇.walls
  finite_nontrivialAt N := ((𝔇.finite_nontrivialAt N).image (Wall.rescale d)).subset <| by
    rintro W ⟨⟨V, hV, rfl⟩, hN⟩
    exact ⟨V, ⟨hV, (V.nontrivialAt_rescale_iff d N).1 hN⟩, rfl⟩

/-- Rescaling keeps the support. -/
theorem support_rescale : (𝔇.rescale d).support = 𝔇.support := by
  simp only [support, rescale, Set.biUnion_image, Wall.rescale_support]

/-- Rescaling keeps the singular locus. -/
theorem singularLocus_rescale : (𝔇.rescale d).singularLocus = 𝔇.singularLocus := by
  simp only [singularLocus, rescale, Set.biUnion_image, Wall.rescale_support]
  rfl

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Rescaling keeps the admissible paths. -/
theorem isAdmissiblePath_rescale_iff (γ : ℝ → ι → ℝ) :
    (𝔇.rescale d).IsAdmissiblePath γ ↔ 𝔇.IsAdmissiblePath γ := by
  simp only [IsAdmissiblePath, support_rescale, singularLocus_rescale]
  simp only [rescale, Set.forall_mem_image, Wall.rescale_support, Wall.rescale_normal]

variable {𝔇 d}

omit [DecidableEq ι] in
/-- A crossing list of the rescaled diagram comes from one of the diagram. -/
theorem IsCrossingList.exists_rescale {γ : ℝ → ι → ℝ} {N : ℕ} {l : List (ℝ × Wall B k)}
    (hl : (𝔇.rescale d).IsCrossingList γ N l) :
    ∃ l₀, 𝔇.IsCrossingList γ N l₀ ∧ l = l₀.map fun x => (x.1, x.2.rescale d) := by
  obtain ⟨hnd, hord, hmem⟩ := hl
  have hin : ∀ x ∈ l, ∃ V ∈ 𝔇.walls, V.rescale d = x.2 := fun x hx => ((hmem x).1 hx).2.2.1
  classical
  rcases isEmpty_or_nonempty (Wall B k) with hW | hW
  · refine ⟨[], ⟨List.nodup_nil, List.Pairwise.nil, fun x => (IsEmpty.false x.2).elim⟩, ?_⟩
    exact List.eq_nil_iff_forall_not_mem.2 fun x _ => IsEmpty.false x.2
  set g : ℝ × Wall B k → ℝ × Wall B k := fun x => (x.1, x.2.rescale d) with hg
  set back : ℝ × Wall B k → ℝ × Wall B k := fun x => (x.1, Function.invFun (Wall.rescale d) x.2)
  have hgi : Function.Injective g := fun x y h =>
    Prod.ext (congrArg Prod.fst h :) (Wall.rescale_injective d (congrArg Prod.snd h :))
  have hback : (l.map back).map g = l := by
    rw [List.map_map]
    refine (List.map_congr_left fun x hx => ?_).trans l.map_id
    obtain ⟨V, -, hV⟩ := hin x hx
    exact Prod.ext rfl (Function.invFun_eq ⟨V, hV⟩)
  refine ⟨l.map back, ⟨?_, ?_, fun x => ?_⟩, hback.symm⟩
  · exact List.Nodup.of_map g (hback.symm ▸ hnd)
  · exact List.pairwise_map.2 hord
  · rw [← List.mem_map_of_injective hgi, hback, hmem]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl)))
    · exact (Wall.rescale_injective d).mem_set_image
    · exact x.2.nontrivialAt_rescale_iff d N

/-- On `M°` the product of the diagram is that of the rescaled diagram. -/
theorem classicalPathOrderedProduct_eq (hB : HasMultipliers B d) (γ : ℝ → ι → ℝ) :
    ∀ (l : List (ℝ × Wall B k)),
      (∀ x ∈ l, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0) →
      ∀ (m : ι → ℤ), IsMultiplierExponent d m →
        classicalPathOrderedProduct d γ l m =
          pathOrderedProduct 1 γ (l.map fun x => (x.1, x.2.rescale d)) m := by
  intro l
  induction l with
  | nil => intro _ m _; rfl
  | cons x l ih =>
    intro hl m hm
    have hσ := sign_ne_zero.2 (hl x List.mem_cons_self)
    ext ν
    simp only [classicalPathOrderedProduct, pathOrderedProduct, List.map_cons,
      coeff_crossingComp]
    refine sum_congr rfl fun p _ => ?_
    rw [← ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) _ (hB.add_wallExponent hm p.1)]
    congr 1
    change (∑ j ∈ range (p.1.degree + 1), _) = ∑ j ∈ range (p.1.degree + 1), _
    refine sum_congr rfl fun j _ => ?_
    simp only [Wall.rescale_normal, one_zpow, Units.val_one, one_mul]
    refine if_congr Iff.rfl (congrArg (PowerSeries.coeff j) ?_) rfl
    have hc := x.2.series_constantCoeff
    have hD := congrArg (fun z : ℤ => (z : ℚ)) (lcm_mul_dualNormalPairing d x.2.normal hm)
    push_cast at hD
    rw [crossingSeries_one_eq_ratPower hc _ hσ,
      crossingSeries_one_eq_ratPower (x.2.rescale d).series_constantCoeff _ hσ]
    refine eq_of_seriesPow_eq (constantCoeff_ratPower hc _)
      (constantCoeff_ratPower (x.2.rescale d).series_constantCoeff _)
      (multiplierLcm_ne_zero d) ?_
    rw [Wall.rescale_series, ← ratPower_mul_natCast hc, ← ratPower_mul_natCast
      (constantCoeff_ratPower hc _), ratPower_ratPower hc]
    congr 1
    have hne : (multiplierLcm d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d)
    push_cast
    rw [rescaleExponent]
    field_simp
    rcases SignType.trichotomy (SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1)))
      with h | h | h
    · simp only [h, SignType.coe_neg_one]
      linear_combination hD
    · exact absurd h hσ
    · simp only [h, SignType.coe_one]
      linear_combination -hD

/-- The rescaled diagram of a consistent diagram is consistent at the parameter `1`. -/
theorem IsConsistent.isQuantumConsistent_rescale (hB : HasMultipliers B d)
    (h : 𝔇.IsConsistent d) : (𝔇.rescale d).IsQuantumConsistent 1 := by
  intro γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
  obtain ⟨l₀, hl₀, rfl⟩ := hl.exists_rescale
  obtain ⟨l₀', hl₀', rfl⟩ := hl'.exists_rescale
  rw [isAdmissiblePath_rescale_iff] at hγ hγ'
  have htr : ∀ (δ : ℝ → ι → ℝ) (L : List (ℝ × Wall B k)), 𝔇.IsAdmissiblePath δ →
      𝔇.IsCrossingList δ ν.degree L →
      ∀ x ∈ L, intPairing (wallNormal x.2.normal) (deriv δ x.1) ≠ 0 := by
    intro δ L hδ hL x hx
    obtain ⟨ht0, ht1, hW, -, hmem⟩ := (hL.2.2 x).1 hx
    exact hδ.2.2.2.2.2 _ ⟨ht0.le, ht1.le⟩ _ hW hmem
  have hpol : ∀ (δ : ℝ → ι → ℝ) (L : List (ℝ × Wall B k)), 𝔇.IsAdmissiblePath δ →
      𝔇.IsCrossingList δ ν.degree L →
      IsLinePolynomial (pathOrderedProduct 1 δ (L.map fun x => (x.1, x.2.rescale d))) := by
    intro δ L hδ hL
    refine isLinePolynomial_pathOrderedProduct δ _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [Wall.rescale_normal]
    exact htr δ L hδ hL x hx
  have hD : (multiplierLcm d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d)
  refine IsLinePolynomial.coeff_eq_of_forall_multiple (hpol γ l₀ hγ hl₀) (hpol γ' l₀' hγ' hl₀')
    hD ν (fun μ => ?_) m
  have hμ := isMultiplierExponent_lcm_smul d μ
  rw [← classicalPathOrderedProduct_eq hB γ l₀ (htr γ _ hγ hl₀) _ hμ,
    ← classicalPathOrderedProduct_eq hB γ' l₀' (htr γ' _ hγ' hl₀') _ hμ]
  exact h γ γ' hγ hγ' h0 h1 ν l₀ l₀' hl₀ hl₀' _ hμ

/-- An incoming wall of the rescaled diagram of a cluster diagram is a rescaled initial wall. -/
theorem IsClusterDiagram.exists_eq_rescale_of_isIncoming (h : 𝔇.IsClusterDiagram d) {W : Wall B k}
    (hW : W ∈ (𝔇.rescale d).walls) (hin : W.IsIncoming) :
    ∃ (j : ex) (V : Wall B k), V.IsInitial j ∧ W = V.rescale d := by
  obtain ⟨V, hV, rfl⟩ := hW
  by_contra! hne
  exact h.2.2.2 V hV (fun j hj => hne j V hj rfl) hin

omit [DecidableEq ι] in
/-- The products of functions at a bend agree. -/
theorem finprod_pow_eq (x : ι → ℝ) (n : ex →₀ ℕ) (j : ℕ) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) (hx : ∀ W ∈ 𝔇.walls, x ∈ W.support → W.normal = n) :
    (∏ᶠ (W : Wall B k) (_ : W ∈ (𝔇.rescale d).walls ∧ x ∈ W.support ∧
        W.NontrivialAt (j * n.degree)), W.series ^ (wallHeight n m).natAbs) =
      ∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)),
        W.series ^ (dualNormalPairing d n m).natAbs := by
  have hset : {W : Wall B k | W ∈ (𝔇.rescale d).walls ∧ x ∈ W.support ∧
      W.NontrivialAt (j * n.degree)} = Wall.rescale d ''
      {W : Wall B k | W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)} := by
    ext W
    constructor
    · rintro ⟨⟨V, hV, rfl⟩, hx', hN⟩
      exact ⟨V, ⟨hV, hx', (V.nontrivialAt_rescale_iff d _).1 hN⟩, rfl⟩
    · rintro ⟨V, ⟨hV, hx', hN⟩, rfl⟩
      exact ⟨⟨V, hV, rfl⟩, hx', (V.nontrivialAt_rescale_iff d _).2 hN⟩
  change (∏ᶠ W ∈ {W : Wall B k | W ∈ (𝔇.rescale d).walls ∧ x ∈ W.support ∧
    W.NontrivialAt (j * n.degree)}, W.series ^ (wallHeight n m).natAbs) = _
  rw [hset, finprod_mem_image (Wall.rescale_injective d).injOn]
  refine finprod_mem_congr rfl fun W hW => ?_
  rw [Wall.rescale_series, hx W hW.1 hW.2.1, ratPower_rescale_pow d n W.series_constantCoeff hm]

omit [DecidableEq ι] in
/-- The bends of the diagram at an exponent of `M°` are those of the rescaled diagram. -/
theorem isMultiplierBend_iff {x : ι → ℝ} {c : k} {m : ι → ℤ} {c' : k} {m' : ι → ℤ}
    (hm : IsMultiplierExponent d m) :
    𝔇.IsMultiplierBend d x c m c' m' ↔ (𝔇.rescale d).IsBend 1 x c m c' m' := by
  have key : ∀ (n : ex →₀ ℕ) (j : ℕ), (∀ W ∈ 𝔇.walls, x ∈ W.support → W.normal = n) →
      (𝔇.rescale d).bendCoeff 1 x n m j = PowerSeries.coeff j
        (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)),
          W.series ^ (dualNormalPairing d n m).natAbs) := by
    intro n j hn
    have hw : ∀ f : PowerSeries k, wallFactor (1 : kˣ) f (wallHeight n m) =
        f ^ (wallHeight n m).natAbs := fun f => by simp [wallFactor, PowerSeries.rescale_one]
    simp only [bendCoeff, one_zpow, Units.val_one, one_mul, hw, finprod_pow_eq x n j hm hn]
  have hnorm : ∀ n : ex →₀ ℕ, (∀ W ∈ (𝔇.rescale d).walls, x ∈ W.support → W.normal = n) ↔
      ∀ W ∈ 𝔇.walls, x ∈ W.support → W.normal = n :=
    fun n => Set.forall_mem_image
  unfold IsMultiplierBend IsBend
  refine exists_congr fun n => ?_
  rw [hnorm]
  refine and_congr_right fun hn => ?_
  simp only [key n _ hn]

end ScatteringDiagram

variable [DecidableEq ι] {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {m₀ : ι → ℤ} {Q : ι → ℝ}

omit [DecidableEq ι] in
/-- Along a chain of bends from an exponent of `M°` the two bending rules agree. -/
theorem isChain_bend_iff (hB : HasMultipliers B d) (X : ℝ → ι → ℝ) :
    ∀ (l : List (ℝ × k × (ι → ℤ))) (a : ℝ × k × (ι → ℤ)), IsMultiplierExponent d a.2.2 →
      (List.IsChain (fun a b : ℝ × k × (ι → ℤ) => b.2.2 ≠ a.2.2 ∧
          𝔇.IsMultiplierBend d (X b.1) a.2.1 a.2.2 b.2.1 b.2.2) (a :: l) ↔
        List.IsChain (fun a b : ℝ × k × (ι → ℤ) => b.2.2 ≠ a.2.2 ∧
          (𝔇.rescale d).IsBend 1 (X b.1) a.2.1 a.2.2 b.2.1 b.2.2) (a :: l)) := by
  intro l
  induction l with
  | nil => intro a _; simp
  | cons b l ih =>
    intro a ha
    simp only [List.isChain_cons_cons, ScatteringDiagram.isMultiplierBend_iff ha]
    refine and_congr_right fun hb => ih b ?_
    obtain ⟨n, -, j, -, hm', -⟩ := hb.2
    rw [hm', ← wallExponent_nsmul]
    exact hB.add_wallExponent ha _

/-- The broken lines with multipliers are those of the rescaled diagram. -/
def rescaleLineEquiv (hB : HasMultipliers B d) (hm : IsMultiplierExponent d m₀) :
    MultiplierBrokenLine 𝔇 d m₀ Q ≃ QuantumBrokenLine (𝔇.rescale d) 1 m₀ Q where
  toFun γ :=
    { bends := γ.bends
      initial_ne_zero := γ.initial_ne_zero
      endpoint_notMem := (𝔇.support_rescale d).symm ▸ γ.endpoint_notMem
      times_increasing := γ.times_increasing
      times_neg := γ.times_neg
      bend_rule := (isChain_bend_iff hB _ _ _ hm).1 γ.bend_rule
      avoids_singularLocus := (𝔇.singularLocus_rescale d).symm ▸ γ.avoids_singularLocus }
  invFun γ :=
    { bends := γ.bends
      initial_ne_zero := γ.initial_ne_zero
      initial_mem := hm
      hasMultipliers := hB
      endpoint_notMem := 𝔇.support_rescale d ▸ γ.endpoint_notMem
      times_increasing := γ.times_increasing
      times_neg := γ.times_neg
      bend_rule := (isChain_bend_iff hB _ _ _ hm).2 γ.bend_rule
      avoids_singularLocus := 𝔇.singularLocus_rescale d ▸ γ.avoids_singularLocus }
  left_inv _ := rfl
  right_inv _ := rfl

namespace ScatteringDiagram

omit [DecidableEq ι] in
/-- The theta functions with multipliers are the classical ones of the rescaled diagram. -/
theorem multiplierTheta_eq_quantumTheta_rescale (hB : HasMultipliers B d)
    (hm : IsMultiplierExponent d m₀) :
    𝔇.multiplierTheta d Q m₀ = (𝔇.rescale d).quantumTheta 1 Q m₀ := by
  funext a
  unfold multiplierTheta quantumTheta
  by_cases h0 : m₀ = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    exact finsum_comp_equiv (rescaleLineEquiv (𝔇 := 𝔇) (Q := Q) hB hm)
      (f := fun γ : QuantumBrokenLine (𝔇.rescale d) 1 m₀ Q =>
        if γ.finalExponent = a then γ.finalCoeff else 0)

end ScatteringDiagram

end Cluster
