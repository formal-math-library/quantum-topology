/-
Discrete groups of isometries in the hyperboloid model.
-/
import Canon.Geometry.Hyperbolic.Kleinian.Basic
import Canon.Lemmas.Links.Hyperbolic.Hyperboloid
import Mathlib.Topology.Covering.Quotient

/-!
# Discrete groups on the upper sheet of the hyperboloid

## Main results

* `ComplementaryLemmas.minkowskiForm_mulVec_eq`: the matrices that keep the upper sheet keep the Minkowski
  form.
* `ComplementaryLemmas.properlyDiscontinuousSMul_sheet`: a discrete group of isometries acts properly
  discontinuously.
* `ComplementaryLemmas.isQuotientCoveringMap_sheet`: if it has no torsion, the projection to the quotient
  is a covering.
* `ComplementaryLemmas.exists_pos_smul_eq`: limit directions of curves and their translates.
-/

noncomputable section

open Hyperboloid Matrix Set Filter Topology

namespace ComplementaryLemmas

variable {n : ℕ}

/-- For a point `x` of the upper sheet and a causal vector `y` of the future, the first coordinate
of `y` is at most `2 x₀` times minus their product. -/
theorem apply_zero_le {x y : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n) (hy : minkowskiForm y y ≤ 0)
    (hy0 : 0 < y 0) : y 0 ≤ 2 * x 0 * -minkowskiForm x y := by
  have h1 : 0 ≤ ∑ i : Fin n, (y 0 * x i.succ - x 0 * y i.succ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i : Fin n, (y 0 * x i.succ - x 0 * y i.succ) ^ 2 =
      y 0 ^ 2 * ∑ i : Fin n, x i.succ * x i.succ -
        2 * x 0 * y 0 * ∑ i : Fin n, x i.succ * y i.succ +
        x 0 ^ 2 * ∑ i : Fin n, y i.succ * y i.succ := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hx.1
  have h4 := hx.2
  simp only [minkowskiForm] at h3 hy ⊢
  have h5 : x 0 ^ 2 * ∑ i : Fin n, y i.succ * y i.succ ≤ x 0 ^ 2 * y 0 ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  refine le_of_mul_le_mul_left ?_ hy0
  rw [h2, show ∑ i : Fin n, x i.succ * x i.succ = x 0 ^ 2 - 1 by linarith] at h1
  linarith

/-- The isometries keep the Minkowski form. -/
theorem minkowskiForm_mulVec_eq {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ isometryGroup n)
    (v w : Fin (n + 1) → ℝ) : minkowskiForm (g.1 *ᵥ v) (g.1 *ᵥ w) = minkowskiForm v w := by
  obtain ⟨B, hB⟩ := Published.Hyperbolic.exists_bilinForm_eq_minkowskiForm n
  have hsymm : ∀ v w, B v w = B w v := fun v w => by simp only [hB, minkowskiForm, mul_comm]
  have hone : ∀ x ∈ upperSheet n, B x x = -1 := fun x hx => (hB x x).trans hx.1
  have hT : ∀ x ∈ upperSheet n, toLin' g.1 x ∈ upperSheet n := fun x hx => (hg.1 x).2 hx
  have key : ∀ x ∈ upperSheet n, ∀ y ∈ upperSheet n,
      B (toLin' g.1 x) (toLin' g.1 y) = B x y := fun x hx y hy => by
    have hx0 : 0 < x 0 := hx.2
    have hy0 : 0 < y 0 := hy.2
    have hxy : B x y < 0 := by
      have h := apply_zero_le hx (hy.1.trans_le (by norm_num)) hy0
      rw [← hB] at h
      exact neg_pos.1 (pos_of_mul_pos_right (hy0.trans_le h) (by positivity))
    have hadd : ∀ u ∈ upperSheet n, ∀ w ∈ upperSheet n, B (u + w) (u + w) = 2 * B u w - 2 :=
      fun u hu w hw => by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hone u hu, hone w hw,
          hsymm w u]
        ring
    obtain ⟨c, hc, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = 2 - 2 * B x y :=
      ⟨√(2 - 2 * B x y), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
    have hsmul : ∀ u, B (c⁻¹ • u) (c⁻¹ • u) = -1 ↔ B u u = -c ^ 2 := fun u => by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← mul_inv, ← sq, inv_mul_eq_iff_eq_mul₀ (by positivity), mul_neg_one]
    have hmem : c⁻¹ • (x + y) ∈ upperSheet n := by
      refine ⟨?_, ?_⟩
      · rw [← hB, hsmul, hadd x hx y hy, hc2]
        ring
      · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        positivity
    have h := hone _ (hT _ hmem)
    rw [map_smul, hsmul, map_add, hadd _ (hT x hx) _ (hT y hy), hc2] at h
    linarith
  have h : B.compl₁₂ (toLin' g.1) (toLin' g.1) = B :=
    LinearMap.ext_on (Published.Hyperbolic.span_upperSheet n) fun x hx =>
      LinearMap.ext_on (Published.Hyperbolic.span_upperSheet n) fun y hy => key x hx y hy
  rw [← hB, ← hB]
  exact LinearMap.congr_fun₂ h v w

/-- The coordinates of a point of the upper sheet are bounded by the first one. -/
theorem abs_apply_le {x : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n) (i : Fin (n + 1)) :
    |x i| ≤ x 0 := by
  refine Fin.cases (abs_of_pos hx.2).le (fun i => abs_le_of_sq_le_sq ?_ hx.2.le) i
  have h1 := Finset.single_le_sum (f := fun i : Fin n => x i.succ * x i.succ)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h2 := hx.1
  simp only [minkowskiForm] at h1 h2
  linarith

/-- The entries of an isometry are bounded by its first entry. -/
theorem abs_entry_le {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ isometryGroup n) (i j : Fin (n + 1)) :
    |g.1 i j| ≤ 1 + |g.1 0 0| := by
  have h0 : Pi.single 0 1 ∈ upperSheet n := by constructor <;> simp [minkowskiForm]
  obtain ⟨y, hy⟩ : ∃ y, g.1 *ᵥ y = Pi.single 0 1 := ⟨g⁻¹.1 *ᵥ Pi.single 0 1, by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]⟩
  have hcol : ∀ i j, g.1 i j = (g.1 *ᵥ Pi.single j 1) i := fun i j => by
    rw [mulVec_single_one]
    rfl
  have hrow : ∀ j, |g.1 0 j| = |y j| := fun j => by
    have h := minkowskiForm_mulVec_eq hg y (Pi.single j 1)
    have h1 : minkowskiForm (Pi.single 0 1) (g.1 *ᵥ Pi.single j 1) = -g.1 0 j := by
      simp [minkowskiForm]
    rw [hy, h1] at h
    rw [← abs_neg, h]
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [minkowskiForm, Pi.single_apply]
  have hle : |g.1 0 j| ≤ |g.1 0 0| := by
    rw [hrow, hrow]
    exact (abs_apply_le ((hg.1 y).1 (hy ▸ h0)) j).trans (le_abs_self _)
  refine Fin.cases (hle.trans (by linarith)) (fun i => abs_le_of_sq_le_sq ?_ (by positivity)) i
  have h1 := Finset.single_le_sum (f := fun i : Fin n => g.1 i.succ j * g.1 i.succ j)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h2 := minkowskiForm_mulVec_eq hg (Pi.single j 1) (Pi.single j 1)
  have h3 : minkowskiForm (Pi.single j 1 : Fin (n + 1) → ℝ) (Pi.single j 1) ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [minkowskiForm, Pi.single_apply]
  rw [minkowskiForm] at h2
  simp only [← hcol] at h1 h2
  nlinarith [sq_abs (g.1 0 j), sq_abs (g.1 0 0), abs_nonneg (g.1 0 j), abs_nonneg (g.1 0 0)]

/-- The entries of an isometry are bounded by the heights of a point and its image. -/
theorem abs_entry_le_of_mem {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ isometryGroup n)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n) {c : ℝ} (h0 : x 0 ≤ c)
    (h1 : (g.1 *ᵥ x) 0 ≤ c) (i j : Fin (n + 1)) : |g.1 i j| ≤ 1 + 2 * c * c := by
  have hone : Pi.single 0 1 ∈ upperSheet n := by constructor <;> simp [minkowskiForm]
  have hgo := (hg.1 _).2 hone
  have hgx := (hg.1 _).2 hx
  have h := apply_zero_le hgx (hgo.1.trans_le (by norm_num)) hgo.2
  rw [minkowskiForm_mulVec_eq hg, show minkowskiForm x (Pi.single 0 1) = -x 0 by
    simp [minkowskiForm], neg_neg] at h
  have h2 : (g.1 *ᵥ Pi.single 0 1) 0 = g.1 0 0 := by
    rw [mulVec_single_one]
    rfl
  have h3 : 0 < g.1 0 0 := h2 ▸ hgo.2
  have h4 : 2 * (g.1 *ᵥ x) 0 * x 0 ≤ 2 * c * c :=
    mul_le_mul (by linarith) h0 hx.2.le (by linarith [hx.2])
  refine (abs_entry_le hg i j).trans ?_
  rw [abs_of_pos h3]
  linarith

/-- The action of the isometries on the upper sheet. -/
abbrev sheetAction (n : ℕ) : MulAction (isometryGroup n) (upperSheet n) where
  smul g x := ⟨g.1.1 *ᵥ x.1, (g.2.1 _).2 x.2⟩
  one_smul x := Subtype.ext (one_mulVec x.1)
  mul_smul g h x := Subtype.ext (mulVec_mulVec x.1 g.1.1 h.1.1).symm

attribute [local instance] sheetAction

/-- A discrete group of isometries acts properly discontinuously on the upper sheet. -/
theorem properlyDiscontinuousSMul_sheet (Γ : Subgroup (isometryGroup n)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (upperSheet n) := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨c, hc⟩ := (hK.union hL).bddAbove_image (f := fun x : upperSheet n => x.1 0)
    ((continuous_apply 0).comp continuous_subtype_val).continuousOn
  have hc' : ∀ x ∈ K ∪ L, x.1 0 ≤ c := fun x hx => hc ⟨x, hx, rfl⟩
  have hbox : IsCompact (X := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (univ.pi fun _ => univ.pi fun _ => Icc (-(1 + 2 * c * c)) (1 + 2 * c * c)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hT := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hbox.prod (hbox.image MulOpposite.continuous_op))
  have hinj : Function.Injective ((isometryGroup n).subtype.comp Γ.subtype) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hdisc : IsDiscrete (((isometryGroup n).subtype.comp Γ.subtype).range :
      Set (GL (Fin (n + 1)) ℝ)) := by
    rw [MonoidHom.coe_range]
    exact (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isDiscrete_range
  have h := MonoidHom.tendsto_coe_cofinite_of_discrete hinj hdisc hT.compl_mem_cocompact
  refine (mem_cofinite.1 h).subset ?_
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hγx⟩
  have hx0 := hc' x (.inl hx)
  have hx1 := hc' (γ • x) (.inr hγx)
  have h1 := abs_entry_le_of_mem γ.1.2 x.2 hx0 hx1
  have h2 := abs_entry_le_of_mem γ⁻¹.1.2 (γ • x).2 hx1
    ((congrArg (fun y : upperSheet n => y.1 0) (inv_smul_smul γ x)).trans_le hx0)
  exact not_not.2 ⟨fun i _ j _ => abs_le.1 (h1 i j), _, fun i _ j _ => abs_le.1 (h2 i j), rfl⟩

/-- The upper sheet is closed. -/
theorem isClosed_upperSheet : IsClosed (upperSheet n) := by
  have h : upperSheet n = {x | minkowskiForm x x = -1 ∧ 0 ≤ x 0} := by
    ext x
    refine and_congr_right fun hx => ⟨le_of_lt, fun h0 => h0.lt_of_ne fun h1 => ?_⟩
    have := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) => mul_self_nonneg (x i.succ)
    rw [minkowskiForm, ← h1] at hx
    linarith
  rw [h]
  refine (isClosed_eq ?_ continuous_const).inter (isClosed_le continuous_const (continuous_apply 0))
  unfold minkowskiForm
  fun_prop

/-- **The quotient of the upper sheet by a discrete group without torsion** is a covering. -/
theorem isQuotientCoveringMap_sheet (Γ : Subgroup (isometryGroup n)) [DiscreteTopology Γ]
    (hΓ : ∀ g : Γ, IsOfFinOrder g → g = 1) :
    IsQuotientCoveringMap (Quot.mk fun x y : upperSheet n => ∃ γ ∈ Γ,
      (γ.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x.1 = y.1) Γ := by
  have := properlyDiscontinuousSMul_sheet Γ
  have : LocallyCompactSpace (upperSheet n) := isClosed_upperSheet.locallyCompactSpace
  have : ContinuousConstSMul Γ (upperSheet n) :=
    ⟨fun γ => ((Continuous.matrix_mulVec continuous_const continuous_subtype_val).subtype_mk _)⟩
  have : IsCancelSMul Γ (upperSheet n) := isCancelSMul_iff_eq_one_of_smul_eq.2 fun g x hg => by
    refine hΓ g (finite_powers.1 ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_singleton (x := x)) (isCompact_singleton (x := x))).subset ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨x, ⟨x, rfl, pow_mem (S := MulAction.stabilizer Γ x) hg k⟩, rfl⟩
  refine isQuotientMap_quot_mk.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    fun {x y} => ⟨fun h => ?_, fun ⟨γ, hγ⟩ => ?_⟩
  · have horb : ∀ a b : upperSheet n, (∃ γ ∈ Γ,
        (γ.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ a.1 = b.1) →
        MulAction.orbit Γ a = MulAction.orbit Γ b := by
      rintro a b ⟨γ, hγ, hab⟩
      obtain rfl : (⟨γ, hγ⟩ : Γ) • a = b := Subtype.ext hab
      exact (MulAction.orbit_smul _ a).symm
    have h1 : MulAction.orbit Γ x = MulAction.orbit Γ y := congrArg (Quot.lift _ horb) h
    exact h1 ▸ MulAction.mem_orbit_self x
  · exact (Quot.sound ⟨γ.1, γ.2, congrArg Subtype.val hγ⟩).symm

/-- The isometries keep the causal vectors of the future. -/
theorem mulVec_zero_pos {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ isometryGroup n) {x : Fin (n + 1) → ℝ}
    (hx : minkowskiForm x x ≤ 0) (hx0 : 0 < x 0) : 0 < (g.1 *ᵥ x) 0 := by
  obtain ⟨y, hy⟩ : ∃ y, g.1 *ᵥ y = Pi.single 0 1 := ⟨g⁻¹.1 *ᵥ Pi.single 0 1, by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]⟩
  have hy' : y ∈ upperSheet n := (hg.1 y).1 (by rw [hy]; constructor <;> simp [minkowskiForm])
  have h := hx0.trans_le (apply_zero_le hy' hx hx0)
  rw [← minkowskiForm_mulVec_eq hg, hy, show minkowskiForm (Pi.single 0 1) (g.1 *ᵥ x) =
    -(g.1 *ᵥ x) 0 by simp [minkowskiForm], neg_neg] at h
  exact pos_of_mul_pos_right h (by linarith [hy'.2])

/-- A curve on the upper sheet whose direction tends to a null vector leaves all compact sets. -/
theorem tendsto_cocompact_of_null {δ : ℝ → upperSheet n} {l : Filter ℝ} {x : Fin (n + 1) → ℝ}
    (hx : minkowskiForm x x = 0)
    (h : Tendsto (fun t => ((δ t).1 0)⁻¹ • (δ t).1) l (𝓝 ((x 0)⁻¹ • x))) :
    Tendsto δ l (cocompact (upperSheet n)) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  have hN : Continuous fun v : upperSheet n => (v.1 0)⁻¹ • v.1 :=
    (((continuous_apply 0).comp continuous_subtype_val).inv₀ fun v => v.2.2.ne').smul
      continuous_subtype_val
  have hsmul : ∀ (c : ℝ) (v : Fin (n + 1) → ℝ),
      minkowskiForm (c • v) (c • v) = c ^ 2 * minkowskiForm v v := fun c v => by
    simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ => by ring)
  have hx' : (x 0)⁻¹ • x ∈ ((fun v : upperSheet n => (v.1 0)⁻¹ • v.1) '' K)ᶜ := by
    rintro ⟨v, -, hv⟩
    have h1 := congrArg (fun w => minkowskiForm w w) hv
    simp only [hsmul, hx, v.2.1, mul_zero, mul_neg_one, neg_eq_zero] at h1
    exact (pow_ne_zero 2 (inv_ne_zero v.2.2.ne')) h1
  filter_upwards [h ((hK.image hN).isClosed.isOpen_compl.mem_nhds hx')] with t ht htK
  exact ht ⟨δ t, htK, rfl⟩

/-- If a translate of one curve on the upper sheet has the same end as another one, the group
element maps one limit direction to the other. -/
theorem exists_pos_smul_eq {g : isometryGroup n} {δ₁ δ₂ : ℝ → upperSheet n} {l l' : Filter ℝ}
    [l.NeBot] (h : map (fun t => g • δ₁ t) l = map δ₂ l') {x y : Fin (n + 1) → ℝ}
    (hx : minkowskiForm x x = 0 ∧ 0 < x 0) (hy : 0 < y 0)
    (h₁ : Tendsto (fun t => ((δ₁ t).1 0)⁻¹ • (δ₁ t).1) l (𝓝 ((x 0)⁻¹ • x)))
    (h₂ : Tendsto (fun t => ((δ₂ t).1 0)⁻¹ • (δ₂ t).1) l' (𝓝 ((y 0)⁻¹ • y))) :
    ∃ s : ℝ, 0 < s ∧ g.1.1 *ᵥ x = s • y := by
  have hpos := mulVec_zero_pos g.2 hx.1.le hx.2
  have hscale : ∀ (c : ℝ) (v : Fin (n + 1) → ℝ), c ≠ 0 →
      ((g.1.1 *ᵥ (c⁻¹ • v)) 0)⁻¹ • (g.1.1 *ᵥ (c⁻¹ • v)) = ((g.1.1 *ᵥ v) 0)⁻¹ • (g.1.1 *ᵥ v) := by
    intro c v hc
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_inv, inv_inv, smul_smul, mul_right_comm,
      mul_inv_cancel₀ hc, one_mul]
  have hc : Continuous fun w => g.1.1 *ᵥ w :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hcont : ContinuousAt (fun w => ((g.1.1 *ᵥ w) 0)⁻¹ • (g.1.1 *ᵥ w)) ((x 0)⁻¹ • x) := by
    refine (ContinuousAt.inv₀ ((continuous_apply 0).comp hc).continuousAt ?_).smul hc.continuousAt
    rw [Function.comp_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hx.2.ne') hpos.ne'
  have h3 := hcont.tendsto.comp h₁
  simp only [Function.comp_def, hscale _ _ hx.2.ne', hscale _ _ (δ₁ _).2.2.ne'] at h3
  have h4 : Tendsto (fun v : upperSheet n => (v.1 0)⁻¹ • v.1) (map δ₂ l')
      (𝓝 (((g.1.1 *ᵥ x) 0)⁻¹ • (g.1.1 *ᵥ x))) := h ▸ tendsto_map'_iff.2 h3
  have : (map δ₂ l').NeBot := h ▸ inferInstance
  have h5 := tendsto_nhds_unique h4 (tendsto_map'_iff.2 h₂)
  refine ⟨(g.1.1 *ᵥ x) 0 * (y 0)⁻¹, by positivity, ?_⟩
  rw [mul_smul, ← h5, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end ComplementaryLemmas
