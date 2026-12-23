/-
The normal coordinates of two corners round the inside of a triangle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerTriangle
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Lemmas.HandleCalculus.LineField.PositiveReparam
import Canon.Lemmas.Topology.LogShrink
import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets

/-!
# Round a triangle

Round the inside of a triangle of the shadow the normal coordinates of two corners, taken in
frames in which one listing of the triangle turns positively, differ by a function with a
logarithm: both charts are positive and so is the map of the plane.

## Main definitions

* `Canon.ShadowRow.cornerNormal`: the normal coordinate at a corner.
* `Canon.ShadowRow.IsCornerFrame`: a frame in whose sheet a listed triangle turns positively.
* `Canon.ShadowRow.openStarDiff`: the open faces properly above a face.

## Main results

* `Canon.ShadowRow.IsSetting.exists_cornerFrame`: every corner has a frame.
* `Canon.ShadowRow.IsSetting.exists_log_cornerNormal`: the logarithm.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus HandleCalculus.LineField
open scoped ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*}

/-- The normal coordinate of a point in a frame of a chart. -/
def cornerNormal (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (G : (Fin 4 → ℝ) → E) (x : E) : ℂ :=
  normalCoord (cornerCoord A G x)

/-- The turn does not see a cyclic change of the listing. -/
theorem sheetTurn_rotate (a b c : ℂ) : sheetTurn b c a = sheetTurn a b c := by
  simp [sheetTurn, Complex.mul_im]
  ring

/-- Inside a triangle of the plane nearby points are positive combinations of its corners. -/
theorem eventually_exists_weights {a b c : ℂ} (hD : sheetTurn a b c ≠ 0) {w₀ w₁ w₂ : ℝ}
    (h₀ : 0 < w₀) (h₁ : 0 < w₁) (h₂ : 0 < w₂) (h : w₀ + w₁ + w₂ = 1) :
    ∀ᶠ u in 𝓝 (w₀ • a + w₁ • b + w₂ • c), ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = 1 ∧ u = x • a + y • b + z • c := by
  set D := sheetTurn a b c
  have hx : Continuous fun u => sheetTurn u b c / D := by unfold sheetTurn; fun_prop
  have hy : Continuous fun u => sheetTurn a u c / D := by unfold sheetTurn; fun_prop
  have hz : Continuous fun u => sheetTurn a b u / D := by unfold sheetTurn; fun_prop
  obtain rfl : w₀ = 1 - w₁ - w₂ := by linarith
  set u₀ := (1 - w₁ - w₂) • a + w₁ • b + w₂ • c
  have ex : sheetTurn u₀ b c / D = 1 - w₁ - w₂ := by
    rw [div_eq_iff hD]
    simp [u₀, D, sheetTurn, Complex.mul_im]
    ring
  have ey : sheetTurn a u₀ c / D = w₁ := by
    rw [div_eq_iff hD]
    simp [u₀, D, sheetTurn, Complex.mul_im]
    ring
  have ez : sheetTurn a b u₀ / D = w₂ := by
    rw [div_eq_iff hD]
    simp [u₀, D, sheetTurn, Complex.mul_im]
    ring
  filter_upwards [hx.continuousAt.eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < _ by
      rw [ex]; exact h₀)),
    hy.continuousAt.eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < _ by rw [ey]; exact h₁)),
    hz.continuousAt.eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < _ by rw [ez]; exact h₂))]
    with u hu hu' hu''
  have hu0 : sheetTurn u b c + sheetTurn a u c + sheetTurn a b u = D := by
    simp [D, sheetTurn, Complex.mul_im]
    ring
  refine ⟨_, _, _, hu, hu', hu'', by rw [← add_div, ← add_div, hu0, div_self hD], ?_⟩
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
  simp only [Complex.real_smul, Complex.ofReal_div]
  field_simp
  apply Complex.ext <;> simp [D, sheetTurn, Complex.mul_im, Complex.mul_re] <;> ring

/-- The determinant of a real linear map of the plane is the turn of the standard frame. -/
theorem det_complex_linearMap (l : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det l = (conj (l 1) * l Complex.I).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.mul_im]
  ring

/-- The affine map of the plane that takes one triangle to another has as determinant the ratio of
their turns. -/
theorem exists_affine_turn {a b c a' b' c' : ℂ} (hD : sheetTurn a b c ≠ 0) :
    ∃ π : ℂ →ᵃ[ℝ] ℂ, π a = a' ∧ π b = b' ∧ π c = c' ∧
      LinearMap.det π.linear * sheetTurn a b c = sheetTurn a' b' c' := by
  let L : ℂ → ℂ → ℂ →ₗ[ℝ] ℂ := fun p q =>
    Complex.reLm.smulRight p + Complex.imLm.smulRight q
  have hL : ∀ p q z, L p q z = z.re • p + z.im • q := fun p q z => rfl
  have hdet : ∀ p q, LinearMap.det (L p q) = (conj p * q).im := fun p q => by
    rw [det_complex_linearMap]
    simp [hL]
  have hne : LinearMap.det (L (b - a) (c - a)) ≠ 0 := by rw [hdet]; exact hD
  let e := LinearMap.equivOfDetNeZero _ hne
  let l : ℂ →ₗ[ℝ] ℂ := (L (b' - a') (c' - a')).comp e.symm.toLinearMap
  let π : ℂ →ᵃ[ℝ] ℂ := l.toAffineMap + AffineMap.const ℝ ℂ (a' - l a)
  have hπ : ∀ z, π z = l (z - a) + a' := fun z => by
    show l z + (a' - l a) = _
    rw [map_sub]; abel
  have e1 : e.symm (b - a) = 1 := e.symm_apply_eq.2 (show b - a = L (b - a) (c - a) 1 by simp [hL])
  have e2 : e.symm (c - a) = Complex.I :=
    e.symm_apply_eq.2 (show c - a = L (b - a) (c - a) Complex.I by simp [hL])
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · simp [hπ]
  · rw [hπ]
    show L (b' - a') (c' - a') (e.symm (b - a)) + a' = b'
    rw [e1]; simp [hL]
  · rw [hπ]
    show L (b' - a') (c' - a') (e.symm (c - a)) + a' = c'
    rw [e2]; simp [hL]
  · have hl : π.linear = l := by simp [π]
    rw [hl, show LinearMap.det l = LinearMap.det (L (b' - a') (c' - a')) *
      LinearMap.det e.symm.toLinearMap from LinearMap.det_comp _ _, hdet,
      show sheetTurn a b c = LinearMap.det e.toLinearMap from (hdet _ _).symm, mul_assoc,
      ← LinearMap.det_comp]
    simp [sheetTurn]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A frame at a corner in whose sheet the triangle listed by `p` turns positively. -/
structure IsCornerFrame (X : Set E) (G : (Fin 4 → ℝ) → E) (κ : Fin 3)
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (p : Fin 3 → E) : Prop where
  /-- The frame is one of the sheets. -/
  frame : IsSheetFrame X G κ A
  /-- The triangle is in the sheet. -/
  inSheet : ∀ x ∈ convexHull ℝ (range p), InSheet κ (cornerCoord A G x)
  /-- The listing turns positively. -/
  turn_pos : 0 < sheetTurn (LineField.planeCoord (cornerCoord A G (p 0)))
    (LineField.planeCoord (cornerCoord A G (p 1))) (LineField.planeCoord (cornerCoord A G (p 2)))

/-- The open faces properly above a face. -/
def openStarDiff (K : SimplicialComplex ℝ E) (t : Finset E) : Set E :=
  {x | ∃ s ∈ K.faces, t ⊂ s ∧ x ∈ openFace s}

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ κ' : Fin 3} {A A' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v w : E} {p : Fin 3 → E} {s t : Finset E}

/-- Every corner of a listed triangle has a frame. -/
theorem IsSetting.exists_cornerFrame (h : IsSetting oW X T K g)
    (hp : (restrict K X).IsOrderedFace p) (i : Fin 3) :
    ∃ κ A, IsCornerFrame X (g (p i)) κ A p := by
  let q : Fin 3 → E := fun j => p (i + j)
  have hr : range q = range p := ((Equiv.addLeft i).surjective.range_comp p)
  have hq : (restrict K X).IsOrderedFace q := by
    refine ⟨hp.1.comp (Equiv.addLeft i).injective, ?_⟩
    convert hp.2 using 1
    refine Finset.coe_injective ?_
    simpa using hr
  obtain ⟨κ, A, hA, hin, hturn⟩ := h.exists_triangleFrame hq
  have hq0 : q 0 = p i := by simp [q]
  rw [hq0] at hA hin hturn
  refine ⟨κ, A, hA, hr ▸ hin, ?_⟩
  fin_cases i
  · simpa [q] using hturn
  · rw [← sheetTurn_rotate]
    simpa [q] using hturn
  · rw [← sheetTurn_rotate, ← sheetTurn_rotate]
    simpa [q] using hturn

/-- Inside a face at a vertex the coordinates are inside the cube. -/
theorem IsSetting.cubeCoord_mem_ball (h : IsSetting oW X T K g) (hv : v ∈ X) (hs : s ∈ K.faces)
    (hvs : v ∈ s) {x : E} (hx : x ∈ openFace s) :
    LineField.cubeCoord (g v) x ∈ ball (0 : Fin 4 → ℝ) 1 := by
  have hsub := h.convexHull_subset_image hv hs (subset_convexHull ℝ _ (Finset.mem_coe.2 hvs))
  obtain ⟨a, ha⟩ := h.exists_affine v hv s hs hsub
  obtain ⟨pv, hpv, hgpv⟩ := h.exists_preimage v hv
  have hav : a v = pv := by
    rw [← ha (subset_convexHull ℝ _ (Finset.mem_coe.2 hvs))]
    conv_lhs => arg 3; rw [← hgpv]
    exact (h.isPositiveCube v hv).1.1.leftInvOn_invFunOn
      (closedBall_zero_one_eq ▸ ball_subset_closedBall hpv)
  obtain ⟨u, hu, hu1, hux⟩ := hx
  set f : E → Fin 4 → ℝ := fun e => a e
  have hsum : a x = ∑ e ∈ s, u e • a e := by
    rw [← hux, ← Finset.affineCombination_eq_linear_combination _ _ _ hu1,
      Finset.map_affineCombination _ _ _ hu1,
      Finset.affineCombination_eq_linear_combination _ _ _ hu1]
    rfl
  have hle : ∀ e ∈ s, ‖a e‖ ≤ 1 := fun e he => by
    have hm : e ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ (Finset.mem_coe.2 he)
    rw [← ha hm, ← mem_closedBall_zero_iff, closedBall_zero_one_eq]
    exact (IsSetting.cubeCoord_spec (hsub hm)).1
  rw [mem_ball_zero_iff, LineField.cubeCoord, ha (openFace_subset_convexHull s ⟨u, hu, hu1, hux⟩),
    hsum]
  refine (norm_sum_le _ _).trans_lt ?_
  calc ∑ e ∈ s, ‖u e • a e‖ < ∑ e ∈ s, u e := Finset.sum_lt_sum (fun e he => by
        rw [norm_smul, Real.norm_of_nonneg (hu e he).le]
        exact mul_le_of_le_one_right (hu e he).le (hle e he))
        ⟨v, hvs, by
          rw [norm_smul, Real.norm_of_nonneg (hu v hvs).le, hav]
          exact mul_lt_of_lt_one_right (hu v hvs) (mem_ball_zero_iff.1 hpv)⟩
    _ = 1 := hu1

/-- The small cube in a frame about a point inside the chart. -/
theorem IsSetting.exists_frameCube (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hA : IsSheetFrame X (g v) κ A) {c : Fin 4 → ℝ} (hc : c ∈ ball (0 : Fin 4 → ℝ) 1) :
    ∃ (δ : ℝ) (G : (Fin 4 → ℝ) → E), 0 < δ ∧ oW.IsPositiveCube G ∧
      G '' Icc (-1) 1 ⊆ g v '' Icc (-1) 1 ∧
      (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, cornerCoord A (g v) (G q) = A c + δ • q) ∧
      ∀ x ∈ g v '' Icc (-1) 1, δ⁻¹ • (cornerCoord A (g v) x - A c) ∈ Icc (-1 : Fin 4 → ℝ) 1 →
        x ∈ G '' Icc (-1) 1 := by
  let e := LinearMap.equivOfDetNeZero A hA.det_pos.ne'
  set C := ‖e.symm.toLinearMap.toContinuousLinearMap‖
  have hc1 : 0 < 1 - ‖c‖ := by linarith [mem_ball_zero_iff.1 hc]
  set δ := (1 - ‖c‖) / (C + 1)
  have hδ : 0 < δ := div_pos hc1 (by positivity)
  let L : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ :=
    (δ • e.symm.toLinearMap).toAffineMap + AffineMap.const ℝ _ c
  have hL : ∀ q, L q = δ • e.symm q + c := fun q => rfl
  have hmaps : MapsTo L (Icc (-1) 1) (Icc (-1) 1) := fun q hq => by
    rw [← closedBall_zero_one_eq, mem_closedBall_zero_iff] at hq ⊢
    rw [hL]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    have h1 : ‖e.symm q‖ ≤ C :=
      (e.symm.toLinearMap.toContinuousLinearMap.le_opNorm q).trans
        (mul_le_of_le_one_right (norm_nonneg _) hq)
    have h2 : δ * (C + 1) = 1 - ‖c‖ := div_mul_cancel₀ _ (by positivity)
    nlinarith [norm_nonneg (e.symm q)]
  have hdet : 0 < LinearMap.det L.linear := by
    have : L.linear = δ • e.symm.toLinearMap := by simp [L]
    rw [this, LinearMap.det_smul]
    refine mul_pos (pow_pos hδ _) ?_
    have h1 : LinearMap.det e.symm.toLinearMap * LinearMap.det A = 1 := by
      rw [← LinearMap.det_comp]
      convert LinearMap.det_id
      ext q
      exact congrFun (e.symm_apply_apply _) _
    nlinarith [hA.det_pos]
  refine ⟨δ, g v ∘ L, hδ, isPositiveCube_comp_affine (h.isPositiveCube v hv) hmaps hdet,
    (image_comp _ _ _).trans_subset (image_mono hmaps.image_subset), fun q hq => ?_,
    fun x hx hm => ?_⟩
  · show A (LineField.cubeCoord (g v) (g v (L q))) = _
    rw [LineField.cubeCoord, (h.isPositiveCube v hv).1.1.leftInvOn_invFunOn (hmaps hq), hL,
      map_add, map_smul, add_comm]
    exact congrArg (fun z => A c + δ • z) (e.apply_symm_apply q)
  · refine ⟨_, hm, ?_⟩
    rw [Function.comp_apply, hL, map_smul, map_sub, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    show g v (e.symm (e (LineField.cubeCoord (g v) x)) - e.symm (e c) + c) = x
    rw [e.symm_apply_apply, e.symm_apply_apply, sub_add_cancel]
    exact (IsSetting.cubeCoord_spec hx).2

/-- The plane points of the combinations of a listed triangle. -/
theorem IsSetting.planeCoord_listed (h : IsSetting oW X T K g)
    (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) {l m n : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h1 : l + m + n = 1) :
    l • p 0 + m • p 1 + n • p 2 ∈ convexHull ℝ (range p) ∧
      LineField.planeCoord (cornerCoord A (g v) (l • p 0 + m • p 1 + n • p 2)) =
        l • LineField.planeCoord (cornerCoord A (g v) (p 0)) +
          m • LineField.planeCoord (cornerCoord A (g v) (p 1)) +
            n • LineField.planeCoord (cornerCoord A (g v) (p 2)) := by
  set t := Finset.univ.image p
  have hcoe : (t : Set E) = range p := by simp [t]
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  obtain ⟨a, ha⟩ := h.exists_affine_cornerCoord (ht.2 (hcoe ▸ hv)) A ht.1
    (h.convexHull_subset_image (ht.2 (hcoe ▸ hv)) ht.1 (subset_convexHull ℝ _ (hcoe ▸ hv)))
  rw [hcoe] at ha
  have hmem : l • p 0 + m • p 1 + n • p 2 ∈ convexHull ℝ (range p) := by
    have := (convex_convexHull ℝ (range p)).sum_mem (t := Finset.univ) (w := ![l, m, n]) (z := p)
      (fun i _ => by fin_cases i <;> simp [hl, hm, hn])
      (by simp [Fin.sum_univ_three, h1]) (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
    simpa [Fin.sum_univ_three] using this
  refine ⟨hmem, ?_⟩
  rw [ha hmem, ha (subset_convexHull ℝ _ (mem_range_self 0)),
    ha (subset_convexHull ℝ _ (mem_range_self 1)), ha (subset_convexHull ℝ _ (mem_range_self 2))]
  simp only [← planeLinear_apply]
  have hdec : ∀ y, a y = a.linear y + a 0 := fun y => congrFun a.decomp y
  rw [hdec, hdec (p 0), hdec (p 1), hdec (p 2)]
  simp only [map_add, map_smul]
  rw [show l = 1 - m - n by linarith]
  module

/-- The points properly above a face at a vertex are in the chart and off the triangle's plane. -/
theorem IsSetting.openStarDiff_spec (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)
    {x : E} (hx : x ∈ openStarDiff K (Finset.univ.image p)) :
    x ∈ g v '' Icc (-1) 1 ∧ cornerNormal A (g v) x ≠ 0 := by
  set t := Finset.univ.image p
  have hcoe : (t : Set E) = range p := by simp [t]
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  have hvX : v ∈ X := ht.2 (hcoe ▸ hv)
  obtain ⟨r, hr, htr, hxr⟩ := hx
  have hvr : v ∈ convexHull ℝ (r : Set E) :=
    subset_convexHull ℝ _ (Finset.coe_subset.2 htr.subset (hcoe ▸ hv))
  have hsub := h.convexHull_subset_image hvX hr hvr
  refine ⟨hsub (openFace_subset_convexHull r hxr), fun h0 => ?_⟩
  set P : E → ℂ := fun z => LineField.planeCoord (cornerCoord A (g v) z)
  have hu : ∀ z ∈ convexHull ℝ (t : Set E), cornerCoord A (g v) z = sheetPoint (P z) :=
    fun z hz => (hA.inSheet z (hcoe ▸ hz)).eq_sheetPoint
  obtain ⟨x₀, hx₀⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht.1)
  have hx₀t := openFace_subset_convexHull t hx₀
  have hx₀r := convexHull_mono (Finset.coe_subset.2 htr.subset) hx₀t
  obtain ⟨w, hw, hw1, hwx⟩ := hx₀
  rw [Finset.sum_image hp.1.injOn, Fin.sum_univ_three] at hw1 hwx
  have hw' : ∀ i, 0 < w (p i) := fun i => hw _ (by simp [t])
  have hP₀ : P x₀ = w (p 0) • P (p 0) + w (p 1) • P (p 1) + w (p 2) • P (p 2) :=
    hwx ▸ (h.planeCoord_listed hp hv A (hw' 0).le (hw' 1).le (hw' 2).le hw1).2
  -- next to the inner point the segment is in the triangle
  have hc : Continuous fun τ : ℝ => P x₀ + τ • (P x - P x₀) := by fun_prop
  obtain ⟨τ, ⟨l, m, n, hl, hm, hn, h1, e⟩, hτ⟩ := ((((hc.tendsto' 0 (P x₀) (by simp)).eventually
    (hP₀ ▸ eventually_exists_weights hA.turn_pos.ne' (hw' 0) (hw' 1) (hw' 2) hw1)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set y := (1 - τ) • x₀ + τ • x with hy
  have hyr : y ∈ openFace r := combo_mem_openFace hx₀r hxr hτ.1 hτ.2
  obtain ⟨hzmem, hzP⟩ := h.planeCoord_listed hp hv A hl.le hm.le hn.le h1
  set z := l • p 0 + m • p 1 + n • p 2
  rw [← hcoe] at hzmem
  have hey : cornerCoord A (g v) y = sheetPoint (P x₀ + τ • (P x - P x₀)) := by
    have hl' := h.cornerCoord_lineMap hvX A hr hsub hx₀r (openFace_subset_convexHull r hxr)
      (Ioc_subset_Icc_self hτ)
    rw [AffineMap.lineMap_apply_module, ← hy] at hl'
    rw [hl', hu x₀ hx₀t]
    have h2 := congrArg Complex.re h0
    have h3 := congrArg Complex.im h0
    simp only [cornerNormal, normalCoord, Complex.zero_re, Complex.zero_im] at h2 h3
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    fin_cases i <;> simp [sheetPoint, P, LineField.planeCoord, h2, h3]
  have hez : cornerCoord A (g v) z = sheetPoint (P x₀ + τ • (P x - P x₀)) := by
    rw [hu z hzmem, e]
    exact congrArg sheetPoint hzP
  have hyz := hA.frame.injOn_cornerCoord (hsub (openFace_subset_convexHull r hyr))
    (hsub (convexHull_mono (Finset.coe_subset.2 htr.subset) hzmem)) (hey.trans hez.symm)
  exact htr.not_subset (face_subset_of_mem hr ht.1 hyr (hyz ▸ hzmem))

/-- Near an inner point of the triangle the normal coordinates of two corners differ by a function
with a logarithm. -/
theorem IsSetting.exists_log_cornerNormal_near (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hA' : IsCornerFrame X (g w) κ' A' p)
    (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p) (hw : w ∈ range p) {x₀ : E}
    (hx₀ : x₀ ∈ openFace (Finset.univ.image p)) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∃ l : E → ℂ,
      ContinuousOn l (openStarDiff K (Finset.univ.image p) ∩ U) ∧
        ∀ x ∈ openStarDiff K (Finset.univ.image p) ∩ U,
          Complex.exp (l x) = cornerNormal A' (g w) x / cornerNormal A (g v) x := by
  set t := Finset.univ.image p with htdef
  have hcoe : (t : Set E) = range p := by simp [t]
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  have hvX : v ∈ X := ht.2 (hcoe ▸ hv)
  have hwX : w ∈ X := ht.2 (hcoe ▸ hw)
  have htv := h.convexHull_subset_image hvX ht.1 (subset_convexHull ℝ _ (hcoe ▸ hv))
  have htw := h.convexHull_subset_image hwX ht.1 (subset_convexHull ℝ _ (hcoe ▸ hw))
  have hx₀t := openFace_subset_convexHull t hx₀
  have hcv := h.cubeCoord_mem_ball hvX ht.1 (Finset.mem_coe.1 (hcoe ▸ hv)) hx₀
  obtain ⟨δ, Gv, hδ, hGv, hGvsub, hGvc, -⟩ := h.exists_frameCube hvX hA.frame hcv
  obtain ⟨δ', Gw, hδ', hGw, hGwsub, hGwc, hGwmem⟩ := h.exists_frameCube hwX hA'.frame
    (h.cubeCoord_mem_ball hwX ht.1 (Finset.mem_coe.1 (hcoe ▸ hw)) hx₀)
  set ξ := cornerCoord A (g v)
  set ξ' := cornerCoord A' (g w)
  change ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, ξ (Gv q) = ξ x₀ + δ • q at hGvc
  change ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, ξ' (Gw q) = ξ' x₀ + δ' • q at hGwc
  change ∀ x ∈ g w '' Icc (-1) 1, δ'⁻¹ • (ξ' x - ξ' x₀) ∈ Icc (-1 : Fin 4 → ℝ) 1 →
    x ∈ Gw '' Icc (-1) 1 at hGwmem
  set u₀ := LineField.planeCoord (ξ x₀)
  set u₁ := LineField.planeCoord (ξ' x₀)
  have hq₀ : ξ x₀ = sheetPoint u₀ := (hA.inSheet _ (hcoe ▸ hx₀t)).eq_sheetPoint
  have hq₁ : ξ' x₀ = sheetPoint u₁ := (hA'.inSheet _ (hcoe ▸ hx₀t)).eq_sheetPoint
  have hGv0 : Gv 0 = x₀ := by
    refine hA.frame.injOn_cornerCoord (hGvsub ⟨0, by simp, rfl⟩) (htv hx₀t) ?_
    show ξ (Gv 0) = ξ x₀
    rw [hGvc 0 (by simp), smul_zero, add_zero]
  have hball := closedBall_zero_one_eq ▸ (ball_subset_closedBall (x := (0 : Fin 4 → ℝ)) (ε := 1))
  -- a neighbourhood in the chart that goes into the other chart
  obtain ⟨U₀, hU₀, hxU₀, hU₀sub⟩ := exists_star_nhds h.isManifold.1 ht.1 hx₀
  obtain ⟨O, hO, hxO, hOsub⟩ : ∃ O : Set E, IsOpen O ∧ x₀ ∈ O ∧ ∀ x ∈ O ∩ g w '' Icc (-1) 1,
      δ'⁻¹ • (ξ' x - ξ' x₀) ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
    have hc : ContinuousWithinAt (fun x => δ'⁻¹ • (ξ' x - ξ' x₀)) (g w '' Icc (-1) 1) x₀ :=
      (continuous_const_smul δ'⁻¹).continuousAt.comp_continuousWithinAt
        (((h.continuousOn_cornerCoord hwX A') x₀ (htw hx₀t)).sub continuousWithinAt_const)
    obtain ⟨O, hO, hxO, hsub⟩ := mem_nhdsWithin.1 (hc.preimage_mem_nhdsWithin
      (isOpen_ball.mem_nhds (show δ'⁻¹ • (ξ' x₀ - ξ' x₀) ∈ ball (0 : Fin 4 → ℝ) 1 by simp)))
    exact ⟨O, hO, hxO, fun x hx => hball (hsub hx)⟩
  -- plane points near the centre are points of the triangle
  obtain ⟨wt, hwt, hwt1, hwtx⟩ := id hx₀
  rw [Finset.sum_image hp.1.injOn, Fin.sum_univ_three] at hwt1 hwtx
  have hwt' : ∀ i, 0 < wt (p i) := fun i => hwt _ (by simp [t])
  have hu₀ : u₀ = wt (p 0) • LineField.planeCoord (ξ (p 0)) +
      wt (p 1) • LineField.planeCoord (ξ (p 1)) + wt (p 2) • LineField.planeCoord (ξ (p 2)) := by
    have := (h.planeCoord_listed hp hv A (hwt' 0).le (hwt' 1).le (hwt' 2).le hwt1).2
    rwa [hwtx] at this
  obtain ⟨π, hπ0, hπ1, hπ2, hπdet⟩ := exists_affine_turn (a' := LineField.planeCoord (ξ' (p 0)))
    (b' := LineField.planeCoord (ξ' (p 1))) (c' := LineField.planeCoord (ξ' (p 2)))
    hA.turn_pos.ne'
  have hπpos : 0 < LinearMap.det π.linear :=
    pos_of_mul_pos_left (hπdet.symm ▸ hA'.turn_pos) hA.turn_pos.le
  have hplanec : Continuous fun q : Fin 4 → ℝ => u₀ + δ • LineField.planeCoord q :=
    continuous_const.add (LineField.continuous_planeCoord.const_smul δ)
  obtain ⟨V, hVsub, hV, h0V⟩ := _root_.mem_nhds_iff.1 ((hplanec.tendsto' 0 u₀ (by
    rw [← planeLinear_apply, map_zero, smul_zero, add_zero])).eventually
    (hu₀ ▸ eventually_exists_weights hA.turn_pos.ne' (hwt' 0) (hwt' 1) (hwt' 2) hwt1))
  set U : Set (Fin 4 → ℝ) := (ball 0 1 ∩ Gv ⁻¹' (U₀ ∩ O)) ∩ V
  have hU : IsOpen U :=
    ((hGv.1.continuousOn.mono hball).isOpen_inter_preimage isOpen_ball (hU₀.inter hO)).inter hV
  have hUc : U ⊆ Icc (-1) 1 := fun q hq => hball hq.1.1
  have himage : ∀ x ∈ K.space ∩ U₀, x ∈ g v '' Icc (-1) 1 ∧ x ∈ g w '' Icc (-1) 1 := by
    intro x hx
    obtain ⟨s, hs, hts, hxs⟩ := hU₀sub x hx
    exact ⟨h.convexHull_subset_image hvX hs
        (subset_convexHull ℝ _ (Finset.coe_subset.2 hts (hcoe ▸ hv)))
        (openFace_subset_convexHull s hxs),
      h.convexHull_subset_image hwX hs
        (subset_convexHull ℝ _ (Finset.coe_subset.2 hts (hcoe ▸ hw)))
        (openFace_subset_convexHull s hxs)⟩
  have hK : ∀ q ∈ U, Gv q ∈ K.space := fun q hq => h.isSubdivision.space_eq.symm.subset
    (h.image_subset v hvX (hGvsub (mem_image_of_mem _ (hUc hq))))
  have hUg : MapsTo Gv U (Gw '' Icc (-1) 1) := fun q hq => by
    obtain ⟨-, hxw⟩ := himage _ ⟨hK q hq, hq.1.2.1⟩
    exact hGwmem _ hxw (hOsub _ ⟨hq.1.2.2, hxw⟩)
  have hinv : ∀ q ∈ U, Function.invFunOn Gw (Icc (-1) 1) (Gv q) = δ'⁻¹ • (ξ' (Gv q) - ξ' x₀) := by
    intro q hq
    obtain ⟨q', hq', e⟩ := hUg hq
    rw [← e, hGw.1.1.leftInvOn_invFunOn hq', hGwc q' hq', add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hδ'.ne', one_smul]
  -- the map of the plane
  let a : ℂ →ᵃ[ℝ] ℂ := (δ'⁻¹ • LinearMap.id : ℂ →ₗ[ℝ] ℂ).toAffineMap.comp
    ((π.comp ((δ • LinearMap.id : ℂ →ₗ[ℝ] ℂ).toAffineMap + AffineMap.const ℝ ℂ u₀)) -
      AffineMap.const ℝ ℂ u₁)
  have ha : ∀ z, a z = δ'⁻¹ • (π (δ • z + u₀) - u₁) := fun z => rfl
  have hadet : 0 < LinearMap.det a.linear := by
    have : a.linear = (δ'⁻¹ * δ) • π.linear := by
      refine LinearMap.ext fun z => ?_
      simp [a, mul_smul, -Complex.real_smul]
    rw [this, LinearMap.det_smul]
    exact mul_pos (pow_pos (mul_pos (inv_pos.2 hδ') hδ) _) hπpos
  have hplane : ∀ q ∈ U, normalCoord q = 0 →
      sheetCoord (Function.invFunOn Gw (Icc (-1) 1) (Gv q)) = (a (sheetCoord q).1, 0) := by
    intro q hq hq0
    obtain ⟨l, m, n, hl, hm, hn, h1, e⟩ := hVsub hq.2
    obtain ⟨hy, hyP⟩ := h.planeCoord_listed hp hv A hl.le hm.le hn.le h1
    obtain ⟨-, hyP'⟩ := h.planeCoord_listed hp hw A' hl.le hm.le hn.le h1
    set y := l • p 0 + m • p 1 + n • p 2
    change LineField.planeCoord (ξ y) = _ at hyP
    change LineField.planeCoord (ξ' y) = _ at hyP'
    have h2 : q 2 = 0 := congrArg Complex.re hq0
    have h3 : q 3 = 0 := congrArg Complex.im hq0
    have hξy : ξ y = sheetPoint (u₀ + δ • LineField.planeCoord q) := by
      rw [show ξ y = sheetPoint (LineField.planeCoord (ξ y)) from (hA.inSheet y hy).eq_sheetPoint]
      exact congrArg sheetPoint (hyP.trans e.symm)
    have hyq : Gv q = y := by
      refine hA.frame.injOn_cornerCoord (hGvsub (mem_image_of_mem _ (hUc hq))) (htv (hcoe ▸ hy)) ?_
      show ξ (Gv q) = ξ y
      rw [hGvc q (hUc hq), hξy, hq₀]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply]
      fin_cases i <;> simp [sheetPoint, LineField.planeCoord, h2, h3]
    have hπy : LineField.planeCoord (ξ' y) = π (u₀ + δ • LineField.planeCoord q) := by
      have hdec : ∀ z, π z = π.linear z + π 0 := fun z => congrFun π.decomp z
      rw [hyP', e, ← hπ0, ← hπ1, ← hπ2, hdec (_ + _), hdec (LineField.planeCoord (ξ (p 0))),
        hdec (LineField.planeCoord (ξ (p 1))), hdec (LineField.planeCoord (ξ (p 2)))]
      simp only [map_add, map_smul]
      rw [show l = 1 - m - n by linarith]
      module
    rw [hinv q hq, hyq, show ξ' y = sheetPoint (LineField.planeCoord (ξ' y)) from
      (hA'.inSheet y hy).eq_sheetPoint, hπy, hq₁, ha,
      show (sheetCoord q).1 = LineField.planeCoord q from rfl, add_comm (δ • _)]
    apply Prod.ext
    · show LineField.planeCoord _ = _
      rw [← planeLinear_apply, map_smul, map_sub, planeLinear_apply, planeLinear_apply,
        planeCoord_sheetPoint, planeCoord_sheetPoint]
    · show normalCoord _ = 0
      simp [normalCoord, sheetPoint, Complex.ext_iff]
  -- a box about the centre
  have h0U : (0 : Fin 4 → ℝ) ∈ U := by
    refine ⟨⟨mem_ball_self one_pos, ?_⟩, h0V⟩
    show Gv 0 ∈ U₀ ∩ O
    rw [hGv0]; exact ⟨hxU₀, hxO⟩
  have hsc : Continuous fun u : ℂ => sheetCoord.symm (u, (0 : ℂ)) :=
    sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hsc.tendsto' 0 0 (map_zero sheetCoord.symm)).eventually (hU.mem_nhds h0U))
  obtain ⟨r, hr, l, hlc, hl⟩ := exists_normalCoord_transition hGv hGw hU hUc hUg a hadet.ne'
    hplane (isCompact_closedBall 0 ρ) (convex_closedBall 0 ρ)
    (by rw [interior_closedBall _ hρ.ne']; exact ⟨0, mem_ball_self hρ⟩) fun u hu => hρU hu
  -- back in the manifold
  set Θ : E → ℂ × ℂ := fun x => sheetCoord (δ⁻¹ • (ξ x - ξ x₀))
  have hΘc : ContinuousOn Θ (g v '' Icc (-1) 1) :=
    sheetCoord.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
      ((continuous_const_smul δ⁻¹).comp_continuousOn
        ((h.continuousOn_cornerCoord hvX A).sub continuousOn_const))
  obtain ⟨U', hU', hxU', hU'sub⟩ := mem_nhdsWithin.1 ((hΘc x₀ (htv hx₀t)).preimage_mem_nhdsWithin
    (((isOpen_ball (x := (0 : ℂ)) (ε := ρ)).prod (isOpen_ball (x := (0 : ℂ)) (ε := r))).mem_nhds
      (show Θ x₀ ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) r by simp [Θ, hρ, hr])))
  have hbox : ∀ x ∈ openStarDiff K t ∩ U',
      Θ x ∈ closedBall 0 ρ ×ˢ (ball (0 : ℂ) r \ {0}) ∧ (Θ x).2 = δ⁻¹ • cornerNormal A (g v) x := by
    intro x hx
    obtain ⟨hxi, hne⟩ := h.openStarDiff_spec hA hp hv hx.1
    obtain ⟨h1, h2⟩ := hU'sub ⟨hx.2, hxi⟩
    have e : (Θ x).2 = δ⁻¹ • cornerNormal A (g v) x := by
      show normalCoord (δ⁻¹ • (ξ x - ξ x₀)) = _
      rw [hq₀]
      apply Complex.ext <;> simp [normalCoord, cornerNormal, ξ, sheetPoint, Matrix.vecHead, Matrix.vecTail]
    exact ⟨⟨ball_subset_closedBall h1, h2, fun h0 => hne (by
      rw [mem_singleton_iff, e, smul_eq_zero] at h0
      exact h0.resolve_left (inv_ne_zero hδ.ne'))⟩, e⟩
  refine ⟨U', hU', hxU', fun x => l (Θ x) + Real.log (δ' / δ), ?_, fun x hx => ?_⟩
  · exact ((hlc.comp (hΘc.mono fun x hx => (h.openStarDiff_spec hA hp hv hx.1).1)
      fun x hx => (hbox x hx).1).add continuousOn_const)
  · obtain ⟨hb, e⟩ := hbox x hx
    obtain ⟨hqU, hl⟩ := hl (Θ x) hb
    rw [LinearEquiv.symm_apply_apply] at hqU hl
    set q := δ⁻¹ • (ξ x - ξ x₀)
    have hGq : Gv q = x := by
      refine hA.frame.injOn_cornerCoord (hGvsub (mem_image_of_mem _ (hUc hqU)))
        (h.openStarDiff_spec hA hp hv hx.1).1 ?_
      show ξ (Gv q) = ξ x
      rw [hGvc q (hUc hqU), smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
    rw [hinv q hqU, hGq, if_pos hadet, zpow_one, e] at hl
    have hne := (h.openStarDiff_spec hA hp hv hx.1).2
    have hl' : δ'⁻¹ • cornerNormal A' (g w) x =
        δ⁻¹ • cornerNormal A (g v) x * Complex.exp (l (Θ x)) := by
      rw [← hl, hq₁]
      apply Complex.ext <;> simp [normalCoord, cornerNormal, ξ', sheetPoint, Matrix.vecHead, Matrix.vecTail]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (div_pos hδ' hδ), eq_div_iff hne]
    simp only [Complex.real_smul, Complex.ofReal_inv] at hl'
    have h1 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    have h2 : (δ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ'.ne'
    field_simp at hl'
    push_cast
    field_simp
    linear_combination -hl'

/-- **Round a triangle.**  Off a triangle, in its open star, the normal coordinates of two of its
corners differ by a function with a logarithm. -/
theorem IsSetting.exists_log_cornerNormal [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hA' : IsCornerFrame X (g w) κ' A' p)
    (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p) (hw : w ∈ range p) :
    ∃ l : E → ℂ, ContinuousOn l (openStarDiff K (Finset.univ.image p)) ∧
      ∀ x ∈ openStarDiff K (Finset.univ.image p),
        Complex.exp (l x) = cornerNormal A' (g w) x / cornerNormal A (g v) x := by
  set t := Finset.univ.image p with htdef
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  obtain ⟨x₀, hx₀⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht.1)
  obtain ⟨U, hU, hxU, l, hlc, hl⟩ := h.exists_log_cornerNormal_near hA hA' hp hv hw hx₀
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hU x₀ hxU
  have hbd : Bornology.IsBounded K.space :=
    (h.isManifold.1.isCompact_biUnion fun r _ =>
      r.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  obtain ⟨R, hR⟩ := hbd.subset_closedBall x₀
  set r₀ := min (1 : ℝ) (η / (|R| + 1))
  have hr₀ : 0 < r₀ := lt_min one_pos (div_pos hη (by positivity))
  have hr₁ : r₀ ≤ 1 := min_le_left _ _
  set Ω := openStarDiff K t
  let H : ℝ × E → E := fun q => (1 - (r₀ + q.1 * (1 - r₀))) • x₀ + (r₀ + q.1 * (1 - r₀)) • q.2
  have hρ : ∀ q : ℝ, q ∈ Icc (0 : ℝ) 1 → 0 < r₀ + q * (1 - r₀) ∧ r₀ + q * (1 - r₀) ≤ 1 :=
    fun q hq => ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
  have hm : MapsTo H (Icc 0 1 ×ˢ Ω) Ω := fun q hq => by
    obtain ⟨r, hr, htr, hxr⟩ := hq.2
    exact ⟨r, hr, htr, combo_mem_openFace
      (convexHull_mono (Finset.coe_subset.2 htr.subset) (openFace_subset_convexHull t hx₀)) hxr
      (hρ _ hq.1).1 (hρ _ hq.1).2⟩
  have h0 : ∀ x ∈ Ω, H (0, x) ∈ Ω ∩ U := fun x hx => by
    refine ⟨hm ⟨left_mem_Icc.2 zero_le_one, hx⟩, hηU ?_⟩
    obtain ⟨r, hr, -, hxr⟩ := hx
    have hd := mem_closedBall_iff_norm.1 (hR (openFace_subset_space hr hxr))
    rw [mem_ball_iff_norm, show H (0, x) - x₀ = r₀ • (x - x₀) by simp [H]; module, norm_smul,
      Real.norm_of_nonneg hr₀.le]
    calc r₀ * ‖x - x₀‖ ≤ η / (|R| + 1) * |R| :=
          mul_le_mul (min_le_right _ _) (hd.trans (le_abs_self R)) (norm_nonneg _) (by positivity)
      _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith [mul_add η |R| 1]
  have hF : ∀ {B : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {u : E}, u ∈ range p →
      (∃ κ₀, IsCornerFrame X (g u) κ₀ B p) → ContinuousOn (cornerNormal B (g u)) Ω := by
    rintro B u hu ⟨κ₀, hB⟩
    have hcn : Continuous (normalCoord : (Fin 4 → ℝ) → ℂ) :=
      ((continuous_snd.comp sheetCoord.toLinearMap.continuous_of_finiteDimensional).congr
        fun q => rfl)
    exact hcn.comp_continuousOn ((h.continuousOn_cornerCoord (ht.2 (by simpa [t] using hu)) B).mono
      fun x hx => (h.openStarDiff_spec hB hp hu hx).1)
  obtain ⟨L, hLc, hL, -⟩ := Complex.exists_continuousOn_log_of_shrink (Ω := Ω) (U := Ω ∩ U) (H := H)
    (by fun_prop) (fun x _ => by simp [H]) hm h0
    (F := fun x => cornerNormal A' (g w) x / cornerNormal A (g v) x)
    ((hF hw ⟨_, hA'⟩).div (hF hv ⟨_, hA⟩) fun x hx => (h.openStarDiff_spec hA hp hv hx).2)
    (fun x hx => div_ne_zero (h.openStarDiff_spec hA' hp hw hx).2
      (h.openStarDiff_spec hA hp hv hx).2) hlc hl
  exact ⟨L, hLc, hL⟩

end Canon.ShadowRow

end
