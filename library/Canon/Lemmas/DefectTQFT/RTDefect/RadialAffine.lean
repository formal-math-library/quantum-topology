/-
Radial images of affine simplices in round spheres.
-/
import Canon.Lemmas.Triangulation.SpherePositiveOrdering

/-!
# Radial images of affine simplices

An open affine simplex in `ℝⁿ⁺¹` that misses the origin has a smooth radial image in the sphere,
which preserves orientation exactly when its vertices have positive determinant.  This is
`Manifold.preservesAt_facetRadial_iff` for vertices in any position.

## Main results

* `DefectTQFT.RTDefect.preservesAt_of_radial_iff`.
-/

open scoped Manifold
open Module Manifold

noncomputable section

namespace DefectTQFT.RTDefect

variable {n : ℕ}

/-- The combination of vertices with the barycentric coordinates of `t` along `s` is the affine
point of `t`. -/
theorem sum_map_barycentric_smul {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) (s : Fin (n + 1) → ι) (t : TriangulationB.openSimplex n) :
    ∑ i, stdSimplex.map s (TriangulationB.barycentric t) i • v i =
      v (s 0) + ∑ i, t.1 i • (v (s i.succ) - v (s 0)) := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun a (ha : a ∈ Finset.univ.filter fun a => s a = i) =>
      congrArg (fun b => TriangulationB.barycentric t a • v b)
        (Finset.mem_filter.1 ha).2.symm) ?_
  rw [Finset.sum_fiberwise Finset.univ s
    fun a => TriangulationB.barycentric t a • v (s a), Fin.sum_univ_succ]
  show (1 - ∑ i, t.1 i) • v (s 0) + ∑ i, t.1 i • v (s i.succ) = _
  simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
  abel

section Radial

variable {f : TriangulationB.openSimplex n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
  (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
  (h0 : ∀ t : TriangulationB.openSimplex n, w 0 + ∑ i, t.1 i • (w i.succ - w 0) ≠ 0)
  (hf : ∀ t : TriangulationB.openSimplex n, (f t : EuclideanSpace ℝ (Fin (n + 1))) =
    ‖w 0 + ∑ i, t.1 i • (w i.succ - w 0)‖⁻¹ • (w 0 + ∑ i, t.1 i • (w i.succ - w 0)))

include h0 hf

/-- The radial image of an open affine simplex that misses the origin is smooth. -/
theorem contMDiff_of_radial : ContMDiff (𝓡 n) (𝓡 n) 1 f := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have e : f = Set.codRestrict (fun t =>
    ((f t : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1)))) _ (fun t => (f t).2) := rfl
  rw [e]
  refine ContMDiff.codRestrict_sphere ?_ _
  intro t
  have hL : ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin n) =>
      w 0 + ∑ i, y i • (w i.succ - w 0) :=
    contDiff_const.add (ContDiff.sum fun i _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).smul contDiff_const)
  rw [funext hf]
  exact ((((hL.contDiffAt.norm ℝ (h0 t)).inv (norm_ne_zero_iff.2 (h0 t))).smul
    hL.contDiffAt).contMDiffAt).comp t contMDiff_subtype_val.contMDiffAt

/-- The radial image of an open affine simplex that misses the origin preserves orientation at a
point exactly when its vertices have positive determinant. -/
theorem preservesAt_of_radial_iff (t : TriangulationB.openSimplex n) :
    ((Orientation.euclidean n).restrictOpens (TriangulationB.openSimplex n)).PreservesAt
        (sphereOrientation n) f t ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det w := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set g : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun y => if h : y ∈ TriangulationB.openSimplex n then f ⟨y, h⟩
      else ⟨EuclideanSpace.single 0 1, by simp⟩
  have hfe : ∀ y : TriangulationB.openSimplex n, g y.1 = f y := fun y => dif_pos y.2
  have hfd : MDifferentiableAt (𝓡 n) (𝓡 n) g t.1 :=
    (contMDiffAt_of_eq_on_opens (contMDiff_of_radial w h0 hf) hfe t).mdifferentiableAt one_ne_zero
  have hcomp : g ∘ Subtype.val = f := funext hfe
  have hiff : ((Orientation.euclidean n).restrictOpens (TriangulationB.openSimplex n)).PreservesAt
      (sphereOrientation n) f t ↔
        (Orientation.euclidean n).PreservesAt (sphereOrientation n) g t.1 := by
    rw [← hcomp]
    exact ⟨fun h => Orientation.PreservesAt.of_comp_right
        (Orientation.restrictOpens_preserves _ _ t) h hfd
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      fun h => h.comp (Orientation.restrictOpens_preserves _ _ t) hfd
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)⟩
  rw [hiff, preservesAt_euclidean_sphereOrientation_iff n hfd]
  set L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => w 0 + ∑ i, y i • (w i.succ - w 0)
  set B : Fin n → EuclideanSpace ℝ (Fin (n + 1)) := fun j => w j.succ - w 0
  set a : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ‖L y‖⁻¹
  have ha : 0 < a t.1 := inv_pos.2 (norm_pos_iff.2 (h0 t))
  have hev : (fun y => (g y : EuclideanSpace ℝ (Fin (n + 1)))) =ᶠ[nhds t.1]
      fun y => a y • L y := by
    filter_upwards [(TriangulationB.openSimplex n).2.mem_nhds t.2] with y hy
    exact (congrArg Subtype.val (hfe ⟨y, hy⟩)).trans (hf ⟨y, hy⟩)
  have hL : HasFDerivAt L (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (B i)) t.1 :=
    (HasFDerivAt.fun_sum fun i _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := t.1)).smul_const (B i)).const_add _
  have hd : DifferentiableAt ℝ a t.1 :=
    (hL.differentiableAt.norm ℝ (h0 t)).inv (norm_ne_zero_iff.2 (h0 t))
  have hcol : (fun j : Fin n => fderiv ℝ (fun y => (g y : EuclideanSpace ℝ (Fin (n + 1)))) t.1
      (EuclideanSpace.single j (1 : ℝ))) = fun j => a t.1 • B j +
        ((fderiv ℝ a t.1 (EuclideanSpace.single j (1 : ℝ))) / a t.1) • (a t.1 • L t.1) := by
    funext j
    rw [hev.fderiv_eq, (hd.hasFDerivAt.fun_smul hL).fderiv]
    simp [smul_smul, ha.ne', Finset.sum_ite_eq', ite_smul]
  rw [hcol, show (g t.1 : EuclideanSpace ℝ (Fin (n + 1))) = a t.1 • L t.1 from
    (congrArg Subtype.val (hfe t)).trans (hf t), det_cons_add_smul_const]
  set e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have h1 : (Fin.cons (a t.1 • L t.1) fun j => a t.1 • B j) =
      fun i => a t.1 • (Fin.cons (L t.1) B : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  have h2 : e.det (Fin.cons (L t.1) B) = e.det w := by
    have hsplit : L t.1 = w 0 + ∑ i, t.1 i • B i := rfl
    rw [← Fin.update_cons_zero (x := w 0), hsplit]
    rw [AlternatingMap.map_update_add, AlternatingMap.map_update_sum]
    simp only [AlternatingMap.map_update_smul]
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero, Fin.update_cons_zero]
    · have hB : B = fun j => w j.succ + (-1 : ℝ) • w 0 :=
        funext fun j => by simp only [B, neg_smul, one_smul, sub_eq_add_neg]
      rw [hB, det_cons_add_smul_const]
      congr 1
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    · rw [AlternatingMap.map_eq_zero_of_eq e.det _ (i := 0) (j := i.succ) ?_
        (Fin.succ_ne_zero i).symm, smul_zero]
      simp
  rw [h1, AlternatingMap.map_smul_univ, h2, smul_eq_mul]
  exact mul_pos_iff_of_pos_left (Finset.prod_pos fun _ _ => ha)

end Radial

end DefectTQFT.RTDefect

end
