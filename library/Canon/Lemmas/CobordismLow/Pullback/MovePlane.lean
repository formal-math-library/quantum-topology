import Canon.Lemmas.CobordismLow.SurfaceImage
import Canon.Lemmas.CobordismLow.TimeImage
import Canon.Lemmas.Manifold.SubmersionChart

/-!
# Maps of the plane of heights and times, acting on surfaces

A map of the plane moves the points of `ℝ × (ℝ × ℓ²)` and keeps their positions. A function of the
plane with a nonzero differential is, near a point, the second coordinate of a diffeomorphism of
the plane whose differential is a given one.

## Main definitions

* `CobordismLow.movePlane`: the map of points given by a map of the plane.
* `CobordismLow.planeLinear`: its differential.
* `CobordismLow.Retractable.ofPlane`: a partial diffeomorphism of the plane, for images of surfaces.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A linear map of the plane of heights and times, extended by the identity of the positions. -/
def planeLinear (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : SurfaceSpace →L[ℝ] SurfaceSpace :=
  let P := L.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp P).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp P).prod
      ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))

/-- The value of the extended map. -/
theorem planeLinear_apply (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v : SurfaceSpace) :
    planeLinear L v = ((L (heightTime v)).1, ((L (heightTime v)).2, v.2.2)) :=
  rfl

/-- The identity of the plane is extended to the identity. -/
@[simp]
theorem planeLinear_id (v : SurfaceSpace) :
    planeLinear (ContinuousLinearMap.id ℝ (ℝ × ℝ)) v = v :=
  rfl

/-- The extension of an injective map is injective. -/
theorem injective_planeLinear {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : Function.Injective L) :
    Function.Injective (planeLinear L) := fun v w h ↦ by
  rw [planeLinear_apply, planeLinear_apply, Prod.ext_iff, Prod.ext_iff] at h
  have h1 : heightTime v = heightTime w := hL (Prod.ext h.1 h.2.1)
  exact Prod.ext (congrArg Prod.fst h1 :) (Prod.ext (congrArg Prod.snd h1 :) h.2.2)

/-- A smooth field of maps of the plane applied to a smooth field of vectors is smooth. -/
theorem contDiffOn_planeLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A : E → ℝ × ℝ →L[ℝ] ℝ × ℝ} {v : E → SurfaceSpace} {n : ℕ∞ω} (hA : ContDiffOn ℝ n A s)
    (hv : ContDiffOn ℝ n v s) : ContDiffOn ℝ n (fun z ↦ planeLinear (A z) (v z)) s := by
  have h := hA.clm_apply ((contDiff_fst.comp_contDiffOn hv).prodMk
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hv))
  exact (contDiff_fst.comp_contDiffOn h).prodMk ((contDiff_snd.comp_contDiffOn h).prodMk
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hv))

/-- The map of points which moves the height and the time by a map of the plane. -/
def movePlane (f : ℝ × ℝ → ℝ × ℝ) (q : SurfaceSpace) : SurfaceSpace :=
  ((f (heightTime q)).1, ((f (heightTime q)).2, q.2.2))

/-- The height and the time of a moved point. -/
@[simp]
theorem heightTime_movePlane (f : ℝ × ℝ → ℝ × ℝ) (q : SurfaceSpace) :
    heightTime (movePlane f q) = f (heightTime q) :=
  rfl

/-- A map of the plane which is smooth on a set moves the points over that set smoothly. -/
theorem contDiffOn_movePlane {f : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (movePlane f) (heightTime ⁻¹' U) := by
  have h := hf.comp contDiff_heightTime.contDiffOn (s := heightTime ⁻¹' U) fun _ hq ↦ hq
  exact (contDiff_fst.comp_contDiffOn h).prodMk ((contDiff_snd.comp_contDiffOn h).prodMk
    (contDiff_snd.comp contDiff_snd).contDiffOn)

/-- A smooth map of the plane moves the points smoothly. -/
theorem contDiff_movePlane {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (movePlane f) :=
  contDiffOn_univ.1 (contDiffOn_movePlane hf.contDiffOn (U := univ))

/-- The differential of the map of points is that of the map of the plane. -/
theorem hasFDerivAt_movePlane {f : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {q : SurfaceSpace}
    (hf : HasFDerivAt f L (heightTime q)) : HasFDerivAt (movePlane f) (planeLinear L) q := by
  have h : HasFDerivAt heightTime ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
      ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))
      q := hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp q hasFDerivAt_snd)
  have h' := hf.comp q h
  exact h'.fst.prodMk (h'.snd.prodMk (hasFDerivAt_snd.comp q hasFDerivAt_snd))

/-- A partial diffeomorphism of the plane, as a map along which surfaces can be carried. -/
def Retractable.ofPlane (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (h : ContDiffOn ℝ ∞ e e.source) (h' : ContDiffOn ℝ ∞ e.symm e.target) :
    Retractable SurfaceSpace SurfaceSpace where
  toFun := movePlane e
  invFun := movePlane e.symm
  source := heightTime ⁻¹' e.source
  target := heightTime ⁻¹' e.target
  isOpen_source := e.open_source.preimage continuous_heightTime
  isOpen_target := e.open_target.preimage continuous_heightTime
  contDiffOn_toFun := contDiffOn_movePlane h
  contDiffOn_invFun := contDiffOn_movePlane h'
  map_source _ hq := e.map_source hq
  left_inv q hq := by
    have h : e.symm (e (heightTime q)) = heightTime q := e.left_inv hq
    exact Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) rfl)

/-- A function whose derivative along an automorphism of the plane is the second coordinate is,
near the point, the second coordinate of a diffeomorphism of the plane whose inverse has that
automorphism as differential. -/
theorem exists_openPartialHomeomorph_snd {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {x : ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : Function.Injective L) (hgL : ∀ v, fderiv ℝ g x (L v) = v.2) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), x ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ (∀ y ∈ e.source, (e y).2 = g y) ∧
      HasFDerivAt e.symm L (e x) := by
  have hb : Function.Bijective (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
    ⟨hL, LinearMap.injective_iff_surjective.1 hL⟩
  let L' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hb).toContinuousLinearEquiv
  have hL' : ∀ v, L' v = L v := fun _ ↦ rfl
  set Φ : ℝ × ℝ → ℝ × ℝ := fun y ↦ ((L'.symm y).1, g y)
  have hΦ : ContDiff ℝ ∞ Φ := (contDiff_fst.comp L'.symm.contDiff).prodMk hg
  have hd : HasFDerivAt Φ (L'.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) x := by
    refine ((L'.symm.hasFDerivAt (x := x)).fst.prodMk
      (hg.differentiable (by simp) x).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    refine Prod.ext rfl ?_
    change fderiv ℝ g x v = (L'.symm v).2
    rw [← hgL, ← hL', L'.apply_symm_apply]
  obtain ⟨e, hx, -, heq, he, he'⟩ := Manifold.exists_openPartialHomeomorph_of_bijective_fderiv
    (J := modelWithCornersSelf ℝ (ℝ × ℝ)) (f := Φ) (p := x) isOpen_univ (mem_univ x)
    hΦ.contMDiff.contMDiffOn (by
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_id, id_eq, hd.fderiv]
      exact L'.symm.bijective)
  refine ⟨e, hx, he.contDiffOn, he'.contDiffOn, fun y hy ↦ congrArg Prod.snd (heq y hy), ?_⟩
  have h1 := e.hasFDerivAt_symm (a := e x) (f' := L'.symm) (e.map_source hx) (by
    rw [e.left_inv hx]
    exact hd.congr_of_eventuallyEq (eventuallyEq_of_mem (e.open_source.mem_nhds hx) heq))
  exact h1

end CobordismLow
