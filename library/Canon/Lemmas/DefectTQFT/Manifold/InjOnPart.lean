/-
Injective local diffeomorphisms of open sets as partial homeomorphisms.
-/
import Canon.Lemmas.SurfaceDiagram.PlaneChart
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Injective local diffeomorphisms of open sets

A local diffeomorphism which is injective on an open set is a diffeomorphism of it onto an open
set.

## Main results

* `DefectTQFT.exists_openPartialHomeomorph_of_injOn`.
* `DefectTQFT.exists_planeChart_of_isOpen`, `DefectTQFT.exists_planeChart`: charts of a surface
  with boundary from open sets and discs of the plane.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DefectTQFT

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [Nonempty M] {n : WithTop ℕ∞}

/-- A local diffeomorphism injective on an open set is a diffeomorphism of it onto its image. -/
theorem exists_openPartialHomeomorph_of_injOn {f : M → N} {s : Set M} (hs : IsOpen s)
    (hf : ∀ x ∈ s, IsLocalDiffeomorphAt I J n f x) (hinj : InjOn f s) :
    ∃ φ : OpenPartialHomeomorph M N, φ.source = s ∧ φ.target = f '' s ∧ ⇑φ = f ∧
      ContMDiffOn I J n φ φ.source ∧ ContMDiffOn J I n φ.symm φ.target := by
  have hd : IsLocalDiffeomorphOn I J n f s := fun x => hf x x.2
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f s)
    hd.contMDiffOn.continuousOn ?_ hs, rfl, rfl, rfl, hd.contMDiffOn, ?_⟩
  · intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨x, hx⟩, hxV, rfl⟩
    show _ ∈ 𝓝 (f x)
    rw [← hd.isLocalHomeomorphOn.map_nhds_eq hx]
    refine mem_of_superset (image_mem_map (inter_mem (hV.mem_nhds hxV) (hs.mem_nhds hx))) ?_
    rintro _ ⟨y, ⟨hyV, hys⟩, rfl⟩
    exact ⟨⟨y, hys⟩, hyV, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, heq⟩ := hf x hx
    have hfx : Φ x = f x := (heq hxΦ).symm
    have hft : f x ∈ Φ.target := hfx ▸ Φ.map_source hxΦ
    have hΦs : ContMDiffAt J I n Φ.symm (f x) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hft)
    refine (hΦs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hmem : Φ.symm ⁻¹' s ∩ Φ.target ∈ 𝓝 (f x) :=
      inter_mem (hΦs.continuousAt.preimage_mem_nhds (hs.mem_nhds
        ((hfx ▸ Φ.left_inv hxΦ : Φ.symm (f x) = x).symm ▸ hx))) (Φ.open_target.mem_nhds hft)
    filter_upwards [hmem] with y hy
    have hfy : f (Φ.symm y) = y := (heq (Φ.map_target hy.2)).trans (Φ.right_inv hy.2)
    exact (congrArg (Function.invFunOn f s) hfy.symm).trans
      (hinj.leftInvOn_invFunOn hy.1)


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- An injective local diffeomorphism of an open set of the plane with bounded below first
coordinate gives a chart of the surface, with the coordinates moved into the half plane. -/
theorem exists_planeChart_of_isOpen {G : EuclideanSpace ℝ (Fin 2) → X}
    {O : Set (EuclideanSpace ℝ (Fin 2))} {M : ℝ} (hO : IsOpen O) (hlo : ∀ w ∈ O, -M < w 0)
    (hG : ∀ w ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ G w)
    (hinj : InjOn G O) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 2),
      e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X ∧ e.source = G '' O ∧
      ∀ w ∈ O, e.extend (𝓡∂ 2) (G w) = w + EuclideanSpace.single 0 M := by
  obtain ⟨φ₀, hsrc, htgt, hφ₀, hd, hd'⟩ := exists_openPartialHomeomorph_of_injOn
    hO hG hinj
  set ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    (Homeomorph.addRight (-EuclideanSpace.single 0 M)).toOpenPartialHomeomorph.restr
      {x | 0 < x 0} with hψ
  have ho : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have hψs : ψ.source = {x | 0 < x 0} := by
    simp [hψ, ho.interior_eq]
  set κ := Skein.SurfaceDiagram.halfPlaneChart ψ hψs.subset with hκ
  have h1 : ContDiffOn ℝ ∞ ψ ψ.source := (contDiff_id.add contDiff_const).contDiffOn
  have hsymm : ∀ x, ψ.symm x = x + EuclideanSpace.single 0 M := fun x =>
    (Homeomorph.symm_apply_eq _).2 (by simp)
  have h2 : ContDiffOn ℝ ∞ ψ.symm ψ.target :=
    (contDiff_id.add (contDiff_const (c := EuclideanSpace.single (0 : Fin 2) M))
      ).contDiffOn.congr fun x _ => hsymm x
  refine ⟨φ₀.symm ≫ₕ κ.symm, ?_, ?_, fun w hw => ?_⟩
  · refine (φ₀.symm ≫ₕ κ.symm).mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (Skein.SurfaceDiagram.contMDiffOn_halfPlaneChart_symm ψ hψs.subset h2).comp
        (hd'.mono inter_subset_left) fun x hx => hx.2
    · exact hd.comp ((Skein.SurfaceDiagram.contMDiffOn_halfPlaneChart ψ hψs.subset h1).mono
        inter_subset_left) fun y hy => hy.2
  · rw [OpenPartialHomeomorph.trans_source]
    refine Subset.antisymm (fun x hx => htgt ▸ hx.1) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨by rw [φ₀.symm_source, htgt]; exact mem_image_of_mem _ hw, ?_⟩
    show φ₀.symm (G w) ∈ ψ.target
    rw [← hφ₀, φ₀.left_inv (hsrc ▸ hw)]
    have h := hlo w hw
    refine ⟨trivial, ?_⟩
    show ψ.symm w ∈ interior {x | 0 < x 0}
    rw [ho.interior_eq, hsymm]
    show 0 < (w + EuclideanSpace.single 0 M : EuclideanSpace ℝ (Fin 2)) 0
    simp
    linarith
  · show (𝓡∂ 2) ((𝓡∂ 2).symm (ψ.symm (φ₀.symm (G w)))) = _
    rw [← hφ₀, φ₀.left_inv (hsrc ▸ hw)]
    have h := hlo w hw
    rw [hsymm, (𝓡∂ 2).right_inv ?_]
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (w + EuclideanSpace.single 0 M : EuclideanSpace ℝ (Fin 2)) 0
    simp
    linarith

/-- An injective local diffeomorphism of a small disc of the plane gives a chart of the surface,
with the coordinates moved into the half plane. -/
theorem exists_planeChart {G : EuclideanSpace ℝ (Fin 2) → X} {s : ℝ} (hs : s ≤ 1)
    (hG : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) s,
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ G w)
    (hinj : InjOn G (ball 0 s)) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 2),
      e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X ∧ e.source = G '' ball 0 s ∧
      ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) s,
        e.extend (𝓡∂ 2) (G w) = w + EuclideanSpace.single 0 2 :=
  exists_planeChart_of_isOpen isOpen_ball (fun w hw => by
    have h := (PiLp.norm_apply_le (p := 2) w 0).trans_lt (mem_ball_zero_iff.1 hw)
    rw [Real.norm_eq_abs] at h
    linarith [(abs_lt.1 h).1]) hG hinj

end DefectTQFT
