/-
Framed discs in a three-manifold, and pushes of points off closed sets.
-/
import Canon.Lemmas.EulerStructure.Vect.BallPush
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.EulerStructure.Vect.Sections
import Canon.Lemmas.EulerStructure.Vect.SimplexFrame
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.EulerStructure.Vect.FramedDisc.Core

/-!
# Framed discs

A framed disc carries a continuous family of isomorphisms of `ℝ × ℂ` with the tangent spaces, in
which a vector field becomes a map of the disc to `ℝ × ℂ`.

## Main definitions and results

* `EulerVect.FramedDisc`, `EulerVect.FramedDisc.coord`: the disc and the coordinates of a field.
* `EulerVect.exists_push_of_isPreconnected`: ball pushes which are the identity near a closed set.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

/-- Coordinates `ℝ × ℂ` on `ℝ³`. -/
def poleCoord : E3 ≃L[ℝ] ℝ × ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Complex.finrank_real_complex])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A disc in `M` with a continuous frame of `M` along it. -/
structure FramedDisc (ι : M → W) where
  /-- The disc. -/
  toFun : ℂ → M
  /-- The frames. -/
  frame : ℂ → (ℝ × ℂ) →L[ℝ] E3
  /-- The disc is continuous. -/
  continuousOn : ContinuousOn toFun (closedBall 0 1)
  /-- The disc is embedded. -/
  injOn : InjOn toFun (closedBall 0 1)
  /-- The frames are bijective. -/
  bijective : ∀ ζ ∈ closedBall (0 : ℂ) 1, Bijective (frame ζ)
  /-- The frames are continuous. -/
  continuousOn_frame :
    ContinuousOn (fun ζ => ambient ι (toFun ζ) ∘L frame ζ) (closedBall 0 1)

variable {ι : M → W}

namespace FramedDisc

/-- The coordinates of a vector field in the frames of a disc. -/
def coord (d : FramedDisc ι) (u : M → E3) (ζ : ℂ) : ℝ × ℂ :=
  poleCoord (pinv ((ambient ι (d.toFun ζ) ∘L d.frame ζ) ∘L (poleCoord : E3 →L[ℝ] ℝ × ℂ))
    (ambient ι (d.toFun ζ) (u (d.toFun ζ))))

/-- The coordinates are determined by the frames. -/
theorem coord_eq (d : FramedDisc ι) (hι : IsImmersion E3 ι) {u : M → E3} {ζ : ℂ}
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) {x : ℝ × ℂ} (hx : d.frame ζ x = u (d.toFun ζ)) :
    d.coord u ζ = x := by
  have hinj : Injective
      ((ambient ι (d.toFun ζ) ∘L d.frame ζ) ∘L (poleCoord : E3 →L[ℝ] ℝ × ℂ)) :=
    ((hι.injective_ambient _).comp (d.bijective ζ hζ).injective).comp poleCoord.injective
  have h : ambient ι (d.toFun ζ) (u (d.toFun ζ)) =
      ((ambient ι (d.toFun ζ) ∘L d.frame ζ) ∘L (poleCoord : E3 →L[ℝ] ℝ × ℂ))
        (poleCoord.symm x) := by
    simp [hx]
  rw [coord, h, pinv_apply hinj, poleCoord.apply_symm_apply]

/-- The frames send the coordinates to the field. -/
theorem frame_coord (d : FramedDisc ι) (hι : IsImmersion E3 ι) (u : M → E3) {ζ : ℂ}
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) : d.frame ζ (d.coord u ζ) = u (d.toFun ζ) := by
  obtain ⟨x, hx⟩ := (d.bijective ζ hζ).surjective (u (d.toFun ζ))
  rw [d.coord_eq hι hζ hx, hx]

/-- The coordinates of a field without zeros have no zeros. -/
theorem coord_ne_zero (d : FramedDisc ι) (hι : IsImmersion E3 ι) {u : M → E3} {ζ : ℂ}
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) (hu : u (d.toFun ζ) ≠ 0) : d.coord u ζ ≠ 0 := fun h =>
  hu (by rw [← d.frame_coord hι u hζ, h, map_zero])

/-- The coordinates of a continuous field are continuous. -/
theorem continuousOn_coord (d : FramedDisc ι) (hι : IsImmersion E3 ι) {u : M → E3}
    (hu : ContinuousOn (fun ζ => ambient ι (d.toFun ζ) (u (d.toFun ζ))) (closedBall 0 1)) :
    ContinuousOn (d.coord u) (closedBall 0 1) :=
  poleCoord.continuous.comp_continuousOn
    ((continuousOn_pinv (d.continuousOn_frame.clm_comp continuousOn_const) fun ζ hζ =>
      ((hι.injective_ambient _).comp (d.bijective ζ hζ).injective).comp
        poleCoord.injective).clm_apply hu)

end FramedDisc

variable [T2Space M] [IsManifold 𝓘(ℝ, E3) ∞ M]

/-- A point is pushed to another through a connected open set by a ball push fixing the
complement, which is the identity near every point outside the set. -/
theorem exists_push_of_isPreconnected {O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O)
    {z q : M} (hz : z ∈ O) (hq : q ∈ O) :
    ∃ k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M, k z = q ∧ (∀ x ∉ O, ∀ᶠ y in 𝓝 x, k y = y) ∧
      IsBallPush Oᶜ k := by
  refine hOc.induction₂' (fun a b => ∃ k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M, k a = b ∧
    (∀ x ∉ O, ∀ᶠ y in 𝓝 x, k y = y) ∧ IsBallPush Oᶜ k) (fun a ha => ?_) ?_ hz hq
  · obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E3)) a).mem_nhds (mem_extChartAt_target a))
      (extChartAt_preimage_mem_nhds (I := 𝓘(ℝ, E3)) (hO.mem_nhds ha)))
    obtain ⟨ψ, hψ, hsub, hran⟩ :=
      exists_openEmbedding_closedBall (E := E3) a hr fun y hy => (hrO hy).1
    set B := ψ '' closedBall 0 1
    have hBc : IsClosed B := ((isCompact_closedBall _ _).image hψ.continuous).isClosed
    have hBO : B ⊆ O := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hran (image_subset_range _ _ hx)
      exact (hrO hy).2
    have hN : B ∈ 𝓝 a := by
      refine Filter.mem_of_superset ((isOpen_extChartAt_preimage' (I := 𝓘(ℝ, E3)) a
        (isOpen_ball (x := extChartAt 𝓘(ℝ, E3) a a) (ε := r / 2))).mem_nhds
        ⟨mem_extChartAt_source a, mem_ball_self (half_pos hr)⟩) fun x hx => hsub ?_
      exact ⟨_, ball_subset_closedBall hx.2, (extChartAt 𝓘(ℝ, E3) a).left_inv hx.1⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Manifold.eventually_exists_diffeomorph_apply_eq
        (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E3))) hN)]
      with b hb
    obtain ⟨φ, hφ, hφN, -, -⟩ := hb
    have hid : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, φ y = y := fun x hx =>
      Filter.mem_of_superset (hBc.isOpen_compl.mem_nhds fun h => hx (hBO h)) fun y hy => hφN y hy
    have hball : IsBallPush Oᶜ φ :=
      .of_eqOn_compl ψ hψ hφN fun x hx => hφN x fun h => hx (hBO h)
    refine ⟨⟨φ, hφ, hid, hball⟩, φ.symm, by rw [← hφ]; exact φ.symm_apply_apply a, fun x hx => ?_,
      hball.symm⟩
    filter_upwards [hid x hx] with y hy
    conv_lhs => rw [← hy]
    exact φ.symm_apply_apply y
  · rintro a b c - - - ⟨k, hk, hkO, hkB⟩ ⟨l, hl, hlO, hlB⟩
    refine ⟨k.trans l, by show l (k a) = c; rw [hk, hl], fun x hx => ?_, hkB.trans hlB⟩
    filter_upwards [hkO x hx, hlO x hx] with y h1 h2
    show l (k y) = y
    rw [h1, h2]

end EulerVect
