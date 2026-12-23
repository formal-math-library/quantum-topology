/-
Plane coordinates about a disc with smooth rim in a capped surface.
-/
import Canon.Bridge.Proofs.RogerYang.Disc.PlaneChart
import Canon.Bridge.Proofs.Sutured.Moves.Slides.PlaneTransfer
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Charts about discs

A smoothly embedded circle that bounds a topological disc in a surface is the unit circle of
smooth plane coordinates in which the disc is round.  The inclusion of a surface without its
circles into the capped surface has a smooth inverse.

## Main results

* `Sutured.Slides.exists_discChart`: the coordinates.
* `Sutured.Slides.Capping.exists_inverse`: the inverse of the inclusion.
-/

open Set Function Filter Topology Metric Canon
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

/-- A smooth circle bounding a disc is the unit circle of smooth plane coordinates about it. -/
theorem exists_discChart {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℝ, ℂ) ∞ Y] [T2Space Y] [SecondCountableTopology Y] {g : ℂ → Y}
    (hg : IsDiscMap g) {c : Circle → Y}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hr : g '' sphere 0 1 = range c) :
    ∃ Ψ : OpenPartialHomeomorph ℂ Y, closedBall 0 1 ⊆ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ Ψ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target ∧
      Ψ '' closedBall 0 1 = g '' closedBall 0 1 ∧ Ψ '' sphere 0 1 = range c ∧
      Ψ '' ball 0 1 = g '' ball 0 1 := by
  let e : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := e.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := e.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target :=
    e.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ y : Y, chartAt ℂ y y ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ Y h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' Y h
  let d : Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Manifold.ModelChange ψ Y h :=
    Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' Y h
  have : T2Space (Manifold.ModelChange ψ Y h) := d.toHomeomorph.t2Space
  have : SecondCountableTopology (Manifold.ModelChange ψ Y h) :=
    d.toHomeomorph.secondCountableTopology
  obtain ⟨z, hz⟩ := FloerAnalysis.MOV.exists_simpleClosedCurve
    (isSmoothEmbedding_diffeomorph_comp d hc)
  let D : C(closedBall (0 : ℂ) 1, Manifold.ModelChange ψ Y h) :=
    ⟨fun w => d (g w), d.continuous.comp hg.continuousOn.domRestrict⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hD : IsEmbedding D := (D.continuous.isClosedEmbedding fun a b hab =>
    Subtype.ext (hg.injOn a.2 b.2 (d.injective hab))).isEmbedding
  have himg : ∀ P : ℂ → Prop, D '' {w | P (w : ℂ)} =
      d '' (g '' {w | w ∈ closedBall (0 : ℂ) 1 ∧ P w}) := fun P => by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨g w, ⟨w, ⟨w.2, hw⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, ⟨hw, hP⟩, rfl⟩, rfl⟩
      exact ⟨⟨w, hw⟩, hP, rfl⟩
  have hrim : D '' {w | ‖(w : ℂ)‖ = 1} = range z.toFun := by
    rw [himg fun w => ‖w‖ = 1,
      show {w : ℂ | w ∈ closedBall (0 : ℂ) 1 ∧ ‖w‖ = 1} = sphere 0 1 by
        ext w; simpa using fun hw : ‖w‖ = 1 => hw.le, hr, ← range_comp]
    exact hz.symm
  obtain ⟨Φ, hsrc, hΦ, hΦ', hcl, hsp, hb⟩ := Skein.RogerYang.Disc.exists_planeChart hD
    z.contMDiff_toFun z.periodic z.injective_mod z.immersion hrim
  refine ⟨Φ.transHomeomorph d.symm.toHomeomorph, hsrc,
    d.symm.contMDiff.comp_contMDiffOn hΦ, hΦ'.comp d.contMDiff.contMDiffOn fun y hy => hy, ?_, ?_,
    ?_⟩
  all_goals rw [OpenPartialHomeomorph.transHomeomorph_apply, image_comp]
  · rw [hcl, ← image_univ, show (univ : Set (closedBall (0 : ℂ) 1)) = {w | True} from rfl,
      himg fun _ => True, ← image_comp]
    simp [closedBall]
  · rw [hsp, ← hrim, himg fun w => ‖w‖ = 1, ← image_comp,
      show {w : ℂ | w ∈ closedBall (0 : ℂ) 1 ∧ ‖w‖ = 1} = sphere 0 1 by
        ext w; simpa using fun hw : ‖w‖ = 1 => hw.le, hr]
    simp
  · rw [hb, himg fun w => ‖w‖ < 1, ← image_comp,
      show {w : ℂ | w ∈ closedBall (0 : ℂ) 1 ∧ ‖w‖ < 1} = ball 0 1 by
        ext w; simpa using fun hw : ‖w‖ < 1 => hw.le]
    simp

namespace Capping

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X] {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)

/-- The inclusion of the surface without the circles has a smooth inverse off the centres. -/
theorem exists_inverse [Nonempty X] :
    ∃ J : C.Surface → X, MapsTo J (range C.centre)ᶜ (⋃ l, range (γ l))ᶜ ∧
      (∀ x ∈ (⋃ l, range (γ l))ᶜ, J (C.incl x) = x) ∧
      (∀ y ∈ (range C.centre)ᶜ, C.incl (J y) = y) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ J (range C.centre)ᶜ ∧
      ∀ y ∈ (range C.centre)ᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J y) := by
  set U := (⋃ l, range (γ l))ᶜ
  have himg : C.incl '' U = (range C.centre)ᶜ := C.image_incl
  set J := invFunOn C.incl U
  have hmem : ∀ y ∈ (range C.centre)ᶜ, J y ∈ U ∧ C.incl (J y) = y := fun y hy => by
    rw [← himg] at hy
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hleft : ∀ x ∈ U, J (C.incl x) = x := fun x hx => C.injOn_incl.leftInvOn_invFunOn hx
  have hUo : IsOpen U := C.isClosed_circles.isOpen_compl
  have hloc : ∀ y ∈ (range C.centre)ᶜ, ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X C.Surface ∞,
      J y ∈ Φ.source ∧ EqOn C.incl Φ Φ.source ∧ y ∈ Φ.target ∧ J =ᶠ[𝓝 y] Φ.symm := by
    intro y hy
    obtain ⟨hx, he⟩ := hmem y hy
    obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
      (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (f := C.incl) (x := J y) (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hUo.mem_nhds hx) fun z hz =>
        C.contMDiffOn_incl.contMDiffAt (hUo.mem_nhds hz))
      ⟨C.injective_mfderiv_incl _ hx, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.incl (J y)).toLinearMap) rfl).1
        (C.injective_mfderiv_incl _ hx)⟩
    have hyΦ : y ∈ Φ.target := by
      rw [← he, hΦ hxΦ]
      exact Φ.map_source hxΦ
    refine ⟨Φ, hxΦ, hΦ, hyΦ, ?_⟩
    have hsy : Φ.symm y = J y := by
      have h : Φ (J y) = y := by rw [← hΦ hxΦ, he]
      exact (congrArg Φ.symm h.symm).trans (Φ.left_inv hxΦ)
    have hcont : ContinuousAt Φ.symm y :=
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hyΦ)).continuousAt
    filter_upwards [Φ.open_target.mem_nhds hyΦ,
      hcont.preimage_mem_nhds (hUo.mem_nhds (hsy ▸ hx))] with w hw hwU
    have h1 : C.incl (Φ.symm w) = w := (hΦ (Φ.map_target hw)).trans (Φ.right_inv hw)
    conv_lhs => rw [← h1]
    exact hleft _ hwU
  have hsm : ∀ y ∈ (range C.centre)ᶜ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ J y := fun y hy => by
    obtain ⟨Φ, -, -, hyΦ, hJ⟩ := hloc y hy
    exact (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hyΦ)).congr_of_eventuallyEq hJ
  refine ⟨J, fun y hy => (hmem y hy).1, hleft, fun y hy => (hmem y hy).2,
    fun y hy => (hsm y hy).contMDiffWithinAt, fun y hy => ?_⟩
  have hev : (fun w => C.incl (J w)) =ᶠ[𝓝 y] id :=
    eventually_of_mem ((finite_range C.centre).isClosed.isOpen_compl.mem_nhds hy)
      fun w hw => (hmem w hw).2
  have h1 := mfderiv_comp y
    ((C.contMDiffOn_incl.contMDiffAt (hUo.mem_nhds (hmem y hy).1)).mdifferentiableAt (by simp))
    ((hsm y hy).mdifferentiableAt (by simp))
  rw [show C.incl ∘ J = fun w => C.incl (J w) from rfl, hev.mfderiv_eq, mfderiv_id] at h1
  intro a b hab
  exact (DFunLike.congr_fun h1 a).trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.incl (J y))
    hab).trans (DFunLike.congr_fun h1 b).symm)

end Capping

end Sutured.Slides
