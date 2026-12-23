/-
Constant frames of the half line and collars read through them.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Vertical
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation

/-!
# Constant frames of the half line

The orientations of the half line are constant, so a basis at the end is a frame at every point.
A collar, the half line first, carries it and a frame of the end to a frame of the manifold.

## Main definitions

* `Manifold.OrientedFrameBundle.constFrame`

## Main results

* `BordismB.tangentMap_halfLine_eq`
* `Manifold.OrientedFrameBundle.pushMap_prodMap_eq`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E H'}
  {R : Type} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {R' : Type} [TopologicalSpace R'] [ChartedSpace H' R'] [IsManifold I' 1 R']
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : Type} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
  {W : Type} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
  {oR : Orientation I R} {oR' : Orientation I' R'} {oP : Orientation J P} {o : Orientation L W}

/-- A product frame carried by `c' ∘ (g × id)` is the product frame carried by `c'` of the image
of the first frame under `g`. -/
theorem pushMap_prodMap_eq {c : R × P → W} {c' : R' × P → W}
    (hc : (oR.prod oP).Preserves o c) (hcd : ContMDiff (I.prod J) L 1 c)
    (hc' : (oR'.prod oP).Preserves o c') (hcd' : ContMDiff (I'.prod J) L 1 c')
    (h : finrank ℝ (E × F) = finrank ℝ D) {g : R → R'} (e : ∀ z, c z = c' (g z.1, z.2))
    (u : OrientedFrameBundle oR) (hg : MDifferentiableAt I I' g u.1.1)
    (u' : OrientedFrameBundle oR') (hu₀ : g u.1.1 = u'.1.1)
    (hu : ∀ i, tangentMap I I' g (u.1.2 i) = u'.1.2 i) (p : OrientedFrameBundle oP) :
    pushMap hc hcd h (prodMap oR oP (u, p)) = pushMap hc' hcd' h (prodMap oR' oP (u', p)) := by
  obtain ⟨b, hb, hv⟩ := u.2
  have hs : prodMap oR oP (u, p) = slice oP u.1.1 b hb p := by
    refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    obtain ⟨l, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective k
    show (equivTangentBundleProd I R J P).symm _ = (equivTangentBundleProd I R J P).symm _
    simp only [Equiv.symm_apply_apply]
    cases l with
    | inl i => simp only [Sum.elim_inl, hv]
    | inr i => rfl
  rw [hs]
  exact pushMap_slice_eq_pushMap_prodMap hc hcd hc' hcd' h e _ hg b hb u' hu₀
    (fun i => by rw [← hv i]; exact hu i) p

/-- The basis at the end as a frame at every point of the half line. -/
def constFrame (oH : Orientation (𝓡∂ 1) (EuclideanHalfSpace 1))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)))
    (hb : ∀ z, b.orientation = oH.toFun z) (z : EuclideanHalfSpace 1) : OrientedFrameBundle oH :=
  ⟨(z, fun i => ⟨z, b i⟩), b, hb z, fun _ => rfl⟩

end Manifold.OrientedFrameBundle

namespace BordismB

/-- A map into the half line carries `v` to the vector with the derivative of the coordinate. -/
theorem tangentMap_halfLine_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {R : Type} [TopologicalSpace R]
    [ChartedSpace H R] {f : R → EuclideanHalfSpace 1} {x : R} {v : TangentSpace I x}
    {w : EuclideanSpace ℝ (Fin 1)} (hf : MDifferentiableAt I (𝓡∂ 1) f x) {d : ℝ}
    (h : mfderiv I 𝓘(ℝ, ℝ) (fun y => Manifold.halfLineCoord (f y)) x v = d) (hd : d = w 0) :
    tangentMap I (𝓡∂ 1) f ⟨x, v⟩ = ⟨f x, w⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (PiLp.ext fun i => ?_))
  rw [Subsingleton.elim i 0]
  have hc := (Manifold.hasMFDerivAt_halfLineCoord (f x)).comp x hf.hasMFDerivAt
  rw [show (fun y => Manifold.halfLineCoord (f y)) = Manifold.halfLineCoord ∘ f from rfl,
    hc.mfderiv] at h
  exact h.trans hd

/-- Shrinking the half line preserves both orientations. -/
theorem preserves_shrinkCoord {δ : ℝ} (hδ : 0 < δ) :
    halfLine.Preserves halfLine (Canon.Manifold.shrinkCoord δ) :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).1
    (by rw [toOther_halfLine]; exact Canon.Manifold.isOrientationPreserving_shrinkCoord hδ)

end BordismB

end
