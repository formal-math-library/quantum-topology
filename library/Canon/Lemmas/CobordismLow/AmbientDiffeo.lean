import Canon.Lemmas.CobordismLow.FrameHomotopy
import Canon.Lemmas.CobordismLow.Submanifold

/-!
# Equivalences given by diffeomorphisms of the ambient space

A diffeomorphism of `ℝ × (ℝ × ℓ²)` that fixes the points over the outside of `K` and carries the
points of one framed surface onto those of another identifies them relative to the outside of `K`
as soon as the image of the first framing under the differential is isotopic to the second
framing.

## Main results

* `CobordismLow.FramedSurface.isFramedDiffeo_of_homeomorph`: the identification.
* `CobordismLow.FramedSurface.isEquivalent_of_framingsIsotopic`: isotopic framings on the same
  points give equivalent surfaces.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {S T : FramedSurface} {K : Set (ℝ × ℝ)}

/-- Along the points of a surface, the framing pushed forward by a map that is differentiable at
them is given by its ambient differential. -/
theorem pushFrame_eq_fderiv {f g : SurfaceSpace → SurfaceSpace} {p : SurfaceSpace}
    (hp : g p ∈ S.carrier) (hf : DifferentiableAt ℝ f (g p)) :
    S.pushFrame f g p = fun i ↦ fderiv ℝ f (g p) (S.frame (g p) i) :=
  funext fun i ↦ fderivWithin_apply_of_mem_span hf.hasFDerivAt.hasFDerivWithinAt
    ((S.isTangentFrame _ hp).2.2 i)

/-- A diffeomorphism of the ambient space which fixes the points over the outside of `K` and
carries the points of `S` onto those of `T` is a framed diffeomorphism relative to the outside of
`K` if the image of the framing of `S` is isotopic to the framing of `T`. -/
theorem isFramedDiffeo_of_homeomorph (e : SurfaceSpace ≃ₜ SurfaceSpace) (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e.symm) (hfix : ∀ q, heightTime q ∉ K → e q = q)
    (hST : ∀ q, e q ∈ T.carrier ↔ q ∈ S.carrier)
    (hiso : T.FramingsIsotopic K (fun q i ↦ fderiv ℝ e (e.symm q) (S.frame (e.symm q) i))
      T.frame) :
    IsFramedDiffeo K S T e e.symm := by
  have hinv : ∀ q ∈ T.carrier, e.symm q ∈ S.carrier := fun q hq ↦
    (hST _).1 (by rwa [e.apply_symm_apply])
  obtain ⟨H, hH, h0, h1⟩ := hiso
  refine ⟨⟨fun q hq ↦ (hST q).2 hq, hinv,
      ⟨fun q _ ↦ e.symm_apply_apply q, fun q _ ↦ e.apply_symm_apply q⟩⟩,
    ⟨he.contDiffOn, he'.contDiffOn⟩,
    ⟨fun q _ hq ↦ hfix q hq, fun q _ hq ↦ e.symm_apply_eq.2 (hfix q hq).symm⟩,
    H, hH, fun q hq ↦ ?_, h1⟩
  rw [h0 hq, pushFrame_eq_fderiv (hinv q hq) (he.differentiable (by simp) _)]

/-- Two surfaces with the same points and isotopic framings are identified by the identity. -/
theorem isFramedDiffeo_of_framingsIsotopic (hST : S.carrier = T.carrier)
    (hiso : T.FramingsIsotopic K S.frame T.frame) : IsFramedDiffeo K S T id id := by
  refine isFramedDiffeo_of_homeomorph (Homeomorph.refl _) contDiff_id contDiff_id
    (fun _ _ ↦ rfl) (fun q ↦ by simp [hST]) (hiso.congr (fun q _ ↦ ?_) fun _ _ ↦ rfl)
  funext i
  simp

/-- Two surfaces with the same points whose framings are isotopic relative to the outside of a
compact set are equivalent. -/
theorem isEquivalent_of_framingsIsotopic (hK : IsCompact K) (hST : S.carrier = T.carrier)
    (hiso : T.FramingsIsotopic K S.frame T.frame) : S.IsEquivalent T :=
  ⟨K, hK, id, id, isFramedDiffeo_of_framingsIsotopic hST hiso⟩

end FramedSurface

end CobordismLow
