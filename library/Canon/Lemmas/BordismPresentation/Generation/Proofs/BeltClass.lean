/-
Naturality of belts, for classes of bordisms between bordisms.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BeltNaturality
import Canon.Lemmas.BordismPresentation.Generation.Translation.Laws

/-!
# Naturality of belts on translated classes

If a handle of index one followed by a diffeomorphism which takes its belt to a circle isotopic to
the belt of a second one is that second handle after a diffeomorphism of the sources, the same
holds for the translated classes, and the belts may be replaced by isotopic circles.

## Main results

* `BordismPresentation.Generation.exists_vcomp_ofDiffeo_eq_of_hasBelt`: the statement on classes.
-/

open scoped Manifold ContDiff
open Set CategoryTheory BordismB
open BordismB.TwoBordism (Class)

noncomputable section

namespace BordismPresentation.Generation

variable {A B : ClosedOrientedManifold 1} [IsEmpty A.carrier] [IsEmpty B.carrier]
  {L K M : BordismB A B}

/-- **Naturality of belts on classes.**  Two translated handles with belts isotopic to `b` and
`v` satisfy: every isomorphism `p` of the target which takes `b` to a circle isotopic to `v`
carries the first class, up to an isomorphism of the sources, to the second. -/
theorem exists_vcomp_ofDiffeo_eq_of_hasBelt
    {W : BordismB (toSurface L) (toSurface M)} {W' : BordismB (toSurface K) (toSurface M)}
    {c c' : Set (toSurface M).carrier} {b v : Set M.carrier} (hW : Handle.HasBelt W c)
    (hW' : Handle.HasBelt W' c')
    (hc : Surface.IsotopicWithCompactSupport c (surfaceEquiv M '' b))
    (hc' : Surface.IsotopicWithCompactSupport c' (surfaceEquiv M '' v))
    (p : CollarDiffeo M M) (hp : Surface.IsotopicWithCompactSupport ((fun x => p x) '' b) v) :
    ∃ q : CollarDiffeo L K, Class.vcomp (toClass (Hom.mk W)) (Class.ofDiffeo p) =
      Class.vcomp (Class.ofDiffeo q) (toClass (Hom.mk W')) := by
  have hΦ : Surface.IsotopicWithCompactSupport (surfaceDiffeo p '' c) c' := by
    refine ((hc.image (surfaceDiffeo p).toHomeomorph).trans ?_).trans hc'.symm
    have e : surfaceDiffeo p '' (surfaceEquiv M '' b) =
        surfaceEquiv M '' ((fun x => p x) '' b) := by
      rw [image_image, image_image]
      refine image_congr fun x _ => ?_
      show surfaceEquiv M (p ((surfaceEquiv M).symm (surfaceEquiv M x))) = _
      rw [Diffeomorph.symm_apply_apply]
    exact e ▸ hp.image (surfaceEquiv M).toHomeomorph
  obtain ⟨q, ⟨f, hf, rfl⟩, hq⟩ :=
    Handle.exists_eq_comp_of_hasBelt hW hW' (surfaceDiffeo p) (preserves_surfaceDiffeo p) hΦ
  refine ⟨collarDiffeo f hf, ?_⟩
  have e : p = collarDiffeo (surfaceDiffeo p) (preserves_surfaceDiffeo p) :=
    CollarDiffeo.ext fun x => by
      show p x =
        (surfaceEquiv M).symm (surfaceEquiv M (p ((surfaceEquiv M).symm (surfaceEquiv M x))))
      rw [Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply]
  rw [← toClass_ofDiffeo f hf, e, ← toClass_ofDiffeo, ← toClass_comp, ← toClass_comp]
  exact congrArg toClass hq

end BordismPresentation.Generation
