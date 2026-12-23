/-
Solid tori in copies of the product of the circle and the sphere.
-/
import Canon.Bridge.Proofs.TQFT.Copies
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.CapSplice
import Canon.Other.Proofs.Lemmas.Manifold.SplitEquivOrientation

/-!
# The solid tori in copies of the product of the circle and the sphere

In `k` copies of the product of the circle and the sphere the near solid tori, and the far ones,
are framed tubes, and the far cores avoid the near tubes.

## Main definitions

* `Canon.TubeExterior.capUnion`: the copies, with `nearTubes` and `farTubes` in them.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

open TubeSplice (capNear capFar)
open CircleSurgery (circleTimesSphereManifold)

namespace TubeExterior

variable {k : ℕ}

/-- The copies of the product of the circle and the sphere. -/
abbrev capUnion (k : ℕ) : ClosedOrientedManifold 3 := circleTimesSphereManifold.copies k

/-- The near solid tori of the copies. -/
def nearTubes (k : ℕ) : Fin k → Circle × ℂ → (capUnion k).carrier :=
  fun i => circleTimesSphereManifold.copiesIncl i ∘ capNear

/-- The far solid tori of the copies. -/
def farTubes (k : ℕ) : Fin k → Circle × ℂ → (capUnion k).carrier :=
  fun i => circleTimesSphereManifold.copiesIncl i ∘ capFar

/-- A tube in one manifold gives tubes in its copies. -/
theorem isFramedLinkTubes_copies {A : ClosedOrientedManifold 3} {s : Circle × ℂ → A.carrier}
    (hs : IsFramedLinkTubes A.orientation fun _ : Fin 1 => s) (k : ℕ) :
    IsFramedLinkTubes (A.copies k).orientation fun i : Fin k => A.copiesIncl i ∘ s :=
  ⟨fun i => (hs.tube (0 : Fin 1)).comp_of_range_subset (subset_univ _)
      (fun _ _ _ _ e => ((A.copiesIncl_inj).1 e).2)
      (fun p _ => A.isLocalDiffeomorph_copiesIncl i p)
      (fun p _ => A.isOrientationPreserving_copiesIncl i p),
    fun _ _ hij => disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
      hij ((A.copiesIncl_inj).1 (hp.trans hq.symm)).1,
    inferInstance⟩

open CircleSurgery in
/-- The far solid torus of the product is a positive tube. -/
theorem isFramedLinkTubes_farTube :
    IsFramedLinkTubes circleTimesSphereManifold.orientation fun _ : Fin 1 => capFar := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ capFar := isLocalDiffeomorph_farTube
  refine ⟨fun _ => IsOrientedTube.of_preservesOrientationAt
    (.of_continuous_injective_isOpenMap hl.contMDiff.continuous farTube_injective hl.isOpenMap)
    hl rfl fun v => ?_, Subsingleton.pairwise, inferInstance⟩
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v :=
    (UnknotTube.splitEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  have hs : PreservesOrientationAt (standardOrientation 3) SolidTorus.coverManifoldOrientation
      UnknotTube.splitEquiv v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v = _ from
      ((UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt
        ).mfderiv]
    exact SolidTorus.preservesOrientation_splitEquiv
  exact PreservesOrientationAt.comp (g := capFar)
    (f := SolidTorus.cover ∘ UnknotTube.splitEquiv) (isOrientationPreserving_farTube _)
    (PreservesOrientationAt.comp (g := SolidTorus.cover) (f := UnknotTube.splitEquiv)
      (o' := SolidTorus.coverManifoldOrientation)
      (SolidTorus.preserves_orientation_cover _) hs
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)) hd)
    (hl.mdifferentiable (by simp) _)
    ((SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)).comp v hd)

theorem isFramedLinkTubes_nearTubes (k : ℕ) :
    IsFramedLinkTubes (capUnion k).orientation (nearTubes k) :=
  isFramedLinkTubes_copies TubeSplice.isFramedLinkTubes_nearTube k

theorem isFramedLinkTubes_farTubes (k : ℕ) :
    IsFramedLinkTubes (capUnion k).orientation (farTubes k) :=
  isFramedLinkTubes_copies isFramedLinkTubes_farTube k

/-- The far tubes avoid the closed near unit tubes at their cores. -/
theorem farTubes_zero_notMem (i j : Fin k) (z : Circle) {q : Circle × ℂ} :
    farTubes k i (z, 0) ≠ nearTubes k j q := fun e => by
  obtain ⟨-, e'⟩ := (circleTimesSphereManifold.copiesIncl_inj).1 e
  exact (CircleSurgery.farTube_eq_nearTube_iff.1 e').1 rfl

end TubeExterior

end Canon

end
