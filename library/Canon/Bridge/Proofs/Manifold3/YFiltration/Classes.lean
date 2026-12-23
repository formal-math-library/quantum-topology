import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Manifold3.FiniteType
import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem

/-!
# Classes of integral homology spheres in the two parts of the library

`Manifold3.HomologySphereClass` identifies oriented homology spheres along orientation-preserving
diffeomorphisms, `Canon.HomologySphereClass` along orientation-preserving homeomorphisms.  In
dimension three these give the same classes, so the two sets are in bijection.

## Main results

* `Manifold3.HomologySphereClass.otherEquiv`: the bijection.
* `Manifold3.HomologySphereClass.lmapDomain_otherEquiv_sum`: it carries an alternating sum to
  the alternating sum of the other part of the library.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.HomologySphereClass

/-- The class in the other part of the library of the same oriented homology sphere. -/
def toOther : HomologySphereClass → Canon.HomologySphereClass :=
  Quot.lift (fun M => (Canon.OrientedHomologySphere.ofBundled M.1 M.2).toClass) fun _ _ h =>
    Quot.sound (h.elim fun f hf => ⟨f.toHomeomorph,
      Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
        (f.mdifferentiable (by simp)) ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hf)⟩)

/-- The class of an oriented homology sphere goes to the class of the same manifold. -/
@[simp] theorem toOther_mk (M : BordismB.ClosedOrientedManifold 3)
    (h : IsIntegralHomologySphere (𝓡 3) M.carrier) :
    toOther (mk M h) = (Canon.OrientedHomologySphere.ofBundled M h).toClass :=
  rfl

/-- The class in this library of the same oriented homology sphere. -/
def ofOther : Canon.HomologySphereClass → HomologySphereClass :=
  Quot.lift (fun M => mk (BordismB.ClosedOrientedManifold.ofOther M.toClosedOrientedManifold)
    (Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther M)) fun M N h => by
      have := N.isIntegralHomologySphere.connectedSpace
      obtain ⟨f, hf⟩ := Canon.AreOrientedHomeomorphic.exists_diffeomorph
        (M := N.toClosedOrientedManifold) (N := M.toClosedOrientedManifold) h
      exact Quot.sound ⟨f, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hf⟩

/-- The classes of oriented homology spheres of the two parts of the library are in bijection. -/
def otherEquiv : HomologySphereClass ≃ Canon.HomologySphereClass where
  toFun := toOther
  invFun := ofOther
  left_inv c := by induction c using Quot.ind with | _ M => rfl
  right_inv c := by induction c using Quot.ind with | _ M => rfl

variable (R : Type) [CommRing R]

/-- The induced map of the free modules carries an alternating sum to the alternating sum of the
other part of the library. -/
theorem lmapDomain_otherEquiv_sum {d : ℕ}
    (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier) :
    Finsupp.lmapDomain R R otherEquiv (∑ s : Finset (Fin d),
        (-1 : R) ^ s.card • Finsupp.single (mk (W s) (hW s)) 1) =
      Canon.surgeryAlternatingSum R fun s =>
        Canon.OrientedHomologySphere.ofBundled (W s) (hW s) := by
  simp [Canon.surgeryAlternatingSum, map_sum, otherEquiv]

end Manifold3.HomologySphereClass

end
