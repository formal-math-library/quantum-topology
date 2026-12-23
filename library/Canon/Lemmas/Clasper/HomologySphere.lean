/-
Basic facts on the set of classes of integral homology spheres under `Y_n`-equivalence.
-/
import Canon.Clasper.HomologySphere
import Canon.Lemmas.Clasper.YSurgery

/-!
# Classes of homology spheres under `Y_n`-equivalence: basic facts

## Main results

* `Clasper.HomologySphereYClass.mk_eq_mk_iff`: two integral homology spheres have the same class
  exactly when they are `Y_n`-equivalent.
* `Clasper.HomologySphereYClass.exists_eq_mk`: every class is the class of a homology sphere.
-/

namespace Clasper

variable {n : ℕ} {M N : BordismB.ClosedOrientedManifold 3}

/-- Two integral homology spheres have the same class exactly when they are `Y_n`-equivalent. -/
theorem HomologySphereYClass.mk_eq_mk_iff
    {hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier}
    {hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier} :
    HomologySphereYClass.mk n M hM = HomologySphereYClass.mk n N hN ↔ YEquivalent n M N := by
  refine ⟨fun heq => ?_, fun h => Quot.sound h⟩
  have key : ∀ a b : {M : BordismB.ClosedOrientedManifold 3 //
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier},
      Relation.EqvGen (fun M N : {M : BordismB.ClosedOrientedManifold 3 //
        AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier} => YEquivalent n M.1 N.1) a b →
      YEquivalent n a.1 b.1 := by
    intro a b hab
    induction hab with
    | rel a b h => exact h
    | refl a => exact YEquivalent.refl n a.1
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact key ⟨M, hM⟩ ⟨N, hN⟩ (Quot.eqvGen_exact heq)

/-- Every class is the class of an integral homology sphere. -/
theorem HomologySphereYClass.exists_eq_mk (c : HomologySphereYClass n) :
    ∃ M h, c = HomologySphereYClass.mk n M h := by
  induction c using Quot.ind with
  | mk a => exact ⟨a.1, a.2, rfl⟩

end Clasper
