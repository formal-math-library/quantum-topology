import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.Lemmas.ComplementaryLemmas.FormalHeight.Invariance

/-!
# The coordinate laws of a formal group

## Main results

* `ComplementaryLemmas.HasCoordinateLaw.nonempty_iso`: two laws of a formal group are isomorphic.
* `ComplementaryLemmas.HasCoordinateLaw.hasHeightAtLeast_iff`: they have the same height.
* `ComplementaryLemmas.HasCoordinateLaw.baseChange`: the laws over larger rings.
-/

universe u

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas

variable {R S T : CommRingCat.{u}} {φ : R ⟶ S} {G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}}
  {F F' : FormalGroup.FGL S}

/-- Two coordinate laws of a formal group have isomorphic points. -/
theorem HasCoordinateLaw.nonempty_pointsIso (h : HasCoordinateLaw φ G F)
    (h' : HasCoordinateLaw φ G F') : Nonempty (F.toFormalGroup.nilpotentPointFunctor ≅
      (F'.toFormalGroup.nilpotentPointFunctor : CommAlgCat.{u} S ⥤ AddMonCat.{u})) :=
  ⟨h.some.symm ≪≫ h'.some⟩

/-- **The law of a formal group is unique up to isomorphism.** -/
theorem HasCoordinateLaw.nonempty_iso (h : HasCoordinateLaw φ G F)
    (h' : HasCoordinateLaw φ G F') :
    Nonempty (FormalGroup.Iso F.toFormalGroup F'.toFormalGroup) :=
  (h.nonempty_pointsIso h').elim ComplementaryLemmas.nonempty_iso

/-- The height of a formal group does not depend on the coordinate. -/
theorem HasCoordinateLaw.hasHeightAtLeast_iff (h : HasCoordinateLaw φ G F)
    (h' : HasCoordinateLaw φ G F') (p : ℕ) [Fact p.Prime] (n : ℕ) :
    F.HasHeightAtLeast p n ↔ F'.HasHeightAtLeast p n :=
  (h.nonempty_pointsIso h').elim fun η => FormalGroup.hasHeightAtLeast_iff_of_points η

/-- Restriction of scalars along a composite. -/
def restrictCommAlgComp (φ : R ⟶ S) (ψ : S ⟶ T) :
    restrictCommAlg (φ ≫ ψ) ≅ restrictCommAlg ψ ⋙ restrictCommAlg φ :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- The nilpotent points of a formal group law in an algebra over `T` are those of its base
change. -/
def restrictNilpotentPoints (ψ : S ⟶ T) (F : FormalGroup S) :
    restrictCommAlg ψ ⋙ F.nilpotentPointFunctor ≅ (F.map ψ.hom).nilpotentPointFunctor :=
  NatIso.ofComponents fun B => AddEquiv.toAddMonCatIso
    (X := F.NilpotentPoint ((restrictCommAlg ψ).obj B)) (Y := (F.map ψ.hom).NilpotentPoint B)
      { Equiv.refl _ with map_add' _ _ := Subtype.ext (finsum_congr fun _ => rfl) }

/-- A coordinate law over `S` gives one over every `S`-algebra. -/
theorem HasCoordinateLaw.baseChange (h : HasCoordinateLaw φ G F) (ψ : S ⟶ T) :
    HasCoordinateLaw (φ ≫ ψ) G ((FormalGroup.FGL.baseChange ψ.hom).obj F) :=
  ⟨Functor.isoWhiskerRight (restrictCommAlgComp φ ψ) _ ≪≫
    Functor.isoWhiskerLeft (restrictCommAlg ψ) h.some ≪≫ restrictNilpotentPoints ψ F.toFormalGroup⟩

end ComplementaryLemmas
