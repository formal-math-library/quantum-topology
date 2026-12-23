/-
Forgetting the orientations keeps the 2-morphisms given by diffeomorphisms.
-/
import Canon.Bordism.SquareCell
import Canon.Bordism.Unoriented.SquareCell
import Canon.Lemmas.Bordism.Oriented.ForgetBicategory
import Canon.Lemmas.Bordism.Unoriented.Companions

/-!
# Forgetting the orientation of a square of diffeomorphisms

The strict homomorphism `Oriented.CobBicat.forget` from the oriented to the unoriented bordism
bicategory carries the bordism of an orientation-preserving diffeomorphism to the bordism of the
diffeomorphism, and the 2-morphism of a diffeomorphism of bordisms to the 2-morphism of the same
diffeomorphism.

## Main results

* `Oriented.CobBicat.forgetHom_companion`: the bordism of a diffeomorphism.
* `Oriented.CobBicat.forgetHom₂_squareCell`: the 2-morphism of a diffeomorphism of bordisms.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Oriented.CobBicat

open BordismB.TwoBordism

variable {m : ℕ} {X X' Y Y' : CobBicat m}

/-- The diffeomorphism under an orientation-preserving one. -/
abbrev forgetTight (φ : Tight X Y) : Unoriented.CobBicat.Tight (forgetObj X) (forgetObj Y) :=
  φ.1

/-- The bordism under the bordism of an orientation-preserving diffeomorphism is that of the
diffeomorphism. -/
theorem forgetHom_companion (φ : Tight X Y) :
    forgetHom (companion φ) = Unoriented.CobBicat.companion (forgetTight φ) :=
  rfl

/-- Forgetting the orientations keeps the squeeze which absorbs the bordism of a diffeomorphism
into the outgoing collar. -/
theorem forgetHom₂_outUnit (ψ : Tight Y Y') (f : X ⟶ Y) :
    forgetHom₂ (outUnit ψ f).hom =
      (Unoriented.CobBicat.outUnit (forgetTight ψ) (forgetHom f)).hom := by
  refine Eq.trans ?_ (congrArg (fun c => Unoriented.BordismB.TwoBordism.Class.relabelOut c
    (forgetTight ψ)) (forgetHom₂_rightUnitor f))
  exact (Unoriented.BordismB.TwoBordism.Class.relabelOut_ofDiffeo
    (BordismB.CollarDiffeo.forget (BordismB.rightUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos))
    (forgetTight ψ)).symm

/-- Forgetting the orientations keeps the squeeze which absorbs the bordism of a diffeomorphism
into the incoming collar. -/
theorem forgetHom₂_inUnit (φ : Tight X' X) (f : X ⟶ Y) :
    forgetHom₂ (inUnit φ f).hom =
      (Unoriented.CobBicat.inUnit (forgetTight φ) (forgetHom f)).hom := by
  refine (Class.forget_vcomp _ _).trans ?_
  refine congrArg₂ Unoriented.BordismB.TwoBordism.Class.vcomp ?_ ?_
  · exact Class.forget_hglue _ _
  · refine Eq.trans ?_ (congrArg (fun c => Unoriented.BordismB.TwoBordism.Class.relabelIn c
      (forgetTight φ)) (forgetHom₂_leftUnitor f))
    exact (Unoriented.BordismB.TwoBordism.Class.relabelIn_ofDiffeo
      (BordismB.CollarDiffeo.forget
        (BordismB.leftUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos)) (forgetTight φ)).symm

/-- Forgetting the orientations keeps the inverse of that squeeze. -/
theorem forgetHom₂_inv_inUnit (φ : Tight X' X) (f : X ⟶ Y) :
    forgetHom₂ (inUnit φ f).inv =
      (Unoriented.CobBicat.inUnit (forgetTight φ) (forgetHom f)).inv :=
  congrArg Iso.inv (Iso.ext (forgetHom₂_inUnit φ f) :
    (forget m).map₂Iso (inUnit φ f) = Unoriented.CobBicat.inUnit (forgetTight φ) (forgetHom f))

/-- Forgetting the orientations keeps the 2-morphism of an isomorphism of relabelled bordisms. -/
theorem forgetHom₂_cell (φ : Tight X X') (ψ : Tight Y Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (p : BordismB.CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)) :
    forgetHom₂ (cell φ ψ p).hom =
      (Unoriented.CobBicat.cell (forgetTight φ) (forgetTight ψ) (f := forgetHom f)
        (g := forgetHom g) p.forget).hom := by
  refine (Class.forget_vcomp _ _).trans ?_
  refine congrArg₂ Unoriented.BordismB.TwoBordism.Class.vcomp (forgetHom₂_outUnit ψ f) ?_
  refine (Class.forget_vcomp _ _).trans ?_
  exact congrArg₂ Unoriented.BordismB.TwoBordism.Class.vcomp rfl (forgetHom₂_inv_inUnit φ g)

/-- Forgetting the orientations keeps the 2-morphism of a diffeomorphism of bordisms over
diffeomorphisms of their ends. -/
theorem forgetHom₂_squareCell {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : CoreDiffeo f g) (h : BordismB.IsOver φ.1 ψ.1 e) :
    forgetHom₂ (squareCell e h).hom =
      (Unoriented.CobBicat.squareCell (φ := forgetTight φ) (ψ := forgetTight ψ)
        (f := forgetHom f) (g := forgetHom g) e h.2).hom :=
  (forgetHom₂_cell φ ψ _).trans (congrArg Iso.hom
    (Unoriented.CobBicat.cell_squareDiffeo (f := forgetHom f) (g := forgetHom g)
      (Unoriented.CobBicat.isCellMap_of_isOver h.2)
      (BordismB.CollarDiffeo.forget (squareDiffeo (isCellMap_of_isOver h)))
      (squareDiffeo_apply (isCellMap_of_isOver h)))).symm

end Oriented.CobBicat

end
