/-
The endomorphism categories of arrows out of an object whose product with its dual is fusion.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.MirrorUniversal
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PartTheory
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.UniversalPairing
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.WhiskerBase
import Canon.HigherFusion.GappedBoundary.Proofs.HomSemisimple
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ModelIdempotents

/-!
# Idempotents on endomorphisms of arrows out of an invertible object

Let `x` be an object of the fully dualizable part whose product with a dual is the image of a
fusion category. By transposition the endomorphisms of an arrow out of `x` are 2-morphisms between
endomorphisms of `x`, and by whiskering with the evaluation these are 2-morphisms between arrows
from the product to a unit. Both ends being images, their idempotents split.

* `HigherFusion.isIdempotentComplete_hoCat_endo`: between endomorphisms of the object.
* `HigherFusion.FusEmbedding.isIdempotentComplete_hoCat_end`: on arrows out of the object.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.ThreeCells HigherCat.Bridge
open HigherFusion.PairingSpan HigherFusion.LevelTheory
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace HigherFusion

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The 2-morphisms between endomorphisms of an object with a universal arrow are those between
arrows out of the fold. -/
theorem isIdempotentComplete_hoCat_endo (hD : IsSymmetricMonoidalComplete D)
    {T : (D.obj (2 : ℕ)).Obj} {O : (D.obj (0 : ℕ)).Obj}
    (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
    (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as)
    {x p q : (D.obj (1 : ℕ)).Obj} (hx : IsEquivalentObj (D.obj (1 : ℕ)) x (secondPart T))
    (hp : IsEquivalentObj (D.obj (1 : ℕ)) (foldObj T) p)
    (hq : IsEquivalentObj (D.obj (1 : ℕ)) (unitObj O) q)
    (h : ∀ f g : ((D.obj (1 : ℕ)).homSpace p q).Obj,
      IsIdempotentComplete (hoCat (((D.obj (1 : ℕ)).homSpace p q).homSpace f g)))
    (v v' : ((D.obj (1 : ℕ)).homSpace x x).Obj) :
    IsIdempotentComplete (hoCat (((D.obj (1 : ℕ)).homSpace x x).homSpace v v')) := by
  have hX := hD.2 (1 : ℕ)
  have hS := isCompleteNFoldSegal_homSpace hX (secondPart T) (secondPart T)
  obtain ⟨s, s', -, -, ⟨e₁⟩⟩ := exists_equivalence_twoHom_moved hX hx hx v v'
  have := isEquivalence_whiskerTarget a hD
  let F := hoCat.map (whiskerTarget a)
  let w := (F.objPreimage (hoCat.mk s)).as
  let w' := (F.objPreimage (hoCat.mk s')).as
  obtain ⟨e₂⟩ := nonempty_equivalence_hoCat_homSpace hS
    (isEquivalentObj_of_hoCat_iso (x := s) (y := objMap (whiskerTarget a) w) hS
      (F.objObjPreimageIso (hoCat.mk s)).symm)
    (isEquivalentObj_of_hoCat_iso (x := s') (y := objMap (whiskerTarget a) w') hS
      (F.objObjPreimageIso (hoCat.mk s')).symm)
  have := isEquivalence_baseTarget a hD (w := w) (w' := w') rfl rfl
  have := isEquivalence_baseComposite a hD hf hd (w := w) (w' := w') rfl rfl
  obtain ⟨f, g, -, -, ⟨e₃⟩⟩ := exists_equivalence_twoHom_moved hX hp hq
    (objMap (whiskerComposite a) w) (objMap (whiskerComposite a) w')
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence (e₁.trans (e₂.trans
    ((hoCat.map (homSpaceMapOfEq (whiskerTarget a) (x := w) (y := w') rfl rfl)).asEquivalence.symm
      |>.trans ((hoCat.map (homSpaceMapOfEq (whiskerComposite a)
        (x := w) (y := w') rfl rfl)).asEquivalence.trans e₃))))).2 (h f g)

/-- When arrows have adjoints, idempotents split between 2-morphisms of arrows out of `a` as soon
as they do between 2-morphisms of endomorphisms of `a`. -/
theorem isIdempotentComplete_hoCat_of_endo {X : NUpleSimplicialSpace.{0} (0 + 3)}
    (hX : IsCompleteNFoldSegal X) (hA : AdmitsAdjointCells (X.cells 1)) {a b : X.Obj}
    (h : ∀ v v' : (X.homSpace a a).Obj,
      IsIdempotentComplete (hoCat ((X.homSpace a a).homSpace v v')))
    (f o : (X.homSpace a b).Obj) :
    IsIdempotentComplete (hoCat ((X.homSpace a b).homSpace f o)) := by
  obtain ⟨w, f', p', τ', l, e₀, hQ⟩ := exists_transposition_between hX hA f o
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence
    (@Functor.asEquivalence _ _ _ _ _ hQ)).1 (h _ w)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **Idempotents split on endomorphisms of arrows out of `x`**, when the product of `x` with a dual
is the image of a fusion category. -/
theorem isIdempotentComplete_hoCat_end {x y : (E.part.obj (1 : ℕ)).Obj}
    (hxy : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk x) (hoCat.mk y))
    (m : (E.model.obj (1 : ℕ)).Obj)
    (hm : letI := tensorCategory E.part_complete
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) m) ≅ hoCat.mk x ⊗ hoCat.mk y))
    {z : (E.part.obj (1 : ℕ)).Obj} (K : ((E.part.obj (1 : ℕ)).homSpace x z).Obj) :
    IsIdempotentComplete (hoCat (((E.part.obj (1 : ℕ)).homSpace x z).homSpace K K)) := by
  obtain ⟨hD, hduals⟩ := Arm.complete_and_hasDuals E.isPart
  obtain ⟨Z, hZ⟩ := FusionFieldTheory.exists_framedTheory_of_isFullyDualizable (by decide) hD
    (x := x) ⟨E.part, 𝟙 E.part, x, hD.1, hduals, IsEquivalentObj.refl _ _⟩
  obtain ⟨T, O, a, hf, hd, hT, -⟩ := Arm.exists_universalArrow_theory hD Z
  have hx : IsEquivalentObj (E.part.obj (1 : ℕ)) (secondPart T) x :=
    isEquivalentObj_trans_of_isCompleteNFoldSegal (hD.2 (1 : ℕ)) hT hZ
  obtain ⟨i⟩ := nonempty_foldObj_iso hD hf hd hx hxy
  obtain ⟨j⟩ := hm
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  have hq : IsEquivalentObj (E.part.obj (1 : ℕ)) (unitObj O)
      (objMap (E.incl.app (1 : ℕ)) (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)) := by
    rw [show objMap (E.incl.app (1 : ℕ)) (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e) =
        objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) (objMap (E.incl.app (0 : ℕ)) e) from
      congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))]
    rw [show unitObj O = objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) O from
      congrArg (fun g => objMap (E.part.map g) O) (SegalGamma.hom_ext (by decide))]
    exact isEquivalentObj_unit_image hD _ _
  exact isIdempotentComplete_hoCat_of_endo (hD.2 (1 : ℕ))
    (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2)
    (isIdempotentComplete_hoCat_endo hD a hf hd (isEquivalentObj_symm hx)
      (isEquivalentObj_of_hoCat_iso (hD.2 (1 : ℕ)) (i ≪≫ j.symm)) hq
      fun f g => E.isIdempotentComplete_hoCat_image f g) K K

end FusEmbedding

end HigherFusion

end
