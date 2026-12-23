/-
Points and copoints of loops of the vector spaces.
-/
import Canon.BraidedDualizability.Base.Proofs.Centered
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.LeftRestriction
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Restriction
import Canon.BraidedDualizability.CentralAdjunction.Proofs.BimoduleTransport
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.Lemmas.BraidedDualizability.VectCenterUnique

/-!
# Points and copoints of loops of the vector spaces

The vector spaces are the product of themselves and their braiding reverse, and any two of their
central structures on one tensor category are isomorphic. So the identity
bimodule category of an endomorphism `C` of the vector spaces, restricted along the extension of
its central functor, is a 2-morphism from the identity to `C`, free of rank one on the right, and
one back, free of rank one on the left.

* `BraidedDualizability.LevelOne.vectBopProduct`: the product.
* `BraidedDualizability.LevelOne.exists_loop_point`: the point.
* `BraidedDualizability.LevelOne.exists_loop_copoint`: the copoint.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace BraidedDualizability.LevelOne

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided

/-- The vector spaces as a product of themselves and their braiding reverse: the braiding is
symmetric. -/
def vectBopProduct (k : Type u) [Field k] :
    BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k).bop (BrTensCat.vect k) where
  functor := (vectTensorProduct k).functor
  monoidal := (vectTensorProduct k).monoidal
  isProdBraided x x' y y' := by
    have h := (vectTensorProduct k).isProdBraided x x' y y'
    exact h
  isDeligneKellyProduct := (vectTensorProduct k).isDeligneKellyProduct

variable {k : Type u} [Field k]

/-- Two central structures of the vector spaces on one tensor category are isomorphic. -/
theorem nonempty_vectStructureIso {T : Canon.TensorCat.{u, u, u + 1} k}
    (s t : Canon.CentralStructure k (br (BrTensCat.vect k)).carrier
      (br (BrTensCat.vect k)).carrier T.carrier) :
    Nonempty (CentralStructureIso s t) := by
  obtain ⟨l, hl⟩ := @exists_monoidal_natIso_center k _ (tensBack T) s.left t.left
    s.leftBraided.toMonoidal t.leftBraided.toMonoidal
    ⟨s.left_additive, s.left_linear, s.left_preservesColimits⟩
    ⟨t.left_additive, t.left_linear, t.left_preservesColimits⟩
  obtain ⟨r, hr⟩ := @exists_monoidal_natIso_center k _ (tensBack T) s.right t.right
    s.rightMonoidal t.rightMonoidal
    ⟨s.right_additive, s.right_linear, s.right_preservesColimits⟩
    ⟨t.right_additive, t.right_linear, t.right_preservesColimits⟩
  exact ⟨{ leftIso := l, leftIso_isMonoidal := hl, rightIso := r, rightIso_isMonoidal := hr }⟩

variable {S : SubBrTens k} (hS : S.IsBrFus)

include hS

/-- A 1-morphism from the vector spaces to themselves has a point, free of rank one on the
right on the unit. -/
theorem exists_loop_point
    (C : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩) :
    ∃ (P : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ C)
      (p : P.1.carrier),
      ((MonoidalRightAction.curriedAction C.1.carrier P.1.carrier).flip.obj p).IsEquivalence := by
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg (vectBopProduct k) C.1
  obtain ⟨i⟩ := nonempty_vectStructureIso
    (alg (TwoCells.productAlg (vectBopProduct k))).central
    (alg (CentralAlg.regular (BrTensCat.vect k))).central
  let M := TwoCells.restrictLeft e (CenteredBimod.regular C.1)
  let P : CenteredBimod (CentralAlg.regular (BrTensCat.vect k)) C.1 :=
    centeredBack (C := CentralAlg.regular (BrTensCat.vect k)) (D := C.1) (i.source (centered M))
  have hP : S.two P :=
    (hS.2.2.2.1 (C := ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩)
      (D := C) P).2
      ((hS.2.2.2.1 (C := C) (D := C) (CenteredBimod.regular C.1)).1 (S.two_regular C.2) :)
  refine ⟨⟨P, hP⟩, 𝟙_ C.1.carrier, ?_⟩
  change ((curriedTensor C.1.carrier).obj (𝟙_ C.1.carrier)).IsEquivalence
  exact Functor.isEquivalence_of_iso (leftUnitorNatIso C.1.carrier).symm

/-- A 1-morphism from the vector spaces to themselves has a copoint, free of rank one on the
left on the unit. -/
theorem exists_loop_copoint
    (C : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩) :
    ∃ (Q : S.Two C ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩)
      (q : Q.1.carrier),
      ((MonoidalLeftAction.curriedAction C.1.carrier Q.1.carrier).flip.obj q).IsEquivalence := by
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg (vectBopProduct k) C.1
  obtain ⟨i⟩ := nonempty_vectStructureIso
    (alg (TwoCells.productAlg (vectBopProduct k))).central
    (alg (CentralAlg.regular (BrTensCat.vect k))).central
  let M := TwoCells.restrictRight e (CenteredBimod.regular C.1)
  let Q : CenteredBimod C.1 (CentralAlg.regular (BrTensCat.vect k)) :=
    centeredBack (C := C.1) (D := CentralAlg.regular (BrTensCat.vect k)) (i.target (centered M))
  have hQ : S.two Q :=
    (hS.2.2.2.1 (C := C)
      (D := ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩) Q).2
      ((hS.2.2.2.1 (C := C) (D := C) (CenteredBimod.regular C.1)).1 (S.two_regular C.2) :)
  refine ⟨⟨Q, hQ⟩, 𝟙_ C.1.carrier, ?_⟩
  change ((curriedTensor C.1.carrier).flip.obj (𝟙_ C.1.carrier)).IsEquivalence
  exact Functor.isEquivalence_of_iso (rightUnitorNatIso C.1.carrier).symm

end BraidedDualizability.LevelOne
