/-
Mates of structure cells of a monoidal bicategory lying over one another along a homomorphism.
-/
import Canon.Lemmas.Bicategory.OverInterchange
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ConjOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.OverBraiding

/-!
# Mates over mates

Along a monoidal homomorphism the units and counits of tensored adjunctions lie over one another,
and so do the naturality cells of the inverse associators, the mates of the pentagonators and the
units and counits of the braidings.  No assumption on the homomorphism is needed.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnitHomomorphism

open CategoryTheory.Bicategory.MonoidalHomomorphismData FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)

section Tensor

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'}

section Adjunctions

variable {p p' q q' : M'} {P P' Q Q' : M} {e : p ⟶ H.obj P} {e' : p' ⟶ H.obj P'}
  {f : q ⟶ H.obj Q} {f' : q' ⟶ H.obj Q'} {l : p ⟶ p'} {r : p' ⟶ p} {L : P ⟶ P'} {R : P' ⟶ P}
  {k : q ⟶ q'} {t : q' ⟶ q} {K : Q ⟶ Q'} {T : Q' ⟶ Q} {adj : l ⊣ r} {Adj : L ⊣ R} {adj' : k ⊣ t}
  {Adj' : K ⊣ T} {nl : l ≫ e' ≅ e ≫ H.map L} {nr : r ≫ e ≅ e' ≫ H.map R}
  {nk : k ≫ f' ≅ f ≫ H.map K} {nt : t ≫ f ≅ f' ≫ H.map T}

/-- The unit of a tensor product of adjunctions lies over one. -/
theorem overCell_tensorAdjunction_unit
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver e)
      (H.toPseudofunctor.compOver nl nr) adj.unit Adj.unit)
    (h' : H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver f)
      (H.toPseudofunctor.compOver nk nt) adj'.unit Adj'.unit) :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd e f))
      (H.toPseudofunctor.compOver (H.tensorSquare nl nk) (H.tensorSquare nr nt))
      (S'.tensorAdjunction adj adj').unit (S.tensorAdjunction Adj Adj').unit :=
  overCell_tensorIdIso_inv.comp ((overCell_tensor h h').comp (overCell_tensorator_inv _ _ _ _))

/-- The counit of a tensor product of adjunctions lies over one. -/
theorem overCell_tensorAdjunction_counit
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nr nl)
      (H.toPseudofunctor.idOver e') adj.counit Adj.counit)
    (h' : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nt nk)
      (H.toPseudofunctor.idOver f') adj'.counit Adj'.counit) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nr nt) (H.tensorSquare nl nk))
      (H.toPseudofunctor.idOver (H.tensorEnd e' f'))
      (S'.tensorAdjunction adj adj').counit (S.tensorAdjunction Adj Adj').counit :=
  (overCell_tensorator _ _ _ _).comp ((overCell_tensor h h').comp overCell_tensorIdIso)

variable (e) in
/-- The unit of an identity lies over one. -/
theorem overCell_adjunctionId_unit : H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver e)
    (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver e) (H.toPseudofunctor.idOver e))
    (Adjunction.id p).unit (Adjunction.id P).unit :=
  OverCell.rightUnitor_inv _

variable (e) in
/-- The counit of an identity lies over one. -/
theorem overCell_adjunctionId_counit : H.toPseudofunctor.OverCell
    (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver e) (H.toPseudofunctor.idOver e))
    (H.toPseudofunctor.idOver e) (Adjunction.id p).counit (Adjunction.id P).counit :=
  OverCell.rightUnitor_hom _

end Adjunctions

variable {p q r p' q' r' : M'} {P Q R P' Q' R' : M}
  {i : p ⟶ H.obj P} {j : q ⟶ H.obj Q} {k : r ⟶ H.obj R}
  {i' : p' ⟶ H.obj P'} {j' : q' ⟶ H.obj Q'} {k' : r' ⟶ H.obj R'}
  {u : p ⟶ p'} {v : q ⟶ q'} {w : r ⟶ r'} {f : P ⟶ P'} {g : Q ⟶ Q'} {h : R ⟶ R'}

/-- The naturality cells of the inverse associator lie over those of the inverse associator. -/
theorem overCell_assocInvNat (nu : u ≫ i' ≅ i ≫ H.map f) (nv : v ≫ j' ≅ j ≫ H.map g)
    (nw : w ≫ k' ≅ k ≫ H.map h) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nu (H.tensorSquare nv nw))
        (ωInvSquareAt i' j' k'))
      (H.toPseudofunctor.compOver (ωInvSquareAt i j k)
        (H.tensorSquare (H.tensorSquare nu nv) nw))
      (S'.assocInvNat u v w).hom (S.assocInvNat f g h).hom := by
  have hm := OverCell.mateSquare (n := (S'.assocNat u v w).symm) (N := (S.assocNat f g h).symm)
    (overCell_assocUnit (i := i') (j := j') (k := k'))
    (overCell_assocCounit (i := i) (j := j) (k := k)) (overCell_assocNat nu nv nw).inv
  rw [← TensorAssociator.assocInvNat_symm_eq_mateSquare,
    ← TensorAssociator.assocInvNat_symm_eq_mateSquare] at hm
  exact hm.inv

end Tensor

section Pentagonator

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit} (hH : H.HTA1 MB MB')
  {p q r s : M'} {P Q R T : M} (i : p ⟶ H.obj P) (j : q ⟶ H.obj Q) (k : r ⟶ H.obj R)
  (l : s ⟶ H.obj T)

include hH

/-- The conjugate of the pentagonator lies over the conjugate of the pentagonator. -/
theorem overCell_conjApp :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver i) (ωInvSquareAt j k l))
          (ωInvSquareAt i (H.tensorEnd j k) l))
        (H.tensorSquare (ωInvSquareAt i j k) (H.toPseudofunctor.idOver l)))
      (H.toPseudofunctor.compOver (ωInvSquareAt i j (H.tensorEnd k l))
        (ωInvSquareAt (H.tensorEnd i j) k l))
      (MB'.pentagonator.conjApp p q r s).hom (MB.pentagonator.conjApp P Q R T).hom := by
  refine OverCell.inv (t := (MB'.pentagonator.conjApp p q r s).symm)
    (s := (MB.pentagonator.conjApp P Q R T).symm) ?_
  exact overCell_conjugateEquiv
    (overCell_compCounit overCell_assocCounit overCell_assocCounit)
    (overCell_compUnit
      (overCell_tensorAdjunction_unit overCell_assocUnit (overCell_adjunctionId_unit l))
      (overCell_compUnit overCell_assocUnit
        (overCell_tensorAdjunction_unit (overCell_adjunctionId_unit i) overCell_assocUnit)))
    (overCell_pentagonator hH i j k l)

/-- The first mate of the pentagonator lies over the first mate of the pentagonator. -/
theorem overCell_leftMate :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (ωInvSquareAt i j k) (H.toPseudofunctor.idOver l))
        (H.ωSquareAt (H.tensorEnd i j) k l))
      (H.toPseudofunctor.compOver (H.ωSquareAt i (H.tensorEnd j k) l)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver i) (H.ωSquareAt j k l))
          (ωInvSquareAt i j (H.tensorEnd k l))))
      (MB'.pentagonator.leftMate p q r s) (MB.pentagonator.leftMate P Q R T) :=
  OverCell.bicategoricalComp (OverCell.refl _) <|
    OverCell.bicategoricalComp (overCell_assocUnit.whiskerLeft _) <|
    OverCell.bicategoricalComp
      (((overCell_pentagonator hH i j k l).inv.whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp ((overCell_whiskerTensorRight l
      (OverCell.inv (t := MB'.assocCounitIso p q r) (s := MB.assocCounitIso P Q R)
        overCell_assocCounit)).inv.whiskerRight _) (OverCell.refl _)

/-- The second mate of the pentagonator lies over the second mate of the pentagonator. -/
theorem overCell_rightMate :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt i j (H.tensorEnd k l))
        (H.tensorSquare (H.toPseudofunctor.idOver i) (ωInvSquareAt j k l)))
      (H.toPseudofunctor.compOver (ωInvSquareAt (H.tensorEnd i j) k l)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.ωSquareAt i j k) (H.toPseudofunctor.idOver l))
          (H.ωSquareAt i (H.tensorEnd j k) l)))
      (MB'.pentagonator.rightMate p q r s) (MB.pentagonator.rightMate P Q R T) :=
  OverCell.bicategoricalComp (OverCell.refl _) <|
    OverCell.bicategoricalComp ((OverCell.inv (t := MB'.assocCounitIso (MB'.tensorObj p q) r s)
      (s := MB.assocCounitIso (MB.tensorObj P Q) R T) overCell_assocCounit).whiskerRight _) <|
    OverCell.bicategoricalComp
      (((overCell_pentagonator hH i j k l).inv.whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp ((overCell_whiskerTensorLeft i overCell_assocUnit).inv.whiskerLeft _)
      (OverCell.refl _)

end Pentagonator

end ComplementaryLemmas.UnitHomomorphism
