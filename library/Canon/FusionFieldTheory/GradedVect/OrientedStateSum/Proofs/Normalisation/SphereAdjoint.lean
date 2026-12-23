/-
A morphism with the label of the unit followed by any right adjoint of it is the identity.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LevelTwo
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereValue
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingConj

/-!
# The disc followed by an adjoint disc

In the homotopy bicategory of the space of 1-morphisms between two copies of the object of vector
spaces let a 1-morphism have the label `s` of the unit of an adjunction with the evaluation.  The
label has a right adjoint `t`, whose image is a right adjoint of that 1-morphism, and `s ≫ t` is
the identity.  As adjoints are unique, the composite of the 1-morphism with any right adjoint is
the identity, and so is its image under a pseudofunctor along equivalences of the ends: a sphere
cut into two adjoint discs has the identity as value.

## Main results

* `FusionFieldTheory.Normalisation.nonempty_twoLabel_comp_iso_id`: the image of the label.
* `FusionFieldTheory.Normalisation.nonempty_comp_iso_id_of_adjunction`: carried further.
* `FusionFieldTheory.Normalisation.nonempty_comp_iso_id_of_twoLabel_adjunction`: read back, a
  bimodule functor whose image is a right adjoint of that of `s` composes with it to the identity.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat HigherCat
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Normalisation

open TensorCat.FinTensorCat (vect)

section Transport

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']

/-- Right adjoints of isomorphic 1-morphisms are isomorphic, and so are the composites. -/
theorem nonempty_comp_iso_of_adjunctions {x y : B} {a a' : x ⟶ y} {b b' : y ⟶ x}
    (adj : Bicategory.Adjunction a b) (adj' : Bicategory.Adjunction a' b') (i : a ≅ a') :
    Nonempty (a ≫ b ≅ a' ≫ b') :=
  ⟨Bicategory.whiskerRightIso i b ≪≫ Bicategory.whiskerLeftIso a'
    (Bicategory.conjugateIsoEquiv adj adj' i.symm)⟩

/-- **The identity carried further.** A 1-morphism which is, along equivalences of its ends, the
image of a left adjoint whose composite with its right adjoint is the identity, has the identity
as composite with each of its right adjoints. -/
theorem nonempty_comp_iso_id_of_adjunction (F : Pseudofunctor B B') {x y : B} {s : x ⟶ y}
    {t : y ⟶ x} (adj : Bicategory.Adjunction s t) (e : s ≫ t ≅ 𝟙 x) {p q : B'}
    (eu : Bicategory.Equivalence p (F.obj x)) (ev : Bicategory.Equivalence q (F.obj y))
    {a : p ⟶ q} {b : q ⟶ p} (i : a ≅ eu.hom ≫ F.map s ≫ ev.inv)
    (adj' : Bicategory.Adjunction a b) : Nonempty (a ≫ b ≅ 𝟙 p) := by
  obtain ⟨j⟩ := nonempty_comp_iso_of_adjunctions adj'
    ((Bicategory.Adjunction.mk eu.unit.hom eu.counit.hom eu.left_triangle_hom
      eu.right_triangle_hom).comp
        ((F.mapAdjunction adj).comp (Dualizable.TCReading.invAdjunction ev))) i
  exact ⟨j ≪≫ (Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _
    ((Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _
      ((Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso ((Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso ev.counit _ ≪≫ Bicategory.leftUnitor _) _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso
        ((F.mapComp s t).symm ≪≫ F.map₂Iso e ≪≫ F.mapId x) _ ≪≫ Bicategory.leftUnitor _) ≪≫
    eu.unit.symm⟩

end Transport

universe w₁ v₁ u₁

variable {k : Type} [Field k] [IsAlgClosed k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (T : TCPresentation k A) {C E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C C.mop E)
  [Simple (𝟙_ C.carrier)] [IsSemisimple C.carrier]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (hE : IsSeparable k E.carrier)
  (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
  (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
  (adj : R.one c ⊣ R.one P.evaluation) (cQ : Composite c P.evaluation Q)
  {s : regular (vect k) ⟶ Q} (hs' : R.two s = (R.unit _).hom ≫ adj.unit ≫ (R.comp cQ).hom)

include hE hs hC adj hs' in
/-- **The image of the label.** In the homotopy bicategory of the space of 1-morphisms, the
1-morphism of the label of the unit followed by any right adjoint is the identity. -/
theorem nonempty_twoLabel_comp_iso_id
    {b : Dualizable.twoPt T Q ⟶ Dualizable.twoPt T (regular (vect k))}
    (adjb : Bicategory.Adjunction ((Dualizable.twoLabelFunctor T (regular (vect k)) Q).obj s) b) :
    Nonempty ((Dualizable.twoLabelFunctor T (regular (vect k)) Q).obj s ≫ b ≅ 𝟙 _) := by
  have := Boundary.isSemisimple_composite_evaluation P R adj hE hs hC cQ
  have : IsSemisimple (regular (vect k)).carrier :=
    (FinTensorCat.isSeparable_vect (k := k)).2.1.toIsSemisimple
  obtain ⟨t, ⟨a⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple s
  obtain ⟨e⟩ := nonempty_comp_unit_label_rightAdjoint_iso P R hE hs hC adj cQ hs' a
  obtain ⟨a'⟩ := Dualizable.nonempty_adjunction_twoLabel T FinTensorCat.isSeparable_vect
    FinTensorCat.isSeparable_vect a
  obtain ⟨j⟩ := nonempty_comp_iso_of_adjunctions adjb a' (Iso.refl _)
  let Φ := Dualizable.twoTransfer T (fun i : Fin 2 => ![regular (vect k), Q] i)
  exact ⟨j ≪≫ Φ.compIso (i := 0) (j := 1) (l := 0) s t ≪≫
    (Φ.equiv 0 0).functor.mapIso e ≪≫ (Φ.idIso 0).symm⟩

include hE hs hC adj hs' in
/-- **Read back.** A bimodule functor whose 1-morphism is a right adjoint of that of the label of
the unit composes with the label to the identity. -/
theorem nonempty_comp_iso_id_of_twoLabel_adjunction {t : Q ⟶ regular (vect k)}
    (a : Bicategory.Adjunction ((Dualizable.twoLabelFunctor T (regular (vect k)) Q).obj s)
      ((Dualizable.twoLabelFunctor T Q (regular (vect k))).obj t)) :
    Nonempty (s ≫ t ≅ 𝟙 (regular (vect k))) := by
  obtain ⟨j⟩ := nonempty_twoLabel_comp_iso_id T P R hE hs hC adj cQ hs' a
  let Φ := Dualizable.twoTransfer T (fun i : Fin 2 => ![regular (vect k), Q] i)
  exact ⟨(Φ.equiv 0 0).functor.preimageIso
    ((Φ.compIso (i := 0) (j := 1) (l := 0) s t).symm ≪≫ j ≪≫ Φ.idIso 0)⟩

end FusionFieldTheory.Normalisation
