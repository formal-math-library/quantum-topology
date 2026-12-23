/-
The category with roots of a model is that of the image of the generating pseudomonoid and of its
anomaly on the cylinder.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Image
import Canon.Lemmas.BordismPresentation.Signature.Algebra.RootedCategory
import Canon.Lemmas.BordismPresentation.Signature.Proofs.AnomalyLoop

/-!
# The category with roots of the image of a generating pseudomonoid

Let `F` be the syntactic free bicategory on the braided presentation, let the homomorphism `W` of
a model `φ₀` in `B` be followed by `Z` and be equivalent to the homomorphism of a model `φ` in
`LinCat^ss_k`.  A modular category with roots is that of the data of `φ` exactly when it is made
of the image under `Z` of the pseudomonoid of `φ₀`, with its roots the scalars of the image of
the anomaly on the cylinder of `φ₀`.

* `Signature.anomalyIso`: the anomaly on the cylinder of a modular object as an automorphism.
* `Signature.RootedCellsMake`: a category with roots is made of cells and of a loop.
* `Signature.isRootedCategoryOfData_image_iff`: the statement above.
-/

universe uC w v u w₁ v₁ u₁

open CategoryTheory Bicategory TensorCat

noncomputable section

namespace BordismPresentation.Signature

open FinSemisimpleLinCat DeligneSymMonBicat Classification

/-- The anomaly on the cylinder of a modular object, with its inverse. -/
def anomalyIso {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N) (hD : D.IsModular) :
    𝟙 D.obj ≅ 𝟙 D.obj where
  hom := D.bubble D.twist.hom (𝟙 _)
  inv := D.bubble D.twist.inv (𝟙 _)
  hom_inv_id := (bubble_twistInv_comp_bubble_twist hD).2
  inv_hom_id := (bubble_twistInv_comp_bubble_twist hD).1

variable {k : Type} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{0, 0, uC} k}
  {P : AnomalyRootedModularCat.{0, 0, uC} k}

variable (V P) in
/-- A braided equivalence from `P` onto `A` with the structure of the cells takes the twist to the
twist cell and every factor to an object on which the loop `w` acts by the root of the factor. -/
def RootedCellsMake (A : FinSemisimpleLinCat.{0, 0, uC} k) (m : V.monoidal.tensorObj A A ⟶ A)
    (e : V.monoidal.tensorUnit.unit ⟶ A)
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
    (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) (t w : 𝟙 A ≅ 𝟙 A) : Prop :=
  ∃ (E : P.carrier ≌ A) (_ : E.functor.Additive) (_ : E.functor.Linear k),
    V.IsBraidedEquivalenceOf m e α l r c E ∧
      (∀ X, E.functor.map (P.twist.hom.app X) =
        (appIso (C := A) (D := A) t (E.functor.obj X)).hom) ∧
      ∀ s : UnitFactor P.carrier,
        (appIso (C := A) (D := A) w (E.functor.obj (s.subobject : P.carrier))).hom =
          P.root s • 𝟙 (E.functor.obj (s.subobject : P.carrier))

omit [IsAlgClosed k] in
/-- A functor with squares commuting with two loops takes an object on which the first acts by a
scalar to one on which the second does. -/
theorem appIso_eq_smul_of_squareComm {A A' : FinSemisimpleLinCat.{0, 0, uC} k} {g : A ⟶ A'}
    {t : 𝟙 A ≅ 𝟙 A} {t' : 𝟙 A' ≅ 𝟙 A'} (h : SquareComm (idNat g) (idNat g) t.hom t'.hom)
    {x : A} {a : k} (hx : (appIso (C := A) (D := A) t x).hom = a • 𝟙 x) :
    (appIso (C := A') (D := A') t' (g.functor.obj x)).hom = a • 𝟙 (g.functor.obj x) := by
  have := g.linear
  rw [← map_appIso_of_squareComm h x, hx]
  exact (g.functor.map_smul _ _).trans (congrArg (a • ·) (g.functor.map_id x))

/-- Images under equivalent homomorphisms make the same categories with roots. -/
theorem rootedCellsMake_map_of_isEquivalentTo {M : SymMonBicat.{w₁, v₁, u₁}}
    {H₁ H₂ : SymmetricMonoidalHomomorphism M V.toSymMonBicat} (h : H₁.IsEquivalentTo H₂)
    (Q : Pseudomonoid M.monoidal)
    (β : Q.mul ≅ M.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul)
    (t w : 𝟙 Q.carrier ≅ 𝟙 Q.carrier)
    (hC : RootedCellsMake V P _ _ _ (H₁.mapAssoc Q) (H₁.mapLeftUnit Q) (H₁.mapRightUnit Q)
      (H₁.mapBraid β) (H₁.mapTwist t) (H₁.mapTwist w)) :
    RootedCellsMake V P _ _ _ (H₂.mapAssoc Q) (H₂.mapLeftUnit Q) (H₂.mapRightUnit Q)
      (H₂.mapBraid β) (H₂.mapTwist t) (H₂.mapTwist w) := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨sm, se, hcmp⟩ := exists_cellsCompare_transformation η Q β t
  have := isEquivalence_functor (isEquivalence_app hη Q.carrier)
  obtain ⟨E, _, _, hE, hθ, hw⟩ := hC
  obtain ⟨hE', hθ'⟩ := isBraidedEquivalenceOf_of_cellsCompare V (η.app Q.carrier) hcmp E hE hθ
  obtain ⟨hadd, hlin, h⟩ := hE'
  refine ⟨_, hadd, hlin, ⟨hadd, hlin, h⟩, hθ', fun s => ?_⟩
  exact appIso_eq_smul_of_squareComm (η.toStrongTrans.squareComm_mapTwist w) (hw s)

/-- Cells and a loop make the categories with roots that their images under the identity
make. -/
theorem rootedCellsMake_idHom_iff (Q : Pseudomonoid V.monoidal)
    (β : Q.mul ≅ V.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul)
    (t w : 𝟙 Q.carrier ≅ 𝟙 Q.carrier) :
    RootedCellsMake V P _ _ _ Q.assoc Q.leftUnit Q.rightUnit β t w ↔
      RootedCellsMake V P _ _ _ ((SymMonBicat.idHom V.toSymMonBicat).mapAssoc Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapLeftUnit Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapRightUnit Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapBraid β)
        ((SymMonBicat.idHom V.toSymMonBicat).mapTwist t)
        ((SymMonBicat.idHom V.toSymMonBicat).mapTwist w) := by
  constructor
  · rintro ⟨E, hadd, hlin, hE, hθ, hw⟩
    exact ⟨E, hadd, hlin, (isBraidedEquivalenceOf_idHom_iff Q β E).1 hE,
      fun X => (hθ X).trans (V.appIso_mapTwist_id t (E.functor.obj X)).symm,
      fun s => (V.appIso_mapTwist_id w _).trans (hw s)⟩
  · rintro ⟨E, hadd, hlin, hE, hθ, hw⟩
    exact ⟨E, hadd, hlin, (isBraidedEquivalenceOf_idHom_iff Q β E).2 hE,
      fun X => (hθ X).trans (V.appIso_mapTwist_id t _),
      fun s => (V.appIso_mapTwist_id w _).symm.trans (hw s)⟩

/-- A category with roots is that of data exactly when it is made of the cells and of the anomaly
on the cylinder. -/
theorem isRootedCategoryOfData_iff {D : ModularObjectData V.toSymMonBicat} (hD : D.IsModular) :
    IsRootedCategoryOfData V D P ↔
      RootedCellsMake V P _ _ _ D.assoc D.leftUnit D.rightUnit D.braid D.twist
        (anomalyIso D hD) :=
  Iff.rfl

/-- The value in a model of the bubble paragraph with the twist is the anomaly on the
cylinder. -/
theorem paragraph_bubble_twist {M : SymMonBicat.{w, v, u}}
    (φ : braidedPresentation.{u₁}.Model M) :
    HEq (φ.paragraph (RibbonGen₂.bubble (.ofGen RibbonGen₂.theta) (.idCell _)))
      (φ.braidedData.bubble φ.braidedData.twist.hom (𝟙 _)) :=
  (evalParagraph_heq_dataValue φ.braidedData φ.hom φ.hom₂
    (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) _).trans
      (heq_of_eq (dataValue_bubble _ _ _))

/-- The homomorphism of a model takes the anomaly on the cylinder of the tautological model to
that of the model. -/
theorem map₂Iso_anomalyIso {M : SymMonBicat.{w, v, u}}
    (φ : braidedPresentation.{u₁}.Model M) :
    ((freeCoordinates braidedPresentation.{u₁}).homomorphism φ).map₂Iso
        (anomalyIso braidedPresentation.{u₁}.freeModel.braidedData
          (isModular_braidedData _)) =
      anomalyIso φ.braidedData (isModular_braidedData φ) := by
  let p := RibbonGen₂.bubble.{u₁} (.ofGen RibbonGen₂.theta) (.idCell _)
  have h₀ : braidedPresentation.{u₁}.freeModel.paragraph p = _ :=
    eq_of_heq (paragraph_bubble_twist braidedPresentation.{u₁}.freeModel)
  refine Iso.ext (eq_of_heq ?_)
  exact (heq_of_eq (congrArg _ h₀.symm)).trans
    (((carriesTo_freeCoordinates _ φ).paragraph p).trans (paragraph_bubble_twist φ))

variable {B : SymMonBicat.{w, v, u}}

attribute [local instance] Canon.Bridge.symMon

/-- A category with roots is of the data of `φ` exactly when it is that of the image of the
pseudomonoid and the anomaly on the cylinder of `φ₀` under `Z`, if the bicategory of `φ₀` is
presented and the homomorphism of `φ₀` followed by `Z` is equivalent to that of `φ`. -/
theorem isRootedCategoryOfData_image_iff {φ₀ : braidedPresentation.{0}.Model B}
    {S : Canon.SymmetricMonoidalPresentation.{0}} {I : S.Model B.carrier}
    (hI : Canon.IsBiequivalence (Canon.SymmetricMonoidalPresentation.Free.evalPseudofunctor I))
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
    {φ : braidedPresentation.{0}.Model V.toSymMonBicat}
    (hZ : (((freeCoordinates braidedPresentation.{0}).homomorphism φ₀).comp
      Z).IsEquivalentTo ((freeCoordinates braidedPresentation.{0}).homomorphism φ)) :
    IsRootedCategoryOfData V φ.braidedData P ↔
      let Q := pseudomonoidOfRefined (S := braidedPresentation.{0}.rel) (fun _ _ h => h) φ₀
      RootedCellsMake V P _ _ _ (Z.mapAssoc Q) (Z.mapLeftUnit Q) (Z.mapRightUnit Q)
        (Z.mapBraid φ₀.braidedData.braid) (Z.mapTwist φ₀.braidedData.twist)
        (Z.mapTwist (anomalyIso φ₀.braidedData (isModular_braidedData φ₀))) := by
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := braidedPresentation.{0}.freeQuotient) (M' := V.toSymMonBicat)
  have e' := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := V.toSymMonBicat) (M' := V.toSymMonBicat)
  have e'' := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := B) (M' := V.toSymMonBicat)
  have hid := Universal.comp_idHom_isEquivalentTo (SymMonBicat.idHom V.toSymMonBicat)
  have hW := e.trans (Universal.comp_idHom_isEquivalentTo _) (e.symm hZ)
  let hS : RefinesModular braidedPresentation.{0}.rel := fun _ _ h => h
  let w₀ := anomalyIso braidedPresentation.{0}.freeModel.braidedData
    (isModular_braidedData _)
  refine (isRootedCategoryOfData_iff (isModular_braidedData φ)).trans
    ((rootedCellsMake_idHom_iff (pseudomonoidOfRefined hS φ) _ _ _).trans
      (Iff.trans ⟨rootedCellsMake_map_of_isEquivalentTo (e'.symm hid) _ _ _ _,
        rootedCellsMake_map_of_isEquivalentTo hid _ _ _ _⟩ ?_))
  rw [← map₂Iso_anomalyIso φ, ← map₂Iso_anomalyIso φ₀]
  refine ((cells_homomorphism_comp hS φ (SymMonBicat.idHom V.toSymMonBicat)
    (RootedCellsMake V P) w₀).symm).trans
      (Iff.trans ⟨rootedCellsMake_map_of_isEquivalentTo hW _ _ _ _,
        rootedCellsMake_map_of_isEquivalentTo (e.symm hW) _ _ _ _⟩ ?_)
  exact (cells_homomorphism_comp hS φ₀ Z (RootedCellsMake V P) w₀).trans
    ⟨rootedCellsMake_map_of_isEquivalentTo (Universal.idHom_comp_isEquivalentTo hI Z) _ _ _ _,
      rootedCellsMake_map_of_isEquivalentTo (e''.symm (Universal.idHom_comp_isEquivalentTo hI Z))
        _ _ _ _⟩

end BordismPresentation.Signature
