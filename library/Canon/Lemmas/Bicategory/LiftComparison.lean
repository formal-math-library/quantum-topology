/-
The cells of a monoidal homomorphism lifted along an equivalence on categories of 1-cells.
-/
import Canon.Lemmas.Bicategory.ComparisonEquivalence
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Bicategory.OverPasting
import Canon.Lemmas.Bicategory.PointwiseEquivalence

/-!
# Lifting the cells of a monoidal homomorphism

Let `H : M → M′` be homomorphism data that are an equivalence on every category of 1-cells and
`G : N → M′` homomorphism data, with ends `E` of `G` over `M`.  The comparisons `χ`, `ι` and the
cells `ω`, `γ`, `δ` of `G` have unique cells over them, and these are homomorphism data
`N → M` on the lifted homomorphism (`MonoidalHomomorphismData.liftData`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {S : TensorAssociator M} {S' : TensorAssociator M'} {T : TensorAssociator N}
  {U : TensorUnit S} {U' : TensorUnit S'} {V : TensorUnit T}
  {H : MonoidalHomomorphismData U U'} {G : MonoidalHomomorphismData V U'}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor G.toPseudofunctor)

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- A tensored end of equivalences is an equivalence. -/
theorem isEquivalence_tensorEnd {P Q : M'} {A B : M} {X : P ⟶ H.obj A} {Y : Q ⟶ H.obj B}
    (hX : Bicategory.IsEquivalence X) (hY : Bicategory.IsEquivalence Y) :
    Bicategory.IsEquivalence (H.tensorEnd X Y) :=
  (SymBicatGeneral.isEquivalence_tensorHom S' hX hY).comp
    ⟨H.χ.inv.app (A, B),
      ⟨{ hom := H.χ.unit.hom.as.app (A, B)
         inv := H.χ.unit.inv.as.app (A, B)
         hom_inv_id := congrArg (fun m => m.as.app (A, B)) H.χ.unit.hom_inv_id
         inv_hom_id := congrArg (fun m => m.as.app (A, B)) H.χ.unit.inv_hom_id }⟩,
      ⟨{ hom := H.χ.counit.hom.as.app (A, B)
         inv := H.χ.counit.inv.as.app (A, B)
         hom_inv_id := congrArg (fun m => m.as.app (A, B)) H.χ.counit.hom_inv_id
         inv_hom_id := congrArg (fun m => m.as.app (A, B)) H.χ.counit.inv_hom_id }⟩⟩

/-- The 1-cell over a component of the comparison of `G`. -/
def liftχApp (a b : N) : S.tensorObj (E.obj a) (E.obj b) ⟶ E.obj (T.tensorObj a b) :=
  (H.toPseudofunctor.exists_over (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b))
    (G.χApp a b) (E.app (T.tensorObj a b))).choose

/-- The square under the 1-cell over a component of the comparison of `G`. -/
def χSquareOver (a b : N) :
    G.χApp a b ≫ E.app (T.tensorObj a b) ≅
      H.tensorEnd (E.app a) (E.app b) ≫ H.map (liftχApp E a b) :=
  (H.toPseudofunctor.exists_over (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b))
    (G.χApp a b) (E.app (T.tensorObj a b))).choose_spec.some

/-- The naturality cell over that of the comparison of `G`. -/
def liftχNat {a b a' b' : N} (f : a ⟶ a') (g : b ⟶ b') :
    S.tensorHom (E.liftMap f) (E.liftMap g) ≫ liftχApp E a' b' ≅
      liftχApp E a b ≫ E.liftMap (T.tensorHom f g) :=
  H.toPseudofunctor.reflect₂Iso (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b))
    (H.toPseudofunctor.compOver (H.tensorSquare (E.square f) (E.square g)) (χSquareOver E a' b'))
    (H.toPseudofunctor.compOver (χSquareOver E a b) (E.square (T.tensorHom f g)))
    (tensorComparisonNat G.χ.hom f g)

/-- The naturality cell lies over that of `G`. -/
theorem overCell_liftχNat {a b a' b' : N} (f : a ⟶ a') (g : b ⟶ b') :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (E.square f) (E.square g)) (χSquareOver E a' b'))
      (H.toPseudofunctor.compOver (χSquareOver E a b) (E.square (T.tensorHom f g)))
      (tensorComparisonNat G.χ.hom f g).hom (liftχNat E f g).hom :=
  H.toPseudofunctor.overCell_reflect₂
    (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b)) _ _ _

/-- The comparison of the lift. -/
def liftχ : (E.lift.prod E.lift).comp S.tensor ⟶ T.tensor.comp E.lift where
  app p := liftχApp E p.1 p.2
  naturality f := liftχNat E f.1 f.2
  naturality_naturality η := Pseudofunctor.OverCell.unique
    (isEquivalence_tensorEnd (E.isEquivalence _) (E.isEquivalence _))
    (((overCell_tensor (E.overCell_map₂ η.1) (E.overCell_map₂ η.2)).whiskerRight _).comp
      (overCell_liftχNat E _ _))
    ((overCell_liftχNat E _ _).comp ((E.overCell_map₂ (T.tensor.map₂ η)).whiskerLeft _))
    (G.χ.hom.naturality_naturality η)
  naturality_id p := Pseudofunctor.OverCell.unique
    (isEquivalence_tensorEnd (E.isEquivalence _) (E.isEquivalence _))
    ((overCell_liftχNat E (𝟙 p.1) (𝟙 p.2)).comp
      (((E.overCell_map₂ (T.tensorIdIso p.1 p.2).hom).comp
        (E.overCell_mapId _)).whiskerLeft (χSquareOver E p.1 p.2)))
    ((((overCell_tensor (E.overCell_mapId p.1) (E.overCell_mapId p.2)).comp
        overCell_tensorIdIso).whiskerRight (χSquareOver E p.1 p.2)).comp <|
      (Pseudofunctor.OverCell.leftUnitor_hom _).comp (Pseudofunctor.OverCell.rightUnitor_inv _))
    (G.χ.hom.naturality_id p)
  naturality_comp f g := Pseudofunctor.OverCell.unique
    (isEquivalence_tensorEnd (E.isEquivalence _) (E.isEquivalence _))
    ((overCell_liftχNat E (f.1 ≫ g.1) (f.2 ≫ g.2)).comp
      (((E.overCell_map₂ (tensorator T.tensor f.1 g.1 f.2 g.2).inv).comp
        (E.overCell_mapComp _ _)).whiskerLeft _))
    ((((overCell_tensor (E.overCell_mapComp f.1 g.1) (E.overCell_mapComp f.2 g.2)).comp
        (overCell_tensorator_inv _ _ _ _)).whiskerRight _).comp <|
      (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
      ((overCell_liftχNat E g.1 g.2).whiskerLeft _).comp <|
      (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
      ((overCell_liftχNat E f.1 f.2).whiskerRight _).comp
        (Pseudofunctor.OverCell.associator_hom _ _ _))
    (G.χ.hom.naturality_comp f g)

/-- The components of the comparison of the lift are equivalences. -/
theorem isEquivalence_liftχApp (a b : N) : Bicategory.IsEquivalence (liftχApp E a b) :=
  H.toPseudofunctor.isEquivalence_of_over
    (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b)) (E.isEquivalence _)
    (isEquivalence_χApp a b) (χSquareOver E a b)

/-- The comparison of the lift as an equivalence. -/
def liftχEquivalence :
    Bicategory.Equivalence ((E.lift.prod E.lift).comp S.tensor) (T.tensor.comp E.lift) :=
  have h := Pseudofunctor.StrongTrans.isEquivalence_of_app (liftχ E)
    fun p => isEquivalence_liftχApp E p.1 p.2
  Bicategory.Equivalence.mkOfAdjointifyCounit h.choose_spec.1.some h.choose_spec.2.some

/-- The 1-cell over the unit comparison of `G`. -/
def liftιApp : U.unit ⟶ E.obj V.unit :=
  (H.toPseudofunctor.exists_over ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ G.ι.hom
    (E.app V.unit)).choose

/-- The square under the 1-cell over the unit comparison of `G`. -/
def ιSquareOver : G.ι.hom ≫ E.app V.unit ≅ H.ι.hom ≫ H.map (liftιApp E) :=
  (H.toPseudofunctor.exists_over ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ G.ι.hom
    (E.app V.unit)).choose_spec.some

/-- The unit comparison of the lift as an equivalence. -/
def liftιEquivalence : Bicategory.Equivalence U.unit (E.obj V.unit) :=
  have h : Bicategory.IsEquivalence (liftιApp E) := H.toPseudofunctor.isEquivalence_of_over
    ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ (E.isEquivalence _)
    ⟨G.ι.inv, ⟨G.ι.unit⟩, ⟨G.ι.counit⟩⟩ (ιSquareOver E)
  Bicategory.Equivalence.mkOfAdjointifyCounit h.choose_spec.1.some h.choose_spec.2.some

end CategoryTheory.Bicategory.MonoidalHomomorphismData

end
