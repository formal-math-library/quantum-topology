import Canon.AlgebraicTopology.Spectrum.Symmetric.Homology
import Mathlib.CategoryTheory.Triangulated.Pretriangulated


universe w v u u'

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace StableHomotopy

variable {D : Type u} [Category.{v} D] (H : ℤ → D ⥤ AddCommGrpCat.{w})

def IsHomologySubcomplex {A B : D} (i : A ⟶ B) : Prop :=
  ∀ k, Function.Injective ((H k).map i).hom

def IsHomologyQuotientComplex {B C : D} (q : B ⟶ C) : Prop :=
  ∀ k, Function.Surjective ((H k).map q).hom

def IsHomologySubquotient (X B : D) : Prop :=
  (∃ (C : D) (q : B ⟶ C) (i : X ⟶ C),
      IsHomologyQuotientComplex H q ∧ IsHomologySubcomplex H i) ∨
    ∃ (A : D) (i : A ⟶ B) (q : A ⟶ X),
      IsHomologySubcomplex H i ∧ IsHomologyQuotientComplex H q

def modTwoHomology {D' : Type u'} [Category.{v} D']
    (S : SymmetricSpectrum.HomotopySetting.{w} SSet.SymmetricSpectrum.{u})
    (L : SSet.SymmetricSpectrum.{u} ⥤ D') [L.IsLocalization S.stableEquivalence]
    [MonoidalCategory D'] (k : ℤ) : D' ⥤ AddCommGrpCat.{w} :=
  S.generalizedHomology L (L.obj (SSet.SymmetricSpectrum.eilenbergMacLane (ULift.{u} (ZMod 2)))) k

variable [HasZeroObject D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (𝕊 : D)

def HasAttachingMap {s : ℤ} (α : 𝕊⟦s⟧ ⟶ 𝕊) (n : ℤ) (Z : D) : Prop :=
  ∃ (C : D) (g : 𝕊⟦n⟧ ⟶ C) (h : C ⟶ (𝕊⟦s⟧)⟦n⟧⟦(1 : ℤ)⟧),
    Triangle.mk (α⟦n⟧') g h ∈ distTriang D ∧ IsHomologySubquotient H C Z

def IsTwoCellSubquotient {n m : ℤ} {C T Z : D} (g : 𝕊⟦n⟧ ⟶ C) (h : C ⟶ T) (a : (H n).obj Z)
    (b : (H m).obj Z) : Prop :=
  (∃ (C' : D) (q : Z ⟶ C') (i : C ⟶ C'),
      IsHomologyQuotientComplex H q ∧ IsHomologySubcomplex H i ∧
      (∃ u, ((H n).map g).hom u ≠ 0 ∧
        ((H n).map i).hom (((H n).map g).hom u) = ((H n).map q).hom a) ∧
      ∃ t, ((H m).map h).hom t ≠ 0 ∧ ((H m).map i).hom t = ((H m).map q).hom b) ∨
    ∃ (A : D) (i : A ⟶ Z) (q : A ⟶ C),
      IsHomologySubcomplex H i ∧ IsHomologyQuotientComplex H q ∧
      (∃ a' u, ((H n).map i).hom a' = a ∧ ((H n).map q).hom a' = ((H n).map g).hom u ∧
        ((H n).map g).hom u ≠ 0) ∧
      ∃ b', ((H m).map i).hom b' = b ∧ ((H m).map h).hom (((H m).map q).hom b') ≠ 0

structure CellDiagram (Z : D) where
  Node : ℤ → Type
  [fintype : ∀ k, Fintype (Node k)]
  finite : Finite (Σ k, Node k)
  cls : ∀ k, Node k → (H k).obj Z
  basis : ∀ k, Function.Bijective fun c : Node k → ZMod 2 => ∑ x, (c x).val • cls k x
  edge : (Σ k, Node k) → (Σ k, Node k) → Prop
  dim_lt : ∀ x y, edge x y → x.1 < y.1
  attachingMap : ∀ x y, edge x y → (𝕊⟦y.1 - x.1 - 1⟧ ⟶ 𝕊)
  attachingMap_ne_zero : ∀ x y (h : edge x y), attachingMap x y h ≠ 0
  edgeCells : ∀ x y (h : edge x y), ∃ (C : D) (g : 𝕊⟦x.1⟧ ⟶ C)
      (δ : C ⟶ (𝕊⟦y.1 - x.1 - 1⟧)⟦x.1⟧⟦(1 : ℤ)⟧),
    Triangle.mk ((attachingMap x y h)⟦x.1⟧') g δ ∈ distTriang D ∧
      IsTwoCellSubquotient H 𝕊 g δ (cls x.1 x.2) (cls y.1 y.2)
  wedge : ∀ x y, x.1 < y.1 → ¬ Relation.TransGen edge x y →
    IsTwoCellSubquotient H 𝕊 (biprod.inl : 𝕊⟦x.1⟧ ⟶ 𝕊⟦x.1⟧ ⊞ 𝕊⟦y.1⟧) biprod.snd
      (cls x.1 x.2) (cls y.1 y.2)

attribute [instance] CellDiagram.fintype

variable {H 𝕊}

def CellDiagram.edgeSubquotient {Z : D} (Γ : CellDiagram H 𝕊 Z) {x y : Σ k, Γ.Node k}
    (h : Γ.edge x y) : D :=
  (Γ.edgeCells x y h).choose

end StableHomotopy
