/-
Coherent data on the families of pieces of given kinds.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Cutting

/-!
# Coherent data on families of pieces

* `PiecesPseudo`: a category for every kind of piece, a morphism of families of them for every
  morphism of families of pieces in a class, isomorphisms for the classes of paths and coherent
  comparisons for composites and identities.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable (k : Type w) [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The family of the categories of pieces of the given kinds. -/
abbrev piecesValue {k : Type w} [CommRing k] {κ : Type} (A : κ → Pr.{w, w, w+1} k) {n : ℕ}
    (c : Fin n → κ) : PrOp.Fam.{w} k :=
  PrOp.Fam.of fun i => A (c i)

set_option linter.checkUnivs false in
/-- Morphisms of families of categories for the morphisms of families of pieces in a class,
isomorphisms for their classes of paths and coherent comparisons for composites and
identities. -/
structure PiecesPseudo (Q : FamClass U hC) {κ : Type} (piece : κ → C)
    (A : κ → Pr.{w, w, w+1} k) where
  /-- The morphisms and the isomorphisms of classes of paths. -/
  val : ∀ {m n : ℕ} (c : Fin m → κ) (d : Fin n → κ),
    FundamentalGroupoid (Q.pieces piece c ⟶ Q.pieces piece d) ⥤
      (piecesValue A c ⟶ piecesValue A d)
  index_val : ∀ {m n : ℕ} {c : Fin m → κ} {d : Fin n → κ}
    (f : Q.pieces piece c ⟶ Q.pieces piece d),
    PrOp.Fam.Hom.index ((val c d).obj ⟨f⟩) = OperadicNerve.Fam.Hom.index f.1
  /-- The comparison for a composite. -/
  comp : ∀ {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (g : Q.pieces piece b ⟶ Q.pieces piece c)
    (h : Q.pieces piece a ⟶ Q.pieces piece c), f ≫ g = h →
      ((val a c).obj ⟨h⟩ ⟶ (val a b).obj ⟨f⟩ ≫ (val b c).obj ⟨g⟩)
  /-- The comparison for an identity. -/
  unit : ∀ {n : ℕ} (c : Fin n → κ), (val c c).obj ⟨𝟙 (Q.pieces piece c)⟩ ⟶ 𝟙 (piecesValue A c)
  comp_natural : ∀ {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}
    {f f' : Q.pieces piece a ⟶ Q.pieces piece b} {g g' : Q.pieces piece b ⟶ Q.pieces piece c}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g')
    {h h' : Q.pieces piece a ⟶ Q.pieces piece c} (e : f ≫ g = h) (e' : f' ≫ g' = h')
    (x : (piecesValue A a).total),
    cellApp ((val a c).map (X := ⟨h⟩) (Y := ⟨h'⟩)
        ((homClassComp Q.continuous_comp α β).cast e.symm e'.symm)) x ≫
          cellApp (comp f' g' h' e') x =
      cellApp (comp f g h e) x ≫
        (PrOp.Fam.Hom.functor ((val b c).obj ⟨g⟩)).map
          (cellApp ((val a b).map (X := ⟨f⟩) (Y := ⟨f'⟩) α) x) ≫
        cellApp ((val b c).map (X := ⟨g⟩) (Y := ⟨g'⟩) β)
          ((PrOp.Fam.Hom.functor ((val a b).obj ⟨f'⟩)).obj x)
  assoc : ∀ {l m n p : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ} {d : Fin p → κ}
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (g : Q.pieces piece b ⟶ Q.pieces piece c)
    (h : Q.pieces piece c ⟶ Q.pieces piece d) (fg : Q.pieces piece a ⟶ Q.pieces piece c)
    (gh : Q.pieces piece b ⟶ Q.pieces piece d) (t : Q.pieces piece a ⟶ Q.pieces piece d)
    (h₁ : f ≫ g = fg) (h₂ : g ≫ h = gh) (h₃ : fg ≫ h = t) (h₄ : f ≫ gh = t)
    (x : (piecesValue A a).total),
    cellApp (comp fg h t h₃) x ≫
        (PrOp.Fam.Hom.functor ((val c d).obj ⟨h⟩)).map (cellApp (comp f g fg h₁) x) =
      cellApp (comp f gh t h₄) x ≫
        cellApp (comp g h gh h₂) ((PrOp.Fam.Hom.functor ((val a b).obj ⟨f⟩)).obj x)
  unit_comp : ∀ {m n : ℕ} {a : Fin m → κ} {b : Fin n → κ}
    (g : Q.pieces piece a ⟶ Q.pieces piece b) (x : (piecesValue A a).total),
    cellApp (comp (𝟙 _) g g (Category.id_comp g)) x ≫
      (PrOp.Fam.Hom.functor ((val a b).obj ⟨g⟩)).map (cellApp (unit a) x) = 𝟙 _
  comp_unit : ∀ {m n : ℕ} {a : Fin m → κ} {b : Fin n → κ}
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (x : (piecesValue A a).total),
    cellApp (comp f (𝟙 _) f (Category.comp_id f)) x ≫
      cellApp (unit b) ((PrOp.Fam.Hom.functor ((val a b).obj ⟨f⟩)).obj x) = 𝟙 _

end FactorizationHomology.Bridge

end
