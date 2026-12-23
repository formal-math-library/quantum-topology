/-
The operations of linear Gray categories with duals.
-/
import Canon.DefectTQFT.Gray.Operations
import Canon.Lemmas.FurtherNotions.GrayDuals.Cells

/-!
# Operations of linear Gray categories with duals

## Main definitions

* `DefectTQFT.GrayDualOperations k`: a `k`-linear Gray category with duals, with its cells and
  operations written out, among them those of the two kinds of duals and the triangulators between
  the snakes and the identities; `GrayDualOperations k False`: such data whose laws are still to be
  proved.
* `DefectTQFT.GrayDualOperations.Realisation`: a linear Gray category with duals.
* `DefectTQFT.GrayDualOperations.Realisation.operations`: its cells and operations.
* `DefectTQFT.GrayDualOperations.IsLinearGrayCategoryWithDuals`: the operations are those of some
  linear Gray category with duals.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace DefectTQFT

set_option linter.checkUnivs false in
/-- A `k`-linear Gray category with duals, with its cells and operations written out: besides those
of `GrayOperations` the reversal `sharp` of 1-morphisms, the dagger of 2-morphisms with its
evaluation and coevaluation, the folds and the triangulators. A construction such as that of `T_Z`
yields them first, and the laws are a theorem.

In the composite `comp₂ X (dagger X)` the cell `X` is traversed first: it is the source's `X† ⊗ X`.
The triangulator of `f` goes from the snake of display (3.11), the fold of `f` beside `f` followed
by the opposite fold, the dagger of the fold of `f#`, beside `f`, to the identity of `f`. These two
2-morphisms are `zorro` and `straight`; `zorro_eq` and `straight_eq` say that they are these
composites, with the equalities of 1-morphisms that make them composable.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.26

Convention: the laws are asked as an isomorphism with a `GrayCategory` with duals; `GrayDualOperations k False`, outside the source's domain, has no laws (`IsLinearGrayCategoryWithDuals` adds them), like the data of Section 3.4 before Theorem 3.13, but `f## = f` and the equalities that type source and target of (3.11); the † of a 3-morphism is the mate by ev and coev. -/
structure GrayDualOperations (k : Type uk) [Field k] (laws : Prop := True) extends
    GrayOperations.{w, v, u, u₀} k False where
  /-- The dual of a 1-morphism. -/
  sharp : ∀ {a b : Obj}, Hom₁ a b → Hom₁ b a
  /-- The dual of a 2-morphism. -/
  dagger : ∀ {a b : Obj} {f g : Hom₁ a b}, Hom₂ f g → Hom₂ g f
  /-- The evaluation `X† ⊗ X → 1`. -/
  ev : ∀ {a b : Obj} {f g : Hom₁ a b} (X : Hom₂ f g), Hom₃ (comp₂ X (dagger X)) (id₂ f)
  /-- The coevaluation `1 → X ⊗ X†`. -/
  coev : ∀ {a b : Obj} {f g : Hom₁ a b} (X : Hom₂ f g), Hom₃ (id₂ g) (comp₂ (dagger X) X)
  /-- The fold of a 1-morphism. -/
  fold : ∀ {a b : Obj} (f : Hom₁ a b), Hom₂ (id₁ b) (comp₁ (sharp f) f)
  /-- The Z-shaped 2-morphism of a 1-morphism. -/
  zorro : ∀ {a b : Obj} (f : Hom₁ a b), Hom₂ (comp₁ f (id₁ b)) (comp₁ (id₁ a) f)
  /-- The straight 2-morphism of a 1-morphism. -/
  straight : ∀ {a b : Obj} (f : Hom₁ a b), Hom₂ (comp₁ f (id₁ b)) (comp₁ (id₁ a) f)
  /-- The Z is the fold of `f` beside `f`, followed by the dagger of the fold of `f#` beside
  `f`. -/
  zorro_eq : ∀ {a b : Obj} (f : Hom₁ a b), ∃ (h₁ : sharp (sharp f) = f)
    (h₂ : comp₁ f (comp₁ (sharp f) f) = comp₁ (comp₁ f (sharp f)) f),
    zorro f = comp₂ (cast (congrArg (Hom₂ _) h₂) (box₂ (id₂ f) (fold f)))
      (box₂ (cast (congrArg (fun g => Hom₂ (comp₁ g (sharp f)) (id₁ a)) h₁)
        (dagger (fold (sharp f)))) (id₂ f))
  /-- The straight 2-morphism is the identity of `f`. -/
  straight_eq : ∀ {a b : Obj} (f : Hom₁ a b), ∃ (h₁ : f = comp₁ f (id₁ b))
    (h₂ : f = comp₁ (id₁ a) f), straight f = cast (congrArg₂ Hom₂ h₁ h₂) (id₂ f)
  /-- The triangulator. -/
  triangulator : ∀ {a b : Obj} (f : Hom₁ a b), Hom₃ (zorro f) (straight f)
  /-- A Gray category whose 3-morphisms form `k`-vector spaces realises the operations of
  `GrayOperations` and has duals to which the other operations correspond. -/
  exists_duals : laws → ∃ (R : toGrayOperations.Realisation) (E : R.G.Duals),
    (∀ {a b} (f : Hom₁ a b), R.e₁ (sharp f) = E.sharp (R.e₁ f)) ∧
    (∀ {a b} {f g : Hom₁ a b} (X : Hom₂ f g), R.e₂ (dagger X) = (E.pivotal _ _).dual (R.e₂ X)) ∧
    (∀ {a b} {f g : Hom₁ a b} (X : Hom₂ f g),
      HEq (R.e₃ (ev X)) ((E.pivotal _ _).adj (R.e₂ X)).counit) ∧
    (∀ {a b} {f g : Hom₁ a b} (X : Hom₂ f g),
      HEq (R.e₃ (coev X)) ((E.pivotal _ _).adj (R.e₂ X)).unit) ∧
    (∀ {a b} (f : Hom₁ a b), HEq (R.e₂ (fold f)) (E.fold (R.e₁ f))) ∧
    ∀ {a b} (f : Hom₁ a b), HEq (R.e₃ (triangulator f)) (E.triangulator (R.e₁ f)).hom := by
    exact False.elim

namespace GrayDualOperations

set_option linter.checkUnivs false in
/-- A `k`-linear Gray category with duals, as in Theorem 3.13: a Gray category that is `k`-linear,
which means that the 3-morphisms between two 2-morphisms form a `k`-vector space and that all
compositions of 3-morphisms are linear, together with duals as in Definition 3.8.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.26
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.20
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.24 -/
structure Realisation (k : Type uk) [Field k] where
  /-- The Gray category. -/
  G : GrayCategory.{w, v, u, u₀}
  /-- The 3-morphisms form abelian groups. -/
  [preadditive : ∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)]
  /-- The 3-morphisms form `k`-vector spaces with bilinear vertical composition. -/
  [linear : ∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)]
  /-- Composing 3-morphisms with a 2-morphism before them is linear. -/
  whiskerLeft {a b : G.Obj} {f g h : G.Hom a b} (X : f ⟶ g) (Y Y' : g ⟶ h) :
    IsLinearMap k fun φ : Y ⟶ Y' => X ◁ φ
  /-- Composing 3-morphisms with a 2-morphism after them is linear. -/
  whiskerRight {a b : G.Obj} {f g h : G.Hom a b} (X X' : f ⟶ g) (Y : g ⟶ h) :
    IsLinearMap k fun φ : X ⟶ X' => φ ▷ Y
  /-- Composing with a 1-morphism before is linear on 3-morphisms. -/
  compLeft {a b : G.Obj} (c : G.Obj) (f : G.Hom a b) :
    ((Bicategory.Prod.sectR f (G.Hom b c)).toPseudofunctor.comp (G.comp a b c)).LocallyLinear k
  /-- Composing with a 1-morphism after is linear on 3-morphisms. -/
  compRight (a : G.Obj) {b c : G.Obj} (g : G.Hom b c) :
    ((Bicategory.Prod.sectL (G.Hom a b) g).toPseudofunctor.comp (G.comp a b c)).LocallyLinear k
  /-- The duals. -/
  duals : G.Duals

namespace Realisation

variable {k : Type uk} [Field k] (T : Realisation.{w, v, u, u₀} k)

instance (a b : T.G.Obj) (f g : T.G.Hom a b) : Preadditive (f ⟶ g) := T.preadditive a b f g

instance (a b : T.G.Obj) (f g : T.G.Hom a b) : Linear k (f ⟶ g) := T.linear a b f g

/-- All compositions of 3-morphisms are linear. -/
theorem isLinear : T.G.IsLinear k := { T with }

open FurtherNotions.GrayDuals in
/-- The cells of a `k`-linear Gray category with duals and the operations on them. -/
def operations : GrayDualOperations.{w, v, u, u₀} k False where
  Obj := T.G.Obj
  Hom₁ := T.G.Hom
  Hom₂ f g := f ⟶ g
  Hom₃ X X' := X ⟶ X'
  id₁ := T.G.id
  comp₁ f g := (T.G.comp _ _ _).obj (f, g)
  id₂ f := 𝟙 f
  comp₂ X Y := X ≫ Y
  box₂ := T.G.grayProduct
  id₃ X := 𝟙 X
  comp₃ := Linear.comp _ _ _
  hcomp₃ {_ _ _ _ _ X X' Y Y'} := IsBilinearMap.toLinearMap (f := fun φ ψ => φ ▷ Y ≫ X' ◁ ψ)
    (isBilinearMap_hcomp T.isLinear X X' Y Y')
  box₃ {_ _ _ _ _ _ _ X X' Y Y'} := IsBilinearMap.toLinearMap (f := T.G.grayProduct₂)
    (isBilinearMap_grayProduct₂ T.isLinear X X' Y Y')
  tensorator X Y := eqToHom (by rw [grayProduct_id, id_grayProduct]) ≫
    (T.G.tensorator X Y).hom ≫ eqToHom (by rw [grayProduct_id, id_grayProduct])
  sharp := T.duals.sharp
  dagger := (T.duals.pivotal _ _).dual
  ev X := ((T.duals.pivotal _ _).adj X).counit
  coev X := ((T.duals.pivotal _ _).adj X).unit
  fold := T.duals.fold
  zorro := T.G.zorro T.duals.pivotal T.duals.sharp T.duals.fold T.duals.sharp_sharp
  straight f := eqToHom ((obj_id T.G f).trans (id_obj T.G f).symm)
  zorro_eq := zorro_eq_comp T.G T.duals.pivotal T.duals.sharp T.duals.fold T.duals.sharp_sharp
  straight_eq := straight_eq_cast T.G
  triangulator f := (T.duals.triangulator f).hom

end Realisation

/-- The operations form a `k`-linear Gray category with duals: they are the cells and the operations
of one. In particular each category of parallel 1-morphisms is strictly pivotal for the dagger,
composing with a 1-morphism on either side is strictly pivotal, sharp is an involution reversing
composition, and the folds and triangulators satisfy the coherence axioms.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.26
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.24
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41 -/
def IsLinearGrayCategoryWithDuals {k : Type uk} [Field k]
    (O : GrayDualOperations.{w, v, u, u₀} k False) : Prop :=
  ∃ T : Realisation k, T.operations = O

end GrayDualOperations

end DefectTQFT
