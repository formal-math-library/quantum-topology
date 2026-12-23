/-
The representations of the gadget quiver generated at one node.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Action
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Representations generated at one node

For each node the representation generated freely at that node by the unit object is written
down, first with a zero object at the further vertex; the free completion at the further vertex
then adds one summand for every arrow into it.

* `FieldTheoryResults.Spherical.Gadget.Rep.atS`, `atS'`, `atC`, `atD`, `atD'`: the generated
  representations.
* `FieldTheoryResults.Spherical.Gadget.Rep.hat`, `hatDesc`: the free completion at the further vertex.
-/

namespace FieldTheoryResults.Spherical.Gadget.Rep

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject

universe v u

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] (G : C) (f : Fin n → (G ⊗ G ⟶ G))

/-- The representation generated at `s`. -/
@[reducible]
noncomputable def atS : Rep G f where
  obj
    | .node .s => 𝟙_ C
    | .node .s' => 0
    | .node .c => G
    | .node .d => G
    | .node .d' => 0
    | .node (.y _) => G
    | .top => 0
  act
    | .uc => (ρ_ G).hom
    | .ud => (ρ_ G).hom
    | .ud' => 0
    | .a i => f i
  arr
    | .w => 0
    | .b _ => 𝟙 G
    | .b' _ => 0
  mark _ _ := 0
  rel i := by
    change G ◁ (ρ_ G).hom ≫ f i =
      (α_ G G (𝟙_ C)).inv ≫ f i ▷ 𝟙_ C ≫ (ρ_ G).hom ≫ 𝟙 G
    simp
  rel' i := by simp

/-- The representation generated at `s'`. -/
@[reducible]
noncomputable def atS' : Rep G f where
  obj
    | .node .s => 0
    | .node .s' => 𝟙_ C
    | .node .c => 𝟙_ C
    | .node .d => 0
    | .node .d' => G
    | .node (.y _) => G
    | .top => 0
  act
    | .uc => 0
    | .ud => 0
    | .ud' => (ρ_ G).hom
    | .a _ => (ρ_ G).hom
  arr
    | .w => 𝟙 (𝟙_ C)
    | .b _ => 0
    | .b' _ => 𝟙 G
  mark _ _ := 0
  rel i := by simp
  rel' i := by
    change G ◁ 𝟙 (𝟙_ C) ≫ (ρ_ G).hom = (ρ_ G).hom ≫ 𝟙 G
    simp

/-- The representation generated at `c`. -/
@[reducible]
noncomputable def atC : Rep G f where
  obj
    | .node .s => 0
    | .node .s' => 0
    | .node .c => 𝟙_ C
    | .node .d => 0
    | .node .d' => 0
    | .node (.y _) => G
    | .top => 0
  act
    | .uc => 0
    | .ud => 0
    | .ud' => 0
    | .a _ => (ρ_ G).hom
  arr _ := 0
  mark _ _ := 0
  rel i := by simp
  rel' i := by simp

/-- The representation generated at `d`. -/
@[reducible]
noncomputable def atD : Rep G f where
  obj
    | .node .s => 0
    | .node .s' => 0
    | .node .c => 0
    | .node .d => 𝟙_ C
    | .node .d' => 0
    | .node (.y _) => 𝟙_ C
    | .top => 0
  act _ := 0
  arr
    | .w => 0
    | .b _ => 𝟙 (𝟙_ C)
    | .b' _ => 0
  mark _ _ := 0
  rel i := by simp
  rel' i := by simp

/-- The representation generated at `d'`. -/
@[reducible]
noncomputable def atD' : Rep G f where
  obj
    | .node .s => 0
    | .node .s' => 0
    | .node .c => 0
    | .node .d => 0
    | .node .d' => 𝟙_ C
    | .node (.y _) => 𝟙_ C
    | .top => 0
  act _ := 0
  arr
    | .w => 0
    | .b _ => 0
    | .b' _ => 𝟙 (𝟙_ C)
  mark _ _ := 0
  rel i := by simp
  rel' i := by simp

variable {G f} [HasFiniteBiproducts C]

/-- The representation with the same objects at the nodes and, at the further vertex, one
summand for every arrow into it. -/
@[reducible]
noncomputable def hat (X : Rep G f) : Rep G f where
  obj
    | .node q => X.obj (.node q)
    | .top => ⨁ fun j : (q : Node n) × Fin q.weight => X.obj (.node j.1)
  act := X.act
  arr := X.arr
  mark q j := biproduct.ι (fun j : (q : Node n) × Fin q.weight => X.obj (.node j.1)) ⟨q, j⟩
  rel := X.rel
  rel' := X.rel'

/-- A morphism out of the free completion, from its components at the nodes. -/
@[reducible]
noncomputable def hatDesc {X Y : Rep G f} (app : ∀ q : Node n, X.obj (.node q) ⟶ Y.obj (.node q))
    (hact : ∀ e, G ◁ app e.src ≫ Y.act e = X.act e ≫ app e.tgt)
    (harr : ∀ e, app e.src ≫ Y.arr e = X.arr e ≫ app e.tgt) : hat X ⟶ Y where
  app
    | .node q => app q
    | .top => biproduct.desc fun j => app j.1 ≫ Y.mark j.1 j.2
  comm_act := hact
  comm_arr := harr
  comm_mark q j := by simp

omit [MonoidalPreadditive C] in
/-- Two morphisms out of a free completion agree when they agree at the nodes. -/
theorem hat_hom_ext {X Y : Rep G f} {φ ψ : hat X ⟶ Y}
    (h : ∀ q, φ.app (.node q) = ψ.app (.node q)) : φ = ψ :=
  hom_ext fun
    | .node q => h q
    | .top => by
      refine biproduct.hom_ext' _ _ fun j => ?_
      rw [← φ.comm_mark, ← ψ.comm_mark, h]

end FieldTheoryResults.Spherical.Gadget.Rep
