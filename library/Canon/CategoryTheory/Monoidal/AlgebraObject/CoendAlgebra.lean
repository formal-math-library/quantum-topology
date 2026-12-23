import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The coend algebra of a braided monoidal category

The coend `F = ∫^V V* ⊗ V` of a braided monoidal category, with the product that the braiding
gives it.

## Main definitions

* `CategoryTheory.BraidedCategory.CoendAlgebra C`: the coend algebras of `C`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braid of four strands `(a ⊗ b) ⊗ (c ⊗ d) ⟶ (c ⊗ a) ⊗ (b ⊗ d)` in which the pair
`a ⊗ b` crosses `c` by the braiding `β_ (a ⊗ b) c`. -/
def coendBraid (a b c d : C) : (a ⊗ b) ⊗ (c ⊗ d) ⟶ (c ⊗ a) ⊗ (b ⊗ d) :=
  (α_ (a ⊗ b) c d).inv ≫ (β_ (a ⊗ b) c).hom ▷ d ≫ (α_ c (a ⊗ b) d).hom ≫
    c ◁ (α_ a b d).hom ≫ (α_ c a (b ⊗ d)).inv

variable (C)

/-- A coend algebra `F_A = ∫^V V* ⊗ V` of a braided monoidal category `A`: an object `X` with maps
`ι_V : V* ⊗ V ⟶ X`, one for every object `V` with a dual, which is the coend, and the algebra
structure that the braiding induces on it.

* Coend: the family `ι` is dinatural, `ι_V ∘ (φ* ⊗ id_V) = ι_W ∘ (id_{W*} ⊗ φ)` for
  `φ : V ⟶ W`, and every dinatural family `g_V : V* ⊗ V ⟶ M` factors through it by a unique
  map `X ⟶ M`.
* Product: `mul ∘ (ι_V ⊗ ι_W)` is `ι_{V ⊗ W}` after the braid
  `(V* ⊗ V) ⊗ (W* ⊗ W) ⟶ (W* ⊗ V*) ⊗ (V ⊗ W)` that carries `V* ⊗ V` across `W*` by the
  braiding; here `(V ⊗ W)* = W* ⊗ V*`.
* Unit: `one = ι_𝟙` (the unit object is its own dual).
* The pairs `ι_V ⊗ ι_W` are jointly epimorphic, so the formula on them fixes the product.
* The unit laws and associativity are required: `X ⊗ X ⊗ X` is not assumed to be a coend, so
  associativity does not follow from the formulas on the maps `ι_V`.

See more: bzbj-integrating-quantum-groups p.32
Convention: the product is that of p.33 on the maps `ι_V` of presentation (4.2), `V*` the right dual; any braided category with such a coend is allowed, indexed by objects with right duals (for rigid `A` in `Pr_c` the compact ones), and joint epimorphy of `ι_V ⊗ ι_W` holds there as `⊗` is cocontinuous. -/
structure CoendAlgebra where
  /-- The object `F_A`. -/
  X : C
  /-- The coend maps `ι_V : V* ⊗ V ⟶ F_A`. -/
  ι : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ X
  /-- Every dinatural family factors through `ι` by a unique map. -/
  universal : ∀ (M : C) (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
    (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
    ∃! h : X ⟶ M, ∀ (V : C) [HasRightDual V], ι V ≫ h = g V
  /-- The family `ι` is dinatural. -/
  dinatural : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
    rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W
  /-- The multiplication `F_A ⊗ F_A ⟶ F_A`. -/
  mul : X ⊗ X ⟶ X
  /-- The pairs `ι_V ⊗ ι_W` are jointly epimorphic. -/
  tensor_ext : ∀ {M : C} {f g : X ⊗ X ⟶ M}, (∀ (V W : C) [HasRightDual V] [HasRightDual W],
    (ι V ⊗ₘ ι W) ≫ f = (ι V ⊗ₘ ι W) ≫ g) → f = g
  /-- The multiplication on the maps `ι_V`. -/
  mul_ι : ∀ (V W : C) [HasRightDual V] [HasRightDual W], (ι V ⊗ₘ ι W) ≫ mul =
    coendBraid Vᘁ V Wᘁ W ≫ @ι (V ⊗ W) hasRightDualTensor
  /-- The unit `𝟙 ⟶ F_A`. -/
  one : 𝟙_ C ⟶ X
  /-- The unit is `ι_𝟙`. -/
  one_eq : one = (λ_ (𝟙_ C)).inv ≫ ι (𝟙_ C)
  one_mul : one ▷ X ≫ mul = (λ_ X).hom
  mul_one : X ◁ one ≫ mul = (ρ_ X).hom
  mul_assoc : mul ▷ X ≫ mul = (α_ X X X).hom ≫ X ◁ mul ≫ mul

end CategoryTheory.BraidedCategory
