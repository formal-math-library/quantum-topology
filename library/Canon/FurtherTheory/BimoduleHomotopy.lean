/-
Homotopy equivalence of type DA bimodules over the algebras of slices.
-/
import Canon.BorderedKnot.Bimodule

/-!
# Homotopy equivalence of type DA bimodules

A morphism of type DA bimodules consists of maps of the same kind as their operations.  It has a
differential, and morphisms can be composed.  A homomorphism is a morphism with differential zero,
and two bimodules are homotopy equivalent when there are homomorphisms between them, inverse to one
another up to differentials.

## Main definitions

* `FurtherTheory.DAMaps`: the maps of a morphism, with their composition and differential.
* `FurtherTheory.DAHomotopyEquivalent`: homotopy equivalence.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y Z : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The maps of a morphism from `X` to `Y`: `f x as y` is the coefficient of the generator `y` in
the value on the generator `x` and the inputs `as`, and lies in the outgoing algebra. -/
abbrev DAMaps (X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Type :=
  X.Gen → List (PureElement m₁ k₁ S₁) → Y.Gen → SliceAlgebra m₂ k₂ S₂

namespace DAMaps

/-- The identity: without inputs, every generator goes to itself. -/
noncomputable def id (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : DAMaps X X :=
  open Classical in fun x as y =>
    if as = [] ∧ x = y then basisElem (PureElement.idem (X.left x)) else 0

/-- The composite, `f` first: `f` reads the first inputs and `g` the others, and the outputs are
multiplied. -/
noncomputable def comp (f : DAMaps X Y) (g : DAMaps Y Z) : DAMaps X Z := fun x as z =>
  ∑ j ∈ Finset.range (as.length + 1), ∑ y : Y.Gen, f x (as.take j) y * g y (as.drop j) z

/-- The differential of a morphism: the differential of the output, the differential of each
input, the product of each two neighbouring inputs, and the composites with the operations of the
two bimodules. -/
noncomputable def differential (f : DAMaps X Y) : DAMaps X Y := fun x as y =>
  SliceAlgebra.differential (f x as y) +
    (∑ j : Fin as.length, extend (fun b => f x (as.set (j : ℕ) b) y)
      (SliceAlgebra.differential (basisElem as[(j : ℕ)]))) +
    (∑ j : Fin (as.length - 1),
      extend (fun b => f x (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)) y)
        (basisElem (as[(j : ℕ)]'(by omega)) * basisElem (as[(j : ℕ) + 1]'(by omega)))) +
    (comp X.op f x as y + comp f Y.op x as y)

/-- The maps form a graded morphism of degree `d`: they respect the idempotents, raise the Maslov
grading by `d` and one for each input, and keep the Alexander grading. -/
def IsMorphism (d : ℤ) (f : DAMaps X Y) : Prop :=
  ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (f x as y) b ≠ 0 →
    (b.left = X.left x ∧ b.right = Y.left y) ∧ Composable (X.right x) as (Y.right y) ∧
    b.maslov + Y.maslov y = X.maslov x + (as.map PureElement.maslov).sum + as.length + d ∧
    b.alexander + Y.alexander y = X.alexander x + (as.map PureElement.alexander).sum

end DAMaps

/-- Two type DA bimodules are homotopy equivalent: there are homomorphisms of degree zero between
them, in both directions, whose composites are homotopic to the identities.

See more: ozsvath-szabo-kauffman-states-bordered p.18
See more: ozsvath-szabo-kauffman-states-bordered p.19
See more: ozsvath-szabo-kauffman-states-bordered p.20
Convention: morphisms are graded, as the bimodules are: homomorphisms have degree zero, homotopies degree one; this is homotopy equivalence itself, with no third bimodule to be compatible with. -/
def DAHomotopyEquivalent (X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Prop :=
  X.IsDABimodule ∧ Y.IsDABimodule ∧
    ∃ (f : DAMaps X Y) (g : DAMaps Y X) (h : DAMaps X X) (h' : DAMaps Y Y),
      (f.IsMorphism 0 ∧ f.differential = 0) ∧ (g.IsMorphism 0 ∧ g.differential = 0) ∧
      (h.IsMorphism 1 ∧ f.comp g - DAMaps.id X = h.differential) ∧
      h'.IsMorphism 1 ∧ g.comp f - DAMaps.id Y = h'.differential

end FurtherTheory
