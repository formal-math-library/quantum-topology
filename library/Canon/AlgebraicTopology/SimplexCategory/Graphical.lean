import Canon.AlgebraicTopology.SimplicialSpace.Segal
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Order.Category.LinOrd

universe u v

open CategoryTheory Limits Simplicial

/-- A finite ordered set (Kock: ⸢ordered⸣ is totally ordered, `Δ` being a skeleton): a finite
linearly ordered type; the empty order is an object.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.1,
unnumbered (in passing).
Catalogue: qt-def-category-of-finite-ordered-sets. -/
structure FinLinOrd extends LinOrd where
  /-- The underlying order is finite. -/
  [finite : Finite carrier]

attribute [instance] FinLinOrd.finite

namespace FinLinOrd

/-- A finite ordered set coerces to its underlying type.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.1,
unnumbered (in passing).
Catalogue: qt-def-category-of-finite-ordered-sets. -/
instance : CoeSort FinLinOrd (Type _) := ⟨fun X => X.carrier⟩

/-- `FinOrd`: finite ordered sets and order-preserving maps, the full subcategory of `LinOrd`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.1,
unnumbered (in passing).
Catalogue: qt-def-category-of-finite-ordered-sets. -/
instance : LargeCategory FinLinOrd := inferInstanceAs <| Category (InducedCategory _ toLinOrd)

/-- The finite ordered set with underlying finite linear order `α`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.1,
unnumbered (in passing).
Catalogue: qt-def-category-of-finite-ordered-sets. -/
abbrev of (α : Type*) [Finite α] [LinearOrder α] : FinLinOrd where
  carrier := α

end FinLinOrd

namespace AugmentedSimplexCategory

/-- `µ(n) : n → 1`, the unique order-preserving map from Kock's ordinal `n` to the one-element
ordinal `1 = ⦋0⦌`, the terminal object (`µ(0)` starts at the empty ordinal `WithInitial.star`).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.4.
Catalogue: qt-not-the-unique-order-preserving-map-n-n-1. -/
def mu (x : AugmentedSimplexCategory) : x ⟶ WithInitial.of ⦋0⦌ :=
  match x with
  | .star => WithInitial.starInitial.to _
  | .of y => inclusion.map (SimplexCategory.const y ⦋0⦌ 0)

end AugmentedSimplexCategory

/-- A strand diagram from a column of `n` dots to a column of `m` dots: by rule (i) each source
dot starts one strand, and the diagram is recorded by sending each source dot to the target dot
its strand ends at.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
@[ext]
structure StrandDiagram (n m : ℕ) where
  /-- The target dot of the strand leaving source dot `i`. -/
  target : Fin n → Fin m

namespace StrandDiagram

variable {n m k n' m' : ℕ}

/-- The identity diagram: a strand from each dot to itself.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
def id (n : ℕ) : StrandDiagram n n := ⟨fun i => i⟩

/-- Composition: the input ends of `E` are joined to the output ends of `D`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
def comp (D : StrandDiagram n m) (E : StrandDiagram m k) : StrandDiagram n k :=
  ⟨fun i => E.target (D.target i)⟩

/-- The strands leaving dots `i` and `j` cross: `i` lies above `j` but ends strictly below it
(strands merging into one dot do not cross).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
def Crosses (D : StrandDiagram n m) (i j : Fin n) : Prop := i < j ∧ D.target j < D.target i

/-- Rule (ii): no two strands of the diagram cross.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
def IsNonCrossing (D : StrandDiagram n m) : Prop := ∀ i j, ¬ D.Crosses i j

/-- Placing two diagrams side by side, `D` above `E` (the ordinal sum on arrows).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
def juxtapose (D : StrandDiagram n m) (E : StrandDiagram n' m') :
    StrandDiagram (n + n') (m + m') :=
  ⟨Fin.append (fun i => Fin.castAdd m' (D.target i)) (fun j => Fin.natAdd m (E.target j))⟩

end StrandDiagram

/-- An object of the strand calculus: a column of `len` dots (possibly empty).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.8.
Catalogue: qt-con-graphical-description-of. -/
structure StrandCat : Type where
  /-- The number of dots in the column. -/
  len : ℕ

/-- The strand calculus for `Φ`: all strand diagrams (crossings allowed), composed by joining.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.8.
Catalogue: qt-con-graphical-description-of. -/
instance : SmallCategory StrandCat where
  Hom X Y := StrandDiagram X.len Y.len
  id X := StrandDiagram.id X.len
  comp D E := D.comp E
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace StrandCat

/-- The non-crossing strand diagrams, rule (ii), as a class of morphisms.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
def nonCrossing : MorphismProperty StrandCat := fun _ _ D => StrandDiagram.IsNonCrossing D

/-- Identities are non-crossing and joining non-crossing diagrams gives a non-crossing diagram.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
instance : nonCrossing.IsMultiplicative where
  id_mem X := by
    intro i j h
    obtain ⟨h1, h2⟩ := h
    exact absurd h1 (not_lt.2 h2.le)
  comp_mem {X Y Z} D E hD hE := by
    intro i j h
    obtain ⟨hij, h⟩ := h
    rcases lt_trichotomy (D.target i) (D.target j) with h1 | h1 | h1
    · exact hE _ _ (And.intro h1 h)
    · change E.target (D.target j) < E.target (D.target i) at h
      rw [h1] at h
      exact lt_irrefl _ h
    · exact hD i j (And.intro hij h1)

end StrandCat

/-- The strand calculus for `Δ`: columns of dots and non-crossing strand diagrams.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.2.
Catalogue: qt-con-graphical-strand-diagram-calculus-for. -/
abbrev NonCrossingStrandCat := WideSubcategory StrandCat.nonCrossing

namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [HasLimits C]

/-- An n-fold simplicial object is an n-uple category internal to `C` (nerve model) if in each of
its `n` directions, for all values of the other coordinates, every Segal map
`X_m → X_1 ×_{X_0} ⋯ ×_{X_0} X_1` is an isomorphism. For `n = 0` every object qualifies.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §2.1, prose.
Catalogue: qt-def-internal-n-uple-category. -/
def NFoldSimplicialObject.IsInternalNUpleCategory {n : ℕ} (X : NFoldSimplicialObject n C) :
    Prop :=
  ∀ (p : Fin n) (k : Fin n → SimplexCategoryᵒᵖ) (m : ℕ), IsIso (SimplicialObject.segalMap
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ X) m)

end

/-- The category of n-uple categories internal to `C`, a full subcategory of n-fold simplicial
objects (for `C = SSet`, Calaque–Scheimbauer's model of (∞, n)-uple categories).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §2.1, prose.
Catalogue: qt-def-internal-n-uple-category. -/
abbrev InternalNUpleCategory (n : ℕ) (C : Type u) [Category.{v} C] [HasLimits C] :=
  ObjectProperty.FullSubcategory (NFoldSimplicialObject.IsInternalNUpleCategory (C := C) (n := n))

end CategoryTheory
