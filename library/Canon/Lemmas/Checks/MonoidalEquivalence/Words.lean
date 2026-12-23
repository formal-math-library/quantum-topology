/-
Monoidal equivalences of compact quantum groups by their irreducible corepresentations.
-/
import Canon.Lemmas.QuantumGroup.CompactMatrix.Transfer
import Mathlib.Algebra.Free

/-!
# Monoidal equivalence by intertwiner spaces of words

Choose a representative of each class of irreducible unitary corepresentations, the trivial one for
the trivial class.  A monoidal equivalence of two compact quantum groups may be given by a bijection
of the classes and linear isomorphisms between the spaces of intertwiners of tensor products
`x₁ ⊗ ⋯ ⊗ xᵣ → y₁ ⊗ ⋯ ⊗ yₖ` of irreducible corepresentations, which respect identities, composites,
adjoints and tensor products.

A tensor product of representatives is given by a word, an element of the free semigroup on the
classes.  Tensor products of Hilbert spaces are read as strictly associative and unital: the
identifications are the morphisms whose matrix is an identity matrix, `UnitaryCorep.IsCastHom`.

## Main definitions

* `Checks.MonoidalEquivalence.word X w`: the tensor product of the members of a word.
* `Checks.MonoidalEquivalence.tensorWord`: the tensor product of intertwiners between words.
* `Checks.MonoidalEquivalence.IsRepresentatives X ε`: a choice of representatives.
* `Checks.MonoidalEquivalence.IntertwinerEquiv X Y ε ε'`: a monoidal equivalence by intertwiner
  spaces.
-/

open CategoryTheory MonoidalCategory UnitaryCorep TensorCat.DaggerCategory

noncomputable section

universe u v w

namespace Checks.MonoidalEquivalence

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}
  {I : Type v} {J : Type w}

section Words

variable (X : I → UnitaryCorep G)

/-- The tensor product of a member of the family and of the members with index in a list. -/
def listProd : I → List I → UnitaryCorep G
  | x, [] => X x
  | x, y :: l => X x ⊗ listProd y l

/-- The tensor product `x₁ ⊗ ⋯ ⊗ xᵣ` of a word, for `r ≥ 1`. -/
def word (w : FreeSemigroup I) : UnitaryCorep G :=
  listProd X w.head w.tail

/-- The identification of the tensor product of two lists with that of the joined list. -/
def listJoin : ∀ (x : I) (l : List I) (y : I) (l' : List I),
    listProd X x l ⊗ listProd X y l' ≅ listProd X x (l ++ y :: l')
  | _, [], _, _ => Iso.refl _
  | x, z :: l, y, l' => α_ _ _ _ ≪≫ whiskerLeftIso (X x) (listJoin z l y l')

/-- The identification of the tensor product of two words with that of the joined word. -/
def join (v w : FreeSemigroup I) : word X v ⊗ word X w ≅ word X (v * w) :=
  listJoin X v.head v.tail w.head w.tail

variable {X}

/-- The tensor product of intertwiners between words, as an intertwiner between the joined
words. -/
def tensorWord {v w v' w' : FreeSemigroup I} (S : word X v ⟶ word X w) (T : word X v' ⟶ word X w') :
    word X (v * v') ⟶ word X (w * w') :=
  (join X v v').inv ≫ (S ⊗ₘ T) ≫ (join X w w').hom

end Words

/-- The family `X` consists of representatives of the classes of irreducible unitary
corepresentations, one for each class, with the trivial corepresentation at `ε`. -/
structure IsRepresentatives (X : I → UnitaryCorep G) (ε : I) : Prop where
  /-- The members are irreducible. -/
  isIrreducible : ∀ x, (X x).IsIrreducible
  /-- Different members are not isomorphic. -/
  eq_of_iso : ∀ {x y}, Nonempty (X x ≅ X y) → x = y
  /-- Every irreducible corepresentation is isomorphic to a member. -/
  exists_iso : ∀ V : UnitaryCorep G, V.IsIrreducible → ∃ x, Nonempty (V ≅ X x)
  /-- The representative of the trivial class is the trivial corepresentation. -/
  unit_eq : X ε = 𝟙_ (UnitaryCorep G)

/-- A **monoidal equivalence by intertwiner spaces**: a bijection of the classes of irreducible
corepresentations which fixes the trivial class, with linear isomorphisms between the spaces of
intertwiners of words which respect the identity, as an intertwiner from `x` to `x`, to `x ⊗ ε` and
to `ε ⊗ x`, and tensor products, adjoints and composites. -/
structure IntertwinerEquiv (X : I → UnitaryCorep G) (Y : J → UnitaryCorep H) (ε : I) (ε' : J) where
  /-- The bijection of the classes. -/
  toEquiv : I ≃ J
  /-- The trivial class goes to the trivial class. -/
  map_unit : toEquiv ε = ε'
  /-- The linear isomorphisms of the spaces of intertwiners. -/
  map (v w : FreeSemigroup I) :
    (word X v ⟶ word X w) ≃ₗ[ℂ] (word (fun x => Y (toEquiv x)) v ⟶ word (fun x => Y (toEquiv x)) w)
  /-- The identity goes to the identity. -/
  map_one : ∀ x, map (.of x) (.of x) (𝟙 _) = 𝟙 _
  /-- The identity, as an intertwiner from `x` to `x ⊗ ε`, goes to the identity. -/
  map_one_right : ∀ x (f : word X (.of x) ⟶ word X (.of x * .of ε)), IsCastHom f →
    IsCastHom (map _ _ f)
  /-- The identity, as an intertwiner from `x` to `ε ⊗ x`, goes to the identity. -/
  map_one_left : ∀ x (f : word X (.of x) ⟶ word X (.of ε * .of x)), IsCastHom f →
    IsCastHom (map _ _ f)
  /-- Tensor products go to tensor products. -/
  map_tensor : ∀ {v w v' w'} (S : word X v ⟶ word X w) (T : word X v' ⟶ word X w'),
    map _ _ (tensorWord S T) = tensorWord (map _ _ S) (map _ _ T)
  /-- Adjoints go to adjoints. -/
  map_dagger : ∀ {v w} (S : word X v ⟶ word X w), map _ _ (dagger S) = dagger (map _ _ S)
  /-- Composites go to composites. -/
  map_comp : ∀ {u v w} (S : word X u ⟶ word X v) (T : word X v ⟶ word X w),
    map _ _ (S ≫ T) = map _ _ S ≫ map _ _ T

end Checks.MonoidalEquivalence
