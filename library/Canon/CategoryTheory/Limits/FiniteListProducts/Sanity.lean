import Canon.CategoryTheory.Limits.FiniteListProducts
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Logic.Encodable.Pi
import Mathlib.Algebra.Group.End
import Mathlib.Order.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

/-!
# Tests for `CategoryTheory.Limits.HasFiniteListProducts`

* The notion agrees with Mathlib's `HasFiniteProducts`.
* Consequences named in the source: a terminal object (the empty product), and products of two
  objects; conversely a terminal object and products of pairs give all finite products.
* Examples: the category of types, with the function type `∀ i, G i` as the product; a
  semilattice with a greatest element, with the finite infimum as the product.
* Non-examples: the natural numbers in their usual order have products of non-empty lists (the
  minimum) and no terminal object; the two-object discrete category has no terminal object; the
  monoid of self-maps of `ℕ`, as a category with one object, has objects through which every
  finite family of morphisms factors, yet not uniquely, and is without finite products; the
  non-empty subsets of a two-point set have a greatest element and no product of the two
  singletons.
-/

namespace CategoryTheory.Limits

universe v u

open CategoryTheory

section General

variable {C : Type u} [Category.{v} C]

/-- A category with finite products in the sense of lists has them in Mathlib's sense. -/
theorem HasFiniteListProducts.hasFiniteProducts (h : HasFiniteListProducts C) :
    HasFiniteProducts C := by
  refine ⟨fun n => ⟨fun F => ?_⟩⟩
  obtain ⟨P, p, hP⟩ := h n (fun i => F.obj ⟨i⟩)
  have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
    ⟨⟨⟨Fan.mk P p, Fan.IsLimit.mk _ (fun s => (hP s.pt s.proj).exists.choose)
      (fun s i => (hP s.pt s.proj).exists.choose_spec i)
      (fun s m hm => (hP s.pt s.proj).unique hm (hP s.pt s.proj).exists.choose_spec)⟩⟩⟩
  exact hasLimit_of_iso (Discrete.natIsoFunctor (F := F)).symm

/-- A category with finite products in Mathlib's sense has them in the sense of lists: the
product is `∏ᶜ G` with its projections. -/
theorem hasFiniteListProducts_of_hasFiniteProducts [HasFiniteProducts C] :
    HasFiniteListProducts C := by
  intro n G
  refine ⟨∏ᶜ G, Pi.π G, fun H f => ⟨Pi.lift f, fun i => Pi.lift_π f i, fun u hu => ?_⟩⟩
  exact Pi.hom_ext _ _ fun i => by rw [hu i, Pi.lift_π]

/-- The notion agrees with Mathlib's `HasFiniteProducts`. -/
theorem hasFiniteListProducts_iff_hasFiniteProducts :
    HasFiniteListProducts C ↔ HasFiniteProducts C :=
  ⟨fun h => h.hasFiniteProducts, fun _ => hasFiniteListProducts_of_hasFiniteProducts⟩

/-- The empty product: a category with finite products has a terminal object, that is, an object
to which every object has exactly one morphism. -/
theorem HasFiniteListProducts.exists_terminal (h : HasFiniteListProducts C) :
    ∃ T : C, ∀ X : C, ∃! _u : X ⟶ T, True := by
  obtain ⟨T, _, hT⟩ := h 0 Fin.elim0
  refine ⟨T, fun X => ?_⟩
  obtain ⟨u, -, hu⟩ := hT X (fun i => i.elim0)
  exact ⟨u, trivial, fun w _ => hu w (fun i => i.elim0)⟩

/-- Products of two objects: in a category with finite products every two objects `A` and `B`
have an object with two projections through which every pair of morphisms factors uniquely. -/
theorem HasFiniteListProducts.exists_binary (h : HasFiniteListProducts C) (A B : C) :
    ∃ (P : C) (p₁ : P ⟶ A) (p₂ : P ⟶ B), ∀ (H : C) (f : H ⟶ A) (g : H ⟶ B),
      ∃! u : H ⟶ P, u ≫ p₁ = f ∧ u ≫ p₂ = g := by
  obtain ⟨P, p, hP⟩ := h 2 ![A, B]
  refine ⟨P, p 0, p 1, fun H f g => ?_⟩
  let fg : ∀ i : Fin 2, H ⟶ ![A, B] i := Fin.cons f (Fin.cons g fun i => i.elim0)
  obtain ⟨u, hu, huniq⟩ := hP H fg
  refine ⟨u, ⟨hu 0, hu 1⟩, fun w hw => huniq w fun i => ?_⟩
  fin_cases i
  · exact hw.1
  · exact hw.2

/-- A one-object list: the object itself is its own product, so the condition for `n = 1` is
empty. -/
theorem exists_unary (A : C) :
    ∃ (P : C) (p : Fin 1 → (P ⟶ A)), ∀ (H : C) (f : Fin 1 → (H ⟶ A)),
      ∃! u : H ⟶ P, ∀ i, u ≫ p i = f i :=
  ⟨A, fun _ => 𝟙 A, fun H f => ⟨f 0, fun i => by
    rw [Category.comp_id, Subsingleton.elim i 0], fun u hu => by
    rw [← hu 0, Category.comp_id]⟩⟩

/-- A terminal object and products of pairs give all finite products. -/
theorem hasFiniteListProducts_of_terminal_of_binary [HasTerminal C] [HasBinaryProducts C] :
    HasFiniteListProducts C :=
  haveI := hasFiniteProducts_of_has_binary_and_terminal (C := C)
  hasFiniteListProducts_of_hasFiniteProducts

end General

/-! ### Examples -/

/-- The category of types has finite products. -/
theorem hasFiniteListProducts_type : HasFiniteListProducts (Type u) :=
  hasFiniteListProducts_of_hasFiniteProducts

/-- In the category of types the product of `G 0, …, G (n - 1)` is the type of dependent
functions `∀ i, G i`, with the evaluations as projections. -/
theorem type_pi_isProduct (n : ℕ) (G : Fin n → Type u) (H : Type u) (f : ∀ i, H ⟶ G i) :
    ∃! u : H ⟶ (∀ i, G i), ∀ i, u ≫ ↾(fun x : ∀ i, G i => x i) = f i :=
  ⟨↾(fun h i => f i h), fun _ => rfl, fun u hu => by
    ext h i
    exact ConcreteCategory.congr_hom (hu i) h⟩

/-- A semilattice with a greatest element, as a category, has finite products: the product of a
list is its infimum. -/
theorem hasFiniteListProducts_of_semilatticeInf (α : Type u) [SemilatticeInf α] [OrderTop α] :
    HasFiniteListProducts α := by
  intro n G
  refine ⟨Finset.univ.inf G, fun i => homOfLE (Finset.inf_le (Finset.mem_univ i)), fun H f => ?_⟩
  exact ⟨homOfLE (Finset.le_inf fun i _ => leOfHom (f i)), fun i => Subsingleton.elim _ _,
    fun u _ => Subsingleton.elim _ _⟩

/-- The natural numbers in the opposite of their usual order, so that `0` is greatest, have
finite products. -/
theorem hasFiniteListProducts_nat_orderDual : HasFiniteListProducts ℕᵒᵈ :=
  hasFiniteListProducts_of_semilatticeInf ℕᵒᵈ

/-! ### Non-examples -/

/-- The natural numbers in their usual order have no terminal object, hence no finite
products, although every non-empty list has a product, its minimum. -/
theorem not_hasFiniteListProducts_nat : ¬ HasFiniteListProducts ℕ := by
  intro h
  obtain ⟨T, hT⟩ := h.exists_terminal
  obtain ⟨u, -, -⟩ := hT (T + 1)
  exact absurd (leOfHom u) (by simp)

/-- In the natural numbers with their usual order every non-empty list has a product. -/
theorem nat_exists_product_of_pos (n : ℕ) (G : Fin (n + 1) → ℕ) :
    ∃ (P : ℕ) (p : ∀ i, P ⟶ G i), ∀ (H : ℕ) (f : ∀ i, H ⟶ G i),
      ∃! u : H ⟶ P, ∀ i, u ≫ p i = f i := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty G,
    fun i => homOfLE (Finset.inf'_le G (Finset.mem_univ i)), fun H f => ?_⟩
  exact ⟨homOfLE ((Finset.le_inf'_iff _ _).mpr fun i _ => leOfHom (f i)),
    fun i => Subsingleton.elim _ _, fun u _ => Subsingleton.elim _ _⟩

/-- The discrete category on two objects has no terminal object, hence no finite products. -/
theorem not_hasFiniteListProducts_discrete_bool : ¬ HasFiniteListProducts (Discrete Bool) := by
  intro h
  obtain ⟨T, hT⟩ := h.exists_terminal
  obtain ⟨u, -, -⟩ := hT ⟨true⟩
  obtain ⟨w, -, -⟩ := hT ⟨false⟩
  have h1 : true = T.as := Discrete.eq_of_hom u
  have h2 : false = T.as := Discrete.eq_of_hom w
  exact absurd (h1.trans h2.symm) (by decide)

/-- The monoid of self-maps of `ℕ`, as a category with one object, has no finite products: its
object has more than one endomorphism, so it is not terminal. -/
theorem not_hasFiniteListProducts_singleObj_end :
    ¬ HasFiniteListProducts (SingleObj (Function.End ℕ)) := by
  intro h
  obtain ⟨T, hT⟩ := h.exists_terminal
  obtain ⟨u, -, hu⟩ := hT T
  have h1 : (id : Function.End ℕ) = u := hu (id : ℕ → ℕ) trivial
  have h2 : (Nat.succ : Function.End ℕ) = u := hu (Nat.succ : ℕ → ℕ) trivial
  exact absurd (congrFun (h1.trans h2.symm) 0) (by simp)

/-- In that one-object category every finite family of endomorphisms factors through suitable
`p i`, by coding lists of numbers as numbers; what fails for the empty list is uniqueness. -/
theorem singleObj_end_exists_factor (n : ℕ) :
    ∃ p : Fin n → Function.End ℕ, ∀ f : Fin n → Function.End ℕ,
      ∃ u : Function.End ℕ, ∀ i, p i * u = f i := by
  refine ⟨fun i x => ((Encodable.decode (α := Fin n → ℕ) x).getD fun _ => 0) i, fun f => ?_⟩
  refine ⟨fun x => Encodable.encode fun i => f i x, fun i => ?_⟩
  funext x
  change ((Encodable.decode (α := Fin n → ℕ)
    (Encodable.encode fun j => f j x)).getD fun _ => 0) i = f i x
  rw [Encodable.encodek]
  rfl

/-- The non-empty subsets of a two-point set, ordered by inclusion, have a greatest element,
and the two singletons have no product: a category with a terminal object and without finite
products. -/
theorem not_hasFiniteListProducts_nonempty_finset :
    ¬ HasFiniteListProducts {s : Finset Bool // s.Nonempty} := by
  intro h
  obtain ⟨P, p₁, p₂, -⟩ := h.exists_binary ⟨{true}, by simp⟩ ⟨{false}, by simp⟩
  obtain ⟨x, hx⟩ := P.2
  have h1 : x ∈ ({true} : Finset Bool) := leOfHom p₁ hx
  have h2 : x ∈ ({false} : Finset Bool) := leOfHom p₂ hx
  rw [Finset.mem_singleton] at h1 h2
  exact absurd (h1.symm.trans h2) (by decide)

/-- The category of the previous test has a terminal object, the whole two-point set. -/
theorem nonempty_finset_exists_terminal :
    ∃ T : {s : Finset Bool // s.Nonempty}, ∀ X : {s : Finset Bool // s.Nonempty},
      ∃! _u : X ⟶ T, True :=
  ⟨⟨Finset.univ, Finset.univ_nonempty⟩, fun X =>
    ⟨homOfLE (Finset.subset_univ X.1), trivial, fun _ _ => Subsingleton.elim _ _⟩⟩

end CategoryTheory.Limits
