import Canon.InfinityCat.NDelta
import Canon.InfinityCat.DeltaMonoidal
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the category `Δⁿ` and the nerve of its opposite

The objects of the category `DeltaCat n` are the families of `n` objects of the simplex
category and its morphisms are the families of morphisms, composed componentwise; it is
equivalent to the `n`-fold product of the simplex category, it has a terminal object, the family
`([0], …, [0])`, and for `n > 0` no initial object, two different morphisms with the same source
and target and a morphism that is not invertible; `DeltaCat 0` has one object and one morphism,
and in `DeltaCat 2` there are six morphisms from `([0], [0])` to `([1], [2])`.  In general the
morphisms from `([0], …, [0])` to a multisimplex are the vertices of the grid that it indexes:
there are `25` of them for `([4], [4])`.

`DeltaCat 1` is the simplex category, with its three morphisms from `[1]` to `[1]`,
`DeltaCat (m + n)` is the product of `DeltaCat m` and `DeltaCat n`, and `DeltaCat n` is the
multisimplex category `CategoryTheory.Multisimplex n` with its objects lifted.  As in the
simplex category, isomorphic objects of `DeltaCat n` are equal and the only automorphism of an
object is the identity.

The vertices of `NDelta n` are the families of objects of the simplex category, and its edges
from `I` to `J` are the morphisms from `J` to `I` of `Δⁿ`: there are two edges from `[1]` to
`[0]` and one from `[0]` to `[1]`.  The family `([0], …, [0])` is an initial vertex, and for
`n > 0` there is no terminal vertex, as there would be in the nerve of `Δⁿ` itself.  `NDelta n`
is a quasicategory, in the lowest universe it is the nerve of the opposite of the `n`-fold
product of the simplex category, and `NDelta 0` is a point.
-/

namespace InfinityCat

namespace NDeltaSanity

universe u

open CategoryTheory SSet Simplicial Opposite

variable {n : ℕ}

/-! ### The category `Δⁿ` -/

/-- Every object of `Δⁿ` is a family of `n` objects of the simplex category. -/
theorem exists_eq_of (X : DeltaCat.{u} n) :
    ∃ I : Fin n → SimplexCategory, X = (DeltaN.of I : DeltaCat.{u} n) :=
  ⟨DeltaN.shape X, rfl⟩

/-- Distinct families of objects of the simplex category are distinct objects of `Δⁿ`. -/
theorem of_injective :
    Function.Injective fun I : Fin n → SimplexCategory => (DeltaN.of I : DeltaCat.{u} n) :=
  fun _ _ h => ULift.up_injective h

/-- The morphisms of `Δⁿ` from `I` to `J` are the families of morphisms `I k ⟶ J k` of the
simplex category. -/
def homEquiv (I J : Fin n → SimplexCategory) :
    ((DeltaN.of I : DeltaCat.{u} n) ⟶ (DeltaN.of J : DeltaCat.{u} n)) ≃ (∀ k, I k ⟶ J k) :=
  Equiv.refl _

/-- The identity of an object of `Δⁿ` is the family of identities. -/
theorem homEquiv_id (I : Fin n → SimplexCategory) (k : Fin n) :
    homEquiv.{u} I I (𝟙 (DeltaN.of I : DeltaCat.{u} n)) k = 𝟙 (I k) :=
  rfl

/-- Morphisms of `Δⁿ` are composed componentwise. -/
theorem homEquiv_comp {I J K : Fin n → SimplexCategory}
    (f : (DeltaN.of I : DeltaCat.{u} n) ⟶ (DeltaN.of J : DeltaCat.{u} n))
    (g : (DeltaN.of J : DeltaCat.{u} n) ⟶ (DeltaN.of K : DeltaCat.{u} n)) (k : Fin n) :
    homEquiv I K (f ≫ g) k = homEquiv I J f k ≫ homEquiv J K g k :=
  rfl

/-- `Δⁿ` is equivalent to the `n`-fold product of the simplex category: lifting the objects to
a universe does not change the category up to equivalence. -/
theorem nonempty_equivalence_deltaCat (n : ℕ) :
    Nonempty ((Fin n → SimplexCategory) ≌ DeltaCat.{u} n) :=
  ⟨ULift.equivalence⟩

/-- The family `([0], …, [0])` is a terminal object of `Δⁿ`: every object has exactly one
morphism to it. -/
theorem exists_isTerminal (n : ℕ) : ∃ X : DeltaCat.{u} n, Nonempty (Limits.IsTerminal X) := by
  refine ⟨(DeltaN.of fun _ => ⦋0⦌ : DeltaCat.{u} n), ⟨Limits.IsTerminal.ofUniqueHom
    (fun Y => (homEquiv _ _).symm fun k => SimplexCategory.const (DeltaN.shape Y k) ⦋0⦌ 0)
    fun Y f => ?_⟩⟩
  funext k
  ext i : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- For `n > 0` the category `Δⁿ` has no initial object: every object has two different
morphisms to `([1], …, [1])`, given by the two constant maps to `[1]`. -/
theorem not_exists_isInitial (hn : 0 < n) :
    ¬ ∃ X : DeltaCat.{u} n, Nonempty (Limits.IsInitial X) := by
  rintro ⟨X, ⟨hX⟩⟩
  obtain ⟨I, rfl⟩ := exists_eq_of X
  have e := congrArg (homEquiv.{u} I fun _ => ⦋1⦌) (hX.hom_ext
    ((homEquiv.{u} I fun _ => ⦋1⦌).symm fun k => SimplexCategory.const (I k) ⦋1⦌ 0)
    ((homEquiv.{u} I fun _ => ⦋1⦌).symm fun k => SimplexCategory.const (I k) ⦋1⦌ 1))
  have e' := congrArg (fun f : I ⟨0, hn⟩ ⟶ ⦋1⦌ => f.toOrderHom 0) (congrFun e ⟨0, hn⟩)
  exact absurd (show (0 : Fin 2) = 1 from e') (by decide)

/-- `Δ⁰` has a single object, the empty family. -/
theorem subsingleton_deltaCat_zero : Subsingleton (DeltaCat.{u} 0) :=
  ⟨fun _ _ => ULift.ext _ _ (funext fun k => k.elim0)⟩

/-- `Δ⁰` has a single morphism. -/
theorem subsingleton_hom_deltaCat_zero (X Y : DeltaCat.{u} 0) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => funext fun k => k.elim0⟩

/-- The maps from `[0]` to `[k]` of the simplex category are the `k + 1` points of `[k]`. -/
def zeroHomEquiv (k : ℕ) : ((⦋0⦌ : SimplexCategory) ⟶ ⦋k⦌) ≃ Fin (k + 1) where
  toFun f := f.toOrderHom 0
  invFun i := SimplexCategory.const ⦋0⦌ ⦋k⦌ i
  left_inv f := (SimplexCategory.eq_const_of_zero f).symm
  right_inv _ := rfl

/-- A value of the morphism sets of `Δ²`: from `([0], [0])` to `([1], [2])` there are `2 · 3 = 6`
morphisms, the pairs of a point of `[1]` and a point of `[2]`. -/
theorem card_hom_deltaCat_two :
    ∃ X Y : DeltaCat.{u} 2, X = DeltaN.of ![⦋0⦌, ⦋0⦌] ∧ Y = DeltaN.of ![⦋1⦌, ⦋2⦌] ∧
      Nat.card (X ⟶ Y) = 6 := by
  refine ⟨DeltaN.of ![⦋0⦌, ⦋0⦌], DeltaN.of ![⦋1⦌, ⦋2⦌], rfl, rfl, ?_⟩
  have e : ((DeltaN.of ![⦋0⦌, ⦋0⦌] : DeltaCat.{u} 2) ⟶ (DeltaN.of ![⦋1⦌, ⦋2⦌] : DeltaCat.{u} 2))
      ≃ Fin 2 × Fin 3 :=
    (homEquiv.{u} _ _).trans
      { toFun := fun f => (zeroHomEquiv 1 (f 0), zeroHomEquiv 2 (f 1))
        invFun := fun p => Fin.cons ((zeroHomEquiv 1).symm p.1)
          (Fin.cons ((zeroHomEquiv 2).symm p.2) fun k => k.elim0)
        left_inv := fun f => by
          funext k
          fin_cases k
          · exact (zeroHomEquiv 1).symm_apply_apply (f 0)
          · exact (zeroHomEquiv 2).symm_apply_apply (f 1)
        right_inv := fun p => by
          refine Prod.ext ?_ ?_
          · exact (zeroHomEquiv 1).apply_symm_apply p.1
          · exact (zeroHomEquiv 2).apply_symm_apply p.2 }
  exact (Nat.card_congr e).trans (by simp)

/-- The maps from `[0]` to an object `X` of the simplex category are the points of `X`. -/
def zeroHomEquivOf (X : SimplexCategory) : ((⦋0⦌ : SimplexCategory) ⟶ X) ≃ Fin (X.len + 1) where
  toFun f := f.toOrderHom 0
  invFun i := SimplexCategory.const ⦋0⦌ X i
  left_inv f := (SimplexCategory.eq_const_of_zero f).symm
  right_inv _ := rfl

/-- The morphisms of `Δⁿ` from the multisimplex `([0], …, [0])` to `I = ([i₁], …, [iₙ])` are
the vertices of the grid that `I` indexes, the families of a point of each `[iₖ]`: there are
`(i₁ + 1) ⋯ (iₙ + 1)` of them. -/
theorem card_hom_zero (I : Fin n → SimplexCategory) :
    Nat.card ((DeltaN.of fun _ => ⦋0⦌ : DeltaCat.{u} n) ⟶ (DeltaN.of I : DeltaCat.{u} n)) =
      ∏ k, ((I k).len + 1) := by
  have e : ((DeltaN.of fun _ => ⦋0⦌ : DeltaCat.{u} n) ⟶ (DeltaN.of I : DeltaCat.{u} n)) ≃
      (∀ k, Fin ((I k).len + 1)) :=
    (homEquiv.{u} _ _).trans (Equiv.piCongrRight fun k => zeroHomEquivOf (I k))
  exact (Nat.card_congr e).trans (by simp)

/-- The multisimplex `([4], [4])` of `Δ²` indexes a grid of four composable morphisms in each of
the two directions, which has five by five vertices: there are `25` morphisms to it from the
multisimplex `([0], [0])`. -/
theorem card_hom_zero_four_four :
    Nat.card ((DeltaN.of fun _ => ⦋0⦌ : DeltaCat.{u} 2) ⟶
      (DeltaN.of fun _ => ⦋4⦌ : DeltaCat.{u} 2)) = 25 :=
  (card_hom_zero fun _ => ⦋4⦌).trans (by simp)

/-- For `n > 0` the category `Δⁿ` is not a preorder: it has two different morphisms with the same
source and target, the two families of constant maps from `[0]` to `[1]`. -/
theorem exists_hom_ne_deltaCat (hn : 0 < n) : ∃ (X Y : DeltaCat.{u} n) (f g : X ⟶ Y), f ≠ g := by
  refine ⟨DeltaN.of fun _ => ⦋0⦌, DeltaN.of fun _ => ⦋1⦌,
    (homEquiv.{u} _ _).symm fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0,
    (homEquiv.{u} _ _).symm fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, fun h => ?_⟩
  have e := congrFun ((homEquiv.{u} _ _).symm.injective h) ⟨0, hn⟩
  have e' := congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => f.toOrderHom 0) e
  exact absurd (show (0 : Fin 2) = 1 from e') (by decide)

/-- For `n > 0` the category `Δⁿ` is not a groupoid: the family of the maps from `[1]` to `[0]`
is not an isomorphism, since every composite through `[0]` is a constant map of `[1]`. -/
theorem exists_not_isIso_deltaCat (hn : 0 < n) :
    ∃ (X Y : DeltaCat.{u} n) (f : X ⟶ Y), ¬ IsIso f := by
  refine ⟨DeltaN.of fun _ => ⦋1⦌, DeltaN.of fun _ => ⦋0⦌,
    (homEquiv.{u} _ _).symm fun _ => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, fun hf => ?_⟩
  have e := congrFun (congrArg (homEquiv.{u} _ _) (@IsIso.hom_inv_id _ _ _ _ _ hf)) ⟨0, hn⟩
  have e0 := congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => φ.toOrderHom 0) e
  have e1 := congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => φ.toOrderHom 1) e
  exact absurd (show (0 : Fin 2) = 1 from e0.symm.trans e1) (by decide)

/-- The family `([0], …, [0])` is a terminal object of `Δⁿ`. -/
theorem nonempty_isTerminal_zero (n : ℕ) :
    Nonempty (Limits.IsTerminal (DeltaN.of fun _ => ⦋0⦌ : DeltaCat.{u} n)) := by
  refine ⟨Limits.IsTerminal.ofUniqueHom
    (fun Y => (homEquiv _ _).symm fun k => SimplexCategory.const (DeltaN.shape Y k) ⦋0⦌ 0)
    fun Y f => ?_⟩
  funext k
  ext i : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- The equivalence of `Δⁿ` with the `n`-fold product of the simplex category that forgets
the lift of the objects to a universe. -/
def deltaCatEquivalence (n : ℕ) : DeltaCat.{u} n ≌ (Fin n → SimplexCategory) where
  functor := { obj := DeltaN.shape, map := fun f => f }
  inverse := DeltaN.lift n
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The product of a family of copies of a category indexed by `Fin 1` is that category. -/
def piFinOneEquivalence (C : Type*) [Category C] : (Fin 1 → C) ≌ C :=
  CategoryTheory.Equivalence.mk (Pi.eval (fun _ : Fin 1 => C) 0) (Functor.pi' fun _ => 𝟭 C)
    (NatIso.ofComponents
      (fun X => Pi.isoMk fun i => eqToIso (congrArg X (Subsingleton.elim i 0)))
      (fun {X Y} f => by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun X => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- `Δ¹` is the simplex category: the equivalence sends a family of one object to that
object. -/
theorem exists_equivalence_deltaCat_one :
    ∃ e : DeltaCat.{u} 1 ≌ SimplexCategory,
      ∀ I : Fin 1 → SimplexCategory, e.functor.obj (DeltaN.of I) = I 0 :=
  ⟨(deltaCatEquivalence 1).trans (piFinOneEquivalence SimplexCategory), fun _ => rfl⟩

/-- The product of a family of copies of a category indexed by a sum of two types is the
product of the products over the two types. -/
def piSumEquivalence (I J : Type) (C : Type*) [Category C] : (I ⊕ J → C) ≌ (I → C) × (J → C) :=
  CategoryTheory.Equivalence.mk
    { obj := fun X => (fun i => X (Sum.inl i), fun j => X (Sum.inr j))
      map := fun f => (fun i => f (Sum.inl i), fun j => f (Sum.inr j)) }
    { obj := fun X => Sum.elim X.1 X.2
      map := fun {X Y} f s => match s with
        | Sum.inl i => f.1 i
        | Sum.inr j => f.2 j
      map_id := fun X => by
        funext s
        cases s <;> rfl
      map_comp := fun f g => by
        funext s
        cases s <;> rfl }
    (NatIso.ofComponents
      (fun X => Pi.isoMk fun s => match s with
        | Sum.inl i => Iso.refl _
        | Sum.inr j => Iso.refl _)
      (fun {X Y} f => by
        funext s
        cases s
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun X => Iso.refl _)
      (fun {X Y} f => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- `Δ^{m+n}` is the product of `Δ^m` and `Δ^n`: the equivalence splits a family of `m + n`
objects of the simplex category into its first `m` and its last `n` members. -/
theorem exists_equivalence_deltaCat_add (m n : ℕ) :
    ∃ e : DeltaCat.{u} (m + n) ≌ DeltaCat.{u} m × DeltaCat.{u} n,
      ∀ I : Fin (m + n) → SimplexCategory, e.functor.obj (DeltaN.of I) =
        (DeltaN.of fun i => I (Fin.castAdd n i), DeltaN.of fun j => I (Fin.natAdd m j)) :=
  ⟨(deltaCatEquivalence (m + n)).trans
    ((Pi.equivalenceOfEquiv (fun _ => SimplexCategory) finSumFinEquiv).symm.trans
      ((piSumEquivalence (Fin m) (Fin n) SimplexCategory).trans
        ((deltaCatEquivalence m).symm.prod (deltaCatEquivalence n).symm))), fun _ => rfl⟩

/-- `Δⁿ` is the multisimplex category `Δ^{×n}`: the equivalence is the identity on the
underlying families of objects of the simplex category. -/
theorem exists_equivalence_deltaCat_multisimplex (n : ℕ) :
    ∃ e : DeltaCat.{u} n ≌ CategoryTheory.Multisimplex n,
      (∀ X : DeltaCat.{u} n, e.functor.obj X = DeltaN.shape X) ∧
        ∀ m : CategoryTheory.Multisimplex n, e.inverse.obj m = DeltaN.of m :=
  ⟨deltaCatEquivalence n, fun _ => rfl, fun _ => rfl⟩

/-- The order-preserving maps from `[1]` to `[1]` are the pairs `(a, b)` of elements of `[1]`
with `a ≤ b`. -/
def oneHomEquiv : ((⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) ≃ {p : Fin 2 × Fin 2 // p.1 ≤ p.2} where
  toFun f := ⟨(f.toOrderHom 0, f.toOrderHom 1), f.toOrderHom.monotone (by decide)⟩
  invFun p := SimplexCategory.Hom.mk ⟨![p.1.1, p.1.2], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact p.2
    · exact absurd hij (by decide)
    · exact le_rfl⟩
  left_inv f := by
    ext i : 3
    fin_cases i <;> rfl
  right_inv p := rfl

/-- A value of the morphism sets of `Δ¹`: there are three morphisms from `[1]` to `[1]`, the
order-preserving ones among the four maps of a set of two elements to itself. -/
theorem card_hom_deltaCat_one :
    ∃ X : DeltaCat.{u} 1, X = DeltaN.of (fun _ => ⦋1⦌) ∧ Nat.card (X ⟶ X) = 3 := by
  refine ⟨DeltaN.of fun _ => ⦋1⦌, rfl, ?_⟩
  have e : ((DeltaN.of fun _ => ⦋1⦌ : DeltaCat.{u} 1) ⟶ (DeltaN.of fun _ => ⦋1⦌ : DeltaCat.{u} 1))
      ≃ {p : Fin 2 × Fin 2 // p.1 ≤ p.2} :=
    ((homEquiv.{u} _ _).trans (Equiv.funUnique (Fin 1) _)).trans oneHomEquiv
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card]; rfl)

/-- Isomorphic objects of `Δⁿ` are equal: the category `Δⁿ` is skeletal. -/
theorem skeletal_deltaCat (n : ℕ) : Skeletal (DeltaCat.{u} n) := by
  rintro X Y ⟨e⟩
  refine ULift.ext _ _ (funext fun k => SimplexCategory.skeletal ⟨?_⟩)
  exact ⟨e.hom k, e.inv k, congrFun e.hom_inv_id k, congrFun e.inv_hom_id k⟩

/-- An object of `Δⁿ` has no automorphism but the identity, as in the simplex category. -/
theorem iso_eq_refl_deltaCat {n : ℕ} (X : DeltaCat.{u} n) (e : X ≅ X) : e = Iso.refl X := by
  refine Iso.ext (funext fun k => ?_)
  exact congrArg Iso.hom (SimplexCategory.iso_eq_iso_refl
    ⟨e.hom k, e.inv k, congrFun e.hom_inv_id k, congrFun e.inv_hom_id k⟩)

/-- The base `NDelta n` is the nerve of the opposite of the category `Δⁿ`. -/
theorem nerve_deltaCat_op (n : ℕ) : nerve (DeltaCat.{u} n)ᵒᵖ = NDelta.{u} n :=
  rfl

/-! ### The nerve of the opposite of `Δⁿ` -/

/-- Distinct families of objects of the simplex category give distinct vertices of
`NDelta n`. -/
theorem pt_injective : Function.Injective (NDelta.pt.{u} (n := n)) := by
  intro I J h
  have h1 : op (DeltaN.of.{u} I) = op (DeltaN.of J) := nerveEquiv.symm.injective h
  exact ULift.up_injective (Opposite.op_injective h1)

/-- Every vertex of `NDelta n` is given by a family of objects of the simplex category. -/
theorem exists_eq_pt (x : (NDelta.{u} n) _⦋0⦌) : ∃ I : Fin n → SimplexCategory, x = NDelta.pt I :=
  ⟨(nerveEquiv x).unop.shape, (nerveEquiv.symm_apply_apply x).symm⟩

/-- The edges of `NDelta n` from `I` to `J` are the morphisms from `J` to `I` of `Δⁿ`. -/
def edgeEquiv (I J : Fin n → SimplexCategory) :
    SSet.Edge (NDelta.pt.{u} I) (NDelta.pt J) ≃ (DeltaN.of.{u} J ⟶ DeltaN.of I) :=
  nerve.homEquiv.trans (opEquiv (op (DeltaN.of.{u} I)) (op (DeltaN.of J)))

/-- Edges of `NDelta 1` point from the larger object to the smaller one along inert maps: there
are two edges from `[1]` to `[0]`, one for each of the two maps from `[0]` to `[1]`. -/
theorem exists_edge_ne :
    ∃ e e' : SSet.Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) (NDelta.pt fun _ => ⦋0⦌), e ≠ e' := by
  refine ⟨(edgeEquiv _ _).symm fun _ => SimplexCategory.δ (0 : Fin 2),
    (edgeEquiv _ _).symm fun _ => SimplexCategory.δ (1 : Fin 2), fun h => ?_⟩
  have h' := congrFun ((edgeEquiv _ _).symm.injective h) (0 : Fin 1)
  have h'' := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => (f.toOrderHom 0 : ℕ)) h'
  revert h''
  decide

/-- There is only one edge of `NDelta 1` from `[0]` to `[1]`, as there is only one map from
`[1]` to `[0]`. -/
theorem subsingleton_edge :
    Subsingleton (SSet.Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) (NDelta.pt fun _ => ⦋1⦌)) := by
  refine (edgeEquiv _ _).subsingleton_congr.2 ⟨fun f g => ?_⟩
  funext k
  ext i : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- `NDelta n` has an initial vertex, the family `([0], …, [0])`: every vertex receives exactly
one edge from it, since `[0]` is the terminal object of the simplex category and the edges of
`NDelta n` are the morphisms of `Δⁿ` reversed. -/
theorem exists_initial_vertex (n : ℕ) :
    ∃ x : (NDelta.{u} n) _⦋0⦌, ∀ y : (NDelta.{u} n) _⦋0⦌, Nonempty (Unique (SSet.Edge x y)) := by
  refine ⟨NDelta.pt fun _ => ⦋0⦌, fun y => ?_⟩
  obtain ⟨J, rfl⟩ := exists_eq_pt y
  have : Unique (DeltaN.of.{u} J ⟶ DeltaN.of fun _ => ⦋0⦌) :=
    { default := fun k => SimplexCategory.const (J k) ⦋0⦌ 0
      uniq := fun f => funext fun k => by
        ext i : 3
        exact Subsingleton.elim (α := Fin 1) _ _ }
  exact ⟨(edgeEquiv _ _).unique⟩

/-- For `n > 0` the simplicial set `NDelta n` has no terminal vertex: every vertex receives two
different edges from the vertex `([1], …, [1])`, since there are two constant maps to `[1]`. -/
theorem not_exists_terminal_vertex (hn : 0 < n) :
    ¬ ∃ y : (NDelta.{u} n) _⦋0⦌, ∀ x : (NDelta.{u} n) _⦋0⦌,
      Nonempty (Unique (SSet.Edge x y)) := by
  rintro ⟨y, hy⟩
  obtain ⟨J, rfl⟩ := exists_eq_pt y
  obtain ⟨hU⟩ := hy (NDelta.pt fun _ => ⦋1⦌)
  have e : (fun k => SimplexCategory.const (J k) ⦋1⦌ 0 :
      DeltaN.of.{u} J ⟶ DeltaN.of fun _ => ⦋1⦌) = fun k => SimplexCategory.const (J k) ⦋1⦌ 1 :=
    (edgeEquiv (fun _ => ⦋1⦌) J).symm.injective ((hU.uniq _).trans (hU.uniq _).symm)
  have e' := congrArg (fun f : J ⟨0, hn⟩ ⟶ ⦋1⦌ => f.toOrderHom 0) (congrFun e ⟨0, hn⟩)
  exact absurd (show (0 : Fin 2) = 1 from e') (by decide)

/-- The simplicial set `NDelta n` is a quasicategory. -/
theorem quasicategory_ndelta (n : ℕ) : SSet.Quasicategory (NDelta.{u} n) :=
  inferInstanceAs (SSet.Quasicategory (nerve _))

/-- An `m`-simplex of `NDelta n` is a chain of `m` composable morphisms of the opposite of
`Δⁿ`. -/
theorem ndelta_obj (n m : ℕ) : (NDelta.{u} n) _⦋m⦌ = ComposableArrows (DeltaN.{u} n)ᵒᵖ m :=
  rfl

/-- The functor from the opposite of `Δⁿ` to the opposite of the `n`-fold product of the simplex
category that forgets the lift of the objects to a universe. -/
def downFunctor (n : ℕ) : (DeltaN.{u} n)ᵒᵖ ⥤ (Fin n → SimplexCategory)ᵒᵖ where
  obj X := op X.unop.shape
  map f := Quiver.Hom.op (f.unop :)

/-- In the lowest universe, `NDelta n` is the nerve of the opposite of the `n`-fold product of
the simplex category: forgetting the lift of the objects and lifting them are inverse
isomorphisms of simplicial sets. -/
def ndeltaIsoNerve (n : ℕ) : NDelta.{0} n ≅ nerve (Fin n → SimplexCategory)ᵒᵖ where
  hom := nerveMap (downFunctor n)
  inv := nerveMap (DeltaN.lift.{0} n).op
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The isomorphism with the nerve of the opposite of the `n`-fold product of the simplex
category sends the vertex of a family to that family. -/
theorem ndeltaIsoNerve_hom_pt (I : Fin n → SimplexCategory) :
    (ndeltaIsoNerve n).hom.app _ (NDelta.pt I) = nerveEquiv.symm (op I) :=
  rfl

/-- `NDelta 0` has a single vertex: the empty family. -/
theorem subsingleton_vertex_zero : Subsingleton ((NDelta.{u} 0) _⦋0⦌) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨I, rfl⟩ := exists_eq_pt x
  obtain ⟨J, rfl⟩ := exists_eq_pt y
  exact congrArg NDelta.pt (funext fun k => k.elim0)

/-- `NDelta 0` is a point: `Δ⁰` has one object, the empty family, and one morphism. -/
theorem nonempty_iso_ndelta_zero : Nonempty (NDelta.{u} 0 ≅ Δ[0]) := by
  have hthin : Quiver.IsThin (DeltaN.{u} 0)ᵒᵖ := fun X Y =>
    ⟨fun f g => Quiver.Hom.unop_inj (funext fun k => k.elim0)⟩
  have hZ : ∀ (X : SSet.{u}) (f g : X ⟶ NDelta.{u} 0), f = g := fun X f g =>
    nerve_hom_ext_of_isThin fun k => subsingleton_vertex_zero.elim _ _
  exact ⟨{ hom := stdSimplex.isTerminalObj₀.from _
           inv := SSet.const (NDelta.pt fun k => k.elim0)
           hom_inv_id := hZ _ _ _
           inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩

end NDeltaSanity

end InfinityCat
