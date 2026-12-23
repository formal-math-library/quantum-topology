import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Topology.Order
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul

/-!
# Textbook definitions matched with Mathlib's

For a range of basic notions we check that Mathlib's version says what a textbook would say. The
notions are commutative monoids and rings, divisibility, set operations, permutations,
finite-dimensional vector spaces, bases of neighbourhoods, the walking arrow, and boxes of integer
tuples.
-/

namespace Aliases.AlgebraB

open CategoryTheory CategoryTheory.MonoidalCategory
open Topology Filter

/-- A binary operation and a chosen element come from a commutative monoid structure exactly when
the element is a left unit and the operation is commutative and associative. -/
theorem commMonoid_agreement (X : Type*) (op : X → X → X) (e : X) :
    (∃ S : CommMonoid X, S.toMul = ⟨op⟩ ∧ S.toOne = ⟨e⟩) ↔
      (∀ u, op e u = u) ∧
      (∀ u v, op u v = op v u) ∧
      (∀ u v w, op u (op v w) = op (op u v) w) := by
  constructor
  · rintro ⟨S, hop, he⟩
    let _ := S
    have to_mul : ∀ u v, op u v = u * v := fun u v =>
      (congrArg (fun m : Mul X => m.mul u v) hop).symm
    have to_one : e = 1 := (congrArg (fun o : One X => o.one) he).symm
    refine ⟨fun u => ?_, fun u v => ?_, fun u v w => ?_⟩
    · rw [to_mul, to_one, one_mul]
    · rw [to_mul, to_mul]
      exact mul_comm u v
    · simp only [to_mul, mul_assoc]
  · rintro ⟨hunit, hcomm, hassoc⟩
    have hunit' : ∀ u, op u e = u := fun u => (hcomm u e).trans (hunit u)
    exact ⟨{ mul := op, one := e
             mul_assoc := fun u v w => (hassoc u v w).symm
             one_mul := hunit
             mul_one := hunit'
             mul_comm := hcomm }, rfl, rfl⟩

/-- Addition makes the natural numbers a commutative monoid. The self-maps of a set with two
elements form a monoid under composition, but not a commutative one. -/
theorem commMonoid_value :
    (∃ S : CommMonoid ℕ,
        S.toMul = ⟨(· + ·)⟩ ∧ S.toOne = ⟨0⟩) ∧
      (∃ S : Monoid (Bool → Bool),
        S.toMul = ⟨fun u v => u ∘ v⟩ ∧ S.toOne = ⟨id⟩) ∧
      ¬ (∃ S : CommMonoid (Bool → Bool), S.toMul = ⟨fun u v => u ∘ v⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [commMonoid_agreement]
    exact ⟨Nat.zero_add, Nat.add_comm, fun u v w => (Nat.add_assoc u v w).symm⟩
  · exact ⟨{ mul := fun u v => u ∘ v, one := id
             one_mul := fun _ => rfl
             mul_one := fun _ => rfl
             mul_assoc := fun _ _ _ => rfl }, rfl, rfl⟩
  · rintro ⟨S, hS⟩
    obtain ⟨-, hcomm, -⟩ := (commMonoid_agreement _ (fun u v : Bool → Bool => u ∘ v) S.one).1
      ⟨S, hS, rfl⟩
    have clash := congrFun (hcomm (fun _ => false) not) false
    exact Bool.noConfusion clash

/-- On a given abelian group, a multiplication and a one come from a commutative ring structure
exactly when associativity, distributivity, the unit laws and commutativity hold. -/
theorem commRing_agreement (K : Type*) [G : AddCommGroup K] (op : K → K → K) (e : K) :
    (∃ S : CommRing K,
        S.toAddCommGroup = G ∧ S.toMul = ⟨op⟩ ∧ S.toOne = ⟨e⟩) ↔
      (∀ u v w, op u (op v w) = op (op u v) w) ∧
      (∀ u v w, op u (v + w) = op u v + op u w ∧
        op (v + w) u = op v u + op w u) ∧
      (∀ u, op e u = u ∧ op u e = u) ∧
      (∀ u v, op u v = op v u) := by
  constructor
  · rintro ⟨S, rfl, hop, he⟩
    let _ := S
    have to_mul : ∀ u v, op u v = u * v := fun u v =>
      (congrArg (fun m : Mul K => m.mul u v) hop).symm
    have to_one : e = 1 := (congrArg (fun o : One K => o.one) he).symm
    refine ⟨fun u v w => ?_, fun u v w => ⟨?_, ?_⟩, fun u => ⟨?_, ?_⟩, fun u v => ?_⟩ <;>
      simp only [to_mul, to_one] <;> ring
  · rintro ⟨hassoc, hdistrib, hunit, hcomm⟩
    have kill : ∀ u, op 0 u = 0 := fun u => by
      have doubled := (hdistrib u 0 0).2
      rw [add_zero] at doubled
      exact add_eq_left.1 doubled.symm
    exact ⟨{ G with
      mul := op, one := e
      mul_assoc := fun u v w => (hassoc u v w).symm
      mul_comm := hcomm
      one_mul := fun u => (hunit u).1
      mul_one := fun u => (hunit u).2
      zero_mul := kill
      mul_zero := fun u => (hcomm u 0).trans (kill u)
      left_distrib := fun u v w => (hdistrib u v w).1
      right_distrib := fun u v w => (hdistrib w u v).2 }, rfl, rfl, rfl⟩

/-- The integers are a commutative ring. Two-by-two rational matrices fail commutativity, and the
product `2ab` on the integers has no unit. -/
theorem commRing_value :
    (∃ S : CommRing ℤ,
        S.toAddCommGroup = Int.instAddCommGroup ∧ S.toMul = ⟨(· * ·)⟩ ∧ S.toOne = ⟨1⟩) ∧
      (¬ ∃ S : CommRing (Matrix (Fin 2) (Fin 2) ℚ), S.toAddCommGroup = Matrix.addCommGroup ∧
        S.toMul = (inferInstance : Mul (Matrix (Fin 2) (Fin 2) ℚ))) ∧
      ¬ ∃ S : CommRing ℤ,
        S.toAddCommGroup = Int.instAddCommGroup ∧ S.toMul = ⟨fun u v => 2 * u * v⟩ := by
  refine ⟨?_, fun ⟨S, hG, hop⟩ => ?_, fun ⟨S, hG, hop⟩ => ?_⟩
  · exact ⟨inferInstance, rfl, rfl, rfl⟩
  · have laws := (commRing_agreement (Matrix (Fin 2) (Fin 2) ℚ) (· * ·) S.one).1
      ⟨S, hG, hop, rfl⟩
    have swapped := laws.2.2.2 !![1, 0; 0, 0] !![0, 1; 0, 0]
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun₂ swapped 0 1
  · have laws := (commRing_agreement ℤ (fun u v => 2 * u * v) S.one).1
      ⟨S, hG, hop, rfl⟩
    have parity := (laws.2.2.1 1).2
    omega

/-- In a commutative ring, `a` divides `b` when `b` is a multiple of `a`. Everything divides zero,
and one divides everything. -/
theorem dvd_agreement (K : Type*) [CommRing K] :
    (∀ u v : K, u ∣ v ↔ ∃ w, u * w = v) ∧
      (∀ u : K, u ∣ 0) ∧ (∀ u : K, 1 ∣ u) := by
  refine ⟨fun u v => ⟨?_, ?_⟩, dvd_zero, one_dvd⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact dvd_mul_right u w

/-- Some instances of divisibility, and of its failure, in the integers. -/
theorem dvd_value :
    ((2 : ℤ) ∣ 6) ∧ (¬ (2 : ℤ) ∣ 5) ∧
      ((-3 : ℤ) ∣ 15) ∧ ((0 : ℤ) ∣ 0) ∧ (¬ (0 : ℤ) ∣ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The usual set-theoretic symbols, each unfolded in terms of membership. -/
theorem set_notation_agreement {S T : Type*} (U V : Set S) (a : S) (q : S → Prop)
    (g : S → T) (b : T) :
    a ∉ (∅ : Set S) ∧
      (U ⊆ V ↔ ∀ c, c ∈ U → c ∈ V) ∧
      (U ⊂ V ↔ U ⊆ V ∧ U ≠ V) ∧
      (a ∈ U ∪ V ↔ a ∈ U ∨ a ∈ V) ∧
      (a ∈ U ∩ V ↔ a ∈ U ∧ a ∈ V) ∧
      (a ∈ U \ V ↔ a ∈ U ∧ a ∉ V) ∧
      (a ∈ {c | q c} ↔ q a) ∧
      (b ∈ g '' U ↔ ∃ c ∈ U, g c = b) := by
  simp [Set.subset_def, Set.ssubset_iff_subset_ne]

/-- For the integers from `-2` to `2`: the set of their squares, the even ones among them, and
their number. -/
theorem set_notation_value :
    (fun k : ℤ => k ^ 2) '' (({-2, -1, 0, 1, 2} : Finset ℤ) : Set ℤ) = {0, 1, 4} ∧
      {k ∈ (({-2, -1, 0, 1, 2} : Finset ℤ) : Set ℤ) | Even k} = {-2, 0, 2} ∧
      (({-2, -1, 0, 1, 2} : Finset ℤ) : Set ℤ).ncard = 5 ∧
      ({-2, -1, 0, 1, 2} : Finset ℤ).card = 5 := by
  have five : ({-2, -1, 0, 1, 2} : Finset ℤ).card = 5 := rfl
  refine ⟨?_, ?_, (Set.ncard_coe_finset _).trans five, five⟩
  · ext k
    simp [eq_comm]
    omega
  · ext k
    simp only [Int.even_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.coe_insert, Finset.coe_singleton]
    omega

/-- The elements of the symmetric group are the bijective self-maps; its product is composition
and its unit is the identity map. -/
theorem perm_agreement (d : ℕ) :
    (∀ g : Fin d → Fin d,
        Function.Bijective g ↔ ∃ s : Equiv.Perm (Fin d), ⇑s = g) ∧
      (∀ s t : Equiv.Perm (Fin d), ⇑(s * t) = s ∘ t) ∧
      ⇑(1 : Equiv.Perm (Fin d)) = id := by
  refine ⟨fun g => ⟨fun hg => ?_, ?_⟩, Equiv.Perm.coe_mul, Equiv.Perm.coe_one⟩
  · exact ⟨Equiv.ofBijective g hg, rfl⟩
  · rintro ⟨s, rfl⟩
    exact s.bijective

/-- Symmetric groups on at most three letters: their orders, cyclicity on two letters, and
noncommutativity on three. -/
theorem perm_value :
    (∀ s : Equiv.Perm (Fin 0), s = 1) ∧
      Fintype.card (Equiv.Perm (Fin 1)) = 1 ∧
      Fintype.card (Equiv.Perm (Fin 2)) = 2 ∧
      IsCyclic (Equiv.Perm (Fin 2)) ∧ Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
      (∃ s t : Equiv.Perm (Fin 3), s * t ≠ t * s) := by
  have order : ∀ d, Fintype.card (Equiv.Perm (Fin d)) = d.factorial := fun d =>
    calc Fintype.card (Equiv.Perm (Fin d))
        = (Fintype.card (Fin d)).factorial := by rw [Fintype.card_perm]
      _ = d.factorial := by rw [Fintype.card_fin]
  have two : Nat.card (Equiv.Perm (Fin 2)) = 2 := Nat.card_eq_fintype_card.trans (order 2)
  exact ⟨fun s => Subsingleton.elim s 1, order 1, order 2, isCyclic_of_prime_card (p := 2) two,
    order 3, Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩

/-- Mathlib's category of finitely generated modules over a field has the finite-dimensional
vector spaces as objects and the linear maps as morphisms, and its monoidal structure is the usual
tensor product. -/
theorem fgModuleCat_agreement (k : Type) [Field k] :
    (∀ P : FGModuleCat k, FiniteDimensional k P) ∧
    (∀ (P : Type) [AddCommGroup P] [Module k P] [FiniteDimensional k P],
      (FGModuleCat.of k P : Type) = P) ∧
    (∀ P Q : FGModuleCat k, Function.Bijective fun u : P ⟶ Q => u.hom.hom) ∧
    (∀ P : FGModuleCat k, (𝟙 P : P ⟶ P).hom.hom = LinearMap.id) ∧
    (∀ (P Q R : FGModuleCat k) (u : P ⟶ Q) (v : Q ⟶ R),
      (u ≫ v).hom.hom = v.hom.hom ∘ₗ u.hom.hom) ∧
    ((𝟙_ (FGModuleCat k) : Type) = k) ∧
    (∀ P Q : FGModuleCat k, ((P ⊗ Q : FGModuleCat k) : Type) = TensorProduct k P Q) ∧
    (∀ (P P' Q Q' : FGModuleCat k) (u : P ⟶ Q) (v : P' ⟶ Q'),
      (u ⊗ₘ v).hom.hom = TensorProduct.map u.hom.hom v.hom.hom) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  on_goal 2 =>
    intro P Q
    refine ⟨fun u v same => ?_, fun l => ?_⟩
    · exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext same)
    · exact ⟨ObjectProperty.homMk (ModuleCat.ofHom l), rfl⟩
  all_goals (intros; rfl)

/-- A collection of sets is a basis of the neighbourhood filter at a point exactly when its members
are neighbourhoods and every neighbourhood includes one of them. -/
theorem nhds_hasBasis_agreement {T : Type*} [TopologicalSpace T] (a : T) (B : Set (Set T)) :
    (𝓝 a).HasBasis (· ∈ B) id ↔
      (∀ N ∈ B, N ∈ 𝓝 a) ∧ (∀ s ∈ 𝓝 a, ∃ N ∈ B, N ⊆ s) := by
  constructor
  · intro basis
    exact ⟨fun N hN => basis.mem_of_mem hN, fun s hs => basis.mem_iff.1 hs⟩
  · rintro ⟨nbhd, refined⟩
    refine ⟨fun s => ⟨refined s, ?_⟩⟩
    rintro ⟨N, hN, hNs⟩
    exact mem_of_superset (nbhd N hN) hNs

/-- The open sets through a point are neighbourhoods of it, and every neighbourhood includes one
of them. -/
theorem nhds_basis_opens_agreement {T : Type*} [TopologicalSpace T] (a : T) :
    (∀ N ∈ {N : Set T | a ∈ N ∧ IsOpen N}, N ∈ 𝓝 a) ∧
      (∀ s ∈ 𝓝 a, ∃ N ∈ {N : Set T | a ∈ N ∧ IsOpen N}, N ⊆ s) := by
  constructor
  · intro N hN
    exact hN.2.mem_nhds hN.1
  · intro s hs
    obtain ⟨N, hNs, hN, ha⟩ := mem_nhds_iff.1 hs
    exact ⟨N, ⟨ha, hN⟩, hNs⟩

/-- If the prescribed basic sets contain their points and are neighbourhoods of all nearby points,
then they remain neighbourhood bases in the topology they generate. -/
theorem mkOfNhds_hasBasis {T : Type*} {F : T → Filter T} {J : T → Sort*}
    {q : ∀ b, J b → Prop} {N : ∀ b, J b → Set T}
    (basis : ∀ b, (F b).HasBasis (q b) (N b))
    (centred : ∀ b j, q b j → b ∈ N b j)
    (nearby : ∀ b j, q b j → ∀ᶠ c in F b, N b j ∈ F c)
    (b : T) : (@nhds T (.mkOfNhds F) b).HasBasis (q b) (N b) := by
  rw [TopologicalSpace.nhds_mkOfNhds_of_hasBasis basis centred nearby b]
  exact basis b

/-- Viewed as a category, the chain `0 < 1` has two objects, at most one morphism between any two,
and a single arrow besides the identities, from `0` to `1`. -/
theorem fin_two_walking_arrow_agreement : Nat.card (Fin 2) = 2 ∧
    (∀ (i j : Fin 2) (u v : i ⟶ j), u = v) ∧
    (∀ i j : Fin 2, Nonempty (i ⟶ j) ↔ i = j ∨ (i = 0 ∧ j = 1)) := by
  have chain : ∀ a b : Fin 2, a ≤ b ↔ a = b ∨ (a = 0 ∧ b = 1) := by decide
  refine ⟨Nat.card_fin 2, fun _ _ u v => Subsingleton.elim u v, fun i j => ?_⟩
  refine Iff.trans ⟨?_, fun hij => ⟨homOfLE hij⟩⟩ (chain i j)
  rintro ⟨u⟩
  exact leOfHom u

/-- An integer tuple lies between two constant tuples when each of its entries lies between the
two constants. -/
theorem multiInteger_between_agreement (d : ℕ) (v : Fin d → ℤ) (c : ℤ) :
    (@LE.le (Fin d → ℤ) Pi.hasLe (fun _ => 1) v ∧
      @LE.le (Fin d → ℤ) Pi.hasLe v (fun _ => c)) ↔
      ∀ j, 1 ≤ v j ∧ v j ≤ c :=
  ⟨fun box j => ⟨box.1 j, box.2 j⟩, fun box => ⟨fun j => (box j).1, fun j => (box j).2⟩⟩

/-- The pair `(1, 3)` lies in the box with entries from `1` to `3`, while `(2, 0)` does not. -/
theorem multiInteger_between_value : ((fun _ => 1) ≤ (![1, 3] : Fin 2 → ℤ) ∧
      (![1, 3] : Fin 2 → ℤ) ≤ fun _ => 3) ∧
    ¬ ((fun _ => 1) ≤ (![2, 0] : Fin 2 → ℤ) ∧
      (![2, 0] : Fin 2 → ℤ) ≤ fun _ => 3) := by
  constructor <;> (simp only [multiInteger_between_agreement]; decide)

end Aliases.AlgebraB
