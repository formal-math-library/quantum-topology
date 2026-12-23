/-
Substitution of named arguments in a symmetric monoidal category.
-/
import Canon.Lemmas.CategoryTheory.SymmetricWordMulti
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Duplicate

/-!
# Substitution of named arguments

For elements `u a : Multi X' (X a)`, one for every name `a`, substitution sends a morphism with
named arguments `f : Multi X M` to the element of `Multi X' M` obtained by feeding `u a` into the
argument `a`.  It commutes with products when the square of every `u a` is zero, as it is for
arguments, since a product in which a name occurs twice is zero.

An element has the arguments `S` when it is a morphism from their product; if this morphism is
invertible, every element with the arguments `S` is a postcomposition of it, in one way.

## Main definitions

* `SymmetricWord.Multi.args`: the product of the elements of a word.
* `SymmetricWord.Multi.subst`, `SymmetricWord.Multi.substHom`: substitution.
* `SymmetricWord.Multi.HasArgs`, `SymmetricWord.Multi.IsArgs`.
-/

open CategoryTheory MonoidalCategory MonObj

universe w w' v u

namespace SymmetricWord.Multi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {ν : Type w} [DecidableEq ν] {X : ν → C} {ν' : Type w'} [DecidableEq ν'] {X' : ν' → C}
  (u : ∀ a, Multi X' (X a)) {M N : C}

/-- The product of the elements substituted for the letters of a word. -/
noncomputable def args : ∀ l : List ν, Multi X' (obj X l)
  | [] => point (𝟙 (𝟙_ C))
  | a :: l => tensor (u a) (args l)

omit [DecidableEq ν] in
/-- The products of equal words. -/
theorem map_cast_args {l m : List ν} (h : l = m) : map (cast X h).hom (args u l) = args u m := by
  subst h; simp

/-- The exchange of the first two of three factors. -/
theorem map_leftComm_tensor {A B R : C} (f : Multi X' A) (g : Multi X' B) (h : Multi X' R) :
    map (leftComm A B R).hom (tensor f (tensor g h)) = tensor g (tensor f h) := by
  rw [← tensor_assoc f g h, map_map]
  simp only [leftComm, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.hom_inv_id_assoc]
  rw [← map_map, ← map_tensor, tensor_comm, tensor_assoc]

/-- The product of a word, a letter moved to the front. -/
theorem map_takeOut_args (a : ν) : ∀ (l : List ν) (h : a ∈ l),
    map (takeOut X a l h).hom (args u l) = tensor (u a) (args u (l.erase a))
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
    by_cases hb : b = a
    · subst hb
      rw [takeOut_cons_self, args, ← tensor_map, map_cast_args]
    · rw [takeOut_cons_ne X hb, args, ← map_map, ← map_map, ← tensor_map,
        map_takeOut_args a l (List.mem_of_ne_of_mem (Ne.symm hb) h), map_leftComm_tensor,
        ← tensor_map]
      change tensor _ (map _ (args u (b :: l.erase a))) = _
      rw [map_cast_args]

/-- The product of a rearranged word. -/
theorem map_perm_args : ∀ {m l : List ν} (h : l.Perm m),
    map (perm X h).hom (args u l) = args u m
  | [], l, h => by rw [perm_nil, map_cast_args]
  | a :: m, l, h => by
    rw [perm_cons, ← map_map, map_takeOut_args, ← tensor_map, map_perm_args]
    rfl

omit [DecidableEq ν] in
/-- The product of a concatenation. -/
theorem map_append_args : ∀ l m : List ν,
    map (append X l m).hom (args u (l ++ m)) = tensor (args u l) (args u m)
  | [], m => by
    rw [args, point_tensor, append_nil_left]
    simp [obj]
  | a :: l, m => by
    change map _ (tensor (u a) (args u (l ++ m))) = _
    rw [append_cons, ← map_map, ← tensor_map, map_append_args l m, ← tensor_assoc, map_map]
    simp only [Iso.hom_inv_id, map_id]
    rfl

variable {u} in
/-- The product of a word in which a letter with vanishing square occurs twice. -/
theorem args_eq_zero (hu : ∀ a, tensor (u a) (u a) = 0) {l : List ν} (h : ¬ l.Nodup) :
    args u l = 0 := by
  obtain ⟨a, ha⟩ := List.exists_duplicate_iff_not_nodup.2 h
  have hp : l.Perm (a :: a :: (l.erase a).erase a) := by
    have h₁ := List.perm_cons_erase ha.mem
    refine h₁.trans ((List.perm_cons_erase ?_).cons a)
    have := List.duplicate_iff_two_le_count.1 ha
    exact List.count_pos_iff.1 (by rw [List.count_erase_self]; omega)
  rw [← map_perm_args u hp.symm, args, args, ← tensor_assoc, hu, zero_tensor, map_zero, map_zero]

/-- Substitution of the elements `u` for the arguments. -/
noncomputable def subst : Multi X M → Multi X' M
  | zero => zero
  | mk S f => map f (args u S.toList)

omit [DecidableEq ν] in
/-- Substitution keeps zero. -/
@[simp]
theorem subst_zero : subst u (0 : Multi X M) = 0 := rfl

omit [DecidableEq ν] in
/-- Substitution commutes with postcomposition. -/
theorem subst_map (φ : M ⟶ N) : ∀ f : Multi X M, subst u (map φ f) = map φ (subst u f)
  | zero => rfl
  | mk S f => (map_map f φ (args u S.toList)).symm

variable {u} (hu : ∀ a, Multi.tensor (u a) (u a) = 0)
include hu

/-- Substitution in the element of a word. -/
theorem subst_ofList (l : List ν) (f : obj X l ⟶ M) :
    subst u (ofList l f) = map f (args u l) := by
  by_cases h : l.Nodup
  · rw [ofList, dif_pos h]
    simp only [subst]
    rw [← map_map, map_perm_args]
  · rw [ofList_of_not_nodup h, args_eq_zero hu h, map_zero, subst_zero]

/-- Substitution commutes with products. -/
theorem subst_tensor (f : Multi X M) (g : Multi X N) :
    subst u (tensor f g) = tensor (subst u f) (subst u g) := by
  induction f using Multi.induction with
  | h0 => simp
  | h l hl f =>
    induction g using Multi.induction with
    | h0 => simp
    | h m hm g =>
      rw [ofList_tensor, subst_ofList hu, subst_ofList hu, subst_ofList hu, ← map_map,
        map_append_args, map_tensor_map]

/-- Substitution keeps points. -/
theorem subst_point (m : 𝟙_ C ⟶ M) : subst u (point m : Multi X M) = point m := by
  rw [point, subst_ofList hu, args]
  simp [point, map_ofList, obj]

/-- Substitution in an argument. -/
theorem subst_atom (a : ν) : subst u (atom a) = u a := by
  rw [atom, subst_ofList hu, args, args, tensor_point, map_map]
  simp [obj]

/-- Substitution as a homomorphism of monoids. -/
noncomputable def substHom [MonObj M] : Multi X M →* Multi X' M where
  toFun := subst u
  map_one' := subst_point hu _
  map_mul' f g := by rw [mul_def, mul_def, subst_map, subst_tensor hu]

omit hu

section Args

/-- The element is a morphism from the arguments `S`. -/
def HasArgs (S : Finset ν) (f : Multi X M) : Prop := ∃ g, f = mk S g

/-- The element is an isomorphism from the arguments `S`. -/
def IsArgs (S : Finset ν) (f : Multi X M) : Prop := ∃ g, IsIso g ∧ f = mk S g

omit [DecidableEq ν] [SymmetricCategory C] in
/-- An isomorphism from the arguments is a morphism from them. -/
theorem IsArgs.hasArgs {S : Finset ν} {f : Multi X M} (h : IsArgs S f) : HasArgs S f :=
  h.imp fun _ h => h.2

omit [DecidableEq ν] [SymmetricCategory C] in
/-- Elements with the same arguments are postcompositions of an isomorphism from them. -/
theorem IsArgs.exists_eq_map {S : Finset ν} {f : Multi X M} (h : IsArgs S f) {g : Multi X N}
    (hg : HasArgs S g) : ∃ φ, g = map φ f := by
  obtain ⟨θ, hθ, rfl⟩ := h
  obtain ⟨ψ, rfl⟩ := hg
  exact ⟨inv θ ≫ ψ, by simp [map]⟩

omit [DecidableEq ν] [SymmetricCategory C] in
/-- Postcompositions of an isomorphism from the arguments differ. -/
theorem IsArgs.map_injective {S : Finset ν} {f : Multi X M} (h : IsArgs S f) {φ ψ : M ⟶ N}
    (he : map φ f = map ψ f) : φ = ψ := by
  obtain ⟨θ, hθ, rfl⟩ := h
  injection he with _ he
  exact (cancel_epi θ).1 he

omit [DecidableEq ν] [SymmetricCategory C] in
/-- Postcomposition keeps the arguments. -/
theorem HasArgs.map (φ : M ⟶ N) {S : Finset ν} {f : Multi X M} (h : HasArgs S f) :
    HasArgs S (map φ f) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- The element of a word without repetitions is a rearranged morphism from its letters. -/
theorem exists_ofList_eq_mk {l : List ν} (hl : l.Nodup) {S : Finset ν} (hS : ∀ a, a ∈ l ↔ a ∈ S) :
    ∃ e : obj X S.toList ≅ obj X l, ∀ g : obj X l ⟶ M, ofList l g = mk S (e.hom ≫ g) := by
  obtain rfl : l.toFinset = S := Finset.ext fun a => List.mem_toFinset.trans (hS a)
  exact ⟨perm X (List.toFinset_toList hl), fun g => by rw [ofList, dif_pos hl]⟩

/-- A product has the arguments of both factors. -/
theorem HasArgs.tensor {S T : Finset ν} (hd : Disjoint S T) {f : Multi X M} {g : Multi X N}
    (hf : HasArgs S f) (hg : HasArgs T g) : HasArgs (S ∪ T) (tensor f g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  have hn : (S.toList ++ T.toList).Nodup := List.nodup_append.2 ⟨S.nodup_toList, T.nodup_toList,
    fun x hx y hy e => Finset.disjoint_left.1 hd (by simpa using hx) (by subst e; simpa using hy)⟩
  obtain ⟨e, he⟩ := exists_ofList_eq_mk (X := X) (M := M ⊗ N) hn (S := S ∪ T) (by simp)
  exact ⟨_, he _⟩

/-- A product of isomorphisms from arguments is one from all of them. -/
theorem IsArgs.tensor {S T : Finset ν} (hd : Disjoint S T) {f : Multi X M} {g : Multi X N}
    (hf : IsArgs S f) (hg : IsArgs T g) : IsArgs (S ∪ T) (tensor f g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  have hn : (S.toList ++ T.toList).Nodup := List.nodup_append.2 ⟨S.nodup_toList, T.nodup_toList,
    fun x hx y hy e => Finset.disjoint_left.1 hd (by simpa using hx) (by subst e; simpa using hy)⟩
  obtain ⟨e, he⟩ := exists_ofList_eq_mk (X := X) (M := M ⊗ N) hn (S := S ∪ T) (by simp)
  exact ⟨_, inferInstance, he _⟩

/-- A point has no arguments. -/
theorem isArgs_point (m : 𝟙_ C ⟶ M) [IsIso m] : IsArgs ∅ (point m : Multi X M) := by
  obtain ⟨e, he⟩ := exists_ofList_eq_mk (X := X) (M := M) List.nodup_nil (S := ∅) (by simp)
  exact ⟨e.hom ≫ m, inferInstance, he m⟩

/-- A point has no arguments. -/
theorem hasArgs_point (m : 𝟙_ C ⟶ M) : HasArgs ∅ (point m : Multi X M) := by
  obtain ⟨e, he⟩ := exists_ofList_eq_mk (X := X) (M := M) List.nodup_nil (S := ∅) (by simp)
  exact ⟨_, he m⟩

/-- An argument has itself as its argument. -/
theorem isArgs_atom (a : ν) : IsArgs {a} (atom a : Multi X (X a)) := by
  obtain ⟨e, he⟩ := exists_ofList_eq_mk (X := X) (M := X a) (List.nodup_singleton a) (S := {a})
    (by simp)
  exact ⟨_, inferInstance, he _⟩

/-- The square of an argument is zero. -/
theorem atom_tensor_atom (a : ν) : tensor (atom a : Multi X (X a)) (atom a) = 0 := by
  rw [atom, ofList_tensor, ofList_of_not_nodup (by simp)]

/-- A product in a monoid object has the arguments of both factors. -/
theorem HasArgs.mul [MonObj M] {S T : Finset ν} (hd : Disjoint S T) {f g : Multi X M}
    (hf : HasArgs S f) (hg : HasArgs T g) : HasArgs (S ∪ T) (f * g) :=
  (hf.tensor hd hg).map _

/-- A power of an element without arguments has none. -/
theorem HasArgs.pow [MonObj M] {f : Multi X M} (h : HasArgs ∅ f) (n : ℕ) : HasArgs ∅ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasArgs_point _
  | succ n ih => rw [pow_succ]; simpa using ih.mul (Finset.disjoint_empty_left _) h

/-- A list product of elements with pairwise disjoint arguments has all of them. -/
theorem HasArgs.listProd [MonObj M] {ι : Type*} (S : ι → Finset ν) (f : ι → Multi X M) :
    ∀ {l : List ι}, l.Pairwise (fun i j => Disjoint (S i) (S j)) →
      (∀ i ∈ l, HasArgs (S i) (f i)) →
        HasArgs (l.foldr (fun i T => S i ∪ T) ∅) (l.map f).prod
  | [], _, _ => by simpa [← one_def] using hasArgs_point (X := X) η[M]
  | i :: l, hd, h => by
    rw [List.pairwise_cons] at hd
    rw [List.map_cons, List.prod_cons]
    refine (h i List.mem_cons_self).mul ?_
      (HasArgs.listProd S f hd.2 fun j hj => h j (List.mem_cons_of_mem _ hj))
    clear h
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.foldr_cons, Finset.disjoint_union_right]
      rw [List.pairwise_cons] at hd
      exact ⟨hd.1 j List.mem_cons_self, ih ⟨fun k hk => hd.1 k (List.mem_cons_of_mem _ hk), hd.2.2⟩⟩

/-- A finite product of elements with pairwise disjoint arguments has all of them. -/
theorem HasArgs.finsetProd [MonObj M] [IsCommMonObj M] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {S : ι → Finset ν} {f : ι → Multi X M}
    (hd : (s : Set ι).PairwiseDisjoint S) (h : ∀ i ∈ s, HasArgs (S i) (f i)) :
    HasArgs (s.biUnion S) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa [← one_def] using hasArgs_point (X := X) η[M]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    refine (h a (Finset.mem_insert_self a s)).mul ?_
      (ih (hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
        fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.disjoint_biUnion_right]
    exact fun i hi => hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
      fun e => ha (e ▸ hi)

end Args

end SymmetricWord.Multi
