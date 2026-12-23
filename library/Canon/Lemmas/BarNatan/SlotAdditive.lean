import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Functors on a product of preadditive categories that are additive in each slot

A functor `F : (∀ i, C i) ⥤ C'` out of a product of preadditive categories is *additive in each
slot* when, all other components of a morphism being kept fixed, `F.map` is additive in the
remaining component.  Tensor products are of this kind, and so are the operations that planar
arc diagrams induce on cobordisms.

This file collects what such functors do with zero, negatives, integer multiples and sums placed
in one slot, their extension to formal direct sums (matrices of morphisms, entry by entry), and
the sign rule by which a family of square-zero endomorphisms, one in each slot, is assembled to
one square-zero endomorphism.
-/

open CategoryTheory

namespace BarNatan

universe v v' u u'

section Basic

variable {ι : Type} [dec : DecidableEq ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

/-- A functor `F` on a product of preadditive categories is *additive in each slot*: for every
index `i` and every family `f` of morphisms, replacing the `i`-th component of `f` by a sum
`g + h` gives the sum of the values of `F.map` at the two families with `i`-th component `g` and
`h`. -/
def IsSlotAdditive (F : (∀ i, C i) ⥤ C') : Prop :=
  ∀ (X Y : ∀ i, C i) (f : ∀ i, X i ⟶ Y i) (i : ι) (g h : X i ⟶ Y i),
    F.map (Function.update f i (g + h) : X ⟶ Y) =
      F.map (Function.update f i g : X ⟶ Y) + F.map (Function.update f i h : X ⟶ Y)

namespace IsSlotAdditive

variable {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
include hF

/-- A functor additive in each slot sends a family with a zero component, placed in one slot,
to zero. -/
theorem map_update_zero {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) (i : ι) :
    F.map (Function.update f i 0 : X ⟶ Y) = 0 := by
  have h := hF X Y f i 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- The map on morphisms of a functor additive in each slot, as a multilinear map over the
integers between the groups of morphisms. -/
def multilinear (X Y : ∀ i, C i) :
    MultilinearMap ℤ (fun i => X i ⟶ Y i) (F.obj X ⟶ F.obj Y) where
  toFun f := F.map (f : X ⟶ Y)
  map_update_add' := by
    intro inst f i g h
    cases Subsingleton.elim inst dec
    exact hF X Y f i g h
  map_update_smul' := by
    intro inst f i n g
    cases Subsingleton.elim inst dec
    let φ : (X i ⟶ Y i) →+ (F.obj X ⟶ F.obj Y) :=
      { toFun := fun g => F.map (Function.update f i g : X ⟶ Y)
        map_zero' := hF.map_update_zero f i
        map_add' := hF X Y f i }
    exact map_zsmul φ n g

@[simp]
theorem multilinear_apply (X Y : ∀ i, C i) (f : ∀ i, X i ⟶ Y i) :
    hF.multilinear X Y f = F.map (f : X ⟶ Y) :=
  rfl

/-- A functor additive in each slot sends a family one of whose components is zero to zero. -/
theorem map_eq_zero {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) (i : ι) (h : f i = 0) :
    F.map (f : X ⟶ Y) = 0 :=
  (hF.multilinear X Y).map_coord_zero i h

/-- A negative in one slot comes out as a negative. -/
theorem map_update_neg {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) (i : ι) (g : X i ⟶ Y i) :
    F.map (Function.update f i (-g) : X ⟶ Y) = -F.map (Function.update f i g : X ⟶ Y) :=
  (hF.multilinear X Y).map_update_neg f i g

/-- A difference in one slot comes out as a difference. -/
theorem map_update_sub {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) (i : ι) (g h : X i ⟶ Y i) :
    F.map (Function.update f i (g - h) : X ⟶ Y) =
      F.map (Function.update f i g : X ⟶ Y) - F.map (Function.update f i h : X ⟶ Y) :=
  (hF.multilinear X Y).map_update_sub f i g h

/-- An integer multiple in one slot comes out as an integer multiple. -/
theorem map_update_zsmul {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) (i : ι) (n : ℤ)
    (g : X i ⟶ Y i) :
    F.map (Function.update f i (n • g) : X ⟶ Y) = n • F.map (Function.update f i g : X ⟶ Y) :=
  (hF.multilinear X Y).map_update_smul f i n g

/-- A sum in one slot comes out as a sum. -/
theorem map_update_sum {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) (i : ι) {α : Type*}
    (t : Finset α) (g : α → (X i ⟶ Y i)) :
    F.map (Function.update f i (∑ a ∈ t, g a) : X ⟶ Y) =
      ∑ a ∈ t, F.map (Function.update f i (g a) : X ⟶ Y) :=
  (hF.multilinear X Y).map_update_sum t i g f

/-- Integer multiples in all slots come out as the product of the multipliers. -/
theorem map_zsmul [Fintype ι] {X Y : ∀ i, C i} (c : ι → ℤ) (f : ∀ i, X i ⟶ Y i) :
    F.map ((fun i => c i • f i : ∀ i, X i ⟶ Y i) : X ⟶ Y) = (∏ i, c i) • F.map (f : X ⟶ Y) :=
  (hF.multilinear X Y).map_smul_univ c f

/-- Sums in all slots are expanded to one sum over all choices of a summand in each slot. -/
theorem map_sum [Fintype ι] {X Y : ∀ i, C i} {α : ι → Type*} [∀ i, Fintype (α i)]
    (g : ∀ i, α i → (X i ⟶ Y i)) :
    F.map ((fun i => ∑ a, g i a : ∀ i, X i ⟶ Y i) : X ⟶ Y) =
      ∑ r : ∀ i, α i, F.map ((fun i => g i (r i) : ∀ i, X i ⟶ Y i) : X ⟶ Y) :=
  (hF.multilinear X Y).map_sum g

/-- Replacing one component of a family by its negative changes the sign of the value. -/
theorem map_neg_slot {X Y : ∀ i, C i} (f f' : ∀ i, X i ⟶ Y i) (i : ι)
    (h : f' = Function.update f i (-(f i))) :
    F.map (f' : X ⟶ Y) = -F.map (f : X ⟶ Y) := by
  rw [h, hF.map_update_neg, Function.update_eq_self]

end IsSlotAdditive

end Basic

section Mat

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

/-- The entrywise extension of a functor on a product category to formal direct sums, on
objects: a family of formal sums goes to the formal sum, over all choices of one summand from
each member, of the values of `F` at the chosen summands. -/
def matObj (F : (∀ i, C i) ⥤ C') (M : ∀ i, Mat_ (C i)) : Mat_ C' :=
  ⟨∀ i, (M i).ι, fun j => F.obj (fun i => (M i).X (j i))⟩

/-- The entrywise extension of a functor on a product category to formal direct sums, on
morphisms: the entry of the value at a family of matrices is `F.map` of the family of their
entries. -/
def matMap (F : (∀ i, C i) ⥤ C') {M N : ∀ i, Mat_ (C i)} (f : ∀ i, M i ⟶ N i) :
    matObj F M ⟶ matObj F N :=
  fun j j' => F.map ((fun i => f i (j i) (j' i) : ∀ i, (M i).X (j i) ⟶ (N i).X (j' i)) :
    (fun i => (M i).X (j i)) ⟶ (fun i => (N i).X (j' i)))

variable {F : (∀ i, C i) ⥤ C'}

/-- The entrywise extension sends identity matrices to the identity matrix. -/
theorem matMap_id (hF : IsSlotAdditive F) (M : ∀ i, Mat_ (C i)) :
    matMap F (fun i => 𝟙 (M i)) = 𝟙 (matObj F M) := by
  ext j j'
  change F.map ((fun i => (𝟙 (M i) : Mat_.Hom (M i) (M i)) (j i) (j' i) :
      ∀ i, (M i).X (j i) ⟶ (M i).X (j' i)) :
      (fun i => (M i).X (j i)) ⟶ (fun i => (M i).X (j' i))) = _
  by_cases h : j = j'
  · subst h
    have : ((fun i => (𝟙 (M i) : Mat_.Hom (M i) (M i)) (j i) (j i) :
        ∀ i, (M i).X (j i) ⟶ (M i).X (j i)) :
        (fun i => (M i).X (j i)) ⟶ (fun i => (M i).X (j i))) =
        𝟙 (fun i => (M i).X (j i) : ∀ i, C i) := by
      funext i
      exact Mat_.id_apply_self (M i) (j i)
    rw [this, F.map_id]
    exact (Mat_.id_apply_self (matObj F M) j).symm
  · obtain ⟨i, hi⟩ : ∃ i, j i ≠ j' i := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    rw [Mat_.id_apply_of_ne _ _ _ h]
    exact hF.map_eq_zero _ i (Mat_.id_apply_of_ne (M i) _ _ hi)

/-- The entrywise extension sends a product of matrices to the product of the values. -/
theorem matMap_comp (hF : IsSlotAdditive F) {M N K : ∀ i, Mat_ (C i)} (f : ∀ i, M i ⟶ N i)
    (g : ∀ i, N i ⟶ K i) :
    matMap F (fun i => f i ≫ g i) = matMap F f ≫ matMap F g := by
  ext j j''
  change F.map ((fun i => ∑ k : (N i).ι, f i (j i) k ≫ g i k (j'' i) :
      ∀ i, (M i).X (j i) ⟶ (K i).X (j'' i)) :
      (fun i => (M i).X (j i)) ⟶ (fun i => (K i).X (j'' i))) =
    ∑ r : ∀ i, (N i).ι, F.map ((fun i => f i (j i) (r i) :
      ∀ i, (M i).X (j i) ⟶ (N i).X (r i)) :
      (fun i => (M i).X (j i)) ⟶ (fun i => (N i).X (r i))) ≫
      F.map ((fun i => g i (r i) (j'' i) : ∀ i, (N i).X (r i) ⟶ (K i).X (j'' i)) :
      (fun i => (N i).X (r i)) ⟶ (fun i => (K i).X (j'' i)))
  rw [hF.map_sum (fun i k => f i (j i) k ≫ g i k (j'' i))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← F.map_comp]
  rfl

/-- The entrywise extension of a functor additive in each slot, as a functor between the
categories of formal direct sums. -/
def matFunctor (F : (∀ i, C i) ⥤ C') (hF : IsSlotAdditive F) :
    (∀ i, Mat_ (C i)) ⥤ Mat_ C' where
  obj := matObj F
  map f := matMap F f
  map_id M := matMap_id hF M
  map_comp f g := matMap_comp hF f g

@[simp]
theorem matFunctor_obj (hF : IsSlotAdditive F) (M : ∀ i, Mat_ (C i)) :
    (matFunctor F hF).obj M = matObj F M :=
  rfl

@[simp]
theorem matFunctor_map (hF : IsSlotAdditive F) {M N : ∀ i, Mat_ (C i)} (f : M ⟶ N) :
    (matFunctor F hF).map f = matMap F f :=
  rfl

/-- The entrywise extension of a functor additive in each slot is additive in each slot. -/
theorem isSlotAdditive_matFunctor (hF : IsSlotAdditive F) :
    IsSlotAdditive (matFunctor F hF) := by
  intro M N f i g h
  ext j j'
  have key : ∀ g' : M i ⟶ N i,
      matMap F (Function.update f i g' : ∀ l, M l ⟶ N l) j j' =
      F.map (Function.update (fun l => f l (j l) (j' l)) i (g' (j i) (j' i)) :
        (fun l => (M l).X (j l)) ⟶ (fun l => (N l).X (j' l))) := by
    intro g'
    change F.map _ = F.map _
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Function.update_of_ne hl]
  change matMap F (Function.update f i (g + h) : ∀ l, M l ⟶ N l) j j' =
    matMap F (Function.update f i g : ∀ l, M l ⟶ N l) j j' +
      matMap F (Function.update f i h : ∀ l, M l ⟶ N l) j j'
  rw [key (g + h), key g, key h]
  exact hF _ _ _ i _ _

end Mat

section KoszulFamily

variable {ι : Type} [LinearOrder ι]
variable {A : ι → Type u} [∀ i, Category.{v} (A i)]

/-- The family of morphisms that agrees with `s` in the slots before `k`, with `D` in the slot
`k`, and with `u` in the slots after `k`. -/
def koszulFamily {T T' : ∀ i, A i} (s D u : ∀ i, T i ⟶ T' i) (k : ι) : T ⟶ T' :=
  fun l => if l < k then s l else if l = k then D l else u l

theorem koszulFamily_apply {T T' : ∀ i, A i} (s D u : ∀ i, T i ⟶ T' i) (k l : ι) :
    koszulFamily s D u k l = if l < k then s l else if l = k then D l else u l :=
  rfl

theorem koszulFamily_of_lt {T T' : ∀ i, A i} (s D u : ∀ i, T i ⟶ T' i) {k l : ι} (h : l < k) :
    koszulFamily s D u k l = s l := by
  rw [koszulFamily_apply, if_pos h]

theorem koszulFamily_self {T T' : ∀ i, A i} (s D u : ∀ i, T i ⟶ T' i) (k : ι) :
    koszulFamily s D u k k = D k := by
  rw [koszulFamily_apply, if_neg (lt_irrefl k), if_pos rfl]

theorem koszulFamily_of_gt {T T' : ∀ i, A i} (s D u : ∀ i, T i ⟶ T' i) {k l : ι} (h : k < l) :
    koszulFamily s D u k l = u l := by
  rw [koszulFamily_apply, if_neg (not_lt_of_gt h), if_neg (ne_of_gt h)]

end KoszulFamily

section Koszul

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {A : ι → Type u} [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)]
variable {B : Type u'} [Category.{v'} B] [Preadditive B]
variable {G : (∀ i, A i) ⥤ B}

/-- **The sign rule for a tensor-type differential.**  Let `G` be additive in each slot, and let
each slot carry a square-zero endomorphism `D i` and an endomorphism `s i` that anticommutes
with it.  Then the sum over `i` of the values of `G` at the families "`s` before `i`, `D` at
`i`, identities after `i`" is a square-zero endomorphism. -/
theorem koszul_comp_self (hG : IsSlotAdditive G) (T : ∀ i, A i) (D s : ∀ i, T i ⟶ T i)
    (hD : ∀ i, D i ≫ D i = 0) (hsD : ∀ i, s i ≫ D i = -(D i ≫ s i)) :
    (∑ i, G.map (koszulFamily s D (fun l => 𝟙 (T l)) i)) ≫
      (∑ i, G.map (koszulFamily s D (fun l => 𝟙 (T l)) i)) = 0 := by
  classical
  set kF := koszulFamily s D (fun l => 𝟙 (T l)) with hkF
  have key : ∀ i j : ι, i < j →
      (kF j ≫ kF i : ∀ l, T l ⟶ T l) =
        Function.update (kF i ≫ kF j : ∀ l, T l ⟶ T l) i
          (-((kF i ≫ kF j : ∀ l, T l ⟶ T l) i)) := by
    intro i j hij
    funext l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
      change kF j l ≫ kF l l = -(kF l l ≫ kF j l)
      rw [hkF, koszulFamily_self, koszulFamily_of_lt _ _ _ hij, hsD]
    · rw [Function.update_of_ne hl]
      change kF j l ≫ kF i l = kF i l ≫ kF j l
      rw [hkF]
      rcases lt_or_gt_of_ne hl with h1 | h1
      · rw [koszulFamily_of_lt _ _ _ h1, koszulFamily_of_lt _ _ _ (h1.trans hij)]
      · rw [koszulFamily_of_gt _ _ _ h1]
        rcases lt_trichotomy l j with h2 | h2 | h2
        · rw [koszulFamily_of_lt _ _ _ h2, Category.id_comp, Category.comp_id]
        · subst h2
          rw [koszulFamily_self, Category.id_comp, Category.comp_id]
        · rw [koszulFamily_of_gt _ _ _ h2]
  have diag : ∀ i : ι, G.map (kF i ≫ kF i) = 0 := by
    intro i
    refine hG.map_eq_zero _ i ?_
    change kF i i ≫ kF i i = 0
    rw [hkF, koszulFamily_self, hD]
  rw [Preadditive.sum_comp]
  simp_rw [Preadditive.comp_sum, ← G.map_comp]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i, j⟩ -
    change G.map (kF i ≫ kF j) + G.map (kF j ≫ kF i) = 0
    rcases lt_trichotomy i j with h | h | h
    · rw [hG.map_neg_slot (kF i ≫ kF j) (kF j ≫ kF i) i (key i j h), add_neg_cancel]
    · subst h
      rw [diag, add_zero]
    · rw [hG.map_neg_slot (kF j ≫ kF i) (kF i ≫ kF j) j (key j i h), neg_add_cancel]
  · rintro ⟨i, j⟩ - hne heq
    have hij : j = i := (Prod.mk.inj heq).1
    subst hij
    exact hne (diag j)

omit [Fintype ι] [∀ i, Preadditive (A i)] in
/-- A family of morphisms that commutes, slot by slot, with the endomorphisms `D` and `s`
commutes with the families "`s` before `i`, `D` at `i`, identities after `i`". -/
theorem koszulFamily_comm {T T' : ∀ i, A i} (D s : ∀ i, T i ⟶ T i) (D' s' : ∀ i, T' i ⟶ T' i)
    (u : ∀ i, T i ⟶ T' i) (huD : ∀ i, u i ≫ D' i = D i ≫ u i)
    (hus : ∀ i, u i ≫ s' i = s i ≫ u i) (i : ι) :
    ((u : T ⟶ T') ≫ koszulFamily s' D' (fun l => 𝟙 (T' l)) i : T ⟶ T') =
      koszulFamily s D (fun l => 𝟙 (T l)) i ≫ (u : T ⟶ T') := by
  funext l
  change u l ≫ koszulFamily s' D' (fun l => 𝟙 (T' l)) i l =
    koszulFamily s D (fun l => 𝟙 (T l)) i l ≫ u l
  rcases lt_trichotomy l i with h | h | h
  · rw [koszulFamily_of_lt _ _ _ h, koszulFamily_of_lt _ _ _ h, hus]
  · subst h
    rw [koszulFamily_self, koszulFamily_self, huD]
  · rw [koszulFamily_of_gt _ _ _ h, koszulFamily_of_gt _ _ _ h, Category.comp_id,
      Category.id_comp]

omit [∀ i, Preadditive (A i)] in
/-- The value of `G` at a family of morphisms commuting with `D` and `s` commutes with the
endomorphisms assembled from `D` and `s` by the sign rule. -/
theorem koszul_comm {T T' : ∀ i, A i} (D s : ∀ i, T i ⟶ T i) (D' s' : ∀ i, T' i ⟶ T' i)
    (u : ∀ i, T i ⟶ T' i) (huD : ∀ i, u i ≫ D' i = D i ≫ u i)
    (hus : ∀ i, u i ≫ s' i = s i ≫ u i) :
    G.map (u : T ⟶ T') ≫ (∑ i, G.map (koszulFamily s' D' (fun l => 𝟙 (T' l)) i)) =
      (∑ i, G.map (koszulFamily s D (fun l => 𝟙 (T l)) i)) ≫ G.map (u : T ⟶ T') := by
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← G.map_comp, ← G.map_comp, koszulFamily_comm D s D' s' u huD hus i]

/-- **Homotopies in one slot.**  Let `u` be a family of morphisms commuting with the
endomorphisms `D`, `s` of the slots, where each `s i` is an involution anticommuting with
`D i`.  If in the slot `k` a morphism `h` that anticommutes with `s` satisfies
`u k - v = D k ≫ h + h ≫ D' k`, then the value of `G` at the family "`s ≫ u` before `k`, `h` at
`k`, `u` after `k`" is a homotopy, with respect to the endomorphisms assembled by the sign rule,
between the values of `G` at `u` and at `u` with its `k`-th component replaced by `v`. -/
theorem koszul_homotopy (hG : IsSlotAdditive G) {T T' : ∀ i, A i} (D s : ∀ i, T i ⟶ T i)
    (D' s' : ∀ i, T' i ⟶ T' i) (u : ∀ i, T i ⟶ T' i)
    (huD : ∀ i, u i ≫ D' i = D i ≫ u i) (hus : ∀ i, u i ≫ s' i = s i ≫ u i)
    (hs : ∀ i, s i ≫ s i = 𝟙 (T i)) (hsD : ∀ i, s i ≫ D i = -(D i ≫ s i))
    (k : ι) (v h : T k ⟶ T' k)
    (hh : u k - v = D k ≫ h + h ≫ D' k) (hhs : s k ≫ h = -(h ≫ s' k)) :
    (∑ i, G.map (koszulFamily s D (fun l => 𝟙 (T l)) i)) ≫
        G.map (koszulFamily (fun l => s l ≫ u l) (Function.update u k h) u k) +
      G.map (koszulFamily (fun l => s l ≫ u l) (Function.update u k h) u k) ≫
        (∑ i, G.map (koszulFamily s' D' (fun l => 𝟙 (T' l)) i)) =
      G.map (u : T ⟶ T') - G.map (Function.update u k v : T ⟶ T') := by
  classical
  set kF := koszulFamily s D (fun l => 𝟙 (T l)) with hkF
  set kF' := koszulFamily s' D' (fun l => 𝟙 (T' l)) with hkF'
  set η : T ⟶ T' := koszulFamily (fun l => s l ≫ u l) (Function.update u k h) u k with hη
  have ηlt : ∀ l, l < k → η l = s l ≫ u l := fun l hl => by
    rw [hη, koszulFamily_of_lt _ _ _ hl]
  have ηk : η k = h := by rw [hη, koszulFamily_self, Function.update_self]
  have ηgt : ∀ l, k < l → η l = u l := fun l hl => by
    rw [hη, koszulFamily_of_gt _ _ _ hl]
  -- the terms with `i < k` cancel through the slot `i`
  have low : ∀ i, i < k → G.map (kF i ≫ η) + G.map (η ≫ kF' i) = 0 := by
    intro i hik
    have : (η ≫ kF' i : ∀ l, T l ⟶ T' l) =
        Function.update (kF i ≫ η : ∀ l, T l ⟶ T' l) i
          (-((kF i ≫ η : ∀ l, T l ⟶ T' l) i)) := by
      funext l
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self]
        change η l ≫ kF' l l = -(kF l l ≫ η l)
        rw [hkF, hkF', koszulFamily_self, koszulFamily_self, ηlt l hik, Category.assoc, huD,
          ← Category.assoc, hsD, Preadditive.neg_comp, Category.assoc]
      · rw [Function.update_of_ne hl]
        change η l ≫ kF' i l = kF i l ≫ η l
        rcases lt_or_gt_of_ne hl with h1 | h1
        · rw [hkF, hkF', koszulFamily_of_lt _ _ _ h1, koszulFamily_of_lt _ _ _ h1,
            ηlt l (h1.trans hik), Category.assoc, hus]
        · rw [hkF, hkF', koszulFamily_of_gt _ _ _ h1, koszulFamily_of_gt _ _ _ h1,
            Category.comp_id, Category.id_comp]
    rw [hG.map_neg_slot (kF i ≫ η) (η ≫ kF' i) i this, add_neg_cancel]
  -- the terms with `k < i` cancel through the slot `k`
  have high : ∀ i, k < i → G.map (kF i ≫ η) + G.map (η ≫ kF' i) = 0 := by
    intro i hki
    have : (η ≫ kF' i : ∀ l, T l ⟶ T' l) =
        Function.update (kF i ≫ η : ∀ l, T l ⟶ T' l) k
          (-((kF i ≫ η : ∀ l, T l ⟶ T' l) k)) := by
      funext l
      by_cases hl : l = k
      · subst hl
        rw [Function.update_self]
        change η l ≫ kF' i l = -(kF i l ≫ η l)
        rw [hkF, hkF', koszulFamily_of_lt _ _ _ hki, koszulFamily_of_lt _ _ _ hki, ηk, hhs,
          neg_neg]
      · rw [Function.update_of_ne hl]
        change η l ≫ kF' i l = kF i l ≫ η l
        rcases lt_or_gt_of_ne hl with h1 | h1
        · rw [hkF, hkF', koszulFamily_of_lt _ _ _ (h1.trans hki),
            koszulFamily_of_lt _ _ _ (h1.trans hki), ηlt l h1, Category.assoc, hus]
        · rw [ηgt l h1]
          rcases lt_trichotomy l i with h2 | h2 | h2
          · rw [hkF, hkF', koszulFamily_of_lt _ _ _ h2, koszulFamily_of_lt _ _ _ h2, hus]
          · subst h2
            rw [hkF, hkF', koszulFamily_self, koszulFamily_self, huD]
          · rw [hkF, hkF', koszulFamily_of_gt _ _ _ h2, koszulFamily_of_gt _ _ _ h2,
              Category.comp_id, Category.id_comp]
    rw [hG.map_neg_slot (kF i ≫ η) (η ≫ kF' i) k this, add_neg_cancel]
  -- the term with `i = k` gives the difference
  have mid1 : (kF k ≫ η : ∀ l, T l ⟶ T' l) = Function.update u k (D k ≫ h) := by
    funext l
    change kF k l ≫ η l = _
    rcases lt_trichotomy l k with h1 | h1 | h1
    · rw [Function.update_of_ne (ne_of_lt h1), hkF, koszulFamily_of_lt _ _ _ h1, ηlt l h1,
        ← Category.assoc, hs, Category.id_comp]
    · subst h1
      rw [Function.update_self, hkF, koszulFamily_self, ηk]
    · rw [Function.update_of_ne (ne_of_gt h1), hkF, koszulFamily_of_gt _ _ _ h1, ηgt l h1,
        Category.id_comp]
  have mid2 : (η ≫ kF' k : ∀ l, T l ⟶ T' l) = Function.update u k (h ≫ D' k) := by
    funext l
    change η l ≫ kF' k l = _
    rcases lt_trichotomy l k with h1 | h1 | h1
    · rw [Function.update_of_ne (ne_of_lt h1), hkF', koszulFamily_of_lt _ _ _ h1, ηlt l h1,
        Category.assoc, hus, ← Category.assoc, hs, Category.id_comp]
    · subst h1
      rw [Function.update_self, hkF', koszulFamily_self, ηk]
    · rw [Function.update_of_ne (ne_of_gt h1), hkF', koszulFamily_of_gt _ _ _ h1, ηgt l h1,
        Category.comp_id]
  rw [Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_add_distrib]
  simp_rw [← G.map_comp]
  rw [Finset.sum_eq_single k]
  · rw [mid1, mid2, ← hG T T' u k, ← hh, hG.map_update_sub, Function.update_eq_self]
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with h1 | h1
    · exact low i h1
    · exact high i h1
  · intro hk
    exact absurd (Finset.mem_univ k) hk

end Koszul

section Entrywise

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Entries of a finite sum of matrices of morphisms. -/
theorem mat_sum_apply {α : Type*} (t : Finset α) {M N : Mat_ A} (f : α → (M ⟶ N)) (a : M.ι)
    (b : N.ι) : (∑ k ∈ t, f k : M ⟶ N) a b = ∑ k ∈ t, f k a b := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Mat_.add_apply, ih]

/-- Entries of the negative of a matrix of morphisms. -/
theorem mat_neg_apply {M N : Mat_ A} (f : M ⟶ N) (a : M.ι) (b : N.ι) : (-f) a b = -f a b :=
  rfl

/-- The diagonal matrix of morphisms on a formal direct sum `M` with the integer `c a` times the
identity in the position of the summand `a`. -/
noncomputable def signHom (M : Mat_ A) (c : M.ι → ℤ) : M ⟶ M :=
  fun a b => c a • (𝟙 M : Mat_.Hom M M) a b

theorem signHom_comp_apply {M N : Mat_ A} (c : M.ι → ℤ) (f : M ⟶ N) (a : M.ι) (b : N.ι) :
    (signHom M c ≫ f) a b = c a • f a b := by
  have h : ∀ k : M.ι, signHom M c a k ≫ f k b = c a • ((𝟙 M : Mat_.Hom M M) a k ≫ f k b) :=
    fun k => Preadditive.zsmul_comp _ _ _
  rw [Mat_.comp_apply, Finset.sum_congr rfl fun k _ => h k, ← Finset.smul_sum,
    ← Mat_.comp_apply, Category.id_comp]

theorem comp_signHom_apply {M N : Mat_ A} (c : N.ι → ℤ) (f : M ⟶ N) (a : M.ι) (b : N.ι) :
    (f ≫ signHom N c) a b = c b • f a b := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single b]
  · change f a b ≫ (c b • (𝟙 N : Mat_.Hom N N) b b) = _
    rw [Mat_.id_apply_self, Preadditive.comp_zsmul, Category.comp_id]
  · intro k _ hk
    change f a k ≫ (c k • (𝟙 N : Mat_.Hom N N) k b) = 0
    rw [Mat_.id_apply_of_ne _ _ _ hk, smul_zero, Limits.comp_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F : (∀ i, C i) ⥤ C'}

/-- The entry of the entrywise extension of `F` at the family "sign matrices before `i`, the
matrix `D i` at `i`, identity matrices after `i`": the product of the signs of the chosen
summands in the slots before `i`, times `F.map` of the family of entries of `D i` and of the
identity matrices. -/
theorem matMap_koszulFamily_apply (hF : IsSlotAdditive F) (T : ∀ i, Mat_ (C i))
    (c : ∀ i, (T i).ι → ℤ) (D : ∀ i, T i ⟶ T i) (i : ι) (x y : ∀ l, (T l).ι) :
    matMap F (koszulFamily (fun l => signHom (T l) (c l)) D (fun l => 𝟙 (T l)) i) x y =
      (∏ l ∈ Finset.univ.filter (· < i), c l (x l)) •
        F.map ((fun l => if l = i then D l (x l) (y l)
          else (𝟙 (T l) : Mat_.Hom (T l) (T l)) (x l) (y l) :
          ∀ l, (T l).X (x l) ⟶ (T l).X (y l)) :
          (fun l => (T l).X (x l)) ⟶ (fun l => (T l).X (y l))) := by
  have h1 : (fun l => koszulFamily (fun l => signHom (T l) (c l)) D (fun l => 𝟙 (T l)) i l
      (x l) (y l) : ∀ l, (T l).X (x l) ⟶ (T l).X (y l)) =
      fun l => (if l < i then c l (x l) else 1) •
        (if l = i then D l (x l) (y l) else (𝟙 (T l) : Mat_.Hom (T l) (T l)) (x l) (y l)) := by
    funext l
    rcases lt_trichotomy l i with h | h | h
    · rw [koszulFamily_of_lt _ _ _ h, if_pos h, if_neg (ne_of_lt h)]
      rfl
    · subst h
      rw [koszulFamily_self, if_neg (lt_irrefl l), if_pos rfl, one_smul]
    · rw [koszulFamily_of_gt _ _ _ h, if_neg (not_lt_of_gt h), if_neg (ne_of_gt h), one_smul]
  change F.map ((fun l => koszulFamily (fun l => signHom (T l) (c l)) D (fun l => 𝟙 (T l)) i l
      (x l) (y l) : ∀ l, (T l).X (x l) ⟶ (T l).X (y l)) :
      (fun l => (T l).X (x l)) ⟶ (fun l => (T l).X (y l))) = _
  rw [h1, hF.map_zsmul, Finset.prod_filter]

/-- **The sign rule for a tensor-type differential, entry by entry.**  Let `F` be additive in
each slot, and let each slot carry a formal direct sum `T i` with a square-zero matrix `D i` of
morphisms and a sign `c i a = ±1` for every summand `a`, such that the entries of `D i` are
zero between summands of equal sign.  Then the matrix whose entry from `x` to `y` is the sum
over `i` of the product of the signs of `x` in the slots before `i` times `F.map` of
"`D i` at `i`, identities elsewhere" has square zero. -/
theorem entry_koszul_comp (hF : IsSlotAdditive F) (T : ∀ i, Mat_ (C i))
    (c : ∀ i, (T i).ι → ℤ) (D : ∀ i, T i ⟶ T i) (hD : ∀ i, D i ≫ D i = 0)
    (hcD : ∀ i a b, D i a b ≠ 0 → c i b = -c i a) (x z : ∀ l, (T l).ι) :
    ∑ y : ∀ l, (T l).ι,
      (∑ i, (∏ l ∈ Finset.univ.filter (· < i), c l (x l)) •
        F.map ((fun l => if l = i then D l (x l) (y l)
          else (𝟙 (T l) : Mat_.Hom (T l) (T l)) (x l) (y l) :
          ∀ l, (T l).X (x l) ⟶ (T l).X (y l)) :
          (fun l => (T l).X (x l)) ⟶ (fun l => (T l).X (y l)))) ≫
      (∑ i, (∏ l ∈ Finset.univ.filter (· < i), c l (y l)) •
        F.map ((fun l => if l = i then D l (y l) (z l)
          else (𝟙 (T l) : Mat_.Hom (T l) (T l)) (y l) (z l) :
          ∀ l, (T l).X (y l) ⟶ (T l).X (z l)) :
          (fun l => (T l).X (y l)) ⟶ (fun l => (T l).X (z l)))) = 0 := by
  have hsD : ∀ i, signHom (T i) (c i) ≫ D i = -(D i ≫ signHom (T i) (c i)) := by
    intro i
    ext a b
    rw [signHom_comp_apply, mat_neg_apply, comp_signHom_apply]
    by_cases h : D i a b = 0
    · rw [h, smul_zero, smul_zero, neg_zero]
    · rw [hcD i a b h, neg_smul, neg_neg]
  have key := koszul_comp_self (isSlotAdditive_matFunctor hF) T D
    (fun l => signHom (T l) (c l)) hD hsD
  have e : ∀ x y : ∀ l, (T l).ι,
      (∑ i, matMap F (koszulFamily (fun l => signHom (T l) (c l)) D (fun l => 𝟙 (T l)) i) :
        matObj F T ⟶ matObj F T) x y =
      ∑ i, matMap F (koszulFamily (fun l => signHom (T l) (c l)) D (fun l => 𝟙 (T l)) i) x y :=
    fun x y => mat_sum_apply Finset.univ
      (fun i => matMap F (koszulFamily (fun l => signHom (T l) (c l)) D (fun l => 𝟙 (T l)) i))
      x y
  have key2 : ∑ y : ∀ l, (T l).ι,
      (∑ i, matMap F (koszulFamily (fun l => signHom (T l) (c l)) D (fun l => 𝟙 (T l)) i) :
        matObj F T ⟶ matObj F T) x y ≫
      (∑ i, matMap F (koszulFamily (fun l => signHom (T l) (c l)) D (fun l => 𝟙 (T l)) i) :
        matObj F T ⟶ matObj F T) y z = 0 := congrFun (congrFun key x) z
  refine Eq.trans ?_ key2
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [e x y, e y z]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => (matMap_koszulFamily_apply hF T c D i x y).symm
  · exact Finset.sum_congr rfl fun i _ => (matMap_koszulFamily_apply hF T c D i y z).symm

end Entrywise

end BarNatan
