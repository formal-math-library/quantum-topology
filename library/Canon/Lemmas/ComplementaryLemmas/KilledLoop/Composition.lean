import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.ComplementaryLemmas.KilledLoop.Basic
import Canon.Lemmas.InfinityTwo.HoVertex

/-!
# Composition with an arrow that kills a loop, simplex by simplex

In the infinity-category `X A` the spaces of maps from `0` to `2` and from `1` to `2` are
isomorphic, both being the classifying space of `A`. Every simplex of the second and the simplex of
the first with the same elements of `A` are the faces `0` and `1` of one simplex whose first edge is
the arrow from `0` to `1`. Simplex by simplex the isomorphism hence looks like composition with that
arrow, although composition with it is constant.

## Main results

* `ComplementaryLemmas.KilledLoop.exists_fillers`: there is an equivalence between the spaces of maps that
  is composition with the arrow on every single simplex.
-/

universe u

open CategoryTheory Simplicial SSet Opposite

namespace ComplementaryLemmas.KilledLoop

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- The simplex with given objects and the element zero on every triangle. -/
@[simps]
def Simplex.flat (o : Fin (n + 1) →o Fin 3) : Simplex A n where
  obj := o
  val _ _ := 0
  val_refl_left _ := rfl
  val_refl_right _ := rfl
  assoc _ _ _ := by simp

variable (A) in
/-- The vertex of an object. -/
def pt (a : Fin 3) : (X A) _⦋0⦌ := Simplex.flat (OrderHom.const _ a)

variable (A) in
/-- The arrow from `0` to `1`. -/
def arrow : (X A) _⦋1⦌ := Simplex.flat (n := 1) ⟨![0, 1], by decide⟩

/-- The element on a triangle depends on the corners alone. -/
theorem Simplex.val_congr (s : Simplex A n) {i j k i' j' k' : Fin (n + 1)} {p : i ≤ j} {q : j ≤ k}
    (hi : i = i') (hj : j = j') (hk : k = k') :
    s.val p q = s.val (hi ▸ hj ▸ p : i' ≤ j') (hj ▸ hk ▸ q : j' ≤ k') := by
  subst hi hj hk; rfl

/-- All elements of an edge are zero. -/
theorem Simplex.val_one (s : Simplex A 1) {i j k : Fin 2} (p : i ≤ j) (q : j ≤ k) :
    s.val p q = 0 := by
  by_cases h : i = j
  · subst h; exact s.val_refl_left _
  · obtain rfl : j = k := by omega
    exact s.val_refl_right _

section Maps

variable {a b : Fin 3}

/-- The simplices of the space of maps from `a` to `b`. -/
theorem mem_homL_iff {s : Simplex A (n + 1)} :
    s ∈ (homL (X A) (pt A a) (pt A b)).obj (op ⦋n⦌) ↔
      s.obj 0 = a ∧ (∀ i : Fin (n + 1), s.obj i.succ = b) ∧
        ∀ {i j k : Fin (n + 1)} (p : i ≤ j) (q : j ≤ k),
          s.val (Fin.succ_le_succ_iff.2 p) (Fin.succ_le_succ_iff.2 q) = 0 := by
  constructor
  · rintro ⟨h₀, h₁⟩
    exact ⟨congrArg (fun s : Simplex A 0 => s.obj 0) h₀,
      fun i => congrArg (fun s : Simplex A n => s.obj i) h₁,
      fun p q => congrArg (fun s : Simplex A n => s.val p q) h₁⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨Simplex.ext (fun i => h₀) fun p q => s.val_refl_left _, Simplex.ext h₁ h₂⟩

/-- The elements on the triangles away from the first vertex are zero. -/
theorem val_eq_zero {s : Simplex A (n + 1)}
    (hs : s ∈ (homL (X A) (pt A a) (pt A b)).obj (op ⦋n⦌)) {i j k : Fin (n + 2)} (p : i ≤ j)
    (q : j ≤ k) (hi : i ≠ 0) : s.val p q = 0 := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.succ_pos i).trans_le p).ne'
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.succ_pos j).trans_le q).ne'
  exact (mem_homL_iff.1 hs).2.2 (Fin.succ_le_succ_iff.1 p) (Fin.succ_le_succ_iff.1 q)

/-- The elements of a simplex of maps are sums of those on its edges. -/
theorem val_add_val {s : Simplex A (n + 1)}
    (hs : s ∈ (homL (X A) (pt A a) (pt A b)).obj (op ⦋n⦌)) {j k l : Fin (n + 2)} (hj : j ≠ 0)
    (h₂ : j ≤ k) (h₃ : k ≤ l) :
    s.val (Fin.zero_le j) h₂ + s.val (Fin.zero_le k) h₃ =
      s.val (Fin.zero_le j) (h₂.trans h₃) := by
  rw [s.assoc (Fin.zero_le j) h₂ h₃, val_eq_zero hs h₂ h₃ hj, restrict_zero, zero_add]

/-- The simplex of maps from `c` to `2` with the elements of one of maps from `a` to `2`. -/
@[simps]
def relabel (c : Fin 3) (s : Simplex A (n + 1))
    (hs : s ∈ (homL (X A) (pt A a) (pt A 2)).obj (op ⦋n⦌)) : Simplex A (n + 1) where
  obj := ⟨Fin.cases c fun _ => 2, fun i j h => by
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.le_last c
    | succ i => induction j using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
      | succ j => rfl⟩
  val := s.val
  val_refl_left := s.val_refl_left
  val_refl_right := s.val_refl_right
  assoc {i j k l} h₁ h₂ h₃ := by
    refine (s.assoc h₁ h₂ h₃).trans (congrArg (· + _) ?_)
    by_cases hj : j = 0
    · obtain rfl : i = j := le_antisymm h₁ (hj ▸ Fin.zero_le i)
      rw [restrict_self, restrict_self]
    · rw [val_eq_zero hs h₂ h₃ hj, restrict_zero, restrict_zero]

theorem relabel_mem (c : Fin 3) (s : Simplex A (n + 1))
    (hs : s ∈ (homL (X A) (pt A a) (pt A 2)).obj (op ⦋n⦌)) :
    relabel c s hs ∈ (homL (X A) (pt A c) (pt A 2)).obj (op ⦋n⦌) :=
  mem_homL_iff.2 ⟨rfl, fun _ => rfl, (mem_homL_iff.1 hs).2.2⟩

variable (A) in
/-- The space of maps from `a` to `2` and that of maps from `b` to `2` are isomorphic. -/
def relabelMap (a b : Fin 3) :
    (homL (X A) (pt A a) (pt A 2) : SSet.{u}) ⟶ homL (X A) (pt A b) (pt A 2) where
  app n := ↾fun s => ⟨relabel b s.1 s.2, relabel_mem b s.1 s.2⟩
  naturality n m f := by
    ext s
    refine Subtype.ext (Simplex.ext (fun i => ?_) fun p q => rfl)
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

theorem relabelMap_comp (a b : Fin 3) : relabelMap A a b ≫ relabelMap A b a = 𝟙 _ := by
  ext n s
  refine Subtype.ext (Simplex.ext (fun i => ?_) fun p q => rfl)
  induction i using Fin.cases with
  | zero => exact (mem_homL_iff.1 s.2).1.symm
  | succ i => exact ((mem_homL_iff.1 s.2).2.1 i).symm

instance (a b : Fin 3) : IsIso (relabelMap A a b) :=
  ⟨relabelMap A b a, relabelMap_comp a b, relabelMap_comp b a⟩

end Maps

section Fillers

/-- A simplex from elements that satisfy the equations of the tetrahedra with distinct corners. -/
@[simps]
def Simplex.ofStrict (obj : Fin (n + 1) →o Fin 3)
    (val : ∀ {i j k : Fin (n + 1)}, i ≤ j → j ≤ k → A)
    (val_refl_left : ∀ {i j : Fin (n + 1)} (h : i ≤ j), val (le_refl i) h = 0)
    (val_refl_right : ∀ {i j : Fin (n + 1)} (h : i ≤ j), val h (le_refl j) = 0)
    (assoc : ∀ {i j k l : Fin (n + 1)} (h₁ : i < j) (h₂ : j < k) (h₃ : k < l),
      val h₁.le h₂.le + val (h₁.trans h₂).le h₃.le =
        restrict (obj i) (obj j) (val h₂.le h₃.le) + val h₁.le (h₂.trans h₃).le) :
    Simplex A n where
  obj := obj
  val := val
  val_refl_left := val_refl_left
  val_refl_right := val_refl_right
  assoc h₁ h₂ h₃ := by
    rcases h₁.eq_or_lt with rfl | h₁'
    · simp [val_refl_left]
    rcases h₂.eq_or_lt with rfl | h₂'
    · simp [val_refl_left, val_refl_right]
    rcases h₃.eq_or_lt with rfl | h₃'
    · simp [val_refl_right]
    exact assoc h₁' h₂' h₃'

/-- The degeneracy that repeats the first vertex. -/
def repeatFirst (n : ℕ) : Fin (n + 3) →o Fin (n + 2) :=
  (SimplexCategory.σ (0 : Fin (n + 2))).toOrderHom

theorem repeatFirst_succ (i : Fin (n + 2)) : repeatFirst n i.succ = i := by
  simp [repeatFirst, SimplexCategory.σ]

theorem one_le_repeatFirst {k : Fin (n + 3)} (hk : 1 < k) : 1 ≤ repeatFirst n k := by
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le 1).trans_lt hk).ne'
  rw [repeatFirst_succ]
  simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_one] at hk ⊢
  omega

theorem repeatFirst_ne_zero {k : Fin (n + 3)} (hk : 1 < k) : repeatFirst n k ≠ 0 := fun h => by
  have := one_le_repeatFirst hk
  rw [h] at this
  exact absurd this (by simp)

variable (g : Simplex A (n + 1)) (hg : g ∈ (homL (X A) (pt A 1) (pt A 2)).obj (op ⦋n⦌))

/-- The elements of `fill`: those of `g` with its first vertex repeated, except on the triangles
with the corners `0` and `1`, where they are those of `g` with the corners `0` and `1`. -/
def fillVal {i j k : Fin (n + 3)} (h : i ≤ j) (h' : j ≤ k) : A :=
  if H : i = 0 ∧ j = 1 ∧ 1 < k then g.val (Fin.zero_le 1) (one_le_repeatFirst H.2.2)
  else g.val ((repeatFirst n).monotone h) ((repeatFirst n).monotone h')

theorem fillVal_of_not {i j k : Fin (n + 3)} (h : i ≤ j) (h' : j ≤ k)
    (H : ¬ (i = 0 ∧ j = 1 ∧ 1 < k)) :
    fillVal g h h' = g.val ((repeatFirst n).monotone h) ((repeatFirst n).monotone h') :=
  dif_neg H

theorem fillVal_zero_one {k : Fin (n + 3)} (h : (0 : Fin (n + 3)) ≤ 1) (hk : 1 < k) :
    fillVal g h hk.le = g.val (Fin.zero_le 1) (one_le_repeatFirst hk) :=
  dif_pos ⟨rfl, rfl, hk⟩

/-- A simplex with the face `0` a given simplex of maps from `1` to `2`, and with the face `1` the
simplex of maps from `0` to `2` that has the same elements. -/
def fill : Simplex A (n + 2) :=
  .ofStrict ⟨Fin.cases 0 g.obj, fun i j h => by
      induction i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i => induction j using Fin.cases with
        | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
        | succ j => exact g.obj.monotone (Fin.succ_le_succ_iff.1 h)⟩
    (fillVal g)
    (fun {i j} h => (fillVal_of_not g _ _ fun H => by
      obtain ⟨rfl, H, -⟩ := H
      exact absurd H (by simp)).trans (g.val_refl_left _))
    (fun {i j} h => (fillVal_of_not g _ _ fun H => by
      obtain ⟨-, rfl, H⟩ := H
      exact absurd H (lt_irrefl _)).trans (g.val_refl_right _))
    (fun {i j k l} h₁ h₂ h₃ => by
      have hj : 1 ≤ j := Fin.one_le_of_ne_zero ((Fin.zero_le i).trans_lt h₁).ne'
      have hk : 1 < k := hj.trans_lt h₂
      by_cases H : i = 0 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := H
        have h₀ : restrict (0 : Fin 3) (g.obj 0) (fillVal g h₂.le h₃.le) = 0 := by
          simp [restrict, (mem_homL_iff.1 hg).1]
        have h := val_add_val hg (j := 1) (by simp) (one_le_repeatFirst hk)
          ((repeatFirst n).monotone h₃.le)
        refine Eq.trans ?_ ((congrArg (· + fillVal g _ _) h₀).trans (zero_add _)).symm
        rw [fillVal_zero_one g _ hk, fillVal_zero_one g _ (hk.trans h₃),
          fillVal_of_not g _ _ fun H => hk.ne' H.2.1]
        exact h
      · have hj' : repeatFirst n j ≠ 0 := repeatFirst_ne_zero <| hj.lt_of_ne fun h => by
          subst h
          exact H ⟨by_contra fun hi => not_lt.2 (Fin.one_le_of_ne_zero hi) h₁, rfl⟩
        rw [fillVal_of_not g _ _ fun h => H ⟨h.1, h.2.1⟩,
          fillVal_of_not g _ _ fun h => hk.ne' h.2.1,
          fillVal_of_not g _ _ fun h => H ⟨h.1, h.2.1⟩,
          fillVal_of_not g _ _ fun h => hk.ne' h.2.1, val_eq_zero hg _ _ hj', restrict_zero,
          zero_add, g.assoc, val_eq_zero hg _ _ hj', restrict_zero, zero_add])

theorem fill_δ_zero : (X A).δ 0 (fill g hg) = g := by
  refine Simplex.ext (fun i => ?_) fun {i j k} p q => ?_
  · exact congrArg (Fin.cases 0 g.obj) (Fin.zero_succAbove i)
  · refine (fillVal_of_not g ((SimplexCategory.δ 0).toOrderHom.monotone p)
      ((SimplexCategory.δ 0).toOrderHom.monotone q) fun H => ?_).trans (g.val_congr ?_ ?_ ?_)
    · exact Fin.succ_ne_zero i H.1
    all_goals exact repeatFirst_succ _

theorem fill_δ_one : (X A).δ 1 (fill g hg) = relabel 0 g hg := by
  have h (i : Fin (n + 2)) : repeatFirst n ((SimplexCategory.δ 1).toOrderHom i) = i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact repeatFirst_succ i.succ
  refine Simplex.ext (fun i => ?_) fun {i j k} p q => ?_
  · induction i using Fin.cases with
    | zero => rfl
    | succ i => exact (mem_homL_iff.1 hg).2.1 i
  · refine (fillVal_of_not g ((SimplexCategory.δ 1).toOrderHom.monotone p)
      ((SimplexCategory.δ 1).toOrderHom.monotone q) fun H => ?_).trans
        (g.val_congr (h _) (h _) (h _))
    exact Fin.succAbove_ne 1 j H.2.1

theorem fill_edge :
    (X A).map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)).op (fill g hg) = arrow A := by
  refine Simplex.ext (fun i => ?_) fun {i j k} p q => ?_
  · fin_cases i
    · rfl
    · exact (mem_homL_iff.1 hg).1
  · exact (Simplex.val_one _ p q).trans (Simplex.val_one _ p q).symm

end Fillers

variable (A) in
/-- There is an equivalence from the maps from `1` to `2` to the maps from `0` to `2` that is
composition with the arrow from `0` to `1` on every single simplex. -/
theorem exists_fillers :
    ∃ φ : ((⊤ : (homL (X A) (pt A 1) (pt A 2) : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
        (⊤ : (homL (X A) (pt A 0) (pt A 2) : SSet.{u}).Subcomplex),
      IsCategoricalEquivalence φ ∧
        ∀ (n : ℕ) (g : ((⊤ : (homL (X A) (pt A 1) (pt A 2) : SSet.{u}).Subcomplex) :
          SSet.{u}) _⦋n⦌), ∃ s : (X A) _⦋n + 2⦌,
            (X A).map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)).op s = arrow A ∧
              (X A).δ 0 s = g.1.1 ∧ (X A).δ 1 s = (φ.app _ g).1.1 :=
  ⟨(Subcomplex.topIso _).hom ≫ relabelMap A 1 0 ≫ (Subcomplex.topIso _).inv,
    isEquivalence_hoEHomMap_of_isIso _, fun _ g =>
      ⟨fill g.1.1 g.1.2, fill_edge _ _, fill_δ_zero _ _, fill_δ_one _ _⟩⟩

end ComplementaryLemmas.KilledLoop
