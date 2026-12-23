/-
Tests for the shapes of relative tensor products.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule
import Canon.HigherFusion.GappedBoundary.BarShape
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import Mathlib.Order.Hom.Bounded
import Mathlib.Order.Interval.Finset.Fin

/-!
# Tests for the walking modules and the walking adjunction

* Each of the three objects occurs among the walking modules, `1` and `2` in the walking
  adjunction; identities are empty words, except at the right end of an adjunction.
* The composite of the left adjoint with the right adjoint is one letter, that in the other order
  two, and there is no 2-cell from the identity of `2` to a longer word.
* The term of index `n` of the bar resolution has `n + 2` letters and keeps its ends; it is the
  composite of a left module arrow, `n` arrows of the monad and a right module arrow.
* Strings of single letters are the step maps to `[2]` of Lurie's model of the operad of two
  bimodules, with trivial outer algebras.
* The counit of the walking adjunction is a 2-cell from a word of two letters to the identity; the
  strings of the two adjoints exist, and so does the triangle of the whiskered unit and counit.
* The bar index category is the opposite of the simplex category, with a terminal object added
  that of the augmented one; it has the collapse maps onto three elements, and its chains are all
  the cells from `0` to `2`.
* The morphisms of all finite intervals, that of one letter included, form the opposite of the
  augmented simplex category; Lurie's functor to the step maps extends over the cocone shape with
  the identity of `[1]` at the added object.
* The arrows of the walking modules and of the walking adjunction are listed by their ends and their
  numbers of letters.
* A string of two arrows is determined by its arrows, and a chain of 2-cells by its steps; the
  2-cells over one arrow are all the monotone maps that keep the marked letters: finite ordinals on
  the monad, intervals at the right end of the adjunction.
-/

namespace HigherFusion.BarShapeTests

open CategoryTheory Simplicial Opposite HigherCat

/-- Every object is an object of the walking monad with two modules. -/
theorem exists_module_obj (v : Fin 3) : ∃ w : MonadModulesCell 0 0, w.obj 0 = v :=
  ⟨MonadModulesCell.mk
       (obj := fun _ => v)
       (obj_monotone := monotone_const)
       (len := fun _ _ _ _ => 0)
       (map := fun _ _ _ _ _ _ => OrderHom.id)
       (len_add := fun _ _ _ _ _ _ => by simp)
       (map_refl := fun _ _ _ _ _ => rfl)
       (map_trans := fun _ _ _ _ _ _ _ _ _ => rfl)
       (map_fst := fun _ _ _ _ _ _ _ _ x => x.elim0)
       (map_snd := fun _ _ _ _ _ _ _ _ x => x.elim0)
       (first_pos := fun _ _ _ _ h h' => absurd h h')
       (map_first := fun _ _ _ _ _ _ x => x.elim0)
       (last_pos := fun _ _ _ _ h h' => absurd h' h)
       (map_last := fun _ _ _ _ _ _ x => x.elim0)
       (two_le := fun _ _ _ _ h h' => absurd (h.symm.trans h') (by decide))
       (len_idle := fun _ _ _ _ _ _ => rfl), rfl⟩

/-- The right end `2` of the left adjoint is an object of the walking adjunction. -/
theorem exists_adjunction_two : ∃ w : FreeAdjunctionCell 0 0, w.obj 0 = 2 :=
  ⟨FreeAdjunctionCell.mk
       (obj := fun _ => 2)
       (obj_ne_zero := fun _ => by decide)
       (len := fun _ _ _ _ => 1)
       (map := fun _ _ _ _ _ _ => OrderHom.id)
       (len_self := fun _ _ => by simp)
       (len_add := fun _ _ _ _ _ _ => by simp)
       (map_refl := fun _ _ _ _ _ => rfl)
       (map_trans := fun _ _ _ _ _ _ _ _ _ => rfl)
       (map_fst := fun _ _ _ _ _ _ _ _ _ _ e => e)
       (map_snd := fun _ _ _ _ _ _ _ _ _ _ e => e)
       (first_pos := fun _ _ _ _ _ => Nat.one_pos)
       (map_first := fun _ _ _ _ _ _ _ _ h => h)
       (last_pos := fun _ _ _ _ _ => Nat.one_pos)
       (map_last := fun _ _ _ _ _ _ _ _ h => h), rfl⟩

/-- The identities of the walking modules are empty words, and that of `2` in the walking
adjunction has one letter. -/
theorem len_identities (w : MonadModulesCell 0 0) (v : FreeAdjunctionCell 0 0) (h : v.obj 0 = 2) :
    w.len 0 0 0 le_rfl = 0 ∧ v.len 0 0 0 le_rfl = 1 :=
  ⟨w.len_self 0 0, by rw [v.len_self]; simp [h]⟩

/-- There is no arrow of the walking modules from `1` to `0`. -/
theorem not_one_to_zero (w : MonadModulesCell 1 0) : ¬ (w.obj 0 = 1 ∧ w.obj 1 = 0) := fun h => by
  have := w.obj_monotone (Fin.zero_le (1 : Fin 2))
  rw [h.1, h.2] at this
  exact absurd this (by decide)

/-- The left adjoint followed by the right adjoint is one letter. -/
theorem len_right_comp_left (w : FreeAdjunctionCell 2 0) (h₁ : w.obj 1 = 2)
    (h₂ : w.len 0 0 1 (by decide) = 1) (h₃ : w.len 0 1 2 (by decide) = 1) :
    w.len 0 0 2 (by decide) = 1 := by
  have := w.len_add 0 0 1 2 (by decide) (by decide)
  simp [h₁, h₂, h₃] at this
  omega

/-- The right adjoint followed by the left adjoint is two letters. -/
theorem len_left_comp_right (w : FreeAdjunctionCell 2 0) (h₁ : w.obj 1 = 1)
    (h₂ : w.len 0 0 1 (by decide) = 1) (h₃ : w.len 0 1 2 (by decide) = 1) :
    w.len 0 0 2 (by decide) = 2 := by
  have := w.len_add 0 0 1 2 (by decide) (by decide)
  simp [h₁, h₂, h₃] at this
  omega

/-- The monad of the adjunction, the left adjoint followed by the right adjoint, is not an empty
word. -/
theorem monad_word_pos (w : FreeAdjunctionCell 2 0) (h₁ : w.obj 1 = 2) :
    0 < w.len 0 0 2 (by decide) := by
  have h := w.len_add 0 0 1 2 (by decide) (by decide)
  have := w.last_pos 0 0 1 (by decide) h₁
  have := w.first_pos 0 1 2 (by decide) h₁
  rw [if_pos h₁] at h
  omega

/-- The source of the counit, the right adjoint followed by the left adjoint, keeps both marked
letters. -/
theorem counit_source_two_le (w : FreeAdjunctionCell 2 0) (h₀ : w.obj 0 = 2) (h₁ : w.obj 1 = 1)
    (h₂ : w.obj 2 = 2) : 2 ≤ w.len 0 0 2 (by decide) := by
  have h := w.len_add 0 0 1 2 (by decide) (by decide)
  have := w.first_pos 0 0 1 (by decide) h₀
  have := w.last_pos 0 1 2 (by decide) h₂
  simp [h₁] at h
  omega

/-- In the walking adjunction no 2-cell goes from the identity of `2` to a longer word. -/
theorem len_le_one (w : FreeAdjunctionCell 1 1) (h₀ : w.obj 0 = 2) (h₁ : w.obj 1 = 2)
    (h : w.len 0 0 1 (by decide) = 1) : w.len 1 0 1 (by decide) = 1 := by
  let x : Fin (w.len 0 0 1 (by decide)) := ⟨0, by omega⟩
  have hf := w.map_first 0 1 (by decide) 0 1 (by decide) x h₀ rfl
  have hl := w.map_last 0 1 (by decide) 0 1 (by decide) x h₁
    (by simp only [x]; omega)
  omega

/-- A left module word keeps the module letter first. -/
theorem left_module_first (w : MonadModulesCell 1 1) (h₀ : w.obj 0 = 0) (h₁ : w.obj 1 = 1)
    (x : Fin (w.len 0 0 1 (by decide))) (hx : (x : ℕ) = 0) :
    (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = 0 :=
  w.map_first 0 1 _ 0 1 _ x h₀ (by rw [h₁]; decide) hx

/-- Composing with the identity of `2` forces the marked letters: both laws on marks follow from
those on composites. -/
theorem marks_of_composites {a b : ℕ} (w : FreeAdjunctionCell a b) {r s : Fin (b + 1)} (h : r ≤ s)
    {i j : Fin (a + 1)} (hij : i ≤ j) (x : Fin (w.len r i j hij)) :
    (w.obj i = 2 → (x : ℕ) = 0 → (w.map r s h i j hij x : ℕ) = 0) ∧
      (w.obj j = 2 → (x : ℕ) + 1 = w.len r i j hij →
        (w.map r s h i j hij x : ℕ) + 1 = w.len s i j hij) := by
  constructor
  · intro hi hx
    have hr := w.len_self r i
    have hs := w.len_self s i
    rw [if_pos hi] at hr hs
    have e := w.map_fst r s h i i j le_rfl hij ⟨0, by omega⟩ x hx.symm
    have := (w.map r s h i i le_rfl ⟨0, by omega⟩).isLt
    omega
  · intro hj hx
    have hr := w.len_self r j
    have hs := w.len_self s j
    rw [if_pos hj] at hr hs
    have e := w.map_snd r s h i j j hij le_rfl ⟨0, by omega⟩ x (by rw [if_pos hj]; exact hx)
    rw [if_pos hj] at e
    have := (w.map r s h j j le_rfl ⟨0, by omega⟩).isLt
    omega

/-- The unit of the monad whiskered with a letter `T` on the right: the letter moves up by the new
one. -/
theorem unit_whisker_monad (w : MonadModulesCell 2 1) (hr : w.len 0 0 1 (by decide) = 0)
    (hs : w.len 1 0 1 (by decide) = 1) (hr' : w.len 0 1 2 (by decide) = 1)
    (hs' : w.len 1 1 2 (by decide) = 1) (x : Fin (w.len 0 0 2 (by decide))) :
    (w.map 0 1 (by decide) 0 2 (by decide) x : ℕ) = 1 := by
  have e := w.len_add 0 0 1 2 (by decide) (by decide)
  have hx := x.isLt
  have k := w.map_snd 0 1 (by decide) 0 1 2 (by decide) (by decide) ⟨0, by omega⟩ x
    (by simp only; omega)
  have := (w.map 0 1 (by decide) 1 2 (by decide) ⟨0, by omega⟩).isLt
  omega

/-- That whiskered unit is a cell of the walking monad with two modules. -/
theorem exists_unit_whisker_monad :
    ∃ w : MonadModulesCell 2 1, (∀ i, w.obj i = 1) ∧ w.len 0 0 1 (by decide) = 0 ∧
      w.len 1 0 1 (by decide) = 1 ∧ w.len 0 1 2 (by decide) = 1 ∧
        w.len 1 1 2 (by decide) = 1 ∧
          ∀ x : Fin (w.len 0 0 2 (by decide)), (w.map 0 1 (by decide) 0 2 (by decide) x : ℕ) = 1 := by
  let P : Fin 2 → Fin 3 → ℕ := fun r i => if i = 0 then 0 else (r : ℕ) + ((i : ℕ) - 1)
  let L : Fin 2 → Fin 3 → Fin 3 → ℕ := fun r i j => P r j - P r i
  let v : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℕ → ℕ := fun r s i j x =>
    if i = 0 ∧ j ≠ 0 then x + ((s : ℕ) - r) else x
  have hP : ∀ r i j, i ≤ j → P r i ≤ P r j := by decide
  have hv : ∀ r s : Fin 2, r ≤ s → ∀ i j, i ≤ j → ∀ x : Fin (L r i j), v r s i j x < L s i j := by
    decide
  refine ⟨MonadModulesCell.mk
    (obj := fun _ => 1)
    (obj_monotone := monotone_const)
    (len := fun r i j _ => L r i j)
    (map := fun r s h i j h' => ⟨fun x => ⟨v r s i j x, hv r s h i j h' x⟩, fun x y hxy => by
      have hxy' : (x : ℕ) ≤ y := hxy
      simp only [v, Fin.mk_le_mk]
      split_ifs <;> omega⟩)
    (len_add := fun r i j k h h' => by
      have := hP r i j h
      have := hP r j k h'
      simp only [L]
      omega)
    (map_refl := fun r i j h x => Fin.ext (by simp [v]))
    (map_trans := fun r s t h h' i j hij x => Fin.ext (by
      change v r t i j x = v s t i j (v r s i j x)
      have : (r : ℕ) ≤ s := h
      have : (s : ℕ) ≤ t := h'
      simp only [v]
      split_ifs <;> omega))
    (map_fst := fun r s h i j k hij hjk x y e => by
      have hy : v r s i j x = v r s i k x := by revert x; revert r s i j k; decide
      change v r s i j x = v r s i k y
      rw [hy, e])
    (map_snd := fun r s h i j k hij hjk x y e => by
      have hy : v r s i k (L r i j + x) = L s i j + v r s j k x := by revert x; revert r s i j k; decide
      change v r s i k y = L s i j + v r s j k x
      rw [show (y : ℕ) = L r i j + x from e, hy])
    (first_pos := fun _ _ _ _ h => absurd h (by decide))
    (map_first := fun _ _ _ _ _ _ _ h => absurd h (by decide))
    (last_pos := fun _ _ _ _ _ h => absurd h (by decide))
    (map_last := fun _ _ _ _ _ _ _ _ h => absurd h (by decide))
    (two_le := fun _ _ _ _ h => absurd h (by decide))
    (len_idle := fun _ _ _ _ h => absurd rfl h), fun _ => rfl, rfl, rfl, rfl, rfl, fun x => ?_⟩
  have key : ∀ x : Fin (L 0 0 2), v 0 1 0 2 x = 1 := by decide
  exact key x

/-- A left module word composed with a right module word has both module letters. -/
theorem two_le_len (w : MonadModulesCell 2 0) (h₀ : w.obj 0 = 0) (h₂ : w.obj 2 = 2) :
    2 ≤ w.len 0 0 2 (by decide) :=
  w.two_le 0 0 2 _ h₀ h₂

/-- The cell of a chain of the bar index category goes from `0` to `2` through `n + 2` letters. -/
theorem bar_term {b : ℕ} (σ : ComposableArrows BarIndex b) (r : Fin (b + 1)) :
    (BarIndex.toModulesCell σ).obj 0 = 0 ∧ (BarIndex.toModulesCell σ).obj 1 = 2 ∧
      (BarIndex.toModulesCell σ).len r 0 1 (by decide) = (σ.obj r).n + 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The objects of the string `0, 1, …, 1, 2` of `n + 2` arrows. -/
def stringObj (n : ℕ) (i : Fin (n + 3)) : Fin 3 :=
  if i = 0 then 0 else if i = Fin.last (n + 2) then 2 else 1

/-- A left module arrow, `n` arrows of the monad and a right module arrow, one letter each. -/
def moduleString (n : ℕ) : MonadModulesCell (n + 2) 0 :=
  MonadModulesCell.mk
    (obj := stringObj n)
    (obj_monotone := fun i j h => by
      simp only [stringObj, Fin.ext_iff, Fin.val_zero, Fin.val_last, Fin.le_def] at h ⊢
      split_ifs <;> omega)
    (len := fun _ i j _ => (j : ℕ) - i)
    (map := fun _ _ _ _ _ _ => OrderHom.id)
    (len_add := fun _ i j k h h' => by
      have : (i : ℕ) ≤ j := h
      have : (j : ℕ) ≤ k := h'
      omega)
    (map_refl := fun _ _ _ _ _ => rfl)
    (map_trans := fun _ _ _ _ _ _ _ _ _ => rfl)
    (map_fst := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (map_snd := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (first_pos := fun _ i j h hi hj =>
      Nat.sub_pos_of_lt (lt_of_le_of_ne h fun e => hj (Fin.ext e ▸ hi)))
    (map_first := fun _ _ _ _ _ _ _ _ _ e => e)
    (last_pos := fun _ i j h hi hj =>
      Nat.sub_pos_of_lt (lt_of_le_of_ne h fun e => hi ((Fin.ext e : i = j) ▸ hj)))
    (map_last := fun _ _ _ _ _ _ _ _ _ e => e)
    (two_le := fun _ i j h hi hj => by
      have : (i : ℕ) ≤ j := h
      simp only [stringObj, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hi hj
      split_ifs at hi hj <;> omega)
    (len_idle := fun _ i j h hi e => by
      have : (i : ℕ) ≤ j := h
      simp only [stringObj, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hi e
      split_ifs at hi e <;> omega)

/-- The composite of the string is the cell of the term of index `n`. -/
theorem restrict_moduleString (n : ℕ) :
    MonadModulesCell.restrict (a := ⦋n + 2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
        (SimplexCategory.mkOfLe 0 (Fin.last (n + 2)) (Fin.zero_le _)) (𝟙 _) (moduleString n) =
      BarIndex.toModulesCell (ComposableArrows.mk₀ (show BarIndex from n)) := by
  refine MonadModulesCell.ext_of_val ?_ ?_ ?_
  · funext i
    fin_cases i
    · rfl
    · change stringObj n (Fin.last (n + 2)) = 2
      simp [stringObj, Fin.ext_iff]
  · funext r i j h
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      first | rfl | (exact absurd h (by decide)) | simp [MonadModulesCell.len_self]
  · intro r s h i j h' x y e
    obtain rfl : r = s := Subsingleton.elim (α := Fin 1) r s
    rw [MonadModulesCell.map_refl, MonadModulesCell.map_refl]
    exact e

/-- Lurie's step maps: the strings of single letters of the walking modules are the steps
`f : [a] ⟶ [2]` that stand still at `1` alone, so the letters are the colours `m₀₁`, `a₁`, `m₁₂`
of the operad of two bimodules with trivial outer algebras. -/
theorem exists_string_iff_isStep {a : ℕ} (f : ⦋a⦌ ⟶ ⦋2⦌) :
    (∃ w : MonadModulesCell a 0, (∀ i, w.obj i = f.toOrderHom i) ∧
        ∀ i : Fin a, w.len 0 i.castSucc i.succ i.castSucc_lt_succ.le = 1) ↔
      SimplexCategory.IsStep (op (Arrow.mk f)) ∧
        ∀ i : Fin a, f.toOrderHom i.castSucc = f.toOrderHom i.succ →
          (f.toOrderHom i.castSucc : ℕ) = 1 := by
  constructor
  · rintro ⟨w, ho, hl⟩
    refine ⟨fun i => ?_, fun i e => ?_⟩
    · change (f.toOrderHom i.succ : ℕ) ≤ f.toOrderHom i.castSucc + 1
      by_contra hlt
      have h3 : (f.toOrderHom i.succ : ℕ) < 3 := (f.toOrderHom i.succ).isLt
      have h1 : 2 ≤ w.len 0 i.castSucc i.succ i.castSucc_lt_succ.le :=
        w.two_le _ _ _ _ (Fin.ext (by rw [ho]; simp; omega))
          (Fin.ext (by rw [ho]; simp; omega))
      rw [hl] at h1
      omega
    · by_contra hne
      have h0 := w.len_idle 0 i.castSucc i.succ i.castSucc_lt_succ.le
        (fun h => hne (by rw [← ho, h]; rfl)) (by rw [ho, ho, e])
      rw [hl] at h0
      omega
  · rintro ⟨hs, hi⟩
    have hs' : ∀ i : Fin a, (f.toOrderHom i.succ : ℕ) ≤ f.toOrderHom i.castSucc + 1 := hs
    have hmono : ∀ i j : Fin (a + 1), i ≤ j → (f.toOrderHom i : ℕ) ≤ f.toOrderHom j :=
      fun i j h => f.toOrderHom.monotone h
    have hstep : ∀ i j : Fin (a + 1), i ≤ j →
        (f.toOrderHom j : ℕ) ≤ f.toOrderHom i + (j - i : ℕ) := by
      intro i j
      induction j using Fin.induction with
      | zero => intro h; rw [Fin.le_zero_iff.1 h]; omega
      | succ j ih =>
        intro h
        rcases h.lt_or_eq with h' | h'
        · have := ih (Fin.le_castSucc_iff.2 h')
          have := hs' j
          have : (i : ℕ) ≤ j := Fin.le_castSucc_iff.2 h'
          simp only [Fin.val_succ, Fin.val_castSucc] at *
          omega
        · subst h'; omega
    have hstill : ∀ i j : Fin (a + 1), i ≤ j → (i : ℕ) ≠ j →
        f.toOrderHom i = f.toOrderHom j → (f.toOrderHom i : ℕ) = 1 := by
      intro i j h hne e
      have hia : (i : ℕ) < a := by have := j.isLt; have : (i : ℕ) ≤ j := h; omega
      have h₁ := hmono i (Fin.succ ⟨i, hia⟩) (by simp [Fin.le_def])
      have h₂ := hmono (Fin.succ ⟨i, hia⟩) j (by simp [Fin.le_def]; have : (i : ℕ) ≤ j := h; omega)
      rw [← e] at h₂
      exact hi ⟨i, hia⟩ (Fin.ext (le_antisymm h₁ h₂))
    refine ⟨MonadModulesCell.mk
      (obj := fun i => f.toOrderHom i)
      (obj_monotone := f.toOrderHom.monotone)
      (len := fun _ i j _ => (j : ℕ) - i)
      (map := fun _ _ _ _ _ _ => OrderHom.id)
      (len_add := fun _ i j k h h' => by
        have : (i : ℕ) ≤ j := h
        have : (j : ℕ) ≤ k := h'
        omega)
      (map_refl := fun _ _ _ _ _ => rfl)
      (map_trans := fun _ _ _ _ _ _ _ _ _ => rfl)
      (map_fst := fun _ _ _ _ _ _ _ _ _ _ e => e)
      (map_snd := fun _ _ _ _ _ _ _ _ _ _ e => e)
      (first_pos := fun _ i j h hi' hj =>
        Nat.sub_pos_of_lt (lt_of_le_of_ne h fun e => hj (Fin.ext e ▸ hi')))
      (map_first := fun _ _ _ _ _ _ _ _ _ e => e)
      (last_pos := fun _ i j h hi' hj =>
        Nat.sub_pos_of_lt (lt_of_le_of_ne h fun e => hi' ((Fin.ext e : i = j) ▸ hj)))
      (map_last := fun _ _ _ _ _ _ _ _ _ e => e)
      (two_le := fun _ i j h hi' hj => by
        have := hstep i j h
        have h0 : (f.toOrderHom i : ℕ) = 0 := by rw [hi']; rfl
        have h2 : (f.toOrderHom j : ℕ) = 2 := by rw [hj]; rfl
        omega)
      (len_idle := fun _ i j h hi' e => by
        by_contra hne
        refine hi' (Fin.ext ?_)
        exact hstill i j h (by omega) e), fun i => rfl, fun i => by simp [Fin.val_succ]⟩

/-- In the walking adjunction there is a 2-cell from a word of two letters to the identity of
`2`. -/
theorem exists_counit :
    ∃ w : FreeAdjunctionCell 1 1, w.obj 0 = 2 ∧ w.obj 1 = 2 ∧
      w.len 0 0 1 (by decide) = 2 ∧ w.len 1 0 1 (by decide) = 1 :=
  ⟨FreeAdjunctionCell.mk
    (obj := fun _ => 2)
    (obj_ne_zero := fun _ => by decide)
    (len := fun r i j _ => if i < j then 2 - (r : ℕ) else 1)
    (map := fun r s h i j h' => ⟨fun x => ⟨min (x : ℕ) ((if i < j then 2 - (s : ℕ) else 1) - 1),
      by have := s.isLt; split_ifs <;> omega⟩, fun _ _ hxy => by
        simp only [Fin.mk_le_mk]; omega⟩)
    (len_self := fun _ _ => by simp)
    (len_add := fun r i j k h h' => by
      fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (map_refl := fun r i j h x => Fin.ext (by
      have := x.isLt
      change min (x : ℕ) ((if i < j then 2 - (r : ℕ) else 1) - 1) = x
      omega))
    (map_trans := fun r s t h h' i j hij x => Fin.ext (by
      have : (s : ℕ) ≤ t := h'
      change min (x : ℕ) ((if i < j then 2 - (t : ℕ) else 1) - 1) =
        min (min (x : ℕ) ((if i < j then 2 - (s : ℕ) else 1) - 1))
          ((if i < j then 2 - (t : ℕ) else 1) - 1)
      split_ifs <;> omega))
    (map_fst := fun r s h i j k hij hjk x y e => by
      have := x.isLt
      have := y.isLt
      fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | omega | (simp at hij hjk h x y e ⊢ <;> omega))
    (map_snd := fun r s h i j k hij hjk x y e => by
      have := x.isLt
      have := y.isLt
      fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp_all)
    (first_pos := fun r i j h _ => by have := r.isLt; split_ifs <;> omega)
    (map_first := fun r s h i j hij x _ e => by simp [e])
    (last_pos := fun r i j h _ => by have := r.isLt; split_ifs <;> omega)
    (map_last := fun r s h i j hij x _ e => by
      have : (r : ℕ) ≤ s := h
      have := s.isLt
      change min (x : ℕ) ((if i < j then 2 - (s : ℕ) else 1) - 1) + 1 =
        if i < j then 2 - (s : ℕ) else 1
      split_ifs at e ⊢ <;> omega), rfl, rfl, rfl, rfl⟩

/-- The walking adjunction has the string `1, 2, 1` of the two adjoints: their composite, the
monad, is one letter. -/
theorem exists_monad_string :
    ∃ w : FreeAdjunctionCell 2 0, w.obj = ![1, 2, 1] ∧ w.len 0 0 1 (by decide) = 1 ∧
      w.len 0 1 2 (by decide) = 1 ∧ w.len 0 0 2 (by decide) = 1 :=
  ⟨FreeAdjunctionCell.mk
    (obj := ![1, 2, 1])
    (obj_ne_zero := fun i => by fin_cases i <;> decide)
    (len := fun _ i j _ => if i = j ∧ i ≠ 1 then 0 else 1)
    (map := fun _ _ _ _ _ _ => OrderHom.id)
    (len_self := fun _ i => by fin_cases i <;> simp)
    (len_add := fun _ i j k h h' => by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (map_refl := fun _ _ _ _ _ => rfl)
    (map_trans := fun _ _ _ _ _ _ _ _ _ => rfl)
    (map_fst := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (map_snd := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (first_pos := fun _ i j h hi => by fin_cases i <;> fin_cases j <;> simp_all)
    (map_first := fun _ _ _ _ _ _ _ _ e => e)
    (last_pos := fun _ i j h hj => by fin_cases i <;> fin_cases j <;> simp_all)
    (map_last := fun _ _ _ _ _ _ _ _ e => e), rfl, rfl, rfl, rfl⟩

/-- The walking adjunction has the string `2, 1, 2` of the two adjoints: their composite, the
source of the counit, is two letters. -/
theorem exists_comonad_string :
    ∃ w : FreeAdjunctionCell 2 0, w.obj = ![2, 1, 2] ∧ w.len 0 0 1 (by decide) = 1 ∧
      w.len 0 1 2 (by decide) = 1 ∧ w.len 0 0 2 (by decide) = 2 :=
  ⟨FreeAdjunctionCell.mk
    (obj := ![2, 1, 2])
    (obj_ne_zero := fun i => by fin_cases i <;> decide)
    (len := fun _ i j _ => if i = j then (if i = 1 then 0 else 1) else
      if i = 0 ∧ j = 2 then 2 else 1)
    (map := fun _ _ _ _ _ _ => OrderHom.id)
    (len_self := fun _ i => by fin_cases i <;> simp)
    (len_add := fun _ i j k h h' => by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (map_refl := fun _ _ _ _ _ => rfl)
    (map_trans := fun _ _ _ _ _ _ _ _ _ => rfl)
    (map_fst := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (map_snd := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (first_pos := fun _ i j h hi => by fin_cases i <;> fin_cases j <;> simp_all)
    (map_first := fun _ _ _ _ _ _ _ _ e => e)
    (last_pos := fun _ i j h hj => by fin_cases i <;> fin_cases j <;> simp_all)
    (map_last := fun _ _ _ _ _ _ _ _ e => e), rfl, rfl, rfl, rfl⟩

/-- The unit whiskered with the left adjoint adds a letter before the marked one. -/
theorem unit_whisker_left (w : FreeAdjunctionCell 2 1) (h₁ : w.obj 1 = 1)
    (hr : w.len 0 0 1 (by decide) = 0) (hs : w.len 1 0 1 (by decide) = 1)
    (hr' : w.len 0 1 2 (by decide) = 1) (hs' : w.len 1 1 2 (by decide) = 1)
    (x : Fin (w.len 0 0 2 (by decide))) : (w.map 0 1 (by decide) 0 2 (by decide) x : ℕ) = 1 := by
  have e := w.len_add 0 0 1 2 (by decide) (by decide)
  have hx := x.isLt
  simp [h₁, hr, hr'] at e
  have k := w.map_snd 0 1 (by decide) 0 1 2 (by decide) (by decide) ⟨0, by omega⟩ x
    (by simp [h₁, hr]; omega)
  have := (w.map 0 1 (by decide) 1 2 (by decide) ⟨0, by omega⟩).isLt
  simp [h₁, hs] at k
  omega

/-- The triangle identity: the left adjoint goes to a word of two letters by the whiskered unit
and back by the whiskered counit, and the composite is the identity. -/
theorem exists_triangle :
    ∃ w : FreeAdjunctionCell 1 2, w.obj = ![1, 2] ∧ w.len 0 0 1 (by decide) = 1 ∧
      w.len 1 0 1 (by decide) = 2 ∧ w.len 2 0 1 (by decide) = 1 ∧
        (∀ x : Fin (w.len 0 0 1 (by decide)),
          (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = 1) ∧
        (∀ x : Fin (w.len 1 0 1 (by decide)),
          (w.map 1 2 (by decide) 0 1 (by decide) x : ℕ) = 0) ∧
          ∀ x : Fin (w.len 0 0 1 (by decide)),
            (w.map 0 2 (by decide) 0 1 (by decide) x : ℕ) = x := by
  let L : Fin 3 → Fin 2 → Fin 2 → ℕ := fun r i j =>
    if i = j then (i : ℕ) else if r = 1 then 2 else 1
  have hi : ∀ r i, L r i i = (i : ℕ) := fun r i => by simp [L]
  have hL : ∀ r i j, i ≠ j → L r i j = if r = 1 then 2 else 1 := fun r i j h => by simp [L, h]
  have hpair : ∀ i j : Fin 2, i ≤ j → i = j ∨ (i = 0 ∧ j = 1) := by decide
  have hchain : ∀ r s t : Fin 3, r ≤ s → s ≤ t → r = s ∨ s = t ∨ (r = 0 ∧ s = 1 ∧ t = 2) := by
    decide
  have hone : ∀ j : Fin 2, 1 ≤ j → j = 1 := by decide
  have hne : ∀ i : Fin 2, (![1, 2] : Fin 2 → Fin 3) i = 2 ↔ i = 1 := by decide
  have hv : ∀ r s i j (x : Fin (L r i j)), (x : ℕ) + L s i j - L r i j < L s i j := by
    intro r s i j x
    have hx := x.isLt
    by_cases h : i = j
    · subst h
      simp only [hi] at hx ⊢
      omega
    · simp only [hL _ _ _ h] at hx ⊢
      split_ifs at hx ⊢ <;> omega
  refine ⟨FreeAdjunctionCell.mk
    (obj := ![1, 2])
    (obj_ne_zero := fun i => by fin_cases i <;> decide)
    (len := fun r i j _ => L r i j)
    (map := fun r s _ i j _ => ⟨fun x => ⟨(x : ℕ) + L s i j - L r i j, hv r s i j x⟩,
      fun x y hxy => by
        have : (x : ℕ) ≤ y := hxy
        simp only [Fin.mk_le_mk]
        omega⟩)
    (len_self := fun r i => by fin_cases i <;> simp [hi])
    (len_add := fun r i j k h h' => ?_)
    (map_refl := fun r i j h x => Fin.ext ?_)
    (map_trans := fun r s t h h' i j hij x => Fin.ext ?_)
    (map_fst := fun r s h i j k hij hjk x y e => ?_)
    (map_snd := fun r s h i j k hij hjk x y e => ?_)
    (first_pos := fun r i j h hi' => ?_)
    (map_first := fun r s h i j hij x hi' e => ?_)
    (last_pos := fun r i j h hj => ?_)
    (map_last := fun r s h i j hij x hj e => ?_), rfl, rfl, rfl, rfl, fun x => ?_,
      fun x => ?_, fun x => ?_⟩
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · simp only [hi, hne, Fin.ext_iff, Fin.val_one]
      split_ifs <;> omega
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k h'
      · simp [hi]
      · exact absurd hf (by decide)
  · change (x : ℕ) + L r i j - L r i j = x
    omega
  · change (x : ℕ) + L t i j - L r i j = (x : ℕ) + L s i j - L r i j + L t i j - L s i j
    have hx : (x : ℕ) < L r i j := x.isLt
    have hst : r = s ∨ s = t ∨ (r = 0 ∧ s = 1 ∧ t = 2) :=
      hchain r s t h h'
    obtain rfl | rfl | ⟨rfl, rfl, rfl⟩ := hst
    · omega
    · have := hv r s i j x
      omega
    · obtain rfl | ⟨rfl, rfl⟩ := hpair i j hij
      · simp only [hi]; omega
      · simp [L]
  · change (x : ℕ) + L s i j - L r i j = (y : ℕ) + L s i k - L r i k
    have hx : (x : ℕ) < L r i j := x.isLt
    have hy : (y : ℕ) < L r i k := y.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j hij
    · obtain rfl | ⟨rfl, rfl⟩ := hpair i k hjk
      · rw [e]
      · simp [hi] at hx
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k hjk
      · rw [e]
      · exact absurd hf (by decide)
  · change (y : ℕ) + L s i k - L r i k + _ = L s i j + ((x : ℕ) + L s j k - L r j k)
    have hx : (x : ℕ) < L r j k := x.isLt
    have hy : (y : ℕ) < L r i k := y.isLt
    change (y : ℕ) + _ = L r i j + x at e
    simp only [hne] at e ⊢
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j hij
    · obtain rfl | ⟨rfl, rfl⟩ := hpair i k hjk
      · simp only [hi] at e hx hy ⊢
        omega
      · simp [hi] at e ⊢
        omega
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k hjk
      · simp [hi] at e hx ⊢
        have := hv r s 0 1 ⟨_, hy⟩
        simp only at this
        omega
      · exact absurd hf (by decide)
  · obtain rfl := (hne i).1 hi'
    obtain rfl := hone j h
    simp [hi]
  · obtain rfl := (hne i).1 hi'
    obtain rfl := hone j hij
    change (x : ℕ) + L s 1 1 - L r 1 1 = 0
    simp [hi]
  · obtain rfl := (hne j).1 hj
    obtain rfl | ⟨rfl, -⟩ := hpair i 1 h
    · simp [hi]
    · rw [hL r 0 1 (by decide)]
      split_ifs <;> omega
  · change (x : ℕ) + L s i j - L r i j + 1 = L s i j
    change (x : ℕ) + 1 = L r i j at e
    have := hv r s i j x
    omega
  · have hx : (x : ℕ) < L 0 0 1 := x.isLt
    change (x : ℕ) + L 1 0 1 - L 0 0 1 = 1
    simp [L] at hx ⊢
  · have hx : (x : ℕ) < L 1 0 1 := x.isLt
    change (x : ℕ) + L 2 0 1 - L 1 0 1 = 0
    simp [L] at hx ⊢
    omega
  · change (x : ℕ) + L 2 0 1 - L 0 0 1 = x
    simp [L]

/-- The monad of the walking adjunction has the same words. -/
theorem len_monadToAdjunction {a b : ℕ} (w : MonadModulesCell a b) (h : ∀ i, w.obj i = 1)
    (r : Fin (b + 1)) (i j : Fin (a + 1)) (hij : i ≤ j) :
    (MonadModulesCell.ofMonad w h).len r i j hij = w.len r i j hij :=
  rfl

/-- The left adjoint is one letter from `1` to `2`, and its source is `1`. -/
theorem leftAdjoint_values : FreeAdjunctionCell.leftAdjoint.obj 0 = 1 ∧
    FreeAdjunctionCell.leftAdjoint.obj 1 = 2 ∧
    FreeAdjunctionCell.leftAdjoint.len 0 0 1 (by decide) = 1 ∧
      FreeAdjunctionCell.leftAdjointSource.obj 0 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The morphisms of finite intervals, those of the bar index category among them, are the bounded
order homomorphisms of Mathlib. -/
theorem barIndexHom_equiv_boundedOrderHom (m n : ℕ) :
    ∃ e : BarIndex.Hom m n ≃ BoundedOrderHom (Fin (m + 1)) (Fin (n + 1)),
      ∀ f, (e f).toOrderHom = f.toOrderHom :=
  ⟨{ toFun := fun f => ⟨f.toOrderHom, f.map_last, f.map_first⟩
     invFun := fun g => ⟨g.toOrderHom, g.map_bot', g.map_top'⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- From the interval with one inner letter to that with none there are two morphisms, as there are
two points in the simplex of dimension one. -/
theorem natCard_barIndexHom_one_zero :
    Nat.card ((show BarIndex from (1 : ℕ)) ⟶ (show BarIndex from (0 : ℕ))) = 2 := by
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  let o : Fin 2 → (Fin 3 →o Fin 2) := fun b =>
    ⟨fun i => if i = 0 then 0 else if i = 2 then 1 else b, fun i j hij => by
      fin_cases i <;> fin_cases j <;> rcases h2 b with rfl | rfl <;> simp_all⟩
  let g : Fin 2 → ((show BarIndex from (1 : ℕ)) ⟶ (show BarIndex from (0 : ℕ))) :=
    fun b => ⟨o b, rfl, rfl⟩
  refine ((Nat.card_congr (Equiv.ofBijective g ⟨fun a b e => ?_, fun f => ⟨f.toOrderHom (1 : Fin 3),
    ?_⟩⟩)).symm).trans (Nat.card_fin 2)
  · exact congrArg (fun f : BarIndex.Hom _ _ => f.toOrderHom (1 : Fin 3)) e
  · refine BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun (i : Fin 3) => ?_))
    fin_cases i
    · exact f.map_first.symm
    · rfl
    · exact f.map_last.symm

/-- A monotone map counts how far an initial segment reaches. -/
theorem lt_card_filter_iff {a : ℕ} (P : Fin a → Prop) [DecidablePred P]
    (hP : ∀ i j : Fin a, i ≤ j → P j → P i) (i : Fin a) :
    (i : ℕ) < (Finset.univ.filter P).card ↔ P i := by
  constructor
  · intro h
    by_contra hi
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Iio.2 (lt_of_not_ge fun hix => hi (hP i x hix hx))
    have := Finset.card_le_card hsub
    simp only [Fin.card_Iio] at this
    omega
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_univ x, hP x i (Finset.mem_Iic.1 hx) hi⟩
    have := Finset.card_le_card hsub
    simp only [Fin.card_Iic] at this
    omega

/-- The interval map of a map of the simplex category. -/
def intervalMap {p q : ℕ} (f : Fin (p + 1) →o Fin (q + 1)) :
    (show BarIndex from q) ⟶ (show BarIndex from p) where
  toOrderHom :=
    ⟨fun j => ⟨(Finset.univ.filter fun i : Fin (p + 1) => (f i : ℕ) < j).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp [BarIndex.n]))⟩,
      fun j j' h => Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact lt_of_lt_of_le hi h⟩
  map_first := by simp
  map_last := by
    refine Fin.ext ?_
    have : (Finset.univ.filter fun i : Fin (p + 1) =>
        (f i : ℕ) < ((Fin.last (q + 1) : Fin (q + 2)) : ℕ)) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => (f i).isLt
    change (Finset.univ.filter fun i : Fin (p + 1) =>
      (f i : ℕ) < ((Fin.last (q + 1) : Fin (q + 2)) : ℕ)).card = p + 1
    rw [this, Finset.card_univ, Fintype.card_fin]

theorem lt_intervalMap {p q : ℕ} (f : Fin (p + 1) →o Fin (q + 1)) (i : Fin (p + 1))
    (j : Fin (q + 2)) : (i : ℕ) < ((intervalMap f).toOrderHom j : ℕ) ↔ (f i : ℕ) < j :=
  lt_card_filter_iff (fun k => (f k : ℕ) < j) (fun _ _ h h' => lt_of_le_of_lt (f.monotone h) h') i

/-- Interval maps are determined by the strict comparisons with the middle values. -/
theorem intervalHom_ext {X Y : BarIndex} {g g' : X ⟶ Y}
    (h : ∀ (i : Fin (Y.n + 1)) (j : Fin (X.n + 2)),
      (i : ℕ) < (g.toOrderHom j : ℕ) ↔ (i : ℕ) < (g'.toOrderHom j : ℕ)) : g = g' := by
  refine BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))
  have h₁ := (g.toOrderHom j).isLt
  have h₂ := (g'.toOrderHom j).isLt
  rcases lt_trichotomy (g.toOrderHom j : ℕ) (g'.toOrderHom j) with hl | hl | hl
  · have := (h ⟨(g.toOrderHom j : ℕ), by omega⟩ j).2 hl
    simp at this
  · exact hl
  · have := (h ⟨(g'.toOrderHom j : ℕ), by omega⟩ j).1 hl
    simp at this

/-- The functor from the opposite of the simplex category to the intervals. -/
def intervalFunctor : SimplexCategoryᵒᵖ ⥤ BarIndex where
  obj d := (show BarIndex from d.unop.len)
  map f := intervalMap f.unop.toOrderHom
  map_id _ := intervalHom_ext fun i j => lt_intervalMap _ i j
  map_comp f g := intervalHom_ext fun i j =>
    (lt_intervalMap _ i j).trans ((lt_intervalMap f.unop.toOrderHom _ j).symm.trans
      (lt_intervalMap g.unop.toOrderHom i _).symm)

instance : intervalFunctor.Faithful where
  map_injective {X Y} f g h := by
    apply Quiver.Hom.unop_inj
    ext i : 3
    refine Fin.ext ?_
    have key : ∀ j : Fin (X.unop.len + 2),
        (f.unop.toOrderHom i : ℕ) < j ↔ (g.unop.toOrderHom i : ℕ) < j := fun j => by
      rw [← lt_intervalMap, ← lt_intervalMap]
      exact iff_of_eq (congrArg (fun k : (show BarIndex from X.unop.len) ⟶
        (show BarIndex from Y.unop.len) => (i : ℕ) < (k.toOrderHom j : ℕ)) h)
    have hf := (f.unop.toOrderHom i).isLt
    have hg := (g.unop.toOrderHom i).isLt
    have h₁ := key ⟨(f.unop.toOrderHom i : ℕ) + 1, by omega⟩
    have h₂ := key ⟨(g.unop.toOrderHom i : ℕ) + 1, by omega⟩
    simp only [Nat.lt_succ_self, true_iff, iff_true] at h₁ h₂
    omega

instance : intervalFunctor.Full where
  map_surjective {X Y} g := by
    obtain ⟨⟨p⟩⟩ := X
    obtain ⟨⟨q⟩⟩ := Y
    have hP : ∀ i : Fin (q + 1), ∀ a b : Fin (p + 1), a ≤ b →
        (g.toOrderHom b.succ : ℕ) ≤ i → (g.toOrderHom a.succ : ℕ) ≤ i := fun i a b h h' =>
      le_trans (Fin.le_def.1 (g.toOrderHom.monotone (Fin.succ_le_succ_iff.2 h))) h'
    let c : Fin (q + 1) → ℕ := fun i =>
      (Finset.univ.filter fun a : Fin (p + 1) => (g.toOrderHom a.succ : ℕ) ≤ i).card
    have hc : ∀ (i : Fin (q + 1)) (a : Fin (p + 1)),
        (a : ℕ) < c i ↔ (g.toOrderHom a.succ : ℕ) ≤ i :=
      fun i a => lt_card_filter_iff _ (hP i) a
    have hlast : ∀ i, c i < p + 1 := fun i => by
      have := (hc i (Fin.last p)).not
      have hl : ((g.toOrderHom (Fin.last p).succ : Fin (q + 2)) : ℕ) = q + 1 :=
        congrArg Fin.val g.map_last
      have hi := i.isLt
      simp only [Fin.val_last] at this
      omega
    refine ⟨Quiver.Hom.op (show SimplexCategory.mk q ⟶ SimplexCategory.mk p from
      SimplexCategory.mkHom ⟨fun i => ⟨c i, hlast i⟩, fun i i' h => show c i ≤ c i' from
        Finset.card_le_card fun a ha => ?_⟩), ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.trans h
    · refine intervalHom_ext fun i j => (lt_intervalMap _ i j).trans ?_
      obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · have h0 : ((g.toOrderHom 0 : Fin (q + 2)) : ℕ) = 0 := congrArg Fin.val g.map_first
        simp [h0]
      · have := hc i a
        refine ⟨fun h => lt_of_not_ge fun hle => ?_, fun h => lt_of_not_ge fun hge => ?_⟩
        · have h' := this.2 hle
          change c i < (a : ℕ) + 1 at h
          omega
        · change (a : ℕ) + 1 ≤ c i at hge
          exact absurd (this.1 (by omega)) (not_le.2 h)

instance : intervalFunctor.EssSurj where
  mem_essImage n := ⟨op (SimplexCategory.mk n), ⟨Iso.refl _⟩⟩

/-- The index category of the bar resolution is the opposite of the simplex category. -/
theorem barIndex_equiv_simplexCategoryOp : Nonempty (SimplexCategoryᵒᵖ ≌ BarIndex) :=
  haveI : intervalFunctor.IsEquivalence := {}
  ⟨intervalFunctor.asEquivalence⟩

/-- The collapse of the interval of `n + 3` elements onto that of three, first to first, last to
last and every inner element to the middle, is a morphism of intervals, the only one that does
so, and it gives the objects along the string of the term `n`. -/
theorem existsUnique_collapse (n : ℕ) :
    ∃! f : (show BarIndex from n + 1) ⟶ (show BarIndex from (1 : ℕ)),
      ∀ i : Fin (n + 3), f.toOrderHom i = (moduleString n).obj i :=
  ⟨⟨⟨(moduleString n).obj, (moduleString n).obj_monotone⟩, rfl, by
      change stringObj n (Fin.last (n + 2)) = _
      simp [stringObj, Fin.ext_iff, BarIndex.n]⟩,
    fun _ => rfl, fun _ hf => BarIndex.Hom.ext (OrderHom.ext _ _ (funext hf))⟩

/-- An equivalence stays one when terminal objects are added. -/
def withTerminalEquiv {C D : Type*} [Category C] [Category D] (e : C ≌ D) :
    WithTerminal C ≌ WithTerminal D :=
  CategoryTheory.Equivalence.mk (WithTerminal.map e.functor) (WithTerminal.map e.inverse)
    ((WithTerminal.mapId C).symm ≪≫
      ⟨WithTerminal.map₂ e.unitIso.hom, WithTerminal.map₂ e.unitIso.inv,
        NatTrans.ext (funext fun x => WithTerminal.casesOn x e.unitIso.hom_inv_id_app rfl),
        NatTrans.ext (funext fun x => WithTerminal.casesOn x e.unitIso.inv_hom_id_app rfl)⟩ ≪≫
      WithTerminal.mapComp _ _)
    ((WithTerminal.mapComp _ _).symm ≪≫
      ⟨WithTerminal.map₂ e.counitIso.hom, WithTerminal.map₂ e.counitIso.inv,
        NatTrans.ext (funext fun x => WithTerminal.casesOn x e.counitIso.hom_inv_id_app rfl),
        NatTrans.ext (funext fun x => WithTerminal.casesOn x e.counitIso.inv_hom_id_app rfl)⟩ ≪≫
      WithTerminal.mapId D)

/-- With the interval of one point added as terminal object, the intervals are the opposite of the
augmented simplex category; this is the shape of the cocones. -/
theorem withTerminal_barIndex_equiv_augmented :
    Nonempty (AugmentedSimplexCategoryᵒᵖ ≌ WithTerminal BarIndex) :=
  barIndex_equiv_simplexCategoryOp.map fun e =>
    (WithInitial.opEquiv SimplexCategory).trans (withTerminalEquiv e)

/-- The interval of one point, which is no object of the bar index category, is terminal among
the intervals: every interval with distinct ends collapses onto it in one way, and it has no map
back. -/
theorem onePoint_terminal (X : BarIndex) :
    Nonempty (Unique (BoundedOrderHom (Fin (X.n + 2)) (Fin 1))) ∧
      IsEmpty (BoundedOrderHom (Fin 1) (Fin (X.n + 2))) := by
  refine ⟨⟨⟨⟨⟨OrderHom.const _ 0, rfl, rfl⟩⟩,
    fun g => DFunLike.ext _ _ fun i => Subsingleton.elim _ _⟩⟩, ⟨fun g => ?_⟩⟩
  have h : (⊥ : Fin (X.n + 2)) = ⊤ :=
    g.map_bot'.symm.trans ((congrArg g (Subsingleton.elim (⊥ : Fin 1) ⊤)).trans g.map_top')
  exact absurd (congrArg Fin.val h) (by rw [bot_eq_zero, Fin.top_eq_last]; simp)

/-- All finite intervals, the interval of one letter among them: `points` is one less than the
number of letters. -/
structure Interval where
  /-- One less than the number of letters. -/
  points : ℕ

/-- Finite intervals with their morphisms. -/
instance : SmallCategory Interval where
  Hom a b := BarIndex.Hom a.points b.points
  id _ := ⟨OrderHom.id, rfl, rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom,
    by simp [f.map_first, g.map_first], by simp [f.map_last, g.map_last]⟩

/-- The interval of one letter receives exactly one morphism from each interval and sends none to
an interval with distinct ends. -/
theorem onePoint_morphisms (m : ℕ) :
    Nonempty (Unique (BarIndex.Hom m 0)) ∧ IsEmpty (BarIndex.Hom 0 (m + 1)) :=
  ⟨⟨⟨⟨⟨OrderHom.const _ 0, rfl, rfl⟩⟩,
      fun _ => BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))⟩⟩,
    ⟨fun g => absurd (congrArg Fin.val (g.map_first.symm.trans g.map_last)) (by simp)⟩⟩

/-- The interval of one letter is terminal. -/
def onePointTerminal : Limits.IsTerminal (⟨0⟩ : Interval) :=
  Limits.IsTerminal.ofUniqueHom (fun a => (⟨OrderHom.const _ 0, rfl, rfl⟩ : BarIndex.Hom a.points 0))
    fun _ _ => BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- The bar index category among all intervals: those with distinct ends. -/
def barToInterval : BarIndex ⥤ Interval where
  obj X := ⟨X.n + 1⟩
  map f := f

/-- The intervals of the cocone shape: the added object is the interval of one letter. -/
def coneToInterval : WithTerminal BarIndex ⥤ Interval :=
  WithTerminal.liftToTerminal barToInterval onePointTerminal

instance : coneToInterval.Faithful where
  map_injective {X Y} f g h := by
    cases X <;> cases Y
    · exact h
    · exact WithTerminal.starTerminal.hom_ext f g
    · exact PEmpty.elim f
    · exact WithTerminal.starTerminal.hom_ext f g

instance : coneToInterval.Full where
  map_surjective {X Y} g := by
    cases X <;> cases Y
    · exact ⟨g, rfl⟩
    · exact ⟨WithTerminal.starTerminal.from _, onePointTerminal.hom_ext _ _⟩
    · rename_i y
      exact ((onePoint_morphisms y.n).2.false g).elim
    · exact ⟨WithTerminal.starTerminal.from _, onePointTerminal.hom_ext _ _⟩

instance : coneToInterval.EssSurj where
  mem_essImage Y := by
    obtain ⟨_ | k⟩ := Y
    · exact ⟨WithTerminal.star, ⟨Iso.refl _⟩⟩
    · exact ⟨WithTerminal.of (show BarIndex from k), ⟨Iso.refl _⟩⟩

/-- The finite intervals, that of one letter included, with all their morphisms are the opposite of
the augmented simplex category; the bar index category is the full part with distinct ends, and
the interval of one letter is the object `[-1]`. -/
theorem interval_equiv_augmented : Nonempty (AugmentedSimplexCategoryᵒᵖ ≌ Interval) :=
  haveI : coneToInterval.IsEquivalence := {}
  withTerminal_barIndex_equiv_augmented.map fun e => e.trans coneToInterval.asEquivalence

/-- The padded map of `[0] ⋆ [m] ⋆ [0]` to `[0] ⋆ [n] ⋆ [0]`. -/
def paddedMap {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 3) →o Fin (n + 3) :=
  ⟨Fin.cases 0 (Fin.lastCases (Fin.last (n + 2)) fun k => (φ k).castSucc.succ), fun i j hij => by
    beta_reduce
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cases_zero]
      exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j =>
        rw [Fin.cases_succ, Fin.cases_succ]
        cases j using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last]
          exact Fin.le_last _
        | cast j =>
          cases i using Fin.lastCases with
          | last =>
            have := j.isLt
            simp [Fin.le_def] at hij
            omega
          | cast i =>
            rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
            exact Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 (φ.monotone
              (Fin.castSucc_le_castSucc_iff.1 (Fin.succ_le_succ_iff.1 hij))))⟩

/-- An element of `[0] ⋆ [m] ⋆ [0]` is an end or comes from `[m]`. -/
theorem padded_cases {m : ℕ} (i : Fin (m + 3)) :
    i = 0 ∨ i = Fin.last (m + 2) ∨ ∃ k : Fin (m + 1), i = k.castSucc.succ := by
  cases i using Fin.cases with
  | zero => exact .inl rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast k => exact .inr (.inr ⟨k, rfl⟩)

/-- The padded map keeps the ends and is the map itself between them. -/
theorem paddedMap_values {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    paddedMap φ 0 = 0 ∧ paddedMap φ (Fin.last (m + 2)) = Fin.last (n + 2) ∧
      ∀ k, paddedMap φ k.castSucc.succ = (φ k).castSucc.succ := by
  refine ⟨rfl, ?_, fun k => ?_⟩
  · change Fin.cases (motive := fun _ => Fin (n + 3)) 0
      (Fin.lastCases (Fin.last (n + 2)) fun k => (φ k).castSucc.succ) (Fin.last (m + 1)).succ = _
    rw [Fin.cases_succ, Fin.lastCases_last]
  · change Fin.cases (motive := fun _ => Fin (n + 3)) 0
      (Fin.lastCases (Fin.last (n + 2)) fun k => (φ k).castSucc.succ) k.castSucc.succ = _
    rw [Fin.cases_succ, Fin.lastCases_castSucc]

/-- The collapse sends the ends to the ends and all between to the middle. -/
theorem stringObj_values (n : ℕ) :
    stringObj n 0 = 0 ∧ stringObj n (Fin.last (n + 2)) = 2 ∧
      ∀ k : Fin (n + 1), stringObj n k.castSucc.succ = 1 :=
  ⟨rfl, by simp [stringObj, Fin.ext_iff], fun k => by
    have := k.isLt
    rw [stringObj, if_neg (Fin.succ_ne_zero _), if_neg fun h => absurd (congrArg Fin.val h)
      (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega)]⟩

/-- The collapse of `[n + 2]` onto `[2]`, an object of the category of arrows. -/
abbrev collapseMap (n : ℕ) : Arrow SimplexCategory :=
  Arrow.mk (SimplexCategory.mkHom ⟨(moduleString n).obj, (moduleString n).obj_monotone⟩ :
    ⦋n + 2⦌ ⟶ ⦋2⦌)

/-- Lurie's functor from the opposite of the simplex category to the step maps: `[n]` goes to the
collapse of `[n + 2]` onto `[2]`. -/
def stepOfBar : SimplexCategoryᵒᵖ ⥤ SimplexCategory.Step where
  obj d := ⟨op (collapseMap d.unop.len), fun i => by
    change (stringObj d.unop.len i.succ : ℕ) ≤ stringObj d.unop.len i.castSucc + 1
    have := i.isLt
    simp only [stringObj, Fin.ext_iff, Fin.val_zero, Fin.val_last, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> simp <;> omega⟩
  map {d e} f := ObjectProperty.homMk (Arrow.homMk (f := collapseMap e.unop.len)
    (g := collapseMap d.unop.len)
    (SimplexCategory.mkHom (paddedMap f.unop.toOrderHom)) (𝟙 ⦋2⦌) (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun (i : Fin (e.unop.len + 3)) => by
        change stringObj d.unop.len (paddedMap f.unop.toOrderHom i) = stringObj e.unop.len i
        obtain ⟨p₀, p₁, p⟩ := paddedMap_values f.unop.toOrderHom
        obtain ⟨s₀, s₁, sk⟩ := stringObj_values d.unop.len
        obtain ⟨t₀, t₁, tk⟩ := stringObj_values e.unop.len
        rcases padded_cases i with rfl | rfl | ⟨k, rfl⟩
        exacts [(congrArg _ p₀).trans (s₀.trans t₀.symm),
          (congrArg _ p₁).trans (s₁.trans t₁.symm), (congrArg _ (p k)).trans ((sk _).trans (tk k).symm)])))).op
  map_id d := by
    refine ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (Arrow.hom_ext _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (i : Fin (d.unop.len + 3)) => ?_)))
      rfl))
    change paddedMap OrderHom.id i = i
    obtain ⟨p₀, p₁, p⟩ := paddedMap_values (OrderHom.id (α := Fin (d.unop.len + 1)))
    rcases padded_cases i with rfl | rfl | ⟨k, rfl⟩
    exacts [p₀, p₁, p k]
  map_comp {c d e} f g := by
    refine ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (Arrow.hom_ext _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (i : Fin (e.unop.len + 3)) => ?_)))
      rfl))
    change paddedMap (f.unop.toOrderHom.comp g.unop.toOrderHom) i =
      paddedMap f.unop.toOrderHom (paddedMap g.unop.toOrderHom i)
    obtain ⟨a₀, a₁, a⟩ := paddedMap_values f.unop.toOrderHom
    obtain ⟨b₀, b₁, b⟩ := paddedMap_values g.unop.toOrderHom
    obtain ⟨p₀, p₁, p⟩ := paddedMap_values (f.unop.toOrderHom.comp g.unop.toOrderHom)
    rcases padded_cases i with rfl | rfl | ⟨k, rfl⟩
    exacts [p₀.trans (a₀.symm.trans (congrArg _ b₀.symm)),
      p₁.trans (a₁.symm.trans (congrArg _ b₁.symm)),
      (p k).trans ((a _).symm.trans (congrArg _ (b k).symm))]

/-- The image of `[-1]`: the identity of `[1]`. -/
def stepEdge : SimplexCategory.Step :=
  ⟨op (Arrow.mk (𝟙 ⦋1⦌)), fun i => by
    change ((i.succ : Fin 2) : ℕ) ≤ (i.castSucc : Fin 2) + 1
    simp⟩

/-- The structure map of `[n] ⟶ [-1]`: the two ends, `{0, n + 2}` over `{0, 2}`. -/
def toStepEdge (d : SimplexCategoryᵒᵖ) : stepOfBar.obj d ⟶ stepEdge :=
  ObjectProperty.homMk (Arrow.homMk (f := Arrow.mk (𝟙 ⦋1⦌)) (g := collapseMap d.unop.len)
    (SimplexCategory.mkOfLe 0 (Fin.last (d.unop.len + 2)) (Fin.zero_le _))
    (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => by
        fin_cases i
        · rfl
        · change stringObj d.unop.len (Fin.last _) = (2 : Fin 3)
          simp [stringObj, Fin.ext_iff])))).op

/-- The functor of the bar construction extends to the augmented shape, with `[-1]` at the
identity of `[1]`: the cocone shape of the bar index category carries Lurie's extension. -/
theorem exists_augmented_stepOfBar :
    ∃ P : WithTerminal BarIndex ⥤ SimplexCategory.Step,
      P.obj WithTerminal.star = stepEdge ∧
        Nonempty (intervalFunctor ⋙ WithTerminal.incl ⋙ P ≅ stepOfBar) := by
  have : intervalFunctor.IsEquivalence := {}
  let L : WithTerminal SimplexCategoryᵒᵖ ⥤ SimplexCategory.Step :=
    WithTerminal.lift stepOfBar toStepEdge fun c d f =>
      ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (Arrow.hom_ext _ _
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          fin_cases i
          · exact (paddedMap_values f.unop.toOrderHom).1
          · exact (paddedMap_values f.unop.toOrderHom).2.1))) (Category.comp_id _)))
  exact ⟨WithTerminal.map intervalFunctor.asEquivalence.inverse ⋙ L, rfl,
    ⟨Functor.isoWhiskerRight intervalFunctor.asEquivalence.unitIso.symm stepOfBar⟩⟩

/-- A face or degeneracy of the bar index category is read letter by letter, in the same order: the
map of the cell of a chain is the map of the chain. -/
theorem toModulesCell_map {b : ℕ} (σ : ComposableArrows BarIndex b)
    (r s : Fin (b + 1)) (h : r ≤ s) (x : Fin ((σ.obj r).n + 2)) :
    ((BarIndex.toModulesCell σ).map r s h 0 1 (by decide) x : ℕ) =
      (σ.map (homOfLE h)).toOrderHom x :=
  rfl

/-- Equal cells have maps with equal values. -/
theorem map_val_congr {a b : ℕ} {w w' : MonadModulesCell a b} (e : w = w')
    (r s : Fin (b + 1)) (h : r ≤ s) (i j : Fin (a + 1)) (h' : i ≤ j)
    (x : Fin (w.len r i j h')) (y : Fin (w'.len r i j h')) (hxy : (x : ℕ) = y) :
    (w.map r s h i j h' x : ℕ) = w'.map r s h i j h' y := by
  subst e
  rw [Fin.ext hxy]

/-- The chains of the bar index category are all the cells from `0` to `2` of first index `1`. -/
theorem bijective_toModulesCell (b : ℕ) : Function.Bijective fun σ : ComposableArrows BarIndex b =>
    (⟨BarIndex.toModulesCell σ, rfl, rfl⟩ :
      {w : MonadModulesCell 1 b // w.obj 0 = 0 ∧ w.obj 1 = 2}) := by
  constructor
  · intro σ σ' h
    have e : BarIndex.toModulesCell σ = BarIndex.toModulesCell σ' := congrArg Subtype.val h
    have ho : σ.obj = σ'.obj := funext fun r =>
      Nat.add_right_cancel (congrArg (fun w : MonadModulesCell 1 b => w.len r 0 1 (by decide)) e :)
    obtain ⟨o, m, hid, hcomp⟩ := σ
    obtain ⟨o', m', hid', hcomp'⟩ := σ'
    obtain rfl : o = o' := ho
    congr 2
    funext r s f
    refine BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    have hr : (o r).n + 2 = if (0 : Fin 2) < 1 then (o r).n + 2 else 0 := rfl
    exact map_val_congr e r s f.le 0 1 (by decide) (Fin.cast hr x) (Fin.cast hr x) rfl
  · rintro ⟨w, h₀, h₁⟩
    have hl : ∀ r, (w.len r 0 1 (by decide) - 2) + 2 = w.len r 0 1 (by decide) := fun r =>
      Nat.sub_add_cancel (w.two_le r 0 1 _ h₀ h₁)
    let σ : ComposableArrows BarIndex b :=
      { obj := fun r => (show BarIndex from w.len r 0 1 (by decide) - 2)
        map := fun {r s} f =>
          ({ toOrderHom :=
              ⟨fun x => Fin.cast (hl s).symm (w.map r s f.le 0 1 (by decide) (Fin.cast (hl r) x)),
                fun x y h => (w.map r s f.le 0 1 (by decide)).monotone h⟩
             map_first := Fin.ext (w.map_first r s f.le 0 1 _ (Fin.cast (hl r) 0)
              h₀ (by rw [h₁]; decide) rfl)
             map_last := Fin.ext (Nat.add_right_cancel ((w.map_last r s f.le 0 1 _
              (Fin.cast (hl r) (Fin.last _)) (by rw [h₀]; decide) h₁
              (hl r)).trans (hl s).symm)) } :
            BarIndex.Hom _ _)
        map_id := fun r => BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x =>
          Fin.ext (congrArg (fun z : Fin (w.len r 0 1 _) => (z : ℕ))
            (w.map_refl r 0 1 _ (Fin.cast (hl r) x)) :)))
        map_comp := fun {r s t} f g => BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x =>
          Fin.ext (congrArg (fun z : Fin (w.len t 0 1 _) => (z : ℕ))
            (w.map_trans r s t f.le g.le 0 1 _ (Fin.cast (hl r) x)) :))) }
    refine ⟨σ, Subtype.ext (MonadModulesCell.ext_of_val (funext fun i => ?_)
      (funext fun r => funext fun i => funext fun j => funext fun h => ?_) ?_)⟩
    · fin_cases i
      · exact h₀.symm
      · exact h₁.symm
    · fin_cases i <;> fin_cases j
      · exact (w.len_self r 0).symm
      · exact hl r
      · exact absurd h (by decide)
      · exact (w.len_self r 1).symm
    · intro r s h i j h' x y e
      fin_cases i <;> fin_cases j
      · exact x.elim0
      · exact congrArg (fun z => (w.map r s h 0 1 h' z : ℕ)) (Fin.ext e)
      · exact absurd h' (by decide)
      · exact x.elim0

/-- A string of two arrows of the adjunction is determined by its arrows: composition of
words and of their maps is one operation. -/
theorem adjunction_ext_of_spine {b : ℕ} {w w' : FreeAdjunctionCell 2 b} (ho : w.obj = w'.obj)
    (h₁ : ∀ r, w.len r 0 1 (by decide) = w'.len r 0 1 (by decide))
    (h₂ : ∀ r, w.len r 1 2 (by decide) = w'.len r 1 2 (by decide))
    (m₁ : ∀ r s h (x : Fin (w.len r 0 1 (by decide))) (y : Fin (w'.len r 0 1 (by decide))),
      (x : ℕ) = y → (w.map r s h 0 1 (by decide) x : ℕ) = w'.map r s h 0 1 (by decide) y)
    (m₂ : ∀ r s h (x : Fin (w.len r 1 2 (by decide))) (y : Fin (w'.len r 1 2 (by decide))),
      (x : ℕ) = y → (w.map r s h 1 2 (by decide) x : ℕ) = w'.map r s h 1 2 (by decide) y) :
    w = w' := by
  have hs : ∀ r (i : Fin 3), w.len r i i le_rfl = w'.len r i i le_rfl := fun r i => by
    rw [w.len_self, w'.len_self, ho]
  have h02 : ∀ r, w.len r 0 2 (by decide) = w'.len r 0 2 (by decide) := fun r => by
    have e := w.len_add r 0 1 2 (by decide) (by decide)
    have e' := w'.len_add r 0 1 2 (by decide) (by decide)
    rw [h₁, h₂, ho] at e
    omega
  refine FreeAdjunctionCell.ext_of_val ho (funext fun r => funext fun i => funext fun j => funext
    fun h => ?_)
    fun r s h i j h' x y e => ?_
  · fin_cases i <;> fin_cases j
    all_goals first | (exact hs r _) | (exact h₁ r) | (exact h₂ r) | (exact h02 r) | (exact absurd h (by decide))
  · have idle : ∀ (i : Fin 3) (x : Fin (w.len r i i le_rfl)) (y : Fin (w'.len r i i le_rfl)),
        (x : ℕ) = y → (w.map r s h i i le_rfl x : ℕ) = w'.map r s h i i le_rfl y := fun i x y e => by
      have := (w.map r s h i i le_rfl x).isLt
      have := (w'.map r s h i i le_rfl y).isLt
      have e₁ := w.len_self s i
      have e₂ := w'.len_self s i
      split_ifs at e₁ e₂ <;> omega
    have whole : ∀ (x : Fin (w.len r 0 2 (by decide))) (y : Fin (w'.len r 0 2 (by decide))),
        (x : ℕ) = y → (w.map r s h 0 2 (by decide) x : ℕ) = w'.map r s h 0 2 (by decide) y := by
      intro x y e
      have e' := w.len_add r 0 1 2 (by decide) (by decide)
      by_cases hx : (x : ℕ) < w.len r 0 1 (by decide)
      · rw [← w.map_fst r s h 0 1 2 (by decide) (by decide) ⟨x, hx⟩ x rfl,
          ← w'.map_fst r s h 0 1 2 (by decide) (by decide) ⟨y, by rw [← h₁, ← e]; exact hx⟩ y rfl]
        exact m₁ r s h _ _ e
      · let d : ℕ := if w.obj 1 = 2 then 1 else 0
        have hd : (x : ℕ) + d - w.len r 0 1 (by decide) < w.len r 1 2 (by decide) := by
          have := x.isLt
          simp only [d] at e' ⊢
          omega
        have k := w.map_snd r s h 0 1 2 (by decide) (by decide) ⟨_, hd⟩ x
          (by simp only [d]; omega)
        have k' := w'.map_snd r s h 0 1 2 (by decide) (by decide)
          ⟨_, lt_of_lt_of_eq hd (h₂ r)⟩ y (by rw [← h₁, ← ho]; simp only [d]; omega)
        have := m₂ r s h ⟨_, hd⟩ ⟨_, lt_of_lt_of_eq hd (h₂ r)⟩ rfl
        rw [h₁, ho] at k
        omega
    fin_cases i <;> fin_cases j
    all_goals
      first
        | exact idle _ x y e
        | exact m₁ r s h x y e
        | exact m₂ r s h x y e
        | exact whole x y e
        | exact absurd h' (by decide)

/-- A string of two arrows of the modules is determined by its arrows. -/
theorem module_ext_of_spine {b : ℕ} {w w' : MonadModulesCell 2 b} (ho : w.obj = w'.obj)
    (h₁ : ∀ r, w.len r 0 1 (by decide) = w'.len r 0 1 (by decide))
    (h₂ : ∀ r, w.len r 1 2 (by decide) = w'.len r 1 2 (by decide))
    (m₁ : ∀ r s h (x : Fin (w.len r 0 1 (by decide))) (y : Fin (w'.len r 0 1 (by decide))),
      (x : ℕ) = y → (w.map r s h 0 1 (by decide) x : ℕ) = w'.map r s h 0 1 (by decide) y)
    (m₂ : ∀ r s h (x : Fin (w.len r 1 2 (by decide))) (y : Fin (w'.len r 1 2 (by decide))),
      (x : ℕ) = y → (w.map r s h 1 2 (by decide) x : ℕ) = w'.map r s h 1 2 (by decide) y) :
    w = w' := by
  have hs : ∀ r (i : Fin 3), w.len r i i le_rfl = w'.len r i i le_rfl := fun r i => by
    rw [w.len_self, w'.len_self]
  have h02 : ∀ r, w.len r 0 2 (by decide) = w'.len r 0 2 (by decide) := fun r => by
    have e := w.len_add r 0 1 2 (by decide) (by decide)
    have e' := w'.len_add r 0 1 2 (by decide) (by decide)
    rw [h₁, h₂] at e
    omega
  refine MonadModulesCell.ext_of_val ho (funext fun r => funext fun i => funext fun j => funext fun
    h => ?_)
    fun r s h i j h' x y e => ?_
  · fin_cases i <;> fin_cases j
    all_goals first | (exact hs r _) | (exact h₁ r) | (exact h₂ r) | (exact h02 r) | (exact absurd h (by decide))
  · have idle : ∀ (i : Fin 3) (x : Fin (w.len r i i le_rfl)) (y : Fin (w'.len r i i le_rfl)),
        (x : ℕ) = y → (w.map r s h i i le_rfl x : ℕ) = w'.map r s h i i le_rfl y := fun i x y e => by
      have := (w.map r s h i i le_rfl x).isLt
      have := (w'.map r s h i i le_rfl y).isLt
      have e₁ := w.len_self s i
      have e₂ := w'.len_self s i
      omega
    have whole : ∀ (x : Fin (w.len r 0 2 (by decide))) (y : Fin (w'.len r 0 2 (by decide))),
        (x : ℕ) = y → (w.map r s h 0 2 (by decide) x : ℕ) = w'.map r s h 0 2 (by decide) y := by
      intro x y e
      have e' := w.len_add r 0 1 2 (by decide) (by decide)
      by_cases hx : (x : ℕ) < w.len r 0 1 (by decide)
      · rw [← w.map_fst r s h 0 1 2 (by decide) (by decide) ⟨x, hx⟩ x rfl,
          ← w'.map_fst r s h 0 1 2 (by decide) (by decide) ⟨y, by rw [← h₁, ← e]; exact hx⟩ y rfl]
        exact m₁ r s h _ _ e
      · have hd : (x : ℕ) - w.len r 0 1 (by decide) < w.len r 1 2 (by decide) := by
          have := x.isLt
          omega
        have k := w.map_snd r s h 0 1 2 (by decide) (by decide) ⟨_, hd⟩ x
          (by simp only; omega)
        have k' := w'.map_snd r s h 0 1 2 (by decide) (by decide)
          ⟨_, lt_of_lt_of_eq hd (h₂ r)⟩ y (by rw [← h₁]; simp only; omega)
        have := m₂ r s h ⟨_, hd⟩ ⟨_, lt_of_lt_of_eq hd (h₂ r)⟩ rfl
        rw [h₁] at k
        omega
    fin_cases i <;> fin_cases j
    all_goals
      first
        | exact idle _ x y e
        | exact m₁ r s h x y e
        | exact m₂ r s h x y e
        | exact whole x y e
        | exact absurd h' (by decide)

/-- A cell of the adjunction is determined by its objects, its words and the maps between
neighbouring words: the maps of a chain of 2-morphisms are the composites of its steps. -/
theorem adjunction_ext_of_steps {a b : ℕ} {w w' : FreeAdjunctionCell a b} (ho : w.obj = w'.obj)
    (hl : w.len = w'.len)
    (hm : ∀ (r : Fin b) i j h (x : Fin (w.len r.castSucc i j h))
      (y : Fin (w'.len r.castSucc i j h)), (x : ℕ) = y →
        (w.map r.castSucc r.succ r.castSucc_lt_succ.le i j h x : ℕ) =
          w'.map r.castSucc r.succ r.castSucc_lt_succ.le i j h y) :
    w = w' := by
  refine FreeAdjunctionCell.ext_of_val ho hl fun r s => ?_
  induction s using Fin.induction with
  | zero =>
    intro h i j h' x y e
    obtain rfl : r = 0 := le_antisymm h (Fin.zero_le r)
    rw [w.map_refl, w'.map_refl, e]
  | succ s ih =>
    intro h i j h' x y e
    obtain rfl | hlt := h.eq_or_lt
    · rw [w.map_refl, w'.map_refl, e]
    · have hs : r ≤ s.castSucc := Fin.le_castSucc_iff.2 hlt
      rw [w.map_trans r s.castSucc s.succ hs s.castSucc_lt_succ.le,
        w'.map_trans r s.castSucc s.succ hs s.castSucc_lt_succ.le]
      exact hm s i j h' _ _ (ih hs i j h' x y e)

/-- A monotone map that keeps the marked letters is a 2-cell between two words over one arrow of
the adjunction. -/
theorem exists_adjunction_cell (s t : Fin 3) (hs0 : s ≠ 0) (ht0 : t ≠ 0) {m n : ℕ}
    (f : Fin m →o Fin n)
    (hs : s = 2 → 0 < m ∧ 0 < n ∧ ∀ x : Fin m, (x : ℕ) = 0 → (f x : ℕ) = 0)
    (ht : t = 2 → 0 < m ∧ 0 < n ∧ ∀ x : Fin m, (x : ℕ) + 1 = m → (f x : ℕ) + 1 = n) :
    ∃ w : FreeAdjunctionCell 1 1, w.obj 0 = s ∧ w.obj 1 = t ∧ w.len 0 0 1 (by decide) = m ∧
      w.len 1 0 1 (by decide) = n ∧ ∀ (x : Fin (w.len 0 0 1 (by decide))) (y : Fin m),
        (x : ℕ) = y → (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = f y := by
  let o : Fin 2 → Fin 3 := fun i => if i = 0 then s else t
  let L : Fin 2 → Fin 2 → Fin 2 → ℕ := fun r i j =>
    if i < j then (if r = 0 then m else n) else if o i = 2 then 1 else 0
  let v : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℕ → ℕ := fun r r' i j x =>
    if i < j ∧ r < r' then (if h : x < m then (f ⟨x, h⟩ : ℕ) else 0) else x
  have ho0 : ∀ i, o i ≠ 0 := fun i => by
    simp only [o]
    split_ifs
    exacts [hs0, ht0]
  have hL : ∀ r i, L r i i = if o i = 2 then 1 else 0 := fun r i => by simp [L]
  have hvi : ∀ r r' i (x : ℕ), v r r' i i x = x := fun r r' i x => by simp [v]
  have hpair : ∀ i j : Fin 2, i ≤ j → i = j ∨ (i = 0 ∧ j = 1) := by decide
  have hr : ∀ r r' : Fin 2, r ≤ r' → r = r' ∨ (r = 0 ∧ r' = 1) := by decide
  have hv : ∀ r r', r ≤ r' → ∀ i j, i ≤ j → ∀ x : Fin (L r i j), v r r' i j x < L r' i j := by
    intro r r' h i j h' x
    have hx := x.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j h'
    · rw [hvi]
      exact hx.trans_eq ((hL r i).trans (hL r' i).symm)
    · obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
      · simp [v]
      · have hx' : (x : ℕ) < m := x.isLt
        simp [v, L, hx']
  have hmono : ∀ r r', r ≤ r' → ∀ i j, i ≤ j → ∀ x y : Fin (L r i j), x ≤ y →
      v r r' i j x ≤ v r r' i j y := by
    intro r r' h i j h' x y hxy
    have hx := x.isLt
    have hy := y.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j h'
    · rw [hvi, hvi]
      exact hxy
    · obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
      · simpa [v] using hxy
      · have hx' : (x : ℕ) < m := x.isLt
        have hy' : (y : ℕ) < m := y.isLt
        simp only [v, show (0 : Fin 2) < 1 by decide, and_self, if_true, hx', hy', dite_true]
        exact Fin.le_def.1 (f.monotone (show (⟨x, hx'⟩ : Fin m) ≤ ⟨y, hy'⟩ from hxy))
  have hfirst : ∀ r r', r ≤ r' → ∀ i j, i ≤ j → o i = 2 → 0 < L r i j → v r r' i j 0 = 0 := by
    intro r r' h i j h' hi' hpos
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j h'
    · rw [hvi]
    · obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
      · simp [v]
      · simp [L] at hpos
        simp [v, hpos, (hs hi').2.2 ⟨0, hpos⟩ rfl]
  have hlast : ∀ r r', r ≤ r' → ∀ i j, i ≤ j → o j = 2 →
      ∀ x, x + 1 = L r i j → v r r' i j x + 1 = L r' i j := by
    intro r r' h i j h' hj' x hx
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j h'
    · rw [hvi, hx, hL, hL]
    · obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
      · simpa [v] using hx
      · simp [L] at hx ⊢
        simp [v, show x < m by omega, (ht hj').2.2 ⟨x, by omega⟩ hx]
  refine ⟨FreeAdjunctionCell.mk
    (obj := o)
    (obj_ne_zero := ho0)
    (len := fun r i j _ => L r i j)
    (map := fun r r' h i j h' => ⟨fun x => ⟨v r r' i j x, hv r r' h i j h' x⟩,
      fun x y hxy => hmono r r' h i j h' x y hxy⟩)
    (len_self := fun r i => hL r i)
    (len_add := fun r i j k h h' => ?_)
    (map_refl := fun r i j h x => ?_)
    (map_trans := fun r r' r'' h h' i j hij x => ?_)
    (map_fst := fun r r' h i j k hij hjk x y e => ?_)
    (map_snd := fun r r' h i j k hij hjk x y e => ?_)
    (first_pos := fun r i j h hi' => ?_)
    (map_first := fun r r' h i j hij x hi' e => ?_)
    (last_pos := fun r i j h hj' => ?_)
    (map_last := fun r r' h i j hij x hj' e => ?_), rfl, rfl, rfl, rfl, fun x y e => ?_⟩
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · simp only [hL]
      omega
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k h'
      · simp only [hL]
      · exact absurd hf (by decide)
  · exact Fin.ext (by simp [v])
  · refine Fin.ext ?_
    change v r r'' i j x = v r' r'' i j (v r r' i j x)
    obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
    · simp [v]
    · obtain rfl | ⟨hf, rfl⟩ := hr 1 r'' h'
      · simp [v]
      · exact absurd hf (by decide)
  · change v r r' i j x = v r r' i k y
    have hx : (x : ℕ) < L r i j := x.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j hij
    · replace hx := hx.trans_eq (hL r i)
      split_ifs at hx with hg
      · have hx0 : (x : ℕ) = 0 := by omega
        rw [hvi, ← e, hx0, hfirst r r' h i k hjk hg
          (by have hy : (y : ℕ) < L r i k := y.isLt; omega)]
      · omega
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k hjk
      · rw [e]
      · exact absurd hf (by decide)
  · change v r r' i k y + _ = L r' i j + v r r' j k x
    have hx : (x : ℕ) < L r j k := x.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j hij
    · rw [hL] at e ⊢
      rw [show (y : ℕ) = x by omega]
      omega
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k hjk
      · replace hx := hx.trans_eq (hL r 1)
        rw [hvi]
        split_ifs at hx e ⊢ with hg
        · have hx0 : (x : ℕ) = 0 := by omega
          have := hlast r r' h 0 1 hij hg y (by omega)
          omega
        · omega
      · exact absurd hf (by decide)
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · rw [hL, if_pos hi']
      exact Nat.one_pos
    · have := hs hi'
      simp only [L, show (0 : Fin 2) < 1 by decide, if_true]
      split_ifs
      exacts [this.1, this.2.1]
  · change v r r' i j x = 0
    rw [e]
    exact hfirst r r' h i j hij hi' (lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · rw [hL, if_pos hj']
      exact Nat.one_pos
    · have := ht hj'
      simp only [L, show (0 : Fin 2) < 1 by decide, if_true]
      split_ifs
      exacts [this.1, this.2.1]
  · exact hlast r r' h i j hij hj' x e
  · change v 0 1 0 1 x = f y
    simp [v, e]

/-- A monotone map that keeps the marked letters is a 2-cell between two words over one arrow of
the modules. -/
theorem exists_module_cell (s t : Fin 3) (hle : s ≤ t) {m n : ℕ}
    (f : Fin m →o Fin n)
    (hs : s = 0 → t ≠ 0 → 0 < m ∧ 0 < n ∧ ∀ x : Fin m, (x : ℕ) = 0 → (f x : ℕ) = 0)
    (ht : s ≠ 2 → t = 2 → 0 < m ∧ 0 < n ∧ ∀ x : Fin m, (x : ℕ) + 1 = m → (f x : ℕ) + 1 = n)
    (h02 : s = 0 → t = 2 → 2 ≤ m ∧ 2 ≤ n) (hi : s ≠ 1 → s = t → m = 0 ∧ n = 0) :
    ∃ w : MonadModulesCell 1 1, w.obj 0 = s ∧ w.obj 1 = t ∧ w.len 0 0 1 (by decide) = m ∧
      w.len 1 0 1 (by decide) = n ∧ ∀ (x : Fin (w.len 0 0 1 (by decide))) (y : Fin m),
        (x : ℕ) = y → (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = f y := by
  let o : Fin 2 → Fin 3 := fun i => if i = 0 then s else t
  let L : Fin 2 → Fin 2 → Fin 2 → ℕ := fun r i j =>
    if i < j then (if r = 0 then m else n) else 0
  let v : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℕ → ℕ := fun r r' i j x =>
    if i < j ∧ r < r' then (if h : x < m then (f ⟨x, h⟩ : ℕ) else 0) else x
  have hL : ∀ r i, L r i i = 0 := fun r i => by simp [L]
  have hvi : ∀ r r' i (x : ℕ), v r r' i i x = x := fun r r' i x => by simp [v]
  have hpair : ∀ i j : Fin 2, i ≤ j → i = j ∨ (i = 0 ∧ j = 1) := by decide
  have hr : ∀ r r' : Fin 2, r ≤ r' → r = r' ∨ (r = 0 ∧ r' = 1) := by decide
  have hv : ∀ r r', r ≤ r' → ∀ i j, i ≤ j → ∀ x : Fin (L r i j), v r r' i j x < L r' i j := by
    intro r r' h i j h' x
    have hx := x.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j h'
    · rw [hvi]
      exact hx.trans_eq ((hL r i).trans (hL r' i).symm)
    · obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
      · simp [v]
      · have hx' : (x : ℕ) < m := x.isLt
        simp [v, L, hx']
  have hmono : ∀ r r', r ≤ r' → ∀ i j, i ≤ j → ∀ x y : Fin (L r i j), x ≤ y →
      v r r' i j x ≤ v r r' i j y := by
    intro r r' h i j h' x y hxy
    have hx := x.isLt
    have hy := y.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j h'
    · rw [hvi, hvi]
      exact hxy
    · obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
      · simpa [v] using hxy
      · have hx' : (x : ℕ) < m := x.isLt
        have hy' : (y : ℕ) < m := y.isLt
        simp only [v, show (0 : Fin 2) < 1 by decide, and_self, if_true, hx', hy', dite_true]
        exact Fin.le_def.1 (f.monotone (show (⟨x, hx'⟩ : Fin m) ≤ ⟨y, hy'⟩ from hxy))
  have hfirst : ∀ r r', r ≤ r' → ∀ i j, i ≤ j → o i = 0 → o j ≠ 0 → 0 < L r i j → v r r' i j 0 = 0
    := by
    intro r r' h i j h' hi' hne hpos
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j h'
    · rw [hvi]
    · obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
      · simp [v]
      · simp [L] at hpos
        simp [v, hpos, (hs hi' hne).2.2 ⟨0, hpos⟩ rfl]
  have hlast : ∀ r r', r ≤ r' → ∀ i j, i ≤ j → o i ≠ 2 → o j = 2 →
      ∀ x, x + 1 = L r i j → v r r' i j x + 1 = L r' i j := by
    intro r r' h i j h' hne hj' x hx
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j h'
    · rw [hvi, hx, hL, hL]
    · obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
      · simpa [v] using hx
      · simp [L] at hx ⊢
        simp [v, show x < m by omega, (ht hne hj').2.2 ⟨x, by omega⟩ hx]
  refine ⟨MonadModulesCell.mk
    (obj := o)
    (obj_monotone := fun i j h => ?_)
    (len := fun r i j _ => L r i j)
    (map := fun r r' h i j h' => ⟨fun x => ⟨v r r' i j x, hv r r' h i j h' x⟩,
      fun x y hxy => hmono r r' h i j h' x y hxy⟩)
    (len_add := fun r i j k h h' => ?_)
    (map_refl := fun r i j h x => ?_)
    (map_trans := fun r r' r'' h h' i j hij x => ?_)
    (map_fst := fun r r' h i j k hij hjk x y e => ?_)
    (map_snd := fun r r' h i j k hij hjk x y e => ?_)
    (first_pos := fun r i j h hi' hne => ?_)
    (map_first := fun r r' h i j hij x hi' hne e => ?_)
    (last_pos := fun r i j h hne hj' => ?_)
    (map_last := fun r r' h i j hij x hne hj' e => ?_)
    (two_le := fun r i j h hi' hj' => ?_)
    (len_idle := fun r i j h hi' e => ?_), rfl, rfl, rfl, rfl, fun x y e => ?_⟩
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · exact le_rfl
    · exact hle
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · simp only [hL]
      omega
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k h'
      · simp only [hL, add_zero]
      · exact absurd hf (by decide)
  · exact Fin.ext (by simp [v])
  · refine Fin.ext ?_
    change v r r'' i j x = v r' r'' i j (v r r' i j x)
    obtain rfl | ⟨rfl, rfl⟩ := hr r r' h
    · simp [v]
    · obtain rfl | ⟨hf, rfl⟩ := hr 1 r'' h'
      · simp [v]
      · exact absurd hf (by decide)
  · change v r r' i j x = v r r' i k y
    have hx : (x : ℕ) < L r i j := x.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j hij
    · exact absurd (hx.trans_eq (hL r i)) (Nat.not_lt_zero _)
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k hjk
      · rw [e]
      · exact absurd hf (by decide)
  · change v r r' i k y = L r' i j + v r r' j k x
    have hx : (x : ℕ) < L r j k := x.isLt
    obtain rfl | ⟨rfl, rfl⟩ := hpair i j hij
    · rw [hL] at e ⊢
      rw [show (y : ℕ) = x by omega]
      omega
    · obtain rfl | ⟨hf, rfl⟩ := hpair (1 : Fin 2) k hjk
      · exact absurd (hx.trans_eq (hL r 1)) (Nat.not_lt_zero _)
      · exact absurd hf (by decide)
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · exact absurd hi' hne
    · have := hs hi' hne
      simp only [L, show (0 : Fin 2) < 1 by decide, if_true]
      split_ifs
      exacts [this.1, this.2.1]
  · change v r r' i j x = 0
    rw [e]
    exact hfirst r r' h i j hij hi' hne (lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · exact absurd hj' hne
    · have := ht hne hj'
      simp only [L, show (0 : Fin 2) < 1 by decide, if_true]
      split_ifs
      exacts [this.1, this.2.1]
  · exact hlast r r' h i j hij hne hj' x e
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · exact absurd (hi'.symm.trans hj') (by decide)
    · have := h02 hi' hj'
      simp only [L, show (0 : Fin 2) < 1 by decide, if_true]
      split_ifs
      exacts [this.1, this.2]
  · obtain rfl | ⟨rfl, rfl⟩ := hpair i j h
    · exact hL r i
    · have := hi hi' e
      simp only [L, show (0 : Fin 2) < 1 by decide, if_true]
      split_ifs
      exacts [this.1, this.2]
  · change v 0 1 0 1 x = f y
    simp [v, e]

/-- The 2-cells between words of the monad are all the monotone maps, as in the augmented simplex
category. -/
theorem exists_monad_cell {m n : ℕ} (f : Fin m →o Fin n) :
    ∃ w : MonadModulesCell 1 1, w.obj 0 = 1 ∧ w.obj 1 = 1 ∧ w.len 0 0 1 (by decide) = m ∧
      w.len 1 0 1 (by decide) = n ∧ ∀ (x : Fin (w.len 0 0 1 (by decide))) (y : Fin m),
        (x : ℕ) = y → (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = f y :=
  exists_module_cell 1 1 le_rfl f (fun h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun h => absurd h (by decide)) fun h => absurd rfl h

/-- The 2-cells between endomorphism words of the right end of the adjunction are all the monotone
maps of nonempty intervals that keep both ends: a composite of `m` adjoint pairs has `m + 1`
letters. -/
theorem exists_interval_cell {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (h₀ : f 0 = 0)
    (h₁ : f (Fin.last m) = Fin.last n) :
    ∃ w : FreeAdjunctionCell 1 1, w.obj 0 = 2 ∧ w.obj 1 = 2 ∧ w.len 0 0 1 (by decide) = m + 1 ∧
      w.len 1 0 1 (by decide) = n + 1 ∧ ∀ (x : Fin (w.len 0 0 1 (by decide))) (y : Fin (m + 1)),
        (x : ℕ) = y → (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = f y :=
  exists_adjunction_cell 2 2 (by decide) (by decide) f
    (fun _ => ⟨by omega, by omega, fun x e => by
      rw [show x = 0 from Fin.ext e, h₀]; rfl⟩)
    fun _ => ⟨by omega, by omega, fun x e => by
      rw [show x = Fin.last m from Fin.ext (by simp only [Fin.val_last]; omega), h₁]; rfl⟩

/-- The 2-cells between words from the left object to the right end of the adjunction are all the
monotone maps that keep the last letter. -/
theorem exists_left_cell {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (h₁ : f (Fin.last m) = Fin.last n) :
    ∃ w : FreeAdjunctionCell 1 1, w.obj 0 = 1 ∧ w.obj 1 = 2 ∧ w.len 0 0 1 (by decide) = m + 1 ∧
      w.len 1 0 1 (by decide) = n + 1 ∧ ∀ (x : Fin (w.len 0 0 1 (by decide))) (y : Fin (m + 1)),
        (x : ℕ) = y → (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = f y :=
  exists_adjunction_cell 1 2 (by decide) (by decide) f (fun h => absurd h (by decide))
    fun _ => ⟨by omega, by omega, fun x e => by
      rw [show x = Fin.last m from Fin.ext (by simp only [Fin.val_last]; omega), h₁]; rfl⟩

/-- The arrows of the walking modules: from `1` to `1` the words `Tⁿ`, out of `0` and into `2` the
words with the letter of the module, and nothing but identities at both ends. -/
theorem exists_module_word_iff (s t : Fin 3) (n : ℕ) :
    (∃ w : MonadModulesCell 1 0, w.obj 0 = s ∧ w.obj 1 = t ∧ w.len 0 0 1 (by decide) = n) ↔
      (s = 1 ∧ t = 1) ∨ (s = 0 ∧ t = 1 ∧ 1 ≤ n) ∨ (s = 1 ∧ t = 2 ∧ 1 ≤ n) ∨
        (s = 0 ∧ t = 2 ∧ 2 ≤ n) ∨ (s = t ∧ s ≠ 1 ∧ n = 0) := by
  constructor
  · rintro ⟨w, rfl, rfl, rfl⟩
    have hm := w.obj_monotone (Fin.zero_le (1 : Fin 2))
    have h₁ := w.first_pos 0 0 1 (by decide)
    have h₂ := w.last_pos 0 0 1 (by decide)
    have h₃ := w.two_le 0 0 1 (by decide)
    have h₄ := w.len_idle 0 0 1 (by decide)
    generalize w.obj 0 = s at *
    generalize w.obj 1 = t at *
    fin_cases s <;> fin_cases t <;> simp_all <;> omega
  · intro h
    obtain ⟨w, hs, ht, hw, -⟩ := exists_module_cell s t (by omega) (OrderHom.id (α := Fin n))
      (by rintro rfl hne; exact ⟨by omega, by omega, fun _ e => e⟩)
      (by rintro hne rfl; exact ⟨by omega, by omega, fun _ e => e⟩)
      (by rintro rfl rfl; exact ⟨by omega, by omega⟩) (by omega)
    exact ⟨w.restrict (a := ⦋1⦌) (b := ⦋1⦌) (a' := ⦋1⦌) (b' := ⦋0⦌) (𝟙 _)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0), hs, ht, hw⟩

/-- The arrows of the walking adjunction: its objects are `1` and `2`, and only between copies of
`1` there is an empty word. -/
theorem exists_adjunction_word_iff (s t : Fin 3) (n : ℕ) :
    (∃ w : FreeAdjunctionCell 1 0, w.obj 0 = s ∧ w.obj 1 = t ∧ w.len 0 0 1 (by decide) = n) ↔
      s ≠ 0 ∧ t ≠ 0 ∧ (s = 1 ∧ t = 1 ∨ 1 ≤ n) := by
  constructor
  · rintro ⟨w, rfl, rfl, rfl⟩
    have h₀ := w.obj_ne_zero 0
    have h₁ := w.obj_ne_zero 1
    have h₂ := w.first_pos 0 0 1 (by decide)
    have h₃ := w.last_pos 0 0 1 (by decide)
    refine ⟨h₀, h₁, ?_⟩
    omega
  · rintro ⟨hs, ht, h⟩
    obtain ⟨w, hs, ht, hw, -⟩ := exists_adjunction_cell s t hs ht (OrderHom.id (α := Fin n))
      (by rintro rfl; exact ⟨by omega, by omega, fun _ e => e⟩)
      (by rintro rfl; exact ⟨by omega, by omega, fun _ e => e⟩)
    exact ⟨w.restrict (a := ⦋1⦌) (b := ⦋1⦌) (a' := ⦋1⦌) (b' := ⦋0⦌) (𝟙 _)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0), hs, ht, hw⟩

end HigherFusion.BarShapeTests
