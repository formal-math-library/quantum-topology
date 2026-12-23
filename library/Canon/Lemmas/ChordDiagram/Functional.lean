/-
Linear functionals on the spaces of chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.Splice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.IntervalCases

/-!
# Linear functionals on the spaces of chord diagrams

In a four-term combination the moving foot stays on one circle in the first two diagrams and on
one circle in the last two.  Hence a function of Gauss codes that does not see the order of the
letters in each word, and not their names, induces a linear functional on the space of chord
diagrams.  Such functionals tell classes of diagrams apart: by the numbers of feet on the
circles, and, in the unframed space, for the diagrams none of whose chords has both feet on one
circle.

## Main results

* `ChordDiagram.Space.exists_linearMap_of_code`,
  `ChordDiagram.ReducedSpace.exists_linearMap_of_code`, and the same with `of_perm`: the
  functional of a function of Gauss codes.
* `ChordDiagram.Space.exists_linearMap_of_feet`: any function of the numbers of feet on the
  circles is a functional on the space of chord diagrams.
* `ChordDiagram.ReducedSpace.exists_linearMap_of_feet`: the same on the unframed space, on the
  diagrams whose chords all join two different circles.
* `ChordDiagram.ReducedSpace.exists_linearMap_cross`, `ChordDiagram.Space.exists_linearMap_cross`:
  the functional that is one at the diagram of two crossing chords on a given circle and zero at
  every other diagram; in particular that diagram is not zero in the unframed space.
* `ChordDiagram.ReducedSpace.exists_addMonoidHom_of_rat`,
  `ChordDiagram.ReducedSpace.coeff_mem_range_of_linearIndependent`: change of coefficients from
  the rational numbers, and rational combinations of diagrams have rational coefficients in
  every linearly independent family of diagrams; the same for framed diagrams, with `Space` in
  place of `ReducedSpace`.
-/

namespace ChordDiagram

open Finsupp

variable {k : ℕ} (R : Type*) [CommRing R]

/-- Moving a new letter one place to the right in a word rearranges the family of words. -/
theorem insertAt_perm_insertAt_succ (w : Fin k → List ℕ) (c : Fin k) {i a : ℕ} (b : ℕ)
    (hi : (w c)[i]? = some a) (c' : Fin k) :
    (insertAt w c i b c').Perm (insertAt w c (i + 1) b c') := by
  unfold insertAt
  by_cases hc : c' = c
  · subst hc
    rw [Function.update_self, Function.update_self]
    have hlt : i < (w c').length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.mp hge)] at hi
      exact Option.some_ne_none a hi.symm
    exact (List.perm_insertIdx b (w c') hlt.le).trans (List.perm_insertIdx b (w c') hlt).symm
  · rw [Function.update_of_ne hc, Function.update_of_ne hc]

/-- A function of Gauss codes that does not change when the words are rotated or when the
letters are renamed injectively, and whose alternating sum over the four codes of every
four-term combination vanishes, induces a linear functional on the space of chord diagrams,
whose value at the class of a diagram is the value of the function at any Gauss code of the
diagram. -/
theorem Space.exists_linearMap_of_code (f : (Fin k → List ℕ) → R)
    (hrot : ∀ (w : Fin k → List ℕ) (r : Fin k → ℕ), f (fun c => (w c).rotate (r c)) = f w)
    (hmap : ∀ (w : Fin k → List ℕ) (g : ℕ → ℕ),
      (∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) → f (fun c => (w c).map g) = f w)
    (h4 : ∀ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ),
      (w c₁)[i₁]? = some a → (w c₂)[i₂]? = some a → (c₁, i₁) ≠ (c₂, i₂) →
        f (insertAt w c₁ i₁ b) - f (insertAt w c₁ (i₁ + 1) b)
          + f (insertAt w c₂ i₂ b) - f (insertAt w c₂ (i₂ + 1) b) = 0) :
    ∃ ε : Space R k →ₗ[R] R, ∀ (w : Fin k → List ℕ) (h : IsCode w),
      ε (Space.of R (OnCircles.mk w h)) = f w := by
  have hlift : ∀ (w : Fin k → List ℕ) (h : IsCode w),
      OnCircles.lift f (OnCircles.mk w h) = f w := fun w h =>
    OnCircles.lift_mk f (fun w r _ => hrot w r) (fun w g _ hg => hmap w g hg) h
  have hker : fourTerm R k ≤ LinearMap.ker (Finsupp.lift R R (OnCircles k) (OnCircles.lift f)) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul, hlift]
    exact h4 w a b c₁ c₂ i₁ i₂ ha₁ ha₂ hne
  refine ⟨(fourTerm R k).liftQ _ hker, fun w h => ?_⟩
  unfold Space.of
  erw [Submodule.liftQ_apply]
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, hlift]

/-- A function of Gauss codes that does not change when the words are rotated or when the
letters are renamed injectively, whose alternating sum over the four codes of every four-term
combination vanishes, and that vanishes on the codes with a word `a s a v` in which every letter
of the stretch `s` occurs twice in `s`, induces a linear functional on the space of unframed
chord diagrams, whose value at the class of a diagram is the value of the function at any Gauss
code of the diagram. -/
theorem ReducedSpace.exists_linearMap_of_code (f : (Fin k → List ℕ) → R)
    (hrot : ∀ (w : Fin k → List ℕ) (r : Fin k → ℕ), f (fun c => (w c).rotate (r c)) = f w)
    (hmap : ∀ (w : Fin k → List ℕ) (g : ℕ → ℕ),
      (∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) → f (fun c => (w c).map g) = f w)
    (h4 : ∀ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ),
      (w c₁)[i₁]? = some a → (w c₂)[i₂]? = some a → (c₁, i₁) ≠ (c₂, i₂) →
        f (insertAt w c₁ i₁ b) - f (insertAt w c₁ (i₁ + 1) b)
          + f (insertAt w c₂ i₂ b) - f (insertAt w c₂ (i₂ + 1) b) = 0)
    (h1 : ∀ (w : Fin k → List ℕ) (c : Fin k) (a : ℕ) (s v : List ℕ),
      w c = a :: (s ++ a :: v) → (∀ x ∈ s, s.count x = 2) → f w = 0) :
    ∃ ε : ReducedSpace R k →ₗ[R] R, ∀ (w : Fin k → List ℕ) (h : IsCode w),
      ε (ReducedSpace.of R (OnCircles.mk w h)) = f w := by
  have hlift : ∀ (w : Fin k → List ℕ) (h : IsCode w),
      OnCircles.lift f (OnCircles.mk w h) = f w := fun w h =>
    OnCircles.lift_mk f (fun w r _ => hrot w r) (fun w g _ hg => hmap w g hg) h
  have hker : fourTerm R k ⊔ oneTerm R k
      ≤ LinearMap.ker (Finsupp.lift R R (OnCircles k) (OnCircles.lift f)) := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
        one_smul, hlift]
      exact h4 w a b c₁ c₂ i₁ i₂ ha₁ ha₂ hne
    · rintro x ⟨D, hD, rfl⟩
      obtain ⟨w, hw, c, a, s, v, hshape, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.mp hD
      obtain ⟨hwc, rfl⟩ := OnCircles.exists_mk_of_mem hw
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, hlift]
      exact h1 w c a s v hshape hs
  refine ⟨(fourTerm R k ⊔ oneTerm R k).liftQ _ hker, fun w h => ?_⟩
  unfold ReducedSpace.of
  erw [Submodule.liftQ_apply]
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, hlift]

/-- A function of Gauss codes that does not change when the letters of each word are rearranged
or when the letters are renamed injectively induces a linear functional on the space of chord
diagrams, whose value at the class of a diagram is the value of the function at any Gauss code
of the diagram. -/
theorem Space.exists_linearMap_of_perm (f : (Fin k → List ℕ) → R)
    (hperm : ∀ w w' : Fin k → List ℕ, (∀ c, (w c).Perm (w' c)) → f w = f w')
    (hmap : ∀ (w : Fin k → List ℕ) (g : ℕ → ℕ),
      (∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) → f (fun c => (w c).map g) = f w) :
    ∃ ε : Space R k →ₗ[R] R, ∀ (w : Fin k → List ℕ) (h : IsCode w),
      ε (Space.of R (OnCircles.mk w h)) = f w := by
  refine Space.exists_linearMap_of_code R f
    (fun w r => hperm _ _ fun c => List.rotate_perm _ _) hmap ?_
  intro w a b c₁ c₂ i₁ i₂ ha₁ ha₂ _
  rw [hperm _ _ (insertAt_perm_insertAt_succ w c₁ b ha₁),
    hperm _ _ (insertAt_perm_insertAt_succ w c₂ b ha₂)]
  abel

/-- A function of Gauss codes that does not change when the letters of each word are rearranged
or when the letters are renamed injectively, and that vanishes on the codes in which some letter
occurs twice in one word, induces a linear functional on the space of unframed chord diagrams,
whose value at the class of a diagram is the value of the function at any Gauss code of the
diagram. -/
theorem ReducedSpace.exists_linearMap_of_perm (f : (Fin k → List ℕ) → R)
    (hperm : ∀ w w' : Fin k → List ℕ, (∀ c, (w c).Perm (w' c)) → f w = f w')
    (hmap : ∀ (w : Fin k → List ℕ) (g : ℕ → ℕ),
      (∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) → f (fun c => (w c).map g) = f w)
    (hiso : ∀ (w : Fin k → List ℕ) (c : Fin k) (a : ℕ) (s v : List ℕ),
      w c = a :: (s ++ a :: v) → f w = 0) :
    ∃ ε : ReducedSpace R k →ₗ[R] R, ∀ (w : Fin k → List ℕ) (h : IsCode w),
      ε (ReducedSpace.of R (OnCircles.mk w h)) = f w := by
  refine ReducedSpace.exists_linearMap_of_code R f
    (fun w r => hperm _ _ fun c => List.rotate_perm _ _) hmap ?_
    (fun w c a s v h _ => hiso w c a s v h)
  intro w a b c₁ c₂ i₁ i₂ ha₁ ha₂ _
  rw [hperm _ _ (insertAt_perm_insertAt_succ w c₁ b ha₁),
    hperm _ _ (insertAt_perm_insertAt_succ w c₂ b ha₂)]
  abel

/-- Any function of the numbers of feet of the chords on the circles induces a linear functional
on the space of chord diagrams: its value at the class of a diagram is the value of the function
at the lengths of the words of any Gauss code of the diagram. -/
theorem Space.exists_linearMap_of_feet (φ : (Fin k → ℕ) → R) :
    ∃ ε : Space R k →ₗ[R] R, ∀ (w : Fin k → List ℕ) (h : IsCode w),
      ε (Space.of R (OnCircles.mk w h)) = φ fun c => (w c).length := by
  refine Space.exists_linearMap_of_perm R (fun w => φ fun c => (w c).length) ?_ ?_
  · intro w w' h
    exact congrArg φ (funext fun c => (h c).length_eq)
  · intro w g _
    exact congrArg φ (funext fun c => List.length_map _)

/-- Any function of the numbers of feet of the chords on the circles induces a linear functional
on the space of unframed chord diagrams that vanishes on the diagrams in which some chord has
both feet on one circle: at the class of a diagram all of whose chords join two different
circles, its value is the value of the function at the lengths of the words of any Gauss code
of the diagram. -/
theorem ReducedSpace.exists_linearMap_of_feet (φ : (Fin k → ℕ) → R) :
    ∃ ε : ReducedSpace R k →ₗ[R] R, ∀ (w : Fin k → List ℕ) (h : IsCode w),
      ε (ReducedSpace.of R (OnCircles.mk w h))
        = if ∀ c, (w c).Nodup then φ fun c => (w c).length else 0 := by
  classical
  refine ReducedSpace.exists_linearMap_of_perm R
    (fun w => if ∀ c, (w c).Nodup then φ fun c => (w c).length else 0) ?_ ?_ ?_
  · intro w w' h
    have h1 : (∀ c, (w c).Nodup) ↔ ∀ c, (w' c).Nodup :=
      forall_congr' fun c => (h c).nodup_iff
    have h2 : (fun c => (w c).length) = fun c => (w' c).length :=
      funext fun c => (h c).length_eq
    simp only [h1, h2]
  · intro w g hg
    have h1 : (∀ c, ((w c).map g).Nodup) ↔ ∀ c, (w c).Nodup := by
      refine forall_congr' fun c => ⟨fun h => h.of_map g, fun h => ?_⟩
      exact h.map_on fun x hx y hy hxy =>
        hg x (mem_flat.mpr ⟨c, hx⟩) y (mem_flat.mpr ⟨c, hy⟩) hxy
    have h2 : (fun c => ((w c).map g).length) = fun c => (w c).length :=
      funext fun c => List.length_map _
    simp only [h1, h2]
  · intro w c a s v hshape
    have h1 : ¬ ∀ c, (w c).Nodup := by
      intro h
      have h2 := h c
      rw [hshape, List.nodup_cons] at h2
      exact h2.1 (List.mem_append_right _ List.mem_cons_self)
    simp only [h1, if_false]

/-- A word reads `x y x y` with `x ≠ y`: two chords that cross, and nothing else. -/
def isCross : List ℕ → Bool
  | [x, y, x', y'] => x == x' && y == y' && x != y
  | _ => false

/-- A word of four letters is a pair of crossing chords when its first and third letters agree,
its second and fourth letters agree, and the two are different. -/
theorem isCross_iff {x y z t : ℕ} :
    isCross [x, y, z, t] = true ↔ x = z ∧ y = t ∧ x ≠ y := by
  simp only [isCross, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, and_assoc]

/-- A word of two crossing chords has four letters. -/
theorem length_eq_four_of_isCross {l : List ℕ} (h : isCross l = true) : l.length = 4 := by
  match l, h with
  | [_, _, _, _], _ => rfl

/-- A word that does not have four letters is not a pair of crossing chords. -/
theorem isCross_eq_false_of_length {l : List ℕ} (h : l.length ≠ 4) : isCross l = false := by
  by_contra hc
  exact h (length_eq_four_of_isCross (by simpa using hc))

/-- Moving the first letter of a word to its end keeps a pair of crossing chords. -/
theorem isCross_rotate_one (l : List ℕ) : isCross (l.rotate 1) = isCross l := by
  by_cases hl : l.length = 4
  · match l, hl with
    | [x, y, z, t], _ =>
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append]
      rw [Bool.eq_iff_iff, isCross_iff, isCross_iff]
      omega
  · rw [isCross_eq_false_of_length hl, isCross_eq_false_of_length (by rwa [List.length_rotate])]

/-- Rotating a word keeps a pair of crossing chords. -/
theorem isCross_rotate (l : List ℕ) (n : ℕ) : isCross (l.rotate n) = isCross l := by
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih => rw [← List.rotate_rotate, isCross_rotate_one, ih]

/-- Renaming the letters of a word injectively keeps a pair of crossing chords. -/
theorem isCross_map {l : List ℕ} {g : ℕ → ℕ} (hg : ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) :
    isCross (l.map g) = isCross l := by
  by_cases hl : l.length = 4
  · match l, hl with
    | [x, y, z, t], _ =>
      have hxz : g x = g z ↔ x = z := ⟨hg x (by simp) z (by simp), fun h => by rw [h]⟩
      have hyt : g y = g t ↔ y = t := ⟨hg y (by simp) t (by simp), fun h => by rw [h]⟩
      have hxy : g x = g y ↔ x = y := ⟨hg x (by simp) y (by simp), fun h => by rw [h]⟩
      simp only [List.map_cons, List.map_nil]
      rw [Bool.eq_iff_iff, isCross_iff, isCross_iff, hxz, hyt, ne_eq, hxy]
  · rw [isCross_eq_false_of_length hl, isCross_eq_false_of_length (by rwa [List.length_map])]

/-- The four-term identity for the indicator of two crossing chords, on words. -/
theorem isCross_insertIdx_fourTerm (l : List ℕ) (a b : ℕ) {i₁ i₂ : ℕ} (h₁ : l[i₁]? = some a)
    (h₂ : l[i₂]? = some a) (hne : i₁ ≠ i₂) :
    (if isCross (l.insertIdx i₁ b) = true then (1 : R) else 0)
      - (if isCross (l.insertIdx (i₁ + 1) b) = true then 1 else 0)
      + (if isCross (l.insertIdx i₂ b) = true then 1 else 0)
      - (if isCross (l.insertIdx (i₂ + 1) b) = true then 1 else 0) = 0 := by
  have hi₁ : i₁ < l.length := by
    by_contra hge
    rw [List.getElem?_eq_none (not_lt.mp hge)] at h₁
    exact Option.some_ne_none a h₁.symm
  have hi₂ : i₂ < l.length := by
    by_contra hge
    rw [List.getElem?_eq_none (not_lt.mp hge)] at h₂
    exact Option.some_ne_none a h₂.symm
  by_cases hl : l.length = 3
  · match l, hl with
    | [x, y, z], _ =>
      simp only [List.length_cons, List.length_nil] at hi₁ hi₂
      interval_cases i₁ <;> interval_cases i₂ <;> simp at hne <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at h₁ h₂ <;>
        subst h₁ <;> subst h₂ <;>
        simp only [List.insertIdx_zero, List.insertIdx_succ_cons, isCross_iff, true_and] <;>
        split_ifs <;> first | ring1 | omega
  · have h : ∀ i, i ≤ l.length → isCross (l.insertIdx i b) = false := fun i hi =>
      isCross_eq_false_of_length (by rw [List.length_insertIdx_of_le_length hi]; omega)
    rw [h i₁ hi₁.le, h (i₁ + 1) hi₁, h i₂ hi₂.le, h (i₂ + 1) hi₂]
    simp

/-- Inserting a letter into a word gives the empty word only if the word is empty. -/
theorem eq_nil_of_insertIdx_eq_nil {l : List ℕ} {i b : ℕ} (h : l.insertIdx i b = []) :
    l = [] := by
  have h1 := congrArg List.length h
  rw [List.length_insertIdx] at h1
  split_ifs at h1
  exact List.length_eq_zero_iff.mp h1

/-- The diagram of two crossing chords on the circle `c`, and no other chord, is detected by a
linear functional on the space of unframed chord diagrams: the functional takes the value one at
its class and zero at the class of every other diagram. -/
theorem ReducedSpace.exists_linearMap_cross (c : Fin k) :
    ∃ ε : ReducedSpace R k →ₗ[R] R, ∀ (w : Fin k → List ℕ) (h : IsCode w),
      ε (ReducedSpace.of R (OnCircles.mk w h))
        = if (∀ c', c' ≠ c → w c' = []) ∧ isCross (w c) = true then 1 else 0 := by
  refine ReducedSpace.exists_linearMap_of_code R
    (fun w => if (∀ c', c' ≠ c → w c' = []) ∧ isCross (w c) = true then 1 else 0) ?_ ?_ ?_ ?_
  · intro w r
    have h1 : (∀ c', c' ≠ c → (w c').rotate (r c') = []) ↔ ∀ c', c' ≠ c → w c' = [] :=
      forall_congr' fun c' => imp_congr Iff.rfl List.rotate_eq_nil_iff
    simp only [h1, isCross_rotate]
  · intro w g hg
    have h1 : (∀ c', c' ≠ c → (w c').map g = []) ↔ ∀ c', c' ≠ c → w c' = [] :=
      forall_congr' fun c' => imp_congr Iff.rfl List.map_eq_nil_iff
    have h2 : isCross ((w c).map g) = isCross (w c) := isCross_map fun a ha b hb hab =>
      hg a (mem_flat.mpr ⟨c, ha⟩) b (mem_flat.mpr ⟨c, hb⟩) hab
    simp only [h1, h2]
  · intro w a b c₁ c₂ i₁ i₂ ha₁ ha₂ hne
    beta_reduce
    by_cases hw : ∀ c', c' ≠ c → w c' = []
    · have hc₁ : c = c₁ := by
        by_contra h
        rw [hw c₁ (Ne.symm h)] at ha₁
        simp at ha₁
      have hc₂ : c = c₂ := by
        by_contra h
        rw [hw c₂ (Ne.symm h)] at ha₂
        simp at ha₂
      subst hc₁
      subst hc₂
      have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
      have key : ∀ i, ((∀ c', c' ≠ c → insertAt w c i b c' = []) ∧
          isCross (insertAt w c i b c) = true) ↔ isCross ((w c).insertIdx i b) = true := by
        intro i
        unfold insertAt
        rw [Function.update_self]
        refine ⟨fun h => h.2, fun h => ⟨fun c' hc' => ?_, h⟩⟩
        rw [Function.update_of_ne hc']
        exact hw c' hc'
      simp only [key]
      exact isCross_insertIdx_fourTerm R (w c) a b ha₁ ha₂ hi
    · have key : ∀ (c₀ : Fin k) (i : ℕ), ¬ ((∀ c', c' ≠ c → insertAt w c₀ i b c' = []) ∧
          isCross (insertAt w c₀ i b c) = true) := by
        rintro c₀ i ⟨h, -⟩
        apply hw
        intro c' hc'
        have h2 := h c' hc'
        unfold insertAt at h2
        by_cases hcc : c' = c₀
        · subst hcc
          rw [Function.update_self] at h2
          exact eq_nil_of_insertIdx_eq_nil h2
        · rwa [Function.update_of_ne hcc] at h2
      simp only [key, if_false, sub_self, add_zero]
  · intro w c' a s v hshape hs
    have key : ¬ ((∀ c'', c'' ≠ c → w c'' = []) ∧ isCross (w c) = true) := by
      rintro ⟨h, hx⟩
      by_cases hcc : c' = c
      · subst hcc
        rw [hshape] at hx
        have hlen := length_eq_four_of_isCross hx
        rcases s with _ | ⟨y, _ | ⟨z, _ | ⟨t, s'⟩⟩⟩
        · rcases v with _ | ⟨p, _ | ⟨q, _ | ⟨t, v'⟩⟩⟩
          · simp at hlen
          · simp at hlen
          · simp only [List.nil_append, isCross_iff] at hx
            omega
          · simp at hlen
        · have h2 := hs y List.mem_cons_self
          simp at h2
        · rcases v with _ | ⟨p, v'⟩
          · simp only [List.cons_append, List.nil_append, isCross_iff] at hx
            omega
          · simp at hlen
        · simp at hlen
      · rw [h c' hcc] at hshape
        exact List.cons_ne_nil _ _ hshape.symm
    simp only [key, if_false]

/-- The diagram of two crossing chords on the circle `c`, and no other chord, is detected by a
linear functional on the space of chord diagrams: the functional takes the value one at its
class and zero at the class of every other diagram. -/
theorem Space.exists_linearMap_cross (c : Fin k) :
    ∃ ε : Space R k →ₗ[R] R, ∀ (w : Fin k → List ℕ) (h : IsCode w),
      ε (Space.of R (OnCircles.mk w h))
        = if (∀ c', c' ≠ c → w c' = []) ∧ isCross (w c) = true then 1 else 0 := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross R c
  refine ⟨ε ∘ₗ Space.toReduced R k, fun w h => ?_⟩
  rw [LinearMap.comp_apply, Space.toReduced_of, hε]

/-- Over a nontrivial ring, the class of the diagram of two crossing chords on a circle is not
zero in the space of unframed chord diagrams. -/
theorem ReducedSpace.of_cross_ne_zero [Nontrivial R] (h : IsCode ![[0, 1, 0, 1]]) :
    ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] h) ≠ 0 := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross R (0 : Fin 1)
  intro h0
  have h1 := hε ![[0, 1, 0, 1]] h
  rw [h0, map_zero, if_pos (by decide)] at h1
  exact zero_ne_one h1

/-- Over a nontrivial ring, the class of the diagram of two crossing chords on a circle is not
zero in the space of chord diagrams. -/
theorem Space.of_cross_ne_zero [Nontrivial R] (h : IsCode ![[0, 1, 0, 1]]) :
    Space.of R (OnCircles.mk ![[0, 1, 0, 1]] h) ≠ 0 := by
  intro h0
  have h1 := congrArg (Space.toReduced R 1) h0
  rw [Space.toReduced_of, map_zero] at h1
  exact ReducedSpace.of_cross_ne_zero R h h1

/-- Over a nontrivial ring, the class of the diagram without chords is not zero in the space of
unframed chord diagrams on `k` circles. -/
theorem ReducedSpace.of_empty_ne_zero [Nontrivial R] :
    ReducedSpace.of R (OnCircles.mk (fun _ : Fin k => []) isCode_empty) ≠ 0 := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_of_feet R (k := k) fun _ => (1 : R)
  intro h0
  have h1 := hε (fun _ => []) isCode_empty
  rw [h0, map_zero, if_pos fun c => List.nodup_nil] at h1
  exact zero_ne_one h1

/-- Over a nontrivial ring, the class of the diagram without chords is not zero in the space of
chord diagrams on `k` circles. -/
theorem Space.of_empty_ne_zero [Nontrivial R] :
    Space.of R (OnCircles.mk (fun _ : Fin k => []) isCode_empty) ≠ 0 := by
  intro h0
  have h1 := congrArg (Space.toReduced R k) h0
  rw [Space.toReduced_of, map_zero] at h1
  exact ReducedSpace.of_empty_ne_zero R h1

/-! ### Change of coefficients -/

/-- The four-term relation among the classes of four diagrams in the space of unframed chord
diagrams. -/
theorem ReducedSpace.of_sub_of_add_of_sub_of (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k)
    (i₁ i₂ : ℕ) (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    ReducedSpace.of R (OnCircles.mk _ h₁) - ReducedSpace.of R (OnCircles.mk _ h₂)
      + ReducedSpace.of R (OnCircles.mk _ h₃) - ReducedSpace.of R (OnCircles.mk _ h₄) = 0 :=
  (Submodule.Quotient.mk_eq_zero (fourTerm R k ⊔ oneTerm R k)).mpr
    (Submodule.mem_sup_left
      (Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩))

/-- A function from the chord diagrams to a module that satisfies the four-term relations and
vanishes on the diagrams with an isolated chord induces a linear map on the space of unframed
chord diagrams, whose value at the class of a diagram is the value of the function. -/
theorem ReducedSpace.exists_linearMap_of_diagram {N : Type*} [AddCommGroup N] [Module R N]
    (g : OnCircles k → N)
    (h4 : ∀ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ)
      (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
      (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b)),
      (w c₁)[i₁]? = some a → (w c₂)[i₂]? = some a → (c₁, i₁) ≠ (c₂, i₂) →
        g (OnCircles.mk _ h₁) - g (OnCircles.mk _ h₂) + g (OnCircles.mk _ h₃)
          - g (OnCircles.mk _ h₄) = 0)
    (h1 : ∀ D : OnCircles k, D.HasIsolatedChord → g D = 0) :
    ∃ ε : ReducedSpace R k →ₗ[R] N, ∀ D, ε (ReducedSpace.of R D) = g D := by
  have hker : fourTerm R k ⊔ oneTerm R k
      ≤ LinearMap.ker (Finsupp.lift N R (OnCircles k) g) := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
        one_smul]
      exact h4 w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    · rintro x ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
      exact h1 D hD
  refine ⟨(fourTerm R k ⊔ oneTerm R k).liftQ _ hker, fun D => ?_⟩
  unfold ReducedSpace.of
  erw [Submodule.liftQ_apply]
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]

/-- Change of coefficients: the additive map from the unframed chord diagrams with rational
coefficients to those with coefficients in an algebra over the rationals that sends the class of
a diagram to its class, and rational multiples to rational multiples. -/
theorem ReducedSpace.exists_addMonoidHom_of_rat [Algebra ℚ R] (k : ℕ) :
    ∃ φ : ReducedSpace ℚ k →+ ReducedSpace R k,
      (∀ D, φ (ReducedSpace.of ℚ D) = ReducedSpace.of R D) ∧
      ∀ (q : ℚ) (v : ReducedSpace ℚ k), φ (q • v) = algebraMap ℚ R q • φ v := by
  let _ : Module ℚ (ReducedSpace R k) := Module.compHom _ (algebraMap ℚ R)
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_of_diagram ℚ (N := ReducedSpace R k)
    (fun D => ReducedSpace.of R D) (ReducedSpace.of_sub_of_add_of_sub_of R)
    (fun D hD => ReducedSpace.of_eq_zero_of_hasIsolatedChord R hD)
  exact ⟨ε.toAddMonoidHom, hε, fun q v => ε.map_smul q v⟩

/-- Rational coefficients do not depend on the diagrams used: if a combination of classes of
diagrams with rational coefficients is written as a combination of the classes of a family of
diagrams that are linearly independent in the space of unframed chord diagrams, then the
coefficients of that combination are rational. -/
theorem ReducedSpace.coeff_mem_range_of_linearIndependent [Algebra ℚ R] {ι : Type*}
    (b : ι → OnCircles k) (hb : LinearIndependent R fun i => ReducedSpace.of R (b i))
    (q : OnCircles k →₀ ℚ) (c : ι →₀ R)
    (h : (q.sum fun D r => algebraMap ℚ R r • ReducedSpace.of R D)
      = c.sum fun i r => r • ReducedSpace.of R (b i)) (i₀ : ι) :
    c i₀ ∈ Set.range (algebraMap ℚ R) := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ, hφs⟩ := ReducedSpace.exists_addMonoidHom_of_rat R k
  have hv : LinearIndependent ℚ fun i => ReducedSpace.of ℚ (b i) := by
    rw [linearIndependent_iff]
    intro l hl
    have h2 : Finsupp.linearCombination R (fun i => ReducedSpace.of R (b i))
        (l.mapRange (algebraMap ℚ R) (map_zero _)) = 0 := by
      have h3 := congrArg φ hl
      rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum] at h3
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • ReducedSpace.of R (b i))
          (fun i => zero_smul R _), ← h3]
      exact Finsupp.sum_congr fun i _ => by rw [hφs, hφ]
    have h4 := linearIndependent_iff.mp hb _ h2
    ext i
    have h5 := DFunLike.congr_fun h4 i
    rw [Finsupp.mapRange_apply, Finsupp.zero_apply] at h5
    rw [Finsupp.zero_apply]
    exact (algebraMap ℚ R).injective (by rw [h5, map_zero])
  obtain ⟨g, hg⟩ : ∃ g : ReducedSpace ℚ k →ₗ[ℚ] ℚ,
      ∀ i, g (ReducedSpace.of ℚ (b i)) = if i = i₀ then 1 else 0 := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.lapply i₀).comp hv.repr)
    refine ⟨g, fun i => ?_⟩
    have h6 := LinearMap.congr_fun hg
      (⟨_, Submodule.subset_span ⟨i, rfl⟩⟩ :
        Submodule.span ℚ (Set.range fun i => ReducedSpace.of ℚ (b i)))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h6
    erw [h6, hv.repr_eq_single i _ rfl]
    rw [Finsupp.lapply_apply, Finsupp.single_apply]
  obtain ⟨Λ, hΛ⟩ := ReducedSpace.exists_linearMap_of_diagram R (N := R)
    (fun D => algebraMap ℚ R (g (ReducedSpace.of ℚ D)))
    (fun w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne => by
      rw [← map_sub, ← map_add, ← map_sub, ← map_sub, ← map_add, ← map_sub,
        ReducedSpace.of_sub_of_add_of_sub_of ℚ w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne,
        map_zero, map_zero])
    (fun D hD => by rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℚ hD, map_zero, map_zero])
  have h7 := congrArg Λ h
  rw [map_finsuppSum, map_finsuppSum] at h7
  simp only [map_smul, hΛ, hg, smul_eq_mul] at h7
  refine ⟨q.sum fun D r => r * g (ReducedSpace.of ℚ D), ?_⟩
  rw [map_finsuppSum]
  simp only [map_mul]
  rw [h7, Finsupp.sum, Finset.sum_eq_single i₀]
  · rw [if_pos rfl, map_one, mul_one]
  · intro i _ hi
    rw [if_neg hi, map_zero, mul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

/-- The four-term relation among the classes of four diagrams in the space of chord diagrams. -/
theorem Space.of_sub_of_add_of_sub_of (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k)
    (i₁ i₂ : ℕ) (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    Space.of R (OnCircles.mk _ h₁) - Space.of R (OnCircles.mk _ h₂)
      + Space.of R (OnCircles.mk _ h₃) - Space.of R (OnCircles.mk _ h₄) = 0 :=
  (Submodule.Quotient.mk_eq_zero (fourTerm R k)).mpr
    (Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩)

/-- A function from the chord diagrams to a module that satisfies the four-term relations
induces a linear map on the space of chord diagrams, whose value at the class of a diagram is
the value of the function. -/
theorem Space.exists_linearMap_of_diagram {N : Type*} [AddCommGroup N] [Module R N]
    (g : OnCircles k → N)
    (h4 : ∀ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ)
      (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
      (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b)),
      (w c₁)[i₁]? = some a → (w c₂)[i₂]? = some a → (c₁, i₁) ≠ (c₂, i₂) →
        g (OnCircles.mk _ h₁) - g (OnCircles.mk _ h₂) + g (OnCircles.mk _ h₃)
          - g (OnCircles.mk _ h₄) = 0) :
    ∃ ε : Space R k →ₗ[R] N, ∀ D, ε (Space.of R D) = g D := by
  have hker : fourTerm R k ≤ LinearMap.ker (Finsupp.lift N R (OnCircles k) g) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul]
    exact h4 w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  refine ⟨(fourTerm R k).liftQ _ hker, fun D => ?_⟩
  unfold Space.of
  erw [Submodule.liftQ_apply]
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]

/-- Change of coefficients for framed diagrams: the additive map from the chord diagrams with
rational coefficients to those with coefficients in an algebra over the rationals that sends the
class of a diagram to its class, and rational multiples to rational multiples. -/
theorem Space.exists_addMonoidHom_of_rat [Algebra ℚ R] (k : ℕ) :
    ∃ φ : Space ℚ k →+ Space R k,
      (∀ D, φ (Space.of ℚ D) = Space.of R D) ∧
      ∀ (q : ℚ) (v : Space ℚ k), φ (q • v) = algebraMap ℚ R q • φ v := by
  let _ : Module ℚ (Space R k) := Module.compHom _ (algebraMap ℚ R)
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_diagram ℚ (N := Space R k)
    (fun D => Space.of R D) (Space.of_sub_of_add_of_sub_of R)
  exact ⟨ε.toAddMonoidHom, hε, fun q v => ε.map_smul q v⟩

/-- Rational coefficients do not depend on the diagrams used, for framed diagrams too: if a
combination of classes of diagrams with rational coefficients is written as a combination of the
classes of a family of diagrams that are linearly independent in the space of chord diagrams,
then the coefficients of that combination are rational. -/
theorem Space.coeff_mem_range_of_linearIndependent [Algebra ℚ R] {ι : Type*}
    (b : ι → OnCircles k) (hb : LinearIndependent R fun i => Space.of R (b i))
    (q : OnCircles k →₀ ℚ) (c : ι →₀ R)
    (h : (q.sum fun D r => algebraMap ℚ R r • Space.of R D)
      = c.sum fun i r => r • Space.of R (b i)) (i₀ : ι) :
    c i₀ ∈ Set.range (algebraMap ℚ R) := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ, hφs⟩ := Space.exists_addMonoidHom_of_rat R k
  have hv : LinearIndependent ℚ fun i => Space.of ℚ (b i) := by
    rw [linearIndependent_iff]
    intro l hl
    have h2 : Finsupp.linearCombination R (fun i => Space.of R (b i))
        (l.mapRange (algebraMap ℚ R) (map_zero _)) = 0 := by
      have h3 := congrArg φ hl
      rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum] at h3
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • Space.of R (b i))
          (fun i => zero_smul R _), ← h3]
      exact Finsupp.sum_congr fun i _ => by rw [hφs, hφ]
    have h4 := linearIndependent_iff.mp hb _ h2
    ext i
    have h5 := DFunLike.congr_fun h4 i
    rw [Finsupp.mapRange_apply, Finsupp.zero_apply] at h5
    rw [Finsupp.zero_apply]
    exact (algebraMap ℚ R).injective (by rw [h5, map_zero])
  obtain ⟨g, hg⟩ : ∃ g : Space ℚ k →ₗ[ℚ] ℚ,
      ∀ i, g (Space.of ℚ (b i)) = if i = i₀ then 1 else 0 := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.lapply i₀).comp hv.repr)
    refine ⟨g, fun i => ?_⟩
    have h6 := LinearMap.congr_fun hg
      (⟨_, Submodule.subset_span ⟨i, rfl⟩⟩ :
        Submodule.span ℚ (Set.range fun i => Space.of ℚ (b i)))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h6
    erw [h6, hv.repr_eq_single i _ rfl]
    rw [Finsupp.lapply_apply, Finsupp.single_apply]
  obtain ⟨Λ, hΛ⟩ := Space.exists_linearMap_of_diagram R (N := R)
    (fun D => algebraMap ℚ R (g (Space.of ℚ D)))
    (fun w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne => by
      rw [← map_sub, ← map_add, ← map_sub, ← map_sub, ← map_add, ← map_sub,
        Space.of_sub_of_add_of_sub_of ℚ w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne,
        map_zero, map_zero])
  have h7 := congrArg Λ h
  rw [map_finsuppSum, map_finsuppSum] at h7
  simp only [map_smul, hΛ, hg, smul_eq_mul] at h7
  refine ⟨q.sum fun D r => r * g (Space.of ℚ D), ?_⟩
  rw [map_finsuppSum]
  simp only [map_mul]
  rw [h7, Finsupp.sum, Finset.sum_eq_single i₀]
  · rw [if_pos rfl, map_one, mul_one]
  · intro i _ hi
    rw [if_neg hi, map_zero, mul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

end ChordDiagram
