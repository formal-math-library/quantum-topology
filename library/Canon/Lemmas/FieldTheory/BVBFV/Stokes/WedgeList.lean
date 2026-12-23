/-
The algebra of wedge products of lists of forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign
import Canon.Lemmas.Manifold.LocalCohomology.Duality
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Wedge products of lists of forms

The product of a list of forms changes by the Koszul sign when the list is rearranged, is linear
in each factor and, for a concatenation, the product of the products.

## Main definitions

* `BVBFV.castDegree`: a form with renamed degree.

## Main results

* `BVBFV.wedgeValue_perm`: rearranging the factors.
* `BVBFV.wedgeValue_add`, `BVBFV.wedgeValue_smul`: linearity in one factor.
* `BVBFV.wedgeForm_append`: concatenation.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold Manifold.WedgeAlgebra

noncomputable section

namespace BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A form with renamed degree. -/
def castDegree {p q : ℕ} (h : p = q) (a : V [⋀^Fin p]→L[ℝ] ℝ) : V [⋀^Fin q]→L[ℝ] ℝ :=
  h ▸ a

/-- The values of a form with renamed degree. -/
@[simp]
theorem castDegree_apply {p q : ℕ} (h : p = q) (a : V [⋀^Fin p]→L[ℝ] ℝ) (w : Fin q → V) :
    castDegree h a w = a (w ∘ Fin.cast h) := by
  subst h; rfl

/-- A wedge product whose first factor has a renamed degree. -/
theorem wedgeAt_castDegree_left {p q r : ℕ} (h : p = r) (a : V [⋀^Fin p]→L[ℝ] ℝ)
    (b : V [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeAt (castDegree h a) b = castDegree (congrArg (· + q) h) (wedgeAt a b) := by
  subst h; rfl

/-- The product with a first factor. -/
theorem wedgeValue_cons_wedgeForm (a : HomForm V) (l : List (HomForm V)) {M N : ℕ}
    (hM : degreeSum l = M) (h : a.1 + M = N) (w : Fin N → V) :
    wedgeValue (a :: l) w = wedgeAt a.2 (wedgeForm M l) (w ∘ Fin.cast h) := by
  subst hM h
  rw [wedgeValue, dif_pos (show degreeSum (a :: l) = a.1 + degreeSum l from rfl), wedgeForm,
    dif_pos rfl]
  rfl

/-- The product in the degree of the sum. -/
theorem wedgeValue_eq_wedgeList (l : List (HomForm V)) {N : ℕ} (h : degreeSum l = N)
    (w : Fin N → V) : wedgeValue l w = wedgeList l (w ∘ Fin.cast h) := by
  rw [wedgeValue, dif_pos h]

/-- The product as a form, in the degree of the sum. -/
theorem wedgeForm_eq_wedgeList (l : List (HomForm V)) :
    wedgeForm (degreeSum l) l = wedgeList l := by
  rw [wedgeForm, dif_pos rfl]

/-- The product is zero in every degree but the sum. -/
theorem wedgeValue_of_degreeSum_ne {l : List (HomForm V)} {N : ℕ} (h : degreeSum l ≠ N)
    (w : Fin N → V) : wedgeValue l w = 0 := by
  rw [wedgeValue, dif_neg h]

/-- Renaming the degree of the vectors. -/
theorem wedgeValue_congr_cast (l : List (HomForm V)) {M N : ℕ} (h : M = N) (w : Fin N → V) :
    wedgeValue l w = wedgeValue l (w ∘ Fin.cast h) := by
  subst h; rfl

/-- The degree sum does not depend on the order. -/
theorem degreeSum_perm {l l' : List (HomForm V)} (h : l.Perm l') : degreeSum l = degreeSum l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [degreeSum, ih]
  | swap x y l => simp [degreeSum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The degree sum of a concatenation. -/
theorem degreeSum_append (l l' : List (HomForm V)) :
    degreeSum (l ++ l') = degreeSum l + degreeSum l' := by
  induction l with
  | nil => simp [degreeSum]
  | cons a l ih => simp [degreeSum, ih]; omega

/-- Proportional tails give proportional products. -/
theorem wedgeValue_cons_congr (a : HomForm V) {l l' : List (HomForm V)}
    (hd : degreeSum l = degreeSum l') {c : ℝ}
    (h : ∀ (M : ℕ) (w : Fin M → V), wedgeValue l w = c * wedgeValue l' w) {N : ℕ}
    (w : Fin N → V) : wedgeValue (a :: l) w = c * wedgeValue (a :: l') w := by
  by_cases hN : a.1 + degreeSum l = N
  · have e : wedgeForm (degreeSum l) l = c • wedgeForm (degreeSum l) l' :=
      ContinuousAlternatingMap.ext fun v => by
        rw [ContinuousAlternatingMap.smul_apply, wedgeForm_apply, wedgeForm_apply, smul_eq_mul,
          h]
    rw [wedgeValue_cons_wedgeForm a l rfl hN, wedgeValue_cons_wedgeForm a l' hd.symm hN, e,
      wedgeAt_smul_right]
    rfl
  · rw [wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN),
      wedgeValue_of_degreeSum_ne (l := a :: l') (by simpa [degreeSum, ← hd] using hN), mul_zero]

/-- Exchanging the first two factors. -/
theorem wedgeValue_swap (a b : HomForm V) (l : List (HomForm V)) {N : ℕ} (w : Fin N → V) :
    wedgeValue (a :: b :: l) w = (-1) ^ (a.1 * b.1) * wedgeValue (b :: a :: l) w := by
  by_cases hN : a.1 + (b.1 + degreeSum l) = N
  · subst hN
    refine (wedgeValue_eq_wedgeList (a :: b :: l) rfl w).trans (Eq.trans ?_
      (congrArg (_ * ·) (wedgeValue_eq_wedgeList (b :: a :: l)
        (show b.1 + (a.1 + degreeSum l) = a.1 + (b.1 + degreeSum l) by omega) w).symm))
    have h1 := wedgeAt_assoc a.2 b.2 (wedgeList l) (w ∘ ⇑(finCongr (Nat.add_assoc _ _ _)))
    have h2 := wedgeAt_assoc b.2 a.2 (wedgeList l)
      (w ∘ ⇑(finCongr (show b.1 + a.1 + degreeSum l = a.1 + (b.1 + degreeSum l) by omega)))
    have hc : wedgeAt a.2 b.2 =
        (-1 : ℝ) ^ (a.1 * b.1) • castDegree (Nat.add_comm b.1 a.1) (wedgeAt b.2 a.2) :=
      ContinuousAlternatingMap.ext fun v => by
        rw [ContinuousAlternatingMap.smul_apply, castDegree_apply]
        exact wedgeAt_comm a.2 b.2 v
    rw [hc, wedgeAt_smul_left, wedgeAt_castDegree_left, ContinuousAlternatingMap.smul_apply,
      castDegree_apply, smul_eq_mul] at h1
    refine h1.symm.trans ?_
    congr 1
  · rw [wedgeValue_of_degreeSum_ne (l := a :: b :: l) hN,
      wedgeValue_of_degreeSum_ne (l := b :: a :: l) (by simp [degreeSum]; omega), mul_zero]

/-- A sign, as a real number. -/
def signValue (s : ℤˣ) : ℝ :=
  ((s : ℤ) : ℝ)

/-- Signs multiply. -/
theorem signValue_mul (s t : ℤˣ) : signValue (s * t) = signValue s * signValue t := by
  simp [signValue]

/-- A sign squares to one. -/
theorem signValue_mul_self (s : ℤˣ) : signValue s * signValue s = 1 := by
  rw [← signValue_mul, Int.units_mul_self]; simp [signValue]

/-- The value of a power of minus one. -/
theorem signValue_negOnePow (e : ℕ) : signValue (Int.negOnePow e) = (-1) ^ e := by
  simp [signValue, Int.coe_negOnePow_natCast]

variable {ι α : Type*} [LinearOrder α]

/-- **Rearranging the factors**: the product times the sign of sorting by any injective key does
not depend on the order. -/
theorem wedgeValue_perm (F : ι → HomForm V) {g : ι → α} {L L' : List ι} (h : L.Perm L')
    (hg : (L.map g).Nodup) {N : ℕ} (w : Fin N → V) :
    signValue (sortingSign (keyed (fun a => ((F a).1 : ℤ)) g L)) * wedgeValue (L.map F) w =
      signValue (sortingSign (keyed (fun a => ((F a).1 : ℤ)) g L')) *
        wedgeValue (L'.map F) w := by
  suffices key : ∀ (L L' : List ι), L.Perm L' → (L.map g).Nodup → ∀ (N : ℕ) (w : Fin N → V),
      wedgeValue (L.map F) w =
        signValue (sortingSign (keyed (fun a => ((F a).1 : ℤ)) g L) *
          sortingSign (keyed (fun a => ((F a).1 : ℤ)) g L')) * wedgeValue (L'.map F) w by
    rw [key L L' h hg, ← mul_assoc, signValue_mul, ← mul_assoc, signValue_mul_self, one_mul]
  intro L L' h
  induction h with
  | nil => intro _ N w; simp [signValue, sortingSign, sortingParity]
  | @cons x l₁ l₂ h ih =>
    intro hg N w
    simp only [List.map_cons, List.nodup_cons] at hg
    refine wedgeValue_cons_congr _ (degreeSum_perm (h.map F)) (fun M v => ?_) w
    rw [ih hg.2 M v, keyed, keyed, keyed, keyed, List.map_cons, List.map_cons, sortingSign_cons,
      sortingSign_cons, crossParity_perm_right (h.map _), mul_mul_mul_comm, Int.units_mul_self,
      mul_one]
  | @swap x y l =>
    intro hg N w
    have hne : g y ≠ g x := fun he => by simp [he] at hg
    have hx := sortingSign_swap_adjacent (x := (((F y).1 : ℤ), g y)) (y := (((F x).1 : ℤ), g x))
      [] (keyed (fun a => ((F a).1 : ℤ)) g l) hne
    simp only [List.nil_append] at hx
    simp only [keyed, List.map_cons]
    rw [hx, mul_assoc, Int.units_mul_self, mul_one, ← Nat.cast_mul, signValue_negOnePow]
    exact wedgeValue_swap _ _ _ w
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    intro hg N w
    rw [ih₁ hg N w, ih₂ ((h₁.map g).nodup_iff.mp hg) N w, ← mul_assoc, ← signValue_mul]
    congr 2
    rw [mul_assoc, ← mul_assoc (sortingSign (keyed _ g l₂)), Int.units_mul_self, one_mul]

/-- The product is additive in each factor. -/
theorem wedgeValue_add (pre post : List (HomForm V)) {q : ℕ} (a a' : V [⋀^Fin q]→L[ℝ] ℝ)
    {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ ⟨q, a + a'⟩ :: post) w =
      wedgeValue (pre ++ ⟨q, a⟩ :: post) w + wedgeValue (pre ++ ⟨q, a'⟩ :: post) w := by
  induction pre generalizing N with
  | nil =>
    by_cases hN : q + degreeSum post = N
    · simp only [List.nil_append]
      rw [wedgeValue_cons_wedgeForm (⟨q, a + a'⟩ : HomForm V) post rfl hN,
        wedgeValue_cons_wedgeForm (⟨q, a⟩ : HomForm V) post rfl hN,
        wedgeValue_cons_wedgeForm (⟨q, a'⟩ : HomForm V) post rfl hN, wedgeAt_add_left]
      rfl
    · simp only [List.nil_append]
      rw [wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN),
        wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN),
        wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN), add_zero]
  | cons b pre ih =>
    have hd : ∀ c : V [⋀^Fin q]→L[ℝ] ℝ, degreeSum (pre ++ (⟨q, c⟩ : HomForm V) :: post) =
        degreeSum pre + (q + degreeSum post) := fun c => degreeSum_append _ _
    simp only [List.cons_append]
    by_cases hN : b.1 + (degreeSum pre + (q + degreeSum post)) = N
    · have e : wedgeForm (degreeSum pre + (q + degreeSum post)) (pre ++ ⟨q, a + a'⟩ :: post) =
          wedgeForm _ (pre ++ ⟨q, a⟩ :: post) + wedgeForm _ (pre ++ ⟨q, a'⟩ :: post) :=
        ContinuousAlternatingMap.ext fun v => by
          simp only [ContinuousAlternatingMap.add_apply, wedgeForm_apply, ih]
      rw [wedgeValue_cons_wedgeForm b _ (hd _) hN, wedgeValue_cons_wedgeForm b _ (hd _) hN,
        wedgeValue_cons_wedgeForm b _ (hd _) hN, e, wedgeAt_add_right]
      rfl
    · have hN' : ∀ c : V [⋀^Fin q]→L[ℝ] ℝ,
          degreeSum (b :: (pre ++ (⟨q, c⟩ : HomForm V) :: post)) ≠ N := fun c => by
        simpa [degreeSum, hd c] using hN
      rw [wedgeValue_of_degreeSum_ne (hN' _), wedgeValue_of_degreeSum_ne (hN' _),
        wedgeValue_of_degreeSum_ne (hN' _), add_zero]

/-- The product is homogeneous in each factor. -/
theorem wedgeValue_smul (pre post : List (HomForm V)) {q : ℕ} (c : ℝ)
    (a : V [⋀^Fin q]→L[ℝ] ℝ) {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ ⟨q, c • a⟩ :: post) w = c * wedgeValue (pre ++ ⟨q, a⟩ :: post) w := by
  induction pre generalizing N with
  | nil =>
    by_cases hN : q + degreeSum post = N
    · simp only [List.nil_append]
      rw [wedgeValue_cons_wedgeForm (⟨q, c • a⟩ : HomForm V) post rfl hN,
        wedgeValue_cons_wedgeForm (⟨q, a⟩ : HomForm V) post rfl hN, wedgeAt_smul_left]
      rfl
    · simp only [List.nil_append]
      rw [wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN),
        wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN), mul_zero]
  | cons b pre ih =>
    exact wedgeValue_cons_congr b (by simp [degreeSum_append, degreeSum]) (fun M v => ih v) w

/-- A product with a vanishing factor vanishes. -/
theorem wedgeValue_eq_zero_of_mem {l : List (HomForm V)} {q : ℕ}
    (h : (⟨q, 0⟩ : HomForm V) ∈ l) {N : ℕ} (w : Fin N → V) : wedgeValue l w = 0 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem h
  simpa using wedgeValue_smul pre post (0 : ℝ) (0 : V [⋀^Fin q]→L[ℝ] ℝ) w

/-- The product of a concatenation is the product of the two products. -/
theorem wedgeForm_append (l l' : List (HomForm V)) {p q : ℕ} (hp : degreeSum l = p)
    (hq : degreeSum l' = q) :
    wedgeForm (p + q) (l ++ l') = wedgeAt (wedgeForm p l) (wedgeForm q l') := by
  subst hq
  induction l generalizing p with
  | nil =>
    subst hp
    ext v
    rw [List.nil_append, wedgeForm_apply, wedgeForm_eq_wedgeList, wedgeForm_eq_wedgeList]
    refine Eq.trans ?_ (Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _).symm
    show _ = 1 * _
    rw [one_mul]
    exact wedgeValue_eq_wedgeList l' (Nat.zero_add _).symm v
  | cons a l ih =>
    subst hp
    ext v
    rw [List.cons_append, wedgeForm_apply]
    refine (wedgeValue_cons_wedgeForm a (l ++ l') (degreeSum_append l l')
      (Nat.add_assoc a.1 _ _).symm v).trans ?_
    rw [ih rfl, wedgeForm_eq_wedgeList, wedgeForm_eq_wedgeList, wedgeForm_eq_wedgeList]
    exact (wedgeAt_assoc a.2 (wedgeList l) (wedgeList l') v).symm

end BVBFV
