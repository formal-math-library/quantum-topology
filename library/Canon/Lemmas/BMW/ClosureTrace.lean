import Canon.BMW.Braid
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.BMW.MarkovFamily
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear forms on the Birman–Murakami–Wenzl algebras from functions on braid words

A function on the braid words on `n` strands, such as the value of a link invariant on the
closure of the word, extends to a linear form on the Birman–Murakami–Wenzl algebra as soon as it
satisfies, on words, the relations of the algebra.  No description of the kernel of the map from
the free algebra on the letters is needed: the free algebra acts on the formal combinations of
words, the combinations that the function cannot tell from zero after any word is put in front
form an invariant submodule, and on the quotient the operators of the letters satisfy the
relations of the algebra.

## Main results

* `BMWAlgebraB.exists_linearMap_of_wordFunction`: a function on braid words that is invariant
  under rotation of the word, free reduction, far commutation and the braid relation, and
  satisfies Kauffman's relation and the two kink relations together with an auxiliary function,
  is the restriction to braids of a linear form on the algebra.
* `BMWAlgebraB.span_range_ofBraid_mk`, `BMWAlgebraB.linearMap_ext_ofBraid`: the images of the
  braid words span the algebra.
* `BMWAlgebraB.exists_isMarkovFamily_of_wordFunctions`: such functions for all numbers of strands
  which behave as a link invariant under the addition of a strand, with or without a crossing,
  are the values on braids of a Markov family, up to the powers of the loop value.
-/

namespace BMWAlgebraB

open Braid

section WordForm

variable {R : Type*} [CommRing R] {X : Type*}

/-- The linear map on formal combinations of words that puts a word `t` in front of every
word. -/
noncomputable def prependWord (R : Type*) [CommRing R] {X : Type*} (t : List X) :
    (List X →₀ R) →ₗ[R] (List X →₀ R) :=
  Finsupp.lmapDomain R R (t ++ ·)

/-- Putting the word `t` in front of the word `w`. -/
theorem prependWord_single (t w : List X) (r : R) :
    prependWord R t (Finsupp.single w r) = Finsupp.single (t ++ w) r :=
  Finsupp.mapDomain_single

/-- Putting `t'` and then `t` in front is putting `t ++ t'` in front. -/
theorem prependWord_prependWord (t t' : List X) (v : List X →₀ R) :
    prependWord R t (prependWord R t' v) = prependWord R (t ++ t') v := by
  unfold prependWord
  simp only [Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext w
  simp

/-- Putting the empty word in front changes nothing. -/
theorem prependWord_nil (v : List X →₀ R) : prependWord R [] v = v := by
  unfold prependWord
  simp only [Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_id

/-- The linear form on formal combinations of words with prescribed values on the words. -/
noncomputable def wordForm (f : List X → R) : (List X →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R f

/-- The value of the form on a multiple of a word. -/
theorem wordForm_single (f : List X → R) (w : List X) (r : R) :
    wordForm f (Finsupp.single w r) = r * f w := by
  unfold wordForm
  rw [Finsupp.linearCombination_single, smul_eq_mul]

/-- The formal combinations of words on which the form `wordForm f` vanishes after any word is
put in front. -/
noncomputable def wordRadical (f : List X → R) : Submodule R (List X →₀ R) :=
  ⨅ t : List X, LinearMap.ker (wordForm f ∘ₗ prependWord R t)

/-- A combination of words lies in the radical when the form vanishes on it after any word is
put in front. -/
theorem mem_wordRadical {f : List X → R} {v : List X →₀ R} :
    v ∈ wordRadical f ↔ ∀ t : List X, wordForm f (prependWord R t v) = 0 := by
  simp [wordRadical, Submodule.mem_iInf]

/-- Putting a word in front preserves the radical. -/
theorem prependWord_mem_wordRadical {f : List X → R} (t : List X) {v : List X →₀ R}
    (hv : v ∈ wordRadical f) : prependWord R t v ∈ wordRadical f := by
  rw [mem_wordRadical] at hv ⊢
  intro t'
  rw [prependWord_prependWord]
  exact hv _

/-- The form vanishes on its radical. -/
theorem wordRadical_le_ker (f : List X → R) : wordRadical f ≤ LinearMap.ker (wordForm f) := by
  intro v hv
  rw [mem_wordRadical] at hv
  have := hv []
  rwa [prependWord_nil] at this

/-- The action of the free algebra on the letters on the formal combinations of words: a letter
acts by being put in front. -/
noncomputable def wordAction (R : Type*) [CommRing R] (X : Type*) :
    FreeAlgebra R X →ₐ[R] Module.End R (List X →₀ R) :=
  FreeAlgebra.lift R fun x => prependWord R [x]

/-- A letter acts on the combinations of words by being put in front. -/
theorem wordAction_ι (x : X) (v : List X →₀ R) :
    wordAction R X (FreeAlgebra.ι R x) v = prependWord R [x] v := by
  unfold wordAction
  rw [FreeAlgebra.lift_ι_apply]

/-- A letter sends a multiple of a word `w` to the same multiple of the word `x :: w`. -/
theorem wordAction_ι_single (x : X) (w : List X) (r : R) :
    wordAction R X (FreeAlgebra.ι R x) (Finsupp.single w r) = Finsupp.single (x :: w) r := by
  rw [wordAction_ι, prependWord_single]
  rfl

/-- The quotient of the formal combinations of words by the radical of a word form. -/
abbrev WordQuot (f : List X → R) : Type _ := (List X →₀ R) ⧸ wordRadical f

/-- The action of the free algebra on the quotient of the formal combinations of words by the
radical of a word form. -/
noncomputable def quotAction (f : List X → R) :
    FreeAlgebra R X →ₐ[R] Module.End R (WordQuot f) :=
  FreeAlgebra.lift R fun x => (wordRadical f).mapQ (wordRadical f) (prependWord R [x])
    fun _ hv => prependWord_mem_wordRadical _ hv

/-- The action on the quotient is induced by the action on the combinations of words. -/
theorem quotAction_mk (f : List X → R) (s : FreeAlgebra R X) (v : List X →₀ R) :
    quotAction f s (Submodule.Quotient.mk v) = Submodule.Quotient.mk (wordAction R X s v) := by
  induction s using FreeAlgebra.induction generalizing v with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      Submodule.Quotient.mk_smul]
  | grade1 x =>
    unfold quotAction
    rw [FreeAlgebra.lift_ι_apply, Submodule.mapQ_apply, wordAction_ι]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq,
      Submodule.Quotient.mk_add]
  | mul p q hp hq =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hq, hp]

/-- Two elements of the free algebra act in the same way on the quotient as soon as the word
form takes the same values on their actions on words, after any word is put in front. -/
theorem quotAction_eq_of_forall {f : List X → R} {p q : FreeAlgebra R X}
    (h : ∀ t w : List X, wordForm f (prependWord R t (wordAction R X p (Finsupp.single w 1))) =
      wordForm f (prependWord R t (wordAction R X q (Finsupp.single w 1)))) :
    quotAction f p = quotAction f q := by
  apply LinearMap.ext
  intro m
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [quotAction_mk, quotAction_mk, Submodule.Quotient.eq, mem_wordRadical]
  intro t
  have key : (wordForm f ∘ₗ prependWord R t) ∘ₗ (wordAction R X p - wordAction R X q) = 0 := by
    apply Finsupp.lhom_ext
    intro w r
    have hr : (Finsupp.single w r : List X →₀ R) = r • Finsupp.single w 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply]
    rw [hr, map_smul, map_smul, ← smul_sub, map_smul, map_smul, map_sub, map_sub, h t w, sub_self,
      smul_zero]
  have := LinearMap.congr_fun key v
  simpa using this

end WordForm

section Rotation

variable {R : Type*} {X : Type*} {f : List X → R} (hrot : ∀ u v, f (u ++ v) = f (v ++ u))
include hrot

/-- A function on words that is invariant under rotation: a letter inside a word can be
moved to the end, the part after it coming first. -/
theorem wordForm_mid1 (t w : List X) (x : X) : f (t ++ x :: w) = f (w ++ t ++ [x]) := by
  have := hrot (t ++ [x]) w
  simpa using this

/-- A function on words that is invariant under rotation: two consecutive letters inside a
word can be moved to the end. -/
theorem wordForm_mid2 (t w : List X) (x y : X) : f (t ++ x :: y :: w) = f (w ++ t ++ [x, y]) := by
  have := hrot (t ++ [x, y]) w
  simpa using this

/-- A function on words that is invariant under rotation: three consecutive letters inside a
word can be moved to the end. -/
theorem wordForm_mid3 (t w : List X) (x y u : X) :
    f (t ++ x :: y :: u :: w) = f (w ++ t ++ [x, y, u]) := by
  have := hrot (t ++ [x, y, u]) w
  simpa using this

end Rotation

section Descent

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

/-- The formal cup–cap element on the letters of braid words: `z⁻¹ (σ + σ⁻¹) - 1`. -/
noncomputable def capElt (z : Rˣ) (i : Fin (n - 1)) : FreeAlgebra R (Fin (n - 1) × Bool) :=
  ((z⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R (i, true) + FreeAlgebra.ι R (i, false)) - 1

variable (f : List (Fin (n - 1) × Bool) → R)

variable (hrot : ∀ u v, f (u ++ v) = f (v ++ u))
  (hcancel : ∀ v i b, f (v ++ [(i, b), (i, !b)]) = f v)

/-- The operator of a positive letter on the quotient by the radical, as a unit: its inverse is
the operator of the negative letter. -/
noncomputable def wordUnit (i : Fin (n - 1)) :
    (Module.End R (WordQuot f))ˣ where
  val := quotAction f (FreeAlgebra.ι R (i, true))
  inv := quotAction f (FreeAlgebra.ι R (i, false))
  val_inv := by
    rw [← map_mul, ← map_one (quotAction f)]
    refine quotAction_eq_of_forall fun t w => ?_
    simp only [map_mul, Module.End.mul_apply, wordAction_ι_single, prependWord_single,
      wordForm_single, map_one, Module.End.one_apply, one_mul]
    rw [wordForm_mid2 hrot t w]
    exact (hcancel (w ++ t) i true).trans (hrot w t)
  inv_val := by
    rw [← map_mul, ← map_one (quotAction f)]
    refine quotAction_eq_of_forall fun t w => ?_
    simp only [map_mul, Module.End.mul_apply, wordAction_ι_single, prependWord_single,
      wordForm_single, map_one, Module.End.one_apply, one_mul]
    rw [wordForm_mid2 hrot t w]
    exact (hcancel (w ++ t) i false).trans (hrot w t)

/-- The cup–cap operator of the operator of a letter is the operator of the formal cup–cap
element. -/
theorem cupCap_wordUnit (i : Fin (n - 1)) :
    cupCap z (wordUnit f hrot hcancel i) = quotAction f (capElt z i) := by
  unfold cupCap capElt
  rw [map_sub, map_smul, map_add, map_one]
  rfl

variable (h : Fin (n - 1) → List (Fin (n - 1) × Bool) → R)
  (hfar : ∀ v (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
    f (v ++ [(i, true), (j, true)]) = f (v ++ [(j, true), (i, true)]))
  (hbraid : ∀ v (i j : Fin (n - 1)), j.val = i.val + 1 →
    f (v ++ [(i, true), (j, true), (i, true)]) = f (v ++ [(j, true), (i, true), (j, true)]))
  (hskein : ∀ v i, f (v ++ [(i, true)]) + f (v ++ [(i, false)]) = (z : R) * (f v + h i v))
  (hkink : ∀ v i, h i (v ++ [(i, true)]) = ((a⁻¹ : Rˣ) : R) * h i v)
  (hkink' : ∀ v (i j : Fin (n - 1)) (c : Bool), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    h i (v ++ [(i, true), (j, c)]) + h i (v ++ [(i, false), (j, c)]) =
      (z : R) * (h i (v ++ [(j, c)]) + (if c then (a : R) else ((a⁻¹ : Rˣ) : R)) * h i v))

include hfar in
/-- The operators of two letters with far indices commute. -/
theorem wordUnit_comm (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    (wordUnit f hrot hcancel i : Module.End R (WordQuot f)) *
        (wordUnit f hrot hcancel j : Module.End R (WordQuot f)) =
      (wordUnit f hrot hcancel j : Module.End R (WordQuot f)) *
        (wordUnit f hrot hcancel i : Module.End R (WordQuot f)) := by
  change quotAction f _ * quotAction f _ = quotAction f _ * quotAction f _
  rw [← map_mul, ← map_mul]
  refine quotAction_eq_of_forall fun t w => ?_
  simp only [map_mul, Module.End.mul_apply, wordAction_ι_single, prependWord_single,
    wordForm_single, one_mul]
  rw [wordForm_mid2 hrot t w, wordForm_mid2 hrot t w, hfar _ i j hij]

include hbraid in
/-- The operators of two letters with neighbouring indices satisfy the braid relation. -/
theorem wordUnit_braid (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    (wordUnit f hrot hcancel i : Module.End R (WordQuot f)) *
          (wordUnit f hrot hcancel j : Module.End R (WordQuot f)) *
        (wordUnit f hrot hcancel i : Module.End R (WordQuot f)) =
      (wordUnit f hrot hcancel j : Module.End R (WordQuot f)) *
          (wordUnit f hrot hcancel i : Module.End R (WordQuot f)) *
        (wordUnit f hrot hcancel j : Module.End R (WordQuot f)) := by
  change quotAction f _ * quotAction f _ * quotAction f _ =
    quotAction f _ * quotAction f _ * quotAction f _
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  refine quotAction_eq_of_forall fun t w => ?_
  simp only [map_mul, Module.End.mul_apply, wordAction_ι_single, prependWord_single,
    wordForm_single, one_mul]
  rw [wordForm_mid3 hrot t w, wordForm_mid3 hrot t w, hbraid _ i j hij]

include hskein hkink in
/-- The operator of a letter absorbs the cup–cap operator of the same index up to `a⁻¹`. -/
theorem wordUnit_mul_cupCap (i : Fin (n - 1)) :
    (wordUnit f hrot hcancel i : Module.End R (WordQuot f)) *
        cupCap z (wordUnit f hrot hcancel i) =
      ((a⁻¹ : Rˣ) : R) • cupCap z (wordUnit f hrot hcancel i) := by
  rw [cupCap_wordUnit]
  change quotAction f _ * quotAction f _ = _
  rw [← map_mul, ← map_smul]
  refine quotAction_eq_of_forall fun t w => ?_
  simp only [capElt, map_mul, map_sub, map_add, map_smul, map_one, Module.End.mul_apply,
    Module.End.one_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    wordAction_ι_single, prependWord_single, wordForm_single, one_mul, smul_eq_mul]
  rw [wordForm_mid2 hrot t w, wordForm_mid2 hrot t w, wordForm_mid1 hrot t w,
    wordForm_mid1 hrot t w, hrot t w]
  have h0 := hskein (w ++ t) i
  have h1 := hskein (w ++ t ++ [(i, true)]) i
  have h2 := hkink (w ++ t) i
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h0 h1 h2 ⊢
  rw [h1, h0, h2, Units.inv_mul_cancel_left, Units.inv_mul_cancel_left]
  ring

include hskein hkink' in
/-- A letter of neighbouring index between two cup–cap operators of the same index can be
removed, up to `a` for a positive letter and `a⁻¹` for a negative one. -/
theorem cupCap_letter_cupCap (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1)
    (c : Bool) :
    cupCap z (wordUnit f hrot hcancel i) * quotAction f (FreeAlgebra.ι R (j, c)) *
        cupCap z (wordUnit f hrot hcancel i) =
      (if c then (a : R) else ((a⁻¹ : Rˣ) : R)) • cupCap z (wordUnit f hrot hcancel i) := by
  rw [cupCap_wordUnit]
  rw [← map_mul, ← map_mul, ← map_smul]
  refine quotAction_eq_of_forall fun t w => ?_
  simp only [capElt, map_mul, map_sub, map_add, map_smul, map_one, Module.End.mul_apply,
    Module.End.one_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    wordAction_ι_single, prependWord_single, wordForm_single, one_mul, smul_eq_mul]
  rw [wordForm_mid3 hrot t w, wordForm_mid3 hrot t w, wordForm_mid3 hrot t w,
    wordForm_mid3 hrot t w, wordForm_mid2 hrot t w, wordForm_mid2 hrot t w,
    wordForm_mid2 hrot t w, wordForm_mid2 hrot t w, wordForm_mid1 hrot t w,
    wordForm_mid1 hrot t w, wordForm_mid1 hrot t w, hrot t w]
  have h0 := hskein (w ++ t) i
  have h1 := hskein (w ++ t ++ [(j, c)]) i
  have h2 := hskein (w ++ t ++ [(i, true), (j, c)]) i
  have h3 := hskein (w ++ t ++ [(i, false), (j, c)]) i
  have h4 := hkink' (w ++ t) i j c hij
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h0 h1 h2 h3 h4 ⊢
  have hz : ((z⁻¹ : Rˣ) : R) * (z : R) = 1 := Units.inv_mul z
  linear_combination ((z⁻¹ : Rˣ) : R) * ((z⁻¹ : Rˣ) : R) * (h2 + h3) - ((z⁻¹ : Rˣ) : R) * h1 +
    ((z⁻¹ : Rˣ) : R) * h4 - (if c then (a : R) else ((a⁻¹ : Rˣ) : R)) * ((z⁻¹ : Rˣ) : R) * h0 +
    (((z⁻¹ : Rˣ) : R) * (f (w ++ (t ++ [(i, true), (j, c)])) +
        f (w ++ (t ++ [(i, false), (j, c)])) +
        h i (w ++ (t ++ [(i, true), (j, c)])) + h i (w ++ (t ++ [(i, false), (j, c)]))) -
      (f (w ++ (t ++ [(j, c)])) + (if c then (a : R) else ((a⁻¹ : Rˣ) : R)) * f (w ++ t))) * hz

include hrot hcancel hfar hbraid hskein hkink hkink' in
/-- A function `f` on braid words factors through the Birman–Murakami–Wenzl algebra as a linear
form, provided that it is invariant under rotation of the word and, at the end of a word, under
free reduction, far commutation and the braid relation, and that with an auxiliary function `h`
(the values on the words with a cup–cap at the end) it satisfies the relation
`f (v σ) + f (v σ⁻¹) = z (f v + h v)` and the two kink relations. -/
theorem exists_linearMap_of_wordFunction :
    ∃ T : BMWAlgebraB R a z n →ₗ[R] R, ∀ w : List (Fin (n - 1) × Bool),
      T ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk w)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) = f w := by
  let Ψ : BMWAlgebraB R a z n →ₐ[R] Module.End R (WordQuot f) :=
    liftCrossings a z (wordUnit f hrot hcancel)
      (fun i j hij => wordUnit_braid f hrot hcancel hbraid i j hij)
      (fun i => wordUnit_mul_cupCap a z f hrot hcancel h hskein hkink i)
      (fun i j hij => cupCap_letter_cupCap a z f hrot hcancel h hskein hkink' i j hij true)
      (fun i j hij => cupCap_letter_cupCap a z f hrot hcancel h hskein hkink' i j hij false)
      (fun i j hij => wordUnit_comm f hrot hcancel hfar i j hij)
  have hΨg : ∀ i : Fin (n - 1), Ψ (g a z i) = wordUnit f hrot hcancel i := fun i =>
    liftCrossings_g ..
  have hΨg' : ∀ i : Fin (n - 1),
      Ψ (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
        ((wordUnit f hrot hcancel i)⁻¹ : (Module.End R (WordQuot f))ˣ) := fun i =>
    lift_g_inv ..
  have key : ∀ (w u : List (Fin (n - 1) × Bool)),
      Ψ ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk w)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) (Submodule.Quotient.mk (Finsupp.single u 1)) =
      Submodule.Quotient.mk (Finsupp.single (w ++ u) 1) := by
    intro w
    induction w with
    | nil =>
      intro u
      have h1 : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
      rw [h1, map_one, map_one, Units.val_one, map_one, Module.End.one_apply, List.nil_append]
    | cons x w ih =>
      intro u
      obtain ⟨i, b⟩ := x
      have h1 : FreeGroup.mk ((i, b) :: w) = FreeGroup.mk [(i, b)] * FreeGroup.mk w := by
        rw [FreeGroup.mul_mk]
        rfl
      rw [h1, map_mul, map_mul, Units.val_mul, map_mul, Module.End.mul_apply, ih]
      cases b with
      | true =>
        have h2 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [h2, BraidGroup.mk_of]
        have h3 : ofBraid a z n (BraidGroup.σ i) = g a z i := BraidGroup.lift_σ ..
        rw [h3, hΨg]
        change quotAction f _ _ = _
        rw [quotAction_mk, wordAction_ι_single]
        rfl
      | false =>
        have h2 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h2, map_inv, BraidGroup.mk_of, map_inv]
        have h3 : ofBraid a z n (BraidGroup.σ i) = g a z i := BraidGroup.lift_σ ..
        rw [h3, hΨg']
        change quotAction f _ _ = _
        rw [quotAction_mk, wordAction_ι_single]
        rfl
  refine ⟨(wordRadical f).liftQ (wordForm f) (wordRadical_le_ker f) ∘ₗ
    (LinearMap.applyₗ (Submodule.Quotient.mk (Finsupp.single [] 1) : WordQuot f)) ∘ₗ
      Ψ.toLinearMap, fun w => ?_⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply]
  rw [key, Submodule.liftQ_apply, wordForm_single, one_mul, List.append_nil]

end Descent

section BraidWords

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

/-- The image of the braid of the empty word is `1`. -/
theorem ofBraid_mk_nil :
    ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk [])) : (BMWAlgebraB R a z n)ˣ) :
      BMWAlgebraB R a z n) = 1 := by
  have h1 : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
  rw [h1, map_one, map_one, Units.val_one]

/-- The image of the braid of a concatenation of words is the product of the images. -/
theorem ofBraid_mk_append (u v : List (Fin (n - 1) × Bool)) :
    ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk (u ++ v))) : (BMWAlgebraB R a z n)ˣ) :
      BMWAlgebraB R a z n) =
      ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk u)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) *
      ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk v)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) := by
  rw [← FreeGroup.mul_mk, map_mul, map_mul, Units.val_mul]

/-- The image of the braid of a generator is the crossing generator of the algebra. -/
theorem ofBraid_mk_singleton_true (i : Fin (n - 1)) :
    ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk [(i, true)])) : (BMWAlgebraB R a z n)ˣ) :
      BMWAlgebraB R a z n) = (g a z i : BMWAlgebraB R a z n) := by
  have h2 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
  have h3 : ofBraid a z n (BraidGroup.σ i) = g (R := R) a z i := BraidGroup.lift_σ ..
  rw [h2, BraidGroup.mk_of, h3]

/-- The image of the braid of the inverse of a generator is the inverse of the crossing
generator of the algebra. -/
theorem ofBraid_mk_singleton_false (i : Fin (n - 1)) :
    ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk [(i, false)])) : (BMWAlgebraB R a z n)ˣ) :
      BMWAlgebraB R a z n) = (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := by
  have h2 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
  have h3 : ofBraid a z n (BraidGroup.σ i) = g (R := R) a z i := BraidGroup.lift_σ ..
  rw [h2, map_inv, BraidGroup.mk_of, map_inv, h3]

/-- The image of the braid of a word is the image of its first letter times the image of the
rest. -/
theorem ofBraid_mk_cons (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk (x :: w))) : (BMWAlgebraB R a z n)ˣ) :
      BMWAlgebraB R a z n) =
      ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk [x])) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) *
      ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk w)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) :=
  ofBraid_mk_append a z [x] w

/-- The images of the braid words span the Birman–Murakami–Wenzl algebra. -/
theorem span_range_ofBraid_mk :
    Submodule.span R (Set.range fun w : List (Fin (n - 1) × Bool) =>
      ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk w)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n)) = ⊤ := by
  rw [eq_top_iff]
  intro b _
  have h1 : (1 : BMWAlgebraB R a z n) ∈
      Submodule.span R (Set.range fun w : List (Fin (n - 1) × Bool) =>
      ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk w)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n)) :=
    Submodule.subset_span ⟨[], ofBraid_mk_nil a z⟩
  have := mul_mem_of_forall_g a z _ (fun i x hx => ?_) b 1 h1
  · rwa [mul_one] at this
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      refine Submodule.subset_span ⟨(i, true) :: w, ?_⟩
      simp only
      rw [ofBraid_mk_cons, ofBraid_mk_singleton_true]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- Two linear maps on the Birman–Murakami–Wenzl algebra that agree on the images of the braid
words are equal. -/
theorem linearMap_ext_ofBraid {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : BMWAlgebraB R a z n →ₗ[R] M}
    (h : ∀ w : List (Fin (n - 1) × Bool),
      φ ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk w)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) =
      ψ ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk w)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n)) : φ = ψ := by
  apply LinearMap.ext_on (span_range_ofBraid_mk a z)
  rintro _ ⟨w, rfl⟩
  exact h w

/-- The standard map of the tower sends the image of a braid word to the image of the same word
read on more strands. -/
theorem incl_ofBraid_mk {m : ℕ} (hmn : m ≤ n) (w : List (Fin (m - 1) × Bool)) :
    incl a z hmn ((ofBraid a z m (BraidGroup.mk m (FreeGroup.mk w)) : (BMWAlgebraB R a z m)ˣ) :
        BMWAlgebraB R a z m) =
      ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk
        (w.map fun x => (Fin.castLE (Nat.sub_le_sub_right hmn 1) x.1, x.2)))) :
          (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := by
  induction w with
  | nil => rw [List.map_nil, ofBraid_mk_nil, ofBraid_mk_nil, map_one]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have e1 := ofBraid_mk_cons (R := R) a z (i, b) w
    have e2 := ofBraid_mk_cons (R := R) a z (Fin.castLE (Nat.sub_le_sub_right hmn 1) i, b)
      (w.map fun x => (Fin.castLE (Nat.sub_le_sub_right hmn 1) x.1, x.2))
    rw [List.map_cons, e1, e2, map_mul, ih]
    congr 1
    cases b with
    | true => rw [ofBraid_mk_singleton_true, ofBraid_mk_singleton_true, incl_g]
    | false => rw [ofBraid_mk_singleton_false, ofBraid_mk_singleton_false, incl_g_inv]

end BraidWords

section Family

variable {K : Type*} [Field K] (a z : Kˣ)

/-- Functions `F n` on the braid words on `n` strands that satisfy, for every `n`, the hypotheses
of `exists_linearMap_of_wordFunction`, take the value `1` on the empty word on one strand, are
multiplied by the loop value when a strand is added, and by `a` or `a⁻¹` when a strand and a
last crossing are added, are the values on braids of a Markov family, up to the powers of the
loop value. -/
theorem exists_isMarkovFamily_of_wordFunctions (hδ0 : delta a z ≠ 0)
    (F : ∀ n : ℕ, List (Fin (n - 1) × Bool) → K)
    (H : ∀ n : ℕ, Fin (n - 1) → List (Fin (n - 1) × Bool) → K)
    (hrot : ∀ n u v, F n (u ++ v) = F n (v ++ u))
    (hcancel : ∀ n v i b, F n (v ++ [(i, b), (i, !b)]) = F n v)
    (hfar : ∀ n v (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      F n (v ++ [(i, true), (j, true)]) = F n (v ++ [(j, true), (i, true)]))
    (hbraid : ∀ n v (i j : Fin (n - 1)), j.val = i.val + 1 →
      F n (v ++ [(i, true), (j, true), (i, true)]) =
        F n (v ++ [(j, true), (i, true), (j, true)]))
    (hskein : ∀ n v i,
      F n (v ++ [(i, true)]) + F n (v ++ [(i, false)]) = (z : K) * (F n v + H n i v))
    (hkink : ∀ n v i, H n i (v ++ [(i, true)]) = ((a⁻¹ : Kˣ) : K) * H n i v)
    (hkink' : ∀ n v (i j : Fin (n - 1)) (c : Bool), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      H n i (v ++ [(i, true), (j, c)]) + H n i (v ++ [(i, false), (j, c)]) =
        (z : K) * (H n i (v ++ [(j, c)]) + (if c then (a : K) else ((a⁻¹ : Kˣ) : K)) * H n i v))
    (hone : F 1 [] = 1)
    (htower : ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
      F (n + 1 + 1) (w.map fun x =>
        (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1)) 1) x.1, x.2)) =
        delta a z * F (n + 1) w)
    (hstab : ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) (b : Bool),
      F (n + 1 + 1) (((w.map fun x =>
        (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1)) 1) x.1, x.2)) :
          List (Fin (n + 1 + 1 - 1) × Bool)) ++
            ([(Fin.last n, b)] : List (Fin (n + 1 + 1 - 1) × Bool))) =
        (if b then (a : K) else ((a⁻¹ : Kˣ) : K)) * F (n + 1) w) :
    ∃ τ : ∀ n, BMWAlgebraB K a z n →ₗ[K] K, IsMarkovFamily a z τ ∧
      ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        τ (n + 1) ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) :
          (BMWAlgebraB K a z (n + 1))ˣ) : BMWAlgebraB K a z (n + 1)) =
            (delta a z)⁻¹ ^ n * F (n + 1) w := by
  choose T hT using fun n : ℕ => exists_linearMap_of_wordFunction a z (F (n + 1))
    (hrot (n + 1)) (hcancel (n + 1)) (H (n + 1)) (hfar (n + 1)) (hbraid (n + 1))
    (hskein (n + 1)) (hkink (n + 1)) (hkink' (n + 1))
  have htr : ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
      ((delta a z)⁻¹ ^ n • T n) ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) :
        (BMWAlgebraB K a z (n + 1))ˣ) : BMWAlgebraB K a z (n + 1)) =
          (delta a z)⁻¹ ^ n * F (n + 1) w := by
    intro n w
    rw [LinearMap.smul_apply, hT, smul_eq_mul]
  have hg : ∀ (n : ℕ) (b : Bool) (x : BMWAlgebraB K a z (n + 1)),
      ((delta a z)⁻¹ ^ (n + 1) • T (n + 1)) (incl a z (Nat.le_succ (n + 1)) x *
        ((ofBraid a z (n + 1 + 1) (BraidGroup.mk (n + 1 + 1)
          (FreeGroup.mk [((Fin.last n : Fin (n + 1 + 1 - 1)), b)])) :
          (BMWAlgebraB K a z (n + 1 + 1))ˣ) : BMWAlgebraB K a z (n + 1 + 1))) =
        (if b then (a : K) else ((a⁻¹ : Kˣ) : K)) * (delta a z)⁻¹ *
          ((delta a z)⁻¹ ^ n • T n) x := by
    intro n b x
    have key : ((delta a z)⁻¹ ^ (n + 1) • T (n + 1)) ∘ₗ
        LinearMap.mulRight K ((ofBraid a z (n + 1 + 1) (BraidGroup.mk (n + 1 + 1)
          (FreeGroup.mk [((Fin.last n : Fin (n + 1 + 1 - 1)), b)])) :
            (BMWAlgebraB K a z (n + 1 + 1))ˣ) :
            BMWAlgebraB K a z (n + 1 + 1)) ∘ₗ (incl a z (Nat.le_succ (n + 1))).toLinearMap =
        ((if b then (a : K) else ((a⁻¹ : Kˣ) : K)) * (delta a z)⁻¹) •
          ((delta a z)⁻¹ ^ n • T n) := by
      apply linearMap_ext_ofBraid
      intro w
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply]
      rw [incl_ofBraid_mk, ← ofBraid_mk_append, htr, hstab, LinearMap.smul_apply, htr,
        smul_eq_mul, pow_succ]
      ring
    exact LinearMap.congr_fun key x
  have htow : ∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
      ((delta a z)⁻¹ ^ (n + 1) • T (n + 1)) (incl a z (Nat.le_succ (n + 1)) x) =
        ((delta a z)⁻¹ ^ n • T n) x := by
    intro n x
    have key : ((delta a z)⁻¹ ^ (n + 1) • T (n + 1)) ∘ₗ
        (incl a z (Nat.le_succ (n + 1))).toLinearMap = (delta a z)⁻¹ ^ n • T n := by
      apply linearMap_ext_ofBraid
      intro w
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [incl_ofBraid_mk, htr, htower, htr, pow_succ]
      field_simp
    exact LinearMap.congr_fun key x
  refine ⟨unshift fun n => (delta a z)⁻¹ ^ n • T n,
    isMarkovFamily_unshift (δ := delta a z) (delta_eq_div a z) hδ0 ⟨?_, htow, ?_, ?_, ?_⟩,
    fun n w => htr n w⟩
  · rw [← ofBraid_mk_nil a z, htr, hone, pow_zero, mul_one]
  · intro n x y
    have step : ∀ (v : List (Fin (n + 1 - 1) × Bool)) (x : BMWAlgebraB K a z (n + 1)),
        ((delta a z)⁻¹ ^ n • T n) (x * ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1)
          (FreeGroup.mk v)) : (BMWAlgebraB K a z (n + 1))ˣ) : BMWAlgebraB K a z (n + 1))) =
        ((delta a z)⁻¹ ^ n • T n) (((ofBraid a z (n + 1) (BraidGroup.mk (n + 1)
          (FreeGroup.mk v)) : (BMWAlgebraB K a z (n + 1))ˣ) : BMWAlgebraB K a z (n + 1)) * x) := by
      intro v x
      have key : ((delta a z)⁻¹ ^ n • T n) ∘ₗ LinearMap.mulRight K
          ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk v)) :
            (BMWAlgebraB K a z (n + 1))ˣ) : BMWAlgebraB K a z (n + 1)) =
          ((delta a z)⁻¹ ^ n • T n) ∘ₗ LinearMap.mulLeft K
            ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk v)) :
              (BMWAlgebraB K a z (n + 1))ˣ) : BMWAlgebraB K a z (n + 1)) := by
        apply linearMap_ext_ofBraid
        intro u
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
        rw [← ofBraid_mk_append, ← ofBraid_mk_append, htr, htr, hrot]
      have := LinearMap.congr_fun key x
      simpa using this
    have key : ((delta a z)⁻¹ ^ n • T n) ∘ₗ LinearMap.mulLeft K x =
        ((delta a z)⁻¹ ^ n • T n) ∘ₗ LinearMap.mulRight K x := by
      apply linearMap_ext_ofBraid
      intro v
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
      exact step v x
    have := LinearMap.congr_fun key y
    simpa using this
  · intro n x
    have h1 := hg n true x
    have h2 := hg n false x
    rw [ofBraid_mk_singleton_true] at h1
    rw [ofBraid_mk_singleton_false] at h2
    simp only [if_true, Bool.false_eq_true, if_false, Units.val_inv_eq_inv_val] at h1 h2
    exact ⟨h1, h2⟩
  · intro n x
    have h1 := hg n true x
    have h2 := hg n false x
    rw [ofBraid_mk_singleton_true] at h1
    rw [ofBraid_mk_singleton_false] at h2
    simp only [if_true, Bool.false_eq_true, if_false, Units.val_inv_eq_inv_val] at h1 h2
    have h3 := htow n x
    have hd := delta_eq_div a z
    have hz0 : (z : K) ≠ 0 := z.ne_zero
    rw [e_eq, mul_sub, mul_one, mul_smul_comm, mul_add, map_sub, map_smul, map_add, h1, h2, h3,
      smul_eq_mul, Units.val_inv_eq_inv_val]
    have h4 : ((a : K) + (a : K)⁻¹) / (z : K) = delta a z + 1 := by rw [hd]; ring
    have h5 : (z : K)⁻¹ * ((a : K) * (delta a z)⁻¹ * ((delta a z)⁻¹ ^ n • T n) x +
        (a : K)⁻¹ * (delta a z)⁻¹ * ((delta a z)⁻¹ ^ n • T n) x) =
        ((a : K) + (a : K)⁻¹) / (z : K) * ((delta a z)⁻¹ * ((delta a z)⁻¹ ^ n • T n) x) := by
      ring
    rw [h5, h4, add_mul, mul_inv_cancel_left₀ hδ0, one_mul, add_sub_cancel_left]

end Family

end BMWAlgebraB
