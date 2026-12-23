import Canon.Lemmas.BorderedFloer.CurveClassification.Smoothing
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Classification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Word curves in the classification of closed curves

The curve of a word of unit steps is the polygon of that word, so its holonomy is the product of
its letters.  Reduced words give freely homotopic curves only when one is a rotation of the other,
every closed curve that is not null-homotopic is freely homotopic to the curve of a reduced word,
and every free homotopy class contains an immersed curve.  The free homotopy class of a curve is a
proper power exactly when its holonomy is one.

## Main definitions

* `BorderedFloer.DecoratedCurve.IsProperPower`: curves homotopic to a proper multiple.

## Main results

* `BorderedFloer.PuncturedTorus.holonomy_wordCurve`.
* `BorderedFloer.PuncturedTorus.exists_rotation_of_isFreelyHomotopic`.
* `BorderedFloer.PuncturedTorus.exists_isReducedWord`.
* `BorderedFloer.PuncturedTorus.exists_isImmersedCurve_holonomy`.
* `BorderedFloer.PuncturedTorus.isProperPower_iff`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer

/-- The free homotopy class of the curve is a proper power: the curve is freely homotopic to an
immersed curve run round several times.  A periodic curve has such a class; for pulled tight curves
the converse holds. -/
def DecoratedCurve.IsProperPower (c : DecoratedCurve) : Prop :=
  ∃ (δ : ℝ → ℝ × ℝ) (n : ℕ), 2 ≤ n ∧ IsImmersedCurve δ ∧
    IsFreelyHomotopic c.curve fun t => δ (n * t)

namespace PuncturedTorus

/-- The letter of a direction: left and right for the first generator, down and up for the
second. -/
def dirLetter (d : ZMod 4) : Fin 2 × Bool :=
  if d = 0 then (1, false) else if d = 1 then (0, false) else if d = 2 then (1, true) else (0, true)

/-- The letters of a word of steps. -/
def wordLetters {k : ℕ} (w : Fin (k + 1) → ZMod 4) : List (Fin 2 × Bool) :=
  List.ofFn fun i => dirLetter (w i)

/-- The letter determines the direction. -/
theorem dirLetter_injective : Function.Injective dirLetter := by
  unfold Function.Injective
  decide

/-- Every letter is that of a direction. -/
theorem dirLetter_surjective : Function.Surjective dirLetter := by
  unfold Function.Surjective
  decide

/-- The lattice vector of a letter is the step of its direction. -/
theorem latticePoint_stepOf_dirLetter (d : ZMod 4) :
    latticePoint (stepOf (some (dirLetter d))) = stepVector d := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp +decide [stepOf, stepVector, latticePoint]

/-- Opposite directions have inverse letters. -/
theorem dirLetter_add_two (d : ZMod 4) :
    dirLetter (d + 2) = ((dirLetter d).1, !(dirLetter d).2) := by
  revert d; decide

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- The curve of a word is the polygon of its letters. -/
theorem wordCurve_eq_polygon (w : Fin (k + 1) → ZMod 4) :
    wordCurve w = polygon ((wordLetters w).map some) := by
  set l := (wordLetters w).map some with hl_def
  have hlen : l.length = k + 1 := by simp [l, wordLetters]
  have hl : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; omega)
  have hstep : ∀ j, latticePoint (stepOf (stepAt hl j)) = CurveClassification.wordStep w j := by
    intro j
    have h0 := Int.emod_nonneg j (show ((k : ℤ) + 1) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos j (show (0 : ℤ) < k + 1 by omega)
    simp only [stepAt, hlen, CurveClassification.wordStep]
    simp only [l, wordLetters, List.getElem_map, List.getElem_ofFn, latticePoint_stepOf_dirLetter]
    congr 2
    ext
    simp only [Fin.ofNat, Nat.cast_add, Nat.cast_one]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hv : wordVertex w = fun j => centre (corner l j) := by
    refine eq_of_succ_sub_eq ?_ fun j => ?_
    · rw [wordVertex, Int.zero_emod, Finset.filter_false_of_mem (fun i _ => by omega)]
      simp [centre]
    · rw [CurveClassification.wordVertex_add_one, corner_succ hl, centre_add, hstep]
      abel
  funext t
  rw [wordCurve, polygon, hlen, interp, hv]
  simp only [Nat.cast_add, Nat.cast_one, corner_succ hl, centre_add, hstep, add_sub_cancel_left]
  rfl

/-- The curve of a word is a closed curve. -/
theorem isClosedCurve_wordCurve (w : Fin (k + 1) → ZMod 4) : IsClosedCurve (wordCurve w) := by
  rw [wordCurve_eq_polygon]
  exact isClosedCurve_polygon (by simp [wordLetters])

/-- The holonomy of the curve of a word is the product of its letters. -/
theorem holonomy_wordCurve (w : Fin (k + 1) → ZMod 4) :
    holonomy (wordCurve w) = ConjClasses.mk (FreeGroup.mk (wordLetters w)) := by
  rw [wordCurve_eq_polygon, holonomy_polygon (by simp [wordLetters])]
  simp [List.reduceOption, List.filterMap_map]

/-- A word of steps is reduced exactly when its letters are cyclically reduced. -/
theorem isReducedWord_iff :
    IsReducedWord w ↔ FreeGroup.IsCyclicallyReduced (wordLetters w) := by
  have key : ∀ a b : ZMod 4,
      ((dirLetter a).1 = (dirLetter b).1 → (dirLetter a).2 = (dirLetter b).2) ↔ b ≠ a + 2 := by
    decide
  have hlen : (wordLetters w).length = k + 1 := by simp [wordLetters]
  rw [FreeGroup.isCyclicallyReduced_iff, FreeGroup.IsReduced, List.isChain_iff_getElem]
  have hlast : (wordLetters w).getLast? = some (dirLetter (w (Fin.last k))) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [wordLetters, List.getElem_ofFn, List.length_ofFn]
    rfl
  have hhead : (wordLetters w).head? = some (dirLetter (w 0)) := by
    simp [wordLetters]
  simp only [hlast, hhead, Option.mem_def, Option.some.injEq, forall_eq', key]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [wordLetters, List.getElem_ofFn]
      rw [key]
      have hi' : i + 1 < k + 1 := hlen ▸ hi
      have e : (⟨i, by omega⟩ : Fin (k + 1)) + 1 = ⟨i + 1, hi'⟩ :=
        Fin.ext (by rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))])
      rw [← e]
      exact h _
    · have := h (Fin.last k)
      rwa [Fin.last_add_one] at this
  · rintro ⟨h, h'⟩ i
    rcases (Fin.le_last i).eq_or_lt with rfl | hi
    · rwa [Fin.last_add_one]
    · have hi' : (i : ℕ) + 1 < k + 1 := by
        have := Fin.lt_def.1 hi
        simp at this
        omega
      have := h i (lt_of_lt_of_eq hi' hlen.symm)
      simp only [wordLetters, List.getElem_ofFn] at this
      rw [key] at this
      have e : i + 1 = ⟨(i : ℕ) + 1, hi'⟩ := Fin.ext (Fin.val_add_one_of_lt hi)
      rw [e]
      exact this

/-- A cyclically reduced word stands for the identity only when it is empty. -/
theorem eq_nil_of_mk_eq_one {L : List (Fin 2 × Bool)} (hL : FreeGroup.IsCyclicallyReduced L)
    (h : FreeGroup.mk L = 1) : L = [] := by
  rw [FreeGroup.one_eq_mk] at h
  have := FreeGroup.reduce.sound h
  rwa [hL.isReduced.reduce_eq, FreeGroup.IsReduced.nil.reduce_eq] at this

/-- The curve of a reduced word is not null-homotopic. -/
theorem holonomy_wordCurve_ne_one (hw : IsReducedWord w) :
    holonomy (wordCurve w) ≠ ConjClasses.mk 1 := by
  rw [holonomy_wordCurve, Ne, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
  intro h
  simpa [wordLetters] using eq_nil_of_mk_eq_one (isReducedWord_iff.1 hw) h

/-- The holonomy of a constant curve is trivial. -/
theorem holonomy_const {x : ℝ × ℝ} (h : IsClosedCurve fun _ => x) :
    holonomy (fun _ => x) = ConjClasses.mk 1 := by
  have hw : IsSheet (fun _ : ℝ => x) fun _ => (1 : FreeGroup (Fin 2)) := fun a i _ =>
    Filter.Eventually.of_forall fun b => rfl
  rw [holonomy_eq hw h]
  simp

/-- A closed curve is null-homotopic exactly when its holonomy is trivial. -/
theorem isNullHomotopic_iff {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) :
    (∃ x, IsFreelyHomotopic γ fun _ => x) ↔ holonomy γ = ConjClasses.mk 1 := by
  constructor
  · rintro ⟨x, hx⟩
    rw [holonomy_eq_of_isFreelyHomotopic hx,
      holonomy_const (isClosedCurve_of_isFreelyHomotopic hx).2]
  · intro e
    have hc : IsClosedCurve fun _ : ℝ => centre 0 :=
      ⟨continuous_const, ⟨0, fun _ => by simp⟩, fun _ q => Chart.ne_latticePoint_of_mem_hull
        (i := .square 0) (by simp [centre, Chart.hull]; norm_num) q⟩
    exact ⟨centre 0, (isFreelyHomotopic_iff_holonomy_eq h hc).2 (e.trans (holonomy_const hc).symm)⟩

/-- A nonempty cyclically reduced word is the list of letters of a reduced word of steps. -/
theorem exists_wordLetters_eq {L : List (Fin 2 × Bool)} (hL : FreeGroup.IsCyclicallyReduced L)
    (hne : L ≠ []) :
    ∃ (k : ℕ) (w : Fin (k + 1) → ZMod 4), IsReducedWord w ∧ wordLetters w = L := by
  obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 :=
    ⟨L.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
  choose d hd using fun i : Fin (k + 1) => dirLetter_surjective (L[(i : ℕ)]'(by omega))
  have e : wordLetters d = L := List.ext_getElem (by simp [wordLetters, hk]) fun i h1 h2 => by
    simp only [wordLetters, List.getElem_ofFn, hd]
  exact ⟨k, d, isReducedWord_iff.2 (e ▸ hL), e⟩

/-- Every closed curve that is not null-homotopic is freely homotopic to the curve of a reduced
word. -/
theorem exists_isReducedWord {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ)
    (hne : ∀ x, ¬ IsFreelyHomotopic γ fun _ => x) :
    ∃ (k : ℕ) (w : Fin (k + 1) → ZMod 4), IsReducedWord w ∧ IsFreelyHomotopic γ (wordCurve w) := by
  obtain ⟨g, hg⟩ := ConjClasses.mk_surjective (holonomy γ)
  set L := FreeGroup.reduceCyclically g.toWord with hL
  have hconj : IsConj (FreeGroup.mk L) g := by
    refine isConj_iff.2 ⟨FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord), ?_⟩
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, hL,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  have hLne : L ≠ [] := fun e => by
    obtain ⟨x, hx⟩ := (isNullHomotopic_iff h).2 (by
      rw [← hg, ConjClasses.mk_eq_mk_iff_isConj]
      rw [e, ← FreeGroup.one_eq_mk] at hconj
      exact hconj.symm)
    exact hne x hx
  obtain ⟨k, w, hw, hwL⟩ := exists_wordLetters_eq
    (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord) hLne
  refine ⟨k, w, hw, (isFreelyHomotopic_iff_holonomy_eq h (isClosedCurve_wordCurve w)).2 ?_⟩
  rw [holonomy_wordCurve, hwL, ← hg, ConjClasses.mk_eq_mk_iff_isConj]
  exact hconj.symm

/-- Reduced words with freely homotopic curves are rotations of each other. -/
theorem exists_rotation_of_isFreelyHomotopic (hw : IsReducedWord w) (hw' : IsReducedWord w')
    (h : IsFreelyHomotopic (wordCurve w) (wordCurve w')) :
    ∃ (e : k = k') (s : Fin (k + 1)),
      ∀ i : Fin (k + 1), w' (Fin.cast (by rw [e]) i) = w (i + s) := by
  have h' := holonomy_eq_of_isFreelyHomotopic h
  rw [holonomy_wordCurve, holonomy_wordCurve, ConjClasses.mk_eq_mk_iff_isConj] at h'
  obtain ⟨n, hn⟩ :=
    (isReducedWord_iff.1 hw).isRotated_of_isConj (isReducedWord_iff.1 hw') h'
  have hk : k = k' := by simpa [wordLetters] using congrArg List.length hn
  subst hk
  refine ⟨rfl, Fin.ofNat (k + 1) n, fun i => dirLetter_injective ?_⟩
  have h2 : (wordLetters w')[(i : ℕ)]'(by simp [wordLetters]; omega) =
      ((wordLetters w).rotate n)[(i : ℕ)]'(by simp [wordLetters]; omega) := by simp only [hn]
  rw [List.getElem_rotate] at h2
  simp only [wordLetters, List.getElem_ofFn, List.length_ofFn] at h2
  rw [Fin.cast_refl]
  simp only [id_eq]
  rw [show (i + Fin.ofNat (k + 1) n) = ⟨((i : ℕ) + n) % (k + 1), Nat.mod_lt _ (by omega)⟩ from
    Fin.ext (by simp [Fin.val_add, Fin.ofNat])]
  exact h2

/-- The word run backwards, with every step turned round, gives the curve run backwards. -/
theorem isFreelyHomotopic_wordCurve_reverse (w : Fin (k + 1) → ZMod 4) :
    IsFreelyHomotopic (fun t => wordCurve w (-t)) (wordCurve fun i => w (Fin.rev i) + 2) := by
  refine (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_reverse (isClosedCurve_wordCurve w))
    (isClosedCurve_wordCurve _)).2 ?_
  obtain ⟨v, hv⟩ := exists_isSheet_of_isClosedCurve (isClosedCurve_wordCurve w)
  have he := (holonomy_eq hv (isClosedCurve_wordCurve w)).symm.trans (holonomy_wordCurve w)
  rw [ConjClasses.mk_eq_mk_iff_isConj] at he
  rw [holonomy_reverse hv (isClosedCurve_wordCurve w), holonomy_wordCurve,
    ConjClasses.mk_eq_mk_iff_isConj]
  have hinv : wordLetters (fun i => w (Fin.rev i) + 2) = FreeGroup.invRev (wordLetters w) := by
    refine List.ext_getElem (by simp [wordLetters, FreeGroup.invRev]) fun i h1 h2 => ?_
    simp only [wordLetters, FreeGroup.invRev, List.getElem_ofFn, List.getElem_reverse,
      List.getElem_map, List.length_map, List.length_ofFn, dirLetter_add_two]
    have e : Fin.rev (⟨i, by simpa [wordLetters] using h1⟩ : Fin (k + 1)) =
        ⟨k + 1 - 1 - i, by omega⟩ := Fin.ext (by simp [Fin.rev])
    rw [e]
  rw [hinv, ← FreeGroup.inv_mk]
  obtain ⟨c, hc⟩ := isConj_iff.1 he
  exact isConj_iff.2 ⟨c, by rw [← hc]; group⟩

/-- A round loop inside one square. -/
def smallCircle (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + Real.cos (2 * Real.pi * t) / 4, 1 / 2 + Real.sin (2 * Real.pi * t) / 4)

/-- Every free homotopy class contains an immersed curve. -/
theorem exists_isImmersedCurve_holonomy (c : ConjClasses (FreeGroup (Fin 2))) :
    ∃ γ, IsImmersedCurve γ ∧ holonomy γ = c := by
  by_cases hc : c = ConjClasses.mk 1
  · have hsq : ∀ t, smallCircle t ∈ (Chart.square 0).hull := fun t => by
      have := Real.cos_le_one (2 * Real.pi * t)
      have := Real.neg_one_le_cos (2 * Real.pi * t)
      have := Real.sin_le_one (2 * Real.pi * t)
      have := Real.neg_one_le_sin (2 * Real.pi * t)
      simp [smallCircle, Chart.hull]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have hper : ∀ t, smallCircle (t + 1) = smallCircle t + latticePoint 0 := fun t => by
      simp [smallCircle, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
    have hclosed : IsClosedCurve smallCircle :=
      ⟨by unfold smallCircle; fun_prop, ⟨0, hper⟩, fun t =>
        Chart.ne_latticePoint_of_mem_hull (hsq t)⟩
    refine ⟨smallCircle, ⟨hclosed, by unfold smallCircle; fun_prop, fun t h => ?_⟩, ?_⟩
    · have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hd : HasDerivAt smallCircle (-Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 4,
          Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 4) t :=
        ((hl.cos.div_const 4).const_add _).prodMk ((hl.sin.div_const 4).const_add _)
      rw [hd.deriv] at h
      simp [Prod.ext_iff, Real.pi_ne_zero] at h
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [h.1, h.2] at this
      norm_num at this
    · rw [hc]
      refine (isNullHomotopic_iff hclosed).1 ⟨centre 0, ?_⟩
      exact isFreelyHomotopic_of_segment hclosed.1 continuous_const hper (fun _ => by simp)
        fun t u hu => Chart.ne_latticePoint_of_mem_hull
          (Chart.convex_hull _ (hsq t) (by simp [centre, Chart.hull]; norm_num)
            (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _))
  · obtain ⟨γ, hγ, rfl⟩ := exists_holonomy_eq c
    obtain ⟨k, w, hw, hγw⟩ := exists_isReducedWord hγ fun x hx =>
      hc ((isNullHomotopic_iff hγ).1 ⟨x, hx⟩)
    exact ⟨_, CurveClassification.isImmersedCurve_roundedCurve w hw,
      (holonomy_eq_of_isFreelyHomotopic
        (CurveClassification.isFreelyHomotopic_roundedCurve w hw)).trans
        (holonomy_eq_of_isFreelyHomotopic hγw).symm⟩

/-- Every closed curve is freely homotopic to an immersed one. -/
theorem exists_isImmersedCurve_isFreelyHomotopic {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) :
    ∃ δ, IsImmersedCurve δ ∧ IsFreelyHomotopic γ δ := by
  obtain ⟨δ, hδ, hh⟩ := exists_isImmersedCurve_holonomy (holonomy γ)
  exact ⟨δ, hδ, (isFreelyHomotopic_iff_holonomy_eq h hδ.1).2 hh.symm⟩

/-- The class of a decorated curve is a proper power exactly when its holonomy is one. -/
theorem isProperPower_iff (c : DecoratedCurve) :
    c.IsProperPower ↔
      ∃ (g : FreeGroup (Fin 2)) (n : ℕ), 2 ≤ n ∧ holonomy c.curve = ConjClasses.mk (g ^ n) := by
  constructor
  · rintro ⟨δ, n, hn, hδ, h⟩
    obtain ⟨v, hv⟩ := exists_isSheet_of_isClosedCurve hδ.1
    exact ⟨_, n, hn, (holonomy_eq_of_isFreelyHomotopic h).trans (holonomy_comp_mul hv hδ.1 n)⟩
  · rintro ⟨g, n, hn, hg⟩
    obtain ⟨δ, hδ, hδg⟩ := exists_isImmersedCurve_holonomy (ConjClasses.mk g)
    refine ⟨δ, n, hn, hδ, (isFreelyHomotopic_iff_holonomy_eq c.isImmersed.1
      (isClosedCurve_comp_mul hδ.1 n)).2 ?_⟩
    obtain ⟨v, hv⟩ := exists_isSheet_of_isClosedCurve hδ.1
    rw [holonomy_eq hv hδ.1, ConjClasses.mk_eq_mk_iff_isConj] at hδg
    rw [hg, holonomy_comp_mul hv hδ.1, ConjClasses.mk_eq_mk_iff_isConj]
    obtain ⟨a, ha⟩ := isConj_iff.1 hδg.symm
    exact isConj_iff.2 ⟨a, by rw [← ha, conj_pow]⟩

/-- The word of a curve whose class is no proper power is no proper power. -/
theorem not_pow_of_not_isProperPower {c : DecoratedCurve} (hc : ¬ c.IsProperPower)
    (h : IsFreelyHomotopic c.curve (wordCurve w)) (g : FreeGroup (Fin 2)) {n : ℕ} (hn : 2 ≤ n) :
    FreeGroup.mk (wordLetters w) ≠ g ^ n := fun e =>
  hc ((isProperPower_iff c).2
    ⟨g, n, hn, by rw [holonomy_eq_of_isFreelyHomotopic h, holonomy_wordCurve, e]⟩)

end PuncturedTorus

end BorderedFloer
