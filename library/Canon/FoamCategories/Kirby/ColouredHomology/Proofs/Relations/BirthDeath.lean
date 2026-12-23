/-
A birth and a death on two storeys.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.BirthBirth

/-!
# A birth and a death

A death below a birth stacks to graphs, a fall and a rise.  A birth below a death of another pair
stacks to graphs and two lengthened arcs, one of them upside down, which become a rise and a fall
once stretched.

## Main definitions and results

* `FoamCat.KirbyColour.deathBirthCurve`, `FoamCat.KirbyColour.IsLayer.isStacked_death_birth`.
* `FoamCat.KirbyColour.birthDeathCurve`, `FoamCat.KirbyColour.IsLayer.isStacked_birth_death`.
-/

open scoped Manifold ContDiff Topology
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

theorem orient_one_sub (j : ℕ) (u : ℝ) : orient j (1 - u) = 1 - orient j u := by
  simp only [orient]; ring

/-- The upper path of a death under a number. -/
def revPath (p : ℝ → ℝ) (v : ℝ) : ℝ := p (1 - v)

theorem contDiff_revPath {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (revPath p) :=
  hp.comp (contDiff_const.sub contDiff_id)

variable {n : ℕ} {m₀ : Fin n → ℕ} {i i' : Fin n} {a c c' : ℕ}

theorem shiftNumber_injective (i : Fin n) (j : ℕ) (k : Fin n) : Injective (shiftNumber i j k) := by
  intro l l' e
  unfold shiftNumber skipPair at e
  split_ifs at e <;> omega

theorem shiftNumber_ne (i : Fin n) (j : ℕ) (l : ℕ) (t : Bool) :
    shiftNumber i j i l ≠ if t then j + 1 else j := by
  unfold shiftNumber skipPair
  cases t <;> simp only [if_true, if_false, Bool.false_eq_true] <;> split_ifs <;> omega

/-- A layer upside down, on a path. -/
theorem flipCurve_layerCurve_some {m : Fin n → ℕ} (j : ℕ) (p : Parallel m → ℝ → ℝ) (l y : ℝ → ℝ)
    (x : Parallel m) (v : ℝ) : flipCurve 1 (layerCurve j p l y (some x)) v =
      (orient x.2 v, p x (1 - orient x.2 v)) := by
  simp only [flipCurve, layerCurve, orient_one_sub, sub_sub_cancel]

/-- The curves of a death below a birth. -/
def deathBirthCurve (a c : ℕ) (p : Parallel m₀ → ℝ → ℝ) (l y : ℝ → ℝ)
    (p' : Parallel m₀ → ℝ → ℝ) (l' y' : ℝ → ℝ) : Parallel m₀ ⊕ Bool → ℝ → ℝ × ℝ
  | .inl x => graphCurve 2 x.2 (gluePath x.2 (revPath (p' x)) (p x))
  | .inr false => riseCurve a (fun w => 1 + l w) y
  | .inr true => flipCurve 2 (riseCurve c (fun w => 1 + l' w) y')

/-- The curves of a birth below a death of another pair, the arcs lengthened by `L`. -/
def birthDeathCurve (i i' : Fin n) (a c c' : ℕ) (ha : a ≤ m₀ i) (hc : c ≤ m₀ i') (L : ℝ → ℝ)
    (p : Parallel (addPair m₀ i') → ℝ → ℝ) (l y : ℝ → ℝ)
    (p' : Parallel (addPair m₀ i) → ℝ → ℝ) (l' y' : ℝ → ℝ) :
    Parallel m₀ ⊕ Bool → ℝ → ℝ × ℝ
  | .inl x => graphCurve 2 x.2 (gluePath (shiftNumber i a x.1 (newNumber i' c x))
      (p (newParallel i' c x)) (revPath (p' (newParallel i a x))))
  | .inr false => riseCurve a (fun w => l (L w)) fun w => longPlace a y
      (revPath (p' (pairParallel ha true))) (revPath (p' (pairParallel ha false))) (L w)
  | .inr true => flipCurve 2 (riseCurve c' (fun w => l' (L w)) fun w => longPlace c' y'
      (revPath (p (pairParallel hc true))) (revPath (p (pairParallel hc false))) (L w))

namespace IsLayer

section deathBirth

variable {p p' : Parallel m₀ → ℝ → ℝ} {l y l' y' : ℝ → ℝ}

/-- **A death and a birth stack.** -/
theorem isStacked_death_birth (h : IsLayer m₀ i a p l y) (h' : IsLayer m₀ i' c p' l' y') :
    IsStacked 1 1 (twoPairComp (m := m₀) i i') (layerComp i') (layerComp i)
      (deathBirthCurve a c p l y p' l' y') (fun α => flipCurve 1 (layerCurve c p' l' y' α))
      (layerCurve a p l y) (fun β => β.elim (.inr true) .inl)
      (fun β => β.elim (fun v => v) fun x => orientMap x.2 x.2 0 (1 / 2))
      (fun γ => γ.elim (.inr false) .inl)
      (fun γ => γ.elim (fun v => v) fun x => orientMap x.2 x.2 (1 / 2) (1 / 2)) := by
  have hhalf : ∀ q : ℕ, 0 < parallelSign q * ((1 / 2 : ℝ) * parallelSign q) := fun q => by
    rw [mul_left_comm, parallelSign_mul_self]; norm_num
  refine ⟨fun α => ?_, fun β => ?_, fun γ => ?_, fun β => ?_, fun γ => ?_, fun β v => ?_,
    fun γ v => ?_, fun β v hv => ?_, fun γ v hv => ?_, fun β v hv => ?_, fun γ v hv => ?_,
    fun α u hu => ?_, fun β v hv e => ?_, fun γ v hv e => ?_, fun β v hv e => ?_,
    fun γ v hv e => ?_, fun β γ v w hv hw hc e e' e'' => ?_⟩
  · rcases α with x | ⟨_ | _⟩
    · exact contDiff_graphCurve (contDiff_gluePath (contDiff_revPath (h'.contDiff_path x))
        (h.contDiff_path x))
    · exact contDiff_riseCurve (contDiff_const.add h.contDiff_level) h.contDiff_place
    · exact contDiff_flipCurve (contDiff_riseCurve (contDiff_const.add h'.contDiff_level)
        h'.contDiff_place)
  · rcases β with _ | x <;> rfl
  · rcases γ with _ | x <;> rfl
  · rcases β with _ | x
    exacts [differentiable_id, fun v => (hasDerivAt_orientMap ..).differentiableAt]
  · rcases γ with _ | x
    exacts [differentiable_id, fun v => (hasDerivAt_orientMap ..).differentiableAt]
  · rcases β with _ | x
    exacts [isParameterChange_id.deriv_pos v, deriv_orientMap_pos (hhalf _) v]
  · rcases γ with _ | x
    exacts [isParameterChange_id.deriv_pos v, deriv_orientMap_pos (hhalf _) v]
  · rcases β with _ | x
    exacts [hv, orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv]
  · rcases γ with _ | x
    exacts [hv, orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv]
  · rcases β with _ | x
    · simp only [Option.elim, deathBirthCurve, flipCurve, riseCurve, layerCurve]
      exact Prod.ext (by simp only; ring) rfl
    · simp only [Option.elim, deathBirthCurve, graphCurve, orient_orientMap, zero_add,
        flipCurve_layerCurve_some]
      rw [show 2 * (1 / 2 * orient x.2 v) = orient x.2 v by ring,
        gluePath_of_le (k := (x.2 : ℕ)) (h.path_early x) (by linarith [(orient_mem x.2 hv).2])]
      rfl
  · rcases γ with _ | x
    · rfl
    · simp only [Option.elim, deathBirthCurve, graphCurve, layerCurve, orient_orientMap]
      rw [show 2 * (1 / 2 + 1 / 2 * orient x.2 v) = 1 + orient x.2 v by ring,
        gluePath_of_ge (k := (x.2 : ℕ)) (p := revPath (p' x))
          (fun v hv => h'.path_early x (1 - v) (by linarith))
          (by linarith [(orient_mem x.2 hv).1]), add_sub_cancel_left]
  · rcases α with x | ⟨_ | _⟩
    · obtain ⟨h0, h1⟩ := orient_mem x.2 hu
      rcases le_or_gt (orient x.2 u) (1 / 2) with ho | ho
      · refine .inl ⟨some x, orient x.2 (2 * orient x.2 u),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, orientMap, orient_orient]
        rw [show (0 : ℝ) + 1 / 2 * (2 * orient x.2 u) = orient x.2 u by ring, orient_orient]
      · refine .inr ⟨some x, orient x.2 (2 * orient x.2 u - 1),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, orientMap, orient_orient]
        rw [show (1 / 2 : ℝ) + 1 / 2 * (2 * orient x.2 u - 1) = orient x.2 u by ring,
          orient_orient]
    · exact .inr ⟨none, u, hu, rfl, rfl⟩
    · exact .inl ⟨none, u, hu, rfl, rfl⟩
  · rcases β with _ | x
    · rfl
    · simp only [flipCurve_layerCurve_some] at e
      simp only [Option.elim, orientMap, e, mul_zero, add_zero]
      exact (eq_orient_of_orient_eq e).symm
  · rcases γ with _ | x
    · rfl
    · simp only [layerCurve] at e
      simp only [Option.elim, orientMap, e]
      norm_num
      exact (eq_orient_of_orient_eq e).symm
  · rcases β with _ | x
    · simp only [flipCurve, layerCurve] at e
      linarith [h'.level_pos (arcParam c (1 - v))]
    · simp only [flipCurve_layerCurve_some] at e
      simp only [Option.elim, orientMap, e]
      exact orient_mem_Ioo _ ⟨by norm_num, by norm_num⟩
  · rcases γ with _ | x
    · simp only [layerCurve] at e
      linarith [h.level_pos (arcParam a v)]
    · simp only [layerCurve] at e
      simp only [Option.elim, orientMap, e]
      exact orient_mem_Ioo _ ⟨by norm_num, by norm_num⟩
  · rcases β with _ | x
    · simp only [flipCurve, layerCurve] at e
      linarith [h'.level_pos (arcParam c (1 - v))]
    rcases γ with _ | x'
    · simp only [layerCurve] at e'
      linarith [h.level_pos (arcParam a w)]
    simp only [flipCurve_layerCurve_some] at e e''
    simp only [layerCurve] at e' e''
    simp only [layerComp, Option.elim] at hc
    rw [e, e', sub_self, h'.path_early x 0 (by norm_num), h.path_early x' 0 (by norm_num)] at e''
    obtain rfl : x = x' := parallel_ext hc (Lasagna.Strand.copyRadius_injective e'')
    simp only [Option.elim, orientMap, e, e']
    norm_num

end deathBirth

variable {p : Parallel (addPair m₀ i') → ℝ → ℝ} {l y : ℝ → ℝ}
  {p' : Parallel (addPair m₀ i) → ℝ → ℝ} {l' y' : ℝ → ℝ}
  (hs : IsSideBySide i a i' c c') (ha : a ≤ m₀ i) (hc : c ≤ m₀ i')
  (h : IsLayer (addPair m₀ i') i a p l y) (h' : IsLayer (addPair m₀ i) i' c' p' l' y')

include hs

/-- The number in the middle of the birth's parallel after the death's one. -/
theorem newNumber_pair_birth (t : Bool) :
    newNumber i' c' (pairParallel ha t) = if t then a + 1 else a := by
  rw [newNumber_eq_shiftNumber, pairParallel_val]
  cases t
  exacts [hs.bottom, hs.top]

/-- The number in the middle of the death's parallel. -/
theorem newNumber_pair_death (t : Bool) :
    newNumber i a (pairParallel hc t) = if t then c' + 1 else c' := by
  rw [newNumber_eq_shiftNumber, pairParallel_val]
  cases t
  exacts [hs.bottom', hs.top']

/-- The numbers in the middle of an old parallel. -/
theorem newNumber_new_death (x : Parallel m₀) :
    newNumber i' c' (newParallel i a x) = shiftNumber i a x.1 (newNumber i' c x) :=
  hs.commutes x.1 x.2

omit hs in
theorem newNumber_new_birth (x : Parallel m₀) :
    newNumber i a (newParallel i' c x) = shiftNumber i a x.1 (newNumber i' c x) :=
  rfl

include h h'

/-- **A birth and a death of another pair stack.** -/
theorem isStacked_birth_death :
    IsStacked 1 1 (twoPairComp (m := m₀) i i') (layerComp i) (layerComp i')
      (birthDeathCurve i i' a c c' ha hc (fun w => 2 * w) p l y p' l' y') (layerCurve a p l y)
      (fun α => flipCurve 1 (layerCurve c' p' l' y' α))
      (fun β => β.elim (.inr false) fun b =>
        (splitParallel hc b).elim .inl fun _ => .inr true)
      (fun β => β.elim (arcInner a) fun b =>
        (splitParallel hc b).elim (fun x => orientMap b.2 x.2 0 (1 / 2))
          fun t => revParam (pairParam c' t))
      (fun γ => γ.elim (.inr true) fun b =>
        (splitParallel ha b).elim .inl fun _ => .inr false)
      (fun γ => γ.elim (revParam (arcInner c')) fun b =>
        (splitParallel ha b).elim (fun x => orientMap b.2 x.2 (1 / 2) (1 / 2))
          (pairParam a)) := by
  have hcs := hs.parallelSign_eq
  have hcs₁ : parallelSign (c' + 1) = parallelSign (c + 1) := by
    rw [parallelSign_succ, parallelSign_succ, hcs]
  have hhalf : ∀ (q r : ℕ), parallelSign q = parallelSign r →
      0 < parallelSign r * ((1 / 2 : ℝ) * parallelSign q) := fun q r e => by
    rw [e, mul_left_comm, parallelSign_mul_self]; norm_num
  have dinner : ∀ j v, HasDerivAt (arcInner j)
      (parallelSign (j + 1) * ((1 / 2 : ℝ) * parallelSign (j + 1))) v := fun j v =>
    hasDerivAt_orientMap ..
  have qe : ∀ t, ∀ v ≤ (1 / 16 : ℝ),
      revPath (p' (pairParallel ha t)) v = copyRadius (if t then a + 1 else a) := fun t v hv => by
    rw [revPath, h'.path_late _ _ (by linarith), newNumber_pair_birth hs ha t]
  have qe' : ∀ t, ∀ v ≤ (1 / 16 : ℝ),
      revPath (p (pairParallel hc t)) v = copyRadius (if t then c' + 1 else c') := fun t v hv => by
    rw [revPath, h.path_late _ _ (by linarith), newNumber_pair_death hs hc t]
  have glue_le : ∀ x : Parallel m₀, ∀ v ≤ (17 / 16 : ℝ),
      gluePath (shiftNumber i a x.1 (newNumber i' c x)) (p (newParallel i' c x))
        (revPath (p' (newParallel i a x))) v = p (newParallel i' c x) v := fun x v hv =>
    gluePath_of_le (fun v hv => by
      rw [revPath, h'.path_late _ _ (by linarith), newNumber_new_death hs x]) hv
  have glue_ge : ∀ x : Parallel m₀, ∀ v : ℝ, 15 / 16 ≤ v →
      gluePath (shiftNumber i a x.1 (newNumber i' c x)) (p (newParallel i' c x))
        (revPath (p' (newParallel i a x))) v = revPath (p' (newParallel i a x)) (v - 1) :=
    fun x v hv => gluePath_of_ge (fun v hv => h.path_late _ v hv) hv
  refine ⟨fun α => ?_, fun β => ?_, fun γ => ?_, fun β => ?_, fun γ => ?_, fun β v => ?_,
    fun γ v => ?_, fun β v hv => ?_, fun γ v hv => ?_, fun β v hv => ?_, fun γ v hv => ?_,
    fun α u hu => ?_, fun β v hv e => ?_, fun γ v hv e => ?_, fun β v hv e => ?_,
    fun γ v hv e => ?_, fun β γ v w hv hw hcomp e e' e'' => ?_⟩
  · rcases α with x | ⟨_ | _⟩
    · exact contDiff_graphCurve (contDiff_gluePath (h.contDiff_path _)
        (contDiff_revPath (h'.contDiff_path _)))
    · exact contDiff_riseCurve (h.contDiff_level.comp (contDiff_const.mul contDiff_id))
        ((contDiff_longPlace h.contDiff_place (contDiff_revPath (h'.contDiff_path _))
          (contDiff_revPath (h'.contDiff_path _))).comp (contDiff_const.mul contDiff_id))
    · exact contDiff_flipCurve (contDiff_riseCurve
        (h'.contDiff_level.comp (contDiff_const.mul contDiff_id))
        ((contDiff_longPlace h'.contDiff_place (contDiff_revPath (h.contDiff_path _))
          (contDiff_revPath (h.contDiff_path _))).comp (contDiff_const.mul contDiff_id)))
  · rcases β with _ | b
    · rfl
    · rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new]; rfl
      · simp only [Option.elim, splitParallel_pair]; rfl
  · rcases γ with _ | b
    · rfl
    · rcases exists_old_or_pair ha b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new]; rfl
      · simp only [Option.elim, splitParallel_pair]; rfl
  · rcases β with _ | b
    · exact fun v => (dinner a v).differentiableAt
    · rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact fun v => (hasDerivAt_orientMap ..).differentiableAt
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        exact fun v => (hasDerivAt_revParam (differentiable_pairParam c' t) v).differentiableAt
  · rcases γ with _ | b
    · exact fun v =>
        (hasDerivAt_revParam (fun v => (dinner c' v).differentiableAt) v).differentiableAt
    · rcases exists_old_or_pair ha b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact fun v => (hasDerivAt_orientMap ..).differentiableAt
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        exact differentiable_pairParam a t
  · rcases β with _ | b
    · exact deriv_orientMap_pos (hhalf _ _ rfl) v
    · rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact deriv_orientMap_pos (hhalf _ _ (parallelSign_newNumber i' c x)) v
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        rw [(hasDerivAt_revParam (differentiable_pairParam c' t) v).deriv]
        exact deriv_pairParam_pos c' t _
  · rcases γ with _ | b
    · simp only [Option.elim]
      rw [(hasDerivAt_revParam (fun v => (dinner c' v).differentiableAt) v).deriv]
      exact deriv_orientMap_pos (hhalf _ _ rfl) _
    · rcases exists_old_or_pair ha b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact deriv_orientMap_pos (hhalf _ _ (parallelSign_newNumber i a x)) v
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        exact deriv_pairParam_pos a t v
  · rcases β with _ | b
    · exact orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv
    · rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        exact one_sub_mem (pairParam_mem c' t _ (one_sub_mem hv))
  · rcases γ with _ | b
    · exact one_sub_mem
        (orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (one_sub_mem hv))
    · rcases exists_old_or_pair ha b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        exact pairParam_mem a t v hv
  · rcases β with _ | b
    · simp only [Option.elim, birthDeathCurve, riseCurve, layerCurve, arcParam_arcInner]
      rw [(longPlace_eventuallyEq (j := a) (qe true) (qe false)
        (lt_of_le_of_lt (abs_arcParam_le a hv) (by norm_num))).eq_of_nhds]
    rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp only [Option.elim, splitParallel_new, Sum.elim_inl, birthDeathCurve, graphCurve,
        layerCurve, orient_orientMap, zero_add]
      rw [show 2 * (1 / 2 * orient (newParallel i' c x).2 v) =
          orient (newParallel i' c x).2 v by ring,
        glue_le x _ (by linarith [(orient_mem (newParallel i' c x).2 hv).2])]
    · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, birthDeathCurve,
        flipCurve_revParam, riseCurve, layerCurve]
      cases t <;> simp only [arcParam_pairParam_true, arcParam_pairParam_false, pairParallel_val,
        if_true, if_false, Bool.false_eq_true, orient_one_sub]
      · obtain ⟨h0, h1⟩ := orient_mem c hv
        rw [orient_congr hcs]
        have hab : |(-1 - (1 - orient c v))| = 2 - orient c v := by rw [abs_of_neg] <;> linarith
        rw [h'.level_eq _ (by rw [hab]; linarith), hab, longPlace,
          h'.place_left _ (by linarith), qe' true (-1 - (1 - orient c v) - 1) (by linarith),
          if_pos rfl, revPath,
          show 1 - (-(-1 - (1 - orient c v)) - 1) = orient c v by ring]
        exact Prod.ext (by simp only; ring) (by simp only; ring)
      · obtain ⟨h0, h1⟩ := orient_mem (c + 1) hv
        rw [orient_congr hcs₁]
        have hab : |1 + (1 - orient (c + 1) v)| = 2 - orient (c + 1) v := by
          rw [abs_of_pos] <;> linarith
        rw [h'.level_eq _ (by rw [hab]; linarith), hab, longPlace,
          h'.place_right _ (by linarith), qe' false (-(1 + (1 - orient (c + 1) v)) - 1)
            (by linarith), revPath,
          show 1 - (1 + (1 - orient (c + 1) v) - 1) = orient (c + 1) v by ring]
        simp only [Bool.false_eq_true, if_false]
        exact Prod.ext (by simp only; ring) (by simp only; ring)
  · rcases γ with _ | b
    · simp only [Option.elim, birthDeathCurve, flipCurve_revParam]
      simp only [riseCurve, arcParam_arcInner, flipCurve, layerCurve]
      rw [(longPlace_eventuallyEq (j := c') (qe' true) (qe' false)
        (lt_of_le_of_lt (abs_arcParam_le c' (one_sub_mem hv)) (by norm_num))).eq_of_nhds]
      exact Prod.ext (by simp only; ring) rfl
    rcases exists_old_or_pair ha b with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp only [Option.elim, splitParallel_new, Sum.elim_inl, birthDeathCurve, graphCurve,
        flipCurve_layerCurve_some, orient_orientMap]
      rw [show 2 * (1 / 2 + 1 / 2 * orient (newParallel i a x).2 v) =
          1 + orient (newParallel i a x).2 v by ring,
        glue_ge x _ (by linarith [(orient_mem (newParallel i a x).2 hv).1]), add_sub_cancel_left]
      rfl
    · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, birthDeathCurve, riseCurve,
        flipCurve_layerCurve_some]
      cases t <;> simp only [arcParam_pairParam_true, arcParam_pairParam_false, pairParallel_val,
        if_true, if_false, Bool.false_eq_true]
      · obtain ⟨h0, h1⟩ := orient_mem a hv
        have hab : |(-1 - orient a v)| = 1 + orient a v := by rw [abs_of_neg] <;> linarith
        rw [h.level_eq _ (by rw [hab]; linarith), hab, longPlace, h.place_left _ (by linarith),
          qe true (-1 - orient a v - 1) (by linarith), if_pos rfl, revPath,
          show 1 - (-(-1 - orient a v) - 1) = 1 - orient a v by ring]
        exact Prod.ext (by simp only) (by simp only; ring)
      · obtain ⟨h0, h1⟩ := orient_mem (a + 1) hv
        have hab : |1 + orient (a + 1) v| = 1 + orient (a + 1) v := abs_of_pos (by linarith)
        rw [h.level_eq _ (by rw [hab]; linarith), hab, longPlace, h.place_right _ (by linarith),
          qe false (-(1 + orient (a + 1) v) - 1) (by linarith), revPath,
          show 1 - (1 + orient (a + 1) v - 1) = 1 - orient (a + 1) v by ring]
        simp only [Bool.false_eq_true, if_false]
        exact Prod.ext rfl (by simp only; ring)
  · rcases α with x | ⟨_ | _⟩
    · obtain ⟨h0, h1⟩ := orient_mem x.2 hu
      rcases le_or_gt (orient x.2 u) (1 / 2) with ho | ho
      · refine .inl ⟨some (newParallel i' c x),
          orient (newParallel i' c x).2 (2 * orient x.2 u),
          orient_mem _ ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · simp only [Option.elim, splitParallel_new]; rfl
        · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, orient_orient]
          rw [show (0 : ℝ) + 1 / 2 * (2 * orient x.2 u) = orient x.2 u by ring, orient_orient]
      · refine .inr ⟨some (newParallel i a x),
          orient (newParallel i a x).2 (2 * orient x.2 u - 1),
          orient_mem _ ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · simp only [Option.elim, splitParallel_new]; rfl
        · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, orient_orient]
          rw [show (1 / 2 : ℝ) + 1 / 2 * (2 * orient x.2 u - 1) = orient x.2 u by ring,
            orient_orient]
    · obtain ⟨h0, h1⟩ := orient_mem (a + 1) hu
      rcases lt_or_ge (orient (a + 1) u) (1 / 4) with ho | ho
      · refine .inr ⟨some (pairParallel ha false), orient a (1 - 4 * orient (a + 1) u),
          orient_mem _ ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · simp only [Option.elim, splitParallel_pair]; rfl
        · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, pairParam, orientMap,
            orient_orient]
          rw [show 1 / 4 + -(1 / 4) * (1 - 4 * orient (a + 1) u) = orient (a + 1) u by ring,
            orient_orient]
      rcases le_or_gt (orient (a + 1) u) (3 / 4) with ho' | ho'
      · refine .inl ⟨none, orient (a + 1) (2 * orient (a + 1) u - 1 / 2),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, arcInner, orientMap, orient_orient]
        rw [show (1 / 4 : ℝ) + 1 / 2 * (2 * orient (a + 1) u - 1 / 2) = orient (a + 1) u by ring,
          orient_orient]
      · refine .inr ⟨some (pairParallel ha true), orient (a + 1) (4 * orient (a + 1) u - 3),
          orient_mem _ ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · simp only [Option.elim, splitParallel_pair]; rfl
        · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, pairParam, orientMap,
            orient_orient]
          rw [show 3 / 4 + 1 / 4 * (4 * orient (a + 1) u - 3) = orient (a + 1) u by ring,
            orient_orient]
    · obtain ⟨h0, h1⟩ := orient_mem (c' + 1) (one_sub_mem hu)
      rcases lt_or_ge (orient (c' + 1) (1 - u)) (1 / 4) with ho | ho
      · refine .inl ⟨some (pairParallel hc false),
          1 - orient c' (1 - 4 * orient (c' + 1) (1 - u)),
          one_sub_mem (orient_mem _ ⟨by linarith, by linarith⟩), ?_, ?_⟩
        · simp only [Option.elim, splitParallel_pair]; rfl
        · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, revParam, pairParam, orientMap,
            orient_orient, sub_sub_cancel]
          rw [show 1 / 4 + -(1 / 4) * (1 - 4 * orient (c' + 1) (1 - u)) =
            orient (c' + 1) (1 - u) by ring, orient_orient, sub_sub_cancel]
      rcases le_or_gt (orient (c' + 1) (1 - u)) (3 / 4) with ho' | ho'
      · refine .inr ⟨none, 1 - orient (c' + 1) (2 * orient (c' + 1) (1 - u) - 1 / 2),
          one_sub_mem (orient_mem _ ⟨by linarith, by linarith⟩), rfl, ?_⟩
        simp only [Option.elim, revParam, arcInner, orientMap, orient_orient, sub_sub_cancel]
        rw [show (1 / 4 : ℝ) + 1 / 2 * (2 * orient (c' + 1) (1 - u) - 1 / 2) =
          orient (c' + 1) (1 - u) by ring, orient_orient, sub_sub_cancel]
      · refine .inl ⟨some (pairParallel hc true),
          1 - orient (c' + 1) (4 * orient (c' + 1) (1 - u) - 3),
          one_sub_mem (orient_mem _ ⟨by linarith, by linarith⟩), ?_, ?_⟩
        · simp only [Option.elim, splitParallel_pair]; rfl
        · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, revParam, pairParam, orientMap,
            orient_orient, sub_sub_cancel]
          rw [show 3 / 4 + 1 / 4 * (4 * orient (c' + 1) (1 - u) - 3) =
            orient (c' + 1) (1 - u) by ring, orient_orient, sub_sub_cancel]
  · rcases β with _ | b
    · simp only [layerCurve] at e
      linarith [h.level_pos (arcParam a v)]
    simp only [layerCurve] at e
    rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, e, mul_zero, add_zero]
      rw [← orient_congr (parallelSign_newNumber i' c x)]
      exact (eq_orient_of_orient_eq e).symm
    · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, revParam]
      cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e <;>
        simp only [pairParam, orientMap, orient_one_sub]
      · rw [orient_congr hcs, e]
        norm_num
        rw [orient_succ, sub_zero, orient_congr hcs]
        linarith [eq_orient_of_orient_eq e, orient_one_sub c 0,
          show orient c (1 - 0) = orient c 1 by norm_num]
      · rw [orient_congr hcs₁, e]
        norm_num
        linarith [eq_orient_of_orient_eq e, orient_one_sub (c + 1) 0,
          show orient (c + 1) (1 - 0) = orient (c + 1) 1 by norm_num]
  · rcases γ with _ | b
    · simp only [flipCurve, layerCurve] at e
      linarith [h'.level_pos (arcParam c' (1 - v))]
    simp only [flipCurve_layerCurve_some] at e
    rcases exists_old_or_pair ha b with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, e]
      norm_num
      rw [← orient_congr (parallelSign_newNumber i a x)]
      exact (eq_orient_of_orient_eq e).symm
    · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
      cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e <;>
        simp only [pairParam, orientMap, e] <;> norm_num
      · rw [orient_succ, sub_zero]
        exact (eq_orient_of_orient_eq e).symm
      · exact (eq_orient_of_orient_eq e).symm
  · rcases β with _ | b
    · simp only [Option.elim, arcInner, orientMap]
      obtain ⟨h0, h1⟩ := orient_mem (a + 1) (show v ∈ Icc (0 : ℝ) 1 by
        rcases hv with rfl | rfl <;> simp)
      exact orient_mem_Ioo _ ⟨by linarith, by linarith⟩
    simp only [layerCurve] at e
    rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, e]
      exact orient_mem_Ioo _ ⟨by norm_num, by norm_num⟩
    · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, revParam]
      cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e <;>
        simp only [pairParam, orientMap, orient_one_sub]
      · rw [orient_congr hcs, e]
        obtain ⟨h0, h1⟩ := orient_mem_Ioo (c' + 1)
          (show (1 / 4 + -(1 / 4) * (1 - 1) : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
        exact ⟨by linarith, by linarith⟩
      · rw [orient_congr hcs₁, e]
        obtain ⟨h0, h1⟩ := orient_mem_Ioo (c + 1)
          (show (3 / 4 + 1 / 4 * (1 - 1) : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
        exact ⟨by linarith, by linarith⟩
  · rcases γ with _ | b
    · simp only [Option.elim, revParam, arcInner, orientMap]
      obtain ⟨h0, h1⟩ := orient_mem (c' + 1) (show 1 - v ∈ Icc (0 : ℝ) 1 by
        rcases hv with rfl | rfl <;> simp)
      obtain ⟨h2, h3⟩ := orient_mem_Ioo (c' + 1)
        (show 1 / 4 + 1 / 2 * orient (c' + 1) (1 - v) ∈ Ioo (0 : ℝ) 1 from
          ⟨by linarith, by linarith⟩)
      exact ⟨by linarith, by linarith⟩
    simp only [flipCurve_layerCurve_some] at e
    rcases exists_old_or_pair ha b with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, e]
      exact orient_mem_Ioo _ ⟨by norm_num, by norm_num⟩
    · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
      cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e <;>
        simp only [pairParam, orientMap, e] <;> exact orient_mem_Ioo _ ⟨by norm_num, by norm_num⟩
  · have arcEnd : ∀ {j : ℕ} {u : ℝ} {y : ℝ → ℝ},
        (∀ w ≤ -(15 / 16 : ℝ), y w = copyRadius j) →
        (∀ w ≥ (15 / 16 : ℝ), y w = copyRadius (j + 1)) → (u = 0 ∨ u = 1) →
        ∃ t : Bool, orient (j + 1) u = (if t then 1 else 0) ∧
          y (arcParam j u) = copyRadius (if t then j + 1 else j) := by
      intro j u y hl hr hu
      rcases arcParam_end j hu with ha | ha
      · exact ⟨false, by rw [arcParam] at ha; simp only [Bool.false_eq_true, if_false]; linarith,
          by rw [ha]; exact hl _ (by norm_num)⟩
      · exact ⟨true, by rw [arcParam] at ha; simp only [if_true]; linarith,
          by rw [ha]; exact hr _ (by norm_num)⟩
    rcases β with _ | b
    · obtain ⟨t, ho, hy⟩ := arcEnd h.place_left h.place_right hv
      simp only [layerCurve] at e''
      rw [hy] at e''
      rcases γ with _ | b'
      · simp only [layerComp, Option.elim] at hcomp
        obtain ⟨t', ho', hy'⟩ := arcEnd h'.place_left h'.place_right
          (show 1 - w = 0 ∨ 1 - w = 1 by rcases hw with rfl | rfl <;> simp)
        simp only [flipCurve, layerCurve, hy'] at e''
        have := Lasagna.Strand.copyRadius_injective e''
        exfalso
        refine shiftNumber_ne i a (if t' then c + 1 else c) t ?_
        subst hcomp
        rw [this]
        cases t'
        exacts [hs.bottom', hs.top']
      simp only [flipCurve_layerCurve_some] at e' e''
      simp only [layerComp, Option.elim] at hcomp
      rw [e', sub_zero, h'.path_late b' 1 (by norm_num)] at e''
      have hn := Lasagna.Strand.copyRadius_injective e''
      rcases exists_old_or_pair ha b' with ⟨x, rfl⟩ | ⟨t', rfl⟩
      · exfalso
        refine shiftNumber_ne i a (newNumber i' c x) t ?_
        rw [hn, newNumber_new_death hs x, show x.1 = i from hcomp.symm]
      · rw [newNumber_pair_birth hs ha t'] at hn
        have htt : t = t' := by cases t <;> cases t' <;> simp at hn ⊢
        subst htt
        simp only [Option.elim, splitParallel_pair, Sum.elim_inr, true_and]
        cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e' ho <;>
          simp only [arcInner, pairParam, orientMap, e', ho] <;> norm_num
    simp only [layerCurve] at e e''
    rw [e, h.path_late b 1 (by norm_num)] at e''
    rcases γ with _ | b'
    · obtain ⟨t', ho', hy'⟩ := arcEnd h'.place_left h'.place_right
        (show 1 - w = 0 ∨ 1 - w = 1 by rcases hw with rfl | rfl <;> simp)
      simp only [flipCurve, layerCurve, hy'] at e''
      simp only [layerComp, Option.elim] at hcomp
      have hn := Lasagna.Strand.copyRadius_injective e''
      have hct : (if t' then c' + 1 else c') =
          shiftNumber i a i' (if t' then c + 1 else c) := by
        cases t'
        exacts [hs.bottom'.symm, hs.top'.symm]
      rw [hct, newNumber_eq_shiftNumber,
        show shiftNumber i a b.1 b.2 = shiftNumber i a i' b.2 from
          congrArg (shiftNumber i a · b.2) hcomp] at hn
      have hn' := shiftNumber_injective i a i' hn
      rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · exfalso
        refine shiftNumber_ne i' c x.2 t' ?_
        rw [← hn']
        exact congrArg (shiftNumber i' c · x.2) hcomp.symm
      · have htt : t = t' := by cases t <;> cases t' <;> simp [pairParallel_val] at hn' ⊢
        subst htt
        simp only [Option.elim, splitParallel_pair, Sum.elim_inr, true_and, revParam]
        cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e ho' <;>
          simp only [arcInner, pairParam, orientMap, orient_one_sub] <;>
          simp only [orient_one_sub] at ho'
        · rw [orient_congr hcs, e, ho']
          norm_num
        · rw [orient_congr hcs₁] at ho' ⊢
          rw [e, ho']
          norm_num
    simp only [flipCurve_layerCurve_some] at e' e''
    simp only [layerComp, Option.elim] at hcomp
    rw [e', sub_zero, h'.path_late b' 1 (by norm_num)] at e''
    have hn := Lasagna.Strand.copyRadius_injective e''
    rcases exists_old_or_pair hc b with ⟨x, rfl⟩ | ⟨t, rfl⟩ <;>
      rcases exists_old_or_pair ha b' with ⟨x', rfl⟩ | ⟨t', rfl⟩
    · rw [newNumber_new_death hs x', newNumber_new_birth x] at hn
      have hxx : x.1 = x'.1 := hcomp
      rw [← hxx] at hn
      have hn' := shiftNumber_injective i a x.1 hn
      have hval : (x.2 : ℕ) = x'.2 := by
        rw [newNumber_eq_shiftNumber, newNumber_eq_shiftNumber,
          show shiftNumber i' c x'.1 x'.2 = shiftNumber i' c x.1 x'.2 from
            congrArg (shiftNumber i' c · x'.2) hxx.symm] at hn'
        exact shiftNumber_injective i' c x.1 hn'
      obtain rfl : x = x' := parallel_ext hxx hval
      simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, e, e']
      norm_num
    · exfalso
      rw [newNumber_pair_birth hs ha t'] at hn
      refine shiftNumber_ne i a (newNumber i' c x) t' ?_
      rw [← hn, newNumber_new_birth x, show x.1 = i from hcomp]
    · exfalso
      rw [newNumber_pair_death hs hc t] at hn
      refine shiftNumber_ne i' c' (newNumber i a x') t ?_
      rw [hn, newNumber_eq_shiftNumber]
      exact congrArg (shiftNumber i' c' · (newNumber i a x')) hcomp
    · exfalso
      rw [newNumber_pair_birth hs ha t', newNumber_eq_shiftNumber, pairParallel_val] at hn
      obtain rfl : i' = i := hcomp
      exact shiftNumber_ne _ _ _ t' hn

end IsLayer

end FoamCat.KirbyColour

end
