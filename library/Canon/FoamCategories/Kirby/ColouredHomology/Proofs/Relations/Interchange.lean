/-
Births and deaths of two pairs commute.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.BirthDeath

/-!
# Interchange of two pairs

With their lengthened arcs stretched, the two stacks of two pairs taken in either order consist of
graphs, rises and falls with equal ends, so they are homotopic and have equal maps.

## Main results

* `FoamCat.KirbyColour.birthMap_comp_comm`, `FoamCat.KirbyColour.deathMap_comp_comm`,
  `FoamCat.KirbyColour.deathMap_comp_birthMap_comm`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {R : Type} [CommRing R]
  {N : ℕ} (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L)

/-- Changed parameters keep the map of a picture upside down. -/
theorem IsPlanar.map_flip_comp_parameter {m m' : Fin n → ℕ} {κ : Type} [Finite κ]
    {comp : κ → Fin n} {d : ℝ} {c : κ → ℝ → ℝ × ℝ} (h : IsPlanar d m m' comp c)
    {φ : κ → ℝ → ℝ} (hφ : ∀ α, IsParameterChange (φ α)) (hd : 0 < d) :
    (h.comp_parameter hφ).flip.map A T hd = h.flip.map A T hd := by
  have e : (fun α => flipCurve d fun u => c α (φ α u)) =
      fun α u => flipCurve d (c α) (revParam (φ α) u) := by
    funext α u
    simp [flipCurve, revParam]
  rw [← h.flip.map_comp_parameter A T (fun α => (hφ α).rev) hd]
  exact (h.flip.comp_parameter fun α => (hφ α).rev).map_congr A T _ hd (by rw [e])

variable {m m₀ m₁ m₂ m₃ : Fin n → ℕ} {i i' : Fin n} {a c c' : ℕ}

/-- The changes of parameters which stretch the arc of the first pair. -/
def stretchFirst (j : ℕ) : Parallel m ⊕ Bool → ℝ → ℝ
  | .inr false => stretchParam j
  | _ => fun u => u

theorem isParameterChange_stretchFirst (j : ℕ) :
    ∀ α : Parallel m ⊕ Bool, IsParameterChange (stretchFirst j α)
  | .inl _ => isParameterChange_id
  | .inr false => isParameterChange_stretchParam j
  | .inr true => isParameterChange_id

/-- The exchange of the two pairs. -/
def swapPairs : Parallel m ⊕ Bool ≃ Parallel m ⊕ Bool :=
  (Equiv.refl _).sumCongr Equiv.boolNot

/-- The components with the pairs exchanged. -/
theorem twoPairComp_swapPairs :
    twoPairComp (m := m) i' i ∘ swapPairs = twoPairComp (m := m) i i' := by
  funext α
  rcases α with x | ⟨_ | _⟩ <;> rfl

/-- Two births in either order have homotopic pictures. -/
theorem IsLayer.birthBirth_homotopic (hs : IsSideBySide i a i' c c')
    (h₂ : addPair (addPair m i) i' = m₃) (h₂' : addPair (addPair m i') i = m₃)
    {p : Parallel m → ℝ → ℝ} {l y : ℝ → ℝ} (h : IsLayer m i a p l y)
    {p' : Parallel (addPair m i) → ℝ → ℝ} {l' y' : ℝ → ℝ}
    (h' : IsLayer (addPair m i) i' c' p' l' y')
    {q : Parallel m → ℝ → ℝ} {k z : ℝ → ℝ} (g : IsLayer m i' c q k z)
    {q' : Parallel (addPair m i') → ℝ → ℝ} {k' z' : ℝ → ℝ}
    (g' : IsLayer (addPair m i') i a q' k' z') :
    PlanarHomotopic (1 + 1) m m₃ (twoPairComp i i')
      (fun α u => birthBirthCurve i a c' h.le (fun w => 2 * w) p l y p' l' y' α
        (stretchFirst a α u))
      (fun α u => birthBirthCurve i' c a g.le (fun w => 2 * w) q k z q' k' z' (swapPairs α)
        (stretchFirst c (swapPairs α) u)) := by
  have hA := ((h.isStacked_birth_birth h').isPlanar h.isPlanar (h'.isPlanar_to h₂) one_pos
    one_pos).comp_parameter (isParameterChange_stretchFirst a)
  have hB := (((g.isStacked_birth_birth g').isPlanar g.isPlanar (g'.isPlanar_to h₂') one_pos
    one_pos).comp_parameter (isParameterChange_stretchFirst c)).reindex swapPairs
  rw [twoPairComp_swapPairs] at hB
  have ha1 : IsRise 2 a (fun w => l (stretch w)) fun w => longPlace a y
      (p' (pairParallel h.le true)) (p' (pairParallel h.le false)) (stretch w) := by
    have := h.isRise_long 0 (k := a) (h'.contDiff_path _) (h'.contDiff_path _)
      (h'.path_early (pairParallel h.le true)) (h'.path_early (pairParallel h.le false))
      (fun v hv => by rw [h'.path_late _ v hv, newNumber_pair_birth hs h.le true]; rfl)
      fun v hv => by rw [h'.path_late _ v hv, newNumber_pair_birth hs h.le false]; rfl
    simpa using this
  have ha2 : IsRise 2 a (fun w => 1 + k' w) z' := by
    have := g'.isRise_short 2
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using this
  have hc1 : IsRise 2 c' (fun w => 1 + l' w) y' := by
    have := h'.isRise_short 2
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using this
  have hc2 : IsRise 2 c' (fun w => k (stretch w)) fun w => longPlace c z
      (q' (pairParallel g.le true)) (q' (pairParallel g.le false)) (stretch w) := by
    have := g.isRise_long 0 (k := c') (g'.contDiff_path _) (g'.contDiff_path _)
      (g'.path_early (pairParallel g.le true)) (g'.path_early (pairParallel g.le false))
      (fun v hv => by rw [g'.path_late _ v hv, newNumber_pair_death hs g.le true]; rfl)
      fun v hv => by rw [g'.path_late _ v hv, newNumber_pair_death hs g.le false]; rfl
    simpa using this
  have e1 : (fun u => birthBirthCurve i a c' h.le (fun w => 2 * w) p l y p' l' y' (.inr false)
      (stretchParam a u)) = riseCurve a (fun w => l (stretch w)) fun w => longPlace a y
        (p' (pairParallel h.le true)) (p' (pairParallel h.le false)) (stretch w) := by
    funext u
    simp only [birthBirthCurve, riseCurve, arcParam_stretchParam]
  have e2 : (fun u => birthBirthCurve i' c a g.le (fun w => 2 * w) q k z q' k' z' (.inr false)
      (stretchParam c u)) = riseCurve c' (fun w => k (stretch w)) fun w => longPlace c z
        (q' (pairParallel g.le true)) (q' (pairParallel g.le false)) (stretch w) := by
    funext u
    simp only [birthBirthCurve, riseCurve, arcParam_stretchParam,
      arcParam_congr hs.parallelSign_eq]
  refine .linear hA.toIsPlanarPath hB.toIsPlanarPath (η := 1 / 32) (by norm_num)
    (fun α u hu hu' => ?_) fun α u _ s hs' => ?_
  · rcases α with x | ⟨_ | _⟩
    · simp only [stretchFirst, swapPairs, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
        birthBirthCurve, graphCurve]
      refine Prod.ext rfl ?_
      simp only
      rcases orient_outside x.2 hu' with ho | ho
      · rw [gluePath_of_le (k := newNumber i a x) (h'.path_early (newParallel i a x))
            (by linarith),
          gluePath_of_le (k := newNumber i' c x) (g'.path_early (newParallel i' c x))
            (by linarith),
          h.path_early x _ (by linarith), g.path_early x _ (by linarith)]
      · rw [gluePath_of_ge (fun v hv => h.path_late x v hv) (by linarith),
          gluePath_of_ge (fun v hv => g.path_late x v hv) (by linarith),
          h'.path_late _ _ (by linarith), g'.path_late _ _ (by linarith)]
        exact congrArg copyRadius (hs.commutes x.1 x.2)
    · exact (congrFun e1 u).trans (ha1.riseCurve_eq ha2 hu hu')
    · exact (hc1.riseCurve_eq hc2 hu hu').trans (congrFun e2 u).symm
  · rcases α with x | ⟨_ | _⟩
    · exact graphCurve_segment_ne_zero two_ne_zero
        ((contDiff_gluePath (h.contDiff_path x) (h'.contDiff_path _)).differentiable (by simp))
        ((contDiff_gluePath (g.contDiff_path x) (g'.contDiff_path _)).differentiable (by simp))
        u s
    · simp only [stretchFirst, swapPairs, Equiv.sumCongr_apply, Sum.map_inr]
      rw [e1]
      exact ha1.segment_ne_zero ha2 u hs'
    · simp only [stretchFirst, swapPairs, Equiv.sumCongr_apply, Sum.map_inr]
      exact (congrArg (fun f => (1 - s) • deriv (birthBirthCurve i a c' h.le (fun w => 2 * w)
        p l y p' l' y' (.inr true)) u + s • deriv f u) e2).trans_ne
          (hc1.segment_ne_zero hc2 u hs')

/-- **Two births commute.** -/
theorem birthMap_comp_comm (hs : IsSideBySide i a i' c c') (ha : a ≤ m i) (hc : c ≤ m i')
    (hc' : c' ≤ m₁ i') (ha' : a ≤ m₂ i) (h₁ : addPair m i = m₁) (h₂ : addPair m₁ i' = m₃)
    (h₁' : addPair m i' = m₂) (h₂' : addPair m₂ i = m₃) :
    birthMap A T hc' h₂ ∘ₗ birthMap A T ha h₁ = birthMap A T ha' h₂' ∘ₗ birthMap A T hc h₁' := by
  subst h₁ h₁'
  obtain ⟨p, l, y, h⟩ := exists_isLayer ha
  obtain ⟨p', l', y', h'⟩ := exists_isLayer hc'
  obtain ⟨q, k, z, g⟩ := exists_isLayer hc
  obtain ⟨q', k', z', g'⟩ := exists_isLayer ha'
  have hd : (0 : ℝ) < 1 + 1 := by norm_num
  have hA := (h.isStacked_birth_birth h').isPlanar h.isPlanar (h'.isPlanar_to h₂) one_pos one_pos
  have hB := (g.isStacked_birth_birth g').isPlanar g.isPlanar (g'.isPlanar_to h₂') one_pos one_pos
  have hB' := (hB.comp_parameter (isParameterChange_stretchFirst c)).reindex swapPairs
  rw [← h.map_eq_birthMap A T rfl, ← h'.map_eq_birthMap A T h₂, ← g.map_eq_birthMap A T rfl,
    ← g'.map_eq_birthMap A T h₂']
  refine ((h.isStacked_birth_birth h').map_eq h.isPlanar (h'.isPlanar_to h₂) A T one_pos
    one_pos).symm.trans ?_
  refine Eq.trans ?_ ((g.isStacked_birth_birth g').map_eq g.isPlanar (g'.isPlanar_to h₂') A T
    one_pos one_pos)
  rw [← hA.map_comp_parameter A T (isParameterChange_stretchFirst a) hd,
    ← hB.map_comp_parameter A T (isParameterChange_stretchFirst c) hd,
    ← (hB.comp_parameter (isParameterChange_stretchFirst c)).map_reindex A T swapPairs hd]
  exact ((h.birthBirth_homotopic hs h₂ h₂' h' g g').map_eq A T
    (hA.comp_parameter (isParameterChange_stretchFirst a))
    (by rw [twoPairComp_swapPairs] at hB'; exact hB') hd).symm.trans
      (by congr 1; exact twoPairComp_swapPairs.symm)

/-- **Two deaths commute.** -/
theorem deathMap_comp_comm (hs : IsSideBySide i a i' c c') (ha : a ≤ m i) (hc : c ≤ m i')
    (hc' : c' ≤ m₁ i') (ha' : a ≤ m₂ i) (h₁ : addPair m i = m₁) (h₂ : addPair m₁ i' = m₃)
    (h₁' : addPair m i' = m₂) (h₂' : addPair m₂ i = m₃) :
    deathMap A T ha h₁ ∘ₗ deathMap A T hc' h₂ = deathMap A T hc h₁' ∘ₗ deathMap A T ha' h₂' := by
  subst h₁ h₁'
  obtain ⟨p, l, y, h⟩ := exists_isLayer ha
  obtain ⟨p', l', y', h'⟩ := exists_isLayer hc'
  obtain ⟨q, k, z, g⟩ := exists_isLayer hc
  obtain ⟨q', k', z', g'⟩ := exists_isLayer ha'
  have hd : (0 : ℝ) < 1 + 1 := by norm_num
  have hA := (h.isStacked_birth_birth h').isPlanar h.isPlanar (h'.isPlanar_to h₂) one_pos one_pos
  have hB := (g.isStacked_birth_birth g').isPlanar g.isPlanar (g'.isPlanar_to h₂') one_pos one_pos
  have hB' := (hB.comp_parameter (isParameterChange_stretchFirst c)).reindex swapPairs
  rw [← h.map_flip_eq_deathMap A T rfl, ← h'.map_flip_eq_deathMap A T h₂,
    ← g.map_flip_eq_deathMap A T rfl, ← g'.map_flip_eq_deathMap A T h₂']
  refine ((h.isStacked_birth_birth h').flip.map_eq (h'.isPlanar_to h₂).flip h.isPlanar.flip A T
    one_pos one_pos).symm.trans ?_
  refine Eq.trans ?_ ((g.isStacked_birth_birth g').flip.map_eq (g'.isPlanar_to h₂').flip
    g.isPlanar.flip A T one_pos one_pos)
  rw [← hA.map_flip_comp_parameter A T (isParameterChange_stretchFirst a) hd,
    ← hB.map_flip_comp_parameter A T (isParameterChange_stretchFirst c) hd,
    ← (hB.comp_parameter (isParameterChange_stretchFirst c)).flip.map_reindex A T swapPairs hd]
  exact ((h.birthBirth_homotopic hs h₂ h₂' h' g g').flip.map_eq A T
    (hA.comp_parameter (isParameterChange_stretchFirst a)).flip
    (by rw [twoPairComp_swapPairs] at hB'; exact hB'.flip) hd).symm.trans
      (by congr 1; exact twoPairComp_swapPairs.symm)

/-- The changes of parameters which stretch both arcs of a birth below a death. -/
def stretchBoth (a c' : ℕ) : Parallel m ⊕ Bool → ℝ → ℝ
  | .inr false => stretchParam a
  | .inr true => revParam (stretchParam c')
  | .inl _ => fun u => u

theorem isParameterChange_stretchBoth (a c' : ℕ) :
    ∀ α : Parallel m ⊕ Bool, IsParameterChange (stretchBoth a c' α)
  | .inl _ => isParameterChange_id
  | .inr false => isParameterChange_stretchParam a
  | .inr true => (isParameterChange_stretchParam c').rev

/-- A birth below a death of another pair is homotopic to the death below the birth. -/
theorem IsLayer.birthDeath_homotopic (hs : IsSideBySide i a i' c c') (ha : a ≤ m₀ i)
    (hc : c ≤ m₀ i') {p : Parallel (addPair m₀ i') → ℝ → ℝ} {l y : ℝ → ℝ}
    (h : IsLayer (addPair m₀ i') i a p l y) {p' : Parallel (addPair m₀ i) → ℝ → ℝ} {l' y' : ℝ → ℝ}
    (h' : IsLayer (addPair m₀ i) i' c' p' l' y') {q : Parallel m₀ → ℝ → ℝ} {k z : ℝ → ℝ}
    (g : IsLayer m₀ i a q k z) {q' : Parallel m₀ → ℝ → ℝ} {k' z' : ℝ → ℝ}
    (g' : IsLayer m₀ i' c q' k' z') (h₁ : addPair (addPair m₀ i') i = m₁)
    (h₁' : addPair (addPair m₀ i) i' = m₁) :
    PlanarHomotopic (1 + 1) (addPair m₀ i') (addPair m₀ i) (twoPairComp i i')
      (fun α u => birthDeathCurve i i' a c c' ha hc (fun w => 2 * w) p l y p' l' y' α
        (stretchBoth a c' α u))
      (deathBirthCurve a c q k z q' k' z') := by
  have sA := IsLayer.isStacked_birth_death hs ha hc h h'
  have sB := g.isStacked_death_birth g'
  have hA := sA.isPlanar (h.isPlanar_to h₁) (h'.isPlanar_to h₁').flip one_pos one_pos
  have hA' := hA.comp_parameter (isParameterChange_stretchBoth a c')
  have hB := sB.isPlanar g'.isPlanar_flip g.isPlanar one_pos one_pos
  have ha1 : IsRise 2 a (fun w => l (stretch w)) fun w => longPlace a y
      (revPath (p' (pairParallel ha true))) (revPath (p' (pairParallel ha false))) (stretch w) := by
    have := h.isRise_long 0 (k := a) (contDiff_revPath (h'.contDiff_path (pairParallel ha true)))
      (contDiff_revPath (h'.contDiff_path (pairParallel ha false)))
      (fun v hv => by
        rw [revPath, h'.path_late _ _ (by linarith), IsLayer.newNumber_pair_birth hs ha true]; rfl)
      (fun v hv => by
        rw [revPath, h'.path_late _ _ (by linarith), IsLayer.newNumber_pair_birth hs ha false]; rfl)
      (fun v hv => h'.path_early _ (1 - v) (by linarith))
      fun v hv => h'.path_early _ (1 - v) (by linarith)
    simpa using this
  have ha2 : IsRise 2 a (fun w => 1 + k w) z := by
    have := g.isRise_short 2
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using this
  have hc1 : IsRise 2 c (fun w => l' (stretch w)) fun w => longPlace c' y'
      (revPath (p (pairParallel hc true))) (revPath (p (pairParallel hc false))) (stretch w) := by
    have := h'.isRise_long 0 (k := c) (contDiff_revPath (h.contDiff_path (pairParallel hc true)))
      (contDiff_revPath (h.contDiff_path (pairParallel hc false)))
      (fun v hv => by
        rw [revPath, h.path_late _ _ (by linarith), IsLayer.newNumber_pair_death hs hc true]; rfl)
      (fun v hv => by
        rw [revPath, h.path_late _ _ (by linarith), IsLayer.newNumber_pair_death hs hc false]; rfl)
      (fun v hv => h.path_early _ (1 - v) (by linarith))
      fun v hv => h.path_early _ (1 - v) (by linarith)
    simpa using this
  have hc2 : IsRise 2 c (fun w => 1 + k' w) z' := by
    have := g'.isRise_short 2
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using this
  have e1 : (fun u => birthDeathCurve i i' a c c' ha hc (fun w => 2 * w) p l y p' l' y'
      (.inr false) (stretchParam a u)) = riseCurve a (fun w => l (stretch w)) fun w =>
        longPlace a y (revPath (p' (pairParallel ha true))) (revPath (p' (pairParallel ha false)))
          (stretch w) := by
    funext u
    simp only [birthDeathCurve, riseCurve, arcParam_stretchParam]
  have e2 : (fun u => birthDeathCurve i i' a c c' ha hc (fun w => 2 * w) p l y p' l' y'
      (.inr true) (revParam (stretchParam c') u)) = flipCurve 2 (riseCurve c
        (fun w => l' (stretch w)) fun w => longPlace c' y'
          (revPath (p (pairParallel hc true))) (revPath (p (pairParallel hc false)))
            (stretch w)) := by
    funext u
    simp only [birthDeathCurve, flipCurve, riseCurve, revParam, sub_sub_cancel,
      ← arcParam_congr hs.parallelSign_eq, arcParam_stretchParam]
  refine .linear hA'.toIsPlanarPath hB.toIsPlanarPath (η := 1 / 32) (by norm_num)
    (fun α u hu hu' => ?_) fun α u hu s hs' => ?_
  · rcases α with x | ⟨_ | _⟩
    · simp only [stretchBoth, birthDeathCurve, deathBirthCurve, graphCurve]
      refine Prod.ext rfl ?_
      simp only
      rcases orient_outside x.2 hu' with ho | ho
      · rw [gluePath_of_le (k := shiftNumber i a x.1 (newNumber i' c x))
            (q := revPath (p' (newParallel i a x)))
            (fun v hv => by
              rw [revPath, h'.path_late _ _ (by linarith), IsLayer.newNumber_new_death hs x])
            (by linarith),
          gluePath_of_le (k := (x.2 : ℕ)) (g.path_early x) (by linarith),
          h.path_early _ _ (by linarith), revPath, g'.path_late x _ (by linarith)]
        rfl
      · rw [gluePath_of_ge (k := shiftNumber i a x.1 (newNumber i' c x))
            (fun v hv => h.path_late (newParallel i' c x) v hv) (by linarith),
          gluePath_of_ge (k := (x.2 : ℕ)) (p := revPath (q' x))
            (fun v hv => g'.path_early x (1 - v) (by linarith)) (by linarith),
          revPath, h'.path_early _ _ (by linarith), g.path_late x _ (by linarith)]
        rfl
    · exact (congrFun e1 u).trans (ha1.riseCurve_eq ha2 hu hu')
    · refine (congrFun e2 u).trans ?_
      simp only [deathBirthCurve, flipCurve,
        hc1.riseCurve_eq hc2 (one_sub_mem hu)
          (fun h => hu' ⟨by linarith [h.2], by linarith [h.1]⟩)]
  · rcases α with x | ⟨_ | _⟩
    · exact graphCurve_segment_ne_zero two_ne_zero
        ((contDiff_gluePath (h.contDiff_path _)
          (contDiff_revPath (h'.contDiff_path _))).differentiable (by simp))
        ((contDiff_gluePath (contDiff_revPath (g'.contDiff_path x))
          (g.contDiff_path x)).differentiable (by simp)) u s
    · simp only [stretchBoth]
      rw [e1]
      exact ha1.segment_ne_zero ha2 u hs'
    · simp only [stretchBoth]
      rw [e2]
      exact flipCurve_segment_ne_zero
        ((contDiff_riseCurve hc1.contDiff_level hc1.contDiff_place).differentiable (by simp))
        ((contDiff_riseCurve hc2.contDiff_level hc2.contDiff_place).differentiable (by simp))
        (hc1.segment_ne_zero hc2 _ hs')

/-- **A birth and a death of another pair commute.** -/
theorem deathMap_comp_birthMap_comm (hs : IsSideBySide i a i' c c') (ha : a ≤ m₀ i)
    (hc : c ≤ m₀ i') (ha' : a ≤ m i) (hc' : c' ≤ m₃ i') (hm : addPair m₀ i' = m)
    (hm₃ : addPair m₀ i = m₃) (h₁ : addPair m i = m₁) (h₁' : addPair m₃ i' = m₁) :
    deathMap A T hc' h₁' ∘ₗ birthMap A T ha' h₁ = birthMap A T ha hm₃ ∘ₗ deathMap A T hc hm := by
  subst hm hm₃
  obtain ⟨p, l, y, h⟩ := exists_isLayer ha'
  obtain ⟨p', l', y', h'⟩ := exists_isLayer hc'
  obtain ⟨q, k, z, g⟩ := exists_isLayer ha
  obtain ⟨q', k', z', g'⟩ := exists_isLayer hc
  have hd : (0 : ℝ) < 1 + 1 := by norm_num
  have sA := IsLayer.isStacked_birth_death hs ha hc h h'
  have sB := g.isStacked_death_birth g'
  have hA := sA.isPlanar (h.isPlanar_to h₁) (h'.isPlanar_to h₁').flip one_pos one_pos
  have hA' := hA.comp_parameter (isParameterChange_stretchBoth a c')
  have hB := sB.isPlanar g'.isPlanar_flip g.isPlanar one_pos one_pos
  rw [← h.map_eq_birthMap A T h₁, ← h'.map_flip_eq_deathMap A T h₁', ← g.map_eq_birthMap A T rfl,
    ← g'.map_flip_eq_deathMap A T rfl]
  refine (sA.map_eq (h.isPlanar_to h₁) (h'.isPlanar_to h₁').flip A T one_pos one_pos).symm.trans ?_
  refine Eq.trans ?_ (sB.map_eq g'.isPlanar_flip g.isPlanar A T one_pos one_pos)
  rw [← hA.map_comp_parameter A T (isParameterChange_stretchBoth a c') hd]
  exact ((h.birthDeath_homotopic hs ha hc h' g g' h₁ h₁').map_eq A T hA' hB hd).symm

/-- **A death and a birth of another pair commute**, with the born pair on the right. -/
theorem deathMap_comp_birthMap_comm' (hs : IsSideBySide i a i' c c') (ha : a ≤ m₀ i)
    (hc : c ≤ m₀ i') (ha' : a ≤ m i) (hc' : c' ≤ m₃ i') (hm : addPair m₀ i' = m)
    (hm₃ : addPair m₀ i = m₃) (h₁ : addPair m i = m₁) (h₁' : addPair m₃ i' = m₁) :
    deathMap A T ha' h₁ ∘ₗ birthMap A T hc' h₁' = birthMap A T hc hm ∘ₗ deathMap A T ha hm₃ := by
  subst hm hm₃
  obtain ⟨p, l, y, h⟩ := exists_isLayer ha'
  obtain ⟨p', l', y', h'⟩ := exists_isLayer hc'
  obtain ⟨q, k, z, g⟩ := exists_isLayer ha
  obtain ⟨q', k', z', g'⟩ := exists_isLayer hc
  have hd : (0 : ℝ) < 1 + 1 := by norm_num
  have sA := IsLayer.isStacked_birth_death hs ha hc h h'
  have sB := g.isStacked_death_birth g'
  have hA := sA.isPlanar (h.isPlanar_to h₁) (h'.isPlanar_to h₁').flip one_pos one_pos
  have hA' := hA.comp_parameter (isParameterChange_stretchBoth a c')
  have hB := sB.isPlanar g'.isPlanar_flip g.isPlanar one_pos one_pos
  rw [← h.map_flip_eq_deathMap A T h₁, ← h'.map_eq_birthMap A T h₁',
    ← g.map_flip_eq_deathMap A T rfl, ← g'.map_eq_birthMap A T rfl,
    ← (h'.isPlanar_to h₁').map_congr A T (h'.isPlanar_to h₁').flip.flip one_pos
      (by simp only [flipCurve_flipCurve]),
    ← g'.isPlanar.map_congr A T g'.isPlanar_flip.flip one_pos (by simp only [flipCurve_flipCurve])]
  refine (sA.flip.map_eq (h'.isPlanar_to h₁').flip.flip (h.isPlanar_to h₁).flip A T one_pos
    one_pos).symm.trans ?_
  refine Eq.trans ?_ (sB.flip.map_eq g.isPlanar.flip g'.isPlanar_flip.flip A T one_pos one_pos)
  rw [← hA.map_flip_comp_parameter A T (isParameterChange_stretchBoth a c') hd]
  exact ((h.birthDeath_homotopic hs ha hc h' g g' h₁ h₁').flip.map_eq A T hA'.flip hB.flip hd).symm

end FoamCat.KirbyColour

end
