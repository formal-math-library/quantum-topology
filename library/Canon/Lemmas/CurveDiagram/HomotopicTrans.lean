/-
Homotopy of curve diagrams is transitive, and it carries trivial components back.
-/
import Canon.Lemmas.CurveDiagram.Homotopic
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Homotopy of curve diagrams: transitivity and trivial components

* `CurveDiagram.Homotopic.trans` : homotopy of curve diagrams is transitive.
* `CurveDiagram.Homotopic.exists_isTrivialComponent` : if a diagram homotopic to `D` has a
  trivial component, then `D` has a trivial component.

Both rest on the gluing of two families of curves at the time `1 / 2`
(`CurveDiagram.continuousOn_glue`), after a change of the parameter of the curves, and on two
facts on a deformation: the ends of an arc do not move (`CurveDiagram.Deformation.end_eq`), and a
loop avoids the marked points at every parameter (`CurveDiagram.Deformation.notMem_loop`).
-/

open Set

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' D'' : CurveDiagram I S P}

/-- Two families of curves `F` and `G`, the second one read through a change `ρ` of the
parameter, which agree at the end of the first and the beginning of the second, glue to a
continuous family: `F` at double speed up to the time `1 / 2`, then `G` at double speed. -/
theorem continuousOn_glue {X : Type*} [TopologicalSpace X] {A A' : Set ℝ} {F G : ℝ × ℝ → X}
    {ρ : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1 ×ˢ A)) (hG : ContinuousOn G (Icc 0 1 ×ˢ A'))
    (hρ : Continuous ρ) (hρA : MapsTo ρ A A') (h : ∀ s ∈ A, F (1, s) = G (0, ρ s)) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ if q.1 ≤ 1 / 2 then F (2 * q.1, q.2) else G (2 * q.1 - 1, ρ q.2))
      (Icc 0 1 ×ˢ A) := by
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro q ⟨hq, hfr⟩
    have h1 : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hfr
    rw [h1]
    norm_num
    exact h q.2 hq.2
  · refine hF.comp (by fun_prop) ?_
    rintro q ⟨hq, hcl⟩
    rw [closure_eq_iff_isClosed.2 (isClosed_le continuous_fst continuous_const)] at hcl
    have h1 : q.1 ≤ 1 / 2 := hcl
    exact ⟨⟨by linarith [hq.1.1], by linarith⟩, hq.2⟩
  · refine hG.comp (by fun_prop) ?_
    rintro q ⟨hq, hcl⟩
    have h0 : {a : ℝ × ℝ | ¬ a.1 ≤ 1 / 2} = {a | 1 / 2 < a.1} := by
      ext a
      simp
    rw [h0] at hcl
    have h1 : 1 / 2 ≤ q.1 := closure_lt_subset_le continuous_const continuous_fst hcl
    exact ⟨⟨by linarith, by linarith [hq.1.2]⟩, hρA hq.2⟩

/-- A homeomorphism of the line that maps `[0, 1]` onto itself maps `(0, 1)` into itself. -/
theorem mem_Ioo_of_image_Icc (ρ : ℝ ≃ₜ ℝ) (h : ρ '' Icc (0 : ℝ) 1 = Icc 0 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : ρ s ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ρ '' interior (Icc (0 : ℝ) 1) = interior (Icc (0 : ℝ) 1) := by
    rw [ρ.image_interior]
    exact congrArg interior h
  rw [interior_Icc] at h1
  exact h1 ▸ mem_image_of_mem ρ hs

/-- A homeomorphism of the line that maps `[0, 1]` onto itself maps each end point of `[0, 1]`
to an end point. -/
theorem eq_zero_or_one_of_image_Icc (ρ : ℝ ≃ₜ ℝ) (h : ρ '' Icc (0 : ℝ) 1 = Icc 0 1) {s : ℝ}
    (hs : s = 0 ∨ s = 1) : ρ s = 0 ∨ ρ s = 1 := by
  have h1 : ρ '' frontier (Icc (0 : ℝ) 1) = frontier (Icc (0 : ℝ) 1) := by
    rw [ρ.image_frontier]
    exact congrArg frontier h
  rw [frontier_Icc zero_le_one] at h1
  have h2 : ρ s ∈ ρ '' ({0, 1} : Set ℝ) := mem_image_of_mem ρ hs
  rw [h1] at h2
  exact h2

/-- During a deformation a loop avoids the marked points at every parameter. -/
theorem Deformation.notMem_loop (d : D.Deformation D') (j : Fin D.nL) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) : d.F (.inr j) (t, s) ∉ P := by
  have h1 := (d.periodic j t).sub_int_mul_eq (x := s) ⌊s⌋
  rw [mul_one] at h1
  have h2 := d.notMem (.inr j) t ht (s - ⌊s⌋) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  exact fun hP ↦ h2 (h1 ▸ hP)

/-- The ends of an arc do not move during a deformation: they stay in the finite set of the
marked points. -/
theorem Deformation.end_eq (d : D.Deformation D') (i : Fin D.nA) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    d.F (.inl i) (t, 0) = D.path (.inl i) 0 ∧ d.F (.inl i) (t, 1) = D.path (.inl i) 1 := by
  have : T2Space H := T2Space.of_injective_continuous I.injective I.continuous
  have : T1Space S := ChartedSpace.t1Space H S
  have hP : IsDiscrete (↑P : Set S) := P.finite_toSet.isDiscrete
  have key : ∀ a ∈ Icc (0 : ℝ) 1, d.F (.inl i) (t, a) ∈ (↑P : Set S) →
      (∀ t' ∈ Icc (0 : ℝ) 1, d.F (.inl i) (t', a) ∈ (↑P : Set S)) →
      d.F (.inl i) (t, a) = D.path (.inl i) a := by
    intro a ha _ hmem
    have hc : ContinuousOn (fun t' : ℝ ↦ d.F (.inl i) (t', a)) (Icc (0 : ℝ) 1) :=
      (d.continuousOn (.inl i)).comp (by fun_prop) fun t' ht' ↦ ⟨ht', ha⟩
    have h1 := isPreconnected_Icc.constant_of_mapsTo hP hc hmem ht
      (left_mem_Icc.2 zero_le_one)
    exact h1.trans (d.zero (.inl i) a ha)
  exact ⟨key 0 (left_mem_Icc.2 zero_le_one) (d.end_mem i t ht).1 fun t' ht' ↦
      (d.end_mem i t' ht').1,
    key 1 (right_mem_Icc.2 zero_le_one) (d.end_mem i t ht).2 fun t' ht' ↦ (d.end_mem i t' ht').2⟩

/-- Homotopy of curve diagrams is transitive: the two deformations are run one after the other,
the second one through the change of parameters at the end of the first. -/
theorem Homotopic.trans (h : D.Homotopic D') (h' : D'.Homotopic D'') : D.Homotopic D'' := by
  obtain ⟨d⟩ := h
  obtain ⟨d'⟩ := h'
  obtain ⟨σA, σL, hσ⟩ := d.one
  obtain ⟨σA', σL', hσ'⟩ := d'.one
  choose ρ hρdom hρshift hρpath using hσ
  choose ρ' hρdom' hρshift' hρpath' using hσ'
  have hρpath : ∀ c, ∀ s ∈ dom c, d.F c (1, s) = D'.path (Equiv.sumCongr σA σL c) (ρ c s) :=
    hρpath
  have hρpath' : ∀ c, ∀ s ∈ dom c,
      d'.F c (1, s) = D''.path (Equiv.sumCongr σA' σL' c) (ρ' c s) := hρpath'
  have hmaps : ∀ c, MapsTo (ρ c) (dom c) (dom (Equiv.sumCongr σA σL c)) := fun c s hs ↦
    hρdom c ▸ mem_image_of_mem _ hs
  have hcomp : ∀ c, Equiv.sumCongr (σA.trans σA') (σL.trans σL') c =
      Equiv.sumCongr σA' σL' (Equiv.sumCongr σA σL c) := by
    rintro (i | j) <;> rfl
  have hlt : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 := fun ht h ↦
    ⟨by linarith [ht.1], by linarith⟩
  have hgt : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ¬ t ≤ 1 / 2 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 :=
    fun ht h ↦ ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  refine ⟨{
    F := fun c q ↦ if q.1 ≤ 1 / 2 then d.F c (2 * q.1, q.2)
      else d'.F (Equiv.sumCongr σA σL c) (2 * q.1 - 1, ρ c q.2)
    continuousOn := fun c ↦ continuousOn_glue (d.continuousOn c)
      (d'.continuousOn (Equiv.sumCongr σA σL c)) (ρ c).continuous (hmaps c) fun s hs ↦ by
        rw [hρpath c s hs]
        exact (d'.zero _ _ (hmaps c hs)).symm
    zero := fun c s hs ↦ by
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [if_pos h0, mul_zero]
      exact d.zero c s hs
    one := ⟨σA.trans σA', σL.trans σL', fun c ↦ ⟨(ρ c).trans (ρ' (Equiv.sumCongr σA σL c)),
      ?_, ?_, ?_⟩⟩
    periodic := ?_
    end_mem := ?_
    notMem := ?_ }⟩
  · have h1 : ⇑((ρ c).trans (ρ' (Equiv.sumCongr σA σL c))) =
        ρ' (Equiv.sumCongr σA σL c) ∘ ρ c := rfl
    rw [hcomp, h1, image_comp, hρdom c, hρdom']
  · intro hc
    have hc' : (Equiv.sumCongr σA σL c).isRight := by
      rcases c with i | j
      · simp at hc
      · rfl
    simp only [Homeomorph.trans_apply]
    rcases hρshift c hc with h1 | h1 <;> rcases hρshift' _ hc' with h2 | h2
    · exact Or.inl fun s ↦ by rw [h1, h2]
    · exact Or.inr fun s ↦ by rw [h1, h2]
    · refine Or.inr fun s ↦ ?_
      have h3 := h2 (ρ c s - 1)
      rw [sub_add_cancel] at h3
      rw [h1, h3]
      ring
    · refine Or.inl fun s ↦ ?_
      have h3 := h2 (ρ c s - 1)
      rw [sub_add_cancel] at h3
      rw [h1, h3]
      ring
  · intro s hs
    have h0 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    simp only [if_neg h0, h1, Homeomorph.trans_apply]
    rw [hcomp]
    exact hρpath' _ _ (hmaps c hs)
  · intro j t s
    by_cases ht : t ≤ 1 / 2
    · simp only [if_pos ht]
      exact d.periodic j (2 * t) s
    · simp only [if_neg ht]
      rcases hρshift (.inr j) rfl with h1 | h1
      · rw [h1]
        exact d'.periodic (σL j) (2 * t - 1) _
      · rw [h1]
        exact (d'.periodic (σL j) (2 * t - 1)).sub_eq _
  · intro i t ht
    by_cases ht' : t ≤ 1 / 2
    · simp only [if_pos ht']
      exact d.end_mem i (2 * t) (hlt ht ht')
    · simp only [if_neg ht']
      have h1 := d'.end_mem (σA i) (2 * t - 1) (hgt ht ht')
      constructor
      · rcases eq_zero_or_one_of_image_Icc (ρ (.inl i)) (hρdom (.inl i)) (Or.inl rfl) with h2 | h2
        · rw [h2]
          exact h1.1
        · rw [h2]
          exact h1.2
      · rcases eq_zero_or_one_of_image_Icc (ρ (.inl i)) (hρdom (.inl i)) (Or.inr rfl) with h2 | h2
        · rw [h2]
          exact h1.1
        · rw [h2]
          exact h1.2
  · intro c t ht s hs
    by_cases ht' : t ≤ 1 / 2
    · simp only [if_pos ht']
      exact d.notMem c (2 * t) (hlt ht ht') s hs
    · simp only [if_neg ht']
      rcases c with i | j
      · exact d'.notMem (.inl (σA i)) (2 * t - 1) (hgt ht ht') _
          (mem_Ioo_of_image_Icc (ρ (.inl i)) (hρdom (.inl i)) hs)
      · exact d'.notMem_loop (σL j) (hgt ht ht') _

/-- If a diagram homotopic to `D` has a trivial component, then `D` has a trivial component:
the corresponding component of `D` is deformed to it and then contracted. -/
theorem Homotopic.exists_isTrivialComponent (h : D.Homotopic D')
    {c' : Fin D'.nA ⊕ Fin D'.nL} (hc' : D'.IsTrivialComponent c') :
    ∃ c, D.IsTrivialComponent c := by
  obtain ⟨d⟩ := h
  obtain ⟨σA, σL, hσ⟩ := d.one
  choose ρ hρdom hρshift hρpath using hσ
  have hρpath : ∀ c, ∀ s ∈ dom c, d.F c (1, s) = D'.path (Equiv.sumCongr σA σL c) (ρ c s) :=
    hρpath
  obtain ⟨c, rfl⟩ := (Equiv.sumCongr σA σL).surjective c'
  obtain ⟨F', x, hF'c, hF'01, ⟨hF'P, hxP⟩, hF'e⟩ := hc'
  have hmaps : MapsTo (ρ c) (dom c) (dom (Equiv.sumCongr σA σL c)) := fun s hs ↦
    hρdom c ▸ mem_image_of_mem _ hs
  have hlt : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 := fun ht h ↦
    ⟨by linarith, by linarith⟩
  refine ⟨c, fun q ↦ if q.1 ≤ 1 / 2 then d.F c (2 * q.1, q.2) else F' (2 * q.1 - 1, ρ c q.2), x,
    continuousOn_glue (d.continuousOn c) hF'c (ρ c).continuous hmaps fun s hs ↦ ?_,
    fun s hs ↦ ⟨?_, ?_⟩, ⟨fun t ht s hs ↦ ?_, fun hc ↦ ?_⟩, ?_⟩
  · rw [hρpath c s hs]
    exact (hF'01 _ (hmaps hs)).1.symm
  · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [if_pos h0, mul_zero]
    exact d.zero c s hs
  · have h0 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    simp only [if_neg h0, h1]
    exact (hF'01 _ (hmaps hs)).2
  · by_cases ht' : t ≤ 1 / 2
    · simp only [if_pos ht']
      exact d.notMem c (2 * t) (hlt ht.1 ht') s hs
    · simp only [if_neg ht']
      have ht'' : 2 * t - 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [not_le.1 ht'], by linarith [ht.2]⟩
      rcases c with i | j
      · exact hF'P _ ht'' _ (mem_Ioo_of_image_Icc (ρ (.inl i)) (hρdom (.inl i)) hs)
      · have hper : ∀ t, Function.Periodic (fun s ↦ F' (t, s)) 1 := hF'e
        have h1 := (hper (2 * t - 1)).sub_int_mul_eq (x := ρ (.inr j) s) ⌊ρ (.inr j) s⌋
        rw [mul_one] at h1
        have h2 := hF'P _ ht'' (ρ (.inr j) s - ⌊ρ (.inr j) s⌋)
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        exact fun hP ↦ h2 (h1 ▸ hP)
  · refine hxP ?_
    rcases c with i | j
    · simp at hc
    · rfl
  · rcases c with i | j
    · have hends : ∀ t ∈ Icc (0 : ℝ) 1, F' (t, 0) = D'.path (.inl (σA i)) 0 ∧
          F' (t, 1) = D'.path (.inl (σA i)) 1 := hF'e
      have h1 := d.end_eq i (right_mem_Icc.2 zero_le_one)
      have h0 := hρpath (.inl i) 0 (left_mem_Icc.2 zero_le_one)
      have h0' := hρpath (.inl i) 1 (right_mem_Icc.2 zero_le_one)
      change ∀ t ∈ Icc (0 : ℝ) 1, _ ∧ _
      intro t ht
      by_cases ht' : t ≤ 1 / 2
      · simp only [if_pos ht']
        exact d.end_eq i (hlt ht.1 ht')
      · simp only [if_neg ht']
        have ht'' : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 ht'], by linarith [ht.2]⟩
        constructor
        · rw [← h1.1, h0]
          rcases eq_zero_or_one_of_image_Icc (ρ (.inl i)) (hρdom (.inl i)) (Or.inl rfl)
            with h2 | h2
          · rw [h2]
            exact (hends _ ht'').1
          · rw [h2]
            exact (hends _ ht'').2
        · rw [← h1.2, h0']
          rcases eq_zero_or_one_of_image_Icc (ρ (.inl i)) (hρdom (.inl i)) (Or.inr rfl)
            with h2 | h2
          · rw [h2]
            exact (hends _ ht'').1
          · rw [h2]
            exact (hends _ ht'').2
    · have hper : ∀ t, Function.Periodic (fun s ↦ F' (t, s)) 1 := hF'e
      change ∀ t, Function.Periodic _ 1
      intro t s
      by_cases ht' : t ≤ 1 / 2
      · simp only [if_pos ht']
        exact d.periodic j (2 * t) s
      · simp only [if_neg ht']
        rcases hρshift (.inr j) rfl with h1 | h1
        · rw [h1]
          exact hper (2 * t - 1) _
        · rw [h1]
          exact (hper (2 * t - 1)).sub_eq _

end CurveDiagram
