/-
The birth of a curve of a plane diagram, read on labelled codes.
-/
import Canon.Lemmas.Diagram.PlaneCode
import Canon.Lemmas.Diagram.PresentsAddLoop

/-!
# The birth of a curve on labelled codes

Let the plane diagram `D'` be the plane diagram `D` together with one more curve, the curve
`j₀`, which is embedded in a disc that `D` does not meet (`Diagram.PlaneDiagram.IsBirthIn`), and
let the curves of `D'` carry different labels, those of `D` the same labels as in `D'`.  Then a
labelled code of `D` with one more component without crossings, labelled by the label of the new
curve, is a labelled code of `D'`; the two labelled codes differ by a birth, and, read backwards,
by a death (`Diagram.PlaneDiagram.IsBirthIn.exists_isLabelledStep`).
-/

namespace Diagram

namespace PlaneDiagram

variable {ι : Type*} {n : ℕ}

/-- **(BR-birth)** At the birth of the curve `j₀`, suitable labelled codes of the two plane
diagrams differ by a birth, and, read backwards, by a death. -/
theorem IsBirthIn.exists_isLabelledStep {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)}
    {j₀ : Fin (n + 1)} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : D.IsBirthIn D' j₀ x r)
    {ℓ : Fin n → ι} {ℓ' : Fin (n + 1) → ι} (hℓ' : Function.Injective ℓ')
    (hℓ : ∀ i, ℓ' (j₀.succAbove i) = ℓ i) :
    ∃ X Y : PD.LabelledCode ι, D.IsCodeOf ℓ X ∧ D'.IsCodeOf ℓ' Y ∧
      PD.IsLabelledStep .birth X Y ∧ PD.IsLabelledStep .death Y X := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hℓinj : Function.Injective ℓ := fun i j hij =>
    Fin.succAbove_right_injective (hℓ' (by rw [hℓ, hℓ, hij]))
  -- a labelled code of the diagram before the birth
  obtain ⟨⟨P, o, lab, hlab⟩, comp, par, hm, hl, hr⟩ := exists_isCodeOf D hℓinj
  have hlabmem : ∀ C, ∃ i, ℓ' (j₀.succAbove i) = lab C := fun C => by
    have hC : lab C ∈ Set.range ℓ := hr ▸ Set.mem_range_self C
    obtain ⟨i, hi⟩ := hC
    exact ⟨i, (hℓ i).trans hi⟩
  have hnew : ∀ C, lab C ≠ ℓ' j₀ := fun C hC => by
    obtain ⟨i, hi⟩ := hlabmem C
    exact Fin.succAbove_ne j₀ i (hℓ' (hi.trans hC))
  -- the code with one more loop, labelled by the new curve
  let o' : P.addLoop.Orientation := ⟨o.out, o.out_edge, o.out_opp, fun _ => true⟩
  let lab' : P.addLoop.Component → ι :=
    Sum.elim (fun q => lab (Sum.inl q)) (Fin.lastCases (ℓ' j₀) fun l => lab (Sum.inr l))
  have hl1 : ∀ q, lab' (Sum.inl q) = lab (Sum.inl q) := fun q => rfl
  have hl2 : lab' (Sum.inr (Fin.last P.loops)) = ℓ' j₀ := by
    show Fin.lastCases (ℓ' j₀) (fun l => lab (Sum.inr l)) (Fin.last P.loops) = ℓ' j₀
    rw [Fin.lastCases_last]
  have hl3 : ∀ l : Fin P.loops, lab' (Sum.inr l.castSucc) = lab (Sum.inr l) := fun l => by
    show Fin.lastCases (ℓ' j₀) (fun l => lab (Sum.inr l)) l.castSucc = lab (Sum.inr l)
    rw [Fin.lastCases_castSucc]
  have hlab' : Function.Injective lab' := by
    rintro (q | k) (q' | k') hqq
    · exact congrArg Sum.inl (Sum.inl_injective (hlab hqq))
    · induction k' using Fin.lastCases with
      | last => exact absurd (hqq.trans hl2) (hnew (Sum.inl q))
      | cast l => exact absurd (hlab (hqq.trans (hl3 l))) Sum.inl_ne_inr
    · induction k using Fin.lastCases with
      | last => exact absurd (hqq.symm.trans hl2) (hnew (Sum.inl q'))
      | cast l => exact absurd (hlab ((hl3 l).symm.trans hqq)) Sum.inr_ne_inl
    · induction k using Fin.lastCases with
      | last =>
        induction k' using Fin.lastCases with
        | last => rfl
        | cast l' => exact absurd ((hl3 l').symm.trans (hqq.symm.trans hl2)) (hnew (Sum.inr l'))
      | cast l =>
        induction k' using Fin.lastCases with
        | last => exact absurd ((hl3 l).symm.trans (hqq.trans hl2)) (hnew (Sum.inr l))
        | cast l' =>
          rw [Sum.inr_injective (hlab ((hl3 l).symm.trans (hqq.trans (hl3 l'))))]
  have hdart : ∀ d : P.Dart, lab' (P.addLoop.componentOf d) = lab (P.componentOf d) :=
    fun d => rfl
  have hloop : ∀ l : Fin P.loops,
      lab' (P.addLoop.loopComponent l.castSucc) = lab (P.loopComponent l) := hl3
  -- the new curve misses the old ones
  have hmiss : ∀ i s t, D' j₀ s ≠ D i t := fun i s t hst =>
    h4 i t (Metric.ball_subset_closedBall (hst ▸ h3 s))
  refine ⟨⟨P, o, lab, hlab⟩, ⟨P.addLoop, o', lab', hlab'⟩, ⟨comp, par, hm, hl, hr⟩,
    ⟨fun d => j₀.succAbove (comp d), par, hm.addLoop_succAbove rfl j₀ h1 h2 hmiss h5,
      fun d => ?_, ?_⟩,
    PD.IsLabelledStep.birth P o o' rfl lab hlab lab' hlab' hdart hloop,
    PD.IsLabelledStep.death P o o' rfl lab hlab lab' hlab' hdart hloop⟩
  · show lab (P.componentOf d) = ℓ' (j₀.succAbove (comp d))
    rw [hℓ]
    exact hl d
  · ext a
    constructor
    · rintro ⟨(q | k), rfl⟩
      · obtain ⟨i, hi⟩ := hlabmem (Sum.inl q)
        exact ⟨j₀.succAbove i, hi⟩
      · induction k using Fin.lastCases with
        | last => exact ⟨j₀, hl2.symm⟩
        | cast l =>
          obtain ⟨i, hi⟩ := hlabmem (Sum.inr l)
          exact ⟨j₀.succAbove i, hi.trans (hl3 l).symm⟩
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove j₀ i with rfl | ⟨i, rfl⟩
      · exact ⟨Sum.inr (Fin.last P.loops), hl2⟩
      · have hi : ℓ i ∈ Set.range lab := hr ▸ Set.mem_range_self i
        obtain ⟨(q | l), hC⟩ := hi
        · exact ⟨Sum.inl q, hC.trans (hℓ i).symm⟩
        · exact ⟨Sum.inr l.castSucc, (hl3 l).trans (hC.trans (hℓ i).symm)⟩

end PlaneDiagram

end Diagram
