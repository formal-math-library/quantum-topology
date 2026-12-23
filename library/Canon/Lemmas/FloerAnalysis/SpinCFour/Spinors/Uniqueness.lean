/-
The pairs of the spinor fields of one `Spin^c` structure are homologous.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Equivalence
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.ChangedPairs
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Extension
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.FinitePairs

/-!
# The pairs of one `Spin^c` structure

Two spinor fields without zeros off finitely many points are changed into each other in one frame
after the other, so their pairs are homologous.

## Main results

* `FloerAnalysis.SpinCLift.IsSpinorOn.exists_agreement`: the change in one frame.
* `FloerAnalysis.SpinCLift.HasPair.homologous`: two pairs of one `Spin^c` structure are homologous.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis.SpinCLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {T : SpinCLift g oX} {S S' : AlmostComplexPair oX}

/-- A spinor determines the almost complex structure that it gives. -/
theorem IsSpinorOn.eq_of_eq {U U' : Set X} {ψ ψ' : T.Index → X → ℍ[ℝ]}
    {J J' : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (h : T.IsSpinorOn U J ψ) (h' : T.IsSpinorOn U' J' ψ') {i : T.Index} {x : X}
    (hi : x ∈ T.baseSet i) (hU : x ∈ U) (hU' : x ∈ U') (hψ : ψ i x = ψ' i x) : J x = J' x := by
  have hA := ((T.isQuaternionFrame i).bijective hi).2
  refine ContinuousLinearMap.ext fun t => ?_
  obtain ⟨v, rfl⟩ := hA t
  obtain ⟨w, hw⟩ := hA (J x (T.frame i x v))
  obtain ⟨w', hw'⟩ := hA (J' x (T.frame i x v))
  have e := h.mul_eq i x ⟨hi, hU⟩ v w hw.symm
  rw [hψ, ← h'.mul_eq i x ⟨hi, hU'⟩ v w' hw'.symm] at e
  rw [← hw, ← hw', mul_left_cancel₀ (h'.ne_zero i x ⟨hi, hU'⟩) e]

variable [CompactSpace X] [T2Space X]

open Classical in
/-- **The change in one frame.** Let two spinor fields without zeros agree near the closed set `L`
off finitely many points.  The first one is changed near a closed part `K` of a frame so that they
agree near `L ∪ K` off finitely many points, and its new pair is homologous to the old one. -/
theorem IsSpinorOn.exists_agreement {ψ ψ' : T.Index → X → ℍ[ℝ]}
    (h : T.IsSpinorOn (S.punctures : Set X)ᶜ S.J ψ)
    (h' : T.IsSpinorOn (S'.punctures : Set X)ᶜ S'.J ψ') {L O K : Set X} (hL : IsClosed L)
    (hO : IsOpen O) (hLO : L ⊆ O) {F : Finset X} (hF : ∀ p ∈ F, (𝓡∂ 4).IsInteriorPoint p)
    (hψ : ∀ x ∈ O, x ∉ F → ∀ j, x ∈ T.baseSet j → ψ j x = ψ' j x) {i : T.Index} (hK : IsClosed K)
    (hKi : K ⊆ T.baseSet i) :
    ∃ (S₁ : AlmostComplexPair oX) (ψ₁ : T.Index → X → ℍ[ℝ]) (O₁ : Set X) (F₁ : Finset X),
      S.Homologous S₁ ∧ T.IsSpinorOn (S₁.punctures : Set X)ᶜ S₁.J ψ₁ ∧ IsOpen O₁ ∧ L ∪ K ⊆ O₁ ∧
        (∀ p ∈ F₁, (𝓡∂ 4).IsInteriorPoint p) ∧
          ∀ x ∈ O₁, x ∉ F₁ → ∀ j, x ∈ T.baseSet j → ψ₁ j x = ψ' j x := by
  obtain ⟨V₂, hV₂, hKV₂, hV₂i⟩ := normal_exists_closure_subset hK (T.isOpen_baseSet i) hKi
  obtain ⟨V₁, hV₁, hKV₁, hV₁₂⟩ := normal_exists_closure_subset hK hV₂ hKV₂
  obtain ⟨V₀, hV₀, hKV₀, hV₀₁⟩ := normal_exists_closure_subset hK hV₁ hKV₁
  obtain ⟨C, hC, hLC, hCO⟩ := normal_exists_closure_subset hL hO hLO
  have hV₁i : V₁ ⊆ T.baseSet i := subset_closure.trans (hV₁₂.trans (subset_closure.trans hV₂i))
  let P : Finset X := S.punctures ∪ S'.punctures ∪ F
  have hP : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p := fun p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · rcases Finset.mem_union.1 hp with hp | hp
      exacts [S.isInterior p hp, S'.isInterior p hp]
    · exact hF p hp
  have hPS {x : X} (hx : x ∉ P) : x ∉ S.punctures ∧ x ∉ S'.punctures ∧ x ∉ F := by
    simpa [P, not_or, and_assoc] using hx
  let f : X → ℍ[ℝ] := fun x => if x ∈ V₁ then (ψ i x)⁻¹ * ψ' i x else 1
  let W : Set X := (closure V₁)ᶜ ∪ O
  have hfW : ∀ x ∈ W, x ∉ P → f x = 1 := fun x hx hxP => by
    by_cases hxV : x ∈ V₁
    · have hxO : x ∈ O := hx.resolve_left fun h => h (subset_closure hxV)
      have e := hψ x hxO (hPS hxP).2.2 i (hV₁i hxV)
      rw [show f x = (ψ i x)⁻¹ * ψ' i x from if_pos hxV, ← e,
        inv_mul_cancel₀ (h.ne_zero i x ⟨hV₁i hxV, (hPS hxP).1⟩)]
    · exact if_neg hxV
  have hPc : IsOpen ((P : Set X)ᶜ) := P.finite_toSet.isClosed.isOpen_compl
  have hfV : ContinuousOn f (V₁ \ P) := by
    refine ContinuousOn.congr (f := fun x => (ψ i x)⁻¹ * ψ' i x) (ContinuousOn.mul
      (((h.continuousOn i).mono fun x hx => ⟨hV₁i hx.1, (hPS hx.2).1⟩).inv₀ fun x hx =>
        h.ne_zero i x ⟨hV₁i hx.1, (hPS hx.2).1⟩)
      ((h'.continuousOn i).mono fun x hx => ⟨hV₁i hx.1, (hPS hx.2).2.1⟩)) fun x hx => if_pos hx.1
  have hf : ContinuousOn f ((V₁ ∪ W) \ P) := by
    rw [union_sdiff_distrib]
    exact hfV.union_of_isOpen (continuousOn_const.congr fun x hx => hfW x hx.1 hx.2)
      (hV₁.inter hPc) ((isClosed_closure.isOpen_compl.union hO).inter hPc)
  have hf0 : ∀ x ∈ (V₁ ∪ W) \ P, f x ≠ 0 := fun x hx => by
    by_cases hxV : x ∈ V₁
    · rw [show f x = (ψ i x)⁻¹ * ψ' i x from if_pos hxV]
      exact mul_ne_zero (inv_ne_zero (h.ne_zero i x ⟨hV₁i hxV, (hPS hx.2).1⟩))
        (h'.ne_zero i x ⟨hV₁i hxV, (hPS hx.2).2.1⟩)
    · rw [hfW x (hx.1.resolve_left hxV) hx.2]
      exact one_ne_zero
  obtain ⟨Q, w, hQ, hw, hw0, hwE⟩ := exists_extension_off_finite
    (E := closure V₀ ∪ V₂ᶜ ∪ closure C)
    ((isClosed_closure.union hV₂.isClosed_compl).union isClosed_closure)
    (hV₁.union (isClosed_closure.isOpen_compl.union hO))
    (union_subset (union_subset (hV₀₁.trans subset_union_left)
      ((compl_subset_compl.2 hV₁₂).trans (subset_union_left.trans subset_union_right)))
      (hCO.trans (subset_union_right.trans subset_union_right))) hP hf hf0
  have hPQ : ∀ p ∈ P ∪ Q, (𝓡∂ 4).IsInteriorPoint p := fun p hp =>
    (Finset.mem_union.1 hp).elim (hP p) (hQ p)
  have hPQ' {x : X} (hx : x ∉ P ∪ Q) : x ∉ P ∧ x ∉ Q := by simpa [not_or] using hx
  have hw1 : ∀ x ∉ closure V₂, x ∉ P ∪ Q → w x = 1 := fun x hx hxP => by
    rw [hwE x (Or.inl (Or.inr fun h => hx (subset_closure h))) (hPQ' hxP).1]
    exact hfW x (Or.inl fun h => hx (subset_closure (hV₁₂ h))) (hPQ' hxP).1
  obtain ⟨hfield, hi, hne⟩ := (h.toIsSpinorField.mono (U := ((P ∪ Q : Finset X) : Set X)ᶜ)
    fun x hx => (hPS (hPQ' hx).1).1).changeField (i := i)
      (hw.mono fun x hx => (hPQ' hx.2).2) (fun x hx => hw0 x (hPQ' hx.2).2) isClosed_closure hV₂i
        fun x hx => hw1 x hx.2 hx.1
  obtain ⟨S₁, hS₁, h₁⟩ := hfield.exists_pair hPQ
  refine ⟨S₁, T.changeField i w ψ, V₀ ∪ C, P ∪ Q, homologous_changeField h h₁ hPQ
    (hw.mono fun x hx => (hPQ' hx).2) (fun x hx => hw0 x (hPQ' hx).2) isClosed_closure hV₂i hw1, h₁,
      hV₀.union hC, union_subset (hLC.trans subset_union_right) (hKV₀.trans subset_union_left), hPQ,
        fun x hx hxP j hj => ?_⟩
  have hxP' := hPS (hPQ' hxP).1
  by_cases hxi : x ∈ T.baseSet i
  · rw [← hfield.plus_apply j i x ⟨⟨hj, hxi⟩, hxP⟩, ← h'.plus_apply j i x ⟨⟨hj, hxi⟩, hxP'.2.1⟩,
      hi x ⟨hxi, hxP⟩]
    congr 1
    rcases hx with hx | hx
    · rw [hwE x (Or.inl (Or.inl (subset_closure hx))) (hPQ' hxP).1,
        show f x = (ψ i x)⁻¹ * ψ' i x from if_pos (hV₀₁ (subset_closure hx)),
        mul_inv_cancel_left₀ (h.ne_zero i x ⟨hxi, hxP'.1⟩)]
    · rw [hwE x (Or.inr (subset_closure hx)) (hPQ' hxP).1,
        hfW x (Or.inr (hCO (subset_closure hx))) (hPQ' hxP).1, mul_one]
      exact hψ x (hCO (subset_closure hx)) hxP'.2.2 i hxi
  · have hxC : x ∈ C := hx.resolve_left fun h => hxi (hV₁i (hV₀₁ (subset_closure h)))
    rw [hne j x ⟨⟨hj, hxP⟩, fun h => hxi (hV₂i h)⟩]
    exact hψ x (hCO (subset_closure hxC)) hxP'.2.2 j hj

/-- **Two pairs of one `Spin^c` structure** are homologous. -/
theorem HasPair.homologous (h : T.HasPair S) (h' : T.HasPair S') : S.Homologous S' := by
  obtain ⟨ψ, h⟩ := h
  obtain ⟨ψ', h'⟩ := h'
  let Q : Set X → Prop := fun L =>
    ∃ (S₁ : AlmostComplexPair oX) (ψ₁ : T.Index → X → ℍ[ℝ]) (O : Set X) (F : Finset X),
      S.Homologous S₁ ∧ T.IsSpinorOn (S₁.punctures : Set X)ᶜ S₁.J ψ₁ ∧ IsOpen O ∧ L ⊆ O ∧
        (∀ p ∈ F, (𝓡∂ 4).IsInteriorPoint p) ∧
          ∀ x ∈ O, x ∉ F → ∀ j, x ∈ T.baseSet j → ψ₁ j x = ψ' j x
  have key : ∀ L, IsClosed L → Q L → Q (L ∪ closure univ) := by
    refine isCompact_univ.induction_on (p := fun A => ∀ L, IsClosed L → Q L → Q (L ∪ closure A))
      (fun L _ hQ => by simpa using hQ) (fun A B hAB hB L hL hQ => ?_)
      (fun A B hA hB L hL hQ => ?_) fun x _ => ?_
    · obtain ⟨S₁, ψ₁, O, F, hS, h₁, hO, hLO, hF, e⟩ := hB L hL hQ
      exact ⟨S₁, ψ₁, O, F, hS, h₁, hO,
        (union_subset_union_right _ (closure_mono hAB)).trans hLO, hF, e⟩
    · rw [closure_union, ← union_assoc]
      exact hB _ (hL.union isClosed_closure) (hA L hL hQ)
    · obtain ⟨i, hi⟩ := T.exists_mem_baseSet x
      obtain ⟨K, hK, hKc, hKi⟩ := exists_mem_nhds_isClosed_subset ((T.isOpen_baseSet i).mem_nhds hi)
      refine ⟨K, mem_nhdsWithin_of_mem_nhds hK, fun L hL => ?_⟩
      rintro ⟨S₁, ψ₁, O, F, hS, h₁, hO, hLO, hF, e⟩
      obtain ⟨S₂, ψ₂, O₂, F₂, hS₂, h₂⟩ := h₁.exists_agreement h' hL hO hLO hF e hKc hKi
      rw [hKc.closure_eq]
      exact ⟨S₂, ψ₂, O₂, F₂, hS.trans hS₂, h₂⟩
  obtain ⟨S₁, ψ₁, O, F, hS, h₁, -, hO, -, e⟩ := key ∅ isClosed_empty
    ⟨S, ψ, ∅, ∅, .refl S, h, isOpen_empty, Subset.rfl, by simp, by simp⟩
  refine hS.trans (AlmostComplexPair.homologous_of_finite
    (K := (S₁.punctures : Set X) ∪ S'.punctures ∪ F)
    ((S₁.punctures.finite_toSet.union S'.punctures.finite_toSet).union F.finite_toSet)
    subset_union_left (H := fun _ => S'.J)
    (S'.isAlmostComplex.mono (compl_subset_compl.2 (subset_union_right.trans subset_union_left)))
    fun x hx => ⟨?_, rfl⟩)
  obtain ⟨i, hi⟩ := T.exists_mem_baseSet x
  refine h'.eq_of_eq h₁ hi (fun h => hx (Or.inl (Or.inr h))) (fun h => hx (Or.inl (Or.inl h)))
    (e x (hO (Or.inr (subset_closure (mem_univ x)))) (fun h => hx (Or.inr h)) i hi).symm

end FloerAnalysis.SpinCLift
