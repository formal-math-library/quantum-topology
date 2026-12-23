/-
The flow of interactions keeps smooth first derivatives.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Glue
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.SmoothTerms

/-!
# The flow keeps smooth first derivatives

An interaction has smooth first derivatives when those in the directions of all fields are smooth
sections.  For compact supports the right hand side of the flow keeps them, and each coefficient on
a line of the flow is the initial one plus a combination of right hand sides.  The flow is local,
which gives the general case.

## Main results

* `BVTheory.exists_isFirstDerivative_of_forall_eqOver`: smooth first derivatives are local.
* `BVTheory.IsRGFlow.hasSmoothFirstDerivative`: the flow keeps smooth first derivatives.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2} {k : ℕ}

/-- **A coefficient on a line of the flow** is the initial one plus a combination of the right hand
sides at integer times. -/
theorem IsInteractionLine.exists_apply_eq_add_sum {γ : ℝ → Series E} (h : IsInteractionLine P γ)
    (hP : IsContractionKernel P) (i : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (N : ℕ) (c : ℝ → ℕ → ℝ), ∀ t w, IsTestKernel w →
      γ t i m w = γ 0 i m w + ∑ r ∈ range N, c t r * flowField P (γ r) i m w := by
  obtain ⟨N, hN⟩ := exists_natDegree_interactionPath (E := E) (i, m)
  choose Q hQ _ using fun r : ℕ =>
    exists_primitive (Lagrange.basis (range (N + 1)) (fun r : ℕ => (r : ℝ)) r)
  refine ⟨N + 1, fun t r => (Q r).eval t - (Q r).eval 0, fun t w hw => ?_⟩
  obtain ⟨R, hR, hRe⟩ := hN P γ hP h.isInteraction h.hasDerivAt w hw
  have hd : ∀ t, HasDerivAt (fun t => γ t i m w) (flowField P (γ t) i m w) t := fun t => by
    have := h.hasDerivAt i m hm w hw t
    rwa [flowField, onSmooth_apply _ hw.1]
  have hRd : ∀ t, (derivative R).eval t = flowField P (γ t) i m w := fun t =>
    (R.hasDerivAt t).unique ((hd t).congr_of_eventuallyEq (.of_forall fun t => (hRe t).symm))
  refine eq_of_hasDerivAt_eq (g := fun t => γ 0 i m w +
    ∑ r ∈ range (N + 1), ((Q r).eval t - (Q r).eval 0) * flowField P (γ r) i m w) hd
      (fun t => ?_) (by simp) t
  rw [← hRd t, eval_eq_sum_basis ((natDegree_derivative_le R).trans ((Nat.sub_le _ _).trans hR))]
  refine (HasDerivAt.fun_sum fun r _ => (((Q r).hasDerivAt t).sub_const ((Q r).eval 0)).mul_const
    (flowField P (γ r) i m w)).const_add _ |>.congr_deriv ?_
  simp only [hQ, hRd]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {hμ : IsSmoothPositiveDensity n μ}

/-- **A line of the flow with compact supports keeps smooth first derivatives.** -/
theorem IsInteractionLine.mem_smoothTerms {γ : ℝ → Series E} (h : IsInteractionLine P γ)
    (hP : IsContractionKernel P) (hc : ∀ t i m, γ t i m ∈ observableTerms E m univ 0)
    (h0 : ∀ i m, γ 0 i m ∈ smoothTerms E m hμ univ 0) (t : ℝ) (i m : ℕ) :
    γ t i m ∈ smoothTerms E m hμ univ 0 := by
  induction hr : seriesRank (i, m) using Nat.strong_induction_on generalizing i m t with
  | _ r ih =>
  subst hr
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [(h.isInteraction t).apply_zero]
    exact zero_mem _
  obtain ⟨N, c, hN⟩ := h.exists_apply_eq_add_sum hP i hm
  have hf : ∀ t, flowField P (γ t) i m ∈ smoothTerms E m hμ univ 0 := fun t => by
    let A : Series E := fun j l => if seriesRank (j, l) < seriesRank (i, m) then γ t j l else 0
    have hA : ∀ j l, A j l ∈ smoothTerms E l hμ univ 0 := fun j l => by
      by_cases hj : seriesRank (j, l) < seriesRank (i, m)
      · simpa only [A, if_pos hj] using ih _ hj t j l rfl
      · simpa only [A, if_neg hj] using zero_mem _
    have hAi : IsInteraction A := isInteraction_of_mem (fun j l => (hA j l).1) fun j l h' => by
      simp [A, (h.isInteraction t).eq_zero_of_isAbsentTerm h']
    rw [flowField_congr (h.isInteraction t) hAi fun j l hj => by simp [A, hj]]
    exact flowField_mem_smoothTerms hP hA i m
  have e : γ t i m = γ 0 i m + ∑ r ∈ range N, c t r • flowField P (γ r) i m := by
    obtain ⟨hd, hdc, -, -⟩ := Submodule.add_mem _ (hc 0 i m) (Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ (c t r) (hf r).1 : ∑ r ∈ range N, c t r • flowField P (γ r) i m ∈ _)
    refine (hc t i m).1.ext_testKernel hd (hc t i m).2.1.isCompact_distSupport
      hdc.isCompact_distSupport fun w hw => ?_
    simp [hN t w hw, Finset.sum_apply]
  rw [e]
  exact Submodule.add_mem _ (h0 i m) (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hf r))

/-- **Smooth first derivatives are local**: a functional has one if over each compact set it is
equal to a functional that has one. -/
theorem exists_isFirstDerivative_of_forall_eqOver (hμ : IsSmoothPositiveDensity n μ)
    {F : Functional E (1 + k)} (hF : IsDistribution F)
    (h : ∀ K, IsCompact K → ∃ F', EqOver K F F' ∧ ∃ δ, IsFirstDerivative μ F' δ) :
    ∃ δ, IsFirstDerivative μ F δ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  choose! F' hF' δ hδ using h
  refine exists_isFirstDerivative_of_forall_firstTensor hμ hF fun w hw c => ?_
  have hg : ∀ {K : Set M}, IsCompact K → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => δ K x c w :=
    fun hK => (hδ _ hK).contMDiff_apply c w hw
  have hKf : ∀ {K : Set M}, IsCompact K → ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → tsupport f ⊆ K → F (firstTensor f c w) = ∫ x, f x * δ K x c w ∂μ :=
    fun hK f hf hfc hfK => (hF' _ hK _ (isTestKernel_firstTensor hf hfc c hw) fun x hx =>
      ⟨_, hfK (tsupport_firstTensor_subset f c w hx).1⟩).trans
        ((hδ _ hK).apply_firstTensor hf hfc c hw)
  choose K hK hxK using fun x : M => exists_compact_mem_nhds x
  have heq : ∀ {L : Set M}, IsCompact L → ∀ x ∈ interior L, δ (K x) x c w = δ L x c w :=
    fun {L} hL x hx => sub_eq_zero.1 <| eq_zero_of_forall_integral_mul_eq_zero hμ
      ((hg (hK x)).sub (hg hL)) (isOpen_interior.inter isOpen_interior) (fun f hf hfc hfO => by
        have hi : ∀ {L : Set M}, IsCompact L → Integrable (fun y => f y * δ L y c w) μ := fun hL =>
          (hf.continuous.mul (hg hL).continuous).integrable_of_hasCompactSupport hfc.mul_right
        simp only [mul_sub]
        rw [integral_sub (hi (hK x)) (hi hL), ← hKf (hK x) f hf hfc
          (hfO.trans (inter_subset_left.trans interior_subset)), ← hKf hL f hf hfc
          (hfO.trans (inter_subset_right.trans interior_subset)), sub_self])
      ⟨mem_interior_iff_mem_nhds.2 (hxK x), hx⟩
  refine ⟨fun x => δ (K x) x c w, fun x => ((hg (hK x)) x).congr_of_eventuallyEq ?_,
    fun f hf hfc => ?_⟩
  · filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hxK x))] with y hy
    exact heq (hK x) y hy
  · obtain ⟨L, hL, hfL⟩ := exists_compact_superset hfc
    rw [hKf hL f hf hfc (hfL.trans interior_subset)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport f
    · simp only [heq hL x (hfL hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- A cut-off of a jet with smooth first derivatives has smooth first derivatives. -/
theorem hasSmoothFirstDerivative_cutJet (hμ : IsSmoothPositiveDensity n μ) {A : Jet E}
    (hA : ∀ k, IsDistribution (A k)) (hδ : HasSmoothFirstDerivative μ A) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    HasSmoothFirstDerivative μ (cutJet φ A) := fun k => by
  classical
  obtain ⟨δ, hδ⟩ := hδ k
  refine (exists_isFirstDerivative_iff hμ ((hA _).cutoff_spec (contMDiff_powerCutoff hφ _)
    (isCompact_tsupport_powerCutoff hφc _)).1).2 fun w hw => ⟨fun x c => φ x * δ x c
      (powerCutoff φ k • w), contMDiff_pi_space.2 fun c => hφ.mul (hδ.contMDiff_apply c _
        (hw.mul_fun (contMDiff_powerCutoff hφ k))), fun u hu _ => ?_⟩
  have := fieldDerivative_cutJet_eq_integral hφ hφc hu hδ hw.1
  rwa [fieldDerivative, onSmooth_apply _ hw.1] at this

/-- **The flow of interactions keeps smooth first derivatives.** -/
theorem IsRGFlow.hasSmoothFirstDerivative {A B : Series E} (h : IsRGFlow P A B)
    (hμ : IsSmoothPositiveDensity n μ) (hP : IsContractionKernel P)
    (hA : ∀ i, HasSmoothFirstDerivative μ (A i)) (i : ℕ) : HasSmoothFirstDerivative μ (B i) := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := isRGFlow_iff_isInteractionLine.1 h
  have hA₀ := hγ.isInteraction 0
  refine fun k => exists_isFirstDerivative_of_forall_eqOver hμ
    ((hγ.isInteraction 1).isDistribution i (1 + k)) fun K hK => ?_
  obtain ⟨L, hL, hloc⟩ := exists_eqOver_interactionLine hP hA₀.hasProperSupport (i, 1 + k) hK
  obtain ⟨φ, hφ, hφc, hφ1⟩ := exists_cutoff (n := n) ((weightIndices (2 * i + (1 + k))
    ).isCompact_biUnion fun b _ => isCompact_iUnion_image (isCompact_iUnion fun p =>
      hA₀.hasProperSupport b.1 b.2 p L hL))
  have hmem : ∀ j l, cutJet φ (γ 0 j) l ∈ observableTerms E l univ 0 := fun j =>
    (isClassicalObservable_cutJet (hA₀.isDistribution j) (hA₀.isSymmetric j) (hA₀.isOfDegree j) hφ
      hφc (subset_univ _)).coeff
  have hA' : IsInteraction fun j => cutJet φ (γ 0 j) := isInteraction_of_mem hmem fun j l hjl =>
    funext fun s => by simp [cutJet, mulFunctional, hA₀.eq_zero_of_isAbsentTerm hjl]
  obtain ⟨γ', h0, hint, hmem', hd⟩ := exists_interactionPath hP hA' hmem
  have hγ' : IsInteractionLine P γ' := ⟨hint, hd⟩
  refine ⟨γ' 1 i (1 + k), hloc γ γ' hγ hγ' (fun b => subset_rfl) (fun b hb s hs hsL => ?_) 1,
    (hγ'.mem_smoothTerms (hμ := hμ) hP hmem' (fun j l => h0 ▸ ⟨hmem j l, fun k' hk => ?_⟩) 1 i
      (1 + k)).2 k rfl⟩
  · rw [h0]
    refine .trans ?_ (mulFunctional_apply hs.1).symm
    refine ((hA₀.isDistribution _ _).apply_mul_fun_of_isAdmissible (hs.isAdmissible _)
      (contMDiff_powerCutoff hφ _) fun x hx => powerCutoff_eventuallyEq_one fun q => hφ1 _ ?_).symm
    have hx' : x ∈ ⋃ p, distSupport (γ 0 b.1 b.2) ∩ {x | x p ∈ L} :=
      mem_iUnion.2 ((hsL x hx.1).imp fun p hp => ⟨hx.2, hp⟩)
    exact Set.mem_biUnion (Finset.mem_coe.2 (mem_weightIndices hb))
      (subset_pi_iUnion_image _ hx' q trivial)
  · subst hk
    exact hasSmoothFirstDerivative_cutJet hμ (hA₀.isDistribution j) (hA j) hφ hφc k'

end BVTheory
