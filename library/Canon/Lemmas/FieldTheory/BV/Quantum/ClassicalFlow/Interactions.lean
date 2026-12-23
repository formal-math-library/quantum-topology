/-
The interactions at small parametrices that the classical interaction makes in the limit.
-/
import Canon.Lemmas.FieldTheory.BV.ProperSupport
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.Continuity
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.Convergence
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.Limit
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.ComposeInteraction
import Canon.Lemmas.FurtherTheory.BV.LocalFunctional

/-!
# The interactions made by the classical one

Along a sequence of parametrices that tends to zero the flows from late members to a given one take
the classical interaction to interactions whose parts of order zero in `ħ` converge.  The limits are
the order zero parts of flows of one interaction, and they tend to the classical interaction.

## Main definitions and results

* `BVTheory.IsScaleLimit`: such limits.
* `BVTheory.exists_isScaleLimit`: they exist.
* `BVTheory.IsScaleLimit.tendsto_interaction`: they tend to the classical interaction.
* `BVTheory.IsScaleLimit.eventually_isClusteredOver`: their supports shrink to the diagonal.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A line of the flow reaches its points by the flows with the multiples of the kernel. -/
theorem IsInteractionLine.isRGFlow_smul {E : FieldBundle n M} {P : Kernel E 2} {γ : ℝ → Series E}
    (h : IsInteractionLine P γ) (t : ℝ) : IsRGFlow (t • P) (γ 0) (γ t) := by
  refine ⟨fun u => γ (t * u), by simp, by simp, fun u => h.isInteraction _,
    fun i m hm w hw u => ?_⟩
  refine ((h.hasDerivAt i m hm w hw (t * u)).comp u
    ((hasDerivAt_id u).const_mul t)).congr_deriv ?_
  rw [seriesCross_smul_kernel t P (h.isInteraction _).isDistribution
    (h.isInteraction _).isDistribution]
  rcases i with _ | i
  · simp only [hbarShift, mul_one, Pi.zero_apply]
    ring
  · simp only [hbarShift, mul_one,
      contract_smul_kernel t P ((h.isInteraction _).isDistribution _ _)]
    ring

variable [MeasurableSpace M]

/-- The classical interaction as a series without further terms. -/
theorem ClassicalTheory.isInteraction_single (T : ClassicalTheory n M) :
    IsInteraction (Pi.single 0 T.interaction : Series T.bundle) :=
  BVTheory.isInteraction_single T.isDistribution_interaction T.isSymmetric_interaction
    T.isOfDegree_interaction
    (fun l => hasProperSupport_of_isLocalFunctional (T.isLocalFunctional_interaction l))
    T.interaction_eq_zero

/-- The classical interaction has smooth first derivatives. -/
theorem ClassicalTheory.hasSmoothFirstDerivative_interaction [BorelSpace M]
    (T : ClassicalTheory n M) : HasSmoothFirstDerivative T.density T.interaction := fun k =>
  (T.isLocalFunctional_interaction (1 + k)).exists_isFirstDerivative T.isSmoothPositiveDensity
    (T.isDistribution_interaction (1 + k))

variable {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- The series `J` are the **interactions that the classical one makes** at the members of a
sequence of parametrices: they are the flows of one without higher terms in `ħ`, and in order zero
the limits of the flows `B` of the classical interaction from late members. -/
structure IsScaleLimit (Φ : ℕ → Parametrix G) (B : ℕ → ℕ → Series T.bundle)
    (J : ℕ → Series T.bundle) : Prop where
  /-- The flows of the classical interaction. -/
  isRGFlow_pair : ∀ i j P, IsPropagatorDifference (Φ i) (Φ j) P →
    IsRGFlow P (Pi.single 0 T.interaction) (B i j)
  /-- The first interaction has no higher terms. -/
  eq_single : J 0 = Pi.single 0 (J 0 0)
  /-- The others are its flows. -/
  isRGFlow : ∀ j P, IsPropagatorDifference (Φ 0) (Φ j) P → IsRGFlow P (J 0) (J j)
  /-- They are the limits in order zero. -/
  tendsto : ∀ j m w, IsTestKernel w → Tendsto (fun i => B i j 0 m w) atTop (𝓝 (J j 0 m w))

variable [SecondCountableTopology M] [BorelSpace M] {Φ : ℕ → Parametrix G}

/-- **The interactions made by the classical one exist.** -/
theorem exists_isScaleLimit (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ) :
    ∃ B J, IsScaleLimit Φ B J := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hA := T.isInteraction_single
  have hδ : HasSmoothFirstDerivative T.density
      ((Pi.single 0 T.interaction : Series T.bundle) 0) := by
    rw [Pi.single_eq_same]
    exact T.hasSmoothFirstDerivative_interaction
  obtain ⟨S, -, hSp, -, -, hSj⟩ := h.exists_proper_support (Φ 0)
  choose P hP using fun i j => exists_isPropagatorDifference (Φ i) (Φ j)
  have hPS : ∀ i j, tsupport (P i j) ⊆ S := fun i j =>
    (hP i j).tsupport_subset.trans (union_subset (hSj i) (hSj j))
  have hPc : ∀ i j, IsContractionKernel (P i j) := fun i j => (hP i j).isContractionKernel
  choose B hB using fun i j => (existsUnique_isRGFlow_of_isInteraction (hPc i j) hA).exists
  have hB' : ∀ i j Q, IsPropagatorDifference (Φ i) (Φ j) Q →
      IsRGFlow Q (Pi.single 0 T.interaction) (B i j) := fun i j Q hQ => hQ.eq (hP i j) ▸ hB i j
  have hBI : ∀ i j, IsInteraction (B i j) := fun i j =>
    have ⟨γ, _, h1, hγ, _⟩ := hB i j
    h1 ▸ hγ 1
  -- the flows with kernels in one proper set are confined alike
  have hconf : ∀ l {K : Set M}, IsCompact K → ∃ L, IsCompact L ∧ ∀ Q C, IsContractionKernel Q →
      tsupport Q ⊆ S → IsRGFlow Q (Pi.single 0 T.interaction) C →
        IsConfinedOver (distSupport (C 0 l)) K L := fun l K hK => by
    obtain ⟨L, hL, hconf⟩ := exists_confined_interaction hSp hA.hasProperSupport (0, l) hK
    refine ⟨L, hL, fun Q C hQ hQS ⟨γ, h0, h1, hγ, hd⟩ => ?_⟩
    exact h1 ▸ hconf Q hQS γ h0 hγ hd 1
  obtain ⟨X, hX, hXlim⟩ := exists_isInteraction_tendsto (fun i => hBI i 0)
    (fun l K hK => have ⟨L, hL, h⟩ := hconf l hK
      ⟨L, hL, fun i => h _ _ (hPc i 0) (hPS i 0) (hB i 0)⟩)
    fun l v hv => h.exists_tendsto_isRGFlow hp hB' hδ tendsto_id (.inr ⟨0, rfl⟩) hv
  choose γ hγ hγ0 using fun j => exists_isInteractionLine (hPc 0 j) hX
  have hflow : ∀ j, IsRGFlow (P 0 j) (Pi.single 0 X) (γ j 1) := fun j =>
    isRGFlow_iff_isInteractionLine.2 ⟨γ j, hγ j, hγ0 j, rfl⟩
  have h00 : γ 0 1 = Pi.single 0 X := by
    have h0 : IsPropagatorDifference (Φ 0) (Φ 0) 0 :=
      ⟨contMDiff_const, fun t _ => by simp [kernelIntegral]⟩
    exact (hflow 0).unique ((hP 0 0).eq h0 ▸ hX.isRGFlow_zero)
  refine ⟨B, fun j => γ j 1, hB', by simp [h00], fun j Q hQ => ?_, fun j m w hw => ?_⟩
  · rw [h00, hQ.eq (hP 0 j)]
    exact hflow j
  choose η hη hη0 using fun i => exists_isInteractionLine (hPc 0 j) (hBI i 0)
  have hQ : ∀ i (t : ℝ), IsContractionKernel (P i 0 + t • P 0 j) := fun i t =>
    (hPc i 0).add ((hPc 0 j).const_smul t)
  have hQS : ∀ i (t : ℝ), tsupport (P i 0 + t • P 0 j) ⊆ S := fun i t =>
    (tsupport_add _ _).trans (union_subset (hPS i 0)
      ((closure_mono (Function.support_const_smul_subset t (P 0 j))).trans (hPS 0 j)))
  have htrans : ∀ i t, IsRGFlow (P i 0 + t • P 0 j) (Pi.single 0 T.interaction) (η i t) :=
    fun i t => (hB i 0).trans (hPc i 0) ((hPc 0 j).const_smul t) (hη0 i ▸ (hη i).isRGFlow_smul t)
  have hη1 : ∀ i, η i 1 = B i j := fun i =>
    (htrans i 1).unique (hB' i j _ (by simpa using (hP i 0).trans (hP 0 j)))
  simp only [← hη1]
  refine tendsto_interactionLine (hPc 0 j) hη (hγ j) (fun l K hK => ?_) (fun l v hv => ?_) 1 hw
  · obtain ⟨L, hL, hLc⟩ := hconf l hK
    exact ⟨L, hL, fun i t => hLc _ (η i t) (hQ i t) (hQS i t) (htrans i t)⟩
  · simpa only [hη0, hγ0, Pi.single_eq_same] using hXlim l v hv

/-- Parametrices that tend to zero have differences of propagators that are small over a compact
set. -/
theorem TendsToZero.eventually_isSmallOver (h : TendsToZero Φ) {V : Set (Fin 2 → M)} {K : Set M}
    (hV : IsDiagonalNhd V) (hK : IsCompact K) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ P, IsPropagatorDifference (Φ p.1) (Φ p.2) P →
      IsSmallOver (tsupport P) K V := by
  have hΦ : ∀ᶠ j in atTop, IsSmallOver (distSupport (Φ j).1) K V :=
    (h V K hV hK).mono fun j hj => (Φ j).isSmallOver hj
  filter_upwards [hΦ.prod_mk hΦ] with p hp P hP
  exact isSmallOver_of_subset_union hP.tsupport_subset hp.1 hp.2

namespace IsScaleLimit

variable {B : ℕ → ℕ → Series T.bundle} {J : ℕ → Series T.bundle}

/-- **The interactions tend to the classical one in order zero.** -/
theorem tendsto_interaction (hJ : IsScaleLimit Φ B J) (h : TendsToZero Φ)
    (hp : PropagatorsTendToZero Φ) {m : ℕ} {w : Kernel T.bundle m} (hw : IsTestKernel w) :
    Tendsto (fun j => J j 0 m w) atTop (𝓝 (T.interaction m w)) := by
  have hlim := (h.tendsto_isRGFlow hp hJ.isRGFlow_pair (by
    rw [Pi.single_eq_same]
    exact T.hasSmoothFirstDerivative_interaction) hw).comp tendsto_prod_swap
  rw [Pi.single_eq_same] at hlim
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  filter_upwards [(hlim.eventually (Metric.closedBall_mem_nhds _ hε)).curry] with j hj
  exact Metric.isClosed_closedBall.mem_of_tendsto (hJ.tendsto j m w hw) hj

/-- **The supports of the interactions shrink to the diagonal** in order zero. -/
theorem eventually_isClusteredOver (hJ : IsScaleLimit Φ B J) (h : TendsToZero Φ) (m : ℕ)
    {W : Set (Fin 2 → M)} {K : Set M} (hW : IsDiagonalNhd W) (hK : IsCompact K) :
    ∀ᶠ j in atTop, IsClusteredOver (distSupport (J j 0 m)) K W := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨V₀, S, hV₀, hS, K₁, K₂, hK₁, hK₂, hKK₁, hK₁₂, -, hchain, hpairs, hlinked⟩ :=
    exists_scale hK isOpen_univ (subset_univ _) hW
  obtain ⟨V, hV, -, K', hK', -, -, hclu⟩ :=
    exists_scale_clustered (E := T.bundle) (0, m) hK₁ isOpen_univ (subset_univ _) hV₀
  have hsmall := (tendsto_prod_swap.eventually (h.eventually_isSmallOver hV hK')).curry
  filter_upwards [hsmall] with j hj
  have hrefl : ∀ c, IsLinked V₀ c c := fun c => Or.inl (mem_isDiagonalNhd_pair hV₀ c)
  refine IsClusteredOver.of_eq_zero hKK₁ hK₂.isClosed hS hlinked fun w hw p i' j' hsupp => ?_
  refine tendsto_nhds_unique (hJ.tendsto j m w hw) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hj] with i hi
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (Φ i) (Φ j)
  obtain ⟨γ, h0, h1, hγ, hd⟩ := hJ.isRGFlow_pair i j P hP
  have hc := hclu P γ hγ hd (hi P hP) (fun b _ x hx p _ a c => by
    rw [h0] at hx
    have hdiag : ∀ a c, x a = x c := by
      rcases b with ⟨_ | b, l⟩
      · exact eq_of_isLocalFunctional (T.isLocalFunctional_interaction l) (by simpa using hx)
      · simp [distSupport_zero] at hx
    exact hdiag a c ▸ .inl (mem_isDiagonalNhd_pair hV _)) 1
  rw [h1] at hc
  refine (((h1 ▸ hγ 1 : IsInteraction (B i j)).isDistribution 0 m).apply_eq_zero_of_disjoint
    (disjoint_left.2 fun z hz hzF => (hsupp z hz).2 ?_)).symm
  have hzp := (hsupp z hz).1
  have hl : ∀ i' j', IsLinked V₀ (z i') (z j') := hc z hzF p hzp
  exact ⟨(hchain _ _ _ _ hzp (hl p i') (hrefl _) (hrefl _)).1,
    (hchain _ _ _ _ hzp (hl p j') (hrefl _) (hrefl _)).1,
    hpairs _ (z i') (z i') _ (z j') (z j') _ hzp (hl p i') (hrefl _) (hrefl _) (hl p j') (hrefl _)
      (hrefl _)⟩

end IsScaleLimit

end BVTheory
