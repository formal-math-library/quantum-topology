/-
Functionals that are local over every compact set are integrals of operators whose order is bounded
near each point.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional
import Canon.Lemmas.FurtherTheory.BV.LocalOnCompacts

/-!
# Local functionals whose order is bounded near each point

A functional is local over every compact set when its product with each smooth function of compact
support is the integral over the diagonal of a differential operator of finite order.  A partition
of unity glues these operators: the functional itself is then the integral over the diagonal of an
operator which near each point is a differential operator of some finite order.

## Main results

* `BVTheory.isLocalOnCompacts_iff_exists_operator`: the two descriptions agree.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

/-- A finite sum of operators of finite order, each applied to the product with a function, has
finite order. -/
theorem exists_isDiffOpOfOrder_sum {ι : Type*} (t : Finset ι) {r : ι → ℕ}
    {D : ι → Kernel E k → (Fin k → M) → ℝ} {φ : ι → (Fin k → M) → ℝ}
    (hD : ∀ i ∈ t, IsDiffOpOfOrder (powModel n k) (r i) (D i) ∧
      ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ (φ i)) :
    ∃ r, IsDiffOpOfOrder (powModel n k) r fun s : Kernel E k => ∑ i ∈ t, D i (φ i • s) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, isDiffOpOfOrder_clm 0⟩
  | insert i t hi ih =>
    obtain ⟨_, h⟩ := ih fun j hj => hD j (Finset.mem_insert_of_mem hj)
    obtain ⟨h1, h2⟩ := hD i (Finset.mem_insert_self i t)
    simp only [Finset.sum_insert hi]
    exact ⟨_, (h1.comp_mul_fun h2).add h⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The image of an array under an operator of finite order vanishes off the support of the
array. -/
theorem IsDiffOpOfOrder.apply_of_notMem_tsupport {r : ℕ} {D : Kernel E k → (Fin k → M) → ℝ}
    (hD : IsDiffOpOfOrder (powModel n k) r D) {s : Kernel E k} (hs : IsSmoothKernel s)
    {z : Fin k → M} (hz : z ∉ tsupport s) : D s z = 0 :=
  (hD.apply_congr_nhds hs contMDiff_const (notMem_tsupport_iff_eventuallyEq.1 hz)).trans
    (congrFun hD.map_zero z)

variable [MeasurableSpace M] {μ : Measure M} {F : Functional E k}

/-- The integral over the diagonal of an operator that has finite order near each point of it is
local over every compact set. -/
theorem isLocalOnCompacts_of_operator {D : Kernel E k → (Fin k → M) → ℝ}
    (hD : ∀ x : M, ∃ (r : ℕ) (D' : Kernel E k → (Fin k → M) → ℝ),
      IsDiffOpOfOrder (powModel n k) r D' ∧
        ∀ᶠ z in 𝓝 fun _ => x, ∀ s, IsSmoothKernel s → D s z = D' s z)
    (hF : ∀ s, IsTestKernel s → F s = ∫ x, D s (fun _ => x) ∂μ) : IsLocalOnCompacts μ F := by
  intro φ hφ hφc
  -- the part of the diagonal in the support of the factor
  let K : Set (Fin k → M) := tsupport φ ∩ range fun (x : M) _ => x
  have hK : IsCompact K := by
    rcases k with _ | k
    · exact subsingleton_of_subsingleton.isCompact
    · exact hφc.inter_right (Function.LeftInverse.isClosed_range (f := fun z => z 0)
        (fun _ => rfl) (continuous_apply 0) (by fun_prop))
  have h1 : ∀ p ∈ K, ∃ (r : ℕ) (D' : Kernel E k → (Fin k → M) → ℝ) (χ : (Fin k → M) → ℝ),
      IsDiffOpOfOrder (powModel n k) r D' ∧ ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧
        χ =ᶠ[𝓝 p] 1 ∧ ∀ z ∈ tsupport χ, ∀ s, IsSmoothKernel s → D s z = D' s z := by
    rintro - ⟨-, x, rfl⟩
    obtain ⟨r, D', hD', h⟩ := hD x
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 h
    obtain ⟨χ, hχ, -, hχW, hχ1⟩ := exists_pow_bump (n := n) hWo hxW
    exact ⟨r, D', χ, hD', hχ, hχ1, fun z hz => hW z (hχW hz)⟩
  choose! r D' χ hD' hχ hχ1 he using h1
  obtain ⟨t, ψ, ht, hψ, O, hO, hKO, hsum⟩ := exists_cutoffs hK χ hχ hχ1
  have hψφ : ∀ p ∈ t, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ (ψ p * φ) := fun p hp =>
    (hψ p hp).1.mul hφ
  refine ⟨_, exists_isDiffOpOfOrder_sum t fun p hp => ⟨hD' p (ht hp), hψφ p hp⟩, fun s hs => ?_⟩
  rw [mulFunctional_apply hs.1, hF _ (hs.1.isTestKernel_mul_fun hφ hφc)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨_, D₀, hD₀, h₀⟩ := hD x
  have h₀ := h₀.self_of_nhds
  have hs' : ∀ p ∈ t, IsSmoothKernel ((ψ p * φ) • s) := fun p hp => hs.1.mul_fun (hψφ p hp)
  have e : φ • s =ᶠ[𝓝 fun _ => x] ∑ p ∈ t, (ψ p * φ) • s := by
    by_cases hx : (fun _ => x) ∈ tsupport φ
    · filter_upwards [hO.mem_nhds (hKO ⟨hx, x, rfl⟩)] with z hz
      simp only [Finset.sum_apply, Pi.smul_apply', Pi.mul_apply, ← Finset.sum_smul,
        ← Finset.sum_mul, hsum z hz, one_mul]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
      simp [Finset.sum_apply, hz]
  simp only [Finset.sum_apply]
  rw [h₀ _ (hs.1.mul_fun hφ), hD₀.apply_congr_nhds (hs.1.mul_fun hφ) (isSmoothKernel_sum t hs') e,
    hD₀.map_sum t hs', Finset.sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hx : (fun _ => x) ∈ tsupport (χ p)
  · rw [← h₀ _ (hs' p hp), he p (ht hp) _ hx _ (hs' p hp)]
  · have hz : (fun _ => x) ∉ tsupport ((ψ p * φ) • s) := fun h => hx ((hψ p hp).2.1
      (tsupport_mul_subset_left (tsupport_smul_subset_left _ _ h)))
    rw [hD₀.apply_of_notMem_tsupport (hs' p hp) hz,
      (hD' p (ht hp)).apply_of_notMem_tsupport (hs' p hp) hz]

/-- **A functional is local over every compact set if and only if it is the integral over the
diagonal of an operator** which near each point of it is a differential operator of finite order. -/
theorem isLocalOnCompacts_iff_exists_operator [SigmaCompactSpace M] [BorelSpace M]
    (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F) :
    IsLocalOnCompacts μ F ↔ ∃ D : Kernel E k → (Fin k → M) → ℝ,
      (∀ x : M, ∃ (r : ℕ) (D' : Kernel E k → (Fin k → M) → ℝ),
        IsDiffOpOfOrder (powModel n k) r D' ∧
          ∀ᶠ z in 𝓝 fun _ => x, ∀ s, IsSmoothKernel s → D s z = D' s z) ∧
      ∀ s, IsTestKernel s → F s = ∫ x, D s (fun _ => x) ∂μ := by
  refine ⟨fun h => ?_, fun ⟨D, hD, hFD⟩ => isLocalOnCompacts_of_operator hD hFD⟩
  have := hμ.isLocallyFiniteMeasure
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose U hU hzU hUc using exists_isOpen_mem_isCompact_closure (X := Fin k → M)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (powModel n k) isClosed_univ U hU
    fun z _ => mem_iUnion.2 ⟨z, hzU z⟩
  choose φ hφ hφc _ hφ1 using fun i => exists_pow_cutoff (n := n) (K := tsupport (ρ i))
    ((hUc i).of_isClosed_subset (isClosed_tsupport _) ((hρ i).trans subset_closure)) isOpen_univ
    (subset_univ _)
  choose D hD hFD using fun i => h (φ i) (hφ i) (hφc i)
  choose r hD using hD
  refine ⟨fun s z => ∑ᶠ i, D i (⇑(ρ i) • s) z, fun x => ?_, fun s hs => ?_⟩
  · obtain ⟨W, hW, hWf⟩ := ρ.locallyFinite.closure fun _ => x
    obtain ⟨r', hr'⟩ := exists_isDiffOpOfOrder_sum hWf.toFinset fun i _ => ⟨hD i, (ρ i).contMDiff⟩
    refine ⟨r', _, hr', Filter.eventually_of_mem hW fun z hz s hs => ?_⟩
    rw [Finset.sum_apply]
    refine finsum_eq_sum_of_support_subset _ fun i hi => by_contra fun hn => hi ?_
    exact (hD i).apply_of_notMem_tsupport (hs.mul_fun (ρ i).contMDiff) fun h =>
      hn (by simpa using ⟨z, tsupport_smul_subset_left _ _ h, hz⟩)
  · have hρs : ∀ i, IsTestKernel (⇑(ρ i) • s) := fun i => hs.mul_fun (ρ i).contMDiff
    -- finitely many of the products are not zero, and their sum is the array
    have hJ := ρ.locallyFinite.finite_nonempty_inter_compact hs.2
    have hJ0 : ∀ i ∉ hJ.toFinset, ⇑(ρ i) • s = 0 := fun i hi => funext fun z => by
      by_contra hn
      simp only [Pi.smul_apply', Pi.zero_apply, smul_eq_zero, not_or] at hn
      exact hi (by simpa using ⟨z, hn.1, subset_tsupport _ hn.2⟩)
    have e : ∑ i ∈ hJ.toFinset, ⇑(ρ i) • s = s := funext fun z => by
      by_cases hz : s z = 0
      · simp [hz]
      · rw [Finset.sum_apply]
        simp only [Pi.smul_apply', ← Finset.sum_smul]
        rw [← finsum_eq_sum_of_support_subset, ρ.sum_eq_one (mem_univ z), one_smul]
        exact fun i hi => by simpa using ⟨z, hi, subset_tsupport _ hz⟩
    have hFi : ∀ i, F (⇑(ρ i) • s) = ∫ x, D i (⇑(ρ i) • s) (fun _ => x) ∂μ := fun i => by
      rw [← hFD i _ (hρs i), mulFunctional_apply (hρs i).1]
      exact congrArg F (mul_fun_eq_self (fun z hz => (hφ1 i z hz).self_of_nhds)
        (tsupport_smul_subset_left (⇑(ρ i)) s)).symm
    have hsum : ∀ x : M, ∑ᶠ i, D i (⇑(ρ i) • s) (fun _ => x) =
        ∑ i ∈ hJ.toFinset, D i (⇑(ρ i) • s) (fun _ => x) := fun x =>
      finsum_eq_sum_of_support_subset _ fun i hi => by_contra fun hn => hi (by
        simp only [hJ0 i hn, (hD i).map_zero, Pi.zero_apply])
    rw [← congrArg F e, hF.isTestFunctional.map_sum _ fun i _ => hρs i]
    simp only [hsum, hFi]
    rcases k with _ | k
    · have hc : ∀ x : M, (fun _ : Fin 0 => x) = default := fun x => Subsingleton.elim _ _
      simp only [hc, integral_const, Finset.smul_sum]
    · exact (integral_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport
        (((hD i).contMDiff_apply _ (hρs i).1).continuous.comp (by fun_prop))
        (.intro ((hρs i).2.image (continuous_apply 0)) fun x hx =>
          (hD i).apply_of_notMem_tsupport (hρs i).1 fun hm => hx ⟨_, hm, rfl⟩)).symm

end BVTheory
