/-
Functionals on fields are the continuous linear forms on test sections.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.Fubini
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible
import Canon.Lemmas.FieldTheory.BV.TestSection.Families
import Canon.Lemmas.Manifold.SmoothFormTopology.SmoothDual

/-!
# The dual of the test sections

A functional of polynomial degree `k` on the fields is a distribution in the usual sense: a linear
form on the smooth sections of `E^{⊠ k}` over `M^k` with compact support which is continuous in the
usual topology.  Conversely each such form is the restriction of exactly one functional.

## Main results

* `BVTheory.IsDistribution.continuous_toKernel`: functionals are continuous.
* `BVTheory.exists_equiv_testSection_dual`: the functionals are the distributions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

universe u

namespace BVTheory

open TestSection

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k : ℕ}

/-- **A functional is continuous** on the test sections with support in one compact set, for uniform
convergence of all derivatives. -/
theorem IsDistribution.continuous_toKernel {F : Functional E k} (hF : IsDistribution F)
    {K : Set (Fin k → M)} (hK : IsCompact K) : Continuous[supportTopology K, _]
      fun s : {s : TestSection E k // tsupport (toKernel s) ⊆ K} => F (toKernel s.1) := by
  classical
  have := boundaryless_powModel n k
  choose b hb hbc hbs hb1 using fun p : Fin k → M => exists_pow_bump (n := n)
    (isOpen_extChartAt_source (I := powModel n k) p) (mem_extChartAt_source p)
  let e : (Fin k → M) → (Fin k → M) → Fin k → EuclideanSpace ℝ (Fin n) :=
    fun p x => b p x • extChartAt (powModel n k) p x
  have he (p) : ContMDiff (powModel n k) 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) ∞ (e p) := by
    refine contMDiff_of_tsupport fun x hx => ?_
    have hx' := hbs p (tsupport_smul_subset_left _ _ hx)
    exact (hb p x).smul ((contMDiffOn_extChartAt (I := powModel n k) (n := ∞) (x := p)).contMDiffAt
      (extChartAt_source (powModel n k) p ▸ (isOpen_extChartAt_source p).mem_nhds hx'))
  choose χ hχ hχc hχs hχ1 using fun p : Fin k → M => exists_pow_bump (n := n)
    (isOpen_interior (s := {x | b p x = 1})) (mem_interior_iff_mem_nhds.2 (hb1 p))
  obtain ⟨κ, hκ, hκc, -, hκ1⟩ := exists_pow_cutoff (n := n) hK isOpen_univ (subset_univ K)
  obtain ⟨hF', hFs⟩ := hF.cutoff_spec hκ hκc
  have hFc : IsCompact (distSupport (mulFunctional κ F)) :=
    (hκc.inter_left (isClosed_distSupport F)).of_isClosed_subset (isClosed_distSupport _) hFs
  obtain ⟨T, ψ, -, hψ, O, -, hKO, hsum⟩ :=
    exists_cutoffs hK χ (fun p _ => hχ p) fun p _ => hχ1 p
  have hψb (p) (hp : p ∈ T) (x) (hx : x ∈ tsupport (ψ p)) : b p x = 1 :=
    interior_subset (s := {x | b p x = 1}) (hχs p ((hψ p hp).2.1 hx))
  have hψs (p) (hp : p ∈ T) : tsupport (ψ p) ⊆ (extChartAt (powModel n k) p).source :=
    fun x hx => hbs p (subset_tsupport _ (by simp [hψb p hp x hx]))
  have hψc (p) (hp : p ∈ T) : IsCompact (tsupport (ψ p)) :=
    (hχc p).of_isClosed_subset (isClosed_tsupport _) (hψ p hp).2.1
  choose! θ hθ hθc hθs hθ1 using fun p (hp : p ∈ T) =>
    exists_pow_cutoff (n := n) (M := EuclideanSpace ℝ (Fin n))
      ((hψc p hp).image_of_continuousOn ((continuousOn_extChartAt p).mono (hψs p hp)))
      (isOpen_extChartAt_target p)
      (image_subset_iff.2 fun x hx => (extChartAt (powModel n k) p).map_source (hψs p hp hx))
  have hcomp (s : TestSection E k) := contMDiff_pi_space.1 s.isTestKernel.1
  have hdec (s : {s : TestSection E k // tsupport (toKernel s) ⊆ K}) :
      F (toKernel s.1) = ∑ p ∈ T, ∑ α, localDual (mulFunctional κ F) (ψ p) (e p) α
        fun y => θ p y * toKernel s.1 ((extChartAt (powModel n k) p).symm y) α := by
    have hz (x) (hx : x ∉ K) : toKernel s.1 x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (s.2 h)
    have h1 : κ • toKernel s.1 = toKernel s.1 := funext fun x => by
      by_cases hx : x ∈ K
      · simp [(hκ1 x hx).eq_of_nhds]
      · simp [hz x hx]
    have h2 : ∑ p ∈ T, ψ p • toKernel s.1 = toKernel s.1 := funext fun x => by
      by_cases hx : x ∈ K
      · simp [Finset.sum_apply, ← Finset.sum_smul, hsum x (hKO hx)]
      · simp [Finset.sum_apply, hz x hx]
    calc F (toKernel s.1)
        = mulFunctional κ F (∑ p ∈ T, ψ p • toKernel s.1) := by
          rw [h2, mulFunctional_apply s.1.isTestKernel.1, h1]
      _ = ∑ p ∈ T, mulFunctional κ F (ψ p • toKernel s.1) :=
          hF'.map_sum hFc T fun p hp => s.1.isTestKernel.1.mul_fun (hψ p hp).1
      _ = _ := Finset.sum_congr rfl fun p hp => by
        rw [sum_localDual hF' hFc (hψ p hp).1 (he p) fun α => contDiff_mul_chart
          (contMDiff_pow_iff_contDiff.1 (hθ p hp)) p (hθs p hp) (hcomp s.1 α)]
        refine congrArg _ (funext fun x => funext fun α => ?_)
        by_cases hx : x ∈ tsupport (ψ p)
        · have h3 : e p x = extChartAt (powModel n k) p x := by
            simp only [e, hψb p hp x hx, one_smul]
          rw [h3, (hθ1 p hp _ (mem_image_of_mem _ hx)).eq_of_nhds,
            (extChartAt (powModel n k) p).left_inv (hψs p hp hx)]
          simp
        · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [funext hdec]
  let _ := supportTopology (E := E) K
  refine continuous_finsetSum _ fun p hp => continuous_finsetSum _ fun α _ =>
    continuous_iff_continuousAt.2 fun s₀ => ?_
  refine tendsto_smoothDual_chart (isSmoothDual_localDual hF' hFc (hψ p hp).1 (he p) α)
    (contMDiff_pow_iff_contDiff.1 (hθ p hp)) (hθc p hp) p (hθs p hp)
    (f := fun (s : {s : TestSection E k // tsupport (toKernel s) ⊆ K}) x => toKernel s.1 x α)
    (fun s => hcomp s.1 α) (hcomp s₀.1 α) ?_
  let _ := smoothFormTopology (powModel n k) (Fin k → M) ℝ 0
  let _ := smoothTopology E k
  have h1 : Continuous fun s : TestSection E k =>
      functionForm (powModel n k) fun x => toKernel s x α :=
    continuous_iInf_dom (i := α) continuous_induced_dom
  exact (h1.comp continuous_induced_dom).tendsto s₀

/-- **The functionals on fields are the distributions.**  Restriction to the smooth sections of
`E^{⊠ k}` over `M^k` with compact support is a bijection from the functionals of polynomial degree
`k` onto the continuous linear forms. -/
theorem exists_equiv_testSection_dual (E : FieldBundle n M) (k : ℕ) :
    ∃ e : {F : Functional E k // IsDistribution F} ≃ (TestSection E k →L[ℝ] ℝ),
      ∀ F s, e F s = F.1 (toKernel s) := by
  let T (F : {F : Functional E k // IsDistribution F}) : TestSection E k →ₗ[ℝ] ℝ :=
    { toFun s := F.1 (toKernel s)
      map_add' s t := by
        rw [map_add, F.2.isTestFunctional.map_add _ _ s.isTestKernel t.isTestKernel]
      map_smul' c s := by
        rw [map_smul, F.2.isTestFunctional.map_smul c _ s.isTestKernel, RingHom.id_apply,
          smul_eq_mul] }
  refine ⟨Equiv.ofBijective (fun F => ⟨T F, continuous_iff.2 fun K hK =>
    F.2.continuous_toKernel hK⟩) ⟨fun F G h => ?_, fun T₀ => ?_⟩, fun F s => rfl⟩
  · refine Subtype.ext (F.2.ext_of_testKernel G.2 fun t ht => ?_)
    rw [← F.2.isTestFunctional.apply_projectKernel t ht,
      ← G.2.isTestFunctional.apply_projectKernel t ht]
    exact DFunLike.congr_fun h ht.toTestSection
  · have hT := isTestFunctional_formOfDual (T := T₀.toLinearMap) T₀.continuous
    refine ⟨⟨_, hT.extendTest_spec.1⟩, ContinuousLinearMap.ext fun s => ?_⟩
    refine (hT.extendTest_apply_testKernel s.isTestKernel).trans
      ((formOfDual_apply s.isTestKernel).trans ?_)
    exact congrArg T₀ (toKernel_injective s.projectKernel_toKernel)

end BVTheory
