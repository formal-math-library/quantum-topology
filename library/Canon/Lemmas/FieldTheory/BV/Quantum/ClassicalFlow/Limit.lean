/-
Limits of interactions.
-/
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Differential
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cutoff
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Glue
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.OrderZero

/-!
# Limits of interactions

Interactions whose supports are confined alike and whose parts of order zero in `ħ` converge on test
kernels have as limit an interaction of order zero.

## Main results

* `BVTheory.exists_isInteraction_tendsto`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M}

/-- **The limit of interactions** whose supports are confined alike and whose order zero parts
converge. -/
theorem exists_isInteraction_tendsto {A : ℕ → Series E} (hA : ∀ i, IsInteraction (A i))
    (hconf : ∀ l {K : Set M}, IsCompact K →
      ∃ L, IsCompact L ∧ ∀ i, IsConfinedOver (distSupport (A i 0 l)) K L)
    (hlim : ∀ l (v : Kernel E l), IsTestKernel v → ∃ a, Tendsto (fun i => A i 0 l v) atTop (𝓝 a)) :
    ∃ X : Jet E, IsInteraction (Pi.single 0 X : Series E) ∧
      ∀ l v, IsTestKernel v → Tendsto (fun i => A i 0 l v) atTop (𝓝 (X l v)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let H : Jet E := fun l v => limUnder atTop fun i => A i 0 l v
  have hH : ∀ l v, IsTestKernel v → Tendsto (fun i => A i 0 l v) atTop (𝓝 (H l v)) :=
    fun l v hv => tendsto_nhds_limUnder (hlim l v hv)
  have hHt : ∀ l, IsTestFunctional (H l) := fun l =>
    isTestFunctional_of_forall_isCompact fun C hC => by
      let K : Set M := ⋃ i, (fun y : Fin l → M => y i) '' C
      obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff (n := n)
        (isCompact_iUnion fun i => hC.image (continuous_apply i) : IsCompact K)
      obtain ⟨F, hF, -, hlimF⟩ := exists_isDistribution_of_tendsto
        (G := fun i => cutJet ψ (A i 0) l) (K := univ.pi fun _ => tsupport ψ)
        (fun i => (((hA i).isDistribution 0 l).cutoff_spec (contMDiff_powerCutoff hψ l)
          (isCompact_tsupport_powerCutoff hψc l)).1) (isCompact_univ_pi fun _ => hψc)
        (fun i => distSupport_cutJet_subset ((hA i).isDistribution 0) hψ hψc l) fun s hs =>
          ⟨_, by
            simp only [cutJet, mulFunctional_apply hs]
            exact hH l _ (hs.isTestKernel_mul_fun (contMDiff_powerCutoff hψ l)
              (isCompact_tsupport_powerCutoff hψc l))⟩
      refine ⟨F, hF.isTestFunctional, fun s hs hsC => tendsto_nhds_unique (hH l s hs) ?_⟩
      refine (hlimF s hs.1).congr fun i => ?_
      rw [cutJet, mulFunctional_apply hs.1]
      exact ((hA i).isDistribution 0 l).apply_mul_fun_of_isAdmissible (hs.isAdmissible _)
        (contMDiff_powerCutoff hψ l) fun y hy => powerCutoff_eventuallyEq_one fun j =>
          hψ1 _ (mem_iUnion.2 ⟨j, y, hsC hy.1, rfl⟩)
  let X : Jet E := fun l => extendTest (H l)
  have hX : ∀ l v, IsTestKernel v → Tendsto (fun i => A i 0 l v) atTop (𝓝 (X l v)) :=
    fun l v hv => by
      rw [show X l v = H l v from (hHt l).extendTest_apply_testKernel hv]
      exact hH l v hv
  have hXd : ∀ l, IsDistribution (X l) := fun l => (hHt l).extendTest_spec.1
  refine ⟨X, isInteraction_single hXd (fun l π s hs => ?_) (fun l s hs h0 => ?_)
    (fun l => hasProperSupport_of_isConfinedOver fun C hC => ?_) fun l hl => ?_, hX⟩
  · have hs' : IsTestKernel (reindex π s) :=
      ⟨hs.1.reindex π, (hs.2.image (f := fun y : Fin l → M => y ∘ (π⁻¹ : Equiv.Perm _))
        (continuous_pi fun i => continuous_apply _)).of_isClosed_subset (isClosed_tsupport _)
          fun x hx => ⟨x ∘ π, tsupport_reindex_subset π s hx, funext fun i => by simp⟩⟩
    exact tendsto_nhds_unique (hX l _ hs') ((hX l s hs).congr fun i =>
      ((hA i).isSymmetric 0 l π s hs).symm)
  · exact tendsto_nhds_unique (hX l s hs) (tendsto_const_nhds.congr fun i =>
      ((hA i).isOfDegree 0 l s hs h0).symm)
  · obtain ⟨C₁, hC₁, hCC₁⟩ := exists_compact_superset hC
    obtain ⟨L, hL, hLc⟩ := hconf l hC₁
    refine ⟨L, hL, fun x hx p hp j => ?_⟩
    by_contra hj
    refine notMem_distSupport (W := (fun z : Fin l → M => z p) ⁻¹' interior C₁ ∩
        (fun z : Fin l → M => z j) ⁻¹' Lᶜ)
      ((isOpen_interior.preimage (continuous_apply p)).inter
        (hL.isClosed.isOpen_compl.preimage (continuous_apply j)))
      ⟨hCC₁ hp, hj⟩ (fun w hw hws => ?_) hx
    refine tendsto_nhds_unique (hX l w hw) (tendsto_const_nhds.congr fun i => ?_)
    exact (((hA i).isDistribution 0 l).apply_eq_zero_of_disjoint (disjoint_left.2
      fun z hz hzF => (hws hz).2 (hLc i z hzF p (interior_subset (hws hz).1) j))).symm
  · have h0 : H l = 0 := funext fun v => by
      simp only [H, (hA _).apply_of_lt l hl]
      exact tendsto_const_nhds.limUnder_eq
    exact funext fun v => by simp [X, h0, extendTest]

end BVTheory
