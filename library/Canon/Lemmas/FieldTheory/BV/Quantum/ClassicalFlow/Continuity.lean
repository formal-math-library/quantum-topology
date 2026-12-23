/-
The classical part of the flow depends continuously on the interaction.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.ProductLimit
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Local

/-!
# Continuity of the classical part of the flow

Cross terms with a fixed kernel are sequentially continuous on interactions whose supports are
confined alike.  So if the order zero parts of interactions converge on test kernels, then so do
those of their flows with a fixed kernel.

## Main results

* `BVTheory.tendsto_jetCross_interaction`: cross terms.
* `BVTheory.tendsto_interactionLine`: the flow.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2}

/-- **Cross terms with a fixed kernel are sequentially continuous** on interactions whose supports
are confined alike. -/
theorem tendsto_jetCross_interaction (hP : IsContractionKernel P) {A B : ℕ → Series E}
    {A₀ B₀ : Series E} (hA : ∀ i, IsInteraction (A i)) (hA₀ : IsInteraction A₀)
    (hB : ∀ i, IsInteraction (B i)) (hB₀ : IsInteraction B₀) {m : ℕ} (hm : 0 < m)
    {w : Kernel E m} (hw : IsTestKernel w) {K L : Set M} (hL : IsCompact L)
    (hwK : tsupport w ⊆ univ.pi fun _ => K)
    (hAL : ∀ l ≤ m + 1, ∀ i, IsConfinedOver (distSupport (A i 0 l)) K L)
    (hA₀L : ∀ l ≤ m + 1, IsConfinedOver (distSupport (A₀ 0 l)) K L)
    (hBL : ∀ l ≤ m + 1, ∀ i, IsConfinedOver (distSupport (B i 0 l)) K L)
    (hB₀L : ∀ l ≤ m + 1, IsConfinedOver (distSupport (B₀ 0 l)) K L)
    (hAlim : ∀ l < m, ∀ v, IsTestKernel v → Tendsto (fun i => A i 0 l v) atTop (𝓝 (A₀ 0 l v)))
    (hBlim : ∀ l < m, ∀ v, IsTestKernel v → Tendsto (fun i => B i 0 l v) atTop (𝓝 (B₀ 0 l v))) :
    Tendsto (fun i => jetCross P (A i 0) (B i 0) m w) atTop (𝓝 (jetCross P (A₀ 0) (B₀ 0) m w)) := by
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff (n := n) hL
  have hχ1 : ∀ l, ∀ x ∈ univ.pi (fun _ : Fin l => L), powerCutoff ψ l =ᶠ[𝓝 x] 1 :=
    fun l x hx => powerCutoff_eventuallyEq_one fun i => hψ1 _ (hx i trivial)
  have hcut : ∀ {A B : Series E}, IsInteraction A → IsInteraction B →
      (∀ l ≤ m + 1, IsConfinedOver (distSupport (A 0 l)) K L) →
      (∀ l ≤ m + 1, IsConfinedOver (distSupport (B 0 l)) K L) →
      jetCross P (cutJet ψ (A 0)) (cutJet ψ (B 0)) m w = jetCross P (A 0) (B 0) m w :=
    fun hA hB hAL hBL => jetCross_mulFunctional_of_confined hP.isSmoothKernel hP.isProper
      (fun l => ⟨hA.isDistribution 0 l, hA.hasProperSupport 0 l⟩)
      (fun l hl => hA.apply_of_lt l (by omega))
      (fun l => ⟨hB.isDistribution 0 l, hB.hasProperSupport 0 l⟩)
      (fun l hl => hB.apply_of_lt l (by omega)) hm hAL hBL (contMDiff_powerCutoff hψ) hχ1
      (contMDiff_powerCutoff hψ) hχ1 hw hwK
  rw [← hcut hA₀ hB₀ hA₀L hB₀L]
  simp only [fun i => (hcut (hA i) (hB i) (hAL · · i) (hBL · · i)).symm]
  simp only [jetCross, Finset.sum_apply, castFunctional]
  refine tendsto_finsetSum _ fun p _ => ?_
  obtain ⟨⟨k, l⟩, hp⟩ := p
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hp
  simp only [castKernel_rfl]
  have hzero : ∀ {A : Series E}, IsInteraction A → ∀ {l}, l < 3 → cutJet ψ (A 0) l = 0 :=
    fun {A} hA {l} hl => funext fun s => by simp [cutJet, mulFunctional, hA.apply_of_lt l hl]
  have hcont : ∀ {A : Series E}, IsInteraction A → ∀ l, IsDistribution (cutJet ψ (A 0) l) ∧
      distSupport (cutJet ψ (A 0) l) ⊆ univ.pi fun _ => tsupport ψ := fun hA l =>
    ⟨((hA.isDistribution 0 l).cutoff_spec (contMDiff_powerCutoff hψ l)
      (isCompact_tsupport_powerCutoff hψc l)).1,
      distSupport_cutJet_subset (hA.isDistribution 0) hψ hψc l⟩
  have hlim : ∀ {F : ℕ → Jet E} {F₀ : Jet E} {r : ℕ}, (∀ v, IsTestKernel v →
      Tendsto (fun i => F i r v) atTop (𝓝 (F₀ r v))) → ∀ s, IsSmoothKernel s →
        Tendsto (fun i => cutJet ψ (F i) r s) atTop (𝓝 (cutJet ψ F₀ r s)) := by
    intro F F₀ r h s hs
    simp only [cutJet, mulFunctional_apply hs]
    exact h _ (hs.isTestKernel_mul_fun (contMDiff_powerCutoff hψ r)
      (isCompact_tsupport_powerCutoff hψc r))
  by_cases hk : 1 + k < 3
  · simp only [hzero (hA _) hk, hzero hA₀ hk, crossContract_zero_left]
    exact tendsto_const_nhds
  by_cases hl : 1 + l < 3
  · simp only [hzero (hB _) hl, hzero hB₀ hl, crossContract_zero_right P (hcont (hA _) _).1,
      crossContract_zero_right P (hcont hA₀ _).1]
    exact tendsto_const_nhds
  simp only [crossContract_apply]
  refine (tendsto_finsetSum _ fun π _ => ?_).const_mul _
  exact tendsto_tensor (fun i => (hcont (hA i) _).1) (hcont hA₀ _).1
    (isCompact_univ_pi fun _ => hψc) (.of_forall fun i => (hcont (hA i) _).2) (hcont hA₀ _).2
    (hlim (hAlim _ (by omega))) (fun i => (hcont (hB i) _).1) (hcont hB₀ _).1
    (isCompact_univ_pi fun _ => hψc) (.of_forall fun i => (hcont (hB i) _).2) (hcont hB₀ _).2
    (hlim (hBlim _ (by omega))) (isSmoothKernel_crossArray hP.isSmoothKernel π hw.1)

/-- **The classical part of the flow is sequentially continuous**: if the order zero parts converge
at the start of the lines of the flow with one kernel, then at every time. -/
theorem tendsto_interactionLine (hP : IsContractionKernel P) {γ : ℕ → ℝ → Series E}
    {γ₀ : ℝ → Series E} (hγ : ∀ i, IsInteractionLine P (γ i)) (hγ₀ : IsInteractionLine P γ₀)
    (hconf : ∀ l {K : Set M}, IsCompact K →
      ∃ L, IsCompact L ∧ ∀ i t, IsConfinedOver (distSupport (γ i t 0 l)) K L)
    (hlim : ∀ l v, IsTestKernel v → Tendsto (fun i => γ i 0 0 l v) atTop (𝓝 (γ₀ 0 0 l v)))
    (t : ℝ) {m : ℕ} {w : Kernel E m} (hw : IsTestKernel w) :
    Tendsto (fun i => γ i t 0 m w) atTop (𝓝 (γ₀ t 0 m w)) := by
  induction m using Nat.strong_induction_on generalizing t with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [((hγ _).isInteraction t).apply_zero, (hγ₀.isInteraction t).apply_zero]
    exact tendsto_const_nhds
  let K : Set M := ⋃ i, (fun y : Fin m → M => y i) '' tsupport w
  have hK : IsCompact K := isCompact_iUnion fun i => hw.2.image (continuous_apply i)
  have hwK : tsupport w ⊆ univ.pi fun _ => K := fun y hy i _ => mem_iUnion.2 ⟨i, y, hy, rfl⟩
  choose L hL hLc using fun l : Fin (m + 2) => hconf l hK
  choose L₀ hL₀ hL₀c using fun l : Fin (m + 2) =>
    exists_isConfinedOver_interactionLine hP (hγ₀.isInteraction 0).hasProperSupport (0, l) hK
  obtain ⟨N, c, hc⟩ := exists_weights_interactionPath (E := E) m
  rw [hc P γ₀ hP hγ₀.isInteraction hγ₀.hasDerivAt hm w hw t]
  simp only [fun i => hc P (γ i) hP (hγ i).isInteraction (hγ i).hasDerivAt hm w hw t]
  refine (hlim m w hw).add (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun r' _ =>
    Tendsto.const_mul _ ?_)
  exact tendsto_jetCross_interaction hP (fun i => (hγ i).isInteraction r) (hγ₀.isInteraction r)
    (fun i => (hγ i).isInteraction r') (hγ₀.isInteraction r') hm hw
    ((isCompact_iUnion hL).union (isCompact_iUnion hL₀)) hwK
    (fun l hl i => (hLc ⟨l, by omega⟩ i r).mono ((subset_iUnion L _).trans subset_union_left))
    (fun l hl => (hL₀c ⟨l, by omega⟩ γ₀ hγ₀ (fun _ => subset_rfl) r).mono
      ((subset_iUnion L₀ _).trans subset_union_right))
    (fun l hl i => (hLc ⟨l, by omega⟩ i r').mono ((subset_iUnion L _).trans subset_union_left))
    (fun l hl => (hL₀c ⟨l, by omega⟩ γ₀ hγ₀ (fun _ => subset_rfl) r').mono
      ((subset_iUnion L₀ _).trans subset_union_right))
    (fun l hl v hv => ih l hl r hv) (fun l hl v hv => ih l hl r' hv)

end BVTheory
