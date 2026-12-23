/-
Morse approximation under an open condition on points and values.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence

/-!
# Morse functions near a given one, with constrained values

The perturbations that make a smooth function Morse are small, so any open condition on pairs of a
point and a value survives them.  With the condition that the value has a given sign this gives
Morse functions with the same two sides of a regular level.

## Main results

* `Canon.exists_isMorseFunction_eq_near_of_isOpen`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {g : M → ℝ} {C : Set M} {O : Set (M × ℝ)}

/-- A smooth function that is Morse near a closed set containing the boundary and whose graph over
the complement lies in an open set can be changed off the closed set to a Morse function with the
graph still in the open set. -/
theorem exists_isMorseFunction_eq_near_of_isOpen (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hC : IsClosed C)
    (hCb : I.boundary M ⊆ C)
    (hb : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, IsCriticalPoint I g y → IsNondegenerateCriticalPoint I g y)
    (hO : IsOpen O) (hgO : ∀ x ∉ C, (x, g x) ∈ O) :
    ∃ f : M → ℝ, IsMorseFunction I f ∧ (∀ x ∉ C, (x, f x) ∈ O) ∧ ∀ x ∈ C, f =ᶠ[𝓝 x] g := by
  classical
  set R : Set M :=
    {x | ∀ᶠ y in 𝓝 x, IsCriticalPoint I g y → IsNondegenerateCriticalPoint I g y}
  have hR : IsOpen R := isOpen_setOfPred_eventually_nhds
  have hRI : ∀ x ∉ R, x ∈ I.interior M := fun x hx => by
    rw [← I.compl_boundary]
    exact fun h => hx (hb x (hCb h))
  -- finitely many places where linear forms are added
  choose! K L hK hL hxK hKL hLI hpert using fun x (hx : x ∉ R) =>
    exists_local_morse_perturbation (hRI x hx) (hC.isOpen_compl.mem_nhds fun h => hx (hb x h))
  obtain ⟨t, ht, htR⟩ := hR.isClosed_compl.isCompact.elim_nhds_subcover (fun x => interior (K x))
    fun x hx => interior_mem_nhds.2 (hxK x hx)
  set T : Set M := ⋃ x ∈ t, L x
  have hT : IsCompact T := t.finite_toSet.isCompact_biUnion fun x hx => hL x (ht x hx)
  have hTI : T ⊆ I.interior M := iUnion₂_subset fun x hx =>
    (hLI x (ht x hx)).trans inter_subset_right
  have hTC : ∀ y ∈ T, y ∉ C := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    exact (hLI x (ht x hx) hyx).1
  set D₀ : Set M := T \ ⋃ x ∈ t, interior (K x)
  suffices ∀ s ⊆ t, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y ∉ T, f y = g y) ∧
      (∀ y ∈ T, (y, f y) ∈ O) ∧ ∀ y ∈ D₀ ∪ ⋃ x ∈ s, K x,
        IsCriticalPoint I f y → IsNondegenerateCriticalPoint I f y by
    obtain ⟨f, hf, hout, hval, hmorse⟩ := this t subset_rfl
    have hfar : ∀ y ∉ T, f =ᶠ[𝓝 y] g := fun y hy =>
      eventually_of_mem (hT.isClosed.isOpen_compl.mem_nhds hy) hout
    refine ⟨f, ⟨hf, fun y hcrit => ?_⟩, fun y hy => ?_, fun y hy => hfar y fun h => hTC y h hy⟩
    · by_cases hy : y ∈ T
      · by_cases hy' : y ∈ ⋃ x ∈ t, interior (K x)
        · exact hmorse y (Or.inr (iUnion₂_mono (fun x _ => interior_subset) hy')) hcrit
        · exact hmorse y (Or.inl ⟨hy, hy'⟩) hcrit
      · have hyR : y ∈ R := by_contra fun h => by
          obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htR h)
          exact hy (mem_biUnion hx (hKL x (ht x hx) (interior_subset hyx)))
        obtain ⟨h₁, h₂, -, h₄⟩ := hyR.self_of_nhds
          ⟨hg.mdifferentiableAt (by simp), by rw [← (hfar y hy).mfderiv_eq]; exact hcrit.2⟩
        refine ⟨h₁, h₂.congr_of_eventuallyEq (hfar y hy), hcrit, fun u hu => h₄ u fun v => ?_⟩
        have hev : f ∘ (extChartAt I y).symm =ᶠ[𝓝 (extChartAt I y y)]
            g ∘ (extChartAt I y).symm := by
          refine (hfar y hy).comp_tendsto ?_
          have := (continuousAt_extChartAt_symm (I := I) y).tendsto
          rwa [extChartAt_to_inv] at this
        rw [← hu v, chartHessian, chartHessian, hev.fderiv.fderiv_eq]
    · by_cases hy' : y ∈ T
      exacts [hval y hy', hout y hy' ▸ hgO y hy]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine fun _ => ⟨g, hg, fun _ _ => rfl, fun y hy => hgO y (hTC y hy), fun y hy hcrit => ?_⟩
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hy
    exact (by_contra fun h => hy.2 (htR h) : y ∈ R).self_of_nhds hcrit
  | insert a s ha ih =>
    intro hst
    obtain ⟨f, hf, hout, hval, hmorse⟩ := ih ((Finset.subset_insert a s).trans hst)
    have hmem : ∀ x ∈ s, x ∈ t := fun x hx => hst (Finset.mem_insert_of_mem hx)
    have hat : a ∈ t := hst (Finset.mem_insert_self a s)
    obtain ⟨F, hF, hF0, hFL, hfreq⟩ := hpert a (ht a hat) f hf
    set D : Set M := D₀ ∪ ⋃ x ∈ s, K x
    have hD : IsCompact D := (hT.diff (isOpen_biUnion fun _ _ => isOpen_interior)).union
      (s.finite_toSet.isCompact_biUnion fun x hx => hK x (ht x (hmem x hx)))
    have hDT : D ⊆ T := union_subset sdiff_subset (iUnion₂_subset fun x hx =>
      (hKL x (ht x (hmem x hx))).trans (subset_biUnion_of_mem (u := L) (hmem x hx)))
    -- both conditions are open in the linear form
    have hmorse' : ∀ᶠ q in 𝓝 (0 : E →L[ℝ] ℝ), ∀ y ∈ D,
        IsCriticalPoint I (F q) y → IsNondegenerateCriticalPoint I (F q) y :=
      hD.eventually_forall_of_forall_eventually fun y hy =>
        eventually_isNondegenerateOrRegular hF (hTI (hDT hy)) (hF0.symm ▸ hmorse y hy)
    have hval' : ∀ᶠ q in 𝓝 (0 : E →L[ℝ] ℝ), ∀ y ∈ T, (y, F q y) ∈ O :=
      hT.eventually_forall_of_forall_eventually fun y hy =>
        (continuous_snd.prodMk hF.continuous).continuousAt.eventually
          (hO.mem_nhds (show (y, F 0 y) ∈ O from hF0.symm ▸ hval y hy))
    obtain ⟨ℓ, hℓa, hℓD, hℓv⟩ := (hfreq.and_eventually (hmorse'.and hval')).exists
    refine ⟨F ℓ, contMDiff_member hF ℓ, fun y hy => ?_, hℓv, fun y hy => ?_⟩
    · rw [hFL ℓ y fun h => hy (mem_biUnion hat h), hout y hy]
    · simp only [Finset.set_biUnion_insert] at hy
      rcases hy with hy | hy | hy
      exacts [hℓD y (Or.inl hy), hℓa y hy, hℓD y (Or.inr hy)]

end Canon
