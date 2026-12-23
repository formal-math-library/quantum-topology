/-
Chains traced by the zeros of finitely many regular vector fields.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Carried
import Canon.Lemmas.EulerStructure.Correspondence.Generic
import Canon.Lemmas.Manifold.ModelTopology

/-!
# The trace of the zeros

Finitely many regular vector fields on a compact manifold, equal off a compact part of the interior,
are made equal by replacing them by constant vectors in one small chart after another.  The zeros
move inside the charts, and their traces are chains which join the zeros of each field, counted with
their indices, to those of the common field in the end.  Two fields which agree off a closed set
have chains which differ by a chain carried by a given neighbourhood of this set.

## Main definitions

* `VectorFieldTrace.zeroChain`: the zeros with their indices.

## Main results

* `VectorFieldTrace.exists_trace_on`: the chains.
-/

universe u

open Set Filter Bundle AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
/-- The zeros of the vector field `w`, counted with their indices, as a singular chain. -/
def zeroChain (w : ∀ x : M, TangentSpace I x) : (intChains M).X 0 :=
  ∑ᶠ x, index I w x • pointChain x

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **The trace of the zeros over a compact part of the interior.**  Finitely many regular fields
are made equal on the set `s`. -/
theorem exists_trace_on {ι : Type*} [Finite ι] {K O : ι → Set M} (hK : ∀ i, IsClosed (K i))
    (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i) {s : Set M} (hs : IsCompact s)
    (hsi : s ⊆ I.interior M) (S : Set (∀ x : M, TangentSpace I x)) (hS : S.Finite)
    (hreg : ∀ w ∈ S, IsRegular I w) :
    ∃ (Φ : (∀ x : M, TangentSpace I x) → ∀ x : M, TangentSpace I x)
      (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1),
      (∀ w ∈ S, IsRegular I (Φ w)) ∧
      (∀ w ∈ S, ((intChains M).d 1 0).hom (c w) = zeroChain I (Φ w) - zeroChain I w) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ∀ x, w x = w' x → Φ w x = Φ w' x) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ∀ x ∈ s, Φ w x = Φ w' x) ∧
      ∀ i, ∀ w ∈ S, ∀ w' ∈ S, (∀ x ∉ K i, w x = w' x) → c w - c w' ∈ carriedChains (O i) 1 := by
  revert S
  refine hs.induction_on (p := fun s => ∀ S : Set (∀ x : M, TangentSpace I x), S.Finite →
    (∀ w ∈ S, IsRegular I w) →
    ∃ (Φ : (∀ x : M, TangentSpace I x) → ∀ x : M, TangentSpace I x)
      (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1),
      (∀ w ∈ S, IsRegular I (Φ w)) ∧
      (∀ w ∈ S, ((intChains M).d 1 0).hom (c w) = zeroChain I (Φ w) - zeroChain I w) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ∀ x, w x = w' x → Φ w x = Φ w' x) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ∀ x ∈ s, Φ w x = Φ w' x) ∧
      ∀ i, ∀ w ∈ S, ∀ w' ∈ S, (∀ x ∉ K i, w x = w' x) → c w - c w' ∈ carriedChains (O i) 1)
    ?_ ?_ ?_ ?_
  · intro S _ hreg
    exact ⟨id, 0, hreg, by simp, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h.elim, by simp⟩
  · intro s t hst ht S hS hreg
    obtain ⟨Φ, c, h1, h2, h3, h4, h5⟩ := ht S hS hreg
    exact ⟨Φ, c, h1, h2, h3, fun w hw w' hw' x hx => h4 w hw w' hw' x (hst hx), h5⟩
  · intro s t hs ht S hS hreg
    obtain ⟨Φ, c, h1, h2, h3, h4, h5⟩ := hs S hS hreg
    obtain ⟨Φ', c', h1', h2', h3', h4', h5'⟩ := ht (Φ '' S) (hS.image Φ) (by
      rintro _ ⟨w, hw, rfl⟩
      exact h1 w hw)
    refine ⟨Φ' ∘ Φ, fun w => c w + c' (Φ w), fun w hw => h1' _ ⟨w, hw, rfl⟩, fun w hw => ?_,
      fun w hw w' hw' x hx => h3' _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ x (h3 w hw w' hw' x hx),
      fun w hw w' hw' x hx => ?_, fun i w hw w' hw' h => ?_⟩
    · rw [map_add, h2 w hw, h2' _ ⟨w, hw, rfl⟩]
      simp only [Function.comp_apply]
      abel
    · rcases hx with hx | hx
      · exact h3' _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ x (h4 w hw w' hw' x hx)
      · exact h4' _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ x hx
    · rw [add_sub_add_comm]
      exact add_mem (h5 i w hw w' hw' h) (h5' i _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ fun x hx =>
        h3 w hw w' hw' x (h x hx))
  · intro x₀ hx₀
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
    classical
    -- a small path-connected neighbourhood
    let W : ι → Set M := fun i => if x₀ ∈ K i then O i else (K i)ᶜ
    have hW : ∀ i, W i ∈ 𝓝 x₀ := fun i => by
      by_cases h : x₀ ∈ K i
      · simpa only [W, if_pos h] using (hO i).mem_nhds (hKO i h)
      · simpa only [W, if_neg h] using (hK i).isOpen_compl.mem_nhds h
    have hWx : (⋂ i, W i) ∩ ((extChartAt I x₀).source ∩ I.interior M) ∈ 𝓝 x₀ :=
      inter_mem (iInter_mem.2 hW) (inter_mem (extChartAt_source_mem_nhds x₀)
        ((I.isOpen_interior (n := 1) one_ne_zero).mem_nhds (hsi hx₀)))
    obtain ⟨V, ⟨hV, hVc⟩, hVW⟩ := (path_connected_basis x₀).mem_iff.1 hWx
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 hV
    obtain ⟨F, hF⟩ := exists_chain_of_finsum_eq_zero hVc
    refine ⟨{x | f x = 1}, nhdsWithin_le_nhds f.eventuallyEq_one, fun S hS hreg => ?_⟩
    obtain ⟨v, hv⟩ := exists_isRegular_replace hS hreg f.contMDiff (fun x => f.nonneg)
      f.tsupport_subset_extChartAt_source fun x hx => (hVW (hf hx)).2.2
    let r : (∀ x : M, TangentSpace I x) → ∀ x : M, TangentSpace I x := replace I x₀ f v
    let d : (∀ x : M, TangentSpace I x) → M → ℤ := fun w x => index I (r w) x - index I w x
    have hfin : ∀ w : ∀ x : M, TangentSpace I x, IsRegular I w →
        (Function.support (index I w)).Finite := fun w hw =>
      hw.finite_zeros.subset fun x hx => by_contra fun h0 => hx (index_eq_zero h0)
    have hoff : ∀ w : ∀ x : M, TangentSpace I x, ∀ x ∉ tsupport f, r w x = w x := fun w x hx =>
      replace_of_eq_zero (image_eq_zero_of_notMem_tsupport hx)
    have hdV : ∀ w : ∀ x : M, TangentSpace I x, Function.support (d w) ⊆ V := fun w x hx => hf (by
      by_contra hxf
      refine hx (sub_eq_zero.2 (index_congr ?_))
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxf] with z hz using hoff w z hz)
    have hd : ∀ w ∈ S, F (d w) ∈ carriedChains V 1 ∧
        ((intChains M).d 1 0).hom (F (d w)) = ∑ᶠ x, d w x • pointChain x := fun w hw =>
      hF _ (((hfin _ (hv w hw)).union (hfin w (hreg w hw))).subset
        (Function.support_sub _ _)) (hdV w)
        ((hreg w hw).finsum_index_eq (hv w hw) (isClosed_tsupport f).isCompact
          f.tsupport_subset_extChartAt_source (fun x hx => (hVW (hf hx)).2.2)
          fun x hx => (hoff w x hx).symm)
    refine ⟨r, fun w => F (d w), hv, fun w hw => ?_, fun w _ w' _ x h => ?_,
      fun w _ w' _ x hx => ?_, fun i w hw w' hw' h => ?_⟩
    · rw [(hd w hw).2, zeroChain, zeroChain, ← finsum_sub_distrib]
      · exact finsum_congr fun x => (sub_zsmul _ _ _).trans (sub_eq_add_neg _ _).symm
      · exact (hfin _ (hv w hw)).subset fun x hx h => hx (by
          show index I (r w) x • pointChain x = 0
          rw [show index I (r w) x = 0 from h, zero_zsmul])
      · exact (hfin _ (hreg w hw)).subset fun x hx h => hx (by
          show index I w x • pointChain x = 0
          rw [h, zero_zsmul])
    · simp only [r, replace, h]
    · exact (replace_of_eq_one hx).trans (replace_of_eq_one hx).symm
    · have hVi : V ⊆ W i := fun x hx => mem_iInter.1 (hVW hx).1 i
      by_cases hi : x₀ ∈ K i
      · simp only [W, if_pos hi] at hVi
        exact sub_mem (carriedChains_mono hVi (hd w hw).1) (carriedChains_mono hVi (hd w' hw').1)
      · simp only [W, if_neg hi] at hVi
        have hdd : d w = d w' := by
          funext x
          by_cases hx : x ∈ V
          · have h1 : ∀ᶠ z in 𝓝 x, w z = w' z := by
              filter_upwards [(hK i).isOpen_compl.mem_nhds (hVi hx)] with z hz using h z hz
            have h2 : ∀ᶠ z in 𝓝 x, r w z = r w' z := h1.mono fun z hz => by
              simp only [r, replace, hz]
            exact congrArg₂ (· - ·) (index_congr h2) (index_congr h1)
          · exact (Function.notMem_support.1 fun h => hx (hdV w h)).trans
              (Function.notMem_support.1 fun h => hx (hdV w' h)).symm
        show F (d w) - F (d w') ∈ _
        rw [hdd, sub_self]
        exact zero_mem _

end VectorFieldTrace
