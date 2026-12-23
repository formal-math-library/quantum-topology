/-
Regularity for a generic parameter, when it can be reached near a dense set of parameters.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular

/-!
# Regular parameters are generic if they are near a dense set

In `FloerAnalysis.TR.exists_isGδ_dense_regular` finitely many directions of perturbation make the
singular parameters null at every parameter.  It is enough that they do so at the parameters of a
dense set, for a continuous family over an open subset of a Banach space.

## Main results

* `FloerAnalysis.GenericCurves.eventually_forall_regular_of_dense`: for all parameters outside a
  set of first category every solution in every piece is regular.
-/

open Filter FloerAnalysis.TR Set Topology

namespace FloerAnalysis.GenericCurves

/-- If near the parameters of a dense set finitely many directions make the singular parameters
null, then for a generic parameter all solutions are regular. -/
theorem eventually_forall_regular_of_dense {P 𝒥 M ι : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] [TopologicalSpace 𝒥] [TopologicalSpace M]
    [SecondCountableTopology M] [RegularSpace M] [T0Space M] {U Q : Set P} (hU : IsOpen U)
    (hQ : Dense Q) {G : P → 𝒥} (hG : ContinuousOn G U) {pieces : ℕ → 𝒥 → Set M}
    {Reg : 𝒥 → M → Prop} (hcpt : ∀ k, IsSeqCompactFamily (pieces k))
    (hreg : ∀ k, IsRegularityOpen (pieces k) Reg) (e : ι → P)
    (hpert : ∀ k, ∀ c ∈ Q ∩ U, ∀ u ∈ pieces k (G c), ∃ Ys : Finset ι, ∃ N ∈ 𝓝 u,
      ∀ {m : ℕ} (y : Fin m → ι), ↑Ys ⊆ range y → ∀ v ∈ pieces k (G c) ∩ N,
        IsNullSingularAt (pieces k) Reg
          (fun t : EuclideanSpace ℝ (Fin m) => G (c + ∑ i, t i • e (y i))) v) :
    ∀ᶠ c in residual P, c ∈ U → ∀ k, ∀ u ∈ pieces k (G c), Reg (G c) u := by
  let good : ℕ → Set U := fun k => {c | ∀ u ∈ pieces k (G c), Reg (G c) u}
  have hgood : ∀ k, IsOpen (Subtype.val '' good k) := fun k => by
    refine hU.isOpenMap_subtype_val _ (isOpen_setOf_forall_regular
      (piece := fun c : U => pieces k (G c)) (Reg := fun c : U => Reg (G c)) ?_ ?_)
    · exact fun J J₀ hJ => hcpt k _ _ ((hG.domRestrict.tendsto J₀).comp hJ)
    · exact fun J J₀ hJ => hreg k _ _ ((hG.domRestrict.tendsto J₀).comp hJ)
  have hdense : ∀ k, closure U ⊆ closure (Subtype.val '' good k) := fun k => by
    refine closure_minimal ((hQ.open_subset_closure_inter hU).trans
      (closure_minimal (fun c hc => ?_) isClosed_closure)) isClosed_closure
    have hline : ∀ {m : ℕ} (y : Fin m → ι), Tendsto
        (fun t : EuclideanSpace ℝ (Fin m) => c + ∑ i, t i • e (y i)) (𝓝 0) (𝓝 c) := fun y => by
      refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨m, y, hy⟩ := exists_frequently_forall_regular (hcpt k)
      (fun y t => G (c + ∑ i, t i • e (y i))) (fun y => by simp)
      (fun y => by
        simpa [ContinuousAt, Function.comp_def] using
          (hG.continuousAt (hU.mem_nhds hc.1)).tendsto.comp (hline y))
      (hpert k c ⟨hc.2, hc.1⟩)
    refine mem_closure_iff_frequently.2 ((hline y).frequently
      ((hy.and_eventually ((hline y).eventually (hU.mem_nhds hc.1))).mono fun t ht => ?_))
    exact ⟨⟨_, ht.2⟩, ht.1, rfl⟩
  have hres : ∀ k, Subtype.val '' good k ∪ (closure U)ᶜ ∈ residual P := fun k =>
    residual_of_dense_open ((hgood k).union isClosed_closure.isOpen_compl) fun c => by
      by_cases hc : c ∈ closure U
      · exact closure_mono subset_union_left (hdense k hc)
      · exact subset_closure (Or.inr hc)
  filter_upwards [eventually_countable_forall.2 hres] with c hc hcU k
  obtain ⟨c', hc', rfl⟩ := (hc k).resolve_right (not_not.2 (subset_closure hcU))
  exact hc'

end FloerAnalysis.GenericCurves
