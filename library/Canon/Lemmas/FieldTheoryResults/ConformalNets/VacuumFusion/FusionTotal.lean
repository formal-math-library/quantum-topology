/-
Total families of elementary tensors of a relative tensor product.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# Total families in a relative tensor product

Bounded vectors with total ranges and a total set of the second factor give a total set of
elementary tensors.

## Main results

* `FieldTheoryResults.ConformalNets.dense_span_tmul`: the totality.
-/

open Filter Topology VonNeumannAlgebra VonNeumannAlgebra.StandardForm
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}

/-- **Vectors with total ranges give total elementary tensors.** -/
theorem dense_span_tmul (F : RelativeTensorProduct S X Y) {s : Set (S.boundedVectors X)}
    (hs : Dense (Submodule.span ℂ {x | ∃ ξ ∈ s, ∃ v, (ξ : S.space →L[ℂ] X.space) v = x} :
      Set X.space))
    {t : Set Y.space} (ht : Dense (Submodule.span ℂ t : Set Y.space)) :
    Dense (Submodule.span ℂ (Set.image2 F.tmul s t) : Set F.toBimodule.space) := by
  classical
  let W := (Submodule.span ℂ (Set.image2 F.tmul s t)).topologicalClosure
  have h0 : ∀ ξ ∈ s, ∀ η, F.tmul ξ η ∈ W := fun ξ hξ η => by
    refine ht.induction (P := fun η => F.tmul ξ η ∈ W) (fun x hx => ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (F.creation ξ).continuous) η
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, hξ, x, hx, rfl⟩)
    | zero => rw [show F.tmul ξ 0 = 0 from map_zero (F.tmulₗ ξ)]; exact W.zero_mem
    | add x y _ _ hx hy => rw [F.tmul_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [F.tmul_smul]; exact W.smul_mem c hx
  have h1 : ∀ ξ ∈ Submodule.span ℂ s, ∀ η, F.tmul ξ η ∈ W := fun ξ hξ => by
    induction hξ using Submodule.span_induction with
    | mem x hx => exact h0 x hx
    | zero =>
      exact fun η => by
        rw [show F.tmul 0 η = 0 from LinearMap.map_zero₂ F.tmulₗ η]; exact W.zero_mem
    | add x y _ _ hx hy => exact fun η => by rw [F.add_tmul]; exact W.add_mem (hx η) (hy η)
    | smul c x _ hx => exact fun η => by rw [F.smul_tmul]; exact W.smul_mem c (hx η)
  have hL : Dense (Submodule.span ℂ {x | ∃ ξ ∈ Submodule.span ℂ s, ∃ v,
      (ξ : S.space →L[ℂ] X.space) v = x} : Set X.space) :=
    hs.mono <| Submodule.span_mono <| by
      rintro x ⟨ξ, hξ, v, hv⟩
      exact ⟨ξ, Submodule.subset_span hξ, v, hv⟩
  suffices h : ∀ ζ η, F.tmul ζ η ∈ W by
    intro v
    rw [← Submodule.topologicalClosure_coe]
    refine (Submodule.isClosed_topologicalClosure _).closure_subset_iff.2
      (Submodule.span_le.2 ?_) (F.dense_span v)
    rintro _ ⟨p, rfl⟩
    exact h p.1 p.2
  intro ζ η
  have hex : ∀ i : Finset S.space × ℕ, ∃ (d : S.boundedVectors X),
      F.tmul d η ∈ W ∧ ‖d.1‖ ≤ ‖ζ.1‖ ∧ ∀ v ∈ i.1, ‖d.1 v - ζ.1 v‖ < 1 / (i.2 + 1) := fun i => by
    obtain ⟨n, ξ, θ, hξ, h1', h2⟩ := exists_sum_comp_adjoint_of_dense S X (Submodule.span ℂ s) hL
      (fun v : i.1 => ζ.1 v) (show (0 : ℝ) < 1 / (i.2 + 1) by positivity)
    let d : Fin n → S.boundedVectors X := fun k =>
      ⟨(ξ k).1 ∘L S.rep (innerN (θ k) ζ), by
        rw [rep_innerN, ← ContinuousLinearMap.comp_assoc]
        refine mem_boundedVectors.2 fun y => ?_
        have h := RelativeTensorProduct.sum_comp_adjoint_comp_right (fun _ : Fin 1 => ξ k) (fun _ => θ k) y
        simp only [Finset.univ_unique, Finset.sum_singleton] at h
        rw [ContinuousLinearMap.comp_assoc, mem_boundedVectors.1 ζ.2 y,
          ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc]⟩
    have he : (∑ k, d k : S.boundedVectors X).1 =
        (∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (θ k).1) ∘L ζ.1 := by
      rw [AddSubmonoidClass.coe_finsetSum, ContinuousLinearMap.finsetSum_comp]
      exact Finset.sum_congr rfl fun k _ => by
        rw [ContinuousLinearMap.comp_assoc, ← rep_innerN]
    refine ⟨∑ k, d k, ?_, ?_, fun v hv => ?_⟩
    · rw [show F.tmul (∑ k, d k) η = ∑ k, F.tmul (d k) η from LinearMap.map_sum₂ F.tmulₗ _ d η]
      refine W.sum_mem fun k _ => ?_
      rw [F.tmul_balanced (ξ k) (d k) _ η rfl]
      exact h1 _ (hξ k) _
    · rw [he]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) h1')
    · rw [he]
      exact h2 ⟨v, hv⟩
  choose d hdW hdn hdv using hex
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (b := (atTop : Filter (Finset S.space × ℕ))) (f := fun i => F.tmul (d i) η)
    (tendsto_sub_nhds_zero_iff.1 ((F.tendsto_tmul_zero (fun i => d i - ζ) (r := 2 * ‖ζ.1‖)
      (fun i => (norm_sub_le _ _).trans (by linarith [hdn i])) (fun v => ?_) η).congr
        fun i => LinearMap.map_sub₂ F.tmulₗ _ _ _)) (.of_forall hdW)
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  filter_upwards [eventually_ge_atTop (({v} : Finset S.space), m)] with i hi
  rw [dist_zero_right]
  refine (hdv i v (hi.1 (Finset.mem_singleton_self v))).trans (lt_of_le_of_lt ?_ hm)
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast Nat.add_le_add_right hi.2 1

end FieldTheoryResults.ConformalNets
