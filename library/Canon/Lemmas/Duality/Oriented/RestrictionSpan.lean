/-
The real relative classes of a compact space embedded in a manifold.
-/
import Canon.Lemmas.Duality.Oriented.RelativeInertia

/-!
# Real relative classes as combinations of restrictions

A compact space `X` is embedded by `j` in a space `V` with the complement of the closed subset `S`
open in `V`, and `S` has a neighbourhood deforming onto it.  If the homology of the pair is finitely
generated, every real class relative to `S` is a real combination of restrictions of rational
cocycles of `V` with compact support off the image of `S`.

## Main results

* `AlgebraicTopology.span_range_realRestriction`: the restrictions span.
-/

open Set Module

noncomputable section

namespace AlgebraicTopology

/-- **The real relative classes are combinations of restrictions** of rational cocycles with compact
support off the image of the subset. -/
theorem span_range_realRestriction {X V : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace V] [T2Space V] {S N : Set X} {m : ℕ}
    {G : Submodule ℤ (singularChain X (m + 1))} (hfg : G.FG)
    (hgen : relativeCycles X S (m + 1) ≤
      G ⊔ singularChainsIn X S (m + 1) ⊔ LinearMap.range (singularChainBoundary X (m + 1 + 1)))
    (hS : IsClosed S) (hN : IsOpen N) (hSN : S ⊆ N) (H : C(unitInterval × N, N))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (h1S : ∀ x : N, (x : X) ∈ S → H (1, x) = x) (j : C(X, V)) (hj : Function.Injective j)
    (hjo : IsOpen (j '' Sᶜ)) :
    Submodule.span ℝ (range (realRestriction (S := S) (q := m + 1) j hj)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨M, r, ψ, hψ, hφ⟩ := exists_sum_rat_sub_mem_relativeCoboundaries hfg hgen φ.2
  choose Ψ hΨ ζ hζS hζ using fun i =>
    exists_compactSupportCocycle_extending hN hS hSN H h0 h1 h1S j hj hjo (hψ i).1 (hψ i).2
  let c : Fin M → relativeCocycles ℝ X ℝ S (m + 1) := fun i =>
    ⟨_, realCochain_map_mem_relativeCocycles j hj (hΨ i)⟩
  have hdiff : ∀ i, (c i).1 - realCochain (ψ i) ∈ relativeCoboundaries ℝ X ℝ S (m + 1) :=
    fun i => by
      refine ⟨realCochain (ζ i), mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
      · simp [realCochain, hζS i σ hσ]
      · rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ, hζ i]
        funext σ
        simp [c, realCochain]
  have h : Submodule.Quotient.mk φ =
      ((relativeCoboundaries ℝ X ℝ S (m + 1)).submoduleOf
        (relativeCocycles ℝ X ℝ S (m + 1))).mkQ (∑ i, r i • c i) := by
    refine (Submodule.Quotient.eq _).2 ?_
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      Submodule.coe_sum]
    have h2 := Submodule.sub_mem _ hφ
      (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (r i) (hdiff i))
    simp only [smul_sub, Finset.sum_sub_distrib, sub_sub, add_sub_cancel, SetLike.val_smul] at h2 ⊢
    exact h2
  rw [h, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨Ψ i, hΨ i⟩, rfl⟩)

end AlgebraicTopology
