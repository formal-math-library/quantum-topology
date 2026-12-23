/-
Lemmas only: families of perturbations with new labels where a function of maps is positive.
-/
import Canon.Lemmas.BareCurves.Labels.Family
import Canon.Lemmas.BareCurves.MapTopology

/-!
# New labels for a family of perturbations

A family of perturbations that is given by labels where a function `ρ` of maps is positive may get
new labels there, if they give the same structures where `ρ` is small.

## Main definitions

* `BareCurves.Family.copies`: a family with each branch repeated.
* `BareCurves.Family.withLabels`: a family with new labels.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [TopologicalSpace T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X}

/-- The family with **each branch repeated** `m` times. -/
def Family.copies (Λ : Family σ J J₀ L) {m : ℕ} (hm : 0 < m) : Family σ J J₀ L where
  number := Λ.number * m
  number_pos := Nat.mul_pos Λ.number_pos hm
  branch t u k := Λ.branch t u (finProdFinEquiv.symm k).1
  comp_self t u k := Λ.comp_self t u _
  contMDiff t u k := Λ.contMDiff t u _
  exists_support := by
    obtain ⟨K, hK, hKL, h⟩ := Λ.exists_support
    exact ⟨K, hK, hKL, fun t u k => h t u _⟩
  continuity t u P O hO hPO K hK ε hε := by
    filter_upwards [Λ.continuity t u P O hO hPO K hK ε hε] with q ⟨π, hπ⟩
    refine ⟨finProdFinEquiv.permCongr (π.prodCongr (.refl _)), fun k p hp x hx => ?_⟩
    simpa [Equiv.permCongr_apply] using hπ (finProdFinEquiv.symm k).1 p hp x hx

variable [FiniteDimensional ℝ E] [T2Space X] {N : ℕ} {R : Fin N → EndoField E X}

/-- **New labels** `D` where `ρ` is positive.  Nothing changes where `ρ` is less than `1`. -/
def Family.withLabels (Λ : Family σ J J₀ L) (D : Labels σ J L Λ.number (Fin N → ℝ))
    (hR : IsTemplate L R) (hσ : ∀ t, (σ t).IsTamed (J t)) (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hJ₀ : ∀ t, IsAlmostComplexStructure (J₀ t))
    (hJ₀' : ∀ t, ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (J₀ s x) (J₀ t x))
    (hD : ∀ t u k p x, IsUnit (1 + ∑ j, D.label t u k p j • structureAt (R j) x : E →L[ℝ] E))
    {ρ : T → BareMap L → ℝ} (hρ : IsMapContinuous σ J L ρ)
    (h : ∀ t u, 0 < ρ t u → ρ t u < 1 → ∀ k p,
      movedField R (J₀ t) (D.label t u k p) = Λ.branch t u k p) : Family σ J J₀ L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch t u k p := open Classical in
    if 0 < ρ t u then movedField R (J₀ t) (D.label t u k p) else Λ.branch t u k p
  comp_self t u k p x := by
    split_ifs
    · exact (D.family Λ.number_pos hR hσ hJ hJ₀ hJ₀' hD).comp_self t u k p x
    · exact Λ.comp_self t u k p x
  contMDiff t u k := by
    split_ifs
    · exact (D.family Λ.number_pos hR hσ hJ hJ₀ hJ₀' hD).contMDiff t u k
    · exact Λ.contMDiff t u k
  exists_support := by
    obtain ⟨K, hK, hKL, h1⟩ := Λ.exists_support
    obtain ⟨K', hK', hKL', h2⟩ := (D.family Λ.number_pos hR hσ hJ hJ₀ hJ₀' hD).exists_support
    refine ⟨K ∪ K', hK.union hK', disjoint_union_left.2 ⟨hKL, hKL'⟩, fun t u k p x hx => ?_⟩
    rw [mem_union, not_or] at hx
    split_ifs
    · exact h2 t u k p x hx.2
    · exact h1 t u k p x hx.1
  continuity t u P O hO hPO K hK ε hε := by
    by_cases h0 : 0 < ρ t u
    · filter_upwards [(D.family Λ.number_pos hR hσ hJ hJ₀ hJ₀' hD).continuity t u P O hO hPO K hK ε
        hε, (hρ t u P).eventually (lt_mem_nhds h0)] with q ⟨π, hπ⟩ hq
      refine ⟨π, fun k p hp x hx => ?_⟩
      rw [if_pos hq, if_pos h0]
      exact hπ k p hp x hx
    · filter_upwards [Λ.continuity t u P O hO hPO K hK ε hε,
        (hρ t u P).eventually (gt_mem_nhds ((not_lt.1 h0).trans_lt one_pos))] with q ⟨π, hπ⟩ hq
      refine ⟨π, fun k p hp x hx => ?_⟩
      rw [if_neg h0]
      split_ifs with h1
      · rw [h _ _ h1 hq]
        exact hπ k p hp x hx
      · exact hπ k p hp x hx

end BareCurves
