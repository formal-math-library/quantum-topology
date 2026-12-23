/-
Isotopies of circles on a surface extend to isotopies of the surface.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.CircleDiffeotopy
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining

/-!
# Extension of isotopies of circles

An isotopy of disjoint circles on a Riemann surface through circles avoiding a closed set with
relatively compact complement
is the restriction of an isotopy of the surface that fixes this set.

## Main results

* `FloerAnalysis.BP.exists_diffeotopy_of_isSmoothCircleIsotopy`: the extension.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [SigmaCompactSpace S]

/-- **Isotopies of circles extend.**  A smooth isotopy of disjoint circles avoiding a closed set
is carried out by diffeomorphisms of the surface that fix the set, smooth in time with their
inverses and the identity at the time `0`. -/
theorem exists_diffeotopy_of_isSmoothCircleIsotopy {avoid L : Set S} (hA : IsClosed avoid)
    (hAL' : IsCompact L) (hAL : avoidᶜ ⊆ L)
    {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (h : IsSmoothCircleIsotopy avoid γ γ') :
    ∃ D : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => D p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (D p.1).symm p.2) ∧
      (∀ x, D 0 x = x) ∧ (∀ s, ∀ x ∈ avoid, D s x = x) ∧
      range (fun i => D 1 '' range (γ i)) = range (range ∘ γ') := by
  obtain ⟨F, hF, h0, h1, hall⟩ := h
  set G : Fin n → ℝ → Circle → S := fun i t u => F i (smoothTransition t, u) with hGdef
  have hT : ∀ t, smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
  have hsheet : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (sheet (G i)) := fun i =>
    (hF i).comp ((smoothTransition.contDiff.comp contDiff_fst).contMDiff.prodMk
      (contMDiff_circleExp.comp contDiff_snd.contMDiff))
  have hne : ∀ i t θ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ' => sheet (G i) (t, θ')) θ (1 : ℝ) ≠ 0 := by
    intro i t θ
    have hfam := Diag.isCurveFamily_of_isSmoothEmbedding
      (c := fun k u => F k (smoothTransition t, u))
      (fun k => ((hall _ (hT t)).1 k).1) (hall _ (hT t)).2
    show curveVelocity (fun θ' => F i (smoothTransition t, Circle.exp θ')) θ ≠ 0
    rw [RegionIndex.curveVelocity_comp_exp (c := fun u => F i (smoothTransition t, u))
      (hfam.contMDiff i)]
    exact hfam.velocity_ne_zero i _
  have hinj : ∀ t i j u v, G i t u = G j t v → i = j ∧ u = v := by
    intro t i j u v huv
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 ((hall _ (hT t)).2 hij) (mem_range_self u) ⟨v, huv.symm⟩
    exact ⟨rfl, ((hall _ (hT t)).1 i).1.isEmbedding.injective huv⟩
  have hFA : ∀ i t u, G i t u ∉ avoid := fun i t u =>
    Set.disjoint_left.1 ((hall _ (hT t)).1 i).2 (mem_range_self u)
  obtain ⟨D, hD, hD', hid, hfix, hcarry⟩ :=
    exists_diffeotopy_of_movingCircles hA hAL' hAL hsheet hne hinj hFA
  refine ⟨D, hD, hD', hid, hfix, ?_⟩
  rw [← h1]
  have hG0 : ∀ i u, G i 0 u = F i (0, u) := fun i u => by
    simp [hGdef, smoothTransition.zero_of_nonpos le_rfl]
  have himage : ∀ i, D 1 '' range (fun u => F i (0, u)) = range fun u => F i (1, u) := by
    intro i
    rw [← range_comp]
    congr 1
    funext u
    rw [comp_apply, ← hG0, hcarry i 1 u, hGdef]
    simp [smoothTransition.one_of_one_le le_rfl]
  calc range (fun i => D 1 '' range (γ i)) = image (D 1) '' range (range ∘ γ) := by
        rw [← range_comp]; rfl
    _ = image (D 1) '' range (fun i => range fun u => F i (0, u)) := by rw [h0]
    _ = _ := by
        rw [← range_comp]
        exact congrArg range (funext himage)

end FloerAnalysis.BP
