/-
Compact one-manifolds in a four-manifold as images of abstract ones.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Checks.OneManifoldComponents

/-!
# Images of compact one-manifolds

The image of a compact oriented one-manifold under an injective immersion in a four-manifold, whose
inner points are sent to inner points, is an embedded one-manifold: the one-manifold consists of
finitely many intervals and circles.

## Main results

* `FloerAnalysis.isEmbeddedOneManifold_range_curve`: the image.
-/

open Function Set CompactOrientedCurve
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- **The image of a compact one-manifold** under an injective immersion. -/
theorem isEmbeddedOneManifold_range_curve (Y : CompactOrientedCurve) {j : Y.carrier → X}
    (hj : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ j) (hinj : Injective j)
    (hd : ∀ y, Injective (mfderiv (𝓡∂ 1) (𝓡∂ 4) j y))
    (hint : ∀ y, (𝓡∂ 1).IsInteriorPoint y → (𝓡∂ 4).IsInteriorPoint (j y)) :
    IsEmbeddedOneManifold (range j) := by
  obtain ⟨m, n, α₀, β, h⟩ := Checks.OneManifold.exists_areComponents Y
  let α : Fin m → Icc (0 : ℝ) 1 → Y.carrier := α₀
  let a : Fin m → ℝ → X := fun i => (j ∘ α i) ∘ projIcc 0 1 zero_le_one
  let e := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞
  let β' : Fin n → Circle → Y.carrier := fun i z => β i (e z)
  have hα (i : Fin m) : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (α i) :=
    (h.arc_isPart i).isLocalDiffeomorph
  have hβ (i : Fin n) : IsLocalDiffeomorph (𝓡 1) (𝓡∂ 1) ∞ (β' i) := fun z =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 1) Y.carrier (e.isLocalDiffeomorph z)
      ((h.circle_isPart i).isLocalDiffeomorph (e z))
  have ha (i : Fin m) (t : Icc (0 : ℝ) 1) : a i t = j (α i t) :=
    congrArg (j ∘ α i) (projIcc_val zero_le_one t)
  have hγd (i : Fin m) (t : Icc (0 : ℝ) 1) :
      Injective (mfderiv (𝓡∂ 1) (𝓡∂ 4) (j ∘ α i) t) := by
    rw [mfderiv_comp t (hj.mdifferentiableAt (by simp)) ((hα i).mdifferentiable (by simp) t)]
    exact (hd _).comp ((hα i t).bijective_mfderiv (by simp)).1
  let F : (Fin m × Icc (0 : ℝ) 1) ⊕ (Fin n × Circle) → Y.carrier :=
    Sum.elim (fun p => α p.1 p.2) fun p => β' p.1 p.2
  let E : (Fin m × Icc (0 : ℝ) 1) ⊕ (Fin n × Circle) ≃
      (Fin m × interval.carrier) ⊕ (Fin n × circle.carrier) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) e.toEquiv)
  have hF : Bijective F := by
    convert h.bijective.comp E.bijective using 1
    exact funext fun
      | .inl _ => rfl
      | .inr _ => rfl
  have hjF : j ∘ F = Sum.elim (fun p : Fin m × Icc (0 : ℝ) 1 => a p.1 p.2)
      fun p : Fin n × Circle => (j ∘ β' p.1) p.2 := funext fun
    | .inl p => (ha p.1 p.2).symm
    | .inr _ => rfl
  refine ⟨m, n, a, fun i => j ∘ β' i,
    fun i => ⟨contMDiffOn_comp_projIcc_iff.2 (hj.comp (hα i).contMDiff), fun s hs => ?_⟩,
    fun i => ⟨hj.comp (hβ i).contMDiff, fun z => ?_⟩, fun i s hs => ?_, fun i z => ?_, ?_, ?_⟩
  · have h1 : (1 : TangentSpace (𝓡∂ 1) (⟨s, hs⟩ : Icc (0 : ℝ) 1)) ≠ 0 := fun h0 => by
      have h2 := mfderiv_subtypeVal_Icc_one (⟨s, hs⟩ : Icc (0 : ℝ) 1)
      rw [h0, map_zero] at h2
      exact zero_ne_one (α := ℝ) h2
    have h2 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (a i) (Icc 0 1) s (1 : ℝ) ≠ 0 := fun h0 =>
      h1 (hγd i ⟨s, hs⟩ (((mfderivWithin_comp_projIcc_one (f := j ∘ α i) (w := ⟨s, hs⟩)).symm.trans
        h0).trans (map_zero _).symm))
    refine (injective_iff_map_eq_zero _).2 fun (u : ℝ) hu => ?_
    have h3 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (a i) (Icc 0 1) s (u • (1 : ℝ)) =
        u • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (a i) (Icc 0 1) s (1 : ℝ) := map_smul _ _ _
    rw [smul_eq_mul, mul_one] at h3
    exact (smul_eq_zero.1 (h3.symm.trans hu)).resolve_right h2
  · rw [mfderiv_comp z (hj.mdifferentiableAt (by simp)) ((hβ i).mdifferentiable (by simp) z)]
    exact (hd _).comp ((hβ i z).bijective_mfderiv (by simp)).1
  · refine (ha i ⟨s, hs.1.le, hs.2.le⟩).symm ▸
      hint _ (((hα i _).isInteriorPoint_iff (by simp)).1 ?_)
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h0 => ?_
    exact (Checks.OneManifold.isBoundaryPoint_interval_iff.1 h0).elim hs.1.ne' hs.2.ne
  · exact hint _ (((hβ i z).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  · rw [← hjF]
    refine (Continuous.isClosedEmbedding (hj.continuous.comp ?_)
      (hinj.comp hF.injective)).isEmbedding
    exact continuous_sum_dom.2
      ⟨continuous_prod_of_discrete_left.2 fun i => (hα i).contMDiff.continuous,
        continuous_prod_of_discrete_left.2 fun i => (hβ i).contMDiff.continuous⟩
  · rw [← hjF, hF.surjective.range_comp]

end FloerAnalysis
