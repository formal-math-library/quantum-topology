/-
The Seiberg-Witten invariant of a three-manifold is the count of every metric.
-/
import Canon.Lemmas.Manifold.FrameMetric
import Canon.Lemmas.SeibergWitten.Chambers.OrthonormalFrame
import Canon.Lemmas.SeibergWitten.Chambers.Wall
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.Generic.Density
import Canon.Lemmas.SeibergWitten.Invariance.Count

/-!
# The Seiberg-Witten invariant is the count of every metric

On a closed oriented three-manifold with first Betti number at least two a smooth field without
zeros has suitable perturbations for every metric, and all counts agree: for every metric, every
positive orthonormal frame, every smooth field of the class and every perturbation suitable in one
Sobolev class `L²_k`.  So the invariant has exactly one value, whatever the metric.

## Main statements

* `Checks.SeibergWittenValues.exists_isSuitable`
* `Checks.SeibergWittenValues.exists_forall_metric`
-/

universe u

open Set MeasureTheory AlgebraicTopology Manifold Manifold.FrameHodge Module SeibergWitten
open scoped Manifold ContDiff

namespace Checks.SeibergWittenValues

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {v : (x : M) → TangentSpace I x}

/-- **Smooth suitable perturbations exist**, in all Sobolev classes at once. -/
theorem exists_isSuitable (hb : 2 ≤ bettiNumber 1 M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm I η ∧
      ∀ k, IsSuitable he v k η := by
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  have hn := two_le_of_two_le_bettiNumber he hb hh horth hexp
  let i : Fin n := ⟨0, by omega⟩
  set c : ℝ := ∫ x, ∑ j, areaComponent e (direction he v) (j + 1) (j + 2) x * h i x j
    ∂frameVolume e + 1
  have hcl : ∀ k, frameTwoForm he (c • h i) ∈ closedTwoForms he k :=
    Chambers.frameTwoForm_mem_closedTwoForms ((harmonicForms he).smul_mem c (hh i))
  have hc0 : wallCoord he v (frameTwoForm he (c • h i)) (h i) ≠ 0 := by
    rw [Chambers.wallCoord_eq_sub hv hv0 (hcl 2) (hh i)]
    simp only [frameTwoForm_apply_succ, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      integral_const_mul, horth i i, if_true, mul_one]
    simp [c]
  obtain ⟨s, hs⟩ := exists_suitable_near finrank_euclideanSpace_fin ⟨hv, hv0⟩
    (η := frameTwoForm he (c • h i)) fun k => ⟨hcl k, fun hex =>
      hc0 ((exists_reducible_iff_wallCoord he hv hv0 (hcl k)).1 hex _ (hh i))⟩
  obtain ⟨t, -, -, ht⟩ := hs 1 one_pos
  exact ⟨_, (isSmoothForm_frameTwoForm he (contMDiff_pi_space.1 (contMDiff_and_signature_eq_zero
    ((harmonicForms he).smul_mem c (hh i))).1)).add (isSmoothForm_frameTwoForm he
      (contMDiff_pi_space.1 (∑ j : s, t j • (j : coclosedForms he)).2.1)), ht⟩

/-- **The invariant is the count of every metric.**  It has exactly one value `N`.  Every metric has
a positive orthonormal frame with suitable perturbations, and `N` is the count for every such
frame, every field of the class and every perturbation suitable in one Sobolev class. -/
theorem exists_forall_metric (hb : 2 ≤ bettiNumber 1 M) (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hvr : SmoothEulerStructure.IsRelativeVectorField I v) :
    ∃ N : ℤ, (∀ n, IsInvariant o (SmoothEulerStructure.mk v hvr) n ↔ n = N) ∧
      ∀ g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace I x),
        (∃ (f : Fin 3 → (x : M) → TangentSpace I x)
          (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
          (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x i j, g.inner x (f i x) (f j x) = if i = j then 1 else 0) ∧
          (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
          ∀ k, IsSuitable hf v k η) ∧
        ∀ (f : Fin 3 → (x : M) → TangentSpace I x)
          (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
          (w : (x : M) → TangentSpace I x) (k : ℕ)
          (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x i j, g.inner x (f i x) (f j x) = if i = j then 1 else 0) →
          (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          SmoothEulerStructure.Homologous I v w → IsSuitable hf w k η →
          ∀ n, IsMonopoleCount hf w η n ↔ n = N := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨η₀, -, hη₀⟩ := exists_isSuitable hb he hv hvr.2.1
  obtain ⟨N, hN⟩ := (hη₀ 0).exists_isMonopoleCount_iff hE
  have key : ∀ (f : Fin 3 → (x : M) → TangentSpace I x)
      (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
      (w : (x : M) → TangentSpace I x) (k : ℕ)
      (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
      SmoothEulerStructure.Homologous I v w → IsSuitable hf w k η →
      ∀ n, IsMonopoleCount hf w η n ↔ n = N := fun f hf w k η hfo hvw hη n => by
    obtain ⟨m, hm, hm'⟩ := exists_count_eq_of_two_le_bettiNumber hE hb hf
      (fun x => det_frameMatrix_pos_of_orientation_eq he hf _ x ((ho x).trans (hfo x).symm))
      hv hvr.2.1 hη.2.2.2.1 hη.2.2.2.2 hvw (hη₀ k) hη
    rw [hm', (hN m).1 ((hm m).2 rfl)]
  refine ⟨N, fun n => ⟨?_, ?_⟩, fun g => ⟨?_, fun f hf w k η _ => key f hf w k η⟩⟩
  · rintro ⟨-, -, η, -, f, hf, w, hw, -, hfo, -, hvw, hη, hn⟩
    exact (key f hf w 0 η hfo (Quotient.exact hvw.symm) (hη 0) n).1 hn
  · rintro rfl
    obtain ⟨g, hg⟩ := exists_metric_orthonormal he
    exact ⟨inferInstance, lt_of_lt_of_le (by norm_num) hb, η₀, g, e, he, v, hvr, hg, ho, hv,
      rfl, hη₀, (hN _).2 rfl⟩
  · obtain ⟨f, hf, hg, hfo⟩ := exists_orthonormal_frame_orientation g o he ho
    obtain ⟨η, -, hη⟩ := exists_isSuitable hb hf hv hvr.2.1
    exact ⟨f, hf, η, hg, hfo, hη⟩

end Checks.SeibergWittenValues
