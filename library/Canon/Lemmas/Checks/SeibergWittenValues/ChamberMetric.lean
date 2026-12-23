/-
The chamber invariant of a three-manifold is the count of every metric and the limit invariant.
-/
import Canon.Lemmas.Checks.SeibergWittenValues.EveryMetric
import Canon.Lemmas.SeibergWitten.Chambers.LimitInvariant

/-!
# The chamber invariant is the count of every metric

On a closed oriented three-manifold with first Betti number one let `t` be a homology class of
infinite order.  For every metric the positive chamber of `t` contains suitable perturbations, and
all counts in it agree, so the chamber invariant has exactly one value.  The limit invariant of a
map to the circle, of class positive on `t`, has this value and no other.

## Main statements

* `Checks.SeibergWittenValues.exists_forall_metric_chamber`
* `Checks.SeibergWittenValues.isLimitInvariant_iff_isChamberInvariant`
-/

universe u

open Set AlgebraicTopology CategoryTheory Manifold Module SeibergWitten
open scoped Manifold ContDiff

namespace Checks.SeibergWittenValues

section

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {v : (x : M) → TangentSpace I x}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- **The chamber invariant is the count of every metric.**  It has exactly one value `N`.  Every
metric has a positive orthonormal frame with suitable perturbations in the positive chamber, and
`N` is the count for every such frame, every field of the class and every perturbation of the
positive chamber suitable in one Sobolev class. -/
theorem exists_forall_metric_chamber (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hvr : SmoothEulerStructure.IsRelativeVectorField I v) :
    ∃ N : ℤ, (∀ n, IsChamberInvariant o (SmoothEulerStructure.mk v hvr) t n ↔ n = N) ∧
      ∀ g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace I x),
        (∃ (f : Fin 3 → (x : M) → TangentSpace I x)
          (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
          (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x i j, g.inner x (f i x) (f j x) = if i = j then 1 else 0) ∧
          (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
          ∀ k, η ∈ IsChamberInvariant.positiveChamber o hf v k t ∧ IsSuitable hf v k η) ∧
        ∀ (f : Fin 3 → (x : M) → TangentSpace I x)
          (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
          (w : (x : M) → TangentSpace I x) (k : ℕ)
          (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x i j, g.inner x (f i x) (f j x) = if i = j then 1 else 0) →
          (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          SmoothEulerStructure.Homologous I v w →
          η ∈ IsChamberInvariant.positiveChamber o hf w k t → IsSuitable hf w k η →
          ∀ n, IsMonopoleCount hf w η n ↔ n = N := by
  obtain ⟨η₀, -, hη₀⟩ := Chambers.exists_suitable_mem_positiveChamber hb ht o he ho hv hvr.2.1
  obtain ⟨N, hN⟩ := (hη₀ 0).2.exists_isMonopoleCount_iff finrank_euclideanSpace_fin
  have key : ∀ (f : Fin 3 → (x : M) → TangentSpace I x)
      (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
      (w : (x : M) → TangentSpace I x) (k : ℕ)
      (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
      SmoothEulerStructure.Homologous I v w →
      η ∈ IsChamberInvariant.positiveChamber o hf w k t → IsSuitable hf w k η →
      ∀ n, IsMonopoleCount hf w η n ↔ n = N := fun f hf w k η hfo hvw hp hη n => by
    obtain ⟨m, hm, hm'⟩ := TorsionSide.exists_count_eq_of_chamber hb ht ho hfo hvw (hη₀ k).2
      (hη₀ k).1 hη hp
    rw [hm', (hN m).1 ((hm m).2 rfl)]
  refine ⟨N, fun n => ⟨?_, ?_⟩, fun g => ⟨?_, fun f hf w k η _ => key f hf w k η⟩⟩
  · rintro ⟨-, -, η, -, f, hf, w, hw, -, hfo, -, hvw, hp, hη, hn⟩
    exact (key f hf w 0 η hfo (Quotient.exact hvw.symm) (hp 0) (hη 0) n).1 hn
  · rintro rfl
    obtain ⟨g, hg⟩ := exists_metric_orthonormal he
    exact ⟨inferInstance, ⟨hb, ht⟩, η₀, g, e, he, v, hvr, hg, ho, hv, rfl, fun k => (hη₀ k).1,
      fun k => (hη₀ k).2, (hN _).2 rfl⟩
  · obtain ⟨f, hf, hg, hfo⟩ := exists_orthonormal_frame_orientation g o he ho
    obtain ⟨η, -, hη⟩ := Chambers.exists_suitable_mem_positiveChamber hb ht o hf hfo hv hvr.2.1
    exact ⟨f, hf, η, hg, hfo, hη⟩

end

section

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x} {v : (x : M) → TangentSpace (𝓡∂ 3) x}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
  {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}

/-- **The limit invariant is the chamber invariant**, for every metric and every map to the circle
whose class is positive on `t` and whose perturbations `r ⋆dφ` are closed, as they are for a
harmonic map. -/
theorem isLimitInvariant_iff_isChamberInvariant (hb : bettiNumber 1 M = 1)
    (ht : ¬ IsOfFinAddOrder t) (o : Manifold.Orientation (𝓡∂ 3) M)
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hv : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) M)))
    (hvr : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x))
    (φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯) (hα : IsWindingHom (fun x => (φ x : ℂ)) α) (hαt : 0 < α t)
    (hcl : ∀ {f : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
      (hf : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
      (∀ x i j, g.inner x (f i x) (f j x) = if i = j then 1 else 0) →
      (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
      ∀ (r : ℝ) (k : ℕ),
        IsLimitInvariant.mapPerturbation g o r (fun x => (φ x : ℂ)) ∈ closedTwoForms hf k)
    (n : ℤ) :
    IsLimitInvariant g o φ (SmoothEulerStructure.mk v hvr) n ↔
      IsChamberInvariant o (SmoothEulerStructure.mk v hvr) t n := by
  obtain ⟨N, hN, -⟩ := exists_forall_metric_chamber hb ht o he ho hv hvr
  obtain ⟨-, -, η, -, f, hf, w, hw, -, hfo, -, hvw, hp, hη, hn⟩ := (hN N).2 rfl
  have hs : MengTaubes.HasStretchedCount o (SmoothEulerStructure.mk v hvr) t N :=
    ⟨f, hf, w, hw, η, hfo, hvw, hp, hη, hn⟩
  have hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun x => (φ x : ℂ) := by
    have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact (contMDiff_coe_sphere (n := 1) (E := ℂ)).comp φ.contMDiff
  rw [hN]
  exact ⟨hs.eq_of_isLimitInvariant hb ht hα hαt hφ, fun h =>
    h ▸ hs.isLimitInvariant hb ht hα hαt hφ hcl⟩

end

end Checks.SeibergWittenValues
