/-
Tame links of closed smooth 3-manifolds are ambient isotopic to smooth links.
-/
import Canon.Lemmas.BranchedCover.SmoothLink
import Canon.Lemmas.Manifold.DoublePointCurve
import Canon.Manifold3.GeometricDecomposition.Proofs.SmoothFamily
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Regular

/-!
# Tame links and smooth links

A tame link of a closed smooth 3-manifold is ambient isotopic to a smooth link.  In the 3-sphere the
tame links are therefore the subsets ambient isotopic to smooth links.

Route: the disjoint solid tori about a tame link are smooth for some smooth structure of the
manifold, and the identity is isotopic to a diffeomorphism from this structure to the given one; it
carries the cores of the tori to a smooth link.

## Main results

* `ComparisonTheorems.BranchedCover.exists_link_ambientIsotopic`: tame links are isotopic to smooth ones.
* `ComparisonTheorems.BranchedCover.isTameLink_iff_exists_link`: in the 3-sphere, the converse as well.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace ComparisonTheorems.BranchedCover

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The cores of disjoint smooth tubes are the components of a smooth link. -/
theorem exists_link_of_tubes {k : ℕ} {σ : Fin k → Circle × ℂ → N}
    (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j))) :
    ∃ L : Knot.Link (𝓡 3) N k, L.carrier = ⋃ i, σ i '' {p | p.2 = 0} := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun t : ℝ => (Circle.exp t, (0 : ℂ)) :=
    Manifold.isLocalDiffeomorph_circleExp.contMDiff.prodMk contMDiff_const
  refine ⟨{ toFun := fun i t => σ i (Circle.exp t, 0)
            contMDiff' := fun i => (hσl i).contMDiff.comp hc
            periodic' := fun i t => by simp
            mfderiv_ne_zero' := fun i t h => ?_
            injective' := fun i j s t h => ?_ }, ?_⟩
  · have hl : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i) (Circle.exp t, 0) := hσl i _
    have h1 := mfderiv_comp t (hl.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    have h2 := (hl.mfderivToContinuousLinearEquiv (by simp)).injective
    have h3 := mfderiv_comp t (I' := (𝓡 1).prod 𝓘(ℝ, ℂ)) (I'' := 𝓡 1)
      (g := (Prod.fst : Circle × ℂ → Circle)) mdifferentiableAt_fst
      (hc.mdifferentiableAt (by simp))
    have h4 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (fun t : ℝ => (Circle.exp t, (0 : ℂ))) t = 0 :=
      ContinuousLinearMap.ext fun v => h2 ((DFunLike.congr_fun (h1.symm.trans h) v).trans
        (map_zero (hl.mfderivToContinuousLinearEquiv (by simp))).symm)
    rw [h4] at h3
    exact Manifold.mfderiv_circleExp_ne_zero t (h3.trans (ContinuousLinearMap.comp_zero _))
  · have hij : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
    subst hij
    exact ⟨rfl, (Manifold.circleExp_eq_iff_sub s t).1 (congrArg Prod.fst ((hσ i).injective h))⟩
  · refine iUnion_congr fun i => ?_
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, rfl : w = 0, rfl⟩
      exact ⟨Complex.arg z, by simp⟩

/-- A homeomorphism of closed smooth 3-manifolds carries the cores of disjoint smooth tubes to a
link that is ambient isotopic to a smooth one. -/
theorem exists_link_ambientIsotopic_image (f : M ≃ₜ N) {k : ℕ} {σ : Fin k → Circle × ℂ → M}
    (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j))) :
    ∃ K : Knot.Link (𝓡 3) N k,
      Knot.AmbientIsotopic (f '' ⋃ i, σ i '' {p | p.2 = 0}) K.carrier := by
  obtain ⟨D, -, hD⟩ := SpineCalculus.exists_diffeomorph_image_of_isStraightLink f
    (L := ∅) (fun _ h => h.elim) (σ := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (by simp)
  obtain ⟨K, hK⟩ := exists_link_of_tubes (σ := fun i => D ∘ σ i)
    (fun i => D.toHomeomorph.isOpenEmbedding.comp (hσ i))
    (fun i p => (hσl i p).comp (𝓡 3) N (D.isLocalDiffeomorph _)) fun i j hij => by
      show Disjoint (range (D ∘ σ i)) (range (D ∘ σ j))
      rw [range_comp, range_comp]
      exact (disjoint_image_iff D.injective).2 (hd hij)
  refine ⟨K, ?_⟩
  have h := Manifold3.GeometricDecompositionSmoothing.ambientIsotopic_image (hD.conj f)
    (f '' ⋃ i, σ i '' {p | p.2 = 0})
  convert h
  rw [hK, image_image, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [image_comp]
  exact image_congr fun x _ => by simp

/-- **Every tame link of a closed smooth 3-manifold is ambient isotopic to a smooth link.** -/
theorem exists_link_ambientIsotopic {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [cM : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [hM : IsManifold (𝓡 3) ∞ M] {L : Set M}
    (hL : QuantumHyperbolic.IsTameLink L) :
    ∃ (k : ℕ) (K : Knot.Link (𝓡 3) M k), Knot.AmbientIsotopic L K.carrier := by
  obtain ⟨c, k, σ, h, hσ, hσl, hd, rfl⟩ := hL.exists_smoothTubes fun y =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩
  obtain ⟨K, hK⟩ := @exists_link_ambientIsotopic_image M M _ _ _ c h _ _ cM hM (.refl M) k σ
    hσ hσl hd
  exact ⟨k, K, by simpa using hK⟩

/-- A subset of the 3-sphere is a tame link exactly when it is ambient isotopic to a smooth
link. -/
theorem isTameLink_iff_exists_link {L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    QuantumHyperbolic.IsTameLink L ↔
      ∃ (k : ℕ) (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
        Knot.AmbientIsotopic L K.carrier := by
  refine ⟨exists_link_ambientIsotopic, ?_⟩
  rintro ⟨k, K, h, -, -, hL⟩
  refine ⟨k, fun i => (h 1).symm '' range (K i), fun i j hij => ?_, ?_, fun i => ?_⟩
  · refine (disjoint_image_iff (h 1).symm.injective).2 (disjoint_left.2 ?_)
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (K.injective ht).1.symm
  · rw [← image_iUnion]
    exact (congrArg ((h 1).symm '' ·) hL).symm.trans ((h 1).symm_image_image L)
  · obtain ⟨ν, hν, hc, -⟩ := K.isTame_range i
    exact Knot.IsTame.of_isEmbedding ((h 1).symm.isEmbedding.comp hν) (by rw [image_comp, hc])

end ComparisonTheorems.BranchedCover
