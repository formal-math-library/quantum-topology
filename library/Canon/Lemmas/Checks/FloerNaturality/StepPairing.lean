/-
The pairings and the windings that a triangle step carries from one diagram to the other.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerTheory.TriangleStepTests.StepCircles
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr

/-!
# Pairings and windings of the two ends of a step

The diagrams of a triangle step have one splitting, and the circles of the second one are the
third family and the unchanged circles of the first.  So a periodic domain of the third family and
the unchanged circles has on the first diagram the pairings with a `Spin^c` structure that it has
on the second.  The changed circles span on the surface the windings that the circles which they
replace span there.

## Main results

* `Checks.StepPairing.hasChernPairing_upperStep`, `hasChernPairing_lowerStep`: the pairings.
* `Checks.StepPairing.windingSpan_upperStep`, `windingSpan_lowerStep`: the windings.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Set Topology

noncomputable section

namespace Checks.StepPairing

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- The circles of a family on the surface of a diagram are embedded and disjoint in the
manifold. -/
def IsCircleFamily (D : AnalyticDiagram X.orientation) {n : ℕ}
    (a : Fin n → Circle → D.Surface) : Prop :=
  (∀ i, IsEmbedding (D.inclusion ∘ a i)) ∧
    Pairwise fun i j => Disjoint (range (D.inclusion ∘ a i)) (range (D.inclusion ∘ a j))

/-- Embedded disjoint circles of the surface are such a family. -/
theorem isCircleFamily_of_embedding {n : ℕ} {a : Fin n → Circle → D.Surface}
    (ha : ∀ i, IsEmbedding (a i)) (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) :
    IsCircleFamily D a := by
  have h := D.isDiagram.complexStructure.isEmbedding
  refine ⟨fun i => h.comp (ha i), fun i j hij => ?_⟩
  simpa only [range_comp] using (disjoint_image_iff h.injective).2 (hd hij)

/-- The circles of a diagram form such families. -/
theorem isCircleFamily_circles (D : AnalyticDiagram X.orientation) :
    IsCircleFamily D D.lower ∧ IsCircleFamily D D.upper := by
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact ⟨isCircleFamily_of_embedding
      (fun i => ((ha.continuous i).isClosedEmbedding (ha.injective i)).isEmbedding) ha.disjoint,
    isCircleFamily_of_embedding
      (fun i => ((hb.continuous i).isClosedEmbedding (hb.injective i)).isEmbedding) hb.disjoint⟩

/-- The third family of triangle data is one too. -/
theorem isCircleFamily_third (T : TripleData D) : IsCircleFamily D T.third :=
  isCircleFamily_of_embedding (fun i => (T.third_isSmoothEmbedding i).isEmbedding) T.third_disjoint

/-- Pairs of families with the same circles on identified surfaces in one splitting have the same
pairings. -/
theorem hasChernPairing_of_circles {e : D.Surface ≃ₜ D'.Surface}
    (hB : D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody)
    (he : D'.inclusion ∘ e = D.inclusion) {n m : ℕ} {a b : Fin n → Circle → D.Surface}
    {a' b' : Fin m → Circle → D'.Surface} (ha : IsCircleFamily D a) (hb : IsCircleFamily D b)
    (ha' : IsCircleFamily D' a') (hb' : IsCircleFamily D' b')
    (h : (range fun i => range (e ∘ a i)) = range (range ∘ a'))
    (h' : (range fun i => range (e ∘ b i)) = range (range ∘ b')) (P : X.carrier → ℤ) (k : ℤ) :
    HasChernPairing X.orientation D.lowerBody D.upperBody (fun i => D.inclusion ∘ a i)
        (fun i => D.inclusion ∘ b i) P s k ↔
      HasChernPairing X.orientation D'.lowerBody D'.upperBody (fun i => D'.inclusion ∘ a' i)
        (fun i => D'.inclusion ∘ b' i) P s k := by
  obtain ⟨τ, hτ⟩ := exists_equiv_of_circles ha.2 ha'.2
    (FloerTheory.TriangleStepTests.range_inclusion_circles he h)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_circles hb.2 hb'.2
    (FloerTheory.TriangleStepTests.range_inclusion_circles he h')
  rw [hB.1, hB.2]
  exact ⟨fun hk => hk.congr_range ha.1 ha'.1 hb.1 hb'.1 hτ hσ,
    fun hk => hk.congr_range ha'.1 ha.1 hb'.1 hb.1 (τ := τ.symm) (σ := σ.symm)
      (fun i => by rw [hτ, τ.apply_symm_apply]) fun i => by rw [hσ, σ.apply_symm_apply]⟩

/-- **The pairings of a change of the upper circles.** -/
theorem hasChernPairing_upperStep (σ : UpperTriangleStep f s D J D' J') (P : X.carrier → ℤ)
    (k : ℤ) :
    HasChernPairing X.orientation D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ σ.third i) P s k ↔
      HasChernPairing X.orientation D'.lowerBody D'.upperBody (fun i => D'.inclusion ∘ D'.lower i)
        (fun i => D'.inclusion ∘ D'.upper i) P s k :=
  hasChernPairing_of_circles σ.bodies_eq σ.inclusion_eq.1 (isCircleFamily_circles D).1
    (isCircleFamily_third σ.toTripleData) (isCircleFamily_circles D').1
    (isCircleFamily_circles D').2 σ.lower_eq σ.upper_eq P k

/-- **The pairings of a change of the lower circles.** -/
theorem hasChernPairing_lowerStep (σ : LowerTriangleStep f s D J D' J') (P : X.carrier → ℤ)
    (k : ℤ) :
    HasChernPairing X.orientation D.lowerBody D.upperBody (fun i => D.inclusion ∘ σ.third i)
        (fun i => D.inclusion ∘ D.upper i) P s k ↔
      HasChernPairing X.orientation D'.lowerBody D'.upperBody (fun i => D'.inclusion ∘ D'.lower i)
        (fun i => D'.inclusion ∘ D'.upper i) P s k :=
  hasChernPairing_of_circles σ.bodies_eq σ.inclusion_eq.1 (isCircleFamily_third σ.toTripleData)
    (isCircleFamily_circles D).2 (isCircleFamily_circles D').1 (isCircleFamily_circles D').2
    σ.lower_eq σ.upper_eq P k

/-- A family whose images are the circles of the second surface has their preimages as its
circles. -/
theorem range_symm_circles (e : D.Surface ≃ₜ D'.Surface) {n m : ℕ} {a : Fin n → Circle → D.Surface}
    {a' : Fin m → Circle → D'.Surface} (h : (range fun i => range (e ∘ a i)) = range (range ∘ a')) :
    (range fun i => range (e.symm ∘ a' i)) = range (range ∘ a) := by
  have h1 : (range fun i => range (e.symm ∘ a' i)) = (e.symm '' ·) '' range (range ∘ a') := by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp _ _)
  rw [h1, ← h, ← range_comp]
  refine congrArg range (funext fun i => ?_)
  simp [range_comp, image_image]

/-- **The windings of a change of the upper circles.** -/
theorem windingSpan_upperStep (σ : UpperTriangleStep f s D J D' J') :
    windingSpan (range fun i => range (σ.surfaceEquiv.symm ∘ D'.upper i)) =
      windingSpan (range (range ∘ D.upper)) := by
  rw [range_symm_circles σ.surfaceEquiv σ.upper_eq]
  exact (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent).symm

/-- **The windings of a change of the lower circles.** -/
theorem windingSpan_lowerStep (σ : LowerTriangleStep f s D J D' J') :
    windingSpan (range fun i => range (σ.surfaceEquiv.symm ∘ D'.lower i)) =
      windingSpan (range (range ∘ D.lower)) := by
  rw [range_symm_circles σ.surfaceEquiv σ.lower_eq]
  exact (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent).symm

end Checks.StepPairing

end
