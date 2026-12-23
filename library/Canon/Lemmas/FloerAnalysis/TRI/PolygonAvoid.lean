/-
Holomorphic polygons that do not wind about the basepoints miss a neighbourhood of them.
-/
import Canon.Lemmas.FloerAnalysis.CPT.AvoidDivisor
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy

/-!
# Polygons away from the basepoints

For data of a multi-diagram there is an open set about the basepoints that no holomorphic map of
the disc meets when its boundary lies on the circles and it does not wind about the basepoints:
near a basepoint the winding is still zero and the divisors still lie in the open set of nearly
symmetric data, so positivity applies.  The set serves triangles and rectangles of all moduli.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_avoid_basepoints_polygon`: the open set.
-/

open Complex Metric Set HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- **Avoidance of the basepoints by polygons.** -/
theorem exists_avoid_basepoints_polygon :
    ∃ N : Set D.Surface, IsOpen N ∧ (∀ m, D.w m ∈ N) ∧
      ∀ (J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
        (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        (∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ v : Fin D.d → ℂ, J z x v = I • v) →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) z I =
          J z (diskExtension u z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) z (1 : ℂ))) →
        (∀ z ∈ sphere (0 : ℂ) 1, ∀ q, SymmetricProductSpace.mk q = diskExtension u z →
          ∀ k, q k ∈ ⋃ a, familySet D.curve a) →
        (∀ m, HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension u) 0) →
        ∀ z, ∀ p ∈ SymmetricProductSpace.points (u z), p ∉ N := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set O : Set D.Surface := (⋃ a, familySet D.curve a)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed).isOpen_compl
  have hwO : ∀ m, D.w m ∈ O := fun m h => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact D.w_notMem m a ha
  set G : Set D.Surface := {p | ∀ q : Fin D.d → D.Surface, (∃ k, q k = p) →
    SymmetricProductSpace.mk q ∈ Δ.nearDiagonal}
  refine ⟨(⋃ m, connectedComponentIn O (D.w m)) ∩ G,
    (isOpen_iUnion fun m => hOo.connectedComponentIn).inter (isOpen_setOf_divisor_subset hV),
    fun m => ⟨mem_iUnion.2 ⟨m, mem_connectedComponentIn (hwO m)⟩,
      fun q ⟨k, hk⟩ => hB ⟨q, ⟨k, hk ▸ Δ.w_mem m⟩, rfl⟩⟩, ?_⟩
  intro J u hJ hsm hhol hbd hw z p hp hpN
  obtain ⟨m, hm⟩ := mem_iUnion.1 hpN.1
  have hsub := connectedComponentIn_subset O (D.w m)
  have hoff : ∀ q ∈ connectedComponentIn O (D.w m), ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ P,
      SymmetricProductSpace.mk P = diskExtension u ζ → ∀ k, P k ≠ q :=
    fun q hq ζ hζ P hP k e => hsub hq (e ▸ hbd ζ hζ P hP k)
  obtain ⟨H, hH, hHl, hHw⟩ := (hw m).of_isPreconnected SymmetricProductSpace.isQuotientMap_mk
    (fun _ _ => SymmetricProductSpace.mk_eq_mk_iff _ _)
    (MultiplicityUnique.continuousOn_diskExtension u) isPreconnected_connectedComponentIn hoff
    (mem_connectedComponentIn (hwO m)) hm
  obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (u z)
  obtain ⟨k, hk⟩ : ∃ k, P k = p := SymmetricProductSpace.mem_points_mk.1 (hP ▸ hp)
  refine (Polygon.nonneg_of_hasWinding (J := J) hV ?_ hJ hsm
    (fun ζ hζ _ => hhol ζ hζ) ?_ hH hHl hHw).2 rfl z ⟨P, ⟨k, hk⟩, hP⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hpN.2 q hq
  · rintro ζ hζ ⟨q, ⟨k', hk'⟩, hq⟩
    exact hoff p hm ζ (mem_sphere_zero_iff_norm.2 hζ) q
      (by rw [hq, diskExtension, dif_pos ζ.2]) k' hk'

end MultiAnalyticData

end FloerAnalysis
