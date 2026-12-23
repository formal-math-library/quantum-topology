/-
A knotted fixed circle of a periodic map gives a periodic exterior.
-/
import Canon.Bridge.Proofs.Knot.HyperbolisationPiece
import Canon.Bridge.Proofs.SmithConjecture.PeriodicExterior
import Canon.Bridge.Proofs.SmithConjecture.QuotientExterior.Main
import Canon.Lemmas.Knot.Periodic.PrimePeriod
import Canon.Lemmas.Knot.Periodic.RotationTube
import Canon.Lemmas.Manifold.Orientation.FixedPoint

/-!
# The periodic exterior of a knotted fixed circle

An orientation-preserving map of prime period `p` of the 3-sphere whose fixed set is a non-trivial
knot has an invariant tube; the orbit space of its exterior is a periodic exterior, covered by the
exterior with the orbits as fibres.

## Main results

* `Knot.exists_isPeriodicExterior`
-/

open Metric Set Function Topology
open scoped Manifold ContDiff

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Knot

variable {K : Link (𝓡 3) S3 1} {g : S3 → S3} {p : ℕ}

/-- **A knotted fixed circle gives a periodic exterior.** -/
theorem exists_isPeriodicExterior (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hp : p.Prime) (hper : g^[p] = id) (hne : g ≠ id) (hfix : fixedPoints g = K.carrier)
    (hK : ¬ Canon.IsUnknotInSphere K.carrier) :
    ∃ (T : Tube K) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior)
      (_ : IsManifold (𝓡∂ 3) ∞ ↥T.exterior) (π : C(↥T.exterior, M)),
      SmithConjecture.IsPeriodicExterior M p ∧ MapsTo g T.exterior T.exterior ∧
      (∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) ∧
      IsCoveringMap π ∧ Surjective π ∧ (∀ a b, π a = π b ↔ ∃ i, g^[i] (a : S3) = b) ∧
      TopManifold.boundary 3 M = π '' (Subtype.val ⁻¹' T.boundaryTorus 0) ∧
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : ↥T.exterior → S3) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → S3) x)) ∧
      IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ π := by
  have : PreconnectedSpace S3 :=
    isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  obtain ⟨T₀⟩ := Tube.nonempty_sphere K
  have hmin : ∀ j, 0 < j → j < p → g^[j] ≠ id := fun j h0 hjp h => hne <| funext fun x =>
    (fixedPoints_iterate_eq hp hper (Nat.not_dvd_of_pos_of_lt h0 hjp)).le (h ▸ rfl : g^[j] x = x)
  obtain ⟨T, ζ, hζ, hrot⟩ := T₀.exists_equivariant hg hp.one_lt hper hmin
    (fun y hy A hA => hor.det_pos_of_fixed hy hA) hfix
  obtain ⟨M, tM, hT2, hsc, hcM, hcon, csM, hM, π, Φ, D, φ, hcov, hsurj, hfib, hori, hirr, hinj,
    hΦ, hD, hφ, hker, cs, hMX, hvs, hvb, hπd⟩ :=
    T.exists_quotientExterior hg hor hp hper hfix hζ hrot hK
  have hpre : ∀ a, π a ∈ TopManifold.boundary 3 M ↔ (a : S3) ∈ T.boundaryTorus 0 := fun a => by
    rw [TopManifold.mem_boundary_iff_of_isLocalHomeomorph hcov.isLocalHomeomorph,
      T.boundary_exterior_knot, mem_preimage]
  have hX := NormalSurfaces.TorusUniqueness.isToralPiece_of_torus_boundary hori hirr ⟨Φ.symm⟩ hinj
  have hbe : TopManifold.boundary 3 M = Canon.manifoldBoundary 3 M :=
    (TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1).boundary_eq_other
  let ψ : C(Circle, ↥(Canon.manifoldBoundary 3 M)) :=
    ⟨fun w => ⟨D w, hbe.subset (by rw [hD]; exact (Φ _).2)⟩, D.continuous.subtype_mk _⟩
  refine ⟨T, M, tM, hT2, csM, hM, cs, hMX, π,
    ⟨hp, hX, ⟨(Homeomorph.setCongr hbe).symm.trans Φ.symm⟩,
      ⟨ψ 1, Canon.curveClass ψ, φ, ?_⟩⟩,
    T.mapsTo_exterior hp.pos hper (hζ.norm'_eq_one hp.ne_zero) hrot, ⟨ζ, hζ, hrot⟩, hcov, hsurj,
    hfib,
    Subset.antisymm (fun y hy => ?_) ?_, hvs, hvb, hπd⟩
  · have hm : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Canon.manifoldBoundary 3 M), M)) (ψ 1) (Canon.curveClass ψ) = Canon.curveClass D :=
      (FundamentalGroup.map_comp_apply _ ψ 1 _).symm
    rw [hm]
    exact ⟨hφ, hker⟩
  · obtain ⟨a, rfl⟩ := hsurj y
    exact ⟨a, (hpre a).1 hy, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (hpre a).2 ha

end Knot
