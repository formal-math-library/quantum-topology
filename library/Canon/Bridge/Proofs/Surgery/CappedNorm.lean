/-
The Thurston norm of capped-off Seifert surfaces of least genus in zero surgery.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Bridge.Proofs.Manifold3.SurfaceClass
import Canon.Bridge.Proofs.Surgery.CappedSurface
import Canon.Bridge.Proofs.Surgery.ZeroSurgery
import Canon.Lemmas.Manifold3.SurgeryTransfer
import Canon.Lemmas.SingularHomology.StandardSurfaceClass
import Canon.Other.Proofs.Manifold.ZeroSurgeryGenus.Proofs

/-!
# The Thurston norm of the zero surgery

In a surgery in the lowest universe a capped-off Seifert surface of least genus generates the
second homology and attains the norm: the genus bound for non-separating surfaces bounds the
complexity of every surface in its class from below.

## Main results

* `Manifold3.IsCappedOff.thurstonNorm_eq`
-/

noncomputable section

open Set Topology Metric AlgebraicTopology
open scoped Manifold

namespace TopManifold

/-- In a closed orientable 3-manifold a surface with a complexity `χ₋` is two-sided. -/
theorem IsProperSubmanifold.isTwoSided_of_hasChiMinus {M : Type} [TopologicalSpace M]
    (hM : Canon.IsClosedTopologicalManifold 3 M) (hMo : Canon.IsOrientableManifold 3 M)
    {S : Set M} {c : ℕ} (hS : IsProperSubmanifold 3 2 S) (hc : Surface.HasChiMinus S c) :
    Canon.IsTwoSided S := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, -⟩ := hc
  have := hM.t2Space
  have := hM.secondCountable
  exact hS.isTwoSided_of_isOrientableManifold hM hMo
    (Canon.isOrientableManifold_of_pieces ⟨inferInstance, inferInstance, hS.exists_surfaceChart⟩
      C hopen hdisj hcover fun j => (htype j).isOrientableManifold_other)

end TopManifold

namespace Manifold3

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {N : Type} [TopologicalSpace N]

/-- In a zero surgery every class carried by a capped-off Seifert surface of least genus generates
the second homology and has the complexity of the surface as its Thurston norm. -/
theorem IsCappedOff.thurstonNorm_eq (hN : Canon.IsZeroSurgery K.carrier N) {S : Set N}
    (h : IsCappedOff T F S)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hg : Surface.IsOfType S (Knot.genus K) 0 0)
    {α : AlgebraicTopology.singularHomology ℤ 2 N} (hα : IsSurfaceClass S α) :
    (∀ β, ∃ m : ℤ, β = m • α) ∧ thurstonNorm α = ((2 * Knot.genus K - 2 : ℕ) : ℕ∞) := by
  obtain ⟨k, hKk, hk⟩ := Knot.Link.exists_knot_areAmbientIsotopic_carrier K
  have hiso : Canon.AreAmbientIsotopic k.toPeriodOneKnot.1.sphereImage K.carrier := hk.symm
  have hL := k.toPeriodOneKnot.2
  have hgen := (Knot.Link.hasSeifertGenus_iff_genus_of_isotopicB hKk).2 rfl
  have hNL : Canon.IsZeroSurgery k.toPeriodOneKnot.1.sphereImage N :=
    Canon.IsRationalSurgery.of_areAmbientIsotopic hN hiso.symm
  obtain ⟨hM, ho, -⟩ := Canon.IsZeroSurgery.closedOrientable (K := ⟨_, hL⟩) hNL
  obtain ⟨e⟩ := hN.nonempty_singularHomology_two_equiv
  have hW : Canon.IsTopologicalManifoldWithBoundary 3 N := hM.isTopologicalManifoldWithBoundary
  have hside := fun (S : Set N) (c : ℕ) (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (hc : Surface.HasChiMinus S c) => hS.isTwoSided_of_hasChiMinus hM ho hc
  obtain ⟨hrep, hcx⟩ := hα.representedBySurface hW hg.hasChiMinus_closed
    (hside S _ hS hg.hasChiMinus_closed)
  have hSc : IsConnected S := isConnected_iff_connectedSpace.2 hg.connectedSpace
  obtain ⟨c, hc, hαc⟩ := hrep.exists_isFundamentalClass hSc
  have htop : AddSubgroup.zmultiples (otherHomologyEquiv 2 N α) = ⊤ :=
    hαc ▸ h.isCappedOffSurface.zmultiples_eq_top hN hSc hc
  have hne : otherHomologyEquiv 2 N α ≠ 0 := fun h0 => by
    obtain ⟨m, hm⟩ := htop.ge (AddSubgroup.mem_top (e.symm 1))
    simpa [h0] using congrArg e hm
  refine ⟨fun β => ?_, thurstonNorm_eq_of_hasThurstonNorm hside
    ⟨hM, ho, ⟨S, hrep, hcx⟩, ?_⟩ hS hα hg.hasChiMinus_closed⟩
  · obtain ⟨m, hm⟩ := htop.ge (AddSubgroup.mem_top (otherHomologyEquiv 2 N β))
    exact ⟨m, (otherHomologyEquiv 2 N).injective (hm.symm.trans (map_zsmul _ m α).symm)⟩
  · rintro x ⟨Q, hQ, hx⟩
    refine le_trans (le_of_eq ?_) (Canon.IsZeroSurgery.le_of_hasThurstonComplexity
      (K := ⟨_, hL⟩) hNL (fun g Q hQ h2 hns =>
        (Canon.exists_seifertGenus_le_of_nonseparating_surface_proved K.carrier
          ⟨_, T.isTube_solidTorus, T.tubeCore_solidTorus⟩ N hN g Q hQ h2 hns).2 _ hL hiso)
      hgen hQ hne hx)
    omega

end Manifold3
