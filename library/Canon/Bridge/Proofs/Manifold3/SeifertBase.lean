/-
The base of a Seifert fibration whose group has finitely many representations.
-/
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.BaseLift
import Canon.Lemmas.Gauge.SeifertRigid.Classes
import Canon.Lemmas.Surface.ClosedClassification
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable

/-!
# The base of a Seifert fibration with finitely many classes of representations

The base of a Seifert fibration of a closed manifold is a closed surface and the projection is
surjective on fundamental groups. So it is the sphere or the projective plane when the group of
the manifold does not map onto the integers, in particular when it has finitely many classes of
homomorphisms into `SU(2)`.

## Main results

* `Manifold3.SeifertFibration.sphere_or_projectivePlane_or_exists_hom`;
* `Manifold3.SeifertFibration.sphere_or_projectivePlane_of_finite_representations`.
-/

open Set Topology Matrix
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace SeifertFibration

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- The projection to the space of fibres of a manifold without boundary is surjective on
fundamental groups. -/
theorem surjective_fundamentalGroup_map_fibreMk (hM : TopManifold.boundary 3 M = ∅) (x : M) :
    Function.Surjective (FundamentalGroup.map ⟨S.fibreMk, S.continuous_fibreMk⟩ x) := fun γ => by
  induction γ using Quotient.inductionOn with
  | _ l =>
    obtain ⟨δ, hδ⟩ := S.exists_loop_lift hM x l
    exact ⟨Quotient.mk _ δ, Quotient.sound hδ⟩

variable [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The base of a Seifert fibration of a closed manifold is the sphere or the projective plane,
or the fundamental group of the manifold maps non-trivially to the integers. -/
theorem sphere_or_projectivePlane_or_exists_hom :
    Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ) ∨
    Nonempty (Quotient S.fibres ≃ₜ Canon.RealProjectivePlane) ∨
    ∀ x : M, ∃ χ : FundamentalGroup M x →* Multiplicative ℤ, χ ≠ 1 := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  have hint : Canon.manifoldInterior 2 (Quotient S.fibres) = univ := eq_univ_of_forall fun x => by
    obtain ⟨c, hc⟩ := S.exists_plane_chart hM x
    exact ⟨c.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph, by simpa using hc⟩
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface hint
  rcases Surface.sphere_or_projectivePlane_or_exists_hom (S := Quotient S.fibres) with
    ⟨⟨e⟩⟩ | hq | h
  · exact Or.inl
      ⟨e.trans (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).symm⟩
  · exact Or.inr (Or.inl (Canon.nonempty_homeomorph_realProjectivePlane_iff.2 hq))
  · refine Or.inr (Or.inr fun x => ?_)
    obtain ⟨χ, hχ⟩ := h (S.fibreMk x)
    refine ⟨χ.comp (FundamentalGroup.map ⟨S.fibreMk, S.continuous_fibreMk⟩ x), fun h1 =>
      hχ (MonoidHom.ext fun γ => ?_)⟩
    obtain ⟨δ, rfl⟩ := S.surjective_fundamentalGroup_map_fibreMk hM x γ
    exact DFunLike.congr_fun h1 δ

/-- If the fundamental group of a Seifert fibred closed manifold has finitely many classes of
homomorphisms into `SU(2)`, the base is the sphere or the projective plane. -/
theorem sphere_or_projectivePlane_of_finite_representations (x : M)
    (hfin : ∃ T : Finset (FundamentalGroup M x →* specialUnitaryGroup (Fin 2) ℂ),
      ∀ φ : FundamentalGroup M x →* _, ∃ ψ ∈ T, ∃ g, ∀ a, φ a = g * ψ a * g⁻¹) :
    Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ) ∨
    Nonempty (Quotient S.fibres ≃ₜ Canon.RealProjectivePlane) := by
  rcases S.sphere_or_projectivePlane_or_exists_hom with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨χ, hχ⟩ := h x
    exact absurd hfin (Gauge.not_finite_representations_of_hom_int hχ)

end SeifertFibration

end Manifold3
