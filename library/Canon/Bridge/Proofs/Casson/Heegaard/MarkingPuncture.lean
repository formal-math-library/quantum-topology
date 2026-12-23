/-
The surface less the centre of the disc of a side chart.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingCircle
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.PuncturedMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.Sense
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SideOrientation

/-!
# The surface less a point

The plane of a side chart after conjugation runs the boundary loop of the surface less the disc of
the chart. The surface less a point is path connected and carries all loops. Where an element
represents the circle of the plane, the loops that die in the surface are the normal closure of
the element.

## Main definitions

* `Bridge.boundaryPlane`: the plane of a side chart after conjugation.

## Main results

* `Bridge.pathConnectedSpace_compl`, `Bridge.ker_map_compl_eq_normalClosure`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff ComplexConjugate
open FundamentalGroup (RepresentsLoop)

namespace Bridge

/-- A map bijective on fundamental groups reflects the representation of loops in the path
component of the base point. -/
theorem representsLoop_map_iff_of_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (hf : Bijective (FundamentalGroup.map f x)) {γ : C(Circle, X)}
    (hj : Joined x (γ 1)) {u : FundamentalGroup X x} :
    RepresentsLoop (FundamentalGroup.map f x u) (f.comp γ) ↔ RepresentsLoop u γ := by
  refine ⟨fun h => ?_, fun h => h.map f⟩
  obtain ⟨q⟩ := hj
  have h₀ : RepresentsLoop ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
      (FundamentalGroup.circleClass γ)) γ :=
    ⟨q, MulEquiv.apply_symm_apply _ _⟩
  obtain ⟨a, ha⟩ := isConj_iff.1 ((h₀.map f).isConj h)
  obtain ⟨b, rfl⟩ := hf.2 a
  simp only [← map_inv, ← map_mul] at ha
  rw [← hf.1 ha]
  exact h₀.conj b

/-- Where an element represents the circle of a plane about the puncture, the loops that die in
the surface form its normal closure. -/
theorem ker_map_compl_eq_normalClosure {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : Canon.HasPlaneCharts S) {f : ℂ → S} (hf : IsOpenEmbedding f) {y : S} (h0 : f 0 = y)
    [PathConnectedSpace ({y}ᶜ : Set S)] {x : ({y}ᶜ : Set S)}
    {u : FundamentalGroup ({y}ᶜ : Set S) x} (hu : RepresentsLoop u (planeCircle hf h0)) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set S), S)) x).ker =
      Subgroup.normalClosure {u} := by
  subst h0
  obtain ⟨q, hq⟩ := hu
  rw [Canon.ker_map_compl_centre hS hf (b := planeCircle hf rfl 1) (by simp [coe_planeCircle]) q
    (FundamentalGroup.circleLoop (planeCircle hf rfl)) fun t => rfl]
  congr 2
  rw [← (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm_apply_apply u, hq]
  refine Eq.trans ?_ (Canon.equivOfPath_symm q _)
  show Path.Homotopic.Quotient.mk ((q.trans _).trans q.symm) =
    (Path.Homotopic.Quotient.mk q.symm).symm.trans
      ((Path.Homotopic.Quotient.mk _).trans (Path.Homotopic.Quotient.mk q.symm))
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The plane of a side chart after conjugation: it runs the boundary loop. -/
def boundaryPlane (h : Canon.CassonHeegaard.IsSideChart o.toOther H₁ H₂ ψ) (z : ℂ) : ↥(H₁ ∩ H₂) :=
  h.plane (conj z)

variable (h : Canon.CassonHeegaard.IsSideChart o.toOther H₁ H₂ ψ)

/-- The plane after conjugation is an open embedding. -/
theorem isOpenEmbedding_boundaryPlane : IsOpenEmbedding (boundaryPlane h) :=
  h.isOpenEmbedding_plane.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding

/-- The point of the manifold of a point of that plane. -/
theorem coe_boundaryPlane (z : ℂ) : (boundaryPlane h z : M) = ψ !₂[z.re, -z.im, 0] := by
  simp [boundaryPlane, Canon.CassonHeegaard.IsSideChart.plane]

variable [T2Space M]

variable {g : ℕ} (hs : Canon.IsHeegaardSplitting g H₁ H₂)
include hs

/-- The surface less a point is path connected and carries all loops. -/
theorem pathConnectedSpace_compl [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (y : ↥(H₁ ∩ H₂)) :
    PathConnectedSpace ({y}ᶜ : Set ↥(H₁ ∩ H₂)) ∧ ∀ x : ({y}ᶜ : Set ↥(H₁ ∩ H₂)),
      Surjective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂))) x) := by
  have hS := Canon.CassonHeegaard.isClosedTopologicalManifold_inter o.toOther hs
  have hY := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hS.interior_eq_univ
  have := hY.locallyPathConnectedSpace
  have := isPathConnected_iff_pathConnectedSpace.1 hs.isPathConnected_inter
  obtain ⟨h1, h2⟩ := Canon.isPathConnected_compl_point_and_surjective
    (hS.interior_eq_univ ▸ mem_univ y : y ∈ Canon.manifoldInterior 2 ↥(H₁ ∩ H₂))
  exact ⟨isPathConnected_iff_pathConnectedSpace.1 h1, h2⟩

end Bridge
