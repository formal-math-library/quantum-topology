/-
The ends of the ribbons and the parametrisation of the boundary of decorated cobordisms.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The boundary of decorated cobordisms

Two remarks of the source on decorated cobordisms.

* In Figure 1 a ribbon that runs from one surface to the other ends at two points of the same sign,
  and a ribbon that comes back to its surface ends at a positive and a negative point.  This holds
  for every ribbon of a graph in a bordism of decorated surfaces.
* Up to diffeomorphism a decorated cobordism depends on the parametrisation of its boundary only up
  to isotopy.

## Main results

* `Checks.CGPState.exists_marks_of_isFree`: the signs at the two ends of a ribbon.
* `Checks.CGPState.relabelOut_isDiffeomorphic_of_isotopy`: isotopic parametrisations of the outgoing
  end.
-/

open AlgebraicTopology BordismB CGP RibbonGraphB Set
open scoped Manifold ContDiff

namespace Checks.CGPState

variable {r : ℕ} [NeZero r] {E S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- **The signs of Figure 1.**  A ribbon whose two ends are free joins two marked points of its
colour.  They have the same sign when they lie on different surfaces, the incoming one on the left
and the outgoing one on the right, and different signs when they lie on the same surface. -/
theorem exists_marks_of_isFree (T : CobordismGraph (S := S) (S' := S') W)
    (ρ : Fin T.diagram.graph.ribbons) (hρ : ∀ e, T.diagram.graph.IsFree (ρ, e)) :
    ∃ p : Bool → MarkedPoint r S.surface ⊕ MarkedPoint r S'.surface,
      (∀ e, Sum.elim (· ∈ S.marks) (· ∈ S'.marks) (p e)) ∧
      (∀ e, Sum.elim MarkedPoint.colour MarkedPoint.colour (p e) = T.diagram.colouring.ribbon ρ) ∧
      (Sum.elim MarkedPoint.positive MarkedPoint.positive (p false) =
          Sum.elim MarkedPoint.positive MarkedPoint.positive (p true) ↔
        (p false).isLeft ≠ (p true).isLeft) := by
  have h : ∀ e, ∃ q : MarkedPoint r S.surface ⊕ MarkedPoint r S'.surface,
      Sum.elim (· ∈ S.marks) (· ∈ S'.marks) q ∧
      Sum.elim MarkedPoint.colour MarkedPoint.colour q = T.diagram.colouring.ribbon ρ ∧
      Sum.elim MarkedPoint.positive MarkedPoint.positive q =
        T.diagram.graph.upward (ρ, e) !q.isLeft := fun e => by
    obtain ⟨top, a, ha, hc, hd, -⟩ := T.diagram.free_end (ρ, e) (hρ e)
    cases top
    · obtain ⟨p, hp, _, hpa⟩ := T.bottom_end a ha
      exact ⟨Sum.inl p, hp, (hc.trans hpa.1).symm, hpa.2.1.symm.trans hd⟩
    · obtain ⟨p, hp, _, hpa⟩ := T.top_end a ha
      exact ⟨Sum.inr p, hp, (hc.trans hpa.1).symm, hpa.2.1.symm.trans hd⟩
  choose p hm hc hs using h
  refine ⟨p, hm, hc, ?_⟩
  rw [hs, hs]
  cases (p false).isLeft <;> cases (p true).isLeft <;> cases hd : T.diagram.graph.dir ρ <;>
    simp [RibbonGraphB.upward, hd]

/-- **Isotopic parametrisations give diffeomorphic cobordisms.**  Let `H` be a smooth family of
diffeomorphisms of the surface of `S`, with `H 0 = id`, which fixes the base points and the marked
points with the rays of their framing vectors, and whose end keeps the framing vectors.  A
decorated cobordism `W` to `S` is diffeomorphic to `W` with its outgoing end read through `H 1`. -/
theorem relabelOut_isDiffeomorphic_of_isotopy (W : DecoratedCobordism E S)
    (H : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.surface.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) (hfix : ∀ t, ∀ p ∈ S.marks, H t p.pt = p.pt)
    (hray : ∀ t, ∀ p ∈ S.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) (H t) p.pt p.vec = c • p.vec)
    (hbase : ∀ t i, H t (S.base i) = S.base i)
    (ho : S.surface.orientation.Preserves S.surface.orientation (H 1))
    (hm : MarkedPoint.map (H 1) '' S.marks = S.marks) (hb : ∀ i, H 1 (S.base i) ∈ range S.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (H 1)
      S.cohomologyClass S.cohomologyClass) :
    (W.relabelOut (H 1) ho hm hb hc).IsDiffeomorphic W := by
  obtain ⟨I, hI, hunit⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right S
  obtain ⟨M, hM, hglue⟩ :=
    DecoratedCobordism.exists_isGluing_isMappingCylinder (H 1) ho hm hb hc
  have hI' : I.IsMappingCylinder (H 1) := by
    have h := hI.trans_isotopy H hH h0 hfix hray (Or.inl hbase)
    rwa [Diffeomorph.refl_trans] at h
  have hL : S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨H 1, (H 1).continuous⟩) =
      S.lagrangian := by
    have hcont : Continuous fun p : unitInterval × S.surface.carrier => H p.1 p.2 :=
      hH.continuous.comp (by fun_prop : Continuous fun p : unitInterval × S.surface.carrier =>
        ((p.1 : ℝ), p.2))
    have hhom : (ContinuousMap.id S.surface.carrier).Homotopic ⟨H 1, (H 1).continuous⟩ :=
      ⟨⟨⟨_, hcont⟩, fun x => h0 x, fun x => rfl⟩⟩
    rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hhom, singularCohomologyB.map_id,
      Submodule.map_id]
  have h := ((hglue E W).2 hL).isDiffeomorphic_congr
    (DecoratedCobordism.IsDiffeomorphic.refl W) (hM.isDiffeomorphic hI') (hunit E W)
  have h' := h.relabelOut (H 1) ho hm hb hc
  rw [W.relabelOut_symm_relabelOut ho hm hb hc] at h'
  exact h'.symm

end Checks.CGPState
