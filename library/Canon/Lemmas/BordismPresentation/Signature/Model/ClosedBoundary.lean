/-
The boundary of a fundamental cycle of the bounding 3-manifold of a 1-morphism.
-/
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surjective
import Canon.Lemmas.BordismPresentation.Signature.Model.BubbleLines
import Canon.Lemmas.Manifold.FundamentalCycleMaps

/-!
# The oriented boundary of a bounding 3-manifold

The bounding 3-manifold of a 1-morphism has the closed-up surface as its outgoing boundary.  So
the boundary of a fundamental cycle for the opposite orientation is minus a fundamental cycle of
the closed-up surface, and the surface is the whole boundary.

## Main results

* `BordismPresentation.Signature.exists_boundaryHomeomorph`.
* `BordismPresentation.Signature.isFundamentalCycle_closed_of_boundary`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB BordismB.CSig Function Set
open BordismPresentation.Generation BordismPresentation.SignatureLayer

noncomputable section

namespace BordismPresentation.Signature

variable {A B : Obj}

/-- The closed-up surface is the boundary of the bounding 3-manifold. -/
theorem exists_boundaryHomeomorph (g : Hom A B) :
    ∃ k : g.closed.carrier ≃ₜ ↥(((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier),
      ∀ p, (k p : g.bounding.carrier) = g.boundaryIncl p := by
  have : IsEmpty (BordismB.cylinder (ClosedOrientedManifold.empty 1)).carrier :=
    isEmpty_cylinder_carrier _
  have hmem : ∀ p, g.boundaryIncl p ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier :=
    fun p => by
      rw [g.bounding.boundary_eq]
      exact Or.inl (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  let f : g.closed.carrier → ↥(((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier) :=
    fun p => ⟨g.boundaryIncl p, hmem p⟩
  have hf : Bijective f := by
    refine ⟨fun p q e => congrArg Prod.snd
      (g.bounding.injective_targetCollar (congrArg Subtype.val e)), ?_⟩
    rintro ⟨w, hw⟩
    rw [g.bounding.boundary_eq] at hw
    rcases hw with (⟨p, -, -⟩ | ⟨⟨t, p⟩, ht, e⟩) | ⟨p, -, -⟩ | ⟨p, -, -⟩
    · exact (p.2 : Empty).elim
    · obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext (ht.trans (by simp))
      exact ⟨p, Subtype.ext e⟩
    · exact isEmptyElim p.2
    · exact isEmptyElim p.2
  have hc : Continuous f := (boundaryMap g).continuous.subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf), fun p => rfl⟩

/-- **The boundary of the opposite orientation** is minus a fundamental cycle of the closed-up
surface. -/
theorem isFundamentalCycle_closed_of_boundary (g : Hom A B)
    {zF : singularChain g.bounding.carrier (2 + 1)}
    (hzF : Manifold.IsFundamentalCycle (-g.bounding.orientation) zF)
    {σ : singularChain g.closed.carrier 2}
    (hσ : singularChainPush 2 (boundaryMap g) σ =
      singularChainBoundary g.bounding.carrier (2 + 1) zF) :
    Manifold.IsFundamentalCycle g.closed.orientation (-σ) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨W, Φ, hΦ, -, hout⟩ := exists_bordism_diffeomorph g.bounding
  let c : C(g.bounding.carrier, W.carrier) := ⟨Φ, Φ.continuous⟩
  let e : C(g.closed.carrier, (toSurface g.closed).carrier) :=
    ⟨surfaceEquiv g.closed, (surfaceEquiv g.closed).continuous⟩
  have : IsManifold (𝓡∂ (2 + 1)) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hw : Manifold.IsFundamentalCycle (-W.orientation) (singularChainPush (2 + 1) c zF) := by
    refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin, ?_, fun x' hx' => ?_⟩
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ c
        (fun x hx => ((Φ.isLocalDiffeomorph x).isBoundaryPoint_iff h0).1 hx) hzF.2.1
    · obtain ⟨x, rfl⟩ := Φ.surjective x'
      have hx : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint x :=
        ((Φ.isLocalDiffeomorph x).isInteriorPoint_iff h0).2 hx'
      exact Manifold.IsLocalCycleAt.push hzF.1 c hx hx' (Φ.mdifferentiable h0 x)
        ((Manifold.Orientation.preserves_neg_neg_iff.2 hΦ) x) (fun y hy => Φ.injective hy)
        ((Manifold.isFundamentalCycle_iff.1 hzF).2.2 x hx)
  have he : W.outEnd.comp e = c.comp (boundaryMap g) := ContinuousMap.ext fun p => by
    show W.outCollar (Manifold.halfLineMk 0, surfaceEquiv g.closed p) = _
    rw [hout]
    exact congrArg (fun q => Φ (g.bounding.targetCollar (Manifold.halfLineMk 0, q)))
      ((surfaceEquiv g.closed).symm_apply_apply p)
  have hy : Manifold.IsFundamentalCycle (toSurface g.closed).orientation
      (-singularChainPush 2 e σ) := by
    refine W.reverse.isFundamentalCycle_of_boundary_eq hw (b := 0) (Submodule.zero_mem _) ?_
    show singularChainBoundary W.carrier (2 + 1) (singularChainPush (2 + 1) c zF) =
      0 - singularChainPush 2 W.outEnd (-singularChainPush 2 e σ)
    rw [singularChainBoundary_singularChainPush, ← hσ, map_neg, zero_sub, neg_neg,
      ← singularChainPush_comp, ← singularChainPush_comp, he]
  let d : C((toSurface g.closed).carrier, g.closed.carrier) :=
    ⟨(surfaceEquiv g.closed).symm, (surfaceEquiv g.closed).symm.continuous⟩
  have hd : singularChainPush 2 d (-singularChainPush 2 e σ) = -σ := by
    rw [map_neg, ← singularChainPush_comp, show d.comp e = ContinuousMap.id _ from
      ContinuousMap.ext (surfaceEquiv g.closed).symm_apply_apply]
    exact congrArg Neg.neg Finsupp.mapDomain_id
  rw [← hd]
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin, ?_, fun x' hx' => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ d (fun x hx =>
      ((((surfaceEquiv g.closed).symm).isLocalDiffeomorph x).isBoundaryPoint_iff h0).1 hx) hy.2.1
  · obtain ⟨x, rfl⟩ := (surfaceEquiv g.closed).symm.surjective x'
    have hx := (((surfaceEquiv g.closed).symm.isLocalDiffeomorph x).isInteriorPoint_iff h0).2 hx'
    exact Manifold.IsLocalCycleAt.push hy.1 d hx hx' ((surfaceEquiv g.closed).symm.mdifferentiable
      h0 x) (preserves_surfaceEquiv_symm g.closed x)
      (fun y hy' => (surfaceEquiv g.closed).symm.injective hy')
      ((Manifold.isFundamentalCycle_iff.1 hy).2.2 x hx)

end BordismPresentation.Signature
