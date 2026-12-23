/-
Mapping cylinders glued before cobordisms over which their diffeomorphisms extend.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.DGGPR.StateSpace.Proofs.Twists.CollarAdjust

/-!
# Mapping cylinders before cobordisms

If a diffeomorphism of the incoming end of a cobordism extends to a diffeomorphism onto another
one which carries one graph onto the other, then gluing its mapping cylinder before the second
gives the first, up to the weight.  The weight of the gluing depends on the bordism, the
Lagrangian subspaces and the weights only, so it is the same for all graphs.

For cofillings it is enough that the boundary is respected, and the collars over a neighbourhood
of the marked points.

## Main results

* `FieldTheoryResults.DGGPR.isDiffeomorphic_precomposed_of_extends`.
* `FieldTheoryResults.DGGPR.isDiffeomorphic_precomposed_of_boundary`.
* `FieldTheoryResults.DGGPR.weight_precomposed_eq`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}

/-- **A diffeomorphism which extends over a cobordism from the surface**: gluing its mapping
cylinder before the cobordism gives the preimage, with some weight. -/
theorem isDiffeomorphic_precomposed_of_extends {M : DecoratedCobordism S R}
    {N : DecoratedCobordism T R}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f) {X : DecoratedCobordism S R} (hX : A.IsGluing N X)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves N.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = N.toBordismB.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = N.toBordismB.outCollar p)
    (hfig : M.graph.figure.map ψ = N.graph.figure) :
    ({ X with weight := M.weight } : DecoratedCobordism S R).IsDiffeomorphic M := by
  classical
  obtain ⟨L, hL, g, rfl⟩ := exists_surfaceIso_withLagrangian f hf hm
  obtain ⟨n, hn⟩ := hX.exists_retarget 0 N.weight L hL T.lagrangian T.isLagrangian R.lagrangian
    R.isLagrangian
  obtain ⟨χ, hχ, hχfig, -⟩ :=
    (hA.retarget L hL T.lagrangian T.isLagrangian).gluing_left hn
  have hψ' : CGP.IsBordismEquiv (M := S.surface) (N := R.surface) M.toBordismB
      ((N.retarget T.lagrangian T.isLagrangian R.lagrangian R.isLagrangian N.weight).relabelIn
        g).toBordismB ψ := ⟨hψ, hin, hout⟩
  refine ⟨χ.trans ψ.symm, CGP.IsBordismEquiv.trans hχ hψ'.symm, ?_, rfl⟩
  show _ = M.graph.figure
  have h := congrArg (BordismFigure.map ψ.symm) hfig
  rw [BordismFigure.map_map_eq ψ ψ.symm _ (ψ.mdifferentiable (by simp))
    (ψ.symm.mdifferentiable (by simp))] at h
  refine ((BordismFigure.map_map_eq χ ψ.symm _ (χ.mdifferentiable (by simp))
    (ψ.symm.mdifferentiable (by simp))).symm).trans
      ((congrArg (BordismFigure.map ψ.symm) hχfig).trans (h.symm.trans ?_))
  rw [show (ψ.symm ∘ ψ : M.toBordismB.carrier → M.toBordismB.carrier) = id from
    funext ψ.symm_apply_apply]
  refine Prod.ext ?_ (image_id _)
  change (fun z => _) '' M.graph.figure.1 = M.graph.figure.1
  convert image_id M.graph.figure.1 using 2
  simp only [mfderiv_id]
  rfl

/-- **A diffeomorphism which extends over a cofilling up to collars**: if the graph lies in a
closed set off the boundary and in the collar over a set where the collars are respected, gluing
its mapping cylinder before the cofilling gives the preimage, with some weight. -/
theorem isDiffeomorphic_precomposed_of_boundary
    {M : DecoratedCobordism S (DecoratedSurface.empty : DecoratedSurface C)}
    {N : DecoratedCobordism T DecoratedSurface.empty}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f) {X : DecoratedCobordism S DecoratedSurface.empty}
    (hX : A.IsGluing N X)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves N.toBordismB.orientation ψ)
    (hbd : ∀ y, ψ (M.toBordismB.inEnd y) = N.toBordismB.inEnd (f y))
    {B : Set T.surface.carrier} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, f p.2 ∈ B →
      Manifold.halfLineCoord p.1 < ε₀ →
      ψ (M.toBordismB.inCollar p) = N.toBordismB.inCollar (p.1, f p.2))
    {K : Set N.toBordismB.carrier} (hK : IsClosed K)
    (hKin : Disjoint K (range N.toBordismB.inEnd))
    (hpts : ∀ z ∈ M.graph.figure.1,
      ψ z.1 ∈ K ∪ N.toBordismB.inCollar '' (univ ×ˢ interior B))
    (hsq : ∀ w ∈ M.graph.figure.2, ∀ q, ψ (w.1 q) ∈ K)
    (hfig : M.graph.figure.map ψ = N.graph.figure) :
    ({ X with weight := M.weight } : DecoratedCobordism S
      DecoratedSurface.empty).IsDiffeomorphic M := by
  let c := fun p : EuclideanHalfSpace 1 × T.surface.carrier =>
    ψ (M.toBordismB.inCollar (p.1, f.symm p.2))
  obtain ⟨Φ, hΦ, ⟨ε, hε, hnear⟩, hfix⟩ := exists_diffeomorph_adjusting_collar (c := c)
    (c' := N.toBordismB.inCollar)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) N.toBordismB.carrier
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) _
        ((Diffeomorph.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞) f.symm)
          |>.isLocalDiffeomorph p)
        (M.toBordismB.isLocalDiffeomorph_inCollar _)) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp (M.toBordismB.injective_inCollar.comp
      (Function.injective_id.prodMap f.symm.injective)))
    N.toBordismB.isLocalDiffeomorph_inCollar N.toBordismB.injective_inCollar
    (fun x => (hbd (f.symm x)).trans (by rw [f.apply_symm_apply]; rfl)) hε₀
    (fun p hp hs => (hB (p.1, f.symm p.2) (by rwa [f.apply_symm_apply]) hs).trans
      (by rw [f.apply_symm_apply]))
    N.toBordismB.preserves_inCollar hK fun x hx => Set.disjoint_left.1 hKin hx ⟨x, rfl⟩
  refine isDiffeomorphic_precomposed_of_extends hf hm hA hX (ψ.trans Φ)
    (hψ.diffeomorph_trans hΦ) ⟨ε, hε, fun p hp => ?_⟩
    ⟨1, one_pos, fun p _ => (IsEmpty.false p.2).elim⟩ ?_
  · show Φ (ψ (M.toBordismB.inCollar p)) = _
    rw [← hnear (p.1, f p.2) hp]
    simp only [c, f.symm_apply_apply]
  · rw [← hfig]
    refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
    · have h : (Φ ∘ ψ : M.toBordismB.carrier → N.toBordismB.carrier) =ᶠ[nhds z.1] ψ :=
        (hfix _ (hpts z hz)).comp_tendsto (ψ.continuous.tendsto _)
      have h' : (ψ.trans Φ : M.toBordismB.carrier → N.toBordismB.carrier) =ᶠ[nhds z.1] ψ := h
      simp only [h'.mfderiv_eq]
      exact Sigma.ext h'.eq_of_nhds (by rfl)
    · exact Prod.ext (funext fun q => (hfix _ (Or.inl (hsq w hw q))).eq_of_nhds) rfl

/-- **The weight of a mapping cylinder glued before a cobordism** is the same for all graphs in
the cobordism. -/
theorem weight_precomposed_eq {A : DecoratedCobordism S T} {W : BordismB T.surface R.surface}
    {G G' : CobordismGraph (S := T) (S' := R) W} {n : ℤ} {X X' : DecoratedCobordism S R}
    (h : A.IsGluing ⟨W, G, n⟩ X) (h' : A.IsGluing ⟨W, G', n⟩ X') : X.weight = X'.weight := by
  obtain ⟨j₁, j₂, -, -, -, -, β, hβ, hw⟩ := h
  obtain ⟨j₁', j₂', -, -, -, -, β', hβ', hw'⟩ := h'
  obtain rfl : β = β' := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ hβ'
  exact hw.trans hw'.symm

end FieldTheoryResults.DGGPR

end
