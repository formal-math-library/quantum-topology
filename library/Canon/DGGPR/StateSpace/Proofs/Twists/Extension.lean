/-
Diffeomorphisms of a surface which extend over a cobordism, for decorated surfaces.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.DGGPR.StateSpace.Proofs.Twists.Collar

/-!
# Mapping cylinders of diffeomorphisms which extend over a cobordism

If a diffeomorphism of the outgoing end of a cobordism extends to a diffeomorphism onto another
one which respects the collars and carries one graph onto the other, then gluing its mapping
cylinder to the first cobordism gives the second, up to the weight.

For fillings it is enough that the boundary is respected, and the collars over a neighbourhood
of the marked points.

## Main results

* `FieldTheoryResults.DGGPR.isDiffeomorphic_gluing_of_extends`.
* `FieldTheoryResults.DGGPR.isDiffeomorphic_gluing_of_boundary`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}

/-- **A diffeomorphism which extends over a cobordism**: gluing its mapping cylinder to the
cobordism gives the image, with some weight. -/
theorem isDiffeomorphic_gluing_of_extends {M : DecoratedCobordism R S}
    {N : DecoratedCobordism R T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f) {X : DecoratedCobordism R T} (hX : M.IsGluing A X)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves N.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = N.toBordismB.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = N.toBordismB.outCollar (p.1, f p.2))
    (hfig : M.graph.figure.map ψ = N.graph.figure) :
    ({ X with weight := N.weight } : DecoratedCobordism R T).IsDiffeomorphic N := by
  classical
  obtain ⟨L, hL, g, rfl⟩ := exists_surfaceIso_withLagrangian f hf hm
  obtain ⟨n, hn⟩ := hX.exists_retarget M.weight 0 R.lagrangian R.isLagrangian L hL T.lagrangian
    T.isLagrangian
  obtain ⟨χ, hχ, hχfig, -⟩ :=
    (hA.retarget L hL T.lagrangian T.isLagrangian).gluing_right hn
  obtain ⟨δ, hδ, hψout⟩ := hout
  have hψ' : CGP.IsBordismEquiv (M := R.surface) (N := T.surface)
      ((M.retarget R.lagrangian R.isLagrangian L hL M.weight).relabelOut g).toBordismB
      N.toBordismB ψ := ⟨hψ, hin, δ, hδ, fun p hp => ?_⟩
  · refine ⟨χ.trans ψ, CGP.IsBordismEquiv.trans hχ hψ', ?_, rfl⟩
    show _ = N.graph.figure
    rw [← hfig]
    exact ((BordismFigure.map_map_eq χ ψ _ (χ.mdifferentiable (by simp))
      (ψ.mdifferentiable (by simp))).symm).trans (congrArg (BordismFigure.map ψ) hχfig)
  · refine (hψout (p.1, g.toDiffeomorph.symm p.2) hp).trans ?_
    exact congrArg (fun x => N.toBordismB.outCollar (p.1, x)) (g.toDiffeomorph.apply_symm_apply p.2)

/-- **A diffeomorphism which extends over a filling up to collars**: if the graph lies in a
closed set off the boundary and in the collar over a set where the collars are respected, gluing
its mapping cylinder gives the image of the filling, with some weight. -/
theorem isDiffeomorphic_gluing_of_boundary
    {M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) S}
    {N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f) {X : DecoratedCobordism DecoratedSurface.empty T}
    (hX : M.IsGluing A X)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves N.toBordismB.orientation ψ)
    (hbd : ∀ y, ψ (M.toBordismB.outEnd y) = N.toBordismB.outEnd (f y))
    {B : Set T.surface.carrier} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, f p.2 ∈ B →
      Manifold.halfLineCoord p.1 < ε₀ →
      ψ (M.toBordismB.outCollar p) = N.toBordismB.outCollar (p.1, f p.2))
    {K : Set N.toBordismB.carrier} (hK : IsClosed K)
    (hKout : Disjoint K (range N.toBordismB.outEnd))
    (hpts : ∀ z ∈ M.graph.figure.1,
      ψ z.1 ∈ K ∪ N.toBordismB.outCollar '' (univ ×ˢ interior B))
    (hsq : ∀ w ∈ M.graph.figure.2, ∀ q, ψ (w.1 q) ∈ K)
    (hfig : M.graph.figure.map ψ = N.graph.figure) :
    ({ X with weight := N.weight } : DecoratedCobordism DecoratedSurface.empty
      T).IsDiffeomorphic N := by
  obtain ⟨Φ, hΦ, hΦout, hΦeq⟩ := exists_diffeomorph_respecting_collars ψ hψ f hbd hε₀ hB hK hKout
  refine isDiffeomorphic_gluing_of_extends hf hm hA hX Φ hΦ
    ⟨1, one_pos, fun p _ => (IsEmpty.false p.2).elim⟩ hΦout ?_
  rw [← hfig]
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
  · have h := hΦeq z.1 (hpts z hz)
    simp only [h.mfderiv_eq]
    exact Sigma.ext h.eq_of_nhds (by rfl)
  · exact Prod.ext (funext fun q => (hΦeq _ (Or.inl (hsq w hw q))).eq_of_nhds) rfl

end FieldTheoryResults.DGGPR

end
