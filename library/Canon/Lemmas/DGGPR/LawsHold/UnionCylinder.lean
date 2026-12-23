/-
Mapping cylinders of disjoint unions of isomorphisms of decorated surfaces coloured by a category.
-/
import Canon.Lemmas.Bordism.CylinderSum
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.LawsHold.UnionCongr
import Canon.Lemmas.DGGPR.Universal.SurfaceIso

/-!
# Mapping cylinders of disjoint unions

A mapping cylinder of `g ⊔ h` is a disjoint union of a mapping cylinder of `g` and one of `h`, so
it is diffeomorphic to every such union.

## Main results

* `DGGPR.DecoratedCobordism.IsMappingCylinder.isDisjointUnion`.
* `DGGPR.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic_cylinder`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over a disjoint union are those over the two summands. -/
theorem verticalFigure_sum (S T : DecoratedSurface C) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → (S.sum T).surface.carrier → X) :
    (verticalFigure (S.sum T) j).1 =
      (verticalFigure S (fun t x => j t (Sum.inl x))).1 ∪
        (verticalFigure T (fun t x => j t (Sum.inr x))).1 := by
  have hl : ∀ (q : MarkedPoint C S.surface) (t : ℝ),
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x : S.surface.carrier => j t (Sum.inl x)) q.pt =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) (Sum.inl q.pt) :=
    fun q t => Manifold.mfderiv_comp_inl (j t) q.pt
  have hr : ∀ (q : MarkedPoint C T.surface) (t : ℝ),
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x : T.surface.carrier => j t (Sum.inr x)) q.pt =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) (Sum.inr q.pt) :=
    fun q t => Manifold.mfderiv_comp_inr (j t) q.pt
  ext z
  constructor
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp
    · refine Or.inl ⟨q, hq, t, ht, a, ha, b, hb, c, ?_⟩
      refine figurePoint_ext rfl rfl ?_ _
      rw [hl]
      rfl
    · refine Or.inr ⟨q, hq, t, ht, a, ha, b, hb, c, ?_⟩
      refine figurePoint_ext rfl rfl ?_ _
      rw [hr]
      rfl
  · rintro (⟨q, hq, t, ht, a, ha, b, hb, c, rfl⟩ | ⟨q, hq, t, ht, a, ha, b, hb, c, rfl⟩)
    · refine ⟨q.inl, Or.inl ⟨q, hq, rfl⟩, t, ht, a, ha, b, hb, c, ?_⟩
      refine figurePoint_ext rfl rfl ?_ _
      rw [hl]
      rfl
    · refine ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, t, ht, a, ha, b, hb, c, ?_⟩
      refine figurePoint_ext rfl rfl ?_ _
      rw [hr]
      rfl

namespace DecoratedCobordism

variable {S T S' T' : DecoratedSurface C}

/-- **A mapping cylinder of `f ⊔ g` is a disjoint union** of every mapping cylinder of `f` and
every mapping cylinder of `g`. -/
theorem IsMappingCylinder.isDisjointUnion
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    {A : DecoratedCobordism S T} {B : DecoratedCobordism S' T'}
    {Y : DecoratedCobordism (S.sum S') (T.sum T')} (hA : A.IsMappingCylinder f)
    (hB : B.IsMappingCylinder g)
    (hY : Y.IsMappingCylinder (ClosedOrientedManifold.sumCongr f g)) :
    A.IsDisjointUnion B Y := by
  obtain ⟨ψ, hψ, hfA, hwA⟩ := hA
  obtain ⟨ψ', hψ', hfB, hwB⟩ := hB
  obtain ⟨χ, hχ, hfY, hwY⟩ := hY
  have hχ' : CGP.IsCylinderMap Y.toBordismB (Sum.map f g) χ := hχ
  obtain ⟨Ψ, hΨ, hl, hr⟩ := CGP.IsCylinderMap.exists_sum (V := Y.toBordismB) hψ hψ' hχ'
  have hl' : ∀ x : A.toBordismB.carrier, Ψ (Sum.inl x) = χ.symm ((ψ x).1, Sum.inl (ψ x).2) :=
    fun x => χ.injective ((hl x).trans (χ.apply_symm_apply _).symm)
  have hr' : ∀ x : B.toBordismB.carrier, Ψ (Sum.inr x) = χ.symm ((ψ' x).1, Sum.inr (ψ' x).2) :=
    fun x => χ.injective ((hr x).trans (χ.apply_symm_apply _).symm)
  have hfigl : A.graph.figure.map (Ψ ∘ Sum.inl) = verticalFigure T
      (fun t x => χ.symm (projIcc (0 : ℝ) 1 zero_le_one t, Sum.inl x)) := by
    rw [hfA, verticalFigure_map]
    · refine congrArg (verticalFigure T) (funext fun t => funext fun x => ?_)
      refine (hl' _).trans ?_
      rw [Diffeomorph.apply_symm_apply]
    · exact fun p _ t _ =>
        (Manifold.mdifferentiableAt_comp_inl Ψ _).2 (Ψ.mdifferentiable (by simp) _)
    · exact fun t ht x => (ψ.symm.contMDiff.contMDiffAt.comp (t, x)
        (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp)
    · intro t ht x
      exact ((Manifold.mdifferentiableAt_comp_inl Ψ _).2 (Ψ.mdifferentiable (by simp) _)).comp
        (t, x) ((ψ.symm.contMDiff.contMDiffAt.comp (t, x)
          (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp))
  have hfigr : B.graph.figure.map (Ψ ∘ Sum.inr) = verticalFigure T'
      (fun t x => χ.symm (projIcc (0 : ℝ) 1 zero_le_one t, Sum.inr x)) := by
    rw [hfB, verticalFigure_map]
    · refine congrArg (verticalFigure T') (funext fun t => funext fun x => ?_)
      refine (hr' _).trans ?_
      rw [Diffeomorph.apply_symm_apply]
    · exact fun p _ t _ =>
        (Manifold.mdifferentiableAt_comp_inr Ψ _).2 (Ψ.mdifferentiable (by simp) _)
    · exact fun t ht x => (ψ'.symm.contMDiff.contMDiffAt.comp (t, x)
        (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp)
    · intro t ht x
      exact ((Manifold.mdifferentiableAt_comp_inr Ψ _).2 (Ψ.mdifferentiable (by simp) _)).comp
        (t, x) ((ψ'.symm.contMDiff.contMDiffAt.comp (t, x)
          (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp))
  refine ⟨Ψ, hΨ, ?_, ?_, by rw [hwY, hwA, hwB, add_zero]⟩
  · rw [hfY, hfigl, hfigr]
    exact verticalFigure_sum T T' _
  · rw [hfY, hfigl, hfigr]
    exact (union_self _).symm

/-- **Mapping cylinders add**: a disjoint union of mapping cylinders of two isomorphisms is
diffeomorphic to every mapping cylinder of their disjoint union. -/
theorem IsDisjointUnion.isDiffeomorphic_cylinder {g : SurfaceIso S T} {h : SurfaceIso S' T'}
    {A : DecoratedCobordism S T} {B : DecoratedCobordism S' T'}
    {U Y : DecoratedCobordism (S.sum S') (T.sum T')}
    (hU : A.IsDisjointUnion B U) (hA : A.IsMappingCylinder g.toDiffeomorph)
    (hB : B.IsMappingCylinder h.toDiffeomorph)
    (hY : Y.IsMappingCylinder (g.sumCongr h).toDiffeomorph) : U.IsDiffeomorphic Y :=
  hU.isDiffeomorphic_congr (isDiffeomorphic_refl A) (isDiffeomorphic_refl B)
    (hA.isDisjointUnion hB hY)

end DecoratedCobordism

end DGGPR

end
