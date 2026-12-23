/-
Relabelling one piece of a disjoint union of decorated cobordisms, and gluing with the mapping
cylinders of one diffeomorphism.
-/
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.UnionCongr

/-!
# Relabelled pieces of disjoint unions

Reading the outgoing end of the first piece of a disjoint union through a diffeomorphism gives a
disjoint union with that part of the outgoing end read through it.  A gluing with a mapping
cylinder of a diffeomorphism is a gluing with every other one.

## Main results

* `CGP.DecoratedCobordism.IsDisjointUnion.relabelOut_left`: relabelling the first piece.
* `CGP.DecoratedCobordism.IsGluing.congr_isMappingCylinder`: changing the mapping cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r]

/-- A gluing with one mapping cylinder of a diffeomorphism is a gluing with every other one. -/
theorem IsGluing.congr_isMappingCylinder {E S S' : DecoratedSurface r}
    {W : DecoratedCobordism E S} {M M' : DecoratedCobordism S S'} {Y : DecoratedCobordism E S'}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (h : W.IsGluing M Y)
    (hM : M.IsMappingCylinder f) (hM' : M'.IsMappingCylinder f) : W.IsGluing M' Y := by
  obtain ⟨θ, hθ, hs, hc, hw⟩ := hM'.isDiffeomorphic hM
  exact h.congr_right hθ (map_figure_eq_of_isSame hs hM'.figure_snd) hc hw

variable {S₁ S₁' T₁ S₂ S₂' : DecoratedSurface r} {M₁ : DecoratedCobordism S₁ S₁'}
  {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}

/-- If `X` is a disjoint union of `M₁` and `M₂`, then `X` with its outgoing end read through a
diffeomorphism which is `g` on the first piece and the identity on the second is a disjoint union
of `M₁`, read through `g`, and `M₂`. -/
theorem IsDisjointUnion.relabelOut_left (hX : M₁.IsDisjointUnion M₂ X)
    (g : T₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₁'.surface.carrier)
    (hg : T₁.surface.orientation.Preserves S₁'.surface.orientation g)
    (hgm : MarkedPoint.map g '' T₁.marks = S₁'.marks)
    (hgb : ∀ i, g (T₁.base i) ∈ range S₁'.base)
    (hgc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      T₁.cohomologyClass S₁'.cohomologyClass)
    (h : (T₁.sum S₂').surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S₁'.sum S₂').surface.carrier)
    (hl : ∀ x, h (Sum.inl x) = Sum.inl (g x)) (hr : ∀ y, h (Sum.inr y) = Sum.inr y)
    (hh : (T₁.sum S₂').surface.orientation.Preserves (S₁'.sum S₂').surface.orientation h)
    (hhm : MarkedPoint.map h '' (T₁.sum S₂').marks = (S₁'.sum S₂').marks)
    (hhb : ∀ i, h ((T₁.sum S₂').base i) ∈ range (S₁'.sum S₂').base)
    (hhc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 h
      (T₁.sum S₂').cohomologyClass (S₁'.sum S₂').cohomologyClass) :
    (M₁.relabelOut g hg hgm hgb hgc).IsDisjointUnion M₂ (X.relabelOut h hh hhm hhb hhc) := by
  obtain ⟨ψ, ⟨hψ, hin, ε, hε, hout⟩, hf₁, hf₂, hc₁, hc₂, hw⟩ := hX
  have hX' : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      X.cohomologyClass (X.relabelOut h hh hhm hhb hhc).cohomologyClass := by
    have hi : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        (X.relabelOut h hh hhm hhb hhc).cohomologyClass X.cohomologyClass :=
      ⟨X.relabelOutCompl h hh hhm, X.mapsTo_relabelOutCompl h hh hhm hhb, fun _ => rfl, rfl⟩
    refine hi.symm continuous_id (fun _ => rfl)
      (fun y hy h' => hy ((X.support_relabelOutGraph h hh hhm).le h')) ?_
    rintro y (⟨x, hx, hxy⟩ | ⟨_, ⟨i, rfl⟩, hy⟩)
    · exact Or.inl ⟨x, hx, hxy⟩
    · exact Or.inr ⟨h.symm ((S₁'.sum S₂').base i), DecoratedSurface.symm_base_mem_range hhb i,
        (congrArg X.toBordismB.outEnd (h.apply_symm_apply _)).trans hy⟩
  have hM₁ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      (M₁.relabelOut g hg hgm hgb hgc).cohomologyClass M₁.cohomologyClass :=
    ⟨M₁.relabelOutCompl g hg hgm, M₁.mapsTo_relabelOutCompl g hg hgm hgb, fun _ => rfl, rfl⟩
  refine ⟨ψ, ⟨hψ, hin, ε, hε, ?_⟩, hf₁, hf₂, (hM₁.trans hc₁).trans hX', hc₂.trans hX', hw⟩
  rintro ⟨t, x | y⟩ hp
  · exact (hout (t, Sum.inl (g x)) hp).trans
      (congrArg (fun z => X.toBordismB.outCollar (t, z)) (hl x).symm)
  · exact (hout (t, Sum.inr y) hp).trans
      (congrArg (fun z => X.toBordismB.outCollar (t, z)) (hr y).symm)

end CGP.DecoratedCobordism
