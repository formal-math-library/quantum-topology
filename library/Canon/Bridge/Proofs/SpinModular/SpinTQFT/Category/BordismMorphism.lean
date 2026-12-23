/-
The morphisms of spin bordisms in the category of spin surfaces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.BentFrames
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Category
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CylinderPostcomp
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfMappingCylinder
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordismSum
import Canon.Lemmas.SpinTQFT.Rigid.SpinGluing

/-!
# Morphisms of spin bordisms

A spin bordism gives a morphism of the category of spin surfaces: gluings give composites,
product cylinders identities, mapping cylinders the morphisms of isomorphisms, and disjoint
unions tensor products.  Moving an end by an isomorphism composes with its morphism.

## Main definitions

* `BordismB.ExtendedSpinBordism.toHom W`: the morphism.
* `BordismB.ExtendedSpinBordism.relabelOut W g`, `relabelIn W g`: spin bordisms with a moved end.

## Main results

* `BordismB.ExtendedSpinBordism.IsGluing.toHom_eq`, `IsCylinder.toHom_eq_id`,
  `IsMappingCylinder.toHom_eq_ofIso`, `exists_sum`, `toHom_relabelOut`, `toHom_relabelIn`.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter CategoryTheory MonoidalCategory Manifold.OrientedFrameBundle
open BordismB.ExtendedSpinSurface (SpinIso homMk ofIso)
open Canon (SpinLinkedBordism)

noncomputable section

namespace BordismB

section Relabel

variable {A B P P' : ClosedOrientedManifold 2} {W : BordismB A B}
  {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {s : ℝ}

/-- Frames of an end read through a map of the end. -/
theorem IsEndFrame.comp_map {g : P'.carrier → P.carrier}
    (hg : P'.orientation.Preserves P.orientation g) (hgd : ContMDiff (𝓡 2) (𝓡 2) 1 g)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 c)
    {p : Manifold.OrientedFrameBundle P'.orientation}
    {a : Manifold.OrientedFrameBundle W.orientation}
    (h : W.IsEndFrame c s (Manifold.OrientedFrameBundle.push hg hgd p) a) :
    W.IsEndFrame (c ∘ Prod.map id g) s p a := by
  obtain ⟨g0, g1, g2⟩ := h
  refine ⟨g0, g1, fun i => (g2 i).trans ?_⟩
  exact (tangentMap_comp_at (f := g) (g := fun y => c (Manifold.halfLineMk 0, y)) _
    ((hc.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero _)
    (hgd.mdifferentiable one_ne_zero _)).symm

/-- A restriction passes to a collar read through a map that pulls the structure back exactly. -/
theorem IsSpinRestriction.comp_map {g : P'.carrier → P.carrier}
    (hg : P'.orientation.Preserves P.orientation g) (hgd : ContMDiff (𝓡 2) (𝓡 2) 1 g)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 c)
    {q : Manifold.RigidSpinStructure W.orientation}
    {σ : Manifold.RigidSpinStructure P.orientation}
    {σ' : Manifold.RigidSpinStructure P'.orientation}
    (hσ : σ.transport.comap (Manifold.OrientedFrameBundle.push hg hgd) = σ'.transport)
    (h : W.IsSpinRestriction c s q σ) : W.IsSpinRestriction (c ∘ Prod.map id g) s q σ' := by
  intro p₁ p₂ γ
  obtain ⟨a, b, γ', hγ', hv⟩ :=
    h _ _ (γ.map (Manifold.OrientedFrameBundle.push hg hgd).continuous)
  exact ⟨a, b, γ', fun t => (hγ' t).comp_map hg hgd hc,
    hv.trans (congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ) hσ)⟩

end Relabel

namespace ExtendedSpinBordism

variable {S T U S' T' : ExtendedSpinSurface}

/-- The morphism of a spin bordism. -/
def toHom (W : ExtendedSpinBordism S T) : S ⟶ T :=
  homMk W.toLinked

theorem toHom_eq_of_isEquivalent {W W' : ExtendedSpinBordism S T}
    (h : W.toLinked.IsEquivalent W'.toLinked) : W.toHom = W'.toHom :=
  ExtendedSpinSurface.homMk_eq_iff.2 h

/-- Diffeomorphic spin bordisms have one morphism. -/
theorem toHom_congr (W W' : ExtendedSpinBordism S T)
    (ψ : W.toExtendedBordismB.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      W'.toExtendedBordismB.toBordismB.carrier)
    (hψ : W.toExtendedBordismB.toBordismB.orientation.Preserves
      W'.toExtendedBordismB.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.toExtendedSurface.surface.carrier,
      p.1.1 0 < ε → ψ (W.toExtendedBordismB.toBordismB.inCollar p) =
        W'.toExtendedBordismB.toBordismB.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.toExtendedSurface.surface.carrier,
      p.1.1 0 < ε → ψ (W.toExtendedBordismB.toBordismB.outCollar p) =
        W'.toExtendedBordismB.toBordismB.outCollar p)
    (hw : W.toExtendedBordismB.weight = W'.toExtendedBordismB.weight)
    (hq : W.spin.IsPullback ψ W'.spin W.toExtendedBordismB.toBordismB.endFrames) :
    W.toHom = W'.toHom :=
  toHom_eq_of_isEquivalent (W.toLinked_isEquivalent W' ψ hψ hin hout hw hq)

/-- **A gluing is the composite.** -/
theorem IsGluing.toHom_eq {W₁ : ExtendedSpinBordism S T} {W₂ : ExtendedSpinBordism T U} {X : ExtendedSpinBordism S U}
    {j₁ : W₁.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
    {j₂ : W₂.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
    (h : W₁.IsGluing W₂ X j₁ j₂) : X.toHom = W₁.toHom ≫ W₂.toHom :=
  ((ExtendedSpinSurface.homMk_comp_homMk _ _).trans
    (ExtendedSpinSurface.homMk_eq_iff.2 h.toLinked_comp_isEquivalent)).symm

/-- **The mapping cylinder of an isomorphism is its morphism.** -/
theorem IsMappingCylinder.toHom_eq_ofIso {g : SpinIso S T} {W : ExtendedSpinBordism S T}
    (hW : W.IsMappingCylinder g.toDiffeomorph g.preserves) : W.toHom = ofIso g :=
  ExtendedSpinSurface.homMk_eq_iff.2 ((hW.cylinder_isEquivalent_toLinked g.comap_spin).symm.trans
    (Canon.SpinLinkedBordism.cylinder_isEquivalent_idCylinder_postcomp g))

/-- **A product cylinder is the identity.** -/
theorem IsCylinder.toHom_eq_id {W : ExtendedSpinBordism S S} (hW : W.IsCylinder) : W.toHom = 𝟙 S := by
  rw [← ExtendedSpinSurface.ofIso_refl]
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := isCylinder_iff.1 hW
  refine IsMappingCylinder.toHom_eq_ofIso ⟨q, h₀, h₁, hq, ?_⟩
  rfl

/-- A spin bordism with its outgoing end moved by an isomorphism. -/
def relabelOut (W : ExtendedSpinBordism S T) (g : SpinIso T T') : ExtendedSpinBordism S T' :=
  BordismB.ExtendedSpinBordism.mk
    (toExtendedBordismB :=
        ⟨W.toExtendedBordismB.toBordismB.relabelOut g.toDiffeomorph g.preserves,
          W.toExtendedBordismB.weight⟩)
    (spin := W.spin)
    (restricts_in := W.restricts_in)
    (restricts_out := IsSpinRestriction.comp_map g.symm.preserves g.symm.contMDiff
        (W.toExtendedBordismB.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
        g.symm.comap_spin W.restricts_out)

/-- A spin bordism with its incoming end moved by an isomorphism. -/
def relabelIn (W : ExtendedSpinBordism S T) (g : SpinIso S' S) : ExtendedSpinBordism S' T :=
  BordismB.ExtendedSpinBordism.mk
    (toExtendedBordismB :=
        ⟨W.toExtendedBordismB.toBordismB.relabelIn g.toDiffeomorph g.preserves,
          W.toExtendedBordismB.weight⟩)
    (spin := W.spin)
    (restricts_in := IsSpinRestriction.comp_map g.preserves g.contMDiff
        (W.toExtendedBordismB.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
        g.comap_spin W.restricts_in)
    (restricts_out := W.restricts_out)

/-- Moving the outgoing end composes with the morphism of the isomorphism. -/
theorem toHom_relabelOut (W : ExtendedSpinBordism S T) (g : SpinIso T T') :
    (W.relabelOut g).toHom = W.toHom ≫ ofIso g :=
  (ExtendedSpinSurface.homMk_eq_iff.2 ⟨rfl, Diffeomorph.refl _ _ _, fun _ h => h,
    Manifold.Orientation.Preserves.id _, fun _ => Eventually.of_forall fun _ => rfl,
    fun _ => Eventually.of_forall fun _ => rfl, Canon.LinkedBordism.image_tangentMap_id _,
    Manifold.RigidSpinStructure.isPullback_id _ _⟩).trans
      (ExtendedSpinSurface.homMk_comp_ofIso W.toLinked g).symm

/-- Moving the incoming end composes with the morphism of the isomorphism. -/
theorem toHom_relabelIn (W : ExtendedSpinBordism S T) (g : SpinIso S' S) :
    (W.relabelIn g).toHom = ofIso g ≫ W.toHom :=
  (ExtendedSpinSurface.homMk_eq_iff.2 ⟨rfl, Diffeomorph.refl _ _ _, fun _ h => h,
    Manifold.Orientation.Preserves.id _, fun _ => Eventually.of_forall fun _ => rfl,
    fun _ => Eventually.of_forall fun _ => rfl, Canon.LinkedBordism.image_tangentMap_id _,
    Manifold.RigidSpinStructure.isPullback_id _ _⟩).trans
      (ExtendedSpinSurface.ofIso_comp_homMk g W.toLinked).symm

/-- **A disjoint union of spin bordisms exists, and it is the tensor product.** -/
theorem exists_sum (W : ExtendedSpinBordism S T) (W' : ExtendedSpinBordism S' T') :
    ∃ (q : Manifold.RigidSpinStructure
        (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.orientation)
      (h₀ : (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.IsSpinRestriction
        (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.inCollar 1 q
        (S.disjointUnion S').spin)
      (h₁ : (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.IsSpinRestriction
        (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.outCollar (-1) q
        (T.disjointUnion T').spin),
      W.spin.IsPullback (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
        Sum.inl q univ ∧
      W'.spin.IsPullback
        (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
        Sum.inr q univ ∧
      (ExtendedSpinBordism.mk (S := (S.disjointUnion S')) (T := (T.disjointUnion T')) (W.toExtendedBordismB.sum W'.toExtendedBordismB) q
          h₀ h₁).toHom = W.toHom ⊗ₘ W'.toHom := by
  let E := W.toExtendedBordismB.toBordismB
  let E' := W'.toExtendedBordismB.toBordismB
  have hl := Manifold.Orientation.preserves_inl E.orientation E'.orientation
  have hr := Manifold.Orientation.preserves_inr E.orientation E'.orientation
  obtain ⟨q, ⟨e₁, e₂⟩, -⟩ := Manifold.existsUnique_comap_of_disjoint hl hr ContMDiff.inl
    ContMDiff.inr Topology.IsClosedEmbedding.inl Topology.IsClosedEmbedding.inr
    range_inl_union_range_inr range_inl_inter_range_inr W.spin W'.spin
  have hq₁ : W.spin.IsPullback (M' := E.carrier ⊕ E'.carrier) Sum.inl q univ :=
    e₁ ▸ Manifold.RigidSpinStructure.isPullback_comap hl ContMDiff.inl q
  have hq₂ : W'.spin.IsPullback (M' := E.carrier ⊕ E'.carrier) Sum.inr q univ :=
    e₂ ▸ Manifold.RigidSpinStructure.isPullback_comap hr ContMDiff.inr q
  have h₀ := IsSpinRestriction.elimCollar (W := E.sum E') (c := Sum.inl ∘ E.inCollar)
    (c' := Sum.inr ∘ E'.inCollar)
    ((E.sum E').isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
    (ExtendedSpinSurface.comap_inl_disjointUnion S S') (ExtendedSpinSurface.comap_inr_disjointUnion S S')
    (W.restricts_in.of_isPullback (Z := E.sum E') hl ContMDiff.inl
      E.isLocalDiffeomorph_inCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ hq₁
      fun _ _ _ => mem_univ _)
    (W'.restricts_in.of_isPullback (Z := E.sum E') hr ContMDiff.inr
      E'.isLocalDiffeomorph_inCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ hq₂
      fun _ _ _ => mem_univ _)
  have h₁ := IsSpinRestriction.elimCollar (W := E.sum E') (c := Sum.inl ∘ E.outCollar)
    (c' := Sum.inr ∘ E'.outCollar)
    ((E.sum E').isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
    (ExtendedSpinSurface.comap_inl_disjointUnion T T') (ExtendedSpinSurface.comap_inr_disjointUnion T T')
    (W.restricts_out.of_isPullback (Z := E.sum E') hl ContMDiff.inl
      E.isLocalDiffeomorph_outCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ hq₁
      fun _ _ _ => mem_univ _)
    (W'.restricts_out.of_isPullback (Z := E.sum E') hr ContMDiff.inr
      E'.isLocalDiffeomorph_outCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ hq₂
      fun _ _ _ => mem_univ _)
  refine ⟨q, h₀, h₁, hq₁, hq₂, ?_⟩
  exact ExtendedSpinSurface.homMk_eq_iff.2 (toLinked_sum_isEquivalent W W' _ rfl q HEq.rfl
    (hq₁.mono (subset_univ _)) (hq₂.mono (subset_univ _))).symm

end ExtendedSpinBordism

end BordismB

end
