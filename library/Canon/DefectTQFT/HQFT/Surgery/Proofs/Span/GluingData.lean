/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Family
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData.Images
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData.Lagrangians
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Gluing
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue

/-!
# Gluing data moved along isomorphisms and placed side by side

An extended filling glued to a weighted cobordism is glued to every isomorphic cobordism, and two
such gluings side by side are a gluing of the disjoint unions, the weights adding up as the Maslov
index is additive.

## Main results

* `ShortProofs.SurgeryHQFT.isGlued_of_iso`: naturality of gluing data in the cobordism.
* `ShortProofs.SurgeryHQFT.isGlued_union`: gluing data of disjoint unions.
-/

open Set Topology CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT AlgebraicTopology
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Carrying subspaces commutes with homeomorphisms of the spaces through which they are
carried. -/
theorem map_comap_conj {A A' B B' Z Z' : Type} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace Z] [TopologicalSpace Z']
    (a : C(A, Z)) (b : C(B, Z)) (a' : C(A', Z')) (b' : C(B', Z')) (FA : C(A, A')) (FB : C(B, B'))
    (T : Z ≃ₜ Z') (ha : ∀ m, T (a m) = a' (FA m)) (hb : ∀ m, T (b m) = b' (FB m))
    (hFA : Function.Injective (singularCohomologyB.map ℝ ℝ 1 FA))
    (L : Submodule ℝ (singularCohomologyB ℝ A' ℝ 1)) :
    ((L.comap (singularCohomologyB.map ℝ ℝ 1 a')).map (singularCohomologyB.map ℝ ℝ 1 b')).map
        (singularCohomologyB.map ℝ ℝ 1 FB) =
      ((L.map (singularCohomologyB.map ℝ ℝ 1 FA)).comap (singularCohomologyB.map ℝ ℝ 1 a)).map
        (singularCohomologyB.map ℝ ℝ 1 b) := by
  let T₁ : C(Z, Z') := ⟨T, T.continuous⟩
  let T₂ : C(Z', Z) := ⟨T.symm, T.symm.continuous⟩
  have hA : ∀ z, singularCohomologyB.map ℝ ℝ 1 a (singularCohomologyB.map ℝ ℝ 1 T₁ z) =
      singularCohomologyB.map ℝ ℝ 1 FA (singularCohomologyB.map ℝ ℝ 1 a' z) := fun z => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp, show T₁.comp a = a'.comp FA from ContinuousMap.ext ha]
  have hB : ∀ z, singularCohomologyB.map ℝ ℝ 1 b (singularCohomologyB.map ℝ ℝ 1 T₁ z) =
      singularCohomologyB.map ℝ ℝ 1 FB (singularCohomologyB.map ℝ ℝ 1 b' z) := fun z => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp, show T₁.comp b = b'.comp FB from ContinuousMap.ext hb]
  have hT : ∀ z, singularCohomologyB.map ℝ ℝ 1 T₁ (singularCohomologyB.map ℝ ℝ 1 T₂ z) = z :=
    fun z => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show T₂.comp T₁ = ContinuousMap.id Z from ContinuousMap.ext T.symm_apply_apply,
        singularCohomologyB.map_id, LinearMap.id_apply]
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨singularCohomologyB.map ℝ ℝ 1 T₁ z, ⟨_, hz, (hA z).symm⟩, hB z⟩
  · rintro ⟨z, ⟨l, hl, hlz⟩, rfl⟩
    have e : singularCohomologyB.map ℝ ℝ 1 a' (singularCohomologyB.map ℝ ℝ 1 T₂ z) = l :=
      hFA (by rw [← hA, hT, hlz])
    exact ⟨_, ⟨singularCohomologyB.map ℝ ℝ 1 T₂ z,
      show singularCohomologyB.map ℝ ℝ 1 a' _ ∈ L by rw [e]; exact hl, rfl⟩, by rw [← hB, hT]⟩

/-- Isomorphic cobordisms carry the outgoing subspace back to corresponding subspaces. -/
theorem pullLagrangian_map_iso {W W' : WeightedXCobordism X x} (F : W.Iso W') :
    W'.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        (⟨F.toXHomeomorph.base₀.toDiffeomorph, F.toXHomeomorph.base₀.toDiffeomorph.continuous⟩ :
          C(W.toXCobordism.base₀.M, W'.toXCobordism.base₀.M))) =
      W.forgetTarget.pullLagrangian := by
  let F₁ : C(W.toXCobordism.base₁.M, W'.toXCobordism.base₁.M) :=
    ⟨F.toXHomeomorph.base₁.toDiffeomorph, F.toXHomeomorph.base₁.toDiffeomorph.continuous⟩
  let F₁' : C(W'.toXCobordism.base₁.M, W.toXCobordism.base₁.M) :=
    ⟨F.toXHomeomorph.base₁.toDiffeomorph.symm,
      F.toXHomeomorph.base₁.toDiffeomorph.symm.continuous⟩
  have hinj : Function.Injective (singularCohomologyB.map ℝ ℝ 1 F₁) := by
    refine Function.LeftInverse.injective (g := singularCohomologyB.map ℝ ℝ 1 F₁') fun r => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show F₁.comp F₁' = ContinuousMap.id _ from
        ContinuousMap.ext F.toXHomeomorph.base₁.toDiffeomorph.apply_symm_apply,
      singularCohomologyB.map_id, LinearMap.id_apply]
  refine (map_comap_conj
    ⟨W.toXCobordism.incl₁, W.toXCobordism.isClosedEmbedding₁.continuous⟩
    ⟨W.toXCobordism.incl₀, W.toXCobordism.isClosedEmbedding₀.continuous⟩
    ⟨W'.toXCobordism.incl₁, W'.toXCobordism.isClosedEmbedding₁.continuous⟩
    ⟨W'.toXCobordism.incl₀, W'.toXCobordism.isClosedEmbedding₀.continuous⟩ F₁
    (⟨F.toXHomeomorph.base₀.toDiffeomorph, F.toXHomeomorph.base₀.toDiffeomorph.continuous⟩ :
      C(W.toXCobordism.base₀.M, W'.toXCobordism.base₀.M))
    F.toXHomeomorph.toDiffeomorph.toHomeomorph F.toXHomeomorph.incl₁_comp
    F.toXHomeomorph.incl₀_comp hinj W'.lagrangian₁).trans ?_
  have h : W'.lagrangian₁.map (singularCohomologyB.map ℝ ℝ 1 F₁) = W.lagrangian₁ :=
    F.map_lagrangian₁
  rw [h]
  rfl

/-- **Gluing data are natural in the cobordism**: an extended filling glued to a weighted
cobordism is glued to every isomorphic one, the attaching maps moved along the isomorphism. -/
theorem isGlued_of_iso {P Q : ExtendedFilling S φ} {W W' : WeightedXCobordism X x}
    {f : P.surface.Iso W.base₀} {e : W.base₁.Iso Q.surface} (h : IsGlued P W f Q e)
    (F : W.Iso W') (f' : P.surface.Iso W'.base₀) (e' : W'.base₁.Iso Q.surface)
    (hf' : ∀ m, f'.toXHomeomorph.toDiffeomorph m =
      F.toXHomeomorph.base₀.toDiffeomorph (f.toXHomeomorph.toDiffeomorph m))
    (he' : ∀ m, e'.toXHomeomorph.toDiffeomorph (F.toXHomeomorph.base₁.toDiffeomorph m) =
      e.toXHomeomorph.toDiffeomorph m) :
    IsGlued P W' f' Q e' := by
  obtain ⟨g, K, he, hbij, hmap, hL₀, hL₁, β, hβ, hw⟩ := h
  let T := F.toXHomeomorph.toDiffeomorph
  have hT₀ : ∀ m, T.symm (W'.toXCobordism.incl₀ (F.toXHomeomorph.base₀.toDiffeomorph m)) =
      W.toXCobordism.incl₀ m := fun m =>
    (congrArg T.symm (F.toXHomeomorph.incl₀_comp m).symm).trans (T.symm_apply_apply _)
  have hT₁ : ∀ m, T.symm (W'.toXCobordism.incl₁ (F.toXHomeomorph.base₁.toDiffeomorph m)) =
      W.toXCobordism.incl₁ m := fun m =>
    (congrArg T.symm (F.toXHomeomorph.incl₁_comp m).symm).trans (T.symm_apply_apply _)
  have hr : range (g.j₁ ∘ T.symm) = range g.j₁ :=
    Function.Surjective.range_comp T.symm.surjective g.j₁
  let g' : XCobordism.Gluing P.bare.toXCobordism W'.forgetTarget.toXCobordism Q.bare.toXCobordism
      (P.attachIso W' f').toXHomeomorph := {
    j₀ := g.j₀
    j₁ := g.j₁ ∘ T.symm
    isClosedEmbedding₀ := g.isClosedEmbedding₀
    isClosedEmbedding₁ := g.isClosedEmbedding₁.comp T.symm.toHomeomorph.isClosedEmbedding
    contMDiff₀ := g.contMDiff₀
    contMDiff₁ := g.contMDiff₁.comp T.symm.contMDiff
    isPreserving₀ := g.isPreserving₀
    isPreserving₁ := g.isPreserving₁.comp
      (F.toXHomeomorph.isPreserving.symm (by simp) T)
      (fun p => (g.contMDiff₁ p).mdifferentiableAt (by simp))
      fun p => T.symm.mdifferentiable (by simp) p
    glue := fun m => (g.glue m).trans (congrArg g.j₁
      ((hT₀ _).symm.trans (congrArg (fun y => T.symm (W'.toXCobordism.incl₀ y)) (hf' m).symm)))
    range_inter := hr ▸ g.range_inter
    range_union := hr ▸ g.range_union
    base₀ := g.base₀
    base₁ := ⟨e'.toXHomeomorph.toDiffeomorph, e'.toXHomeomorph.isPreserving,
      e'.toXHomeomorph.image_basepoints, fun _ => Subsingleton.elim _ _⟩
    incl₀_comp := g.incl₀_comp
    incl₁_comp := fun m => by
      obtain ⟨m, rfl⟩ := F.toXHomeomorph.base₁.toDiffeomorph.surjective m
      exact (congrArg g.j₁ (hT₁ m)).trans ((g.incl₁_comp m).trans
        (congrArg Q.toFilling.bare.incl₁ ((he m).symm.trans (he' m).symm)))
    charMap₀ := g.charMap₀
    charMap₁ := fun _ => Subsingleton.elim _ _ }
  refine ⟨g', K, fun _ => rfl, hbij, fun w hw' => ?_, hL₀, ?_, β, hβ, ?_⟩
  · exact (hmap (T.symm w) hw').trans ((F.toXHomeomorph.charMap_comp _).symm.trans
      (congrArg W'.toXCobordism.charMap (T.apply_symm_apply w)))
  · exact e'.map_lagrangian
  · have hpull : (W'.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨(P.attachIso W' f').toXHomeomorph.toDiffeomorph,
          (P.attachIso W' f').toXHomeomorph.toDiffeomorph.continuous⟩)) =
        W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
          ⟨(P.attachIso W f).toXHomeomorph.toDiffeomorph,
            (P.attachIso W f).toXHomeomorph.toDiffeomorph.continuous⟩) := by
      refine Eq.trans ?_ (congrArg (Submodule.map _) (pullLagrangian_map_iso F))
      refine Eq.trans ?_ (Submodule.map_comp _ _ _)
      refine congrArg (fun t => Submodule.map t _) ?_
      refine Eq.trans ?_ (singularCohomologyB.map_comp ℝ ℝ 1 _ _)
      exact congrArg (singularCohomologyB.map ℝ ℝ 1) (ContinuousMap.ext hf')
    exact hw.trans (congrArg₂ (fun a L => P.bare.weight + a - β.maslovIndexB _ _ L)
      F.weight_eq hpull.symm)

/-- The two inclusions of a disjoint union of cobordisms give a diffeomorphism, preserving
orientations, from the sum of the pieces. -/
theorem exists_diffeomorph_of_union {Y : Type*} [TopologicalSpace Y] {y : Y}
    {W₁ W₂ W : XCobordism.{0} Y y 2} (D : W₁.DisjointUnion W₂ W) :
    ∃ e : (W₁.W ⊕ W₂.W) ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      ⇑e = Sum.elim D.i D.j ∧
        W.orientation.IsPreserving (W₁.orientation.sum W₂.orientation) e.symm := by
  have hb : Function.Bijective (Sum.elim D.i D.j) := by
    refine ⟨D.injective_i.sumElim D.injective_j fun a b h =>
      disjoint_left.1 D.isCompl_range.disjoint ⟨a, rfl⟩ ⟨b, h.symm⟩, fun z => ?_⟩
    rcases (Set.ext_iff.1 D.isCompl_range.sup_eq_top z).2 trivial with ⟨m, rfl⟩ | ⟨m, rfl⟩
    exacts [⟨.inl m, rfl⟩, ⟨.inr m, rfl⟩]
  let e : (W₁.W ⊕ W₂.W) ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W :=
    ((isLocalDiffeomorph_sum_iff (f := Sum.elim D.i D.j)).2
      ⟨D.isLocalDiffeomorph_i, D.isLocalDiffeomorph_j⟩).diffeomorphOfBijective hb
  refine ⟨e, rfl, ManifoldOrientation.IsPreserving.symm (by simp) e ?_⟩
  exact FieldTheoryResults.HQFTUnique.isPreserving_sumElim
    (fun z => e.mdifferentiable (by simp) z) D.isPreserving_i D.isPreserving_j

/-- The classes of a union of cobordisms are pairs of classes of the pieces. -/
theorem bijective_prod_map_union {Y : Type*} [TopologicalSpace Y] {y : Y}
    {W₁ W₂ W : XCobordism.{0} Y y 2} (D : W₁.DisjointUnion W₂ W) :
    Function.Bijective ((singularCohomologyB.map ℝ ℝ 1
        ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩).prod
      (singularCohomologyB.map ℝ ℝ 1 ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩)) := by
  obtain ⟨e, he, -⟩ := exists_diffeomorph_of_union D
  exact bijective_prod_map_of_pieces e.toHomeomorph _ _ (fun a => congrFun he (Sum.inl a))
    fun b => congrFun he (Sum.inr b)

/-- The classes of a union of X-manifolds are pairs of classes of the pieces. -/
theorem bijective_prod_map_surfaces {Y : Type*} [TopologicalSpace Y] {y : Y}
    {M N L : XManifold.{0} Y y 2} (D : M.DisjointUnion N L) :
    Function.Bijective ((singularCohomologyB.map ℝ ℝ 1
        ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩).prod
      (singularCohomologyB.map ℝ ℝ 1 ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩)) := by
  obtain ⟨e, he, -⟩ := Manifold.Orientation.exists_diffeomorph_sum
    D.isLocalDiffeomorph_i.contMDiff D.isLocalDiffeomorph_j.contMDiff D.injective_i D.injective_j
    (preserves_toClosedSurface D.isPreserving_i) (preserves_toClosedSurface D.isPreserving_j)
    D.isCompl_range
  exact bijective_prod_map_of_pieces e.toHomeomorph _ _ (fun a => congrFun he (Sum.inl a))
    fun b => congrFun he (Sum.inr b)

/-- **Gluings side by side**: if two extended fillings are glued to two weighted cobordisms, the
disjoint union of the results is the disjoint union of the fillings glued to that of the
cobordisms, the attaching maps being those of the pieces. -/
theorem isGlued_union {P₁ P₂ P Q₁ Q₂ Q : ExtendedFilling S φ}
    {W₁ W₂ W : WeightedXCobordism X x}
    (C₀ : XCobordism.DisjointUnion P₁.toFilling.bare P₂.toFilling.bare P.toFilling.bare)
    (C₁ : P₁.surface.DisjointUnion P₂.surface P.surface)
    (F₁ : P₁.toFilling.GraphImage P.toFilling C₀.i) (F₂ : P₂.toFilling.GraphImage P.toFilling C₀.j)
    (hCi : ∀ m, C₁.toDisjointUnion.i m = C₀.base₁.i m)
    (hCj : ∀ m, C₁.toDisjointUnion.j m = C₀.base₁.j m)
    (hF : IsCompl (range F₁.index) (range F₂.index))
    (hwP : P.weight = P₁.weight + P₂.weight)
    (D₀ : XCobordism.DisjointUnion Q₁.toFilling.bare Q₂.toFilling.bare Q.toFilling.bare)
    (D₁ : Q₁.surface.DisjointUnion Q₂.surface Q.surface)
    (G₁ : Q₁.toFilling.GraphImage Q.toFilling D₀.i) (G₂ : Q₂.toFilling.GraphImage Q.toFilling D₀.j)
    (hDi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hDj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hG : IsCompl (range G₁.index) (range G₂.index))
    (hwQ : Q.weight = Q₁.weight + Q₂.weight)
    (E : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (E₀ : W₁.base₀.DisjointUnion W₂.base₀ W.base₀) (E₁ : W₁.base₁.DisjointUnion W₂.base₁ W.base₁)
    (hE₀ : E₀.toDisjointUnion = E.base₀) (hE₁ : E₁.toDisjointUnion = E.base₁)
    (hwW : W.weight = W₁.weight + W₂.weight)
    {f₁ : P₁.surface.Iso W₁.base₀} {f₂ : P₂.surface.Iso W₂.base₀}
    {e₁ : W₁.base₁.Iso Q₁.surface} {e₂ : W₂.base₁.Iso Q₂.surface}
    (h₁ : IsGlued P₁ W₁ f₁ Q₁ e₁) (h₂ : IsGlued P₂ W₂ f₂ Q₂ e₂)
    (f : P.surface.Iso W.base₀)
    (hfi : ∀ m, f.toXHomeomorph.toDiffeomorph (C₁.toDisjointUnion.i m) =
      E₀.toDisjointUnion.i (f₁.toXHomeomorph.toDiffeomorph m))
    (hfj : ∀ m, f.toXHomeomorph.toDiffeomorph (C₁.toDisjointUnion.j m) =
      E₀.toDisjointUnion.j (f₂.toXHomeomorph.toDiffeomorph m))
    (e : W.base₁.Iso Q.surface)
    (hei : ∀ m, e.toXHomeomorph.toDiffeomorph (E₁.toDisjointUnion.i m) =
      D₁.toDisjointUnion.i (e₁.toXHomeomorph.toDiffeomorph m))
    (hej : ∀ m, e.toXHomeomorph.toDiffeomorph (E₁.toDisjointUnion.j m) =
      D₁.toDisjointUnion.j (e₂.toXHomeomorph.toDiffeomorph m)) :
    IsGlued P W f Q e := by
  obtain ⟨g₁, A₁, he₁, hb₁, hm₁, -, -, β₁, hβ₁, hw₁⟩ := h₁
  obtain ⟨g₂, A₂, he₂, hb₂, hm₂, -, -, β₂, hβ₂, hw₂⟩ := h₂
  obtain ⟨eP, heP, heP'⟩ := exists_diffeomorph_of_union C₀
  obtain ⟨eW, heW, heW'⟩ := exists_diffeomorph_of_union E
  -- the two maps into the glued manifold
  let J₀ : P.toFilling.bare.W → Q.toFilling.bare.W :=
    Sum.elim (D₀.i ∘ g₁.j₀) (D₀.j ∘ g₂.j₀) ∘ eP.symm
  let J₁ : W.toXCobordism.W → Q.toFilling.bare.W :=
    Sum.elim (D₀.i ∘ g₁.j₁) (D₀.j ∘ g₂.j₁) ∘ eW.symm
  have hP : ∀ z, ∃ v, (Sum.elim C₀.i C₀.j v) = z := fun z =>
    ⟨eP.symm z, by rw [← heP]; exact eP.apply_symm_apply z⟩
  have hW : ∀ z, ∃ v, (Sum.elim E.i E.j v) = z := fun z =>
    ⟨eW.symm z, by rw [← heW]; exact eW.apply_symm_apply z⟩
  have hJ₀ : ∀ v, J₀ (Sum.elim C₀.i C₀.j v) = Sum.elim (D₀.i ∘ g₁.j₀) (D₀.j ∘ g₂.j₀) v :=
    fun v => by
      rw [← heP]
      exact congrArg (Sum.elim (D₀.i ∘ g₁.j₀) (D₀.j ∘ g₂.j₀)) (eP.symm_apply_apply v)
  have hJ₁ : ∀ v, J₁ (Sum.elim E.i E.j v) = Sum.elim (D₀.i ∘ g₁.j₁) (D₀.j ∘ g₂.j₁) v :=
    fun v => by
      rw [← heW]
      exact congrArg (Sum.elim (D₀.i ∘ g₁.j₁) (D₀.j ∘ g₂.j₁)) (eW.symm_apply_apply v)
  have hne : ∀ a b, D₀.i a ≠ D₀.j b := fun a b h =>
    disjoint_left.1 D₀.isCompl_range.disjoint ⟨a, rfl⟩ ⟨b, h.symm⟩
  have hinj₀ : Function.Injective J₀ := by
    refine Function.Injective.comp ?_ eP.symm.injective
    exact (D₀.injective_i.comp g₁.isClosedEmbedding₀.injective).sumElim
      (D₀.injective_j.comp g₂.isClosedEmbedding₀.injective) fun a b => hne _ _
  have hinj₁ : Function.Injective J₁ := by
    refine Function.Injective.comp ?_ eW.symm.injective
    exact (D₀.injective_i.comp g₁.isClosedEmbedding₁.injective).sumElim
      (D₀.injective_j.comp g₂.isClosedEmbedding₁.injective) fun a b => hne _ _
  have hs₀ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ J₀ :=
    ((D₀.isLocalDiffeomorph_i.contMDiff.comp g₁.contMDiff₀).sumElim
      (D₀.isLocalDiffeomorph_j.contMDiff.comp g₂.contMDiff₀)).comp eP.symm.contMDiff
  have hs₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ J₁ :=
    ((D₀.isLocalDiffeomorph_i.contMDiff.comp g₁.contMDiff₁).sumElim
      (D₀.isLocalDiffeomorph_j.contMDiff.comp g₂.contMDiff₁)).comp eW.symm.contMDiff
  have hp₀ : P.toFilling.bare.orientation.IsPreserving Q.toFilling.bare.orientation J₀ := by
    have hd := (D₀.isLocalDiffeomorph_i.contMDiff.comp g₁.contMDiff₀).sumElim
      (D₀.isLocalDiffeomorph_j.contMDiff.comp g₂.contMDiff₀)
    refine (FieldTheoryResults.HQFTUnique.isPreserving_sumElim
      (fun z => (hd z).mdifferentiableAt (by simp))
      (D₀.isPreserving_i.comp g₁.isPreserving₀
        (fun z => (D₀.isLocalDiffeomorph_i.contMDiff z).mdifferentiableAt (by simp))
        fun z => (g₁.contMDiff₀ z).mdifferentiableAt (by simp))
      (D₀.isPreserving_j.comp g₂.isPreserving₀
        (fun z => (D₀.isLocalDiffeomorph_j.contMDiff z).mdifferentiableAt (by simp))
        fun z => (g₂.contMDiff₀ z).mdifferentiableAt (by simp))).comp heP'
      (fun z => (hd z).mdifferentiableAt (by simp)) fun z => eP.symm.mdifferentiable (by simp) z
  have hp₁ : W.toXCobordism.orientation.IsPreserving Q.toFilling.bare.orientation J₁ := by
    have hd := (D₀.isLocalDiffeomorph_i.contMDiff.comp g₁.contMDiff₁).sumElim
      (D₀.isLocalDiffeomorph_j.contMDiff.comp g₂.contMDiff₁)
    refine (FieldTheoryResults.HQFTUnique.isPreserving_sumElim
      (fun z => (hd z).mdifferentiableAt (by simp))
      (D₀.isPreserving_i.comp g₁.isPreserving₁
        (fun z => (D₀.isLocalDiffeomorph_i.contMDiff z).mdifferentiableAt (by simp))
        fun z => (g₁.contMDiff₁ z).mdifferentiableAt (by simp))
      (D₀.isPreserving_j.comp g₂.isPreserving₁
        (fun z => (D₀.isLocalDiffeomorph_j.contMDiff z).mdifferentiableAt (by simp))
        fun z => (g₂.contMDiff₁ z).mdifferentiableAt (by simp))).comp heW'
      (fun z => (hd z).mdifferentiableAt (by simp)) fun z => eW.symm.mdifferentiable (by simp) z
  -- points of the surfaces of the pieces in those of the unions
  have hout_i : ∀ a, P.toFilling.bare.incl₁ (C₁.toDisjointUnion.i a) =
      C₀.i (P₁.toFilling.bare.incl₁ a) := fun a => by
    rw [hCi]; exact (C₀.incl₁_i a).symm
  have hout_j : ∀ a, P.toFilling.bare.incl₁ (C₁.toDisjointUnion.j a) =
      C₀.j (P₂.toFilling.bare.incl₁ a) := fun a => by
    rw [hCj]; exact (C₀.incl₁_j a).symm
  have hin_i : ∀ a, W.toXCobordism.incl₀ (E₀.toDisjointUnion.i a) =
      E.i (W₁.toXCobordism.incl₀ a) := fun a => by
    rw [hE₀]; exact (E.incl₀_i a).symm
  have hin_j : ∀ a, W.toXCobordism.incl₀ (E₀.toDisjointUnion.j a) =
      E.j (W₂.toXCobordism.incl₀ a) := fun a => by
    rw [hE₀]; exact (E.incl₀_j a).symm
  have hend_i : ∀ a, W.toXCobordism.incl₁ (E₁.toDisjointUnion.i a) =
      E.i (W₁.toXCobordism.incl₁ a) := fun a => by
    rw [hE₁]; exact (E.incl₁_i a).symm
  have hend_j : ∀ a, W.toXCobordism.incl₁ (E₁.toDisjointUnion.j a) =
      E.j (W₂.toXCobordism.incl₁ a) := fun a => by
    rw [hE₁]; exact (E.incl₁_j a).symm
  have hcases : ∀ {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L) (m : L.M),
      (∃ a, D.i a = m) ∨ ∃ a, D.j a = m := fun D m =>
    (Set.ext_iff.1 D.isCompl_range.sup_eq_top m).2 trivial
  have glue : ∀ m : P.surface.toXManifold.M, J₀ (P.toFilling.bare.incl₁ m) =
      J₁ (W.toXCobordism.incl₀ (f.toXHomeomorph.toDiffeomorph m)) := fun m => by
    rcases hcases C₁.toDisjointUnion m with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hout_i, hfi, hin_i]
      exact (hJ₀ (.inl _)).trans ((congrArg D₀.i (g₁.glue a)).trans (hJ₁ (.inl _)).symm)
    · rw [hout_j, hfj, hin_j]
      exact (hJ₀ (.inr _)).trans ((congrArg D₀.j (g₂.glue a)).trans (hJ₁ (.inr _)).symm)
  have hin₀ : IsEmpty P.toFilling.bare.base₀.M := P.toFilling.isEmpty₀
  let g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
      (P.attachIso W f).toXHomeomorph := {
    j₀ := J₀
    j₁ := J₁
    isClosedEmbedding₀ := hs₀.continuous.isClosedEmbedding hinj₀
    isClosedEmbedding₁ := hs₁.continuous.isClosedEmbedding hinj₁
    contMDiff₀ := hs₀
    contMDiff₁ := hs₁
    isPreserving₀ := hp₀
    isPreserving₁ := hp₁
    glue := glue
    range_inter := by
      refine subset_antisymm ?_ ?_
      · rintro z ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
        obtain ⟨v, rfl⟩ := hP p
        obtain ⟨v', rfl⟩ := hW q
        rcases v with p₁ | p₂ <;> rcases v' with q₁ | q₂
        · have h := D₀.injective_i (((hJ₁ (.inl q₁)).symm.trans hq).trans (hJ₀ (.inl p₁)))
          obtain ⟨a, ha⟩ : g₁.j₀ p₁ ∈ range (g₁.j₀ ∘ P₁.bare.toXCobordism.incl₁) :=
            g₁.range_inter ▸ ⟨⟨p₁, rfl⟩, ⟨q₁, h⟩⟩
          refine ⟨C₁.toDisjointUnion.i a, ?_⟩
          exact (congrArg J₀ (hout_i a)).trans
            (congrArg (fun w => J₀ (C₀.i w)) (g₁.isClosedEmbedding₀.injective ha))
        · exact absurd (((hJ₁ (.inr q₂)).symm.trans hq).trans (hJ₀ (.inl p₁))) (Ne.symm (hne _ _))
        · exact absurd (((hJ₁ (.inl q₁)).symm.trans hq).trans (hJ₀ (.inr p₂))) (hne _ _)
        · have h := D₀.injective_j (((hJ₁ (.inr q₂)).symm.trans hq).trans (hJ₀ (.inr p₂)))
          obtain ⟨a, ha⟩ : g₂.j₀ p₂ ∈ range (g₂.j₀ ∘ P₂.bare.toXCobordism.incl₁) :=
            g₂.range_inter ▸ ⟨⟨p₂, rfl⟩, ⟨q₂, h⟩⟩
          refine ⟨C₁.toDisjointUnion.j a, ?_⟩
          exact (congrArg J₀ (hout_j a)).trans
            (congrArg (fun w => J₀ (C₀.j w)) (g₂.isClosedEmbedding₀.injective ha))
      · rintro _ ⟨m, rfl⟩
        exact ⟨⟨_, rfl⟩, ⟨_, (glue m).symm⟩⟩
    range_union := by
      refine eq_univ_of_forall fun z => ?_
      rcases (Set.ext_iff.1 D₀.isCompl_range.sup_eq_top z).2 trivial with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rcases (Set.ext_iff.1 g₁.range_union a).2 trivial with ⟨p, rfl⟩ | ⟨q, rfl⟩
        · exact Or.inl ⟨C₀.i p, hJ₀ (.inl p)⟩
        · exact Or.inr ⟨E.i q, hJ₁ (.inl q)⟩
      · rcases (Set.ext_iff.1 g₂.range_union a).2 trivial with ⟨p, rfl⟩ | ⟨q, rfl⟩
        · exact Or.inl ⟨C₀.j p, hJ₀ (.inr p)⟩
        · exact Or.inr ⟨E.j q, hJ₁ (.inr q)⟩
    base₀ := emptyHomeo _ _ P.toFilling.isEmpty₀ Q.toFilling.isEmpty₀
    base₁ := ⟨e.toXHomeomorph.toDiffeomorph, e.toXHomeomorph.isPreserving,
      e.toXHomeomorph.image_basepoints, fun _ => Subsingleton.elim _ _⟩
    incl₀_comp := fun m => hin₀.elim m
    incl₁_comp := fun (m : W.base₁.toXManifold.M) => by
      show J₁ (W.toXCobordism.incl₁ m) =
        Q.toFilling.bare.incl₁ (e.toXHomeomorph.toDiffeomorph m)
      rcases hcases E₁.toDisjointUnion m with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [hend_i, hei, hDi]
        refine (hJ₁ (.inl _)).trans ?_
        refine (congrArg D₀.i ((g₁.incl₁_comp a).trans
          (congrArg Q₁.toFilling.bare.incl₁ (he₁ a).symm))).trans ?_
        exact D₀.incl₁_i _
      · rw [hend_j, hej, hDj]
        refine (hJ₁ (.inr _)).trans ?_
        refine (congrArg D₀.j ((g₂.incl₁_comp a).trans
          (congrArg Q₂.toFilling.bare.incl₁ (he₂ a).symm))).trans ?_
        exact D₀.incl₁_j _
    charMap₀ := fun _ => Subsingleton.elim _ _
    charMap₁ := fun _ => Subsingleton.elim _ _ }
  -- the graph
  obtain ⟨K₁, hK₁⟩ := exists_graphImage_comp A₁ G₁ (J := D₀.i ∘ g₁.j₀) fun _ => rfl
  obtain ⟨K₂, hK₂⟩ := exists_graphImage_comp A₂ G₂ (J := D₀.j ∘ g₂.j₀) fun _ => rfl
  have hr₁ : range K₁.index = range G₁.index := by
    rw [hK₁, range_comp, hb₁.surjective.range_eq, image_univ]
  have hr₂ : range K₂.index = range G₂.index := by
    rw [hK₂, range_comp, hb₂.surjective.range_eq, image_univ]
  obtain ⟨H, hH⟩ := exists_graphImage_of_union C₀.isCompl_range F₁ F₂ hF K₁ K₂
    (by rw [hr₁, hr₂]; exact hG.disjoint) (J := J₀) (fun w => hJ₀ (.inl w)) fun w => hJ₀ (.inr w)
  refine ⟨g, H, fun _ => rfl, ⟨H.index_injective, fun c => ?_⟩, fun w hw => ?_,
    Submodule.map_bot _, e.map_lagrangian, ?_⟩
  · have : c ∈ range H.index := by
      rw [hH, hr₁, hr₂]
      exact (Set.ext_iff.1 hG.sup_eq_top c).2 trivial
    exact this
  · obtain ⟨v, rfl⟩ := hW w
    rcases v with v | v
    · have e : J₁ (Sum.elim E.i E.j (.inl v)) = D₀.i (g₁.j₁ v) := hJ₁ (.inl v)
      have hj : D₀.i (g₁.j₁ v) ∈ Q.toFilling.graph.supportᶜ :=
        (congrArg (fun z => z ∈ Q.toFilling.graph.supportᶜ) e).mp hw
      have hv := notMem_support_of_graphImage G₁ hj
      refine Eq.trans (congrArg Q.toFilling.map (Subtype.ext e :
        (⟨_, hw⟩ : ↥(Q.toFilling.graph.supportᶜ)) = ⟨_, hj⟩)) ?_
      refine (G₁.map_eq _ hv hj).trans ?_
      exact (hm₁ v hv).trans (E.charMap_i v).symm
    · have e : J₁ (Sum.elim E.i E.j (.inr v)) = D₀.j (g₂.j₁ v) := hJ₁ (.inr v)
      have hj : D₀.j (g₂.j₁ v) ∈ Q.toFilling.graph.supportᶜ :=
        (congrArg (fun z => z ∈ Q.toFilling.graph.supportᶜ) e).mp hw
      have hv := notMem_support_of_graphImage G₂ hj
      refine Eq.trans (congrArg Q.toFilling.map (Subtype.ext e :
        (⟨_, hw⟩ : ↥(Q.toFilling.graph.supportᶜ)) = ⟨_, hj⟩)) ?_
      refine (G₂.map_eq _ hv hj).trans ?_
      exact (hm₂ v hv).trans (E.charMap_j v).symm
  -- the weight
  obtain ⟨β, hβ, -⟩ := P.bare.isLagrangian₁
  refine ⟨β, hβ, ?_⟩
  let iS : C(P₁.surface.toXManifold.M, P.surface.toXManifold.M) := ⟨C₁.toDisjointUnion.i,
    C₁.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩
  let jS : C(P₂.surface.toXManifold.M, P.surface.toXManifold.M) := ⟨C₁.toDisjointUnion.j,
    C₁.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩
  have hS := bijective_prod_map_surfaces C₁.toDisjointUnion
  have hpush : P.bare.pushLagrangian =
      P₁.bare.pushLagrangian.comap (singularCohomologyB.map ℝ ℝ 1 iS) ⊓
        P₂.bare.pushLagrangian.comap (singularCohomologyB.map ℝ ℝ 1 jS) := by
    have hbot : (⊥ : Submodule ℝ (singularCohomologyB ℝ P.toFilling.bare.base₀.M ℝ 1)) =
        Submodule.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨C₀.base₀.i, C₀.base₀.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊥ ⊓
        Submodule.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨C₀.base₀.j, C₀.base₀.isLocalDiffeomorph_j.contMDiff.continuous⟩) ⊥ := by
      have : IsEmpty P.toFilling.bare.base₀.M := hin₀
      have : Subsingleton (singularCohomologyB ℝ P.toFilling.bare.base₀.M ℝ 1) :=
        subsingleton_singularCohomology_of_subsingleton ℝ P.toFilling.bare.base₀.M ℝ one_ne_zero
      exact Subsingleton.elim _ _
    show ((⊥ : Submodule ℝ (singularCohomologyB ℝ P.toFilling.bare.base₀.M ℝ 1)).comap _).map _ = _
    rw [hbot]
    exact map_comap_union
      ⟨C₀.base₀.i, C₀.base₀.isLocalDiffeomorph_i.contMDiff.continuous⟩
      ⟨C₀.base₀.j, C₀.base₀.isLocalDiffeomorph_j.contMDiff.continuous⟩ iS jS
      ⟨C₀.i, C₀.isLocalDiffeomorph_i.contMDiff.continuous⟩
      ⟨C₀.j, C₀.isLocalDiffeomorph_j.contMDiff.continuous⟩ hS.injective
      (bijective_prod_map_union C₀).surjective
      ⟨P₁.toFilling.bare.incl₀, P₁.toFilling.bare.isClosedEmbedding₀.continuous⟩
      ⟨P₂.toFilling.bare.incl₀, P₂.toFilling.bare.isClosedEmbedding₀.continuous⟩
      ⟨P.toFilling.bare.incl₀, P.toFilling.bare.isClosedEmbedding₀.continuous⟩
      ⟨P₁.toFilling.bare.incl₁, P₁.toFilling.bare.isClosedEmbedding₁.continuous⟩
      ⟨P₂.toFilling.bare.incl₁, P₂.toFilling.bare.isClosedEmbedding₁.continuous⟩
      ⟨P.toFilling.bare.incl₁, P.toFilling.bare.isClosedEmbedding₁.continuous⟩
      (ContinuousMap.ext fun a => (C₀.incl₀_i a).symm)
      (ContinuousMap.ext fun a => (C₀.incl₀_j a).symm)
      (ContinuousMap.ext hout_i) (ContinuousMap.ext hout_j) _ _
  have hpull : W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨(P.attachIso W f).toXHomeomorph.toDiffeomorph,
          (P.attachIso W f).toXHomeomorph.toDiffeomorph.continuous⟩) =
      (W₁.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨(P₁.attachIso W₁ f₁).toXHomeomorph.toDiffeomorph,
          (P₁.attachIso W₁ f₁).toXHomeomorph.toDiffeomorph.continuous⟩)).comap
          (singularCohomologyB.map ℝ ℝ 1 iS) ⊓
      (W₂.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨(P₂.attachIso W₂ f₂).toXHomeomorph.toDiffeomorph,
          (P₂.attachIso W₂ f₂).toXHomeomorph.toDiffeomorph.continuous⟩)).comap
          (singularCohomologyB.map ℝ ℝ 1 jS) := by
    let iW : C(W₁.base₀.toXManifold.M, W.base₀.toXManifold.M) := ⟨E₀.toDisjointUnion.i,
      E₀.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩
    let jW : C(W₂.base₀.toXManifold.M, W.base₀.toXManifold.M) := ⟨E₀.toDisjointUnion.j,
      E₀.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩
    let iT : C(W₁.base₁.toXManifold.M, W.base₁.toXManifold.M) := ⟨E₁.toDisjointUnion.i,
      E₁.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩
    let jT : C(W₂.base₁.toXManifold.M, W.base₁.toXManifold.M) := ⟨E₁.toDisjointUnion.j,
      E₁.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩
    have hW₀ : W.forgetTarget.pullLagrangian =
        W₁.forgetTarget.pullLagrangian.comap (singularCohomologyB.map ℝ ℝ 1 iW) ⊓
          W₂.forgetTarget.pullLagrangian.comap (singularCohomologyB.map ℝ ℝ 1 jW) := by
      have hL : W.lagrangian₁ = W₁.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 iT) ⊓
          W₂.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 jT) := E₁.lagrangian_eq
      show (W.lagrangian₁.comap _).map _ = _
      rw [hL]
      exact map_comap_union iT jT iW jW ⟨E.i, E.isLocalDiffeomorph_i.contMDiff.continuous⟩
        ⟨E.j, E.isLocalDiffeomorph_j.contMDiff.continuous⟩
        (bijective_prod_map_surfaces E₀.toDisjointUnion).injective
        (bijective_prod_map_union E).surjective
        ⟨W₁.toXCobordism.incl₁, W₁.toXCobordism.isClosedEmbedding₁.continuous⟩
        ⟨W₂.toXCobordism.incl₁, W₂.toXCobordism.isClosedEmbedding₁.continuous⟩
        ⟨W.toXCobordism.incl₁, W.toXCobordism.isClosedEmbedding₁.continuous⟩
        ⟨W₁.toXCobordism.incl₀, W₁.toXCobordism.isClosedEmbedding₀.continuous⟩
        ⟨W₂.toXCobordism.incl₀, W₂.toXCobordism.isClosedEmbedding₀.continuous⟩
        ⟨W.toXCobordism.incl₀, W.toXCobordism.isClosedEmbedding₀.continuous⟩
        (ContinuousMap.ext hend_i) (ContinuousMap.ext hend_j)
        (ContinuousMap.ext hin_i) (ContinuousMap.ext hin_j) _ _
    rw [hW₀]
    have h := map_comap_union iW jW iS jS iW jW hS.injective
      (bijective_prod_map_surfaces E₀.toDisjointUnion).surjective
      (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.id _)
      ⟨f₁.toXHomeomorph.toDiffeomorph, f₁.toXHomeomorph.toDiffeomorph.continuous⟩
      ⟨f₂.toXHomeomorph.toDiffeomorph, f₂.toXHomeomorph.toDiffeomorph.continuous⟩
      ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩
      rfl rfl (ContinuousMap.ext hfi) (ContinuousMap.ext hfj)
      W₁.forgetTarget.pullLagrangian W₂.forgetTarget.pullLagrangian
    simp only [singularCohomologyB.map_id, Submodule.comap_id] at h
    exact h
  have hmid : P.bare.lagrangian₁ =
      P₁.bare.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 iS) ⊓
        P₂.bare.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 jS) := C₁.lagrangian_eq
  have hM := maslovIndexB_union (S₁ := toClosedSurface P₁.surface.toXManifold)
    (S₂ := toClosedSurface P₂.surface.toXManifold) (S := toClosedSurface P.surface.toXManifold)
    C₁.toDisjointUnion.isLocalDiffeomorph_i.contMDiff
    C₁.toDisjointUnion.isLocalDiffeomorph_j.contMDiff C₁.toDisjointUnion.injective_i
    C₁.toDisjointUnion.injective_j (preserves_toClosedSurface C₁.toDisjointUnion.isPreserving_i)
    (preserves_toClosedSurface C₁.toDisjointUnion.isPreserving_j)
    C₁.toDisjointUnion.isCompl_range hβ hβ₁ hβ₂
    P₁.bare.pushLagrangian P₁.bare.lagrangian₁
    (W₁.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
      ⟨(P₁.attachIso W₁ f₁).toXHomeomorph.toDiffeomorph,
        (P₁.attachIso W₁ f₁).toXHomeomorph.toDiffeomorph.continuous⟩))
    P₂.bare.pushLagrangian P₂.bare.lagrangian₁
    (W₂.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
      ⟨(P₂.attachIso W₂ f₂).toXHomeomorph.toDiffeomorph,
        (P₂.attachIso W₂ f₂).toXHomeomorph.toDiffeomorph.continuous⟩))
  have hμ := ((congrArg₂ (fun a b => β.maslovIndexB a b _) hpush hmid).trans
    (congrArg (β.maslovIndexB _ _) hpull)).trans hM
  refine Eq.trans ?_ (congrArg (fun t => P.bare.weight + W.forgetTarget.weight - t) hμ.symm)
  have key : ∀ {q q₁ q₂ p p₁ p₂ w w₁ w₂ μ₁ μ₂ : ℤ}, q = q₁ + q₂ → p = p₁ + p₂ → w = w₁ + w₂ →
      q₁ = p₁ + w₁ - μ₁ → q₂ = p₂ + w₂ - μ₂ → q = p + w - (μ₁ + μ₂) := by
    intros
    omega
  exact key hwQ hwP hwW hw₁ hw₂

end ShortProofs.SurgeryHQFT

end
