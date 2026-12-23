/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.ImageFigure
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralFilling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Vectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Space
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows

/-!
# The vectors of fillings over the point in a graph theory

A filling over the point coloured in a braided category has a vector in the theory of a graph
functor on that category.  These vectors follow gluings and disjoint unions, and the subspaces
that they span in the spaces of extended X-surfaces are carried into one another by isomorphisms,
cobordisms and products, and hold the units.

## Main definitions

* `ShortProofs.SurgeryHQFT.forgetSurface`: an extended X-surface seen over the point.
* `ShortProofs.SurgeryHQFT.bridgedVector`: the vector of a filling over the point.
* `ShortProofs.SurgeryHQFT.bridgedSpan`: the span of the carried vectors.

## Main results

* `ShortProofs.SurgeryHQFT.bridgedVector_glued`: gluing applies the operators of the theory.
* `ShortProofs.SurgeryHQFT.bridgedVector_union`: unions go to products.
* `ShortProofs.SurgeryHQFT.bridgedVector_of_cobordism`: without graph it is the image of one.
* `ShortProofs.SurgeryHQFT.act_mem_bridgedSpan`, `τ_mem_bridgedSpan`, `tensor_mem_bridgedSpan`,
  `unit_mem_bridgedSpan`: the closure properties.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT DefectTQFT.MappingCylinder
open scoped TensorProduct Manifold

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- An extended X-surface with its map to the target forgotten. -/
def forgetSurface (M : ExtendedXSurface X x) : ExtendedXSurface PUnit.{1} PUnit.unit :=
  ⟨M.toXManifold.map (ContinuousMap.const X PUnit.unit) rfl, M.lagrangian, M.isLagrangian⟩

/-- An isomorphism with the maps forgotten. -/
def forgetIso {M N : ExtendedXSurface X x} (e : M.Iso N) :
    (forgetSurface M).Iso (forgetSurface N) :=
  ⟨e.toXHomeomorph.map (ContinuousMap.const X PUnit.unit) rfl, e.map_lagrangian⟩

/-- A disjoint union with the maps forgotten. -/
def forgetUnion {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) :
    (forgetSurface M).DisjointUnion (forgetSurface N) (forgetSurface L) :=
  ⟨D.toDisjointUnion.map (ContinuousMap.const X PUnit.unit) rfl, D.lagrangian_eq⟩

variable {k : Type v} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [BraidedCategory A] [RightRigidCategory A]
  {obj : DecoratedSurface A → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface A}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface A, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  (hfin : ∀ S : DecoratedSurface A, S.marks = ∅ → Module.Finite k (obj S))

/-- The decorated cobordism of a filling over the point: its graph coloured in the category. -/
def bridgedCobordism (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface A) (baseSurface A P.bare.base₁) :=
  haveI : IsEmpty P.toFilling.bare.base₀.M := P.toFilling.isEmpty₀
  (fillingColours P.toFilling).decorated P.lagrangian P.isLagrangian P.weight

/-- The vector of a filling over the point in the theory of a graph functor. -/
def bridgedVector (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat) :
    (rtExtended PUnit.{1} PUnit.unit hZ hfin).space P.surface :=
  fillingVector map ε (bridgedCobordism P)

/-- **Gluing a cobordism to a filling applies the operators of the theory to its vector.** -/
theorem bridgedVector_glued
    {P Q : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat}
    {W : WeightedXCobordism PUnit.{1} PUnit.unit} {f : P.bare.base₁.Iso W.base₀}
    {g : XCobordism.Gluing P.bare.toXCobordism W.toXCobordism Q.bare.toXCobordism
      f.toXHomeomorph}
    (hg : WeightedXCobordism.IsGluing P.bare W Q.bare f g) {e : W.base₁.Iso Q.bare.base₁}
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m)
    (F : P.toFilling.GraphImage Q.toFilling g.j₀) (hF : Function.Surjective F.index) :
    let V := rtExtended PUnit.{1} PUnit.unit hZ hfin
    bridgedVector hZ hfin Q = V.act e (V.τ W (V.act f (bridgedVector hZ hfin P))) := by
  have : IsEmpty P.bare.toXCobordism.base₀.M := P.toFilling.isEmpty₀
  have : IsEmpty P.toFilling.bare.base₀.M := P.toFilling.isEmpty₀
  have : IsEmpty Q.bare.toXCobordism.base₀.M := Q.toFilling.isEmpty₀
  have : IsEmpty Q.toFilling.bare.base₀.M := Q.toFilling.isEmpty₀
  refine rtExtended_vector_glued hZ hfin f g hg e he _ _ ?_
  refine ((fillingColours Q.toFilling).figure_toDecorated (baseOutlet Q.toFilling.bare)
    Q.lagrangian Q.isLagrangian Q.weight).trans ?_
  rw [figure_fillingColours_graphImage F hF]
  · exact congrArg (fun G => BordismFigure.map g.j₀ G) ((fillingColours P.toFilling).figure_toDecorated
      (baseOutlet P.toFilling.bare) P.lagrangian P.isLagrangian P.weight).symm
  · exact fun w _ => g.contMDiff₀.mdifferentiableAt (by simp)

/-- **The vector of a disjoint union of fillings is the product of their vectors.** -/
theorem bridgedVector_union
    {P P' Q : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat}
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.bare.base₁.DisjointUnion P'.bare.base₁ Q.bare.base₁)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hc : IsCompl (Set.range F.index) (Set.range F'.index))
    (hw : Q.weight = P.weight + P'.weight) :
    (rtExtended PUnit.{1} PUnit.unit hZ hfin).tensorIso D₁ (bridgedVector hZ hfin Q) =
      bridgedVector hZ hfin P ⊗ₜ[k] bridgedVector hZ hfin P' := by
  have : IsEmpty P.bare.toXCobordism.base₀.M := P.toFilling.isEmpty₀
  have : IsEmpty P.toFilling.bare.base₀.M := P.toFilling.isEmpty₀
  have : IsEmpty P'.bare.toXCobordism.base₀.M := P'.toFilling.isEmpty₀
  have : IsEmpty P'.toFilling.bare.base₀.M := P'.toFilling.isEmpty₀
  have : IsEmpty Q.bare.toXCobordism.base₀.M := Q.toFilling.isEmpty₀
  have : IsEmpty Q.toFilling.bare.base₀.M := Q.toFilling.isEmpty₀
  have hP := (fillingColours P.toFilling).figure_toDecorated (baseOutlet P.toFilling.bare)
    P.lagrangian P.isLagrangian P.weight
  have hP' := (fillingColours P'.toFilling).figure_toDecorated (baseOutlet P'.toFilling.bare)
    P'.lagrangian P'.isLagrangian P'.weight
  have hQ := ((fillingColours Q.toFilling).figure_toDecorated (baseOutlet Q.toFilling.bare)
    Q.lagrangian Q.isLagrangian Q.weight).trans (figure_fillingColours_union F F'
      hc.sup_eq_top
      (fun w _ => D₀.isLocalDiffeomorph_i.contMDiff.mdifferentiableAt (by simp))
      fun w _ => D₀.isLocalDiffeomorph_j.contMDiff.mdifferentiableAt (by simp))
  exact rtExtended_vector_union hZ hfin D₀ D₁ hi hj hw _ _ _
    ((congrArg Prod.fst hQ).trans (congrArg₂ (fun G G' => (BordismFigure.map D₀.i G).1 ∪
      (BordismFigure.map D₀.j G').1) hP.symm hP'.symm))
    ((congrArg Prod.snd hQ).trans (congrArg₂ (fun G G' => (BordismFigure.map D₀.i G).2 ∪
      (BordismFigure.map D₀.j G').2) hP.symm hP'.symm))

omit [Preadditive A] [Linear k A] [MonoidalPreadditive A] [BraidedCategory A] in
/-- **Without a graph the vector is the image of the unit under the cobordism.** -/
theorem fillingVector_withoutRibbons (W : WeightedXCobordism X x)
    [IsEmpty W.toXCobordism.base₀.M]
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface A))
      (S' := baseSurface A W.base₁) (outletBordism A W)) (hG : G.figure = (∅, ∅)) :
    fillingVector map ε ⟨outletBordism A W, G, W.weight⟩ =
      (rtExtended X x hZ hfin).τ W
        (((rtExtended X x hZ hfin).unitIso W.base₀ ‹_›).symm 1) := by
  let g := rtEmpty (C := A) W.base₀ ‹_›
  have key : ∀ (B : BordismB (DecoratedSurface.empty : DecoratedSurface A).surface
      (baseSurface A W.base₁).surface) (_ : outletBordism A W = B)
      (G' : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface A))
        (S' := baseSurface A W.base₁) B), G'.figure = (∅, ∅) →
      map ⟨outletBordism A W, G, W.weight⟩ = map ⟨B, G', W.weight⟩ := by
    rintro _ rfl G' hG'
    exact map_eq_of_figure hZ (hG.trans hG'.symm) _
  have hfig : ((rtCobordism (C := A) W).graph.relabelIn g).figure = (∅, ∅) :=
    CobordismGraph.figure_withoutRibbons (S := rtSurface W.base₀) (S' := rtSurface W.base₁)
      rfl rfl (cobordismBordism W.toXCobordism)
  have h := (key _ (bordism_baseOutlet W.toXCobordism g.toDiffeomorph g.preserves)
    ((rtCobordism (C := A) W).graph.relabelIn g) hfig).trans (map_relabelIn hZ (rtCobordism W) g)
  exact LinearMap.congr_fun (congrArg (fun F => (ε.hom ≫ F).hom) h) (1 : k)

/-- The vector of the empty graph in a cobordism is the image of the unit. -/
theorem bridgedVector_of_cobordism (W : WeightedXCobordism PUnit.{1} PUnit.unit)
    (h₀ : IsEmpty W.base₀.toXManifold.M) :
    let V := rtExtended PUnit.{1} PUnit.unit hZ hfin
    bridgedVector hZ hfin
        (⟨ofCobordism (BraidedGCrossed.overPUnit k A) pointConcat W.toXCobordism h₀,
          W.lagrangian₁, W.isLagrangian₁, W.weight⟩ :
          ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat) =
      V.τ W ((V.unitIso W.base₀ h₀).symm 1) := by
  have : IsEmpty W.toXCobordism.base₀.M := h₀
  refine fillingVector_withoutRibbons hZ hfin W _ ?_
  refine (GraphColours.figure_toDecorated _ _ _ _ W.weight).trans
    (Prod.ext (Set.eq_empty_of_forall_notMem ?_) (Set.eq_empty_of_forall_notMem ?_))
  · rintro _ ⟨⟨c, _⟩, -⟩
    exact c.elim0
  · rintro _ ⟨c, -⟩
    exact c.elim0

/-- The subspace spanned by the carried vectors of the fillings over the point, in any manifold
with that boundary. -/
def bridgedSpan (M : ExtendedXSurface X x) :
    Submodule k ((rtExtended X x hZ hfin).space M) :=
  Submodule.span k {y | ∃ (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (e : P.surface.Iso (forgetSurface M)),
    y = (rtExtended PUnit.{1} PUnit.unit hZ hfin).act e (bridgedVector hZ hfin P)}

/-- The carried vector of a filling lies in the span. -/
theorem act_bridgedVector_mem {M : ExtendedXSurface X x}
    (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (e : P.surface.Iso (forgetSurface M)) :
    (rtExtended PUnit.{1} PUnit.unit hZ hfin).act e (bridgedVector hZ hfin P) ∈
      bridgedSpan hZ hfin M :=
  Submodule.subset_span ⟨P, e, rfl⟩

/-- Isomorphisms keep the spans. -/
theorem act_mem_bridgedSpan {M N : ExtendedXSurface X x} (f : M.Iso N)
    {y : (rtExtended X x hZ hfin).space M} (hy : y ∈ bridgedSpan hZ hfin M) :
    (rtExtended X x hZ hfin).act f y ∈ bridgedSpan hZ hfin N := by
  induction hy using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨P, e, rfl⟩ := hm
    refine (congrArg (· ∈ bridgedSpan hZ hfin N) ?_).mpr
      (act_bridgedVector_mem hZ hfin P (isoTrans e (forgetIso f)))
    exact (LinearEquiv.congr_fun ((rtExtended PUnit.{1} PUnit.unit hZ hfin).act_comp e
      (forgetIso f) (isoTrans e (forgetIso f)) fun _ => rfl)
        (bridgedVector hZ hfin P)).symm
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- Cobordisms keep the spans. -/
theorem τ_mem_bridgedSpan (W : WeightedXCobordism X x)
    {y : (rtExtended X x hZ hfin).space W.base₀} (hy : y ∈ bridgedSpan hZ hfin W.base₀) :
    (rtExtended X x hZ hfin).τ W y ∈ bridgedSpan hZ hfin W.base₁ := by
  induction hy using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨P, e, rfl⟩ := hm
    obtain ⟨Q, a, g, F, ha, hF, -, hg⟩ := exists_isGlued P W.forgetTarget e
    have h := bridgedVector_glued hZ hfin hg ha F hF.surjective
    have key : (rtExtended PUnit.{1} PUnit.unit hZ hfin).act (isoSymm a)
        (bridgedVector hZ hfin Q) = (rtExtended PUnit.{1} PUnit.unit hZ hfin).τ W.forgetTarget
        ((rtExtended PUnit.{1} PUnit.unit hZ hfin).act e (bridgedVector hZ hfin P)) :=
      (congrArg ((rtExtended PUnit.{1} PUnit.unit hZ hfin).act (isoSymm a)) h).trans
        ((act_symm_apply _ a _).trans (LinearEquiv.symm_apply_apply _ _))
    exact (congrArg (· ∈ bridgedSpan hZ hfin W.base₁) key).mp
      (act_bridgedVector_mem hZ hfin (M := W.base₁) Q (isoSymm a))
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- Products keep the spans. -/
theorem tensor_mem_bridgedSpan {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    {y : (rtExtended X x hZ hfin).space M} (hy : y ∈ bridgedSpan hZ hfin M)
    {z : (rtExtended X x hZ hfin).space N} (hz : z ∈ bridgedSpan hZ hfin N) :
    ((rtExtended X x hZ hfin).tensorIso D).symm (y ⊗ₜ z) ∈ bridgedSpan hZ hfin L := by
  induction hy, hz using Submodule.span_induction₂ with
  | mem_mem _ _ hm hn =>
    obtain ⟨P, e, rfl⟩ := hm
    obtain ⟨P', e', rfl⟩ := hn
    obtain ⟨Q, D₀, D₁, F, F', hi, hj, hc, hw⟩ := exists_extendedFilling_sum P P'
    obtain ⟨h, hhi, hhj⟩ := exists_iso_of_unions D₁ (forgetUnion D) e e'
    let V := rtExtended PUnit.{1} PUnit.unit hZ hfin
    have hn := LinearMap.congr_fun (V.tensorIso_natural D₁ (forgetUnion D) e e' h hhi hhj)
      (bridgedVector hZ hfin Q)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hn
    replace hn := hn.trans ((congrArg (TensorProduct.map _ _)
      (bridgedVector_union hZ hfin D₀ D₁ F F' hi hj hc hw)).trans (TensorProduct.map_tmul _ _ _ _))
    have key : V.act h (bridgedVector hZ hfin Q) = (V.tensorIso (forgetUnion D)).symm
        (V.act e (bridgedVector hZ hfin P) ⊗ₜ V.act e' (bridgedVector hZ hfin P')) :=
      (LinearEquiv.eq_symm_apply _).2 hn
    exact (congrArg (· ∈ bridgedSpan hZ hfin L) key).mp (act_bridgedVector_mem hZ hfin Q h)
  | zero_left b _ => simp
  | zero_right a _ => simp
  | add_left a b c _ _ _ ha hb => rw [TensorProduct.add_tmul, map_add]; exact add_mem ha hb
  | add_right a b c _ _ _ ha hb => rw [TensorProduct.tmul_add, map_add]; exact add_mem ha hb
  | smul_left r a b _ _ ha =>
    rw [← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ r ha
  | smul_right r a b _ _ ha =>
    rw [TensorProduct.tmul_smul, map_smul]
    exact Submodule.smul_mem _ r ha

/-- The units lie in the spans. -/
theorem unit_mem_bridgedSpan (M : ExtendedXSurface X x) (hM : IsEmpty M.toXManifold.M) :
    ((rtExtended X x hZ hfin).unitIso M hM).symm 1 ∈ bridgedSpan hZ hfin M := by
  let V := rtExtended PUnit.{1} PUnit.unit hZ hfin
  let P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat :=
    ⟨ofCobordism (BraidedGCrossed.overPUnit k A) pointConcat
      (cylW (forgetSurface M) 0).toXCobordism hM, M.lagrangian, M.isLagrangian, 0⟩
  have key : V.act (isoRefl (forgetSurface M)) (bridgedVector hZ hfin P) =
      (V.unitIso (forgetSurface M) hM).symm 1 :=
    (act_eq_refl V _ (fun _ => rfl) _).trans
      ((bridgedVector_of_cobordism hZ hfin (cylW (forgetSurface M) 0) hM).trans
        (τ_cylW (forgetSurface M) V _))
  exact (congrArg (· ∈ bridgedSpan hZ hfin M) key).mp
    (act_bridgedVector_mem hZ hfin (M := M) P (isoRefl (forgetSurface M)))

end ShortProofs.SurgeryHQFT

end
