/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.UnionDiffeomorph
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.ClosedSplit
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Empty
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingWitness

/-!
# Gluings, disjoint unions and parts of extended fillings

Every filling carries extension data; a weighted cobordism without graph glues to an extended
filling with the weight corrected by the Maslov index; extended fillings have disjoint unions, and
closed ones split along open and closed parts.

## Main results

* `ShortProofs.SurgeryHQFT.exists_extendedFilling_over`: extension data over an isomorphism.
* `ShortProofs.SurgeryHQFT.exists_extendedFilling_glued`: the glued extended filling.
* `ShortProofs.SurgeryHQFT.exists_extendedFilling_sum`: the disjoint union.
* `ShortProofs.SurgeryHQFT.exists_extendedFilling_split`: the parts of a closed extended filling.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT AlgebraicTopology FieldTheoryResults.SurgeryHQFT
  FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A filling of the surface under an extended X-surface is an extended filling of it**, with
any weight. -/
theorem exists_extendedFilling_over (P : Filling S φ) (M : ExtendedXSurface X x)
    (e : P.surface.XHomeomorph M.toXManifold) (n : ℤ) :
    ∃ (L : Submodule ℝ (singularCohomologyB ℝ P.surface.M ℝ 1))
      (hL : (toClosedSurface P.surface).IsLagrangianB L)
      (e' : (ExtendedFilling.mk P L hL n).surface.Iso M), e'.toXHomeomorph = e := by
  obtain ⟨L, hL⟩ : ∃ L, L = M.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
      (⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ : C(P.surface.M, M.toXManifold.M))) :=
    ⟨_, rfl⟩
  refine ⟨L, ?_, ⟨e, hL.symm⟩, rfl⟩
  let e' : M.toXManifold.XHomeomorph P.surface := e.symm
  suffices heq : L = M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨e'.toDiffeomorph, e'.toDiffeomorph.continuous⟩ : C(M.toXManifold.M, P.surface.M))) from
    heq ▸ isLagrangianB_comap_xHomeomorph e' M.isLagrangian
  have left : ∀ a, singularCohomologyB.map ℝ ℝ 1
      (⟨e'.toDiffeomorph, e'.toDiffeomorph.continuous⟩ : C(M.toXManifold.M, P.surface.M))
      (singularCohomologyB.map ℝ ℝ 1
        (⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ : C(P.surface.M, M.toXManifold.M)) a) = a :=
    fun a => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ : C(_, _)).comp
          ⟨e'.toDiffeomorph, e'.toDiffeomorph.continuous⟩ = ContinuousMap.id _ from
          ContinuousMap.ext e.toDiffeomorph.apply_symm_apply, singularCohomologyB.map_id]
      rfl
  rw [hL]
  refine Submodule.ext fun a => ?_
  constructor
  · rintro ⟨b, hb, rfl⟩
    show _ ∈ M.lagrangian
    rw [left b]
    exact hb
  · intro ha
    obtain ⟨b, rfl⟩ := surjective_map_diffeomorph e.toDiffeomorph a
    exact ⟨b, left b ▸ ha, rfl⟩

/-- Every filling has extension data with any weight. -/
theorem exists_extendedFilling (P : Filling S φ) (n : ℤ) :
    ∃ Q : ExtendedFilling S φ, Q.toFilling = P ∧ Q.weight = n := by
  obtain ⟨L, hL⟩ :=
    BordismB.ClosedOrientedManifold.exists_isLagrangianB (toClosedSurface P.surface)
  exact ⟨⟨P, L, hL, n⟩, rfl, rfl⟩

/-- **A weighted cobordism without graph glues to an extended filling of its incoming base.** -/
theorem exists_extendedFilling_glued (P : ExtendedFilling S φ) (W : WeightedXCobordism X x)
    (f : P.surface.Iso W.base₀) :
    ∃ (Q : ExtendedFilling S φ)
      (g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
        (P.attachIso W f).toXHomeomorph)
      (e : W.base₁.Iso Q.surface) (F : P.toFilling.GraphImage Q.toFilling g.j₀),
      (∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m) ∧
      Function.Bijective F.index ∧
      (∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) ∧
      WeightedXCobordism.IsGluing P.bare W.forgetTarget Q.bare (P.attachIso W f) g := by
  obtain ⟨Q, g, e, F, he, hb, hmap⟩ :=
    exists_filling_glued P.toFilling W.toXCobordism f.toXHomeomorph
  obtain ⟨β, hβ, -⟩ := P.bare.isLagrangian₁
  let Q' : ExtendedFilling S φ :=
    ⟨Q, W.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩),
      isLagrangianB_comap_xHomeomorph (M := W.toXCobordism.xBase₁) (N := Q.surface) e
        W.isLagrangian₁,
      P.weight + W.weight - β.maslovIndexB P.bare.pushLagrangian P.bare.lagrangian₁
          (W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
            ⟨(P.attachIso W f).toXHomeomorph.toDiffeomorph,
              (P.attachIso W f).toXHomeomorph.toDiffeomorph.continuous⟩))⟩
  have heq : Submodule.map (singularCohomologyB.map ℝ ℝ 1
      (⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ : C(_, _))) Q'.lagrangian = W.lagrangian₁ :=
    Submodule.map_comap_eq_of_surjective (surjective_map_diffeomorph e.toDiffeomorph) _
  refine ⟨Q', g, ⟨e, heq⟩, F, he, hb, hmap, Submodule.map_bot _, ?_, β, hβ, rfl⟩
  have hc : (⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩ :
      C(W.toXCobordism.xBase₁.M, Q.surface.M)) =
        ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ :=
    ContinuousMap.ext fun m => (he m).symm
  exact (congrArg (fun c => Submodule.map (singularCohomologyB.map ℝ ℝ 1 c) Q'.lagrangian) hc).trans
    heq

/-- **Two extended fillings have a disjoint union**, whose weight is the sum of theirs. -/
theorem exists_extendedFilling_sum (P P' : ExtendedFilling S φ) :
    ∃ (Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) ∧
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) ∧
      IsCompl (Set.range F.index) (Set.range F'.index) ∧
      Q.weight = P.weight + P'.weight := by
  obtain ⟨Q, D₀, D₁, F, F', hi, hj, hcompl⟩ := exists_filling_sum P.toFilling P'.toFilling
  exact ⟨⟨Q, _, isLagrangianB_union P.surface P'.surface Q.surface D₁, P.weight + P'.weight⟩, D₀,
    ⟨D₁, rfl⟩, F, F', hi, hj, hcompl, rfl⟩

/-- **A closed extended filling splits along an open and closed part**, the part taking the
weight `n`. -/
theorem exists_extendedFilling_split (P : ExtendedFilling S φ)
    (h : IsEmpty P.surface.toXManifold.M) (V : TopologicalSpace.Opens P.toFilling.bare.W)
    (hV : IsClosed (V : Set P.toFilling.bare.W)) (n : ℤ) :
    ∃ (P₁ P₂ : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P₁.toFilling.bare P₂.toFilling.bare P.toFilling.bare)
      (D₁ : P₁.surface.DisjointUnion P₂.surface P.surface)
      (F : P₁.toFilling.GraphImage P.toFilling D₀.i)
      (F' : P₂.toFilling.GraphImage P.toFilling D₀.j),
      IsEmpty P₁.surface.toXManifold.M ∧ IsEmpty P₂.surface.toXManifold.M ∧
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) ∧
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) ∧
      IsCompl (Set.range F.index) (Set.range F'.index) ∧
      Set.range D₀.i = V ∧ P₁.weight = n ∧ P.weight = P₁.weight + P₂.weight := by
  obtain ⟨P₁, P₂, D₀, D₁, F, F', h₁, h₂, hi, hj, hcompl, hrange⟩ :=
    exists_split P.toFilling h V hV
  have : IsEmpty (toClosedSurface P₁.surface).carrier := h₁
  have : IsEmpty (toClosedSurface P₂.surface).carrier := h₂
  have : Subsingleton (singularCohomologyB ℝ P.toFilling.surface.M ℝ 1) := by
    have : IsEmpty P.toFilling.surface.M := h
    have := AlgebraicTopology.isEmpty_singularSimplex (X := P.toFilling.surface.M) 1
    unfold singularCohomologyB
    infer_instance
  exact ⟨⟨P₁, ⊥, BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, n⟩,
    ⟨P₂, ⊥, BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, P.weight - n⟩,
    D₀, ⟨D₁, @Subsingleton.elim _
      (inferInstanceAs (Subsingleton (Submodule ℝ
        (singularCohomologyB ℝ P.toFilling.surface.M ℝ 1)))) _ _⟩,
    F, F', h₁, h₂, hi, hj, hcompl, hrange, rfl,
    (add_sub_cancel n P.weight).symm⟩

end ShortProofs.SurgeryHQFT

end
