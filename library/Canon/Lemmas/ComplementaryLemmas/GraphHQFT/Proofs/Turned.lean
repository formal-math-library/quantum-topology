/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.Proofs.TurnedWeight
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.TurnedClosure
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism

/-!
# Turned extended graphs

An extended graph from a surface `M` to the empty surface is turned into one that fills `M` with the
opposite orientation.  A composite along `M` is then the disjoint union with an elbow glued on.

## Main definitions

* `ComplementaryLemmas.ExtendedQuotient.UprightGraph`: the upright extended coloured graphs between two
  surfaces.
* `ComplementaryLemmas.ExtendedQuotient.IsTurned`: an extended graph is turned into another one.

## Main results

* `ComplementaryLemmas.ExtendedQuotient.exists_isTurned`,
  `ComplementaryLemmas.ExtendedQuotient.exists_isTurned_left`: every graph can be turned.
-/

open Set AlgebraicTopology CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT
open DefectTQFT.ExtendedXSurface
open DefectTQFT.ExtendedColouredXGraph FurtherTheory.GraphHQFT FieldTheoryResults.HQFTUnique
open ShortProofs.SurgeryHQFT (revSurface capW unionData)
open ComplementaryLemmas.SurgeryQuotient (Turned exists_turned exists_turned_left exists_joined_glued)

universe w w' v' v u

noncomputable section

namespace ComplementaryLemmas.ExtendedQuotient

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ExtendedXSurface X x}

variable (S φ) in
/-- The upright extended coloured graphs from the surface `M` to the surface `N`. -/
abbrev UprightGraph (M N : ExtendedXSurface X x) : Type _ :=
  {P : ExtendedColouredXGraph (M.coloured S φ) (N.coloured S φ) // P.graph.IsUpright}

/-- Every composite of `P'` and a graph `P` along `M` is also the disjoint union of `P` and `F`,
with the elbow over `M` glued on. -/
def IsTurned (P' : UprightGraph S φ M (empty X x))
    (F : UprightGraph S φ (empty X x) (revSurface M)) : Prop :=
  ∀ (P : UprightGraph S φ (empty X x) M) (Q : UprightGraph S φ (empty X x) (empty X x)),
    P.1.IsComposite P'.1 Q.1 → ∃ (J : UprightGraph S φ (empty X x) (capW M 0).base₀)
      (Q' : UprightGraph S φ (empty X x) (capW M 0).base₁),
      ExtendedColouredXGraph.IsUnion (unionData M (revSurface M) (capUnion M.toXManifold))
        P.1 F.1 J.1 ∧
      J.1.IsComposite (.ofXCobordism S φ (capW M 0)) Q'.1 ∧
      Q'.1.toColouredXGraph = Q.1.toColouredXGraph ∧ Q'.1.weight = Q.1.weight

variable (X x) in
/-- The disjoint union of two empty surfaces is empty. -/
def emptyUnion : (Model.emptyX X x 2).DisjointUnion (Model.emptyX X x 2) (Model.emptyX X x 2) where
  i := id
  j := id
  isLocalDiffeomorph_i m := (isEmpty_empty (X := X) (x := x)).elim m
  isLocalDiffeomorph_j m := (isEmpty_empty (X := X) (x := x)).elim m
  injective_i := Function.injective_id
  injective_j := Function.injective_id
  isPreserving_i m := (isEmpty_empty (X := X) (x := x)).elim m
  isPreserving_j m := (isEmpty_empty (X := X) (x := x)).elim m
  isCompl_range := ⟨disjoint_left.2 fun m => (isEmpty_empty (X := X) (x := x)).elim m,
    codisjoint_iff.2 (eq_univ_of_forall fun m => (isEmpty_empty (X := X) (x := x)).elim m)⟩
  basepoints := Set.ext fun m => (isEmpty_empty (X := X) (x := x)).elim m
  charMap_i m := (isEmpty_empty (X := X) (x := x)).elim m
  charMap_j m := (isEmpty_empty (X := X) (x := x)).elim m

/-- Read backwards, a graph has the same classes. -/
theorem range_restrict_of_turned {F : (revSurface M).Filling S φ} {hF : F.graph.IsUpright}
    {R : ExtendedColouredXGraph (M.coloured S φ) ((empty X x).coloured S φ)}
    (T : Turned R.toCobordism (F.toCobordism.filling isEmpty_empty hF)) :
    LinearMap.range (restrict F.target) = LinearMap.range (restrict R.source) := by
  let t : C(F.space.W, R.space.W) := ⟨T.toDiffeomorph, T.toDiffeomorph.continuous⟩
  have h : restrict R.source = restrict F.target ∘ₗ singularCohomologyB.map ℝ ℝ 1 t :=
    (congrArg (singularCohomologyB.map ℝ ℝ 1)
      (ContinuousMap.ext fun m => (T.apply_target m).symm)).trans
        (singularCohomologyB.map_comp ℝ ℝ 1 t _)
  exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
    (CGP.surjective_map_of_leftInverse t ⟨T.toDiffeomorph.symm, T.toDiffeomorph.symm.continuous⟩
      T.toDiffeomorph.symm_apply_apply))).symm.trans (congrArg LinearMap.range h).symm

/-- A graph that is read backwards is turned. -/
theorem isTurned_of_turned {P' : UprightGraph S φ M (empty X x)}
    {F : UprightGraph S φ (empty X x) (revSurface M)}
    (T : Turned P'.1.toCobordism (F.1.toCobordism.filling isEmpty_empty F.2))
    (hF : F.1.weight = P'.1.weight) : IsTurned P' F := by
  intro P Q h
  have he : IsEmpty (empty X x).toXManifold.M := isEmpty_empty
  obtain ⟨⟨D⟩, -⟩ := id h
  obtain ⟨J, Q', ⟨hJ⟩, ⟨hQ⟩, hQ'⟩ := exists_joined_glued he he P.2 P'.2 Q.2 D T
  have hU : IsUnion (unionData M (revSurface M) (capUnion M.toXManifold)) P.1 F.1
      ⟨J.cobordism he, P.1.weight + F.1.weight⟩ := by
    have hJ' := hJ.disjointUnion he he he (.ofXManifold (emptyUnion X x))
    rw [P.1.cobordism_filling he P.2, F.1.cobordism_filling he F.2] at hJ'
    exact ⟨⟨_, _, fun _ => rfl, fun _ => rfl, ⟨hJ'⟩⟩, rfl⟩
  exact ⟨⟨⟨J.cobordism he, P.1.weight + F.1.weight⟩, J.isFilling.2⟩,
    ⟨⟨Q'.cobordism he, Q.1.weight⟩, Q'.isFilling.2⟩, hU,
    isComposite_capW h hF (range_restrict_of_turned T) hU ⟨hQ.composite he⟩ rfl, hQ', rfl⟩

/-- **Every graph out of a surface is turned** into some graph that fills the surface with the
opposite orientation. -/
theorem exists_isTurned (P' : UprightGraph S φ M (empty X x)) : ∃ F, IsTurned P' F := by
  have he : IsEmpty (empty X x).toXManifold.M := isEmpty_empty
  obtain ⟨F, ⟨T⟩⟩ := exists_turned P'.1.toCobordism he P'.2
  exact ⟨⟨⟨F.cobordism he, P'.1.weight⟩, F.isFilling.2⟩, isTurned_of_turned T rfl⟩

/-- **Every graph that fills the surface with the opposite orientation** is made by turning one. -/
theorem exists_isTurned_left (F : UprightGraph S φ (empty X x) (revSurface M)) :
    ∃ P' : UprightGraph S φ M (empty X x), IsTurned P' F := by
  obtain ⟨R, hR, ⟨T⟩⟩ := exists_turned_left (N := (empty X x).toXManifold)
    (F.1.toCobordism.filling isEmpty_empty F.2) isEmpty_empty
  exact ⟨⟨⟨R, F.1.weight⟩, hR⟩, isTurned_of_turned T rfl⟩

end ComplementaryLemmas.ExtendedQuotient

end
