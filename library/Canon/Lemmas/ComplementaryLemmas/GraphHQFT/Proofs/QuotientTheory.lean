/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs
import Canon.Lemmas.AlgebraicTopology.HQFT.HomIso
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.QuotientTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.AnomalyFreeTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Unique
import Canon.Lemmas.Supplements.GraphHQFT.Proofs.ExtendedUnique

/-!
# The surgery HQFT with gluing anomaly of an anomaly free category

For an anomaly free category and its canonical rank, the surgery HQFT with gluing anomaly is the
quotient of the spaces of coloured graphs, with Lagrangian subspaces and weights forgotten.

## Main results

* `ComplementaryLemmas.SurgeryQuotient.IsGraphInvariant.eq`: the numbers of closed graphs are unique.
* `ComplementaryLemmas.SurgeryQuotient.isSurgeryExtendedHQFT_iff_isIsomorphic`: the comparison.
* `ComplementaryLemmas.SurgeryQuotient.exists_isSurgeryHQFT_iff_nonempty_iso`: the surgery HQFT exists and
  is unique.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.HQFTUnique
open FurtherTheory FurtherTheory.GraphHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ComplementaryLemmas.SurgeryQuotient

section

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- The numbers of coloured graphs in closed manifolds are unique. -/
theorem IsGraphInvariant.eq [PathConnectedSpace X] {hS : IsAnomalyFree S}
    {t t' : ColouredXGraph S φ → k} (ht : IsGraphInvariant hS t) (ht' : IsGraphInvariant hS t')
    (P : ColouredFilling S φ (Model.emptyX X x 2)) :
    t P.toColouredXGraph = t' P.toColouredXGraph := by
  have h : IsEmpty (Model.emptyX X x 2).toHomotopy.M :=
    inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)
  induction hn : Nat.card (ConnectedComponents P.space.W) using Nat.strong_induction_on
    generalizing P with | _ c ih
  subst hn
  rcases isEmpty_or_nonempty P.space.W with hW | hW
  · rw [ht.eq_one P hW, ht'.eq_one P hW]
  by_cases hc : ConnectedSpace P.space.W
  · obtain ⟨Q, ⟨T⟩⟩ := exists_drawing φ P.isFilling
      (P.target.toDiffeomorph.symm.toEquiv.isEmpty) hc
    obtain ⟨N, J, hJ⟩ := hS.isModularGraded.isFusionGraded.exists_representativeSet
    rw [ht.eq_value P Q T hJ, ht'.eq_value P Q T hJ]
  · obtain ⟨P₁, P₂, h₁, h₂, ⟨U⟩⟩ := P.exists_split h hW hc
    rw [ht.eq_mul U, ht'.eq_mul U, ih _ h₁ P₁ rfl, ih _ h₂ P₂ rfl]

/-- A theory that is isomorphic to a surgery theory with gluing anomaly is one. -/
theorem isSurgeryExtendedHQFT_of_isIsomorphic {D : k} {E E' : ExtendedHQFT X x k}
    (hE : IsSurgeryExtendedHQFT S D φ E) (h : E.IsIsomorphic E') :
    IsSurgeryExtendedHQFT S D φ E' := by
  obtain ⟨hX, hS, hD, v, hspan, hpush, hunion, hclosed⟩ := hE
  obtain ⟨ρ, -, hτ, htensor, hunit⟩ := h
  refine ⟨hX, hS, hD, fun {M} P hP => ρ M (v P hP), fun M => eq_top_iff.2 ?_,
    fun W P hP Q hQ hW => ?_, fun U P hP P' hP' Q hQ hU => ?_, fun P hP Q T N J hJ => ?_⟩
  · refine (LinearMap.range_eq_top.2 (ρ M).surjective).ge.trans ?_
    rw [← Submodule.map_top, ← hspan M, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨P, hP, rfl⟩
  · exact (congrArg (ρ _) (hpush W P hP Q hQ hW)).trans (LinearMap.congr_fun (hτ W) _)
  · refine (LinearMap.congr_fun (htensor U) _).trans ?_
    exact (congrArg (TensorProduct.map _ _) (hunion U P hP P' hP' Q hQ hU)).trans
      (TensorProduct.map_tmul _ _ _ _)
  · exact (LinearMap.congr_fun (hunit _ _) _).trans (hclosed P hP Q T N J hJ)

end

/-- **The surgery HQFT with gluing anomaly agrees with the quotient of spaces of graphs.**  Over an
anomaly free `G`-modular category there is an HQFT `τ` with target a `K(G, 1)` whose spaces are the
quotients of the spaces of coloured graphs that fill a surface, with the relations that come from
the surgery formula for closed graphs.  For every such `τ`, a theory on extended surfaces and
weighted cobordisms is the surgery HQFT with gluing anomaly, for the canonical rank, if and only if
it is isomorphic to `τ` with Lagrangian subspaces and weights forgotten. -/
theorem isSurgeryExtendedHQFT_iff_isIsomorphic {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] {X : Type v'} [TopologicalSpace X] {x : X} (T : PointedEilenbergMacLaneOne G X x)
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    {S : BraidedGCrossed k G C} (hC : S.IsGModular) (hS : IsAnomalyFree S) :
    (∃ τ, IsSurgeryQuotient hS T.fundamentalGroupEquiv τ) ∧
      ∀ τ, IsSurgeryQuotient hS T.fundamentalGroupEquiv τ → ∀ E : ExtendedHQFT X x k,
        IsSurgeryExtendedHQFT S hS.canonicalRank T.fundamentalGroupEquiv E ↔
          (ExtendedHQFT.ofHQFT τ).IsIsomorphic E := by
  have := (isGModular_iff.1 hC).1
  obtain ⟨E₀, hE₀, -, -, h⟩ :=
    exists_surgeryHQFT_proved x T S hC _ (isNeutralRank_canonicalRank hS)
  obtain ⟨τ₀, hτ₀, -⟩ := h fun N I hI => ⟨hS.neutralGaussSum_eq_canonicalRank hI true,
    hS.neutralGaussSum_eq_canonicalRank hI false⟩
  refine ⟨⟨τ₀, ?_⟩, fun τ hτ E => ?_⟩
  · obtain ⟨_, _, _, hτ⟩ := isSurgeryHQFT_iff.1 (isSurgeryExtendedHQFT_ofHQFT_iff.1 hτ₀)
    exact hτ
  · have h := isSurgeryExtendedHQFT_ofHQFT_iff.2 (isSurgeryHQFT_iff.2 ⟨hE₀.1, hS, rfl, hτ⟩)
    exact ⟨Supplements.isIsomorphic_of_isSurgeryExtendedHQFT h,
      isSurgeryExtendedHQFT_of_isIsomorphic h⟩

/-- **The surgery HQFT of an anomaly free category exists and is unique.**  Over an anomaly free
`G`-modular category there is an HQFT `τ` with target a `K(G, 1)` that is the quotient of the spaces
of coloured graphs, and a theory is the surgery HQFT if and only if it is isomorphic to `τ`. -/
theorem exists_isSurgeryHQFT_iff_nonempty_iso {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] {X : Type v'} [TopologicalSpace X] {x : X} (T : PointedEilenbergMacLaneOne G X x)
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    {S : BraidedGCrossed k G C} (hC : S.IsGModular) (hS : IsAnomalyFree S) :
    ∃ τ : HQFT.{0} X x 2 k, IsSurgeryQuotient hS T.fundamentalGroupEquiv τ ∧
      ∀ H, DefectTQFT.IsSurgeryHQFT S hS.canonicalRank T.fundamentalGroupEquiv H ↔
        Nonempty (τ ≅ H) := by
  have := (isGModular_iff.1 hC).1
  have := T.isEilenbergMacLaneOne.1
  obtain ⟨τ, hτ⟩ := (isSurgeryExtendedHQFT_iff_isIsomorphic T hC hS).1
  have h := isSurgeryHQFT_iff.2 ⟨T.isEilenbergMacLaneOne, hS, rfl, hτ⟩
  refine ⟨τ, hτ, fun H => ⟨fun hH =>
    nonempty_iso_iff.2 (exists_hom_bijective_of_isSurgeryHQFT h hH), fun i => ?_⟩⟩
  obtain ⟨f, hf⟩ := nonempty_iso_iff.1 i
  exact isSurgeryExtendedHQFT_ofHQFT_iff.1 (isSurgeryExtendedHQFT_of_isIsomorphic
    (isSurgeryExtendedHQFT_ofHQFT_iff.2 h) ⟨fun M => .ofBijective _ (hf M.toXManifold),
      fun g => f.app_act _, fun W => f.app_τ _, fun U => f.app_tensor _, fun M => f.app_unit _⟩)

end ComplementaryLemmas.SurgeryQuotient

end
