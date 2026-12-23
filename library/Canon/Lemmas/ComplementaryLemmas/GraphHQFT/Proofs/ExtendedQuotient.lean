/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.Proofs.QuotientTheory
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.Proofs.Turned
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightComposite

/-!
# The surgery theory with gluing anomaly as a quotient

The extended coloured graphs that fill a surface span a vector space, and those out of the surface
span another one.  The surgery formula for graphs in closed manifolds defines a pairing of both.

## Main results

* `ComplementaryLemmas.ExtendedQuotient.isSurgeryExtendedHQFT_iff_quotient`: the surgery theory has the
  quotients by the right radicals of these pairings as its spaces.
* `ComplementaryLemmas.ExtendedQuotient.exists_isSurgeryExtendedHQFT_iff_isIsomorphic`: it exists and is
  unique.
* `ComplementaryLemmas.ExtendedQuotient.surgeryValue_eq_surgeryValue`: the surgery formula does not depend
  on the presentation.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT DefectTQFT.ExtendedXSurface
open DefectTQFT.ExtendedColouredXGraph FurtherTheory.GraphHQFT FieldTheoryResults.HQFTUnique
open AlgebraicTopology
open Submodule.Quotient (mk)
open ShortProofs.SurgeryHQFT (revSurface capW unionData eq_zero_of_capPairing_weight)
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ComplementaryLemmas.ExtendedQuotient

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Vectors

variable {E : ExtendedHQFT X x k}
  (v : ∀ {M : ExtendedXSurface X x}, UprightGraph S φ (empty X x) M → E.space M)
  (hspan : ∀ M : ExtendedXSurface X x, Submodule.span k (range (v (M := M))) = ⊤)
  (hglue : ∀ (W : WeightedXCobordism X x) (P : UprightGraph S φ (empty X x) W.base₀)
    (Q : UprightGraph S φ (empty X x) W.base₁),
    P.1.IsComposite (.ofXCobordism S φ W) Q.1 → v Q = E.τ W (v P))
  (hunion : ∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L)
    (P : UprightGraph S φ (empty X x) M) (P' : UprightGraph S φ (empty X x) N)
    (Q : UprightGraph S φ (empty X x) L),
    IsUnion U P.1 P'.1 Q.1 → E.tensorIso U (v Q) = v P ⊗ₜ v P')

/-- The vectors of a graph in a closed manifold between two empty surfaces have the same number. -/
theorem unitIso_capW {M : ExtendedXSurface X x} (Q : UprightGraph S φ (empty X x) (empty X x))
    (Q' : UprightGraph S φ (empty X x) (capW M 0).base₁)
    (h : Q'.1.toColouredXGraph = Q.1.toColouredXGraph) (hw : Q'.1.weight = Q.1.weight)
    (hE : IsEmpty (capW M 0).base₁.toXManifold.M) :
    E.unitIso _ hE (v Q') = E.unitIso (empty X x) isEmpty_empty (v Q) := by
  have key : ∀ (N : ExtendedXSurface X x) (hN : N = empty X x) (hE : IsEmpty N.toXManifold.M)
      (Q' : UprightGraph S φ (empty X x) N) (_ : Q'.1.toColouredXGraph = Q.1.toColouredXGraph)
      (_ : Q'.1.weight = Q.1.weight),
      E.unitIso _ hE (v Q') = E.unitIso (empty X x) isEmpty_empty (v Q) := by
    rintro _ rfl hE ⟨⟨⟨Q', s', t'⟩, n'⟩, hQ'⟩ h hw
    obtain ⟨⟨⟨Q, s, t⟩, n⟩, hQ⟩ := Q
    obtain rfl : Q' = Q := h
    obtain rfl : n' = n := hw
    obtain rfl : s' = s := ColouredSurface.EndIso.eq_of_toDiffeomorph_eq
      (Diffeomorph.ext fun m => hE.elim m)
    obtain rfl : t' = t := ColouredSurface.EndIso.eq_of_toDiffeomorph_eq
      (Diffeomorph.ext fun m => hE.elim m)
    rfl
  refine key _ ?_ hE Q' h hw
  have key' : ∀ (c c' : C((Model.emptyX X x 2).M, X)) (h h' L L' hL hL'),
      ExtendedXSurface.mk (x := x) ⟨(Model.emptyX X x 2).toPointedClosedManifold, c, h⟩ L hL =
        ⟨⟨(Model.emptyX X x 2).toPointedClosedManifold, c', h'⟩, L', hL'⟩ := by
    intro c c' h h' L L' hL hL'
    have hs : Subsingleton (singularCohomologyB ℝ (Model.emptyX X x 2).M ℝ 1) :=
      have : IsEmpty (Model.emptyX X x 2).M := inferInstance
      singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
    obtain rfl : c = c' := ContinuousMap.ext fun m => isEmptyElim (α := (Model.emptyX X x 2).M) m
    obtain rfl : L = L' := @Subsingleton.elim _ (@Submodule.subsingleton_iff ℝ
      (singularCohomologyB ℝ (Model.emptyX X x 2).M ℝ 1) _ _ _ |>.2 hs) _ _
    rfl
  exact key' _ _ _ _ _ _ _ _

/-- The pairing of the spaces of `M` and of the reversed surface that the elbow gives. -/
def elbow (E : ExtendedHQFT X x k) (M : ExtendedXSurface X x) :
    E.space (revSurface M) →ₗ[k] E.space M →ₗ[k] k :=
  (TensorProduct.mk k (E.space M) (E.space (revSurface M))).flip.compr₂
    ((E.unitIso (capW M 0).base₁ (inferInstanceAs (IsEmpty (Model.emptyX X x 2).M))).toLinearMap ∘ₗ
      E.τ (capW M 0) ∘ₗ
        (E.tensorIso (unionData M (revSurface M) (capUnion M.toXManifold))).symm.toLinearMap)

/-- It separates the vectors of `M`. -/
theorem eq_zero_of_elbow {M : ExtendedXSurface X x} (a : E.space M) (ha : ∀ z, elbow E M z a = 0) :
    a = 0 :=
  eq_zero_of_capPairing_weight M E 0 a fun z =>
    (E.unitIso (capW M 0).base₁ _).map_eq_zero_iff.1 (ha z)

include hglue hunion

/-- The number of a composite is the pairing of the vector of the first graph with that of the
second one, turned. -/
theorem unitIso_of_isTurned {M : ExtendedXSurface X x} {P' : UprightGraph S φ M (empty X x)}
    {F : UprightGraph S φ (empty X x) (revSurface M)} (hF : IsTurned P' F)
    {P : UprightGraph S φ (empty X x) M} {Q : UprightGraph S φ (empty X x) (empty X x)}
    (h : P.1.IsComposite P'.1 Q.1) :
    E.unitIso (empty X x) isEmpty_empty (v Q) = elbow E M (v F) (v P) := by
  obtain ⟨J, Q', hJ, hQ', h₁, h₂⟩ := hF P Q h
  rw [← unitIso_capW v Q Q' h₁ h₂ (inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)),
    hglue _ J Q' hQ']
  refine congrArg (fun y => E.unitIso (capW M 0).base₁ _ (E.τ (capW M 0) y)) ?_
  exact (E.tensorIso _).eq_symm_apply.2 (hunion _ P F J hJ)

include hspan

/-- **Spanning vectors that follow gluings are the classes of the quotient.** -/
theorem exists_quotient :
    ∃ (β : ∀ M : ExtendedXSurface X x, (UprightGraph S φ M (empty X x) →₀ k) →ₗ[k]
        (UprightGraph S φ (empty X x) M →₀ k) →ₗ[k] k)
      (q : ∀ M, ((UprightGraph S φ (empty X x) M →₀ k) ⧸ LinearMap.ker (β M).flip) ≃ₗ[k] E.space M),
      (∀ {M P' P Q}, P.1.IsComposite P'.1 Q.1 →
        β M (.single P' 1) (.single P 1) = E.unitIso (empty X x) isEmpty_empty (v Q)) ∧
      ∀ {M} P, q M (mk (.single P 1)) = v P := by
  choose F hF using fun M => exists_isTurned (S := S) (φ := φ) (M := M)
  let V (M : ExtendedXSurface X x) : (UprightGraph S φ (empty X x) M →₀ k) →ₗ[k] E.space M :=
    Finsupp.linearCombination k fun P => v P
  have hV {M : ExtendedXSurface X x} (P : UprightGraph S φ (empty X x) M) :
      V M (.single P 1) = v P :=
    (Finsupp.linearCombination_single k 1 P).trans (one_smul k _)
  let β (M : ExtendedXSurface X x) := (Finsupp.linearCombination k
    fun P' : UprightGraph S φ M (empty X x) => elbow E M (v (F M P'))).compl₂ (V M)
  have hβ {M P'} (P : UprightGraph S φ (empty X x) M) {Q} (h : P.1.IsComposite P'.1 Q.1) :
      β M (.single P' 1) (.single P 1) = E.unitIso (empty X x) isEmpty_empty (v Q) := by
    rw [LinearMap.compl₂_apply, Finsupp.linearCombination_single, one_smul, hV]
    exact (unitIso_of_isTurned v hglue hunion (hF M P') h).symm
  have hker (M : ExtendedXSurface X x) : LinearMap.ker (β M).flip = LinearMap.ker (V M) := by
    ext c
    refine ⟨fun h => eq_zero_of_elbow _ fun z => ?_, fun h => LinearMap.ext fun c' =>
      (congrArg (Finsupp.linearCombination k (fun P' : UprightGraph S φ M (empty X x) =>
        elbow E M (v (F M P'))) c') (LinearMap.mem_ker.1 h)).trans (map_zero _)⟩
    refine LinearMap.congr_fun (f := (elbow E M).flip (V M c)) (g := 0)
      (LinearMap.ext_on_range (hspan _) fun F' => ?_) z
    obtain ⟨P', hP'⟩ := exists_isTurned_left F'
    have key : elbow E M (v F') ∘ₗ V M = β M (.single P' 1) := Finsupp.lhom_ext' fun P =>
      LinearMap.ext_ring <| by
        obtain ⟨Q, hQ, h⟩ := P.1.exists_isComposite P.2 P'.1 P'.2
        refine (congrArg (elbow E M (v F')) (hV P)).trans ?_
        exact (unitIso_of_isTurned v hglue hunion hP' (Q := ⟨Q, hQ⟩) h).symm.trans
          (hβ P (Q := ⟨Q, hQ⟩) h).symm
    exact (LinearMap.congr_fun key c).trans (LinearMap.congr_fun (LinearMap.mem_ker.1 h) _)
  exact ⟨β, fun M => Submodule.quotEquivOfEq _ _ (hker M) ≪≫ₗ LinearMap.quotKerEquivOfSurjective _
    (LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination k).trans (hspan M))), hβ _, hV⟩

end Vectors

variable [PivotalCategoryB C] (hS : S.IsGModular) (D : {D : k // IsNeutralRank S D})

/-- **The surgery theory with gluing anomaly is the quotient by the right radical.**  The vector
spaces `T(M)` and `T'(M)` have as bases the extended coloured graphs from the empty surface to `M`
and from `M` to the empty surface.  Graphs in closed manifolds have numbers `τ`, by the surgery
formula with anomaly.  A theory is the surgery theory exactly when the space of every surface `M` is
the quotient of `T(M)` by the right radical of the pairing `β(P' ⊗ P) = τ(P' ∘ P)`, on which
cobordisms act by gluing, and disjoint unions give tensor products.  The weight of a composite is
the sum of the two weights and the Maslov index of the three Lagrangian subspaces. -/
theorem isSurgeryExtendedHQFT_iff_quotient (hX : IsEilenbergMacLaneOneB G X)
    {E : ExtendedHQFT X x k} : IsSurgeryExtendedHQFT S D φ E ↔
      ∃ (τ : UprightGraph S φ (empty X x) (empty X x) → k)
        (β : ∀ M, (UprightGraph S φ M (empty X x) →₀ k) →ₗ[k]
          (UprightGraph S φ (empty X x) M →₀ k) →ₗ[k] k)
        (q : ∀ M, ((UprightGraph S φ (empty X x) M →₀ k) ⧸ LinearMap.ker (β M).flip) ≃ₗ[k]
          E.space M),
        (∀ P Q T (N : G → ℕ) (J : ∀ a, Fin (N a) → C) (hJ : S.grading.IsRepresentativeSet k N J),
          τ P = surgeryValue P.1 Q T hS D hJ) ∧
        (∀ M P' P Q, P.1.IsComposite P'.1 Q.1 → β M (.single P' 1) (.single P 1) = τ Q) ∧
        (∀ (W : WeightedXCobordism X x) (P : UprightGraph S φ _ W.base₀)
          (Q : UprightGraph S φ _ W.base₁), P.1.IsComposite (.ofXCobordism S φ W) Q.1 →
            E.τ W (q _ (mk (.single P 1))) = q _ (mk (.single Q 1))) ∧
        (∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : UprightGraph S φ _ M)
          (P' : UprightGraph S φ _ N) (Q : UprightGraph S φ _ L), IsUnion U P.1 P'.1 Q.1 →
            E.tensorIso U (q _ (mk (.single Q 1))) =
              q _ (mk (.single P 1)) ⊗ₜ q _ (mk (.single P' 1))) ∧
        ∀ P, E.unitIso _ isEmpty_empty (q _ (mk (.single P 1))) = τ P := by
  constructor
  · rintro ⟨-, _, _, v, hspan, hglue, hunion, hclosed⟩
    obtain ⟨β, q, hβ, hq⟩ := exists_quotient (fun P => v P.1 P.2)
      (fun M => top_le_iff.1 ((hspan M).ge.trans (Submodule.span_mono
        fun _ ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h.symm⟩)))
      (fun W P Q => hglue W _ P.2 _ Q.2) (fun U P P' Q => hunion U _ P.2 _ P'.2 _ Q.2)
    refine ⟨_, β, q, fun P => hclosed _ P.2, fun M P' P Q => hβ, fun W P Q h => ?_,
      fun U P P' Q h => ?_, fun P => ?_⟩
    · rw [hq, hq, hglue W _ P.2 _ Q.2 h]
    · rw [hq, hq, hq, hunion U _ P.2 _ P'.2 _ Q.2 h]
    · rw [hq]
  · rintro ⟨τ, β, q, hτ, -, hglue, hunion, hclosed⟩
    refine ⟨hX, hS, D.2, fun P hP => q _ (mk (.single ⟨P, hP⟩ 1)), fun M => ?_,
      fun W P hP Q hQ h => (hglue W ⟨P, hP⟩ ⟨Q, hQ⟩ h).symm,
      fun U P hP P' hP' Q hQ h => hunion U ⟨P, hP⟩ ⟨P', hP'⟩ ⟨Q, hQ⟩ h,
      fun P hP Q T N J hJ => (hclosed ⟨P, hP⟩).trans (hτ ⟨P, hP⟩ Q T N J hJ)⟩
    refine Submodule.eq_top_iff'.2 fun y => ?_
    obtain ⟨c, rfl⟩ := (q M).surjective y
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    induction c using Finsupp.induction_linear with
    | zero => exact (map_zero (q M)).symm ▸ Submodule.zero_mem _
    | add c d hc hd =>
      rw [Submodule.Quotient.mk_add, map_add]
      exact Submodule.add_mem _ hc hd
    | single P r =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P.1, P.2, rfl⟩)

/-- **The surgery theory with gluing anomaly exists and is unique.**  For a `G`-modular category `S`
and a square root `D` of the dimension of its neutral component there is a theory `Z` such that the
surgery theories of `S` and `D` are those isomorphic to `Z`. -/
theorem exists_isSurgeryExtendedHQFT_iff_isIsomorphic {k : Type v} [Field k] [IsAlgClosed k]
    {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
    (T : PointedEilenbergMacLaneOne G X x) {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C} (hS : S.IsGModular)
    (D : {D : k // IsNeutralRank S D}) : ∃ Z : ExtendedHQFT X x k, ∀ E,
      IsSurgeryExtendedHQFT S D T.fundamentalGroupEquiv E ↔ Z.IsIsomorphic E := by
  have := T.isEilenbergMacLaneOne.1
  obtain ⟨Z, hZ, -⟩ := exists_surgeryHQFT_proved x T S hS D D.2
  exact ⟨Z, fun E => ⟨Supplements.isIsomorphic_of_isSurgeryExtendedHQFT hZ,
    SurgeryQuotient.isSurgeryExtendedHQFT_of_isIsomorphic hZ⟩⟩

/-- **The surgery formula does not depend on the presentation.**  All surgery presentations of a
coloured graph in a closed connected manifold, all drawings of them and all representatives of the
simple objects give the same number. -/
theorem surgeryValue_eq_surgeryValue {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {X : Type v'} [TopologicalSpace X] {x : X} {T : PointedEilenbergMacLaneOne G X x}
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    {S : BraidedGCrossed k G C} (hS : S.IsGModular) (D : {D : k // IsNeutralRank S D})
    {P : (empty X x).Filling S T.fundamentalGroupEquiv} (hP : P.graph.IsUpright)
    {Q Q' : SurgeryPresentation P.toXGraph} (R : Q.Drawing T.fundamentalGroupEquiv)
    (R' : Q'.Drawing T.fundamentalGroupEquiv) {N N' : G → ℕ} {J : ∀ a, Fin (N a) → C}
    {J' : ∀ a, Fin (N' a) → C} (hJ : S.grading.IsRepresentativeSet k N J)
    (hJ' : S.grading.IsRepresentativeSet k N' J') :
    P.surgeryValue Q R hS D hJ = P.surgeryValue Q' R' hS D hJ' := by
  obtain ⟨E, ⟨-, hS', hD, v, -, -, -, h⟩, -⟩ := exists_surgeryHQFT_proved x T S hS D D.2
  exact (h P hP Q R N J hJ).symm.trans (h P hP Q' R' N' J' hJ')

end ComplementaryLemmas.ExtendedQuotient

end
