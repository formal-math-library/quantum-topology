/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedVectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Scalar

/-!
# Tests do not see refinements

Let vectors of fillings follow gluings and disjoint unions, and let a refinement of a closed
filling in a connected manifold have the vector of the filling.  Then so does a refinement of
every closed filling, and no test by a filling and a cobordism into the empty surface tells the
vector of a refinement from that of the refined filling.

## Main results

* `ShortProofs.SurgeryHQFT.unitIso_refinement_eq`: closed fillings.
* `ShortProofs.SurgeryHQFT.test_refinement_eq`: the tests.
* `ShortProofs.SurgeryHQFT.test_bridgedVector_refinement`: the vectors of fillings over the point.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.HQFTUnique DGGPR
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

section General

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {E : ExtendedHQFT X x k}
  {vec : ∀ R : ExtendedFilling S φ, E.space R.surface}
  (hglue : ∀ R W f Q e, IsGlued R W f Q e → vec Q = E.act e (E.τ W (E.act f (vec R))))
  (hunion : ∀ (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
    (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
    (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
    IsCompl (range F.index) (range F'.index) → Q.weight = P.weight + P'.weight →
    vec Q = (E.tensorIso D₁).symm (vec P ⊗ₜ vec P'))
  (hconn : ∀ (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M),
    PreconnectedSpace Z.toFilling.bare.W → ∀ ρ : Refinement Z.toFilling,
      E.unitIso Z.surface h (E.act ρ.surfaceIso (vec ρ.toExtended)) =
        E.unitIso Z.surface h (vec Z))

include hunion hconn in
/-- **A refinement of a closed filling has its number.** -/
theorem unitIso_refinement_eq (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M)
    (ρ : Refinement Z.toFilling) :
    E.unitIso Z.surface h (E.act ρ.surfaceIso (vec ρ.toExtended)) =
      E.unitIso Z.surface h (vec Z) := by
  suffices hval : ∀ m (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M),
      Nat.card (ConnectedComponents Z.toFilling.bare.W) = m → ∀ ρ : Refinement Z.toFilling,
        E.unitIso Z.surface h (E.act ρ.surfaceIso (vec ρ.toExtended)) =
          E.unitIso Z.surface h (vec Z) from hval _ Z h rfl ρ
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro Z h hm ρ
  by_cases hZc : PreconnectedSpace Z.toFilling.bare.W
  · exact hconn Z h hZc ρ
  obtain ⟨p, hne⟩ : ∃ p : Z.toFilling.bare.W, connectedComponent p ≠ univ := by
    by_contra! hall
    refine hZc ⟨?_⟩
    rcases isEmpty_or_nonempty Z.toFilling.bare.W with hW | ⟨⟨p⟩⟩
    · rw [eq_empty_of_isEmpty (univ : Set Z.toFilling.bare.W)]
      exact isPreconnected_empty
    · exact hall p ▸ isPreconnected_connectedComponent
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hne
  have := finite_connectedComponents Z.toFilling.bare.toCobordism
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) Z.toFilling.bare.W
  obtain ⟨Z₁, Z₂, D₀, D₁, F, F', h₁, h₂, hi, hj, hc, hrange, -, hw, hσ⟩ :=
    exists_refinement_split Z h ⟨connectedComponent p, isOpen_connectedComponent⟩
      isClosed_connectedComponent Z.weight
  have hopen : IsOpenEmbedding D₀.i := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_i.isLocalHomeomorph D₀.injective_i
  have hopen' : IsOpenEmbedding D₀.j := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_j.isLocalHomeomorph D₀.injective_j
  have hp : p ∉ range D₀.j := fun h' =>
    disjoint_left.1 D₀.isCompl_range.disjoint
      ((Set.ext_iff.1 hrange p).2 mem_connectedComponent) h'
  obtain ⟨σ₁, σ₂, D₁', K, K', hi', hj', hK⟩ := hσ ρ
  have e₁ := ih _ (hm ▸ card_connectedComponents_piece_lt hopen
    (isCompact_range hopen.continuous).isClosed
    (fun h' => hq ((Set.ext_iff.1 hrange q).1 h'))) Z₁ h₁ rfl σ₁
  have e₂ := ih _ (hm ▸ card_connectedComponents_piece_lt hopen'
    (isCompact_range hopen'.continuous).isClosed hp) Z₂ h₂ rfl σ₂
  rw [unitIso_act _ σ₁.surfaceIso h₁ h₁] at e₁
  rw [unitIso_act _ σ₂.surfaceIso h₂ h₂] at e₂
  rw [unitIso_act _ ρ.surfaceIso h h,
    hunion σ₁.toExtended σ₂.toExtended ρ.toExtended D₀ D₁' K K' hi' hj' hK hw,
    hunion Z₁ Z₂ Z D₀ D₁ F F' hi hj hc hw, unitIso_tensorIso_symm _ D₁' h₁ h₂ h,
    unitIso_tensorIso_symm _ D₁ h₁ h₂ h, e₁, e₂]

include hglue hunion hconn in
/-- **No test tells a refinement from the refined filling.** -/
theorem test_refinement_eq (P T : ExtendedFilling S φ) (ρ : Refinement P.toFilling)
    {M N : ExtendedXSurface X x} (a : P.surface.Iso M) (b : T.surface.Iso N)
    (W : WeightedXCobordism X x) (h₁ : IsEmpty W.base₁.toXManifold.M)
    (D : M.DisjointUnion N W.base₀) :
    E.unitIso W.base₁ h₁ (E.τ W ((E.tensorIso D).symm
        (E.act a (E.act ρ.surfaceIso (vec ρ.toExtended)) ⊗ₜ E.act b (vec T)))) =
      E.unitIso W.base₁ h₁ (E.τ W ((E.tensorIso D).symm
        (E.act a (vec P) ⊗ₜ E.act b (vec T)))) := by
  obtain ⟨Q₀, D₀, D₁, F, F', hi, hj, hc, hw⟩ := exists_extendedFilling_sum P T
  obtain ⟨f, hfi, hfj⟩ := exists_iso_of_unions D₁ D a b
  obtain ⟨Q, e, hg⟩ := exists_isGlued Q₀ W f
  have hQ : IsEmpty Q.surface.toXManifold.M := e.toXHomeomorph.toDiffeomorph.toEquiv.symm.isEmpty
  obtain ⟨σ, D₁', K, K', hi', hj', hK⟩ :=
    exists_refinement_union D₀ D₁ F F' hc ρ (Refinement.refl T.toFilling)
  obtain ⟨σ', hg'⟩ := exists_refinement_glued hg σ
  have key := unitIso_refinement_eq hunion hconn Q hQ σ'
  replace key := (unitIso_act E σ'.surfaceIso hQ hQ _).symm.trans key
  rw [hglue _ _ _ _ _ hg', hglue _ _ _ _ _ hg] at key
  replace key := (unitIso_act E (isoTrans e (isoSymm σ'.surfaceIso)) h₁ hQ _).symm.trans
    (key.trans (unitIso_act E e h₁ hQ _))
  rw [hunion P T Q₀ D₀ D₁ F F' hi hj hc hw,
    hunion ρ.toExtended (Refinement.refl T.toFilling).toExtended σ.toExtended D₀ D₁' K K'
      (fun m => (hi' m).trans (hi m)) (fun m => (hj' m).trans (hj m)) hK hw,
    act_isoTrans, LinearEquiv.trans_apply,
    act_tensorIso_symm E D₁' D₁ ρ.surfaceIso (Refinement.refl T.toFilling).surfaceIso σ.surfaceIso
      hi' hj', act_tensorIso_symm E D₁ D a b f hfi hfj,
    act_tensorIso_symm E D₁ D a b f hfi hfj] at key
  have hT : E.act (Refinement.refl T.toFilling).surfaceIso
      (vec (Refinement.refl T.toFilling).toExtended) = vec T := act_eq_refl E _ (fun _ => rfl) _
  rw [hT] at key
  exact key

end General

section Bridged

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type v} [Field k] {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A] [RightRigidCategory A]
  {obj : DecoratedSurface A → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface A}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface A, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  (hfin : ∀ S : DecoratedSurface A, S.marks = ∅ → Module.Finite k (obj S))

/-- A refinement in the empty manifold has the vector of the filling. -/
theorem unitIso_bridgedVector_of_isEmpty
    (Z : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (h : IsEmpty Z.surface.toXManifold.M) (hW : IsEmpty Z.toFilling.bare.W)
    (ρ : Refinement Z.toFilling) :
    let V := rtExtended PUnit.{1} PUnit.unit hZ hfin
    V.unitIso Z.surface h (V.act ρ.surfaceIso (bridgedVector hZ hfin ρ.toExtended)) =
      V.unitIso Z.surface h (bridgedVector hZ hfin Z) := by
  intro V
  have : IsEmpty Z.toFilling.bare.base₀.M := Z.toFilling.isEmpty₀
  refine congrArg (V.unitIso Z.surface h) ((act_eq_refl V ρ.surfaceIso (fun _ => rfl) _).trans ?_)
  refine congrArg (fun m => (ε.hom ≫ m).hom (1 : k)) (map_eq_of_figure hZ ?_ _)
  have h₂ : IsEmpty (RibbonGraphB.unitSquare → Z.toFilling.bare.W) :=
    ⟨fun w => hW.false (w ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)⟩
  exact Prod.ext (Set.ext fun z => isEmptyElim (α := Z.toFilling.bare.W) z.1)
    (Set.ext fun w => h₂.elim w.1)

/-- **Tests do not see refinements of fillings over the point.**  If refinements of closed
fillings in connected manifolds keep their numbers, the pairings of the carried vectors of a
refinement and of the refined filling with the vectors of the span are equal. -/
theorem test_bridgedVector_refinement
    (hconn : ∀ (Z : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
      (h : IsEmpty Z.surface.toXManifold.M), ConnectedSpace Z.toFilling.bare.W →
      ∀ ρ : Refinement Z.toFilling,
        (rtExtended PUnit.{1} PUnit.unit hZ hfin).unitIso Z.surface h
          ((rtExtended PUnit.{1} PUnit.unit hZ hfin).act ρ.surfaceIso
            (bridgedVector hZ hfin ρ.toExtended)) =
          (rtExtended PUnit.{1} PUnit.unit hZ hfin).unitIso Z.surface h (bridgedVector hZ hfin Z))
    (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (ρ : Refinement P.toFilling) {M N : ExtendedXSurface X x}
    (a : P.surface.Iso (forgetSurface M)) (W : WeightedXCobordism X x)
    (h₁ : IsEmpty W.base₁.toXManifold.M) (D : M.DisjointUnion N W.base₀)
    {z : (rtExtended X x hZ hfin).space N} (hz : z ∈ bridgedSpan hZ hfin N) :
    let V := rtExtended X x hZ hfin
    let V' := rtExtended PUnit.{1} PUnit.unit hZ hfin
    V.unitIso W.base₁ h₁ (V.τ W ((V.tensorIso D).symm
        ((show V.space M from V'.act a (V'.act ρ.surfaceIso (bridgedVector hZ hfin ρ.toExtended)))
          ⊗ₜ z))) =
      V.unitIso W.base₁ h₁ (V.τ W ((V.tensorIso D).symm
        ((show V.space M from V'.act a (bridgedVector hZ hfin P)) ⊗ₜ z))) := by
  intro V V'
  suffices hlin : ∀ y₁ y₂ : V.space M,
      (∀ (T : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
        (b : T.surface.Iso (forgetSurface N)),
        let t : V.space N := V'.act b (bridgedVector hZ hfin T)
        V.unitIso W.base₁ h₁ (V.τ W ((V.tensorIso D).symm (y₁ ⊗ₜ t))) =
          V.unitIso W.base₁ h₁ (V.τ W ((V.tensorIso D).symm (y₂ ⊗ₜ t)))) →
      V.unitIso W.base₁ h₁ (V.τ W ((V.tensorIso D).symm (y₁ ⊗ₜ z))) =
        V.unitIso W.base₁ h₁ (V.τ W ((V.tensorIso D).symm (y₂ ⊗ₜ z))) by
    refine hlin _ _ fun T b => ?_
    exact test_refinement_eq (E := V') (vec := bridgedVector hZ hfin)
      (fun R W f Q e hg => by
        obtain ⟨g, F, he, hF, -, hw⟩ := hg
        exact bridgedVector_glued hZ hfin hw he F hF.surjective)
      (fun P P' Q D₀ D₁ F F' hi hj hc hw => (LinearEquiv.eq_symm_apply _).2
        (bridgedVector_union hZ hfin D₀ D₁ F F' hi hj hc hw))
      (fun Z h hW ρ => by
        rcases isEmpty_or_nonempty Z.toFilling.bare.W with hE | hN
        · exact unitIso_bridgedVector_of_isEmpty hZ hfin Z h hE ρ
        · exact hconn Z h (connectedSpace_iff_univ.2 ⟨univ_nonempty, hW.isPreconnected_univ⟩) ρ)
      P T ρ a b W.forgetTarget h₁ (forgetUnion D)
  intro y₁ y₂ hy
  induction hz using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨T, b, rfl⟩ := hm
    exact hy T b
  | zero => simp
  | add c d _ _ hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd]
  | smul r c _ hc => simp only [TensorProduct.tmul_smul, map_smul, hc]

end Bridged

end ShortProofs.SurgeryHQFT

end
