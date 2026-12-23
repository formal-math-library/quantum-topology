/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement.Split
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Relation
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Space
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# The scalars of closed fillings and the tests of related pairs

The related pairs of decorated refinements follow gluings and disjoint unions.  If those of each
closed connected filling are proportional by a scalar and one of these scalars is not zero, so
are those of every closed filling, and then the pairings with decorated fillings of the reversed
surface are proportional: the related pairs form a pair system once their first entries span.

## Main results

* `ShortProofs.SurgeryHQFT.IsDecoratedSystem.exists_scalar`: the scalar of a closed filling.
* `ShortProofs.SurgeryHQFT.IsDecoratedSystem.isPairSystem`: the pair system.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k]

section Theory

variable (E : ExtendedHQFT X x k) {M N L M' N' L' : ExtendedXSurface X x}

/-- The action on a product in a disjoint union. -/
theorem act_tensorIso_symm (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L') (f : M.Iso M')
    (g : N.Iso N') (h : L.Iso L')
    (hi : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) =
      D'.toDisjointUnion.i (f.toXHomeomorph.toDiffeomorph m))
    (hj : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) =
      D'.toDisjointUnion.j (g.toXHomeomorph.toDiffeomorph m)) (a : E.space M) (b : E.space N) :
    E.act h ((E.tensorIso D).symm (a ⊗ₜ b)) = (E.tensorIso D').symm (E.act f a ⊗ₜ E.act g b) := by
  refine (E.tensorIso D').eq_symm_apply.2 ?_
  refine (LinearMap.congr_fun (E.tensorIso_natural D D' f g h hi hj)
    ((E.tensorIso D).symm (a ⊗ₜ b))).trans ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul]

end Theory

variable {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {V H : ExtendedHQFT X x k}
  {b : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → V.space R.surface}
  {a : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → H.space R.surface}
  (hsys : IsDecoratedSystem b a)
include hsys

/-- Related pairs follow gluings. -/
theorem IsDecoratedSystem.glue_relatedPairs {P : ExtendedFilling S φ}
    {W : WeightedXCobordism X x} {f : P.surface.Iso W.base₀} {Q : ExtendedFilling S φ}
    {e : W.base₁.Iso Q.surface} (hg : IsGlued P W f Q e) {r : V.space P.surface × H.space P.surface}
    (hr : r ∈ relatedPairs b a P) :
    (V.act e (V.τ W (V.act f r.1)), H.act e (H.τ W (H.act f r.2))) ∈ relatedPairs b a Q := by
  obtain ⟨ρ, A, rfl⟩ := hr
  obtain ⟨ρ', hρ⟩ := exists_refinement_glued hg ρ
  obtain ⟨A', hb, ha⟩ := hsys.glue _ W _ _ _ hρ A
  refine ⟨ρ', A', Prod.ext ?_ ?_⟩
  · simp only [hb, act_isoTrans, act_isoSymm, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  · simp only [ha, act_isoTrans, act_isoSymm, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]

/-- Related pairs multiply under disjoint unions. -/
theorem IsDecoratedSystem.union_relatedPairs {P P' Q : ExtendedFilling S φ}
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index)) (hw : Q.weight = P.weight + P'.weight)
    {r : V.space P.surface × H.space P.surface} (hr : r ∈ relatedPairs b a P)
    {r' : V.space P'.surface × H.space P'.surface} (hr' : r' ∈ relatedPairs b a P') :
    ((V.tensorIso D₁).symm (r.1 ⊗ₜ r'.1), (H.tensorIso D₁).symm (r.2 ⊗ₜ r'.2)) ∈
      relatedPairs b a Q := by
  obtain ⟨ρ, A, rfl⟩ := hr
  obtain ⟨ρ', A', rfl⟩ := hr'
  obtain ⟨σ, D₁', K, K', hi', hj', hc'⟩ := exists_refinement_union D₀ D₁ F F' hc ρ ρ'
  obtain ⟨A'', hb, ha⟩ := hsys.union ρ.toExtended ρ'.toExtended σ.toExtended D₀ D₁' K K'
    (fun m => (hi' m).trans (hi m)) (fun m => (hj' m).trans (hj m)) hc' hw A A'
  refine ⟨σ, A'', Prod.ext ?_ ?_⟩
  · exact ((congrArg (V.act σ.surfaceIso) hb).trans
      (act_tensorIso_symm V D₁' D₁ _ _ _ hi' hj' _ _)).symm
  · exact ((congrArg (H.act σ.surfaceIso) ha).trans
      (act_tensorIso_symm H D₁' D₁ _ _ _ hi' hj' _ _)).symm

variable
  (hconn : ∀ (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M),
    ConnectedSpace Z.toFilling.bare.W → ∃ c : k, ∀ r ∈ relatedPairs b a Z,
      H.unitIso Z.surface h r.2 = c * V.unitIso Z.surface h r.1)
  (hne : ∃ (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M),
    ConnectedSpace Z.toFilling.bare.W ∧
      ∃ r ∈ relatedPairs b a Z, H.unitIso Z.surface h r.2 ≠ 0)

include hconn hne in
/-- **The related pairs of a closed filling are proportional.** -/
theorem IsDecoratedSystem.exists_scalar (Z : ExtendedFilling S φ)
    (h : IsEmpty Z.surface.toXManifold.M) :
    ∃ c : k, ∀ r ∈ relatedPairs b a Z,
      H.unitIso Z.surface h r.2 = c * V.unitIso Z.surface h r.1 := by
  suffices hval : ∀ m (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M),
      Nat.card (ConnectedComponents Z.toFilling.bare.W) = m → ∃ c : k, ∀ r ∈ relatedPairs b a Z,
        H.unitIso Z.surface h r.2 = c * V.unitIso Z.surface h r.1 from hval _ Z h rfl
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro Z h hm
  rcases isEmpty_or_nonempty Z.toFilling.bare.W with hW | hW
  · obtain ⟨Z₁, h₁, hZ₁, r₁, hr₁, hne₁⟩ := hne
    obtain ⟨Q, D₀, D₁, F, F', hi, hj, hc, hw⟩ := exists_extendedFilling_sum Z Z₁
    have hsurj : Function.Surjective D₀.j := fun y => by
      rcases (Set.ext_iff.1 D₀.isCompl_range.sup_eq_top y).2 trivial with ⟨p, -⟩ | hp
      exacts [isEmptyElim p, hp]
    have hQ : IsEmpty Q.surface.toXManifold.M := ⟨fun y => by
      rcases (Set.ext_iff.1 D₁.toDisjointUnion.isCompl_range.sup_eq_top y).2 trivial with
        ⟨p, -⟩ | ⟨p, -⟩
      exacts [h.elim p, h₁.elim p]⟩
    obtain ⟨c, hcQ⟩ := hconn Q hQ
      (hsurj.connectedSpace D₀.isLocalDiffeomorph_j.contMDiff.continuous)
    refine ⟨c * V.unitIso Z₁.surface h₁ r₁.1 / H.unitIso Z₁.surface h₁ r₁.2, fun r hr => ?_⟩
    have key := hcQ _ (hsys.union_relatedPairs D₀ D₁ F F' hi hj hc hw hr hr₁)
    rw [unitIso_tensorIso_symm H D₁ h h₁ hQ, unitIso_tensorIso_symm V D₁ h h₁ hQ] at key
    rw [div_mul_eq_mul_div, eq_div_iff hne₁, key]
    ring
  by_cases hZc : ConnectedSpace Z.toFilling.bare.W
  · exact hconn Z h hZc
  obtain ⟨p⟩ := hW
  have := finite_connectedComponents Z.toFilling.bare.toCobordism
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) Z.toFilling.bare.W
  have hne' : connectedComponent p ≠ univ := fun he =>
    hZc { toPreconnectedSpace := ⟨he ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hne'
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
  obtain ⟨c₁, hc₁⟩ := ih _ (hm ▸ card_connectedComponents_piece_lt hopen
    (isCompact_range hopen.continuous).isClosed
    (fun h' => hq ((Set.ext_iff.1 hrange q).1 h'))) Z₁ h₁ rfl
  obtain ⟨c₂, hc₂⟩ := ih _ (hm ▸ card_connectedComponents_piece_lt hopen'
    (isCompact_range hopen'.continuous).isClosed hp) Z₂ h₂ rfl
  refine ⟨c₁ * c₂, ?_⟩
  rintro _ ⟨ρ, A, rfl⟩
  obtain ⟨σ₁, σ₂, D₁', K, K', hi', hj', hK⟩ := hσ ρ
  obtain ⟨A₁, A₂, hb, ha⟩ := hsys.split σ₁.toExtended σ₂.toExtended ρ.toExtended D₀ D₁' K K'
    h₁ h₂ hi' hj' hK hw A
  have e₁ := hc₁ _ ⟨σ₁, A₁, rfl⟩
  have e₂ := hc₂ _ ⟨σ₂, A₂, rfl⟩
  simp only [unitIso_act _ σ₁.surfaceIso h₁ h₁, unitIso_act _ σ₂.surfaceIso h₂ h₂] at e₁ e₂
  simp only [unitIso_act _ ρ.surfaceIso h h, hb, ha, unitIso_tensorIso_symm _ D₁' h₁ h₂ h, e₁, e₂]
  ring

include hconn hne in
/-- The pairings with decorated fillings of the reversed surface are proportional. -/
theorem IsDecoratedSystem.span_tests_relatedPairs (P : ExtendedFilling S φ) : Submodule.span k
    {t : H.space (revSurface P.surface) | ∃ t' : V.space (revSurface P.surface), ∀ n, ∃ c : k,
      ∀ r ∈ relatedPairs b a P,
        capPair H P.surface n t r.2 = c * capPair V P.surface n t' r.1} = ⊤ := by
  refine eq_top_iff.2 ((hsys.span_snd (revSurface P.surface)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨T, e, B, rfl⟩
  refine ⟨V.act e (b T B), fun n => ?_⟩
  let U := unionData P.surface (revSurface P.surface) (capUnion P.surface.toXManifold)
  obtain ⟨Q₀, D₀, D₁, F, F', hi, hj, hc, hw⟩ := exists_extendedFilling_sum P T
  obtain ⟨f, hfi, hfj⟩ := exists_iso_of_unions D₁ U (isoRefl P.surface) e
  obtain ⟨Q, e', hg⟩ := exists_isGlued Q₀ (capW P.surface n) f
  have := isEmpty_capW₁ P.surface n
  have hQ : IsEmpty Q.surface.toXManifold.M :=
    e'.toXHomeomorph.toDiffeomorph.toEquiv.symm.isEmpty
  obtain ⟨c, hcQ⟩ := hsys.exists_scalar hconn hne Q hQ
  refine ⟨c, fun r hr => ?_⟩
  have key := hcQ _ (hsys.glue_relatedPairs hg
    (hsys.union_relatedPairs D₀ D₁ F F' hi hj hc hw hr (mem_relatedPairs_self b a T B)))
  have hpair : ∀ (E : ExtendedHQFT X x k) (y : E.space P.surface) (z : E.space T.surface),
      E.unitIso Q.surface hQ (E.act e' (E.τ (capW P.surface n)
          (E.act f ((E.tensorIso D₁).symm (y ⊗ₜ z))))) =
        capPair E P.surface n (E.act e z) y := fun E y z => by
    rw [unitIso_act E e' (isEmpty_capW₁ P.surface n) hQ]
    refine congrArg (fun t => E.unitIso (capW P.surface n).base₁ (isEmpty_capW₁ P.surface n)
      (E.τ (capW P.surface n) t)) ((act_tensorIso_symm E D₁ U _ _ f hfi hfj y z).trans ?_)
    rw [act_eq_refl E (isoRefl P.surface) (fun _ => rfl) y]
    rfl
  exact ((hpair H _ _).symm.trans key).trans (congrArg (c * ·) (hpair V _ _))

include hconn hne in
/-- **The related pairs form a pair system**, if their first entries span. -/
theorem IsDecoratedSystem.isPairSystem
    (hfst : ∀ P, Submodule.span k (Prod.fst '' relatedPairs b a P) = ⊤) :
    IsPairSystem V H (relatedPairs b a) where
  span_fst := hfst
  span_tests := hsys.span_tests_relatedPairs hconn hne
  glue _ _ _ _ _ hg _ hr := hsys.glue_relatedPairs hg hr
  union _ _ _ D₀ D₁ F F' hi hj hc hw _ hr _ hr' :=
    hsys.union_relatedPairs D₀ D₁ F F' hi hj hc hw hr hr'
  span_snd := hsys.span_snd_relatedPairs

end ShortProofs.SurgeryHQFT

end
