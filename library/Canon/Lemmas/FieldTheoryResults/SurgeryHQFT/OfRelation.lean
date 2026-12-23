/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# A surgery HQFT from related vectors

A theory is a surgery HQFT as soon as every filling has related vectors that span, are kept by
cobordisms and disjoint unions, split along closed pieces and take the surgery value on closed
connected fillings: all vectors related to one filling are then equal.

## Main results

* `FieldTheoryResults.SurgeryHQFT.unitIso_eq_of_related`: the related vectors of a closed filling agree.
* `FieldTheoryResults.SurgeryHQFT.isSurgeryHQFT_of_relation`: the criterion.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k}
  {R : ∀ P : Filling S φ, H.space P.surface → Prop}

/-- The related vectors of a closed filling have one value, if those of closed connected fillings
do, those without points have the value `1` and related vectors split along closed pieces. -/
theorem unitIso_eq_of_related
    (hsplit : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      IsEmpty P.surface.M → IsEmpty P'.surface.M →
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → ∀ y, R Q y →
      ∃ z z', R P z ∧ R P' z' ∧ H.tensorIso D₁ y = z ⊗ₜ z')
    (hempty : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), IsEmpty P.bare.W → ∀ y, R P y →
      H.unitIso P.surface h y = 1)
    (hconnected : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      ∀ y y', R P y → R P y' → H.unitIso P.surface h y = H.unitIso P.surface h y')
    (P : Filling S φ) (h : IsEmpty P.surface.M) (y y' : H.space P.surface)
    (hy : R P y) (hy' : R P y') : H.unitIso P.surface h y = H.unitIso P.surface h y' := by
  suffices hval : ∀ c (P : Filling S φ) (h : IsEmpty P.surface.M),
      Nat.card (ConnectedComponents P.bare.W) = c → ∀ y y', R P y → R P y' →
      H.unitIso P.surface h y = H.unitIso P.surface h y' from hval _ P h rfl y y' hy hy'
  intro c
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro P h hc y y' hy hy'
  rcases isEmpty_or_nonempty P.bare.W with hW | hW
  · rw [hempty P h hW y hy, hempty P h hW y' hy']
  by_cases hconn : ConnectedSpace P.bare.W
  · exact hconnected P h hconn y y' hy hy'
  obtain ⟨p⟩ := hW
  have := finite_connectedComponents P.bare.toCobordism
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.bare.W
  have hne : connectedComponent p ≠ univ := fun he =>
    hconn { toPreconnectedSpace := ⟨he ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hne
  let V : TopologicalSpace.Opens P.bare.W := ⟨connectedComponent p, isOpen_connectedComponent⟩
  obtain ⟨P₁, P₂, D₀, D₁, F, F', h₁, h₂, hi, hj, hcompl, hrange⟩ :=
    exists_split P h V isClosed_connectedComponent
  have hopen : IsOpenEmbedding D₀.i := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_i.isLocalHomeomorph D₀.injective_i
  have hopen' : IsOpenEmbedding D₀.j := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_j.isLocalHomeomorph D₀.injective_j
  have hcl : IsClosed (range D₀.i) := (isCompact_range hopen.continuous).isClosed
  have hcl' : IsClosed (range D₀.j) := (isCompact_range hopen'.continuous).isClosed
  have hp : p ∉ range D₀.j := fun h' =>
    disjoint_left.1 D₀.isCompl_range.disjoint ((Set.ext_iff.1 hrange p).2 mem_connectedComponent) h'
  obtain ⟨a, b, ha, hb, hab⟩ := hsplit P₁ P₂ P D₀ D₁ F F' h₁ h₂ hi hj hcompl y hy
  obtain ⟨a', b', ha', hb', hab'⟩ := hsplit P₁ P₂ P D₀ D₁ F F' h₁ h₂ hi hj hcompl y' hy'
  have e₁ := ih _ (hc ▸ card_connectedComponents_piece_lt hopen hcl
    (fun h' => hq ((Set.ext_iff.1 hrange q).1 h'))) P₁ h₁ rfl a a' ha ha'
  have e₂ := ih _ (hc ▸ card_connectedComponents_piece_lt hopen' hcl' hp) P₂ h₂ rfl b b' hb hb'
  rw [← (H.tensorIso D₁).symm_apply_apply y, ← (H.tensorIso D₁).symm_apply_apply y', hab, hab',
    unitIso_tensorIso_symm H D₁ h₁ h₂ h, unitIso_tensorIso_symm H D₁ h₁ h₂ h, e₁, e₂]

variable [RightRigidCategory C] [PivotalCategoryB C] {D : k}

/-- **A theory with related vectors is a surgery HQFT**: they exist for every filling, span, are
kept by cobordisms and disjoint unions, split along closed pieces and have the surgery values. -/
theorem isSurgeryHQFT_of_relation (hX : IsEilenbergMacLaneOneB G X) (hS : S.IsGModular)
    (hD : IsNeutralRank S D)
    (hgauss : ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
      neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D)
    (R : ∀ P : Filling S φ, H.space P.surface → Prop)
    (hexists : ∀ P, ∃ y, R P y)
    (hspan : ∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling S φ) (z : H.space P.surface) (e : P.surface.XHomeomorph M),
        R P z ∧ y = H.act e z} = ⊤)
    (hglue : ∀ (P : Filling S φ) (W : XCobordism.{0} X x 2) (Q : Filling S φ)
      (f : P.surface.XHomeomorph W.xBase₀)
      (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
        (P.attachIso W f))
      (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀),
      (∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) → Function.Bijective F.index →
      (∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) →
      ∀ y, R P y → R Q (H.act e (H.τ W (H.act f y))))
    (hunion : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) →
      ∀ y y', R P y → R P' y' → R Q ((H.tensorIso D₁).symm (y ⊗ₜ y')))
    (hsplit : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      IsEmpty P.surface.M → IsEmpty P'.surface.M →
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → ∀ y, R Q y →
      ∃ z z', R P z ∧ R P' z' ∧ H.tensorIso D₁ y = z ⊗ₜ z')
    (hempty : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), IsEmpty P.bare.W → ∀ y, R P y →
      H.unitIso P.surface h y = 1)
    (hclosed : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      Nonempty (SurgeryPresentation P) ∧
        ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (Rep : ∀ a, Fin (N a) → C)
          (hR : ∀ a, S.grading.IsRepresentativeSimples k a (Rep a)) y, R P y →
          H.unitIso P.surface h y = Q.value D N Rep fun a => (hR a).mem) :
    IsSurgeryHQFT S D φ H := by
  obtain ⟨N₀, R₀, hR₀⟩ := hS.1.exists_representativeSet
  have hconnected : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      ∀ y y', R P y → R P y' → H.unitIso P.surface h y = H.unitIso P.surface h y' := by
    intro P h hc y y' hy hy'
    obtain ⟨⟨Q⟩, hq⟩ := hclosed P h hc
    rw [hq Q N₀ R₀ (fun a => hR₀.isRepresentativeSimples a) y hy,
      hq Q N₀ R₀ (fun a => hR₀.isRepresentativeSimples a) y' hy']
  -- the index of the pairs of related vectors
  let ι := (P : Filling S φ) × {z : H.space P.surface × H.space P.surface // R P z.1 ∧ R P z.2}
  let s : ι → XManifold.{0} X x 2 := fun i => i.1.surface
  let a : ∀ i : ι, H.space (s i) := fun i => i.2.1.1
  let b : ∀ i : ι, H.space (s i) := fun i => i.2.1.2
  have hτ : ∀ (W : XCobordism.{0} X x 2) (i : ι) (f : (s i).XHomeomorph W.xBase₀),
      (H.τ W (H.act f (a i)), H.τ W (H.act f (b i))) ∈ vectorRelation s a b W.xBase₁ := by
    rintro W ⟨P, ⟨y, y'⟩, hy, hy'⟩ f
    obtain ⟨Q, g, e, F, he, hb, hmap⟩ := exists_filling_glued P W f
    refine Submodule.subset_span ⟨⟨Q, (_, _), hglue P W Q f g e F he hb hmap y hy,
      hglue P W Q f g e F he hb hmap y' hy'⟩, e.symm, Prod.ext ?_ ?_⟩ <;>
    exact ((act_symm_apply H e _).trans ((H.act e).symm_apply_apply _)).symm
  have htensor : ∀ {M N L : XManifold.{0} X x 2} (E : M.DisjointUnion N L) (i j : ι)
      (e : (s i).XHomeomorph M) (e' : (s j).XHomeomorph N),
      ((H.tensorIso E).symm (H.act e (a i) ⊗ₜ H.act e' (a j)),
        (H.tensorIso E).symm (H.act e (b i) ⊗ₜ H.act e' (b j))) ∈ vectorRelation s a b L := by
    rintro M N L E ⟨P, ⟨y, z⟩, hy, hz⟩ ⟨P', ⟨y', z'⟩, hy', hz'⟩ e e'
    obtain ⟨Q, D₀, D₁, F, F', hi, hj, hcompl⟩ := exists_filling_sum P P'
    obtain ⟨g, hgi, hgj⟩ := exists_xHomeomorph_of_unions D₁ E e e'
    refine Submodule.subset_span ⟨⟨Q, (_, _), hunion P P' Q D₀ D₁ F F' hi hj hcompl y y' hy hy',
      hunion P P' Q D₀ D₁ F F' hi hj hcompl z z' hz hz'⟩, g, Prod.ext ?_ ?_⟩ <;>
    · refine (LinearEquiv.symm_apply_eq _).2 ?_
      refine Eq.trans ?_ (LinearMap.congr_fun (H.tensorIso_natural D₁ E e e' g hgi hgj) _).symm
      simp [a, b]
  have hspan' : ∀ M : XManifold.{0} X x 2, ∀ c : ∀ i : ι, H.space (s i),
      (∀ P z (hz : R P z), c ⟨P, (z, z), hz, hz⟩ = z) →
      Submodule.span k {y | ∃ (i : ι) (e : (s i).XHomeomorph M), y = H.act e (c i)} = ⊤ := by
    intro M c hc
    refine top_le_iff.1 (hspan M ▸ Submodule.span_mono ?_)
    rintro _ ⟨P, z, e, hz, rfl⟩
    exact ⟨⟨P, (z, z), hz, hz⟩, e, by rw [hc P z hz]⟩
  obtain ⟨f, hbij, hf⟩ := exists_hom_bijective_of_spanning s a b
    (fun M => hspan' M a fun _ _ _ => rfl) (fun M => hspan' M b fun _ _ _ => rfl) hτ htensor
    (fun M hM i e => by
      have h : IsEmpty (s i).M := e.toDiffeomorph.toEquiv.isEmpty
      rw [unitIso_act H e h hM, unitIso_act H e h hM]
      exact unitIso_eq_of_related hsplit hempty hconnected i.1 h _ _ i.2.2.1 i.2.2.2)
  have huniq : ∀ P y y', R P y → R P y' → y = y' := fun P y y' hy hy' =>
    (hf ⟨P, (y, y), hy, hy⟩).symm.trans (hf ⟨P, (y, y'), hy, hy'⟩)
  choose v hv using hexists
  refine ⟨hX, hS, hD, hgauss, v, fun M => ?_, fun P W Q f g e F he hb hmap =>
    huniq Q _ _ (hv Q) (hglue P W Q f g e F he hb hmap _ (hv P)),
    fun P P' Q D₀ D₁ F F' hi hj hcompl => ?_, fun P h hc => ?_⟩
  · refine top_le_iff.1 (hspan M ▸ Submodule.span_mono ?_)
    rintro _ ⟨P, z, e, hz, rfl⟩
    exact ⟨P, e, by rw [huniq P _ _ hz (hv P)]⟩
  · rw [huniq Q _ _ (hv Q) (hunion P P' Q D₀ D₁ F F' hi hj hcompl _ _ (hv P) (hv P')),
      LinearEquiv.apply_symm_apply]
  · exact ⟨(hclosed P h hc).1, fun Q N Rep hR => (hclosed P h hc).2 Q N Rep hR _ (hv P)⟩

end FieldTheoryResults.SurgeryHQFT

end
