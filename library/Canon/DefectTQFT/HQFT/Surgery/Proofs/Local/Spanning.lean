/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# Families of vectors with the laws of spanning vectors span

A family of vectors of fillings that is kept by cobordisms and disjoint unions and has, on closed
fillings, the values of a spanning family with the same laws spans as well: the spanning vectors
depend linearly on those of the family, since the elbow pairs without degeneracy, and the spaces
are finite dimensional.

## Main definitions

* `ShortProofs.SurgeryHQFT.KeepsGluing`, `KeepsUnion`: the laws of the vectors.

## Main results

* `ShortProofs.SurgeryHQFT.closed_eq_of_connected`: the values on closed fillings.
* `ShortProofs.SurgeryHQFT.span_eq_top_of_laws`: the family spans.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k}

/-- The vectors are kept by gluing cobordisms without graphs to fillings. -/
def KeepsGluing (H : HQFT.{0} X x 2 k) (v : ∀ P : Filling S φ, H.space P.surface) : Prop :=
  ∀ (P : Filling S φ) (W : XCobordism.{0} X x 2) (Q : Filling S φ)
    (f : P.surface.XHomeomorph W.xBase₀)
    (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
      (P.attachIso W f))
    (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀),
    (∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) → Function.Bijective F.index →
    (∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) → v Q = H.act e (H.τ W (H.act f (v P)))

/-- The vector of a disjoint union of fillings is the tensor product. -/
def KeepsUnion (H : HQFT.{0} X x 2 k) (v : ∀ P : Filling S φ, H.space P.surface) : Prop :=
  ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
    (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
    (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
    (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
    IsCompl (range F.index) (range F'.index) → H.tensorIso D₁ (v Q) = v P ⊗ₜ v P'

/-- Vectors kept by disjoint unions agree on closed fillings as soon as they agree on connected
ones and on those without points. -/
theorem closed_eq_of_connected (v v' : ∀ P : Filling S φ, H.space P.surface)
    (hunion : KeepsUnion H v) (hunion' : KeepsUnion H v')
    (hempty : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), IsEmpty P.bare.W →
      H.unitIso P.surface h (v' P) = H.unitIso P.surface h (v P))
    (hconnected : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      H.unitIso P.surface h (v' P) = H.unitIso P.surface h (v P))
    (P : Filling S φ) (h : IsEmpty P.surface.M) :
    H.unitIso P.surface h (v' P) = H.unitIso P.surface h (v P) := by
  suffices hval : ∀ c (P : Filling S φ) (h : IsEmpty P.surface.M),
      Nat.card (ConnectedComponents P.bare.W) = c →
      H.unitIso P.surface h (v' P) = H.unitIso P.surface h (v P) from hval _ P h rfl
  intro c
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro P h hc
  rcases isEmpty_or_nonempty P.bare.W with hW | hW
  · exact hempty P h hW
  by_cases hconn : ConnectedSpace P.bare.W
  · exact hconnected P h hconn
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
  have hp : p ∉ range D₀.j := fun h' =>
    disjoint_left.1 D₀.isCompl_range.disjoint ((Set.ext_iff.1 hrange p).2 mem_connectedComponent) h'
  have e₁ := ih _ (hc ▸ card_connectedComponents_piece_lt hopen
    (isCompact_range hopen.continuous).isClosed
    (fun h' => hq ((Set.ext_iff.1 hrange q).1 h'))) P₁ h₁ rfl
  have e₂ := ih _ (hc ▸ card_connectedComponents_piece_lt hopen'
    (isCompact_range hopen'.continuous).isClosed hp) P₂ h₂ rfl
  rw [← (H.tensorIso D₁).symm_apply_apply (v' P), ← (H.tensorIso D₁).symm_apply_apply (v P),
    hunion P₁ P₂ P D₀ D₁ F F' hi hj hcompl, hunion' P₁ P₂ P D₀ D₁ F F' hi hj hcompl,
    unitIso_tensorIso_symm H D₁ h₁ h₂ h, unitIso_tensorIso_symm H D₁ h₁ h₂ h, e₁, e₂]

/-- **A family with the laws and the closed values of spanning vectors spans.** -/
theorem span_eq_top_of_laws (v v' : ∀ P : Filling S φ, H.space P.surface)
    (hspan : ∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M), y = H.act e (v P)} = ⊤)
    (hglue : KeepsGluing H v) (hglue' : KeepsGluing H v') (hunion : KeepsUnion H v)
    (hunion' : KeepsUnion H v')
    (hclosed : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M),
      H.unitIso P.surface h (v' P) = H.unitIso P.surface h (v P))
    (M : XManifold.{0} X x 2) :
    Submodule.span k {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M),
      y = H.act e (v' P)} = ⊤ := by
  let R : ∀ N, Submodule k (H.space N × H.space N) :=
    vectorRelation (H' := H) Filling.surface v v'
  have hfst : ∀ N y, ∃ z, (y, z) ∈ R N := by
    intro N y
    have hle : (⊤ : Submodule k (H.space N)) ≤ (R N).map (LinearMap.fst k _ _) := by
      rw [← hspan N, Submodule.span_le]
      rintro _ ⟨P, e, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨P, e, rfl⟩, rfl⟩
    obtain ⟨⟨y', z⟩, hz, rfl⟩ := hle (Submodule.mem_top (x := y))
    exact ⟨z, hz⟩
  -- related pairs are kept
  have hτ : ∀ (W : XCobordism.{0} X x 2) y z, (y, z) ∈ R W.xBase₀ →
      (H.τ W y, H.τ W z) ∈ R W.xBase₁ := by
    intro W y z h
    have hle : R W.xBase₀ ≤ (R W.xBase₁).comap ((H.τ W).prodMap (H.τ W)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨P, f, rfl⟩
      obtain ⟨Q, g, e, F, he, hb, hmap⟩ := exists_filling_glued P W f
      refine Submodule.subset_span ⟨Q, e.symm, Prod.ext ?_ ?_⟩
      · exact (((congrArg (H.act e.symm) (hglue P W Q f g e F he hb hmap)).trans
          (act_symm_apply H e _)).trans ((H.act e).symm_apply_apply _)).symm
      · exact (((congrArg (H.act e.symm) (hglue' P W Q f g e F he hb hmap)).trans
          (act_symm_apply H e _)).trans ((H.act e).symm_apply_apply _)).symm
    exact hle h
  have htensor : ∀ {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L) y z y' z',
      (y, z) ∈ R M → (y', z') ∈ R N →
      ((H.tensorIso D).symm (y ⊗ₜ y'), (H.tensorIso D).symm (z ⊗ₜ z')) ∈ R L := by
    intro M N L D
    let β : (H.space M × H.space M) →ₗ[k] (H.space N × H.space N) →ₗ[k]
        (H.space L × H.space L) :=
      LinearMap.mk₂ k (fun p q => ((H.tensorIso D).symm (p.1 ⊗ₜ q.1),
          (H.tensorIso D).symm (p.2 ⊗ₜ q.2)))
        (fun p p' q => by simp [TensorProduct.add_tmul])
        (fun r p q => Prod.ext (by simp [← TensorProduct.smul_tmul'])
          (by simp [← TensorProduct.smul_tmul']))
        (fun p q q' => by simp [TensorProduct.tmul_add])
        (fun r p q => by simp [TensorProduct.tmul_smul])
    have hle : Submodule.map₂ β (R M) (R N) ≤ R L := by
      rw [show R M = Submodule.span k _ from rfl, show R N = Submodule.span k _ from rfl,
        Submodule.map₂_span_span, Submodule.span_le]
      rintro _ ⟨_, ⟨P, e, rfl⟩, _, ⟨P', e', rfl⟩, rfl⟩
      obtain ⟨Q, D₀, D₁, F, F', hi, hj, hcompl⟩ := exists_filling_sum P P'
      obtain ⟨g, hgi, hgj⟩ := exists_xHomeomorph_of_unions D₁ D e e'
      refine Submodule.subset_span ⟨Q, g, Prod.ext ?_ ?_⟩
      · refine (LinearEquiv.symm_apply_eq _).2 ?_
        refine Eq.trans ?_
          (LinearMap.congr_fun (H.tensorIso_natural D₁ D e e' g hgi hgj) (v Q)).symm
        simp [hunion P P' Q D₀ D₁ F F' hi hj hcompl]
      · refine (LinearEquiv.symm_apply_eq _).2 ?_
        refine Eq.trans ?_
          (LinearMap.congr_fun (H.tensorIso_natural D₁ D e e' g hgi hgj) (v' Q)).symm
        simp [hunion' P P' Q D₀ D₁ F F' hi hj hcompl]
    exact fun y z y' z' h h' => hle (Submodule.apply_mem_map₂ β h h')
  have hunit : ∀ (N : XManifold.{0} X x 2) (h : IsEmpty N.M) y z, (y, z) ∈ R N →
      H.unitIso N h y = H.unitIso N h z := by
    intro N hN y z hyz
    have hle : R N ≤ LinearMap.eqLocus ((H.unitIso N hN).toLinearMap ∘ₗ LinearMap.fst k _ _)
        ((H.unitIso N hN).toLinearMap ∘ₗ LinearMap.snd k _ _) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨P, e, rfl⟩
      have h : IsEmpty P.surface.M := e.toDiffeomorph.toEquiv.isEmpty
      show H.unitIso N hN (H.act e (v P)) = H.unitIso N hN (H.act e (v' P))
      rw [unitIso_act H e h hN, unitIso_act H e h hN]
      exact (hclosed P h).symm
    exact hle hyz
  -- the family determines the spanning vectors
  have hker : ∀ N a, (a, 0) ∈ R N → a = 0 := by
    intro N a ha
    refine eq_zero_of_capPairing H N a fun z => ?_
    obtain ⟨z', hz⟩ := hfst _ z
    have h := hτ (cap N.cylinderCobordism) _ _ (htensor (capUnion N) _ _ _ _ ha hz)
    have he : IsEmpty (cap N.cylinderCobordism).xBase₁.M :=
      inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)
    have h' := hunit _ he _ _ h
    simp only [TensorProduct.zero_tmul, map_zero] at h'
    exact (H.unitIso _ he).map_eq_zero_iff.1 h'
  -- finite dimension
  have := H.finite M
  choose g hg using hfst M
  have hmem : ∀ a z, (a, z) ∈ R M → z ∈ Submodule.span k
      {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M), y = H.act e (v' P)} := by
    intro a z h
    have hle : R M ≤ (Submodule.span k {y | ∃ (P : Filling S φ)
        (e : P.surface.XHomeomorph M), y = H.act e (v' P)}).comap (LinearMap.snd k _ _) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨P, e, rfl⟩
      exact Submodule.subset_span ⟨P, e, rfl⟩
    exact hle h
  let T : Submodule k (H.space M) := Submodule.span k
    {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M), y = H.act e (v' P)}
  let p : (R M) →ₗ[k] T := ((LinearMap.snd k _ _).comp (R M).subtype).codRestrict T fun y =>
    hmem _ _ y.2
  have hp : Function.Injective p := by
    refine (injective_iff_map_eq_zero p).2 ?_
    rintro ⟨⟨a, z⟩, h⟩ hz
    obtain rfl : z = 0 := congrArg Subtype.val hz
    obtain rfl := hker M a h
    rfl
  have hsurj : Function.Surjective ((LinearMap.fst k _ _).comp (R M).subtype) := fun a =>
    ⟨⟨_, hg a⟩, rfl⟩
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le T)
    ((LinearMap.finrank_le_finrank_of_surjective hsurj).trans
      (LinearMap.finrank_le_finrank_of_injective hp)))

end ShortProofs.SurgeryHQFT

end
