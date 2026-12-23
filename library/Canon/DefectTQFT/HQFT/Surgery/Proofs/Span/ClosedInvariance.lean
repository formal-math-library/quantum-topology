/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Filling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Criterion
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.MapInvariance
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.UnionSupport

/-!
# Closed fillings and homotopies of maps

The scalar of a closed filling is multiplicative under disjoint unions and on connected fillings
it is given by surgery presentations, so it does not change under homotopies of the map relative
to the thickened graph.

## Main results

* `ShortProofs.SurgeryHQFT.exists_withMap_pieces`: a changed union has changed pieces.
* `ShortProofs.SurgeryHQFT.KeepsFillings.closedScalar_union`: multiplicativity.
* `ShortProofs.SurgeryHQFT.KeepsFillings.closedScalar_withMap`: invariance.
-/

open Set Topology CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
  AlgebraicTopology
open scoped TensorProduct Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- An image carries boxes into boxes. -/
theorem mem_boxSet_of_graphImage {P Q : Filling S φ} {i : P.bare.W → Q.bare.W}
    (F : P.GraphImage Q i) {w : P.bare.W} (hw : w ∈ boxSet P.graph) : i w ∈ boxSet Q.graph := by
  rcases hw with hw | hw <;> simp only [mem_iUnion, mem_image] at hw <;>
    obtain ⟨a, p, hp, rfl⟩ := hw
  exacts [F.coupon_eq a p hp ▸ coupon_mem_boxSet _ hp, F.arc_eq a p hp ▸ arc_mem_boxSet _ hp]

/-- **A changed union has changed pieces.** -/
theorem exists_withMap_pieces {P T U : ExtendedFilling S φ}
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare T.toFilling.bare U.toFilling.bare)
    (D₁ : P.surface.DisjointUnion T.surface U.surface)
    (F : P.toFilling.GraphImage U.toFilling D₀.i) (F' : T.toFilling.GraphImage U.toFilling D₀.j)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index))
    (gU : C(↥U.toFilling.graph.supportᶜ, X))
    (hU : ∀ z, z.1 ∈ boxSet U.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary U.toFilling.bare.W → gU z = U.toFilling.map z)
    (HU : U.toFilling.map.HomotopicRel gU
      {z | z.1 ∈ boxSet U.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary U.toFilling.bare.W}) :
    ∃ (g₁ : C(↥P.toFilling.graph.supportᶜ, X))
      (h₁ : ∀ z, z.1 ∈ boxSet P.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W → g₁ z = P.toFilling.map z)
      (g₂ : C(↥T.toFilling.graph.supportᶜ, X))
      (h₂ : ∀ z, z.1 ∈ boxSet T.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary T.toFilling.bare.W → g₂ z = T.toFilling.map z),
      P.toFilling.map.HomotopicRel g₁
        {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W} ∧
      T.toFilling.map.HomotopicRel g₂
        {z | z.1 ∈ boxSet T.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary T.toFilling.bare.W} ∧
      ∃ (D₁' : (withMap P g₁ h₁).surface.DisjointUnion (withMap T g₂ h₂).surface
          (withMap U gU hU).surface)
        (F₁ : (withMap P g₁ h₁).toFilling.GraphImage (withMap U gU hU).toFilling D₀.i)
        (F₂ : (withMap T g₂ h₂).toFilling.GraphImage (withMap U gU hU).toFilling D₀.j),
        (∀ m, D₁'.toDisjointUnion.i m = D₀.base₁.i m) ∧
        (∀ m, D₁'.toDisjointUnion.j m = D₀.base₁.j m) ∧
        IsCompl (range F₁.index) (range F₂.index) := by
  obtain ⟨HU⟩ := HU
  have hoff : ∀ w ∈ P.toFilling.graph.supportᶜ, D₀.i w ∈ U.toFilling.graph.supportᶜ :=
    fun w hw h => by
      rcases support_subset_union F F' hc h with ⟨p, hp, e⟩ | ⟨q, -, e⟩
      exacts [hw (D₀.injective_i e ▸ hp),
        disjoint_left.1 D₀.isCompl_range.disjoint ⟨w, rfl⟩ ⟨q, e⟩]
  have hoff' : ∀ w ∈ T.toFilling.graph.supportᶜ, D₀.j w ∈ U.toFilling.graph.supportᶜ :=
    fun w hw h => by
      rcases support_subset_union F F' hc h with ⟨p, -, e⟩ | ⟨q, hq, e⟩
      exacts [disjoint_left.1 D₀.isCompl_range.disjoint ⟨p, e⟩ ⟨w, rfl⟩,
        hw (D₀.injective_j e ▸ hq)]
  let a : C(↥P.toFilling.graph.supportᶜ, ↥U.toFilling.graph.supportᶜ) :=
    ⟨fun p => ⟨D₀.i p.1, hoff p.1 p.2⟩, (D₀.isLocalDiffeomorph_i.contMDiff.continuous.comp
      continuous_subtype_val).subtype_mk _⟩
  let b : C(↥T.toFilling.graph.supportᶜ, ↥U.toFilling.graph.supportᶜ) :=
    ⟨fun p => ⟨D₀.j p.1, hoff' p.1 p.2⟩, (D₀.isLocalDiffeomorph_j.contMDiff.continuous.comp
      continuous_subtype_val).subtype_mk _⟩
  have ha : ∀ t p, p.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W →
      HU (t, a p) = P.toFilling.map p := fun t p hp =>
    (HU.eq_fst t (show D₀.i p.1 ∈ boxSet U.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary U.toFilling.bare.W by
      refine hp.imp (mem_boxSet_of_graphImage F) fun hb => ?_
      rw [← P.toFilling.bare.range_union] at hb
      rcases hb with ⟨m, -⟩ | ⟨m, hm⟩
      · exact (P.toFilling.isEmpty₀.false m).elim
      · rw [← U.toFilling.bare.range_union, ← hm]
        exact Or.inr ⟨_, (D₀.incl₁_i m).symm⟩)).trans (F.map_eq p.1 p.2 (a p).2)
  have hb : ∀ t p, p.1 ∈ boxSet T.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary T.toFilling.bare.W →
      HU (t, b p) = T.toFilling.map p := fun t p hp =>
    (HU.eq_fst t (show D₀.j p.1 ∈ boxSet U.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary U.toFilling.bare.W by
      refine hp.imp (mem_boxSet_of_graphImage F') fun hb => ?_
      rw [← T.toFilling.bare.range_union] at hb
      rcases hb with ⟨m, -⟩ | ⟨m, hm⟩
      · exact (T.toFilling.isEmpty₀.false m).elim
      · rw [← U.toFilling.bare.range_union, ← hm]
        exact Or.inr ⟨_, (D₀.incl₁_j m).symm⟩)).trans (F'.map_eq p.1 p.2 (b p).2)
  refine ⟨gU.comp a, fun p hp => (HU.apply_one (a p)).symm.trans (ha 1 p hp),
    gU.comp b, fun p hp => (HU.apply_one (b p)).symm.trans (hb 1 p hp),
    ⟨{ toFun := fun z => HU (z.1, a z.2)
       continuous_toFun := HU.continuous.comp
        (continuous_fst.prodMk (a.continuous.comp continuous_snd))
       map_zero_left := fun p => (HU.apply_zero (a p)).trans (F.map_eq p.1 p.2 (a p).2)
       map_one_left := fun p => HU.apply_one (a p)
       prop' := ha }⟩,
    ⟨{ toFun := fun z => HU (z.1, b z.2)
       continuous_toFun := HU.continuous.comp
        (continuous_fst.prodMk (b.continuous.comp continuous_snd))
       map_zero_left := fun p => (HU.apply_zero (b p)).trans (F'.map_eq p.1 p.2 (b p).2)
       map_one_left := fun p => HU.apply_one (b p)
       prop' := hb }⟩,
    ⟨{ D₁.toDisjointUnion with charMap_i := fun m => ?_, charMap_j := fun m => ?_ },
      D₁.lagrangian_eq⟩,
    { index := F.index
      index_injective := F.index_injective
      size_eq := F.size_eq
      perm_eq := F.perm_eq
      coupon_eq := F.coupon_eq
      arc_eq := F.arc_eq
      map_eq := fun _ _ _ => rfl
      arcTrack_eq := F.arcTrack_eq
      couponTrack_eq := F.couponTrack_eq
      colour_eq := F.colour_eq
      hom_eq := F.hom_eq },
    { index := F'.index
      index_injective := F'.index_injective
      size_eq := F'.size_eq
      perm_eq := F'.perm_eq
      coupon_eq := F'.coupon_eq
      arc_eq := F'.arc_eq
      map_eq := fun _ _ _ => rfl
      arcTrack_eq := F'.arcTrack_eq
      couponTrack_eq := F'.couponTrack_eq
      colour_eq := F'.colour_eq
      hom_eq := F'.hom_eq }, hi, hj, hc⟩
  · show gU ⟨U.toFilling.bare.incl₁ (D₁.toDisjointUnion.i m), _⟩ =
      gU ⟨D₀.i (P.toFilling.bare.incl₁ m), _⟩
    exact congrArg gU (Subtype.ext ((congrArg _ (hi m)).trans (D₀.incl₁_i m).symm))
  · show gU ⟨U.toFilling.bare.incl₁ (D₁.toDisjointUnion.j m), _⟩ =
      gU ⟨D₀.j (T.toFilling.bare.incl₁ m), _⟩
    exact congrArg gU (Subtype.ext ((congrArg _ (hj m)).trans (D₀.incl₁_j m).symm))

variable {V H : ExtendedHQFT X x k}
  {Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface}

/-- **The scalar of a closed filling is multiplicative under disjoint unions.** -/
theorem KeepsFillings.closedScalar_union (hK : KeepsFillings Φ) {P P' Q : ExtendedFilling S φ}
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index)) (hw : Q.weight = P.weight + P'.weight)
    (h : IsEmpty P.surface.toXManifold.M) (h' : IsEmpty P'.surface.toXManifold.M)
    (hQ : IsEmpty Q.surface.toXManifold.M) :
    closedScalar Φ Q hQ = closedScalar Φ P h * closedScalar Φ P' h' := by
  let y := (V.tensorIso D₁).symm
    ((V.unitIso P.surface h).symm 1 ⊗ₜ (V.unitIso P'.surface h').symm 1)
  have hy : (V.unitIso Q.surface hQ).symm 1 = y := (LinearEquiv.symm_apply_eq _).2 (by
    rw [unitIso_tensorIso_symm V D₁ h h' hQ, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, one_mul])
  have hu := hK.union P P' Q D₀ D₁ F F' hi hj hc hw y
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul] at hu
  rw [closedScalar, hy, ← (H.tensorIso D₁).symm_apply_apply (Φ Q y), hu,
    unitIso_tensorIso_symm H D₁ h h' hQ]
  rfl

variable [RightRigidCategory C] [PivotalCategoryB C] {D : k}

/-- **The scalar of a closed filling does not change under homotopies of the map**, if on
connected fillings it has the surgery values. -/
theorem KeepsFillings.closedScalar_withMap (hK : KeepsFillings Φ)
    (hX : IsEilenbergMacLaneOneB G X) (hS : S.IsGModular)
    (hclosed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) (y : V.space P.surface),
        H.unitIso P.surface h (Φ P y) =
          P.presentedValue Q D N R (fun a => (hR a).mem) * V.unitIso P.surface h y)
    (Z : ExtendedFilling S φ) (g : C(↥Z.toFilling.graph.supportᶜ, X))
    (hg : ∀ z, z.1 ∈ boxSet Z.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W → g z = Z.toFilling.map z)
    (HZ : Z.toFilling.map.HomotopicRel g
      {z | z.1 ∈ boxSet Z.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W})
    (hZ : IsEmpty Z.surface.toXManifold.M) :
    closedScalar Φ (withMap Z g hg) hZ = closedScalar Φ Z hZ := by
  have := hX.1
  obtain ⟨N, Rep, hRep⟩ := hS.1.exists_representativeSet
  have hR := fun a => hRep.isRepresentativeSimples a
  let R : ∀ P : ExtendedFilling S φ, H.space P.surface → Prop := fun P y =>
    ∀ hP : IsEmpty P.surface.toXManifold.M, ∃ (g : C(↥P.toFilling.graph.supportᶜ, X))
      (h : ∀ z, z.1 ∈ boxSet P.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W → g z = P.toFilling.map z),
      P.toFilling.map.HomotopicRel g
        {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W} ∧
      H.unitIso P.surface hP y = closedScalar Φ (withMap P g h) hP
  have hempty : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      IsEmpty P.toFilling.bare.W → ∀ y, R P y → H.unitIso P.surface h y = closedScalar Φ P h := by
    intro P h hW y hy
    obtain ⟨g, hg, -, hv⟩ := hy h
    obtain rfl : g = P.toFilling.map := ContinuousMap.ext fun z => hW.elim z.1
    exact hv
  have hconn : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W → ∀ y, R P y →
        H.unitIso P.surface h y = closedScalar Φ P h := by
    intro P h hc y hy
    obtain ⟨g, hg, hh, hv⟩ := hy h
    obtain ⟨Q⟩ := nonempty_surgeryPresentation P.toFilling h hc
    obtain ⟨Q', hQ'⟩ := exists_presentation_withMap P g hg hh Q D
    refine hv.trans ((hclosed (withMap P g hg) h hc Q' N Rep hR _).trans
      (Eq.trans ?_ (hclosed P h hc Q N Rep hR _).symm))
    exact congrArg₂ (· * ·) (hQ' N Rep fun a => (hR a).mem)
      ((LinearEquiv.apply_symm_apply _ _).trans (LinearEquiv.apply_symm_apply _ _).symm)
  have hv := unitIso_eq_of_related (E := H) (R := R)
    (fun P P' Q D₀ D₁ F F' h h' hi hj hc hw y hy => by
      have hQ : IsEmpty Q.surface.toXManifold.M := ⟨fun m => by
        rcases ((Set.ext_iff.1 D₁.toDisjointUnion.isCompl_range.sup_eq_top m).2 trivial :
          m ∈ range D₁.toDisjointUnion.i ∪ range D₁.toDisjointUnion.j) with ⟨a, -⟩ | ⟨a, -⟩
        exacts [h.elim a, h'.elim a]⟩
      obtain ⟨gQ, hgQ, hh, hy⟩ := hy hQ
      obtain ⟨g₁, h₁, g₂, h₂, hh₁, hh₂, D₁', F₁, F₂, hi', hj', hc'⟩ :=
        exists_withMap_pieces D₀ D₁ F F' hi hj hc gQ hgQ hh
      refine ⟨(H.unitIso P.surface h).symm (closedScalar Φ (withMap P g₁ h₁) h),
        (H.unitIso P'.surface h').symm (closedScalar Φ (withMap P' g₂ h₂) h'),
        fun _ => ⟨g₁, h₁, hh₁, LinearEquiv.apply_symm_apply _ _⟩,
        fun _ => ⟨g₂, h₂, hh₂, LinearEquiv.apply_symm_apply _ _⟩, ?_⟩
      refine (LinearEquiv.eq_symm_apply _).1 ((H.unitIso Q.surface hQ).injective ?_)
      rw [hy, unitIso_tensorIso_symm H D₁ h h' hQ, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact hK.closedScalar_union (P := withMap P g₁ h₁) (P' := withMap P' g₂ h₂)
        (Q := withMap Q gQ hgQ) D₀ D₁' F₁ F₂ hi' hj' hc' hw h h' hQ)
    (fun P h hW y y' hy hy' => (hempty P h hW y hy).trans (hempty P h hW y' hy').symm)
    (fun P h hc y y' hy hy' => (hconn P h hc y hy).trans (hconn P h hc y' hy').symm)
    Z hZ ((H.unitIso Z.surface hZ).symm (closedScalar Φ (withMap Z g hg) hZ))
    ((H.unitIso Z.surface hZ).symm (closedScalar Φ Z hZ))
    (fun _ => ⟨g, hg, HZ, LinearEquiv.apply_symm_apply _ _⟩)
    (fun _ => ⟨Z.toFilling.map, fun _ _ => rfl, ContinuousMap.HomotopicRel.refl _,
      LinearEquiv.apply_symm_apply _ _⟩)
  simpa using hv

end ShortProofs.SurgeryHQFT

end
