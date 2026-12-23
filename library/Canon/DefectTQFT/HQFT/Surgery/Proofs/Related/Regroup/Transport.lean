/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement.UnitImage
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.BoxGraphs
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# Fillings carried by a diffeomorphism

An orientation preserving diffeomorphism of the manifold of a closed filling carries its graph,
map and colouring, and its surgery presentations to presentations with the same value.  A filling
whose graph goes into that of a second one, the further part coloured by units and identities, has
the carried second one as a refinement.

## Main definitions

* `ShortProofs.SurgeryHQFT.carriedFilling`: the carried filling.

## Main results

* `ShortProofs.SurgeryHQFT.exists_presentation_carried`: presentations with the same value.
* `ShortProofs.SurgeryHQFT.exists_refinement_of_image`: refinements from images.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Carried

variable (P : Filling S φ) (j : P.bare.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P.bare.W)
  (hj : P.bare.orientation.toOrientation.Preserves P.bare.orientation.toOrientation j)

include hj in
/-- The carried box of a box embedding. -/
theorem isBoxEmbedding_carried {e : ℝ × ℝ × ℝ → P.bare.W}
    (he : IsBoxEmbedding P.bare.toCobordism e) :
    IsBoxEmbedding P.bare.toCobordism (j ∘ e) :=
  IsBoxEmbedding.comp he isOpen_univ (subset_univ _) j.contMDiff.contMDiffOn
    j.injective.injOn fun z _ _ =>
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hj) z

/-- The carried graph. -/
@[reducible] def carriedGraph : RibbonGraph P.bare.toCobordism where
  coupons := P.graph.coupons
  size := P.graph.size
  size_pos := P.graph.size_pos
  perm := P.graph.perm
  coupon c := j ∘ P.graph.coupon c
  arc a := j ∘ P.graph.arc a
  isBoxEmbedding_coupon c := isBoxEmbedding_carried P j hj (P.graph.isBoxEmbedding_coupon c)
  isBoxEmbedding_arc a := isBoxEmbedding_carried P j hj (P.graph.isBoxEmbedding_arc a)
  arc_start a :=
    have ⟨δ, hδ, H⟩ := P.graph.arc_start a
    ⟨δ, hδ, fun s hs z hz t ht => congrArg j (H s hs z hz t ht)⟩
  arc_end a :=
    have ⟨δ, hδ, H⟩ := P.graph.arc_end a
    ⟨δ, hδ, fun s hs z hz t ht => congrArg j (H s hs z hz t ht)⟩
  coupon_disjoint c c' h := by
    rw [image_comp j, image_comp j]
    exact (disjoint_image_iff j.injective).2 (P.graph.coupon_disjoint c c' h)
  arc_disjoint a a' h := by
    rw [image_comp j, image_comp j]
    exact (disjoint_image_iff j.injective).2 (P.graph.arc_disjoint a a' h)
  arc_coupon a c p hp q hq e := P.graph.arc_coupon a c p hp q hq (j.injective e)

/-- A point is on the carried graph exactly if it comes from one of the graph. -/
theorem mem_support_carriedGraph (y : P.bare.W) :
    y ∈ (carriedGraph P j hj).support ↔ j.symm y ∈ P.graph.support := by
  have hiff : ∀ (e : ℝ × ℝ × ℝ → P.bare.W) (s : Set (ℝ × ℝ × ℝ)),
      y ∈ (j ∘ e) '' s ↔ j.symm y ∈ e '' s := fun e s => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (j.symm_apply_apply _).symm⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, (congrArg j he).trans (j.apply_symm_apply y)⟩
  simp only [RibbonGraph.support, mem_union, mem_iUnion, hiff]

/-- The place over a point off the carried graph. -/
def carriedBack : C(↥(carriedGraph P j hj).supportᶜ, ↥P.graph.supportᶜ) :=
  ⟨fun y => ⟨j.symm y.1, fun h => y.2 ((mem_support_carriedGraph P j hj _).2 h)⟩,
    (j.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A point off the carried graph over a point off the graph. -/
theorem carriedBack_apply {z : P.bare.W} (h : j z ∈ (carriedGraph P j hj).supportᶜ)
    (h' : z ∈ P.graph.supportᶜ) : carriedBack P j hj ⟨j z, h⟩ = ⟨z, h'⟩ :=
  Subtype.ext (j.symm_apply_apply z)

/-- Carried points are off the carried graph. -/
theorem mem_carried_compl {z : P.bare.W} (h' : z ∈ P.graph.supportᶜ) :
    j z ∈ (carriedGraph P j hj).supportᶜ := fun h =>
  h' (by simpa using (mem_support_carriedGraph P j hj _).1 h)

/-- A path along a curve lies along the carried curve for the carried map. -/
theorem liesAlong_carried {c : ℝ → P.bare.W} {a b a' b' : X} {p : Path a b}
    (hp : LiesAlong P.map c p) (ha : a' = a) (hb : b' = b) :
    LiesAlong (P.map.comp (carriedBack P j hj)) (fun s => j (c s)) (p.cast ha hb) := fun s => by
  obtain ⟨h, e⟩ := hp s
  exact ⟨mem_carried_compl P j hj h,
    e.trans (congrArg P.map (carriedBack_apply P j hj _ h).symm)⟩

/-- The carried colouring. -/
def carriedColouring : Colouring S φ (carriedGraph P j hj) (P.map.comp (carriedBack P j hj)) where
  arcTrack a := (P.colouring.arcTrack a).cast rfl
    (congrArg P.map (carriedBack_apply P j hj _ (P.graph.arcBase a).2))
  couponTrack c := (P.colouring.couponTrack c).cast rfl
    (congrArg P.map (carriedBack_apply P j hj _ (P.graph.couponBase c).2))
  degree := P.colouring.degree
  degree_eq a := by
    obtain ⟨y, p, l, hp, hl, he⟩ := P.colouring.degree_eq a
    exact ⟨y, p.cast (congrArg P.map (carriedBack_apply P j hj _ (P.graph.arcBase a).2)) rfl, l,
      liesAlong_carried P j hj hp _ _, liesAlong_carried P j hj hl rfl rfl,
      (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext rfl)).trans he⟩
  colour := P.colouring.colour
  colour_mem := P.colouring.colour_mem
  inElem := P.colouring.inElem
  inElem_eq c i := by
    obtain ⟨p, hp, he⟩ := P.colouring.inElem_eq c i
    exact ⟨p.cast (congrArg P.map (carriedBack_apply P j hj _ (P.graph.couponBase c).2))
      (congrArg P.map (carriedBack_apply P j hj _ (P.graph.arcBase ⟨c, i⟩).2)),
      liesAlong_carried P j hj hp _ _,
      (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext rfl)).trans he⟩
  outElem := P.colouring.outElem
  outElem_eq c i := by
    obtain ⟨y, p, q, hp, hq, he⟩ := P.colouring.outElem_eq c i
    exact ⟨y, p.cast (congrArg P.map (carriedBack_apply P j hj _ (P.graph.couponBase c).2)) rfl,
      q.cast rfl (congrArg P.map
        (carriedBack_apply P j hj _ (P.graph.arcBase (P.graph.perm.symm ⟨c, i⟩)).2)),
      liesAlong_carried P j hj hp _ _, liesAlong_carried P j hj hq _ _,
      (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext rfl)).trans he⟩
  hom := P.colouring.hom

variable [IsEmpty P.bare.base₁.M]

/-- **The carried filling.** -/
@[reducible] def carriedFilling : Filling S φ where
  bare := P.bare
  isEmpty₀ := P.isEmpty₀
  graph := carriedGraph P j hj
  map := P.map.comp (carriedBack P j hj)
  map_basepoint p := isEmptyElim p
  colouring := carriedColouring P j hj

/-- The slots of the coupons do not depend on the place of the graph. -/
theorem firstSlot_carried {α : Type*} (L : List (Fin P.graph.coupons ⊕ α))
    (c : Fin P.graph.coupons) : (carriedFilling P j hj).firstSlot L c = P.firstSlot L c := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | inl c' =>
      show (if c' = c then 0 else _) = if c' = c then 0 else _
      rw [ih]
    | inr b =>
      show 1 + _ = 1 + _
      rw [ih]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **A carried filling has the presentations of the filling**, with the same link, signature and
value. -/
theorem exists_presentation_carried (Q : SurgeryPresentation P) :
    ∃ Q' : SurgeryPresentation (carriedFilling P j hj), Q'.components = Q.components ∧
      linkSignature Q' = linkSignature Q ∧
      ∀ (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a i, S.grading.component a (R a i)),
        Q'.value D N R hR = Q.value D N R hR := by
  let H : (P.map.comp (carriedBack P j hj)).Homotopy (Q.viewed.comp (carriedBack P j hj)) :=
    Q.homotopy.comp (ContinuousMap.Homotopy.refl (carriedBack P j hj))
  refine ⟨{
    slots := Q.slots
    components := Q.components
    word := Q.word
    segments := Q.segments
    segments_perm := Q.segments_perm
    shift := Q.shift
    linkDegree := Q.linkDegree
    length_eq := Q.length_eq
    row_eq := Q.row_eq
    slot := Q.slot
    slot_eq := fun a => by rw [firstSlot_carried]; exact Q.slot_eq a
    turns := Q.turns
    turns_pos := Q.turns_pos
    turns_end := Q.turns_end
    turns_between := Q.turns_between
    componentSlot := Q.componentSlot
    componentSlot_label := Q.componentSlot_label
    componentSlot_unique := Q.componentSlot_unique
    cover := Q.cover
    link := Q.link
    link_eq := Q.link_eq
    tube := Q.tube
    framing_eq := Q.framing_eq
    surgery := fun y => j (Q.surgery y)
    isSurgeryMap := Q.isSurgeryMap.comp_diffeomorph j hj
    coupon_eq := fun c q hq => by rw [firstSlot_carried]; exact congrArg j (Q.coupon_eq c q hq)
    arc_eq := fun a q hq => congrArg j (Q.arc_eq a q hq)
    viewed := Q.viewed.comp (carriedBack P j hj)
    homotopy := H
    viewed_high := fun p hp h => by
      have h' : Q.surgery (Knot.stereoInv p) ∈ P.graph.supportᶜ := fun hs =>
        h ((mem_support_carriedGraph P j hj _).2 (by simpa using hs))
      exact (congrArg Q.viewed (carriedBack_apply P j hj h h')).trans (Q.viewed_high p hp h')
    meridian := fun i => by
      obtain ⟨p, a, ha, hp, he⟩ := Q.meridian i
      refine ⟨p, a, ha, fun s => ?_, he⟩
      obtain ⟨h, e⟩ := hp s
      exact ⟨mem_carried_compl P j hj h,
        e.trans (congrArg Q.viewed (carriedBack_apply P j hj _ h).symm)⟩
    shift_eq := fun c => by
      obtain ⟨p, hp, he⟩ := Q.shift_eq c
      have hb := congrArg Q.viewed (carriedBack_apply P j hj
        ((carriedGraph P j hj).couponBase c).2 (P.graph.couponBase c).2)
      refine ⟨p.cast rfl hb, fun s => ?_, ?_⟩
      · obtain ⟨h, e⟩ := hp s
        refine ⟨?_, ?_⟩
        · rw [firstSlot_carried]
          exact mem_carried_compl P j hj h
        · refine e.trans (congrArg Q.viewed (Subtype.ext ?_))
          simp only [carriedBack, ContinuousMap.coe_mk]
          rw [firstSlot_carried]
          exact (j.symm_apply_apply _).symm
      · refine (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext ?_)).trans he
        funext t
        have hz : carriedBack P j hj ((carriedGraph P j hj).couponBase c) = P.graph.couponBase c :=
          Subtype.ext (j.symm_apply_apply _)
        simp only [Path.trans_apply, Path.symm_apply]
        split_ifs <;> first | rfl | simp [H, hz] },
    rfl, rfl, fun D N R hR => rfl⟩

end Carried

/-- **A refinement from an image**: if the graph of a filling goes into that of a second one, the
further part coloured by units and identities, then the second one carried back refines it. -/
theorem exists_refinement_of_image (P₀ : Filling S φ) [IsEmpty P₀.bare.base₁.M]
    (Ξ : P₀.bare.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P₀.bare.W)
    (hΞ : P₀.bare.orientation.toOrientation.Preserves P₀.bare.orientation.toOrientation Ξ)
    (Γ : RibbonGraph P₀.bare.toCobordism) (f : C(↥Γ.supportᶜ, X))
    (hf : ∀ p ∈ P₀.bare.base₁.basepoints, ∀ h : P₀.bare.incl₁ p ∈ Γ.supportᶜ,
      f ⟨P₀.bare.incl₁ p, h⟩ = x) (u : Colouring S φ Γ f)
    (I : P₀.GraphImage ⟨P₀.bare, P₀.isEmpty₀, Γ, f, hf, u⟩ Ξ)
    (hdeg : ∀ a : Γ.Arc, a.1 ∉ range I.index → u.degree a = 1)
    (hunit : ∀ c ∉ range I.index, IsUnitCoupon S ⟨P₀.bare, P₀.isEmpty₀, Γ, f, hf, u⟩ c) :
    ∃ (ρ : Refinement P₀)
      (hΞ' : P₀.bare.orientation.toOrientation.Preserves P₀.bare.orientation.toOrientation
        Ξ.symm),
      ρ.toFilling =
        @carriedFilling X _ x k _ G _ C _ _ _ _ S φ ⟨P₀.bare, P₀.isEmpty₀, Γ, f, hf, u⟩ Ξ.symm
          hΞ' ‹_› := by
  let Pu : Filling S φ := ⟨P₀.bare, P₀.isEmpty₀, Γ, f, hf, u⟩
  have hΞ' := hΞ.diffeomorph_symm
  refine ⟨{
    graph := carriedGraph Pu Ξ.symm hΞ'
    map := Pu.map.comp (carriedBack Pu Ξ.symm hΞ')
    map_basepoint := fun p => isEmptyElim p
    colouring := carriedColouring Pu Ξ.symm hΞ'
    image :=
      { index := I.index
        index_injective := I.index_injective
        size_eq := I.size_eq
        perm_eq := I.perm_eq
        coupon_eq := fun c p hp =>
          (congrArg Ξ.symm (I.coupon_eq c p hp)).trans (Ξ.symm_apply_apply _)
        arc_eq := fun a p hp => (congrArg Ξ.symm (I.arc_eq a p hp)).trans (Ξ.symm_apply_apply _)
        map_eq := fun w h h' => by
          have h'' : Ξ w ∈ Γ.supportᶜ := fun hs =>
            h' ((mem_support_carriedGraph Pu Ξ.symm hΞ' _).2 hs)
          exact (congrArg Pu.map (Subtype.ext rfl :
            carriedBack Pu Ξ.symm hΞ' ⟨id w, h'⟩ = ⟨Ξ w, h''⟩)).trans (I.map_eq w h h'')
        arcTrack_eq := I.arcTrack_eq
        couponTrack_eq := I.couponTrack_eq
        colour_eq := I.colour_eq
        hom_eq := I.hom_eq }
    degree_eq_one := hdeg
    hom_eq_unit := fun c hc => hunit c hc }, hΞ', rfl⟩

end ShortProofs.SurgeryHQFT

end
