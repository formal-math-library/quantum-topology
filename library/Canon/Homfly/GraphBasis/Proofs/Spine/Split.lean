/-
The parts of a spine handlebody over the parts of its surface.
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.SidePart
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Homfly.GraphBasis.Proofs.Spine.LocalComplement
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.FurtherTheory.HandlebodySpine.Connected
import Canon.Lemmas.Manifold.SumElimDiffeomorph

/-!
# Parts of spine handlebodies

A clopen part of the surface of a spine handlebody is the boundary of a clopen part of the
handlebody: the complement of the spine is a product, and the spine separates nowhere locally.
So a spine handlebody of a disjoint union of surfaces is the disjoint union of spine handlebodies
of the two, with all colourings.

## Main results

* `SkeinStructure.GraphBasis.IsSpine.exists_isClopen`.
* `SkeinStructure.GraphBasis.exists_split`.
-/

open Set Function Filter Manifold Topology CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

/-- **A part of the surface bounds a part of a spine handlebody.** -/
theorem IsSpine.exists_isClopen {M : DecoratedCobordism DecoratedSurface.empty S}
    (hM : M.graph.IsSpine) {V : Set S.surface.carrier} (hV : IsClopen V) :
    ∃ U : Set M.toBordismB.carrier, IsClopen U ∧
      ∀ q, M.toBordismB.outCollar q ∈ U ↔ q.2 ∈ V := by
  obtain ⟨h, hh⟩ := IsSpine.exists_homeomorph hM
  have hG : IsClosed M.graph.support := M.graph.isClosed_support
  let side : Set S.surface.carrier → Set M.toBordismB.carrier := fun V' =>
    Subtype.val '' (h ⁻¹' {p | p.1.1 ∈ V'})
  have hside : ∀ V', IsOpen V' → IsOpen (side V') := fun V' hV' =>
    hG.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _
      ((hV'.preimage (continuous_subtype_val.comp continuous_fst)).preimage h.continuous)
  have hdisj : Disjoint (side V) (side Vᶜ) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := hx'
    rw [Subtype.ext hab] at hb
    exact hb ha
  have hcover : M.graph.supportᶜ ⊆ side V ∪ side Vᶜ := fun x hx =>
    (em ((h ⟨x, hx⟩).1.1 ∈ V)).imp (fun hm => ⟨⟨x, hx⟩, hm, rfl⟩) fun hm => ⟨⟨x, hx⟩, hm, rfl⟩
  have hnG : ∀ V', ∀ x ∈ side V', x ∉ M.graph.support := fun V' x hx => by
    obtain ⟨a, -, rfl⟩ := hx
    exact a.2
  have hsep : Disjoint (closure (side V)) (closure (side Vᶜ)) := disjoint_left.2 fun x hx hx' => by
    by_cases hxG : x ∈ M.graph.support
    · obtain ⟨B, hB, hxB, -, hBc⟩ :=
        exists_isPreconnected_diff_graph M.graph isOpen_univ hxG (mem_univ x) fun _ _ _ =>
          subset_univ _
      obtain ⟨a, haB, ha⟩ := mem_closure_iff.1 hx B hB hxB
      obtain ⟨b, hbB, hb⟩ := mem_closure_iff.1 hx' B hB hxB
      obtain ⟨c, -, hc, hc'⟩ := hBc _ _ (hside V hV.isOpen) (hside Vᶜ hV.compl.isOpen)
        (fun y hy => hcover hy.2) ⟨a, ⟨haB, hnG _ a ha⟩, ha⟩ ⟨b, ⟨hbB, hnG _ b hb⟩, hb⟩
      exact disjoint_left.1 hdisj hc hc'
    · rcases hcover hxG with hm | hm
      · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx' _ (hside V hV.isOpen) hm
        exact disjoint_left.1 hdisj hy hy'
      · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ (hside Vᶜ hV.compl.isOpen) hm
        exact disjoint_left.1 hdisj hy' hy
  have hall : closure (side V) ∪ closure (side Vᶜ) = univ := by
    rw [← closure_union]
    exact eq_univ_of_univ_subset (((dense_compl_graph_support M).closure_eq.ge).trans
      (closure_mono hcover))
  have hU : IsClopen (closure (side V)) := by
    refine ⟨isClosed_closure, ?_⟩
    rw [show closure (side V) = (closure (side Vᶜ))ᶜ from Subset.antisymm
      (fun x hx => disjoint_left.1 hsep hx)
      fun x hx => ((hall.ge (mem_univ x)).resolve_right hx)]
    exact isClosed_closure.isOpen_compl
  refine ⟨closure (side V), hU, ?_⟩
  -- on the boundary
  have hend : Continuous M.toBordismB.outEnd :=
    M.toBordismB.isOpenEmbedding_outCollar.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hoff : ∀ y, y ∉ MarkedPoint.pt '' S.marks →
      (M.toBordismB.outEnd y ∈ closure (side V) ↔ y ∈ V) := by
    intro y hy
    have hyG : M.toBordismB.outEnd y ∉ M.graph.support := fun hm =>
      hy ((M.graph.outEnd_mem_support_iff y).1 hm)
    have he : h ⟨_, hyG⟩ = (⟨y, hy⟩, ⟨0, le_rfl, zero_lt_one⟩) := hh _ _ rfl
    refine ⟨fun hm => ?_, fun hm => subset_closure ⟨⟨_, hyG⟩,
      show (h ⟨_, hyG⟩).1.1 ∈ V by rw [he]; exact hm, rfl⟩⟩
    by_contra hn
    exact disjoint_left.1 hsep hm (subset_closure ⟨⟨_, hyG⟩,
      show (h ⟨_, hyG⟩).1.1 ∈ Vᶜ by rw [he]; exact hn, rfl⟩)
  have hsame : M.toBordismB.outEnd ⁻¹' (closure (side V)) = V := by
    have key : ∀ D : Set S.surface.carrier, IsOpen D → D ⊆ MarkedPoint.pt '' S.marks →
        D = ∅ := fun D hD hsub => eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨d, -, hemb, hd, -⟩ := Canon.exists_modelSpace_embedding_subset
        (E := EuclideanSpace ℝ (Fin 2)) hD hx
      exact (infinite_range_of_injective hemb.injective)
        ((S.finite_marks.image _).subset (hd.trans hsub))
    have hU' := hU.preimage hend
    have h₁ := key _ (hU'.isOpen.sdiff hV.isClosed) fun y hy => by
      by_contra hn; exact hy.2 ((hoff y hn).1 hy.1)
    have h₂ := key _ (hV.isOpen.sdiff hU'.isClosed) fun y hy => by
      by_contra hn; exact hy.2 ((hoff y hn).2 hy.1)
    exact Subset.antisymm (sdiff_eq_bot_iff.1 h₁) (sdiff_eq_bot_iff.1 h₂)
  intro q
  rw [show q.2 ∈ V ↔ M.toBordismB.outEnd q.2 ∈ closure (side V) from
    (Set.ext_iff.1 hsame q.2).symm]
  exact outCollar_mem_iff hU q.1 q.2

/-- The first of two surfaces as a part of their disjoint union. -/
def SurfacePart.inl (S T : DecoratedSurface C) : SurfacePart S (S.sum T) where
  incl := Sum.inl
  mark := MarkedPoint.inl
  isLocalDiffeomorph := (isLocalDiffeomorph_sum_iff.1
    ((Diffeomorph.refl (𝓡 2) (S.surface.sum T.surface).carrier ∞).isLocalDiffeomorph)).1
  injective := Sum.inl_injective
  preserves := Manifold.Orientation.preserves_inl _ _
  pt_mark _ := rfl
  positive_mark _ := rfl
  colour_mark _ := rfl
  vec_mark p := (congrArg
    (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
    (mfderiv_sumInl (𝕜 := ℝ) (I := 𝓡 2) (M := S.surface.carrier) (M' := T.surface.carrier)
      (q := p.pt) (p := Sum.inl p.pt))).symm
  image_marks := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨Or.inl ⟨p, hp, rfl⟩, p.pt, rfl⟩
    · rintro q ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, x, hx⟩
      · exact ⟨p, hp, rfl⟩
      · exact absurd hx Sum.inl_ne_inr

/-- The second of two surfaces as a part of their disjoint union. -/
def SurfacePart.inr (S T : DecoratedSurface C) : SurfacePart T (S.sum T) where
  incl := Sum.inr
  mark := MarkedPoint.inr
  isLocalDiffeomorph := (isLocalDiffeomorph_sum_iff.1
    ((Diffeomorph.refl (𝓡 2) (S.surface.sum T.surface).carrier ∞).isLocalDiffeomorph)).2
  injective := Sum.inr_injective
  preserves := Manifold.Orientation.preserves_inr _ _
  pt_mark _ := rfl
  positive_mark _ := rfl
  colour_mark _ := rfl
  vec_mark p := (congrArg
    (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
    (mfderiv_sumInr (𝕜 := ℝ) (I := 𝓡 2) (M := S.surface.carrier) (M' := T.surface.carrier)
      (q' := p.pt))).symm
  image_marks := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨Or.inr ⟨p, hp, rfl⟩, p.pt, rfl⟩
    · rintro q ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, x, hx⟩
      · exact absurd hx Sum.inr_ne_inl
      · exact ⟨p, hp, rfl⟩

/-- **The part of a spine handlebody over a part of its surface is a spine handlebody.** -/
theorem IsSpine.partCobordism {S' : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S} (hM : M.graph.IsSpine)
    (U : TopologicalSpace.Opens M.toBordismB.carrier)
    (hU : IsClosed (U : Set M.toBordismB.carrier))
    (P : SurfacePart S' S) (hP : M.toBordismB.outEnd ⁻¹' U = range P.incl) {n : ℤ} :
    (partCobordism M U hU P hP n).graph.IsSpine := by
  obtain ⟨h, hh⟩ := IsSpine.exists_homeomorph hM
  refine IsSpine.of_legs hM (fun c => ?_) ?_
  · exact ⟨_, fun top => (List.length_map _).symm.trans
      (congrArg List.length (RibbonGraphB.map_restrictLegs
        (separates_sideSet (T := M.graph) (U := (U : Set M.toBordismB.carrier))
          ⟨hU, U.isOpen⟩).mem_couponsOutside c top))⟩
  set G := (GraphBasis.partCobordism M U hU P hP n).graph.support
  have hG : ∀ x : U, x ∈ G ↔ (x : M.toBordismB.carrier) ∈ M.graph.support := fun x => by
    refine ⟨fun hx => ((image_support_partCobordism M U hU P hP n).le ⟨x, hx, rfl⟩).1,
      fun hx => ?_⟩
    obtain ⟨y, hy, e⟩ := (image_support_partCobordism M U hU P hP n).ge ⟨hx, x.2⟩
    exact Subtype.ext e ▸ hy
  have hmark : ∀ p, p ∉ MarkedPoint.pt '' S'.marks → P.incl p ∉ MarkedPoint.pt '' S.marks :=
    fun p hp ⟨q, hq, e⟩ => by
      obtain ⟨p', hp', rfl⟩ := P.image_marks.ge ⟨hq, e ▸ mem_range_self p⟩
      exact hp ⟨p', hp', P.injective ((P.pt_mark p').symm.trans e)⟩
  -- over a point of the surface the product line lies on one side
  have hside : ∀ (p : {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks}) (t : Ico (0 : ℝ) 1),
      (h.symm (p, t) : M.toBordismB.carrier) ∈ U ↔ p.1 ∈ range P.incl := fun p t => by
    have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
    have hl : _root_.IsPreconnected (range fun t => (h.symm (p, t) : M.toBordismB.carrier)) :=
      isPreconnected_range (continuous_subtype_val.comp
        (h.symm.continuous.comp (continuous_const.prodMk continuous_id)))
    have hx : M.toBordismB.outEnd p.1 ∉ M.graph.support := fun hm =>
      p.2 ((M.graph.outEnd_mem_support_iff p.1).1 hm)
    have h0 : (h.symm (p, ⟨0, le_rfl, zero_lt_one⟩) : M.toBordismB.carrier) =
        M.toBordismB.outEnd p.1 := by
      rw [show (p, (⟨0, le_rfl, zero_lt_one⟩ : Ico (0 : ℝ) 1)) = h ⟨_, hx⟩ from
        (hh ⟨_, hx⟩ p rfl).symm, h.symm_apply_apply]
    rw [← hP]
    refine ⟨fun hm => ?_, fun hm => hl.subset_isClopen ⟨hU, U.isOpen⟩
      ⟨_, ⟨⟨0, le_rfl, zero_lt_one⟩, h0⟩, hm⟩ ⟨t, rfl⟩⟩
    exact hl.subset_isClopen ⟨hU, U.isOpen⟩ ⟨_, ⟨t, rfl⟩, hm⟩ ⟨⟨0, le_rfl, zero_lt_one⟩, h0⟩
  let i : {p : S'.surface.carrier // p ∉ MarkedPoint.pt '' S'.marks} →
      {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} :=
    fun p => ⟨P.incl p.1, hmark p.1 p.2⟩
  have hi : IsEmbedding i :=
    IsEmbedding.of_comp
      ((P.isLocalDiffeomorph.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val
      ((IsOpenEmbedding.of_continuous_injective_isOpenMap P.isLocalDiffeomorph.contMDiff.continuous
        P.injective P.isLocalDiffeomorph.isOpenMap).isEmbedding.comp IsEmbedding.subtypeVal)
  let F : {p : S'.surface.carrier // p ∉ MarkedPoint.pt '' S'.marks} × Ico (0 : ℝ) 1 →
      {x : U // x ∉ G} := fun q =>
    ⟨⟨(h.symm (i q.1, q.2)).1, (hside _ _).2 (mem_range_self _)⟩,
      fun hm => (h.symm (i q.1, q.2)).2 ((hG _).1 hm)⟩
  have hcF : Continuous fun q => ((F q).1 : M.toBordismB.carrier) :=
    (continuous_subtype_val (p := fun x => x ∉ M.graph.support)).comp
      (h.symm.continuous.comp (hi.continuous.prodMap continuous_id))
  have hF : IsEmbedding F := by
    refine IsEmbedding.of_comp ((hcF.subtype_mk _).subtype_mk _) continuous_subtype_val ?_
    refine IsEmbedding.of_comp (hcF.subtype_mk _) continuous_subtype_val ?_
    exact (IsEmbedding.subtypeVal (p := fun x => x ∉ M.graph.support)).comp
      (h.symm.isEmbedding.comp (hi.prodMap IsEmbedding.id))
  have hs : Function.Surjective F := fun x => by
    have hx : x.1.1 ∉ M.graph.support := fun hm => x.2 ((hG _).2 hm)
    obtain ⟨p, hp⟩ := (hside (h ⟨_, hx⟩).1 (h ⟨_, hx⟩).2).1 (by
      rw [show ((h ⟨_, hx⟩).1, (h ⟨_, hx⟩).2) = h ⟨_, hx⟩ from rfl, h.symm_apply_apply]
      exact x.1.2)
    have hp' : p ∉ MarkedPoint.pt '' S'.marks := fun ⟨q, hq, e⟩ => (h ⟨_, hx⟩).1.2
      ⟨_, (P.image_marks.le ⟨q, hq, rfl⟩).1, (P.pt_mark q).trans ((congrArg P.incl e).trans hp)⟩
    refine ⟨(⟨p, hp'⟩, (h ⟨_, hx⟩).2), Subtype.ext (Subtype.ext ?_)⟩
    show (h.symm (i ⟨p, hp'⟩, (h ⟨_, hx⟩).2) : M.toBordismB.carrier) = x.1.1
    rw [show i ⟨p, hp'⟩ = (h ⟨_, hx⟩).1 from Subtype.ext hp]
    exact congrArg Subtype.val (h.symm_apply_apply ⟨_, hx⟩)
  refine ⟨(hF.toHomeomorphOfSurjective hs).symm, fun x p hxp => ?_⟩
  refine (Homeomorph.symm_apply_eq _).2 (Subtype.ext (Subtype.ext ?_))
  have hx : x.1.1 ∉ M.graph.support := fun hm => x.2 ((hG _).2 hm)
  have he := hh ⟨_, hx⟩ (i p) (congrArg Subtype.val hxp)
  show x.1.1 = (h.symm (i p, ⟨0, le_rfl, zero_lt_one⟩) : M.toBordismB.carrier)
  rw [← he, h.symm_apply_apply]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A finite set is split by a predicate into the numbered sets of those that do and do not. -/
theorem bijective_sumElim_kept {α : Type} {n m : ℕ} {p q : α → Prop} (e : Fin n ≃ {a // p a})
    (e' : Fin m ≃ {a // q a}) (h : ∀ a, q a ↔ ¬p a) :
    Function.Bijective (Sum.elim (fun i => (e i).1) fun i => (e' i).1) := by
  refine ⟨?_, fun a => ?_⟩
  · exact (Subtype.val_injective.comp e.injective).sumElim (Subtype.val_injective.comp e'.injective)
      fun i j hij => (h _).1 (e' j).2 (hij ▸ (e i).2)
  · by_cases ha : p a
    · exact ⟨Sum.inl (e.symm ⟨a, ha⟩), by simp⟩
    · exact ⟨Sum.inr (e'.symm ⟨a, (h a).2 ha⟩), by simp⟩

open RibbonGraphB RibbonGraphB.Diagram in
/-- **A spine handlebody of a disjoint union splits.** Its parts over the two surfaces are spine
handlebodies, their ribbons and coupons are those of the whole, and with every colouring it is
their disjoint union. -/
theorem exists_split {S T : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty (S.sum T)) (hM : M.graph.IsSpine) :
    ∃ (M₁ : DecoratedCobordism DecoratedSurface.empty S)
      (M₂ : DecoratedCobordism DecoratedSurface.empty T)
      (r : Fin M₁.graph.diagram.graph.ribbons ⊕ Fin M₂.graph.diagram.graph.ribbons ≃
        Fin M.graph.diagram.graph.ribbons)
      (c : Fin M₁.graph.diagram.graph.coupons ⊕ Fin M₂.graph.diagram.graph.coupons ≃
        Fin M.graph.diagram.graph.coupons)
      (hb₁ : ∀ (col : Fin M.graph.diagram.graph.ribbons → C) v top,
        M₁.graph.diagram.graph.baseColour (fun i => col (r (.inl i))) v top =
          M.graph.diagram.graph.baseColour col (c (.inl v)) top)
      (hb₂ : ∀ (col : Fin M.graph.diagram.graph.ribbons → C) v top,
        M₂.graph.diagram.graph.baseColour (fun i => col (r (.inr i))) v top =
          M.graph.diagram.graph.baseColour col (c (.inr v)) top),
      M₁.graph.IsSpine ∧ M₂.graph.IsSpine ∧
      (∀ b, M₁.graph.diagram.graph.IsFree b ↔ M.graph.diagram.graph.IsFree (r (.inl b.1), b.2)) ∧
      (∀ b, M₂.graph.diagram.graph.IsFree b ↔ M.graph.diagram.graph.IsFree (r (.inr b.1), b.2)) ∧
      (∀ i, M₁.graph.diagram.colouring.ribbon i = M.graph.diagram.colouring.ribbon (r (.inl i))) ∧
      (∀ i, M₂.graph.diagram.colouring.ribbon i = M.graph.diagram.colouring.ribbon (r (.inr i))) ∧
      ∀ (χ : M.graph.diagram.graph.Colouring C) (h) (h₁) (h₂),
        ∃ X : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum T),
          (M₁.recolour ⟨fun i => χ.ribbon (r (.inl i)), fun v => eqToHom (hb₁ χ.ribbon v false) ≫
              χ.coupon (c (.inl v)) ≫ eqToHom (hb₁ χ.ribbon v true).symm⟩ h₁).IsDisjointUnion
            (M₂.recolour ⟨fun i => χ.ribbon (r (.inr i)), fun v => eqToHom (hb₂ χ.ribbon v false) ≫
              χ.coupon (c (.inr v)) ≫ eqToHom (hb₂ χ.ribbon v true).symm⟩ h₂) X ∧
          (M.recolour χ h).IsDiffeomorphic
            (X.relabelIn (SurfaceIso.sumEmpty (DecoratedSurface.empty (C := C))).symm) := by
  obtain ⟨U₀, hU₀, hUq⟩ := IsSpine.exists_isClopen hM
    (isClopen_range_inl (X := S.surface.carrier) (Y := T.surface.carrier))
  let U : TopologicalSpace.Opens M.toBordismB.carrier := ⟨U₀, hU₀.isOpen⟩
  let U' : TopologicalSpace.Opens M.toBordismB.carrier := ⟨U₀ᶜ, hU₀.compl.isOpen⟩
  have hP₁ : M.toBordismB.outEnd ⁻¹' U = range (SurfacePart.inl S T).incl :=
    Set.ext fun y => hUq (halfLineMk 0, y)
  have hP₂ : M.toBordismB.outEnd ⁻¹' U' = range (SurfacePart.inr S T).incl :=
    (Set.ext fun y => not_congr (hUq (halfLineMk 0, y))).trans isCompl_range_inl_range_inr.compl_eq
  let M₁ := GraphBasis.partCobordism M U hU₀.isClosed (SurfacePart.inl S T) hP₁ M.weight
  let M₂ := GraphBasis.partCobordism M U' hU₀.compl.isClosed (SurfacePart.inr S T) hP₂ 0
  have hK : M.graph.diagram.Separates (sideSet M.graph (U : Set M.toBordismB.carrier)) :=
    separates_sideSet hU₀
  have hK' : M.graph.diagram.Separates (sideSet M.graph (U' : Set M.toBordismB.carrier)) :=
    separates_sideSet hU₀.compl
  have hne : ∀ z ∈ M.graph.diagram.support ∩ openCube,
      z ∈ sideSet M.graph (U' : Set M.toBordismB.carrier) ↔
        z ∉ sideSet M.graph (U : Set M.toBordismB.carrier) := fun z hz => by
    rw [mem_sideSet_iff ⟨z, M.graph.support_subset_nhd hz⟩ hz.2,
      mem_sideSet_iff ⟨z, M.graph.support_subset_nhd hz⟩ hz.2]
    rfl
  have hr : ∀ i,
      i ∉ M.graph.diagram.ribbonsOutside (sideSet M.graph (U' : Set M.toBordismB.carrier)) ↔
      ¬i ∉ M.graph.diagram.ribbonsOutside (sideSet M.graph (U : Set M.toBordismB.carrier)) :=
    fun i => by
    have hhalf : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [notMem_ribbonsOutside, notMem_ribbonsOutside, ← hK'.1 i _ hhalf, ← hK.1 i _ hhalf]
    exact hne _ (strand_half_mem i)
  have hc : ∀ i,
      i ∉ M.graph.diagram.couponsOutside (sideSet M.graph (U' : Set M.toBordismB.carrier)) ↔
      ¬i ∉ M.graph.diagram.couponsOutside (sideSet M.graph (U : Set M.toBordismB.carrier)) :=
    fun i => by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    rw [notMem_couponsOutside, notMem_couponsOutside]
    exact hne _ ⟨Or.inr (mem_iUnion.2 ⟨i, _, h0, rfl⟩),
      M.graph.diagram.plaque_mem_openCube i _ h0⟩
  let r : Fin M₁.graph.diagram.graph.ribbons ⊕ Fin M₂.graph.diagram.graph.ribbons ≃
      Fin M.graph.diagram.graph.ribbons :=
    Equiv.ofBijective _ (bijective_sumElim_kept (M.graph.diagram.graph.keptRibbon _)
      (M.graph.diagram.graph.keptRibbon _) hr)
  let c : Fin M₁.graph.diagram.graph.coupons ⊕ Fin M₂.graph.diagram.graph.coupons ≃
      Fin M.graph.diagram.graph.coupons :=
    Equiv.ofBijective _ (bijective_sumElim_kept (M.graph.diagram.graph.keptCoupon _)
      (M.graph.diagram.graph.keptCoupon _) hc)
  refine ⟨M₁, M₂, r, c, fun col v top => baseColour_restrict hK.mem_couponsOutside col v top,
    fun col v top => baseColour_restrict hK'.mem_couponsOutside col v top,
    IsSpine.partCobordism hM U hU₀.isClosed _ hP₁,
    IsSpine.partCobordism hM U' hU₀.compl.isClosed _ hP₂,
    isFree_restrict_iff hK, isFree_restrict_iff hK', fun _ => rfl, fun _ => rfl,
    fun χ h h₁ h₂ => ?_⟩
  refine ⟨(M.recolour χ h).relabelIn (SurfaceIso.sumEmpty (DecoratedSurface.empty (C := C))), ?_,
    Diffeomorph.refl _ M.toBordismB.carrier _, ⟨?_, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩, BordismFigure.map_id_eq _, rfl⟩
  swap
  · exact fun x => M.toBordismB.orientation.preservesAt_id x
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (U ⊕ U') ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.toBordismB.carrier,
      ⇑ψ = Sum.elim Subtype.val Subtype.val :=
    exists_diffeomorph_eq_sumElim_iff.2 ⟨isLocalDiffeomorph_subtype_val U,
      isLocalDiffeomorph_subtype_val U', Subtype.val_injective, Subtype.val_injective,
      by rw [Subtype.range_coe, Subtype.range_coe]; exact isCompl_compl⟩
  have e₁ := figure_partCobordism (M.recolour χ h) U hU₀.isClosed (SurfacePart.inl S T) hP₁
    M.weight
  have e₂ := figure_partCobordism (M.recolour χ h) U' hU₀.compl.isClosed (SurfacePart.inr S T) hP₂ 0
  have hl : (ψ ∘ Sum.inl : U → M.toBordismB.carrier) = Subtype.val := by rw [hψ]; rfl
  have hr' : (ψ ∘ Sum.inr : U' → M.toBordismB.carrier) = Subtype.val := by rw [hψ]; rfl
  refine ⟨ψ, ⟨?_, ⟨1, one_pos, fun p => ?_⟩, ⟨1, one_pos, fun p _ => ?_⟩⟩, ?_, ?_, ?_⟩
  · show ((M.toBordismB.orientation.restrictOpens U).sum
      (M.toBordismB.orientation.restrictOpens U')).Preserves M.toBordismB.orientation ψ
    rw [hψ]
    exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨M.toBordismB.orientation.restrictOpens_preserves U,
        M.toBordismB.orientation.restrictOpens_preserves U'⟩
  · exact p.2.elim isEmptyElim isEmptyElim
  · obtain ⟨t, x | x⟩ := p <;> exact congrFun hψ _
  · refine Eq.trans ?_ (congrArg₂ (fun (A B : BordismFigure C M.toBordismB.carrier) => A.1 ∪ B.1)
      ((congrArg (BordismFigure.map · _) hl).trans e₁)
      ((congrArg (BordismFigure.map · _) hr').trans e₂)).symm
    ext z
    exact ⟨fun hz => (em (z.1 ∈ U₀)).imp (⟨hz, ·⟩) (⟨hz, ·⟩), fun hz => hz.elim (·.1) (·.1)⟩
  · refine Eq.trans ?_ (congrArg₂ (fun (A B : BordismFigure C M.toBordismB.carrier) => A.2 ∪ B.2)
      ((congrArg (BordismFigure.map · _) hl).trans e₁)
      ((congrArg (BordismFigure.map · _) hr').trans e₂)).symm
    ext z
    refine ⟨fun hz => ?_, fun hz => hz.elim (·.1) (·.1)⟩
    by_cases hU' : ∃ q, z.1 q ∈ U₀
    · obtain ⟨q, hq⟩ := hU'
      exact Or.inl ⟨hz, fun q' => coupon_mem_of_mem (T := (M.recolour χ h).graph) hU₀ hz q q' hq⟩
    · exact Or.inr ⟨hz, fun q hq => hU' ⟨q, hq⟩⟩
  · exact (add_zero _).symm

end SkeinStructure.GraphBasis

end
