/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.ElbowGluing
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.EmbeddingFactor
import Canon.Lemmas.FurtherTheory.GraphHQFT.Part
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightComposite
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Composites

/-!
# Composites as disjoint unions with an elbow

Two upright coloured `G`-cobordisms from and to empty surfaces are composed along a surface `M`.
The composite is also glued from the disjoint union of the first one and the second one, read
backwards, and the elbow over `M`.

## Main results

* `ComplementaryLemmas.SurgeryQuotient.exists_joined_glued`: the composite is glued in this way.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT FieldTheoryResults.HQFTUnique
open FurtherTheory FurtherTheory.GraphHQFT Manifold
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ComplementaryLemmas.SurgeryQuotient

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **An embedded coloured graph is embedded along another map**, too, if this agrees with the first
one near the graph, where its own map to the target stays the same. -/
def _root_.FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.slid {P Q : ColouredXGraph S φ}
    {g g' : P.mapClass.Rep} {h : Q.mapClass.Rep} {j j' : P.space.W → Q.space.W}
    (F : (P.withMap g).Embedding (Q.withMap h) j)
    (K : g.1.1.HomotopyRel g'.1.1 (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)))
    (hK : ∀ t e, K (t, P.graph.copy e) = g.1.1 (P.graph.copy e)) (h₁ : IsClosedEmbedding j')
    (h₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j')
    (h₃ : P.space.orientation.IsPreserving Q.space.orientation j')
    (h₄ : ∀ e, ∀ p ∈ box, j' (P.graph.thick e p) = j (P.graph.thick e p))
    (h₅ : ∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = j' w →
      h.1.1 w' = g'.1.1 w) : (P.withMap g').Embedding (Q.withMap h) j' :=
  have key : ∀ {e' : Q.graph.Stratum} {e : P.graph.Stratum} (_ : e' = F.toGraphEmbedding.stratum e)
      {q : Q.Point} {γ' : Q.Track q e'} {p : P.Point} {γ : P.Track p e} {a : G},
      GGraph.DiffersBy φ h g' γ' γ a → GGraph.DiffersBy φ h g γ' γ a := by
    rintro _ e rfl q γ' p γ a ha
    refine ha.moved K.symm (.refl h.1.1 _) fun t => Eq.trans ?_ (hK _ e).symm
    exact F.map_eq _ _ (F.toGraphEmbedding.copyPoint_eq e _)
  { isClosedEmbedding := h₁
    contMDiff := h₂
    isPreserving := h₃
    arc := F.arc
    coupon := F.coupon
    legs_eq := F.legs_eq
    arc_eq := fun r p hp => (F.arc_eq r p hp).trans (h₄ (.inl r) p hp).symm
    coupon_eq := fun c p hp => (F.coupon_eq c p hp).trans (h₄ (.inr c) p hp).symm
    map_eq := h₅
    iso := fun γ' _ _ γ hr a ha => F.iso γ' γ hr a (key (congrArg Sum.inl hr) ha)
    iso_left := fun β γ' γ'' hγ _ _ γ hr a b hb ha hba => F.iso_left β γ' γ'' hγ γ hr a b hb _ _
    iso_right := fun γ' _ _ _ β γ γ'' hγ hr a b hb ha hab =>
      F.iso_right γ' β γ γ'' hγ hr a b hb _ _
    hom_natural := fun γ' γ a ha => F.hom_natural γ' γ a (key rfl ha) }

/-- **Embeddings of two graphs that form a third one** are put together. -/
theorem _root_.FurtherTheory.GraphHQFT.MappedGraph.Embedding.nonempty_of_isCompl
    {P R J Q : MappedGraph X x} {i : P.space.W → J.space.W} {j : R.space.W → J.space.W}
    {f : J.space.W → Q.space.W} (F : P.Embedding J i) (F' : R.Embedding J j)
    (ha : IsCompl (range F.arc) (range F'.arc)) (hc : IsCompl (range F.coupon) (range F'.coupon))
    (hij : range i ∪ range j = univ) (h₁ : IsClosedEmbedding f)
    (h₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f)
    (h₃ : J.space.orientation.IsPreserving Q.space.orientation f) (E : P.Embedding Q (f ∘ i))
    (E' : R.Embedding Q (f ∘ j)) : Nonempty (J.Embedding Q f) := by
  let a := Equiv.ofBijective _ (bijective_of_isCompl_range F.injective_arc F'.injective_arc ha)
  let c := Equiv.ofBijective _
    (bijective_of_isCompl_range F.injective_coupon F'.injective_coupon hc)
  let arc r := Sum.elim E.arc E'.arc (a.symm r)
  let coupon r := Sum.elim E.coupon E'.coupon (c.symm r)
  have ha₀ : ∀ r, arc (F.arc r) = E.arc r := fun r =>
    congrArg (Sum.elim E.arc E'.arc) (a.symm_apply_apply (.inl r))
  have ha₁ : ∀ r, arc (F'.arc r) = E'.arc r := fun r =>
    congrArg (Sum.elim E.arc E'.arc) (a.symm_apply_apply (.inr r))
  have hc₀ : ∀ r, coupon (F.coupon r) = E.coupon r := fun r =>
    congrArg (Sum.elim E.coupon E'.coupon) (c.symm_apply_apply (.inl r))
  have hc₁ : ∀ r, coupon (F'.coupon r) = E'.coupon r := fun r =>
    congrArg (Sum.elim E.coupon E'.coupon) (c.symm_apply_apply (.inr r))
  refine ⟨{
    isClosedEmbedding := h₁
    contMDiff := h₂
    isPreserving := h₃
    arc := arc
    coupon := coupon
    legs_eq := fun r top => ?_
    arc_eq := fun r p hp => ?_
    coupon_eq := fun r p hp => ?_
    map_eq := fun w w' h => ?_ }⟩
  · rcases hc.sup_eq_top.ge (mem_univ r) with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [hc₀, E.legs_eq, F.legs_eq, List.map_map, Prod.map_comp_map,
        show arc ∘ F.arc = E.arc from funext ha₀]
      rfl
    · rw [hc₁, E'.legs_eq, F'.legs_eq, List.map_map, Prod.map_comp_map,
        show arc ∘ F'.arc = E'.arc from funext ha₁]
      rfl
  · rcases ha.sup_eq_top.ge (mem_univ r) with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [ha₀, E.arc_eq r p hp, F.arc_eq r p hp]
      rfl
    · rw [ha₁, E'.arc_eq r p hp, F'.arc_eq r p hp]
      rfl
  · rcases hc.sup_eq_top.ge (mem_univ r) with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [hc₀, E.coupon_eq r p hp, F.coupon_eq r p hp]
      rfl
    · rw [hc₁, E'.coupon_eq r p hp, F'.coupon_eq r p hp]
      rfl
  · rcases hij.ge (mem_univ w.1) with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hv' : v ∈ P.graph.supportᶜ := fun h => w.2 (hv ▸ F.mem_support h)
      exact (E.map_eq ⟨v, hv'⟩ w' (h.trans (congrArg f hv.symm))).trans
        (F.map_eq ⟨v, hv'⟩ w hv.symm).symm
    · have hv' : v ∈ R.graph.supportᶜ := fun h => w.2 (hv ▸ F'.mem_support h)
      exact (E'.map_eq ⟨v, hv'⟩ w' (h.trans (congrArg f hv.symm))).trans
        (F'.map_eq ⟨v, hv'⟩ w hv.symm).symm

variable {L M N : XManifold.{0} X x 2}
  {P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ M)}
  {R : ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N)}
  {Q : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N)}

/-- The base points of a composite are images of those of its parts. -/
theorem points_subset (D : P.Composite R Q) : boundaryPoints Q.space ∪ Q.points ⊆
    D.j₀ '' (boundaryPoints P.space ∪ P.points) ∪ D.j₁ '' (boundaryPoints R.space ∪ R.points) := by
  obtain ⟨p, hp, hp'⟩ := D.points_eq
  rw [hp']
  rintro _ (h | (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | h)
  · exact (ColouredXGraph.boundaryPoints_subset_of_gluing D.toManifoldGluing h).imp
      (image_mono subset_union_left ·) (image_mono subset_union_left ·)
  · exact .inl ⟨q, .inr hq, rfl⟩
  · exact .inr ⟨q, .inr hq, rfl⟩
  · obtain ⟨m, hm, rfl⟩ := hp h
    exact .inl ⟨_, .inl (.inr ⟨_, P.target.image_basepoints.subset ⟨m, hm, rfl⟩, rfl⟩), rfl⟩

/-- **The maps of the two parts of a composite** can be chosen to restrict to the map of the surface
between them, if the graphs lie in the interior. -/
theorem exists_exact (D : P.Composite R Q) (hP : P.toXGraph.IsInner) (hR : R.toXGraph.IsInner) :
    ∃ (p : P.mapClass.Rep) (r : R.mapClass.Rep) (q : Q.mapClass.Rep)
      (F : (P.withMap p).Embedding (Q.withMap q) D.j₀)
      (F' : (R.withMap r).Embedding (Q.withMap q) D.j₁),
      (∀ m, p.1.1 (GGraph.surfaceIncl₁ hP (P.target.toDiffeomorph m)) = M.charMap m) ∧
      (∀ m, r.1.1 (GGraph.surfaceIncl₀ hR (R.source.toDiffeomorph m)) = M.charMap m) ∧
      F.arc = D.part₀.arc ∧ F.coupon = D.part₀.coupon ∧ F'.arc = D.part₁.arc ∧
        F'.coupon = D.part₁.coupon := by
  obtain ⟨H⟩ := P.target.homotopicRel D.part₀.map ⟨_, rfl⟩
  have hglue : ∀ m, D.j₀ (P.target.toFun m) = D.j₁ (R.source.toFun m) := fun m => (D.glue _).trans
    (congrArg (fun m => D.j₁ (R.source.toFun m)) (P.target.toDiffeomorph.symm_apply_apply m))
  have hmap : ∀ m, D.part₀.map.1.1 (P.target.offMarks m) = D.part₁.map.1.1 (R.source.offMarks m) :=
    fun m => D.map_eq _ _ (hglue m)
  obtain ⟨p, K, -, hK⟩ := P.exists_homotopyRel D.part₀.map (.refl _ _) H
  obtain ⟨r, K', hK', -⟩ := R.exists_homotopyRel D.part₁.map
    { toHomotopy := H.toHomotopy.cast (ContinuousMap.ext hmap) rfl
      prop' := fun t m hm => (H.eq_fst t hm).trans (hmap m) } (.refl _ _)
  obtain ⟨q, F, F', h⟩ := exists_pasted (D.part₀.embedding hP) (D.part₁.embedding hR) D.range_union
    (points_subset D) K K' (by
      intro t w v h
      obtain ⟨m, h₁, h₂⟩ := ColouredXGraph.exists_eq_of_gluing D.toManifoldGluing h
      obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
      obtain rfl : P.target.offMarks ⟨m, notMem_empty m⟩ = w := Subtype.ext h₁
      obtain rfl : R.source.offMarks ⟨m, notMem_empty m⟩ = v := Subtype.ext
        (D.isClosedEmbedding₁.injective ((hglue m).symm.trans h))
      exact (hK t _).trans (hK' t _).symm)
  exact ⟨p, r, q, F, F', fun m => (K.apply_one _).symm.trans ((hK 1 ⟨m, notMem_empty m⟩).trans
    (H.apply_one _)), fun m => (K'.apply_one _).symm.trans ((hK' 1 ⟨m, notMem_empty m⟩).trans
      (H.apply_one _)), h⟩

/-- **The first part of a composite is pushed off a collar** of the surface between both parts, and
the map to the target is changed so that the collar is carried to the map of this surface. -/
theorem exists_pushed (D : P.Composite R Q) (hP : P.toXGraph.IsInner) (hR : R.toXGraph.IsInner) :
    ∃ (T : _) (c : P.target.Collar T) (E : c.Push) (p : P.mapClass.Rep) (r : R.mapClass.Rep)
      (q : Q.mapClass.Rep) (F : (P.withMap p).Embedding (Q.withMap q) (D.j₀ ∘ E.toFun))
      (F' : (R.withMap r).Embedding (Q.withMap q) D.j₁),
      (∀ m, p.1.1 (GGraph.surfaceIncl₁ hP (P.target.toDiffeomorph m)) = M.charMap m) ∧
      (∀ m, r.1.1 (GGraph.surfaceIncl₀ hR (R.source.toDiffeomorph m)) = M.charMap m) ∧
      (∀ t m h, halfLineCoord t ≤ 1 → q.1.1 ⟨D.j₀ (c.map (t, m)), h⟩ = M.charMap m) ∧
      F.arc = D.part₀.arc ∧ F.coupon = D.part₀.coupon ∧ F'.arc = D.part₁.arc ∧
        F'.coupon = D.part₁.coupon := by
  obtain ⟨p, r, q, F, F', hp, hr, h₁, h₂, h₃, h₄⟩ := exists_exact D hP hR
  obtain ⟨c⟩ := ColouredSurface.EndIso.nonempty_collar (f := P.target) (T := fun a => a.2.elim)
    fun a => a.2.elim
  obtain ⟨E⟩ := c.nonempty_push
  have hoff : ∀ e, ∀ b ∈ box, P.graph.thick e b ∉ range c.map := by
    rintro (a | a) b hb ⟨⟨t, m⟩, h⟩
    · obtain ⟨a, -⟩ := c.exists_of_map_eq t m a b hb h
      exact a.2.elim
    · exact c.notMem_coupon t m a ⟨b, hb, h.symm⟩
  -- the map after the slide
  let s : C(I × ↥P.graph.supportᶜ, ↥P.graph.supportᶜ) :=
    ⟨fun w => ⟨E.slide (unitInterval.symm w.1, w.2), E.slide_notMem_support _ w.2.2⟩,
      (E.continuous_slide.comp (by fun_prop)).subtype_mk _⟩
  have hs₀ : ∀ w, s (0, w) = w := fun w => Subtype.ext (by
    show E.slide (unitInterval.symm 0, w) = w
    rw [unitInterval.symm_zero, E.slide_one])
  let K : p.1.1.HomotopyRel (p.1.1.comp (s.comp (.prodMk (.const _ 1) (.id _))))
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) :=
    { toFun := fun w => p.1.1 (s w)
      continuous_toFun := by fun_prop
      map_zero_left := fun w => congrArg p.1.1 (hs₀ w)
      map_one_left := fun _ => rfl
      prop' := fun t w hw => congrArg p.1.1 (Subtype.ext (E.slide_of_mem_points _ hw)) }
  have hfix : ∀ t m, E.slide (t, P.target.toFun m) = P.target.toFun m := fun t m => by
    obtain ⟨t', ht', h⟩ := E.slide_map t (halfLineMk 0) m
    rw [c.map_zero] at h
    rw [h, ← c.map_zero]
    refine congrArg (fun t => c.map (t, m)) (halfLine_ext ?_)
    have h₀ := halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))
    exact le_antisymm ht' (h₀.trans_le (halfLineCoord_nonneg t'))
  obtain ⟨q', F₀, F₁, h₅, h₆, h₇, h₈⟩ := exists_pasted F F' D.range_union (points_subset D)
    (g₀' := GGraph.movedRep p K subset_rfl) K (.refl r.1.1 _) (by
      intro t w v h
      obtain ⟨m, h₁, h₂⟩ := ColouredXGraph.exists_eq_of_gluing D.toManifoldGluing h
      obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
      obtain rfl : GGraph.surfaceIncl₁ hP (P.target.toDiffeomorph m) = w := Subtype.ext h₁
      obtain rfl : GGraph.surfaceIncl₀ hR (R.source.toDiffeomorph m) = v := Subtype.ext
        ((congrArg (fun m => R.space.incl₀ (R.source.toDiffeomorph m))
          (P.target.toDiffeomorph.symm_apply_apply m)).symm.trans h₂)
      exact (congrArg p.1.1 (Subtype.ext (hfix _ m))).trans ((hp m).trans (hr m).symm))
  have hcopy : ∀ e, (P.graph.copy e : P.space.W) ∉ range c.map := fun e =>
    hoff e _ ⟨RibbonGraph.centre.2.1, RibbonGraph.centre.2.2, by norm_num⟩
  have hlow : ∀ (w v : ↥P.graph.supportᶜ), E.slide (0, w) = v →
      (GGraph.movedRep p K subset_rfl).1.1 w = p.1.1 v := fun w v h =>
    congrArg p.1.1 (Subtype.ext
      ((congrArg (fun t => E.slide (t, w)) unitInterval.symm_one).trans h))
  refine ⟨_, c, E, p, r, q', F₀.slid K.symm (fun t e => ?_)
    (D.isClosedEmbedding₀.comp (E.contMDiff.continuous.isClosedEmbedding E.injective))
    (D.contMDiff₀.comp E.contMDiff) (D.isPreserving₀.comp E.isPreserving
      (fun _ => D.contMDiff₀.mdifferentiableAt (by simp))
      fun _ => E.contMDiff.mdifferentiableAt (by simp))
    (fun e b hb => congrArg D.j₀ (E.toFun_of_notMem _ (hoff e b hb))) (fun w w' h => ?_), F₁, hp,
    hr, fun t m h ht => ?_, h₅.trans h₁, h₆.trans h₂, h₇.trans h₃, h₈.trans h₄⟩
  · have h : ∀ t, s (t, P.graph.copy e) = P.graph.copy e := fun t =>
      Subtype.ext (E.slide_of_notMem _ _ (hcopy e))
    exact (congrArg p.1.1 (h _)).trans (congrArg p.1.1 (h 1)).symm
  · have hw : E.toFun w ∈ P.graph.supportᶜ := fun hw =>
      w'.2 (h ▸ F₀.toGraphEmbedding.mapsTo_support hw)
    exact (F₀.map_eq ⟨_, hw⟩ w' h).trans (hlow ⟨_, hw⟩ w (E.slide_toFun w))
  · have hw : c.map (t, m) ∈ P.graph.supportᶜ := fun hw =>
      h (F₀.toGraphEmbedding.mapsTo_support hw)
    exact (F₀.map_eq ⟨_, hw⟩ ⟨_, h⟩ rfl).trans ((hlow ⟨_, hw⟩ _ (E.slide_low t m ht)).trans (hp m))

/-- A map is bijective if its restrictions to two complementary parts are those of a bijection. -/
theorem bijective_of_comp {α β γ δ ε : Type*} {f : α → γ} {f' : β → γ} (hf : Function.Injective f)
    (hf' : Function.Injective f') (h : IsCompl (range f) (range f')) {k : γ → δ} {t : β → ε}
    {g : α → δ} {g' : ε → δ} (ht : Function.Bijective t) (hg : Function.Bijective (Sum.elim g g'))
    (h₀ : k ∘ f = g) (h₁ : k ∘ f' = g' ∘ t) : Function.Bijective k := by
  rw [← Function.Bijective.of_comp_iff k (bijective_of_isCompl_range hf hf' h), Sum.comp_elim, h₀,
    h₁]
  exact Sum.elim_comp_map.subst (hg.comp (Function.bijective_id.sumMap ht))

/-- **A composite along a surface** is glued from the disjoint union of the first part and the
second part, read backwards, and an elbow. -/
theorem exists_joined_glued (hL : IsEmpty L.M) (hN : IsEmpty N.M) (hP : P.graph.IsUpright)
    (hR : R.graph.IsUpright) (hQ : Q.graph.IsUpright) (D : P.Composite R Q)
    {P' : ColouredFilling S φ (reverseManifold M)} (T : Turned R P') :
    ∃ J Q', Nonempty (ColouredFilling.Joined (capUnion M) (P.filling hL hP) P' J) ∧
      Nonempty (ColouredFilling.Glued (cap M.cylinderCobordism) J Q') ∧
        Q'.toColouredXGraph = Q.toColouredXGraph := by
  have hP' := P'.isFilling.2
  have hM : IsEmpty (cap M.cylinderCobordism).xBase₁.M :=
    inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)
  obtain ⟨T', c, E, p, r, q, F, F', hp, hr, hq, h₁, h₂, h₃, h₄⟩ :=
    exists_pushed D hP.support_subset hR.support_subset
  obtain ⟨p', E', h₅, h₆⟩ := T.exists_embedding r
  have hp' : P'.Extends p' := fun m =>
    (E'.map_eq (GGraph.surfaceIncl₁ hP'.support_subset (P'.target.toDiffeomorph m))
      (GGraph.surfaceIncl₀ hR.support_subset (R.source.toDiffeomorph m))
      (T.apply_target m).symm).symm.trans (hr m)
  -- the disjoint union, without colours
  let U := sumCobordismUnion P.bare P'.toXGraph.bare
  let P₂ : Bool → ColouredMappedGraph S φ := fun b => cond b (P.withMap p) (P'.withMap p')
  let j : ∀ b, (P₂ b).space.W → (sumCobordism P.bare P'.toXGraph.bare).W := fun b => match b with
    | true => Sum.inl
    | false => Sum.inr
  obtain ⟨Γ, hΓ, a, ha₁, ha₂, g, hg, u₀, F₀, F₁, ha, hc, a', ha', ha''⟩ :=
    ColouredMappedGraph.exists_embedding P₂ (fun b => by cases b; exacts [hP', hP]) j
    (fun b => by
      cases b
      exacts [U.isLocalDiffeomorph_j.contMDiff, U.isLocalDiffeomorph_i.contMDiff])
    (fun b => by cases b; exacts [U.isPreserving_j, U.isPreserving_i])
    (fun b => by cases b; exacts [IsClosedEmbedding.inr, IsClosedEmbedding.inl])
    range_inl_union_range_inr (fun b b' h => by
      have hc := isCompl_range_inl_range_inr (α := P.space.W) (β := P'.space.W)
      cases b <;> cases b'
      exacts [absurd rfl h, hc.disjoint.symm.mono_left (image_subset_range _ _),
        hc.disjoint.mono_left (image_subset_range _ _), absurd rfl h])
    (fun p q h => (Sum.inl_ne_inr h).elim)
    (fun p hp => (ColouredXGraph.boundaryPoints_subset_of_disjointUnion U hp).elim
      (fun h => mem_iUnion.2 ⟨true, h⟩) fun h => mem_iUnion.2 ⟨false, h⟩)
  obtain rfl : a' = ∅ := eq_empty_of_forall_notMem fun q hq =>
    disjoint_left.1 (ha₁ q (ha'' ▸ .inr hq)).2.1 mem_connectedComponent (by
      rw [← (sumCobordism P.bare P'.toXGraph.bare).range_union]
      rcases ha' hq with ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, rfl⟩ |
        ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, rfl⟩
      exacts [.inl ⟨.inl m, rfl⟩, .inr ⟨.inl m, rfl⟩, .inl ⟨.inr m, rfl⟩, .inr ⟨.inr m, rfl⟩])
  replace ha'' : a = Sum.inl '' P.points ∪ Sum.inr '' P'.points := ha''.trans (union_empty _)
  -- the surface that it fills
  let d : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  let U₀ : (M.map d rfl).DisjointUnion ((reverseManifold M).map d rfl)
      ((cap M.cylinderCobordism).xBase₀.map d rfl) :=
    { capUnion M with charMap_i := fun _ => rfl, charMap_j := fun _ => rfl }
  obtain ⟨e, hi, hj⟩ :=
    exists_xHomeomorph_of_unions U₀ U.base₁ (P.filling hL hP).seam.symm P'.seam.symm
  -- the gluing
  obtain ⟨G, hGi, hGj, hG'⟩ := exists_elbowGluing hL hN D.toManifoldGluing E T e.symm
    (fun m => (congrArg e.toDiffeomorph.symm (hi m)).symm.trans
      (e.toDiffeomorph.symm_apply_apply _))
    (fun m => (congrArg e.toDiffeomorph.symm (hj m)).symm.trans
      (e.toDiffeomorph.symm_apply_apply _))
  have congr {A B : ColouredMappedGraph S φ} {i : A.space.W → B.space.W} (F : A.Embedding B i)
      (i' : A.space.W → B.space.W) (h : ∀ w, i' w = i w) :
      ∃ E : A.Embedding B i', E.arc = F.arc ∧ E.coupon = F.coupon := by
    obtain rfl := funext h
    exact ⟨F, rfl, rfl⟩
  obtain ⟨E₀, h₇, h₈⟩ := congr F (fun w => G.j₀ (.inl w)) hGi
  obtain ⟨E₁, h₉, h₁₀⟩ := congr (E'.comp F') (fun w => G.j₀ (.inr w)) hGj
  let J₀ : MappedGraph X x := .ofMap Γ a ha₁ ha₂ g hg
  obtain ⟨K⟩ := MappedGraph.Embedding.nonempty_of_isCompl (J := J₀)
    (Q := (Q.withMap q).toMappedGraph) F₀.toGraphEmbedding F₁.toGraphEmbedding ha hc
    range_inl_union_range_inr G.isClosedEmbedding₀ G.contMDiff₀ G.isPreserving₀ E₀.toGraphEmbedding
    E₁.toGraphEmbedding
  obtain ⟨u, K', hK⟩ := J₀.exists_colouring_of_embedding (Q.withMap q) G.j₀ K
  let J : ColouredMappedGraph S φ := { J₀ with colouring := u }
  obtain ⟨I₀, hI₀⟩ := ColouredMappedGraph.Embedding.exists_factor (P := P.withMap p) (R := J)
    (j := Sum.inl) F₀.toGraphEmbedding K' E₀
  obtain ⟨I₁, hI₁⟩ := ColouredMappedGraph.Embedding.exists_factor (P := P'.withMap p') (R := J)
    (j := Sum.inr) F₁.toGraphEmbedding K' E₁
  have hJ : J.IsFilling := ⟨@instIsEmptySum _ _ (P.filling hL hP).isFilling.1 P'.isFilling.1, hΓ⟩
  have he : ∀ n, J.map ⟨J.space.incl₁ (e.toDiffeomorph n), GGraph.incl₁_mem hJ.2.support_subset _⟩ =
      (cap M.cylinderCobordism).xBase₀.charMap n := by
    rintro (n | n)
    · exact (I₀.map_eq (GGraph.surfaceIncl₁ hP.support_subset (P.target.toDiffeomorph n)) _
        (congrArg J.space.incl₁ (hi n))).trans (hp n)
    · exact (I₁.map_eq (GGraph.surfaceIncl₁ hP'.support_subset (P'.target.toDiffeomorph n)) _
        (congrArg J.space.incl₁ (hj n))).trans (hp' n)
  let J' : ColouredFilling S φ (cap M.cylinderCobordism).xBase₀ :=
    { toColouredXGraph := J.toColouredXGraph
      isFilling := hJ
      target :=
        { toDiffeomorph := e.toDiffeomorph
          isPreserving := e.isPreserving
          image_basepoints := e.image_basepoints
          charClass_comp := congrArg BasedMap.HomotopyClass.mk
            (Subtype.ext (ContinuousMap.ext he)) } }
  have hQ₁ : IsEmpty Q.space.base₁.M := Q.target.toDiffeomorph.symm.toEquiv.isEmpty (β := N.M)
  let Q' : ColouredFilling S φ (cap M.cylinderCobordism).xBase₁ :=
    { toColouredXGraph := Q.toColouredXGraph
      isFilling := (Q.filling hL hQ).isFilling
      target :=
        { toDiffeomorph :=
            { toEquiv := @Equiv.equivOfIsEmpty _ Q.space.base₁.M hM hQ₁
              contMDiff_toFun := fun m => hM.elim m
              contMDiff_invFun := fun m => hQ₁.elim m }
          isPreserving := fun m => hM.elim m
          image_basepoints := Set.ext fun m => hQ₁.elim m
          charClass_comp := @eq_of_isEmpty _ _ _ _ _ hM _ _ _ } }
  obtain ⟨b, hb, hb'⟩ := D.points_eq
  have hpoints (i : P.space.W ⊕ P'.space.W → Q.space.W) (h : ∀ w, i (.inl w) = D.j₀ (E.toFun w))
      (h' : ∀ w, i (.inr w) = D.j₁ (T.toDiffeomorph w)) :
      D.j₀ '' P.points ∪ D.j₁ '' R.points = i '' a := by
    rw [ha'', image_union, image_image, image_image, image_congr' h, image_congr' h']
    exact congrArg₂ (· ∪ ·) ((congrArg (image D.j₀)
      (ColouredSurface.EndIso.image_points E).symm).trans (image_image _ _ _))
      ((congrArg (image D.j₁) T.points_eq).trans (image_image _ _ _))
  have : IsEmpty (ColouredSurface.ofXManifold S φ M).marks := ⟨fun a => a.2.elim⟩
  have hK₀ := (F₀.toGraphEmbedding.comp K'.toGraphEmbedding).eq E₀.toGraphEmbedding
  have hK₁ := (F₁.toGraphEmbedding.comp K'.toGraphEmbedding).eq E₁.toGraphEmbedding
  refine ⟨J', Q', ⟨{
    union := U
    target_i := hi
    target_j := hj
    map₀ := p
    extends₀ := hp
    map₁ := p'
    extends₁ := hp'
    map := J.rep
    embedding₀ := I₀
    embedding₁ := I₁
    isCompl_arc := by rw [hI₀, hI₁]; exact ha
    isCompl_coupon := by rw [hI₀, hI₁]; exact hc
    points_eq := ha'' }⟩, ⟨{
    gluing := G
    target_eq := fun m => hM.elim m
    map₀ := J.rep
    extends₀ := he
    map := q
    map_eq := by
      rintro ⟨t, m⟩ h
      exact (congrArg q.1.1 (Subtype.ext (hG' t m))).trans (hq _ m (hG' t m ▸ h)
        ((halfLineCoord_mk_of_nonneg (sub_nonneg.2 t.2.2)).trans_le (sub_le_self _ t.2.1)))
    embedding := K'
    bijective_arc := bijective_of_comp F₀.injective_arc F₁.injective_arc ha T.bijective_arc
      D.bijective_arc
      ((congrArg (·.arc) hK₀).trans (h₇.trans h₁))
      ((congrArg (·.arc) hK₁).trans (h₉.trans (congrArg₂ (· ∘ ·) h₃ h₅ :)))
    bijective_coupon := bijective_of_comp F₀.injective_coupon F₁.injective_coupon hc
      T.bijective_coupon (D.bijective_coupon.comp (Equiv.emptySum _ _).symm.bijective)
      ((congrArg (·.coupon) hK₀).trans (h₈.trans h₂))
      ((congrArg (·.coupon) hK₁).trans (h₁₀.trans (congrArg₂ (· ∘ ·) h₄ h₆ :)))
    points_eq := ⟨b, fun w hw => by
      obtain ⟨m, hm, rfl⟩ := hb hw
      refine ⟨_, ⟨.inr (P'.target.toDiffeomorph m),
        .inr ⟨_, P'.target.image_basepoints.subset ⟨m, hm, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      exact (hGj _).trans ((congrArg D.j₁ (T.apply_target m)).trans ((D.glue _).trans
        (congrArg (fun m => D.j₁ (R.source.toFun m))
          (P.target.toDiffeomorph.symm_apply_apply m))).symm),
      hb'.trans (congrArg (· ∪ b) (hpoints G.j₀ hGi hGj))⟩ }⟩, rfl⟩

end ComplementaryLemmas.SurgeryQuotient

end
