/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Data
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Restrict
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingUnion

/-!
# Exteriors of disjoint unions of fillings

The thickened graph of a disjoint union of fillings is the union of those of the two pieces.  So
the disjoint union of exteriors of two fillings is an exterior of their disjoint union, and an
exterior of a disjoint union of closed fillings is the disjoint union of the parts over the two
pieces, which are exteriors of these.

## Main definitions

* `FurtherProofs.HQFTComparison.ExteriorData.union`: exteriors of disjoint unions.
* `FurtherProofs.HQFTComparison.unionHomotopy`, `FurtherProofs.HQFTComparison.pieceHomotopy`:
  their homotopies.

## Main results

* `FurtherProofs.HQFTComparison.ExteriorData.exists_split`: exteriors of closed pieces.
-/

open Set Topology Function CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
  FieldTheoryResults.HQFTUnique HQFTExterior
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

section Glue

variable {Y Y₁ Y₂ Z : Type*} [TopologicalSpace Y] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  [TopologicalSpace Z] {a : Y₁ → Y} {b : Y₂ → Y}

/-- A space with two open embeddings of complementary images is their sum. -/
def sumHomeomorph (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hc : IsCompl (range a) (range b)) : Y₁ ⊕ Y₂ ≃ₜ Y :=
  (Equiv.ofBijective (Sum.elim a b) ⟨ha.injective.sumElim hb.injective
      fun p q h => disjoint_left.1 hc.disjoint (mem_range_self p) ⟨q, h.symm⟩,
    range_eq_univ.1 ((Sum.elim_range a b).trans (codisjoint_iff.1 hc.codisjoint))⟩
    ).toHomeomorphOfContinuousOpen (ha.continuous.sumElim hb.continuous)
    (ha.isOpenMap.sumElim hb.isOpenMap)

/-- The sum maps a point of the first piece by the first embedding. -/
theorem sumHomeomorph_symm_left (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hc : IsCompl (range a) (range b)) (p : Y₁) :
    (sumHomeomorph ha hb hc).symm (a p) = Sum.inl p :=
  (sumHomeomorph ha hb hc).symm_apply_apply (Sum.inl p)

/-- The sum maps a point of the second piece by the second embedding. -/
theorem sumHomeomorph_symm_right (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hc : IsCompl (range a) (range b)) (q : Y₂) :
    (sumHomeomorph ha hb hc).symm (b q) = Sum.inr q :=
  (sumHomeomorph ha hb hc).symm_apply_apply (Sum.inr q)

/-- The map on a space of two pieces that is given on each. -/
def glueMap (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) (hc : IsCompl (range a) (range b))
    (f : C(Y₁, Z)) (g : C(Y₂, Z)) : C(Y, Z) :=
  ⟨Sum.elim f g ∘ (sumHomeomorph ha hb hc).symm,
    (f.continuous.sumElim g.continuous).comp (sumHomeomorph ha hb hc).symm.continuous⟩

/-- The glued map on the first piece. -/
theorem glueMap_left (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hc : IsCompl (range a) (range b)) (f : C(Y₁, Z)) (g : C(Y₂, Z)) (p : Y₁) :
    glueMap ha hb hc f g (a p) = f p :=
  congrArg (Sum.elim f g) (sumHomeomorph_symm_left ha hb hc p)

/-- The glued map on the second piece. -/
theorem glueMap_right (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hc : IsCompl (range a) (range b)) (f : C(Y₁, Z)) (g : C(Y₂, Z)) (q : Y₂) :
    glueMap ha hb hc f g (b q) = g q :=
  congrArg (Sum.elim f g) (sumHomeomorph_symm_right ha hb hc q)

omit [TopologicalSpace Y] [TopologicalSpace Y₁] [TopologicalSpace Y₂] in
/-- A subset of a space of two pieces is the union of its parts in them. -/
theorem eq_union_image (hc : IsCompl (range a) (range b)) (s : Set Y) :
    s = a '' (a ⁻¹' s) ∪ b '' (b ⁻¹' s) := by
  rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
    show range a ∪ range b = univ from codisjoint_iff.1 hc.codisjoint, inter_univ]

omit [TopologicalSpace Y] [TopologicalSpace Y₁] [TopologicalSpace Y₂] in
/-- The part in the first piece of a union of parts of the two pieces. -/
theorem preimage_union_image_left (ha : Injective a) (hc : IsCompl (range a) (range b))
    (s : Set Y₁) (t : Set Y₂) : a ⁻¹' (a '' s ∪ b '' t) = s := by
  ext p
  refine ⟨?_, fun h => Or.inl ⟨p, h, rfl⟩⟩
  rintro (⟨p', h, e⟩ | ⟨q, -, e⟩)
  exacts [ha e ▸ h, (disjoint_left.1 hc.disjoint (mem_range_self p) ⟨q, e⟩).elim]

omit [TopologicalSpace Y] [TopologicalSpace Y₁] [TopologicalSpace Y₂] in
/-- The part in the second piece of a union of parts of the two pieces. -/
theorem preimage_union_image_right (hb : Injective b) (hc : IsCompl (range a) (range b))
    (s : Set Y₁) (t : Set Y₂) : b ⁻¹' (a '' s ∪ b '' t) = t := by
  rw [union_comm]
  exact preimage_union_image_left hb hc.symm t s

/-- The homotopy relative to a set that is given on both pieces of a space. -/
def glueHomotopy {g g' : C(Y, Z)} {g₁ g₁' : C(Y₁, Z)} {g₂ g₂' : C(Y₂, Z)} {A : Set Y}
    {A₁ : Set Y₁} {A₂ : Set Y₂} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hc : IsCompl (range a) (range b)) (h₁ : ∀ p, g (a p) = g₁ p) (h₁' : ∀ p, g' (a p) = g₁' p)
    (h₂ : ∀ q, g (b q) = g₂ q) (h₂' : ∀ q, g' (b q) = g₂' q) (hA₁ : a ⁻¹' A ⊆ A₁)
    (hA₂ : b ⁻¹' A ⊆ A₂) (H : g₁.HomotopyRel g₁' A₁) (H' : g₂.HomotopyRel g₂' A₂) :
    g.HomotopyRel g' A :=
  let e := sumHomeomorph ha hb hc
  let K : unitInterval × Y → Z := fun p =>
    Sum.elim (fun r => H r) (fun r => H' r) (Homeomorph.prodSumDistrib (p.1, e.symm p.2))
  have key : ∀ (P : Y → Prop), (∀ p, P (a p)) → (∀ q, P (b q)) → ∀ y, P y := fun P h h' y => by
    rw [← e.apply_symm_apply y]
    rcases e.symm y with p | q
    exacts [h p, h' q]
  have hl : ∀ t p, K (t, a p) = H (t, p) := fun t p => by
    simp only [K, e, sumHomeomorph_symm_left]
    rfl
  have hr : ∀ t q, K (t, b q) = H' (t, q) := fun t q => by
    simp only [K, e, sumHomeomorph_symm_right]
    rfl
  { toFun := K
    continuous_toFun :=
      ((H.continuous.sumElim H'.continuous).comp Homeomorph.prodSumDistrib.continuous).comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
    map_zero_left := key _ (fun p => (hl 0 p).trans ((H.apply_zero p).trans (h₁ p).symm))
      fun q => (hr 0 q).trans ((H'.apply_zero q).trans (h₂ q).symm)
    map_one_left := key _ (fun p => (hl 1 p).trans ((H.apply_one p).trans (h₁' p).symm))
      fun q => (hr 1 q).trans ((H'.apply_one q).trans (h₂' q).symm)
    prop' := fun t => key _
      (fun p hp => (hl t p).trans ((H.prop t p (hA₁ hp)).trans (h₁ p).symm))
      fun q hq => (hr t q).trans ((H'.prop t q (hA₂ hq)).trans (h₂ q).symm) }

/-- An injective local diffeomorphism is an open embedding. -/
theorem isOpenEmbedding_of_isLocalDiffeomorph {n : ℕ} {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] {f : M → N}
    (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hi : Injective f) :
    IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.contMDiff.continuous hi hf.isOpenMap

end Glue

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Graph

variable {P P' Q : Filling S φ} {i : P.bare.W → Q.bare.W} {j : P'.bare.W → Q.bare.W}

/-- The arc of the image of a graph that is the image of an arc. -/
def arcImage (F : P.GraphImage Q i) (a : P.graph.Arc) : Q.graph.Arc :=
  ⟨F.index a.1, Fin.cast (F.size_eq a.1) a.2⟩

/-- Every arc at the image of a coupon is the image of an arc. -/
theorem exists_arcImage (F : P.GraphImage Q i) (a : Q.graph.Arc)
    (ha : a.1 ∈ range F.index) : ∃ a', arcImage F a' = a := by
  obtain ⟨c, l⟩ := a
  obtain ⟨c₀, rfl⟩ : c ∈ range F.index := ha
  exact ⟨⟨c₀, Fin.cast (F.size_eq c₀).symm l⟩, Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩

/-- The images of subsets of the boxes of a graph. -/
def boxPieces {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (s t : Set (ℝ × ℝ × ℝ)) : Set W.W :=
  (⋃ c, Γ.coupon c '' s) ∪ ⋃ a, Γ.arc a '' t

/-- The pieces of a union of two graphs are those of the two. -/
theorem boxPieces_eq_union (F : P.GraphImage Q i) (F' : P'.GraphImage Q j)
    (hc : IsCompl (range F.index) (range F'.index)) {s t : Set (ℝ × ℝ × ℝ)} (hs : s ⊆ box)
    (ht : t ⊆ box) :
    boxPieces Q.graph s t = i '' boxPieces P.graph s t ∪ j '' boxPieces P'.graph s t := by
  have hC : ∀ c, Q.graph.coupon (F.index c) '' s = i '' (P.graph.coupon c '' s) := fun c => by
    rw [image_image]
    exact image_congr fun p hp => F.coupon_eq c p (hs hp)
  have hC' : ∀ c, Q.graph.coupon (F'.index c) '' s = j '' (P'.graph.coupon c '' s) := fun c => by
    rw [image_image]
    exact image_congr fun p hp => F'.coupon_eq c p (hs hp)
  have hA : ∀ a, Q.graph.arc (arcImage F a) '' t = i '' (P.graph.arc a '' t) := fun a => by
    rw [image_image]
    exact image_congr fun p hp => F.arc_eq a p (ht hp)
  have hA' : ∀ a, Q.graph.arc (arcImage F' a) '' t = j '' (P'.graph.arc a '' t) := fun a => by
    rw [image_image]
    exact image_congr fun p hp => F'.arc_eq a p (ht hp)
  have hor : ∀ c, c ∈ range F.index ∪ range F'.index := fun c =>
    (codisjoint_iff.1 hc.codisjoint).ge (mem_univ c)
  simp only [boxPieces, image_union, image_iUnion, ← hC, ← hC', ← hA, ← hA']
  refine Subset.antisymm (union_subset (iUnion_subset fun c => ?_) (iUnion_subset fun a => ?_))
    (union_subset (union_subset ?_ ?_) (union_subset ?_ ?_))
  · rcases hor c with ⟨c', rfl⟩ | ⟨c', rfl⟩
    · exact fun p hp => Or.inl (Or.inl (mem_iUnion.2 ⟨c', hp⟩))
    · exact fun p hp => Or.inr (Or.inl (mem_iUnion.2 ⟨c', hp⟩))
  · rcases hor a.1 with h | h
    · obtain ⟨a', rfl⟩ := exists_arcImage F a h
      exact fun p hp => Or.inl (Or.inr (mem_iUnion.2 ⟨a', hp⟩))
    · obtain ⟨a', rfl⟩ := exists_arcImage F' a h
      exact fun p hp => Or.inr (Or.inr (mem_iUnion.2 ⟨a', hp⟩))
  · exact iUnion_subset fun c p hp => Or.inl (mem_iUnion.2 ⟨_, hp⟩)
  · exact iUnion_subset fun a p hp => Or.inr (mem_iUnion.2 ⟨_, hp⟩)
  · exact iUnion_subset fun c p hp => Or.inl (mem_iUnion.2 ⟨_, hp⟩)
  · exact iUnion_subset fun a p hp => Or.inr (mem_iUnion.2 ⟨_, hp⟩)

/-- The thickened graph of a union of two graphs. -/
theorem graphBody_eq_union (F : P.GraphImage Q i) (F' : P'.GraphImage Q j)
    (hc : IsCompl (range F.index) (range F'.index)) :
    graphBody Q.graph = i '' graphBody P.graph ∪ j '' graphBody P'.graph :=
  boxPieces_eq_union F F' hc subset_rfl subset_rfl

/-- A union of two graphs. -/
theorem support_eq_union (F : P.GraphImage Q i) (F' : P'.GraphImage Q j)
    (hc : IsCompl (range F.index) (range F'.index)) :
    Q.graph.support = i '' P.graph.support ∪ j '' P'.graph.support :=
  boxPieces_eq_union F F' hc
    (prod_mono subset_rfl (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num))))
    (prod_mono (singleton_subset_iff.2 (by norm_num))
      (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num))))

end Graph

section Lift

variable {P Q : Filling S φ} {Y Y₁ : Type} [TopologicalSpace Y] [TopologicalSpace Y₁]

/-- A map between two spaces over the manifolds of two fillings, on the points off the graphs. -/
def liftFree (a : C(Y₁, Y)) (f₁ : C(Y₁, P.bare.W)) (f : C(Y, Q.bare.W))
    (h : a ⁻¹' supportFree Q f = supportFree P f₁) : C(supportFree P f₁, supportFree Q f) :=
  ⟨fun y => ⟨a y.1, h.ge y.2⟩, (a.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The lift of an open embedding is one. -/
theorem isOpenEmbedding_liftFree {a : C(Y₁, Y)} {f₁ : C(Y₁, P.bare.W)} {f : C(Y, Q.bare.W)}
    (ha : IsOpenEmbedding a) (h : a ⁻¹' supportFree Q f = supportFree P f₁) :
    IsOpenEmbedding (liftFree a f₁ f h) ∧
      range (liftFree a f₁ f h) = Subtype.val ⁻¹' range a := by
  have hr : range (liftFree a f₁ f h) = Subtype.val ⁻¹' range a := by
    ext y
    refine ⟨?_, fun ⟨p, hp⟩ => ⟨⟨p, h.le (show a p ∈ supportFree Q f from hp ▸ y.2)⟩,
      Subtype.ext hp⟩⟩
    rintro ⟨p, rfl⟩
    exact ⟨p.1, rfl⟩
  exact ⟨⟨(ha.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ fun y => h.ge y.2,
    hr ▸ ha.isOpen_range.preimage continuous_subtype_val⟩, hr⟩

/-- The map of a filling after a lift is that of the piece. -/
theorem pulledMap_liftFree {i : P.bare.W → Q.bare.W} (F : P.GraphImage Q i) {a : C(Y₁, Y)}
    {f₁ : C(Y₁, P.bare.W)} {f : C(Y, Q.bare.W)} (hf : ∀ p, f (a p) = i (f₁ p))
    (h : a ⁻¹' supportFree Q f = supportFree P f₁) :
    (pulledMap Q f).comp (liftFree a f₁ f h) = pulledMap P f₁ :=
  ContinuousMap.ext fun p => by
    have hq : i (f₁ p.1) ∈ Q.graph.supportᶜ := hf p.1 ▸ h.ge p.2
    exact (congrArg Q.map (Subtype.ext (hf p.1) :
      (⟨f (a p.1), h.ge p.2⟩ : ↥Q.graph.supportᶜ) = ⟨i (f₁ p.1), hq⟩)).trans
        (F.map_eq _ p.2 hq)

end Lift

section Union

variable {E E' E'' : XCobordism.{0} X x 2} (U : E.DisjointUnion E' E'')

/-- The incoming end of a disjoint union is made of those of the pieces. -/
theorem range_incl₀_union :
    range E''.incl₀ = U.i '' range E.incl₀ ∪ U.j '' range E'.incl₀ := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨m, rfl⟩
    rcases (codisjoint_iff.1 U.base₀.isCompl_range.codisjoint).ge (mem_univ m) with
      ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [Or.inl ⟨_, mem_range_self a, U.incl₀_i a⟩, Or.inr ⟨_, mem_range_self a, U.incl₀_j a⟩]
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (U.incl₀_i a).symm⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (U.incl₀_j a).symm⟩

/-- The outgoing end of a disjoint union is made of those of the pieces. -/
theorem range_incl₁_union :
    range E''.incl₁ = U.i '' range E.incl₁ ∪ U.j '' range E'.incl₁ := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨m, rfl⟩
    rcases (codisjoint_iff.1 U.base₁.isCompl_range.codisjoint).ge (mem_univ m) with
      ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [Or.inl ⟨_, mem_range_self a, U.incl₁_i a⟩, Or.inr ⟨_, mem_range_self a, U.incl₁_j a⟩]
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (U.incl₁_i a).symm⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (U.incl₁_j a).symm⟩

end Union

section Homotopy

variable {P P' Q : Filling S φ} {E E' E'' : XCobordism.{0} X x 2}
  {D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare} (U : E.DisjointUnion E' E'')
  {f₁ : C(E.W, P.bare.W)} {f₂ : C(E'.W, P'.bare.W)} {f : C(E''.W, Q.bare.W)}

/-- The points off the graph over a piece of a disjoint union of fillings. -/
theorem preimage_supportFree {Y Y₁ : Type} [TopologicalSpace Y] [TopologicalSpace Y₁]
    {P Q : Filling S φ} {i : P.bare.W → Q.bare.W} {a : Y₁ → Y} {f₁ : C(Y₁, P.bare.W)}
    {f : C(Y, Q.bare.W)} (hf : ∀ w, f (a w) = i (f₁ w))
    (hs : i ⁻¹' Q.graph.support = P.graph.support) :
    a ⁻¹' supportFree Q f = supportFree P f₁ := by
  ext w
  show f (a w) ∈ Q.graph.supportᶜ ↔ f₁ w ∈ P.graph.supportᶜ
  rw [hf, ← hs]
  rfl

/-- **The homotopy of a disjoint union**: on each piece it is that of the piece. -/
def unionHomotopy (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j)
    (hc : IsCompl (range F.index) (range F'.index)) (hfi : ∀ w, f (U.i w) = D₀.i (f₁ w))
    (hfj : ∀ w, f (U.j w) = D₀.j (f₂ w))
    (H : (E.charMap.restrict (supportFree P f₁)).HomotopyRel (pulledMap P f₁)
      (Subtype.val ⁻¹' range E.incl₁))
    (H' : (E'.charMap.restrict (supportFree P' f₂)).HomotopyRel (pulledMap P' f₂)
      (Subtype.val ⁻¹' range E'.incl₁)) :
    (E''.charMap.restrict (supportFree Q f)).HomotopyRel (pulledMap Q f)
      (Subtype.val ⁻¹' range E''.incl₁) :=
  have ha := isOpenEmbedding_of_isLocalDiffeomorph U.isLocalDiffeomorph_i U.injective_i
  have hb := isOpenEmbedding_of_isLocalDiffeomorph U.isLocalDiffeomorph_j U.injective_j
  have hsi : (⟨U.i, ha.continuous⟩ : C(E.W, E''.W)) ⁻¹' supportFree Q f = supportFree P f₁ :=
    preimage_supportFree hfi (by
      rw [support_eq_union F F' hc, preimage_union_image_left D₀.injective_i D₀.isCompl_range])
  have hsj : (⟨U.j, hb.continuous⟩ : C(E'.W, E''.W)) ⁻¹' supportFree Q f = supportFree P' f₂ :=
    preimage_supportFree hfj (by
      rw [support_eq_union F F' hc, preimage_union_image_right D₀.injective_j D₀.isCompl_range])
  glueHomotopy (a := liftFree _ f₁ f hsi) (b := liftFree _ f₂ f hsj)
    (g₁ := E.charMap.restrict (supportFree P f₁)) (g₂ := E'.charMap.restrict (supportFree P' f₂))
    (isOpenEmbedding_liftFree ha hsi).1 (isOpenEmbedding_liftFree hb hsj).1
    (by
      rw [(isOpenEmbedding_liftFree ha hsi).2, (isOpenEmbedding_liftFree hb hsj).2]
      exact U.isCompl_range.map (⟨⟨⟨preimage Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
        preimage_univ, preimage_empty⟩ : BoundedLatticeHom (Set E''.W) _))
    (fun p => U.charMap_i p.1) (fun p => congrArg (· p) (pulledMap_liftFree F hfi hsi))
    (fun p => U.charMap_j p.1) (fun p => congrArg (· p) (pulledMap_liftFree F' hfj hsj))
    (fun p hp => by
      rw [mem_preimage, ← preimage_union_image_left U.injective_i U.isCompl_range
        (range E.incl₁) (range E'.incl₁), ← range_incl₁_union U]
      exact hp)
    (fun p hp => by
      rw [mem_preimage, ← preimage_union_image_right U.injective_j U.isCompl_range
        (range E.incl₁) (range E'.incl₁), ← range_incl₁_union U]
      exact hp) H H'

/-- The homotopy of a disjoint union on the first piece. -/
theorem unionHomotopy_apply_i (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j)
    (hc : IsCompl (range F.index) (range F'.index)) (hfi : ∀ w, f (U.i w) = D₀.i (f₁ w))
    (hfj : ∀ w, f (U.j w) = D₀.j (f₂ w))
    (H : (E.charMap.restrict (supportFree P f₁)).HomotopyRel (pulledMap P f₁)
      (Subtype.val ⁻¹' range E.incl₁))
    (H' : (E'.charMap.restrict (supportFree P' f₂)).HomotopyRel (pulledMap P' f₂)
      (Subtype.val ⁻¹' range E'.incl₁))
    (t : unitInterval) (p : supportFree P f₁) (h : U.i p.1 ∈ supportFree Q f) :
    unionHomotopy U F F' hc hfi hfj H H' (t, ⟨U.i p.1, h⟩) = H (t, p) := by
  have ha := isOpenEmbedding_of_isLocalDiffeomorph U.isLocalDiffeomorph_i U.injective_i
  have hb := isOpenEmbedding_of_isLocalDiffeomorph U.isLocalDiffeomorph_j U.injective_j
  exact congrArg (fun r => Sum.elim (fun r => H r) (fun r => H' r)
    (Homeomorph.prodSumDistrib (t, r))) (sumHomeomorph_symm_left _ _ _ p)

/-- The homotopy of a disjoint union on the second piece. -/
theorem unionHomotopy_apply_j (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j)
    (hc : IsCompl (range F.index) (range F'.index)) (hfi : ∀ w, f (U.i w) = D₀.i (f₁ w))
    (hfj : ∀ w, f (U.j w) = D₀.j (f₂ w))
    (H : (E.charMap.restrict (supportFree P f₁)).HomotopyRel (pulledMap P f₁)
      (Subtype.val ⁻¹' range E.incl₁))
    (H' : (E'.charMap.restrict (supportFree P' f₂)).HomotopyRel (pulledMap P' f₂)
      (Subtype.val ⁻¹' range E'.incl₁))
    (t : unitInterval) (p : supportFree P' f₂) (h : U.j p.1 ∈ supportFree Q f) :
    unionHomotopy U F F' hc hfi hfj H H' (t, ⟨U.j p.1, h⟩) = H' (t, p) :=
  congrArg (fun r => Sum.elim (fun r => H r) (fun r => H' r)
    (Homeomorph.prodSumDistrib (t, r))) (sumHomeomorph_symm_right _ _ _ p)

omit U in
/-- **The homotopy of a piece**: the restriction of that of the whole. -/
def pieceHomotopy {E E'' : XCobordism.{0} X x 2} {P Q : Filling S φ} {i : P.bare.W → Q.bare.W}
    (F : P.GraphImage Q i) {a : C(E.W, E''.W)} {f₁ : C(E.W, P.bare.W)} {f : C(E''.W, Q.bare.W)}
    (hcm : ∀ w, E''.charMap (a w) = E.charMap w) (hf : ∀ w, f (a w) = i (f₁ w))
    (hs : i ⁻¹' Q.graph.support = P.graph.support)
    (h₁ : a ⁻¹' range E''.incl₁ = range E.incl₁)
    (H : (E''.charMap.restrict (supportFree Q f)).HomotopyRel (pulledMap Q f)
      (Subtype.val ⁻¹' range E''.incl₁)) :
    (E.charMap.restrict (supportFree P f₁)).HomotopyRel (pulledMap P f₁)
      (Subtype.val ⁻¹' range E.incl₁) where
  toFun p := H (p.1, liftFree a f₁ f (preimage_supportFree hf hs) p.2)
  continuous_toFun := H.continuous.comp (continuous_fst.prodMk
    ((liftFree a f₁ f (preimage_supportFree hf hs)).continuous.comp continuous_snd))
  map_zero_left p := (H.apply_zero _).trans (hcm p.1)
  map_one_left p := (H.apply_one _).trans
    (congrArg (· p) (pulledMap_liftFree F hf (preimage_supportFree hf hs)))
  prop' t p hp := (H.prop t (liftFree a f₁ f (preimage_supportFree hf hs) p)
    (h₁.ge hp)).trans (hcm p.1)

end Homotopy

/-- Where a map of exteriors is smooth and orientation preserving on a piece, it is so on the
whole. -/
theorem orientation_eq_image {P Q : Filling S φ} {E E'' : XCobordism.{0} X x 2}
    {a : E.W → E''.W} (hal : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a)
    (hai : Injective a) (hap : E.orientation.IsPreserving E''.orientation a)
    {i : P.bare.W → Q.bare.W} (hil : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i)
    (hip : P.bare.orientation.IsPreserving Q.bare.orientation i)
    {f₁ : C(E.W, P.bare.W)} {f : C(E''.W, Q.bare.W)} (hf : ∀ w, f (a w) = i (f₁ w)) {w : E.W}
    (h : ∃ w' ∈ connectedComponent w, (𝓡∂ (2 + 1)).IsInteriorPoint w' ∧
      (∀ᶠ y in 𝓝 w', ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f₁ y) ∧
      E.orientation.toOrientation.PreservesAt P.bare.orientation.toOrientation f₁ w') :
    ∃ w' ∈ connectedComponent (a w), (𝓡∂ (2 + 1)).IsInteriorPoint w' ∧
      (∀ᶠ y in 𝓝 w', ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f y) ∧
      E''.orientation.toOrientation.PreservesAt Q.bare.orientation.toOrientation f w' := by
  obtain ⟨w', hw', hint, hsm, hor⟩ := h
  have hfa : (⇑f ∘ a) = i ∘ f₁ := funext hf
  have hsm' : ∀ y, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f₁ y →
      ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (a y) := fun y hy =>
    (hal y).contMDiffAt_comp_iff.1 (hfa ▸ (hil _).contMDiffAt.comp y hy)
  refine ⟨a w', (hal.contMDiff.continuous.image_connectedComponent_subset w)
    (mem_image_of_mem a hw'), mapsTo_interior hal.contMDiff hap hint, ?_, ?_⟩
  · rw [← (isOpenEmbedding_of_isLocalDiffeomorph hal hai).map_nhds_eq]
    exact hsm.mono fun y hy => hsm' y hy
  · refine Manifold.Orientation.PreservesAt.of_comp_right
      ((E.orientation.preservesAt_toOrientation_iff E''.orientation w').2 (hap w')) ?_
      ((hsm' w' hsm.self_of_nhds).mdifferentiableAt (by simp))
      ((hal w').mdifferentiableAt (by simp))
    rw [hfa]
    exact Manifold.Orientation.PreservesAt.comp
      ((P.bare.orientation.preservesAt_toOrientation_iff Q.bare.orientation _).2 (hip _)) hor
      ((hil _).mdifferentiableAt (by simp)) (hsm.self_of_nhds.mdifferentiableAt (by simp))

namespace ExteriorData

variable {P P' Q : Filling S φ}

/-- **The disjoint union of exteriors of two fillings is an exterior of their disjoint union.** -/
def union (D : ExteriorData P) (D' : ExteriorData P')
    (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
    (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
    (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j)
    (hi : ∀ m, D₁.i m = D₀.base₁.i m) (hj : ∀ m, D₁.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index))
    (E'' : XCobordism.{0} X x 2) (U : D.cob.DisjointUnion D'.cob E'')
    (e'' : E''.xBase₁.XHomeomorph Q.surface)
    (he : ∀ a, e''.toDiffeomorph (U.base₁.i a) = D₁.i (D.toSurface.toDiffeomorph a))
    (he' : ∀ a, e''.toDiffeomorph (U.base₁.j a) = D₁.j (D'.toSurface.toDiffeomorph a)) :
    ExteriorData Q :=
  have ha := isOpenEmbedding_of_isLocalDiffeomorph U.isLocalDiffeomorph_i U.injective_i
  have hb := isOpenEmbedding_of_isLocalDiffeomorph U.isLocalDiffeomorph_j U.injective_j
  let fi : C(D.cob.W, Q.bare.W) :=
    ⟨D₀.i ∘ D.place, D₀.isLocalDiffeomorph_i.contMDiff.continuous.comp D.place.continuous⟩
  let fj : C(D'.cob.W, Q.bare.W) :=
    ⟨D₀.j ∘ D'.place, D₀.isLocalDiffeomorph_j.contMDiff.continuous.comp D'.place.continuous⟩
  let f : C(E''.W, Q.bare.W) := glueMap ha hb U.isCompl_range fi fj
  have hfi : ∀ w, f (U.i w) = D₀.i (D.place w) :=
    glueMap_left ha hb U.isCompl_range fi fj
  have hfj : ∀ w, f (U.j w) = D₀.j (D'.place w) :=
    glueMap_right ha hb U.isCompl_range fi fj
  have himage : ∀ (s : Set D.cob.W) (t : Set D'.cob.W),
      f '' (U.i '' s ∪ U.j '' t) = D₀.i '' (D.place '' s) ∪ D₀.j '' (D'.place '' t) :=
    fun s t => by
      rw [image_union, image_image, image_image, image_image, image_image]
      simp only [hfi, hfj]
  { cob := E''
    toSurface := e''
    place := f
    isClosedEmbedding := f.continuous.isClosedEmbedding fun y z hyz => by
      obtain ⟨y, rfl⟩ := (sumHomeomorph ha hb U.isCompl_range).surjective y
      obtain ⟨z, rfl⟩ := (sumHomeomorph ha hb U.isCompl_range).surjective z
      rcases y with p | q <;> rcases z with p' | q'
      · rw [D.isClosedEmbedding.injective (D₀.injective_i
          ((hfi p).symm.trans (hyz.trans (hfi p'))))]
      · exact (disjoint_left.1 D₀.isCompl_range.disjoint (mem_range_self _)
          ⟨_, ((hfi p).symm.trans (hyz.trans (hfj q'))).symm⟩).elim
      · exact (disjoint_left.1 D₀.isCompl_range.disjoint (mem_range_self _)
          ⟨_, (hfj q).symm.trans (hyz.trans (hfi p'))⟩).elim
      · rw [D'.isClosedEmbedding.injective (D₀.injective_j
          ((hfj q).symm.trans (hyz.trans (hfj q'))))]
    range_eq := by
      have hpre : ∀ {A : Type} [TopologicalSpace A] {g : A → Q.bare.W}, IsOpenMap g →
          Continuous g → ∀ s, g ⁻¹' (interior s)ᶜ = (interior (g ⁻¹' s))ᶜ :=
        fun hg hg' s => congrArg compl (hg.preimage_interior_eq_interior_preimage hg' s)
      have hU : (univ : Set E''.W) = U.i '' univ ∪ U.j '' univ := by
        rw [image_univ, image_univ]
        exact (codisjoint_iff.1 U.isCompl_range.codisjoint).symm
      rw [← image_univ (f := ⇑f), hU, himage, image_univ, image_univ, D.range_eq, D'.range_eq,
        eq_union_image D₀.isCompl_range (interior (graphBody Q.graph))ᶜ,
        hpre D₀.isLocalDiffeomorph_i.isOpenMap D₀.isLocalDiffeomorph_i.contMDiff.continuous,
        hpre D₀.isLocalDiffeomorph_j.isOpenMap D₀.isLocalDiffeomorph_j.contMDiff.continuous,
        graphBody_eq_union F F' hc, preimage_union_image_left D₀.injective_i D₀.isCompl_range,
        preimage_union_image_right D₀.injective_j D₀.isCompl_range]
    apply_incl₁ := fun m => by
      rcases (codisjoint_iff.1 U.base₁.isCompl_range.codisjoint).ge (mem_univ m) with
        ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [he, hi]
        exact ((congrArg f (U.incl₁_i a)).symm.trans (hfi _)).trans
          ((congrArg D₀.i (D.apply_incl₁ a)).trans (D₀.incl₁_i _))
      · rw [he', hj]
        exact ((congrArg f (U.incl₁_j a)).symm.trans (hfj _)).trans
          ((congrArg D₀.j (D'.apply_incl₁ a)).trans (D₀.incl₁_j _))
    image_incl₀ := by
      rw [range_incl₀_union U, himage, D.image_incl₀, D'.image_incl₀,
        eq_union_image D₀.isCompl_range (frontier (graphBody Q.graph)),
        D₀.isLocalDiffeomorph_i.isOpenMap.preimage_frontier_eq_frontier_preimage
          D₀.isLocalDiffeomorph_i.contMDiff.continuous,
        D₀.isLocalDiffeomorph_j.isOpenMap.preimage_frontier_eq_frontier_preimage
          D₀.isLocalDiffeomorph_j.contMDiff.continuous,
        graphBody_eq_union F F' hc, preimage_union_image_left D₀.injective_i D₀.isCompl_range,
        preimage_union_image_right D₀.injective_j D₀.isCompl_range]
    orientation_eq := fun w => by
      obtain ⟨w, rfl⟩ := (sumHomeomorph ha hb U.isCompl_range).surjective w
      rcases w with w | w
      · exact orientation_eq_image U.isLocalDiffeomorph_i U.injective_i U.isPreserving_i
          D₀.isLocalDiffeomorph_i D₀.isPreserving_i hfi (D.orientation_eq w)
      · exact orientation_eq_image U.isLocalDiffeomorph_j U.injective_j U.isPreserving_j
          D₀.isLocalDiffeomorph_j D₀.isPreserving_j hfj (D'.orientation_eq w)
    charMap_homotopic := Nonempty.map2 (unionHomotopy U F F' hc hfi hfj) D.charMap_homotopic
      D'.charMap_homotopic }

/-- The map of the union on the first piece. -/
theorem union_place_i (D : ExteriorData P) (D' : ExteriorData P')
    (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
    (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
    (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j)
    (hi : ∀ m, D₁.i m = D₀.base₁.i m) (hj : ∀ m, D₁.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index))
    (E'' : XCobordism.{0} X x 2) (U : D.cob.DisjointUnion D'.cob E'')
    (e'' : E''.xBase₁.XHomeomorph Q.surface)
    (he : ∀ a, e''.toDiffeomorph (U.base₁.i a) = D₁.i (D.toSurface.toDiffeomorph a))
    (he' : ∀ a, e''.toDiffeomorph (U.base₁.j a) = D₁.j (D'.toSurface.toDiffeomorph a))
    (w : D.cob.W) :
    (D.union D' D₀ D₁ F F' hi hj hc E'' U e'' he he').place (U.i w) = D₀.i (D.place w) :=
  glueMap_left _ _ _ _ _ w

/-- The map of the union on the second piece. -/
theorem union_place_j (D : ExteriorData P) (D' : ExteriorData P')
    (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
    (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
    (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j)
    (hi : ∀ m, D₁.i m = D₀.base₁.i m) (hj : ∀ m, D₁.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index))
    (E'' : XCobordism.{0} X x 2) (U : D.cob.DisjointUnion D'.cob E'')
    (e'' : E''.xBase₁.XHomeomorph Q.surface)
    (he : ∀ a, e''.toDiffeomorph (U.base₁.i a) = D₁.i (D.toSurface.toDiffeomorph a))
    (he' : ∀ a, e''.toDiffeomorph (U.base₁.j a) = D₁.j (D'.toSurface.toDiffeomorph a))
    (w : D'.cob.W) :
    (D.union D' D₀ D₁ F F' hi hj hc E'' U e'' he he').place (U.j w) = D₀.j (D'.place w) :=
  glueMap_right _ _ _ _ _ w

/-- **The part of an exterior over a piece of a disjoint union of fillings with empty surfaces is
an exterior of the piece.** -/
def piece (D'' : ExteriorData Q) (E : XCobordism.{0} X x 2) (a : E.W → D''.cob.W)
    (hal : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a) (hai : Injective a)
    (hap : E.orientation.IsPreserving D''.cob.orientation a)
    (hcm : ∀ w, D''.cob.charMap (a w) = E.charMap w)
    (h₀ : a ⁻¹' range D''.cob.incl₀ = range E.incl₀)
    (h₁ : a ⁻¹' range D''.cob.incl₁ = range E.incl₁) (i : P.bare.W → Q.bare.W)
    (hil : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i) (hii : Injective i)
    (hip : P.bare.orientation.IsPreserving Q.bare.orientation i) (F : P.GraphImage Q i)
    (hra : range a = D''.place ⁻¹' range i) (hbody : i ⁻¹' graphBody Q.graph = graphBody P.graph)
    (hsupp : i ⁻¹' Q.graph.support = P.graph.support) (hE : IsEmpty E.base₁.M)
    (hP : IsEmpty P.surface.M) (f₁ : C(E.W, P.bare.W))
    (hf : ∀ w, D''.place (a w) = i (f₁ w)) : ExteriorData P where
  cob := E
  toSurface := emptyHomeo E.xBase₁ P.surface hE hP
  place := f₁
  isClosedEmbedding := f₁.continuous.isClosedEmbedding fun y z h =>
    hai (D''.isClosedEmbedding.injective ((hf y).trans ((congrArg i h).trans (hf z).symm)))
  range_eq := by
    rw [← hbody, ← hil.isOpenMap.preimage_interior_eq_interior_preimage hil.contMDiff.continuous,
      ← preimage_compl, ← D''.range_eq]
    ext p
    refine ⟨fun ⟨w, hw⟩ => ⟨a w, (hf w).trans (congrArg i hw)⟩, fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨w, rfl⟩ : y ∈ range a := hra.ge ⟨p, hy.symm⟩
    exact ⟨w, hii ((hf w).symm.trans hy)⟩
  apply_incl₁ := fun m => hE.elim m
  image_incl₀ := by
    rw [← hbody, ← hil.isOpenMap.preimage_frontier_eq_frontier_preimage hil.contMDiff.continuous,
      ← D''.image_incl₀]
    ext p
    refine ⟨fun ⟨w, hw, e⟩ => ⟨a w, h₀.ge hw, (hf w).trans (congrArg i e)⟩,
      fun ⟨y, hy, e⟩ => ?_⟩
    obtain ⟨w, rfl⟩ : y ∈ range a := hra.ge ⟨p, e.symm⟩
    exact ⟨w, h₀.le hy, hii ((hf w).symm.trans e)⟩
  orientation_eq := fun w => by
    obtain ⟨w'', hw'', hint, hsm, hor⟩ := D''.orientation_eq (a w)
    have hao := isOpenEmbedding_of_isLocalDiffeomorph hal hai
    have hsub : connectedComponent (a w) ⊆ range a :=
      IsClopen.connectedComponent_subset
        ⟨(hal.contMDiff.continuous.isClosedEmbedding hai).isClosed_range, hao.isOpen_range⟩
        (mem_range_self w)
    obtain ⟨w', rfl⟩ := hsub hw''
    have hfa : (⇑D''.place ∘ a) = i ∘ f₁ := funext hf
    have hsm' : ∀ y, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ D''.place (a y) →
        ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f₁ y := fun y hy =>
      ((hil _).contMDiffAt_comp_iff_left f₁.continuous.continuousAt).1
        (hfa ▸ hy.comp y (hal y).contMDiffAt)
    refine ⟨w', (isPreconnected_connectedComponent.preimage_of_isOpenMap hai hao.isOpenMap hsub
      ).subset_connectedComponent mem_connectedComponent hw'', ?_, ?_, ?_⟩
    · exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
        ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
          ((hal.preimage_boundary (by simp)).ge hb)
    · exact (hal.contMDiff.continuous.continuousAt.eventually hsm).mono hsm'
    · refine Manifold.Orientation.PreservesAt.of_comp_left (g := i)
        ((P.bare.orientation.preservesAt_toOrientation_iff Q.bare.orientation _).2 (hip _)) ?_
        ((hil _).mdifferentiableAt (by simp))
        ((hsm' w' hsm.self_of_nhds).mdifferentiableAt (by simp))
      rw [← hfa]
      exact Manifold.Orientation.PreservesAt.comp hor
        ((E.orientation.preservesAt_toOrientation_iff D''.cob.orientation w').2 (hap w'))
        (hsm.self_of_nhds.mdifferentiableAt (by simp)) ((hal w').mdifferentiableAt (by simp))
  charMap_homotopic :=
    D''.charMap_homotopic.map (pieceHomotopy F (a := ⟨a, hal.contMDiff.continuous⟩) hcm hf hsupp h₁)

/-- **An exterior of a disjoint union of fillings with empty surfaces is the disjoint union of
exteriors of the pieces.** -/
theorem exists_split (D'' : ExteriorData Q)
    (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare) (F : P.GraphImage Q D₀.i)
    (F' : P'.GraphImage Q D₀.j) (hP : IsEmpty P.surface.M) (hP' : IsEmpty P'.surface.M)
    (hc : IsCompl (range F.index) (range F'.index)) :
    ∃ (D : ExteriorData P) (D' : ExteriorData P')
      (U : D.cob.DisjointUnion D'.cob D''.cob),
      (∀ w, D''.place (U.i w) = D₀.i (D.place w)) ∧
        ∀ w, D''.place (U.j w) = D₀.j (D'.place w) := by
  have hi := isOpenEmbedding_of_isLocalDiffeomorph D₀.isLocalDiffeomorph_i D₀.injective_i
  have hj := isOpenEmbedding_of_isLocalDiffeomorph D₀.isLocalDiffeomorph_j D₀.injective_j
  let V : TopologicalSpace.Opens D''.cob.W :=
    ⟨D''.place ⁻¹' range D₀.i, hi.isOpen_range.preimage D''.place.continuous⟩
  have hV : IsClosed (V : Set D''.cob.W) :=
    ((hi.continuous.isClosedEmbedding hi.injective).isClosed_range).preimage D''.place.continuous
  let U := restrictCobordismUnion D''.cob V hV
  have hQ : IsEmpty D''.cob.base₁.M := ⟨fun m => by
    rcases (codisjoint_iff.1 D₀.base₁.isCompl_range.codisjoint).ge
      (mem_univ (D''.toSurface.toDiffeomorph m)) with ⟨a, -⟩ | ⟨a, -⟩
    exacts [hP.elim a, hP'.elim a]⟩
  have hvi : range U.i = D''.place ⁻¹' range D₀.i := Subtype.range_coe
  have hvj : range U.j = D''.place ⁻¹' range D₀.j :=
    (Subtype.range_coe).trans (congrArg (preimage D''.place) D₀.isCompl_range.compl_eq)
  choose g hg using fun w => hvi.le (mem_range_self w)
  choose g' hg' using fun w => hvj.le (mem_range_self w)
  have hgc : Continuous g := hi.isInducing.continuous_iff.2 <|
    (D''.place.continuous.comp U.isLocalDiffeomorph_i.contMDiff.continuous).congr
      fun w => (hg w).symm
  have hgc' : Continuous g' := hj.isInducing.continuous_iff.2 <|
    (D''.place.continuous.comp U.isLocalDiffeomorph_j.contMDiff.continuous).congr
      fun w => (hg' w).symm
  refine ⟨D''.piece _ U.i U.isLocalDiffeomorph_i U.injective_i U.isPreserving_i U.charMap_i
      ?_ ?_ D₀.i D₀.isLocalDiffeomorph_i D₀.injective_i D₀.isPreserving_i F hvi ?_ ?_
      ⟨fun m => hQ.elim (U.base₁.i m)⟩ hP ⟨g, hgc⟩ fun w => (hg w).symm,
    D''.piece _ U.j U.isLocalDiffeomorph_j U.injective_j U.isPreserving_j U.charMap_j
      ?_ ?_ D₀.j D₀.isLocalDiffeomorph_j D₀.injective_j D₀.isPreserving_j F' hvj ?_ ?_
      ⟨fun m => hQ.elim (U.base₁.j m)⟩ hP' ⟨g', hgc'⟩ fun w => (hg' w).symm,
    U, fun w => (hg w).symm, fun w => (hg' w).symm⟩
  · rw [range_incl₀_union U, preimage_union_image_left U.injective_i U.isCompl_range]
  · rw [range_incl₁_union U, preimage_union_image_left U.injective_i U.isCompl_range]
  · rw [graphBody_eq_union F F' hc,
      preimage_union_image_left D₀.injective_i D₀.isCompl_range]
  · rw [support_eq_union F F' hc, preimage_union_image_left D₀.injective_i D₀.isCompl_range]
  · rw [range_incl₀_union U, preimage_union_image_right U.injective_j U.isCompl_range]
  · rw [range_incl₁_union U, preimage_union_image_right U.injective_j U.isCompl_range]
  · rw [graphBody_eq_union F F' hc,
      preimage_union_image_right D₀.injective_j D₀.isCompl_range]
  · rw [support_eq_union F F' hc, preimage_union_image_right D₀.injective_j D₀.isCompl_range]

end ExteriorData

end FurtherProofs.HQFTComparison

end
