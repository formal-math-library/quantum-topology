/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.BoxGraphs
import Canon.Lemmas.HQFT.OrientationPreserving
import Canon.Lemmas.HQFT.StateSum.Degree

/-!
# Changing the map of an extended filling

A map on the complement of the graph that agrees with that of a filling on the thickened graph and
on the boundary gives a filling by the same manifold with the same graph and colouring.  If the
two maps are homotopic relative to these points, presentations of the one give presentations of
the other with the same value.

## Main definitions

* `ShortProofs.SurgeryHQFT.withMap`: the extended filling with another map.

## Main results

* `ShortProofs.SurgeryHQFT.exists_presentation_withMap`: presentations with the same value.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT AlgebraicTopology
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The centre of the parallel copy of a coupon is in the boxes. -/
theorem couponBase_mem_boxSet {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (c : Fin Γ.coupons) : (Γ.couponBase c).1 ∈ boxSet Γ :=
  coupon_mem_boxSet c
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The start of the parallel copy of an arc is in the boxes. -/
theorem arcBase_mem_boxSet {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (a : Γ.Arc) :
    (Γ.arcBase a).1 ∈ boxSet Γ :=
  arc_mem_boxSet a ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The meridian loop of an arc runs in its box. -/
theorem meridian_mem_box (s : I) : meridianLoop s ∈ box := by
  refine ⟨⟨?_, ?_⟩, ⟨by norm_num [meridianLoop], by norm_num [meridianLoop]⟩,
    Real.neg_one_le_cos _, Real.cos_le_one _⟩ <;>
    simp only [meridianLoop] <;>
    linarith [Real.sin_le_one (2 * Real.pi * s), Real.neg_one_le_sin (2 * Real.pi * s)]

/-- The straight paths on the parallel copy of a coupon to its ports run in the box. -/
theorem couponLeg_mem {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons)
    (i : Fin (Γ.size c)) (s : I) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((1 - (s : ℝ)) / 2 + s * portPlace (Γ.size c) i (1 / 2), y, (1 : ℝ)) ∈ box := by
  obtain ⟨h₀, h₁⟩ : portPlace (Γ.size c) i (1 / 2) ∈ Icc (0 : ℝ) 1 := Γ.portPlace_mem ⟨c, i⟩
  obtain ⟨s₀, s₁⟩ := s.2
  refine ⟨⟨?_, ?_⟩, hy, by norm_num⟩ <;> nlinarith

section Colouring

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {g g' : C(↥Γ.supportᶜ, X)}
  (h : ∀ z : ↥Γ.supportᶜ, z.1 ∈ boxSet Γ → g' z = g z)

include h in
/-- Paths along curves in the boxes are the same for two maps that agree there. -/
theorem liesAlong_congr {γ : ℝ → W.W} (hγ : ∀ s : I, γ s ∈ boxSet Γ) {a b a' b' : X}
    {p : Path a b} (hp : LiesAlong g γ p) (ha : a' = a) (hb : b' = b) :
    LiesAlong g' γ (p.cast ha hb) := fun s => by
  obtain ⟨hmem, e⟩ := hp s
  exact ⟨hmem, e.trans (h ⟨γ s, hmem⟩ (hγ s)).symm⟩

/-- A colouring, read on a map which agrees with the given one on the boxes. -/
def colouringWithMap (u : Colouring S φ Γ g) : Colouring S φ Γ g' where
  arcTrack a := (u.arcTrack a).cast rfl (h _ (arcBase_mem_boxSet Γ a))
  couponTrack c := (u.couponTrack c).cast rfl (h _ (couponBase_mem_boxSet Γ c))
  degree := u.degree
  degree_eq a := by
    obtain ⟨y, p, l, hp, hl, he⟩ := u.degree_eq a
    refine ⟨y, p.cast (h _ (arcBase_mem_boxSet Γ a)) rfl, l,
      liesAlong_congr h (fun s => arc_mem_boxSet a
        ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num⟩)
        hp _ rfl,
      liesAlong_congr h (fun s => arc_mem_boxSet a (meridian_mem_box s)) hl rfl rfl, ?_⟩
    refine Eq.trans (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext ?_)) he
    rfl
  colour := u.colour
  colour_mem := u.colour_mem
  inElem := u.inElem
  inElem_eq c i := by
    obtain ⟨p, hp, he⟩ := u.inElem_eq c i
    refine ⟨p.cast (h _ (couponBase_mem_boxSet Γ c)) (h _ (arcBase_mem_boxSet Γ _)),
      liesAlong_congr h (fun s => coupon_mem_boxSet c (couponLeg_mem Γ c i s
        ⟨by linarith [s.2.2], by linarith [s.2.1]⟩)) hp _ _, ?_⟩
    refine Eq.trans (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext ?_)) he
    rfl
  outElem := u.outElem
  outElem_eq c j := by
    obtain ⟨y, p, q, hp, hq, he⟩ := u.outElem_eq c j
    refine ⟨y, p.cast (h _ (couponBase_mem_boxSet Γ c)) rfl,
      q.cast rfl (h _ (arcBase_mem_boxSet Γ _)),
      liesAlong_congr h (fun s => coupon_mem_boxSet c (couponLeg_mem Γ c j s
        ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)) hp _ rfl,
      liesAlong_congr h (fun s => arc_mem_boxSet _
        ⟨⟨by norm_num, by norm_num⟩, s.2, by norm_num⟩) hq rfl _, ?_⟩
    refine Eq.trans (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext ?_)) he
    rfl
  hom := u.hom

end Colouring

variable (P : ExtendedFilling S φ) (g : C(↥P.toFilling.graph.supportᶜ, X))
  (h : ∀ z, z.1 ∈ boxSet P.toFilling.graph ∪
    (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W → g z = P.toFilling.map z)

/-- The extended filling with another map, which agrees with the given one on the boxes and on
the boundary. -/
@[reducible] def withMap : ExtendedFilling S φ where
  toFilling :=
    { bare := P.toFilling.bare
      isEmpty₀ := P.toFilling.isEmpty₀
      graph := P.toFilling.graph
      map := g
      map_basepoint := fun p hp hm =>
        (h ⟨_, hm⟩ (Or.inr (P.toFilling.bare.range_union ▸ Or.inr (mem_range_self p)))).trans
          (P.toFilling.map_basepoint p hp hm)
      colouring := colouringWithMap (fun z hz => h z (Or.inl hz)) P.toFilling.colouring }
  lagrangian := P.lagrangian
  isLagrangian := P.isLagrangian
  weight := P.weight

/-- The boundary of the filling with another map is the boundary. -/
def withMapIso : P.surface.Iso (withMap P g h).surface where
  toXHomeomorph :=
    { toDiffeomorph := Diffeomorph.refl (𝓡 2) P.toFilling.surface.M ∞
      isPreserving := P.toFilling.surface.orientation.isPreserving_id
      image_basepoints := image_id _
      charMap_comp := fun m =>
        h _ (Or.inr (P.toFilling.bare.range_union ▸ Or.inr ⟨m, rfl⟩)) }
  map_lagrangian := by
    have e : singularCohomologyB.map ℝ ℝ 1
        (⟨Diffeomorph.refl (𝓡 2) P.toFilling.surface.M ∞,
          (Diffeomorph.refl (𝓡 2) P.toFilling.surface.M ∞).continuous⟩ :
            C(P.toFilling.surface.M, P.toFilling.surface.M)) = LinearMap.id :=
      singularCohomologyB.map_id ℝ ℝ 1 (X := P.toFilling.surface.M)
    exact (congrArg (fun F => Submodule.map F P.lagrangian) e).trans (Submodule.map_id _)

/-- The slots of the coupons do not depend on the map. -/
theorem firstSlot_withMap {α : Type*} (L : List (Fin P.toFilling.graph.coupons ⊕ α))
    (c : Fin P.toFilling.graph.coupons) :
    (withMap P g h).toFilling.firstSlot L c = P.toFilling.firstSlot L c := by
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

/-- **Homotopic maps have presentations with the same value.** -/
theorem exists_presentation_withMap
    (H : P.toFilling.map.HomotopicRel g
      {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W})
    (Q : SurgeryPresentation P.toFilling) (D : k) :
    ∃ Q' : SurgeryPresentation (withMap P g h).toFilling,
      ∀ (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (hR : ∀ a i, S.grading.component a (R a i)),
        (withMap P g h).presentedValue Q' D N R hR = P.presentedValue Q D N R hR := by
  obtain ⟨H⟩ := H
  have hshift : ∀ c, ∃ p : Path x (Q.viewed (P.toFilling.graph.couponBase c)),
      LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv (spacePoint Q.slots
        (((P.toFilling.firstSlot Q.segments c : ℝ) - 3 / 8 +
            ((P.toFilling.graph.size c : ℝ) - 1 / 4) / 2 : ℝ) -
          (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) p ∧
      φ (FundamentalGroup.Concat.mk ((p.trans
        ((H.toHomotopy.symm.trans Q.homotopy).evalAt (P.toFilling.graph.couponBase c)).symm).trans
          ((withMap P g h).toFilling.colouring.couponTrack c).symm)) = Q.shift c := by
    intro c
    obtain ⟨p, hp, he⟩ := Q.shift_eq c
    refine ⟨p, hp, Eq.trans ?_ he⟩
    let z := P.toFilling.graph.couponBase c
    have hz : g z = P.toFilling.map z := h z (Or.inl (couponBase_mem_boxSet _ c))
    have hconst : ∀ t, H (t, z) = g z := fun t =>
      (H.eq_fst t (Or.inl (couponBase_mem_boxSet _ c) :
        z ∈ {z : ↥P.toFilling.graph.supportᶜ | z.1 ∈ boxSet P.toFilling.graph ∪
          (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W})).trans hz.symm
    have hev : (H.toHomotopy.symm.trans Q.homotopy).evalAt z =
        (Path.refl (g z)).trans ((Q.homotopy.evalAt z).cast hz rfl) := by
      refine Path.ext (funext fun t => ?_)
      show (H.toHomotopy.symm.trans Q.homotopy) (t, z) = _
      rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
      split_ifs with ht
      · rw [ContinuousMap.Homotopy.symm_apply]
        exact hconst _
      · rfl
    have hhom : ((H.toHomotopy.symm.trans Q.homotopy).evalAt z).Homotopic
        ((Q.homotopy.evalAt z).cast hz rfl) :=
      hev ▸ ⟨Path.Homotopy.reflTrans _⟩
    refine congrArg φ ((HQFT.StateSum.concatMk_congr
      ((Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl p) hhom.symm₂)
        (Path.Homotopic.refl _)))).trans ?_)
    refine congrArg FundamentalGroup.Concat.mk (Path.ext ?_)
    rfl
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
    slot_eq := fun a => by rw [firstSlot_withMap]; exact Q.slot_eq a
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
    surgery := Q.surgery
    isSurgeryMap := Q.isSurgeryMap
    coupon_eq := fun c q hq => by rw [firstSlot_withMap]; exact Q.coupon_eq c q hq
    arc_eq := Q.arc_eq
    viewed := Q.viewed
    homotopy := H.toHomotopy.symm.trans Q.homotopy
    viewed_high := Q.viewed_high
    meridian := Q.meridian
    shift_eq := fun c => by rw [firstSlot_withMap]; exact hshift c }, fun N R hR => rfl⟩

end ShortProofs.SurgeryHQFT

end
