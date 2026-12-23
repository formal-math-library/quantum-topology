/-
Coordinates on a lifted cusp component with sides.
-/
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Coordinates on a lifted cusp component with sides

A lifted cusp component with sides is a rectangle, whose sides are two opposite edges, or a strip,
whose edges are its sides and along which every whole translation is that of a deck transformation
and conversely.

## Main definitions and results

* `Manifold3.Pattern.CuspBox`: the coordinates.
* `Manifold3.Pattern.CuspBox.pull`: a lifted set in coordinates.
* `Manifold3.Pattern.CuspBox.pull_inner`: what is off the edges is the open box.
-/

noncomputable section

open Set Topology
open scoped Pointwise

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace W]

/-- Coordinates on the lifted component `Q`: its sides over `D` are the two horizontal edges, its
part over `O` all its edges; if it is a strip, the whole translations are the deck transformations
that keep it. -/
structure CuspBox (p : W → X) (Q : Set W) (D O : Set X) where
  /-- The range of the first coordinate. -/
  base : Set ℝ
  /-- The coordinates. -/
  chart : ↥(base ×ˢ Icc (-1 : ℝ) 1) ≃ₜ Q
  /-- A rectangle, or a strip with its translations. -/
  shape : base = Icc (-1) 1 ∨ base = univ ∧
    (∀ n : ℤ, ∃ c : Canon.deckTransformations p, ∀ x y : ↥(base ×ˢ Icc (-1 : ℝ) 1),
      (y : ℝ × ℝ) = (x : ℝ × ℝ) + ((n : ℝ), 0) → (chart y : W) = c • (chart x : W)) ∧
    ∀ c : Canon.deckTransformations p, c • Q = Q → ∃ n : ℤ, ∀ x y : ↥(base ×ˢ Icc (-1 : ℝ) 1),
      (y : ℝ × ℝ) = (x : ℝ × ℝ) + ((n : ℝ), 0) → (chart y : W) = c • (chart x : W)
  /-- The sides are the horizontal edges. -/
  mem_side : ∀ x, p (chart x) ∈ D ↔ x.1.2 = -1 ∨ x.1.2 = 1
  /-- All edges lie over `O`, and nothing else does. -/
  mem_outer : ∀ x, p (chart x) ∈ O ↔ (x.1.2 = -1 ∨ x.1.2 = 1) ∨ x.1.1 ∈ frontier base

namespace CuspBox

variable {p : W → X} {Q : Set W} {D O : Set X} (χ : CuspBox p Q D O)

/-- The strip or rectangle. -/
abbrev domain : Set (ℝ × ℝ) := χ.base ×ˢ Icc (-1 : ℝ) 1

/-- The open strip or rectangle. -/
abbrev inner : Set (ℝ × ℝ) := interior χ.base ×ˢ Ioo (-1 : ℝ) 1

/-- A lifted set in coordinates. -/
def pull (Z : Set W) : Set (ℝ × ℝ) := {x | ∃ h : x ∈ χ.domain, (χ.chart ⟨x, h⟩ : W) ∈ Z}

theorem isClosed_base : IsClosed χ.base := by
  rcases χ.shape with h | ⟨h, -⟩ <;> rw [h]
  exacts [isClosed_Icc, isClosed_univ]

theorem convex_base : Convex ℝ χ.base := by
  rcases χ.shape with h | ⟨h, -⟩ <;> rw [h]
  exacts [convex_Icc _ _, convex_univ]

theorem closure_inner : closure χ.inner = χ.domain := by
  rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  rcases χ.shape with h | ⟨h, -⟩ <;> rw [domain, h]
  · rw [interior_Icc, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  · rw [interior_univ, closure_univ]

theorem isPreconnected_inner : IsPreconnected χ.inner :=
  χ.convex_base.interior.isPreconnected.prod isPreconnected_Ioo

theorem inner_subset : χ.inner ⊆ χ.domain := χ.closure_inner ▸ subset_closure

theorem pull_subset (Z : Set W) : χ.pull Z ⊆ χ.domain := fun _ ⟨h, _⟩ => h

theorem mem_pull_iff {Z : Set W} {x : ↥χ.domain} : x.1 ∈ χ.pull Z ↔ (χ.chart x : W) ∈ Z :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

theorem exists_eq {y : W} (hy : y ∈ Q) : ∃ x : ↥χ.domain, (χ.chart x : W) = y :=
  ⟨χ.chart.symm ⟨y, hy⟩, congrArg Subtype.val (χ.chart.apply_symm_apply _)⟩

theorem pull_eq_image (Z : Set W) :
    χ.pull Z = Subtype.val '' ((fun x => (χ.chart x : W)) ⁻¹' Z) :=
  Set.ext fun _ => ⟨fun ⟨h, hZ⟩ => ⟨⟨_, h⟩, hZ, rfl⟩, fun ⟨⟨_, h⟩, hZ, he⟩ => he ▸ ⟨h, hZ⟩⟩

theorem isClosed_pull {Z : Set W} (hZ : IsClosed Z) : IsClosed (χ.pull Z) := by
  rw [χ.pull_eq_image]
  exact (χ.isClosed_base.prod isClosed_Icc).isClosedEmbedding_subtypeVal.isClosedMap _
    (hZ.preimage (continuous_subtype_val.comp χ.chart.continuous))

theorem isPreconnected_pull {Z : Set W} (hZ : IsPreconnected (Q ∩ Z)) :
    IsPreconnected (χ.pull Z) := by
  rw [χ.pull_eq_image]
  refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
  show IsPreconnected (χ.chart ⁻¹' (Subtype.val ⁻¹' Z))
  rw [← χ.chart.image_symm]
  refine IsPreconnected.image ?_ _ χ.chart.symm.continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  exact hZ

theorem isCompact_pull {Z : Set W} (hZ : IsCompact (Q ∩ Z)) : IsCompact (χ.pull Z) := by
  rw [χ.pull_eq_image]
  refine IsCompact.image ?_ continuous_subtype_val
  show IsCompact (χ.chart ⁻¹' (Subtype.val ⁻¹' Z))
  rw [← χ.chart.image_symm]
  refine IsCompact.image ?_ χ.chart.symm.continuous
  rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
  exact hZ

theorem mem_closure_pull {Z : Set W} {x : ↥χ.domain}
    (hx : (χ.chart x : W) ∈ closure (Q ∩ Z)) : (x : ℝ × ℝ) ∈ closure (χ.pull Z) := by
  have h : χ.chart x ∈ closure (Subtype.val ⁻¹' Z : Set Q) := by
    rw [closure_subtype, Subtype.image_preimage_coe]
    exact hx
  have h' := χ.chart.symm.continuous.continuousAt.continuousWithinAt.mem_closure_image h
  rw [χ.chart.symm_apply_apply, χ.chart.image_symm] at h'
  rw [χ.pull_eq_image]
  exact image_closure_subset_closure_image continuous_subtype_val ⟨x, h', rfl⟩

theorem chart_mem_closure {Z : Set W} {x : ↥χ.domain} (hx : (x : ℝ × ℝ) ∈ closure (χ.pull Z)) :
    (χ.chart x : W) ∈ closure (Q ∩ Z) := by
  rw [χ.pull_eq_image, ← closure_subtype] at hx
  have h := (continuous_subtype_val.comp χ.chart.continuous).continuousAt.continuousWithinAt
    |>.mem_closure_image hx
  refine closure_mono ?_ h
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨(χ.chart y).2, hy⟩

/-- **What is off the edges is the open box.** -/
theorem pull_inner : χ.pull (Q \ p ⁻¹' O) = χ.inner := by
  ext x
  constructor
  · rintro ⟨h, -, hO⟩
    have hn := mt (χ.mem_outer ⟨x, h⟩).2 hO
    rw [not_or, not_or] at hn
    refine ⟨by_contra fun hi => hn.2 ⟨subset_closure h.1, hi⟩, lt_of_le_of_ne h.2.1 ?_,
      lt_of_le_of_ne h.2.2 hn.1.2⟩
    exact fun e => hn.1.1 e.symm
  · intro hx
    refine ⟨χ.inner_subset hx, (χ.chart _).2, fun hO => ?_⟩
    rcases (χ.mem_outer ⟨x, χ.inner_subset hx⟩).1 hO with (h | h) | h
    · linarith [hx.2.1, show x.2 = -1 from h]
    · linarith [hx.2.2, show x.2 = 1 from h]
    · exact h.2 hx.1

include χ in
/-- What is off the edges is connected. -/
theorem isPreconnected_diff : IsPreconnected (Q \ p ⁻¹' O) := by
  have h : Q \ p ⁻¹' O = (fun x => (χ.chart x : W)) '' (Subtype.val ⁻¹' χ.inner) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := χ.exists_eq hy.1
      exact ⟨x, χ.pull_inner.le (χ.mem_pull_iff.2 hy), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact χ.mem_pull_iff.1 (χ.pull_inner.ge hx)
  rw [h]
  refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp χ.chart.continuous).continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 χ.inner_subset]
  exact χ.isPreconnected_inner

/-- A bounded closed lifted set is compact. -/
theorem isCompact_inter {Z : Set W} (hZ : IsClosed Z) {a b : ℝ}
    (hab : χ.pull Z ⊆ Icc a b ×ˢ univ) : IsCompact (Q ∩ Z) := by
  have hc : IsCompact (χ.pull Z) := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (χ.isClosed_pull hZ) fun x hx => ⟨(hab hx).1, (χ.pull_subset Z hx).2⟩
  rw [show Q ∩ Z = (fun x => (χ.chart x : W)) '' (Subtype.val ⁻¹' χ.pull Z) from Set.ext fun y =>
    ⟨fun hy => by
      obtain ⟨x, rfl⟩ := χ.exists_eq hy.1
      exact ⟨x, χ.mem_pull_iff.2 hy.2, rfl⟩, by
    rintro ⟨x, hx, rfl⟩
    exact ⟨(χ.chart x).2, χ.mem_pull_iff.1 hx⟩⟩]
  refine IsCompact.image ?_ (continuous_subtype_val.comp χ.chart.continuous)
  rwa [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_right.2 (χ.pull_subset Z)]

include χ in
/-- A rectangle is compact. -/
theorem isCompact_of_base (hb : χ.base = Icc (-1) 1) : IsCompact Q := by
  have h := χ.isCompact_inter isClosed_univ (a := -1) (b := 1) fun x hx =>
    ⟨hb ▸ (χ.pull_subset _ hx).1, mem_univ _⟩
  rwa [inter_univ] at h

/-- An edge is in one side. -/
theorem mem_component_side {x y : ↥χ.domain} (hxy : x.1.2 = y.1.2)
    (hx : p (χ.chart x) ∈ D) :
    (χ.chart y : W) ∈ connectedComponentIn (p ⁻¹' D) (χ.chart x) := by
  set S : Set ↥χ.domain := Subtype.val ⁻¹' (χ.base ×ˢ {x.1.2})
  have hS : IsPreconnected S := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (prod_mono subset_rfl (singleton_subset_iff.2 x.2.2))]
    exact χ.convex_base.isPreconnected.prod isPreconnected_singleton
  refine (hS.image (fun z => (χ.chart z : W))
    (continuous_subtype_val.comp χ.chart.continuous).continuousOn).subset_connectedComponentIn
    ⟨x, ⟨x.2.1, rfl⟩, rfl⟩ ?_ ⟨y, ⟨y.2.1, hxy.symm⟩, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (χ.mem_side z).2 ((show z.1.2 = x.1.2 from hz.2) ▸ (χ.mem_side x).1 hx)

/-- In a strip what lies over a set is moved along itself by whole translations. -/
theorem add_mem_pull_iff (hu : χ.base ≠ Icc (-1) 1) {A : Set X} (n : ℤ) {x : ℝ × ℝ} :
    x + ((n : ℝ), 0) ∈ χ.pull (p ⁻¹' A) ↔ x ∈ χ.pull (p ⁻¹' A) := by
  obtain ⟨hb, htr, -⟩ := χ.shape.resolve_left hu
  obtain ⟨c, hc⟩ := htr n
  have hdom : ∀ y : ℝ × ℝ, y + ((n : ℝ), 0) ∈ χ.domain ↔ y ∈ χ.domain := fun y => by
    simp [domain, hb]
  constructor
  · rintro ⟨h, hA⟩
    refine ⟨(hdom x).1 h, ?_⟩
    rw [mem_preimage, hc ⟨x, (hdom x).1 h⟩ ⟨_, h⟩ rfl] at hA
    rwa [mem_preimage, ← c.2]
  · rintro ⟨h, hA⟩
    refine ⟨(hdom x).2 h, ?_⟩
    rw [mem_preimage, hc ⟨x, h⟩ ⟨_, (hdom x).2 h⟩ rfl]
    exact (c.2 _).symm ▸ hA

end CuspBox

end Manifold3.Pattern

end
