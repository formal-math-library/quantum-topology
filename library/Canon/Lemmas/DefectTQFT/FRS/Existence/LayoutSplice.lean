/-
Layouts spliced across parts of world sheets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Layout
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartPiece
import Canon.Lemmas.DefectTQFT.FRS.Existence.PieceChange

/-!
# Layouts spliced

A patch of two world sheets carries the sites of a layout other than the dropped ones and those of
its segments which lie in it and end at these sites.  New pieces and segments in the place of the
others complete them to a layout of the second sheet, along a collar which follows the first.

## Main definitions

* `DefectTQFT.FRS.Layout.Splice`: what is put in the place of the segments left out.
* `DefectTQFT.FRS.Layout.Splice.layout`: the spliced layout.
* `DefectTQFT.FRS.Layout.exists_apply_point_eq`: across a part which holds the boundary the
  boundary insertions come from sites.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

namespace Layout

variable {c : BoundaryCollar X.carrier}

omit [RightRigidCategory C] in
/-- Across a part which holds the boundary every boundary insertion is the image of a site. -/
theorem exists_apply_point_eq (L : Layout c) (P : SheetPart X Y) (b' : Y.Bdry) :
    ∃ i, P.toPart (L.point i) = Y.bdryPt b' := by
  obtain ⟨⟨b, hb⟩, e⟩ := P.bdry.surjective ⟨b', P.boundary_target (Y.bdryPt_boundary b')⟩
  obtain ⟨i, hi⟩ := L.bdry b
  exact ⟨i, (congrArg P.toPart hi).trans ((P.bdry_pt ⟨b, hb⟩).symm.trans
    (congrArg (fun z : {b // Y.bdryPt b ∈ P.toPart.target} => Y.bdryPt z.1) e))⟩

/-- New pieces and segments on `Y` which, with what the patch `P` carries of the layout `L` — the
sites outside `dropped` and the segments outside `removed` between them — fill the set `carrier`.
The pieces lie along the collar `c'`, which follows that of the layout. -/
structure Splice (L : Layout c) (P : SheetPatch X Y) (c' : BoundaryCollar Y.carrier) where
  follows : P.Follows c c'
  /-- The set. -/
  carrier : Set Y.carrier
  boundary_subset : (𝓡∂ 2).boundary Y.carrier ⊆ carrier
  faces : ∀ y ∉ carrier, Nonempty (connectedComponentIn carrierᶜ y ≃ₜ ℝ × ℝ)
  /-- The sites left out. -/
  dropped : Set L.Site
  dropped_marks : ∀ i ∈ dropped, L.marks i = ∅
  disc_subset : ∀ i ∉ dropped, (L.disc i).carrier ⊆ P.toPart.source
  region_subset : ∀ i ∉ dropped, L.region i ⊆ P.toPart.source
  mem_iff : ∀ i ∉ dropped, ∀ x ∈ L.region i ∪ (L.disc i).carrier,
    P.toPart x ∈ carrier ↔ x ∈ L.carrier
  /-- The segments left out. -/
  removed : Set L.Seg
  kept_ray : ∀ σ ∉ removed, ∀ e, (L.ray (σ, e)).1 ∉ dropped
  kept_subset : ∀ σ ∉ removed, ∀ s ∈ Icc (0 : ℝ) 1, L.curve σ s ∈ P.toPart.source
  kept_mem : ∀ σ ∉ removed, ∀ s ∈ Icc (0 : ℝ) 1, P.toPart (L.curve σ s) ∈ carrier
  /-- The new places. -/
  NewSite : Type
  [fintypeNewSite : Fintype NewSite]
  /-- Their numbers of rays. -/
  size : NewSite → ℕ
  /-- Their points. -/
  point : NewSite → Y.carrier
  /-- Their discs. -/
  disc : NewSite → Net.Disc Y.carrier
  /-- Their rays. -/
  angle : ∀ n, Fin (size n) → ℝ → ℝ
  /-- Their regions. -/
  region : NewSite → Set Y.carrier
  /-- Their bulk insertions. -/
  marks : NewSite → Set Y.Bulk
  /-- The new pieces. -/
  piece : ∀ n, Piece c' carrier (region n) (marks n) (point n) (disc n) (angle n)
  centre : ∀ n, (disc n).centrePt = point n
  injective_point : Function.Injective point
  point_ne : ∀ n, ∀ i ∉ dropped, point n ≠ P.toPart (L.point i)
  star : ∀ n, Net.IsStar carrier (disc n) (angle n)
  region_apart : ∀ n n', n ≠ n' → Disjoint (region n) (region n')
  region_apart_old : ∀ n, ∀ i ∉ dropped, Disjoint (region n) (P.toPart '' L.region i)
  bulk_iff : ∀ b, b ∈ range P.bulk ↔ ∀ n, b ∉ marks n
  bulk_unique : ∀ n n' b, b ∈ marks n → b ∈ marks n' → n = n'
  bdry : ∀ b, (∃ i ∉ dropped, P.toPart (L.point i) = Y.bdryPt b) ∨ ∃ n, point n = Y.bdryPt b
  /-- The new segments. -/
  NewSeg : Type
  [fintypeNewSeg : Fintype NewSeg]
  /-- Their curves. -/
  curve : NewSeg → ℝ → Y.carrier
  /-- The rays of their ends. -/
  slot : NewSeg × Bool → (Σ i, Fin (L.size i)) ⊕ Σ n, Fin (size n)
  slot_injective : Function.Injective slot
  range_slot : range slot =
    Sum.inl '' (L.ray '' {z | z.1 ∈ removed} ∩ {r | r.1 ∉ dropped}) ∪ range Sum.inr
  smooth : ∀ σ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (curve σ) (Icc 0 1)
  regular : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve σ) (Icc 0 1) s 1 ≠ 0
  injective : ∀ σ σ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    curve σ s = curve σ' s' → σ = σ' ∧ s = s'
  curve_mem : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∈ carrier ∧
    curve σ s ∉ range point ∧ ∀ i ∉ dropped, curve σ s ≠ P.toPart (L.point i)
  sides : ∀ σ, (∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∈ (𝓡∂ 2).boundary Y.carrier \ range Y.bdryPt) ∨
    ∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∉ (𝓡∂ 2).boundary Y.carrier
  kept_apart : ∀ σ ∉ removed, ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ τ, ∀ s' ∈ Icc (0 : ℝ) 1, P.toPart (L.curve σ s) ≠ curve τ s') ∧
    ∀ n, P.toPart (L.curve σ s) ∉ (disc n).carrier
  curve_point : ∀ σ e, curve σ (level e) = Sum.elim
    (fun z => P.toPart ((L.disc z.1).rayCurve (L.angle z.1) z.2 ((L.piece z.1).a z.2)))
    (fun z => (disc z.1).rayCurve (angle z.1) z.2 ((piece z.1).a z.2)) (slot (σ, e))
  velocity : ∀ σ e, ∃ t > (0 : ℝ), -outward e •
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve σ) (Icc 0 1) (level e) 1 :
      EuclideanSpace ℝ (Fin 2)) = t • Sum.elim
    (fun z => (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (P.toPart ∘ (L.disc z.1).rayCurve (L.angle z.1) z.2) (Icc 0 (L.disc z.1).radius)
      ((L.piece z.1).a z.2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    (fun z => (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((disc z.1).rayCurve (angle z.1) z.2)
      (Icc 0 (disc z.1).radius) ((piece z.1).a z.2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    (slot (σ, e))
  directed : ∀ σ e, Sum.elim (fun z => (L.piece z.1).out z.2) (fun z => (piece z.1).out z.2)
    (slot (σ, e)) = !e
  colour : ∀ σ, curve σ 0 ∈ (𝓡∂ 2).boundary Y.carrier →
    Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (piece z.1).col z.2) (slot (σ, false)) =
      Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (piece z.1).col z.2) (slot (σ, true))
  cover : ∀ y ∈ carrier,
    (∃ x ∈ P.toPart.source, P.toPart x = y ∧ ((∃ i ∉ dropped, x = L.point i) ∨
      (∃ i ∉ dropped, ∃ j, ∃ ρ ∈ Ioo 0 ((L.piece i).a j),
        x = (L.disc i).rayCurve (L.angle i) j ρ) ∨
      ∃ σ ∉ removed, ∃ s ∈ Icc (0 : ℝ) 1, L.curve σ s = x)) ∨
    (∃ n, y = point n) ∨
    (∃ n j, ∃ ρ ∈ Ioo 0 ((piece n).a j), y = (disc n).rayCurve (angle n) j ρ) ∨
    ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, curve σ s = y
  tail_old : ∀ i ∉ dropped, ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∈ P.toPart '' (L.disc i).carrier →
    ∃ e j, slot (σ, e) = .inl ⟨i, j⟩ ∧ ∃ ρ ∈ Icc ((L.piece i).a j) (L.disc i).radius,
      curve σ s = P.toPart ((L.disc i).rayCurve (L.angle i) j ρ) ∧
      ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc ((L.piece i).a j) ρ,
        curve σ s' = P.toPart ((L.disc i).rayCurve (L.angle i) j ρ')
  tail : ∀ n σ, ∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∈ (disc n).carrier →
    ∃ e j, slot (σ, e) = .inr ⟨n, j⟩ ∧ ∃ ρ ∈ Icc ((piece n).a j) (disc n).radius,
      curve σ s = (disc n).rayCurve (angle n) j ρ ∧
      ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc ((piece n).a j) ρ,
        curve σ s' = (disc n).rayCurve (angle n) j ρ'

namespace Splice

variable {L : Layout c} {P : SheetPatch X Y} {c' : BoundaryCollar Y.carrier} (S : Splice L P c')

instance instFintypeNewSite : Fintype S.NewSite := S.fintypeNewSite

instance instFintypeNewSeg : Fintype S.NewSeg := S.fintypeNewSeg

omit [RightRigidCategory C] in
include S in
theorem point_mem {i : L.Site} (hi : i ∉ S.dropped) : L.point i ∈ P.toPart.source :=
  S.disc_subset i hi (L.centre i ▸ (L.disc i).openPart_subset_carrier
    (L.disc i).centrePt_mem_openPart)

omit [RightRigidCategory C] in
/-- Under a kept piece the new set is the image of the old. -/
theorem mem_image_iff {i : L.Site} (hi : i ∉ S.dropped) (y : Y.carrier)
    (hy : c'.push y ∈ P.toPart '' (L.piece i).part.image) :
    (y ∈ P.toPart '' (L.carrier ∩ P.toPart.source) ↔ y ∈ S.carrier) := by
  have hL := (L.piece i).image_subset_source P S.follows (S.region_subset i hi)
  obtain ⟨x, hx, rfl⟩ := (P.preimage_push_image S.follows hL).subset hy
  obtain ⟨u, hu, e⟩ | ⟨hd, -⟩ := (L.piece i).image_subset hx
  · replace hu : x ∈ L.region i := c.injective_push e ▸ hu
    have hs := S.region_subset i hi hu
    rw [S.mem_iff i hi x (.inl hu)]
    exact ⟨fun ⟨x', hx', e'⟩ => P.toPart.injOn hx'.2 hs e' ▸ hx'.1,
      fun h => mem_image_of_mem _ ⟨h, hs⟩⟩
  · exact absurd (c.range_push.le (mem_range_self x)) (not_le.2 hd)

/-- The piece of an old place on the other sheet. -/
def carriedPiece (i : {i // i ∉ S.dropped}) : Piece c' S.carrier (P.toPart '' L.region i.1)
    (P.bulk '' L.marks i.1) (P.toPart (L.point i.1))
    ((L.disc i.1).map P.isSmoothPart (S.disc_subset i.1 i.2)) (L.angle i.1) :=
  ((L.piece i.1).carry P S.follows (S.disc_subset i.1 i.2) (S.region_subset i.1 i.2) (L.star i.1)
      (S.point_mem i.2) (G' := P.toPart '' (L.carrier ∩ P.toPart.source)) fun _ hx =>
        ⟨fun ⟨_, hx', e⟩ => P.toPart.injOn hx'.2 hx e ▸ hx'.1,
          fun h => mem_image_of_mem _ ⟨h, hx⟩⟩).congrCarrier
    fun y hy => S.mem_image_iff i.2 y ((LocalPart.image_carry (L.piece i.1).part P
      ((L.piece i.1).image_subset_source P S.follows (S.region_subset i.1 i.2))).subset hy)

/-- The numbers of rays at all places. -/
abbrev allSize : {i // i ∉ S.dropped} ⊕ S.NewSite → ℕ :=
  Sum.elim (fun i => L.size i.1) S.size

/-- A ray at an old or a new place, the old one kept, as one at a place. -/
def place : {w : (Σ i, Fin (L.size i)) ⊕ (Σ n, Fin (S.size n)) //
    ∀ r, w = .inl r → r.1 ∉ S.dropped} → Σ i, Fin (S.allSize i)
  | ⟨.inl r, h⟩ => ⟨.inl ⟨r.1, h r rfl⟩, r.2⟩
  | ⟨.inr r, _⟩ => ⟨.inr r.1, r.2⟩

/-- A ray at a place as one at an old or a new place. -/
def unplace : (Σ i, Fin (S.allSize i)) → (Σ i, Fin (L.size i)) ⊕ Σ n, Fin (S.size n)
  | ⟨.inl i, j⟩ => .inl ⟨i.1, j⟩
  | ⟨.inr n, j⟩ => .inr ⟨n, j⟩

omit [RightRigidCategory C] in
theorem unplace_place (w) : S.unplace (S.place w) = w.1 := by
  obtain ⟨r | r, h⟩ := w <;> rfl

omit [RightRigidCategory C] in
theorem unplace_injective : Function.Injective S.unplace := by
  rintro ⟨i | n, j⟩ ⟨i' | n', j'⟩ h <;> simp only [unplace, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at h
  · obtain ⟨h, hj⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := Subtype.ext h
    cases eq_of_heq hj
    rfl
  · cases h
    rfl

/-- The old or new rays of the ends of all segments. -/
def endRay (z : ({σ // σ ∉ S.removed} ⊕ S.NewSeg) × Bool) :
    (Σ i, Fin (L.size i)) ⊕ Σ n, Fin (S.size n) :=
  Sum.elim (fun σ => .inl (L.ray (σ.1, z.2))) (fun σ => S.slot (σ, z.2)) z.1

omit [RightRigidCategory C] in
theorem endRay_kept (z : ({σ // σ ∉ S.removed} ⊕ S.NewSeg) × Bool) (r : Σ i, Fin (L.size i))
    (h : S.endRay z = .inl r) : r.1 ∉ S.dropped := by
  obtain ⟨σ | τ, e⟩ := z
  · cases h
    exact S.kept_ray σ.1 σ.2 e
  · rcases S.range_slot.subset ⟨_, h⟩ with ⟨r', ⟨-, hr'⟩, e'⟩ | ⟨w, hw⟩
    · exact Sum.inl.inj e' ▸ hr'
    · simp at hw

/-- The rays of the ends of all segments. -/
def allRay (z : ({σ // σ ∉ S.removed} ⊕ S.NewSeg) × Bool) : Σ i, Fin (S.allSize i) :=
  S.place ⟨S.endRay z, S.endRay_kept z⟩

omit [RightRigidCategory C] in
theorem unplace_allRay (z : ({σ // σ ∉ S.removed} ⊕ S.NewSeg) × Bool) :
    S.unplace (S.allRay z) = S.endRay z :=
  S.unplace_place _

omit [RightRigidCategory C] in
theorem bijective_allRay : Function.Bijective S.allRay := by
  have hne : ∀ (σ : {σ // σ ∉ S.removed}) τ e e',
      (Sum.inl (L.ray (σ.1, e)) : _ ⊕ Σ n, Fin (S.size n)) ≠ S.slot (τ, e') := fun σ τ e e' h => by
    rcases S.range_slot.subset ⟨_, h.symm⟩ with ⟨w, ⟨⟨⟨σ', e''⟩, hσ', rfl⟩, -⟩, hw⟩ | ⟨w, hw⟩
    · obtain rfl : σ' = σ.1 := (Prod.ext_iff.1 (L.cuts.bijective.1 (Sum.inl.inj hw))).1
      exact σ.2 hσ'
    · simp at hw
  refine ⟨fun z z' h => ?_, fun w => ?_⟩
  · have h' := congrArg S.unplace h
    rw [S.unplace_allRay, S.unplace_allRay] at h'
    obtain ⟨σ | τ, e⟩ := z <;> obtain ⟨σ' | τ', e'⟩ := z'
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (L.cuts.bijective.1 (Sum.inl.inj h'))
      exact Prod.ext (congrArg Sum.inl (Subtype.ext h1)) rfl
    · exact absurd h' (hne σ τ' e e')
    · exact absurd h'.symm (hne σ' τ e' e)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (S.slot_injective h')
      rfl
  · suffices h : ∃ z, S.endRay z = S.unplace w from
      let ⟨z, hz⟩ := h
      ⟨z, S.unplace_injective ((S.unplace_allRay z).trans hz)⟩
    have hnew : ∀ {v}, v ∈ range S.slot → ∃ z, S.endRay z = v := fun ⟨⟨τ, e⟩, h⟩ =>
      ⟨(.inr τ, e), h⟩
    obtain ⟨i | n, j⟩ := w
    · obtain ⟨⟨σ, e⟩, hr⟩ := L.cuts.bijective.2 ⟨i.1, j⟩
      by_cases hσ : σ ∈ S.removed
      · exact hnew (S.range_slot.ge (.inl ⟨_, ⟨⟨(σ, e), hσ, hr⟩, i.2⟩, rfl⟩))
      · exact ⟨(.inl ⟨σ, hσ⟩, e), congrArg Sum.inl hr⟩
    · exact hnew (S.range_slot.ge (.inr ⟨⟨n, j⟩, rfl⟩))

open scoped Classical in
/-- **The spliced layout.** -/
def layout : Layout c' :=
  let Place := {i // i ∉ S.dropped} ⊕ S.NewSite
  let disc : Place → Net.Disc Y.carrier :=
    Sum.elim (fun i => (L.disc i.1).map P.isSmoothPart (S.disc_subset i.1 i.2)) S.disc
  let angle : ∀ i, Fin (S.allSize i) → ℝ → ℝ := fun i => match i with
    | .inl i => L.angle i.1
    | .inr n => S.angle n
  let pieces : ∀ i, Piece c' S.carrier
      (Sum.elim (fun i => P.toPart '' L.region i.1) S.region i)
      (Sum.elim (fun i => P.bulk '' L.marks i.1) S.marks i)
      (Sum.elim (fun i => P.toPart (L.point i.1)) S.point i) (disc i) (angle i) := fun i =>
    match i with
    | .inl i => S.carriedPiece i
    | .inr n => S.piece n
  have hinj : ∀ {x x'}, x ∈ P.toPart.source → x' ∈ P.toPart.source →
      P.toPart x = P.toPart x' → x = x' := fun hx hx' h => P.toPart.injOn hx hx' h
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 := level_mem
  have hray : ∀ z w, S.endRay z = S.unplace w → S.allRay z = w := fun z _ h =>
    S.unplace_injective ((S.unplace_allRay z).trans h)
  have hpt : ∀ σ e, (disc (S.allRay (.inr σ, e)).1).rayCurve (angle _) (S.allRay (.inr σ, e)).2
      ((pieces (S.allRay (.inr σ, e)).1).a (S.allRay (.inr σ, e)).2) = Sum.elim
    (fun z => P.toPart ((L.disc z.1).rayCurve (L.angle z.1) z.2 ((L.piece z.1).a z.2)))
    (fun z => (S.disc z.1).rayCurve (S.angle z.1) z.2 ((S.piece z.1).a z.2))
    (S.slot (σ, e)) := fun σ e => by
    rw [show S.slot (σ, e) = S.unplace (S.allRay (.inr σ, e)) from
      (S.unplace_allRay (.inr σ, e)).symm]
    generalize S.allRay (.inr σ, e) = w
    rcases w with ⟨i | n, j⟩ <;> rfl
  { carrier := S.carrier
    boundary_subset := S.boundary_subset
    faces := S.faces
    Site := Place
    size := S.allSize
    point := Sum.elim (fun i => P.toPart (L.point i.1)) S.point
    disc := disc
    angle := angle
    region := Sum.elim (fun i => P.toPart '' L.region i.1) S.region
    marks := Sum.elim (fun i => P.bulk '' L.marks i.1) S.marks
    centre := fun i => match i with
      | .inl i => congrArg P.toPart (L.centre i.1)
      | .inr n => S.centre n
    injective_point := by
      rintro (⟨i, hi⟩ | n) (⟨i', hi'⟩ | n') h
      · exact congrArg _ (Subtype.ext
          (L.injective_point (hinj (S.point_mem hi) (S.point_mem hi') h)))
      · exact absurd h.symm (S.point_ne n' i hi)
      · exact absurd h (S.point_ne n i' hi')
      · exact congrArg _ (S.injective_point h)
    star := fun i => match i with
      | .inl i => (L.star i.1).map P.isSmoothPart (S.disc_subset i.1 i.2)
          fun x hx => S.mem_iff i.1 i.2 x (.inr hx)
      | .inr n => S.star n
    region_apart := by
      rintro (⟨i, hi⟩ | n) (⟨i', hi'⟩ | n') h
      · exact disjoint_left.2 fun y ⟨x, hx, hxy⟩ ⟨x', hx', hxy'⟩ =>
          disjoint_left.1 (L.region_apart i i' fun e => h (congrArg _ (Subtype.ext e))) hx
            (hinj (S.region_subset i hi hx) (S.region_subset i' hi' hx')
              (hxy.trans hxy'.symm) ▸ hx')
      · exact (S.region_apart_old n' i hi).symm
      · exact S.region_apart_old n i' hi'
      · exact S.region_apart n n' fun e => h (congrArg _ e)
    bulk := fun b => by
      by_cases hb : b ∈ range P.bulk
      · obtain ⟨a, rfl⟩ := hb
        obtain ⟨i, hi, hu⟩ := L.bulk a
        have hk : i ∉ S.dropped := fun h => notMem_empty a (S.dropped_marks i h ▸ hi)
        refine ⟨.inl ⟨i, hk⟩, mem_image_of_mem _ hi, ?_⟩
        rintro (i' | n) h
        · exact congrArg _ (Subtype.ext (hu i'.1 (P.bulk_injective.mem_set_image.1 h)))
        · exact absurd h ((S.bulk_iff _).1 (mem_range_self a) n)
      · obtain ⟨n, hn⟩ : ∃ n, b ∈ S.marks n := by
          by_contra hne
          exact hb ((S.bulk_iff b).2 fun n hn => hne ⟨n, hn⟩)
        refine ⟨.inr n, hn, ?_⟩
        rintro (i | n') h
        · exact absurd (image_subset_range _ _ h) hb
        · exact congrArg _ (S.bulk_unique n' n b h hn)
    bdry := fun b' => (S.bdry b').elim (fun ⟨i, hi, h⟩ => ⟨.inl ⟨i, hi⟩, h⟩)
      fun ⟨n, h⟩ => ⟨.inr n, h⟩
    piece := pieces
    Seg := {σ // σ ∉ S.removed} ⊕ S.NewSeg
    curve := Sum.elim (fun σ => P.toPart ∘ L.curve σ.1) S.curve
    ray := S.allRay
    cuts :=
      { bijective := S.bijective_allRay
        smooth := by
          rintro (σ | σ)
          · exact P.isSmoothPart.smooth.comp (L.cuts.smooth σ.1) (S.kept_subset σ.1 σ.2)
          · exact S.smooth σ
        regular := by
          rintro (σ | σ) s hs e
          · erw [P.mfderivWithin_comp ((L.cuts.smooth σ.1 s hs).mdifferentiableWithinAt (by simp))
              (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
              (S.kept_subset σ.1 σ.2 s hs)] at e
            exact L.cuts.regular σ.1 s hs
              ((P.bijective_deriv (S.kept_subset σ.1 σ.2 s hs)).1 (e.trans (map_zero _).symm))
          · exact S.regular σ s hs e
        injective := by
          rintro (σ | σ) (σ' | σ') s hs s' hs' h
          · obtain ⟨h1, h2⟩ := L.cuts.injective σ.1 σ'.1 s hs s' hs'
              (hinj (S.kept_subset σ.1 σ.2 s hs) (S.kept_subset σ'.1 σ'.2 s' hs') h)
            exact ⟨congrArg _ (Subtype.ext h1), h2⟩
          · exact absurd h ((S.kept_apart σ.1 σ.2 s hs).1 σ' s' hs')
          · exact absurd h.symm ((S.kept_apart σ'.1 σ'.2 s' hs').1 σ s hs)
          · obtain ⟨h1, h2⟩ := S.injective σ σ' s hs s' hs' h
            exact ⟨congrArg _ h1, h2⟩
        point := by
          rintro (σ | σ) e
          · exact congrArg P.toPart (L.cuts.point σ.1 e)
          · exact (S.curve_point σ e).trans (hpt σ e).symm
        velocity := by
          rintro (σ | σ) e
          · obtain ⟨t, ht, hv⟩ := L.cuts.velocity σ.1 e
            refine ⟨t, ht, ?_⟩
            set i := (L.ray (σ.1, e)).1
            set j := (L.ray (σ.1, e)).2
            have hm := S.kept_subset σ.1 σ.2 _ (hlev e)
            have ha : (L.piece i).a j ∈ Icc 0 (L.disc i).radius :=
              Ioo_subset_Icc_self ((L.piece i).a_mem j)
            have hray : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2)
                ((L.disc i).rayCurve (L.angle i) j) (Icc 0 (L.disc i).radius)
                ((L.piece i).a j) :=
              (((L.disc i).contMDiffOn_coord_symm_comp
                (Net.contDiffOn_polar ((L.star i).smooth j) _) ((L.star i).mapsTo_polar j))
                  _ ha).mdifferentiableWithinAt (n := ∞) (by simp)
            erw [P.mfderivWithin_comp
              ((L.cuts.smooth σ.1 _ (hlev e)).mdifferentiableWithinAt (by simp))
              (uniqueDiffOn_Icc zero_lt_one _ (hlev e)).uniqueMDiffWithinAt hm]
            show -outward e • P.deriv (L.curve σ.1 (level e)) _ =
              t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
                (P.toPart ∘ (L.disc i).rayCurve (L.angle i) j) (Icc 0 (L.disc i).radius)
                  ((L.piece i).a j) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
            erw [P.mfderivWithin_comp hray (uniqueDiffOn_Icc (L.disc i).radius_pos _
              ha).uniqueMDiffWithinAt
                (S.disc_subset i (S.kept_ray σ.1 σ.2 e) ((L.star i).rayCurve_mem ha).2)]
            rw [← L.cuts.point σ.1 e]
            exact (map_smul _ _ _).symm.trans ((congrArg _ hv).trans (map_smul _ _ _))
          · obtain ⟨t, ht, hv⟩ := S.velocity σ e
            refine ⟨t, ht, hv.trans ?_⟩
            rw [show S.slot (σ, e) = S.unplace (S.allRay (.inr σ, e)) from
              (S.unplace_allRay (.inr σ, e)).symm]
            generalize S.allRay (.inr σ, e) = w
            rcases w with ⟨i | n, j⟩ <;> rfl
        subset := by
          intro σ s hs
          refine (isPreconnected_Icc.image _ ?_).subset_connectedComponentIn
            (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)) ?_ (mem_image_of_mem _ hs)
          · rcases σ with σ | σ
            exacts [(P.isSmoothPart.smooth.comp (L.cuts.smooth σ.1)
              (S.kept_subset σ.1 σ.2)).continuousOn, (S.smooth σ).continuousOn]
          rintro _ ⟨t, ht, rfl⟩
          rcases σ with σ | σ
          · have hm := S.kept_subset σ.1 σ.2 t ht
            obtain ⟨-, hP⟩ := L.curve_mem σ.1 ht
            refine ⟨S.kept_mem σ.1 σ.2 t ht, ?_⟩
            rintro ⟨⟨i, hi⟩ | n, h⟩
            · exact hP ⟨i, hinj (S.point_mem hi) hm h⟩
            · refine (S.kept_apart σ.1 σ.2 t ht).2 n ?_
              rw [show P.toPart (L.curve σ.1 t) = (S.disc n).centrePt from
                h.symm.trans (S.centre n).symm]
              exact (S.disc n).openPart_subset_carrier (S.disc n).centrePt_mem_openPart
          · obtain ⟨h1, h2, h3⟩ := S.curve_mem σ t ht
            refine ⟨h1, ?_⟩
            rintro ⟨i | n, h⟩
            exacts [h3 i.1 i.2 h.symm, h2 ⟨n, h⟩]
        cover := fun y hy => by
          rcases S.cover y hy with
            ⟨x, hx, rfl, ⟨i, hi, rfl⟩ | ⟨i, hi, j, ρ, hρ, rfl⟩ | ⟨σ, hσ, s, hs, rfl⟩⟩ |
            ⟨n, rfl⟩ | ⟨n, j, ρ, hρ, rfl⟩ | ⟨σ, s, hs, rfl⟩
          · exact .inl ⟨.inl ⟨i, hi⟩, congrArg P.toPart (L.centre i).symm⟩
          · exact .inr (.inl ⟨.inl ⟨i, hi⟩, j, ρ, hρ, rfl⟩)
          · exact .inr (.inr ⟨.inl ⟨σ, hσ⟩, s, hs, rfl⟩)
          · exact .inl ⟨.inr n, (S.centre n).symm⟩
          · exact .inr (.inl ⟨.inr n, j, ρ, hρ, rfl⟩)
          · exact .inr (.inr ⟨.inr σ, s, hs, rfl⟩)
        tail := by
          rintro (⟨i, hi⟩ | n) (σ | σ) s hs hm
          · rw [show disc (.inl ⟨i, hi⟩) = (L.disc i).map P.isSmoothPart (S.disc_subset i hi)
              from rfl, Net.Disc.map_carrier] at hm
            obtain ⟨x, hx, hxe⟩ := hm
            obtain rfl := hinj (S.disc_subset i hi hx) (S.kept_subset σ.1 σ.2 s hs) hxe
            obtain ⟨e, j, hslot, ρ, hρ, he, hall⟩ := L.cuts.tail i σ.1 s hs hx
            refine ⟨e, j, hray _ ⟨.inl ⟨i, hi⟩, j⟩ (congrArg Sum.inl hslot), ρ, hρ,
              congrArg P.toPart he, fun s' hs' =>
              let ⟨ρ', hρ', he'⟩ := hall s' hs'
              ⟨ρ', hρ', congrArg P.toPart he'⟩⟩
          · rw [show disc (.inl ⟨i, hi⟩) = (L.disc i).map P.isSmoothPart (S.disc_subset i hi)
              from rfl, Net.Disc.map_carrier] at hm
            obtain ⟨e, j, hslot, h⟩ := S.tail_old i hi σ s hs hm
            exact ⟨e, j, hray _ ⟨.inl ⟨i, hi⟩, j⟩ hslot, h⟩
          · exact absurd hm ((S.kept_apart σ.1 σ.2 s hs).2 n)
          · obtain ⟨e, j, hslot, h⟩ := S.tail n σ s hs hm
            exact ⟨e, j, hray _ ⟨.inr n, j⟩ hslot, h⟩ }
    directed := by
      rintro (σ | σ) e
      · exact L.directed σ.1 e
      · refine Eq.trans ?_ (S.directed σ e)
        rw [show S.slot (σ, e) = S.unplace (S.allRay (.inr σ, e)) from
          (S.unplace_allRay (.inr σ, e)).symm]
        generalize S.allRay (.inr σ, e) = w
        rcases w with ⟨i | n, j⟩ <;> rfl
    sides := by
      rintro (σ | σ)
      · refine (L.sides σ.1).imp (fun h s hs => ?_) fun h s hs hb =>
          h s hs ((P.boundary_iff _ (S.kept_subset σ.1 σ.2 s hs)).1 hb)
        have hm := S.kept_subset σ.1 σ.2 s hs
        refine ⟨(P.boundary_iff _ hm).2 (h s hs).1, fun ⟨b', e'⟩ => ?_⟩
        have ht : Y.bdryPt b' ∈ P.toPart.target := by
          rw [show Y.bdryPt b' = P.toPart (L.curve σ.1 s) from e']
          exact P.toPart.map_source hm
        obtain ⟨⟨b, hb⟩, eb⟩ := P.bdry.surjective ⟨b', ht⟩
        refine (h s hs).2 ⟨b, hinj hb hm ((P.bdry_pt ⟨b, hb⟩).symm.trans ?_)⟩
        rw [eb]
        exact e'
      · exact S.sides σ
    colour := by
      rintro (σ | σ)
      · exact L.colour σ.1
      · have hcol : ∀ e, (pieces (S.allRay (.inr σ, e)).1).col (S.allRay (.inr σ, e)).2 =
            Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (S.piece z.1).col z.2)
              (S.slot (σ, e)) := fun e => by
          rw [show S.slot (σ, e) = S.unplace (S.allRay (.inr σ, e)) from
            (S.unplace_allRay (.inr σ, e)).symm]
          generalize S.allRay (.inr σ, e) = w
          rcases w with ⟨i | n, j⟩ <;> rfl
        by_cases h0 : S.curve σ 0 ∈ (𝓡∂ 2).boundary Y.carrier
        · exact (hcol false).trans ((S.colour σ h0).trans (hcol true).symm)
        · have hi := (S.sides σ).resolve_left fun h =>
            h0 (h 0 (left_mem_Icc.2 zero_le_one)).1
          have key : ∀ e, (pieces (S.allRay (.inr σ, e)).1).col (S.allRay (.inr σ, e)).2 = A :=
            fun e => (pieces _).col_interior _
              (((S.curve_point σ e).trans (hpt σ e).symm) ▸ hi _ (hlev e))
          exact (key false).trans (key true).symm }

end Splice

end Layout

end DefectTQFT.FRS

end
