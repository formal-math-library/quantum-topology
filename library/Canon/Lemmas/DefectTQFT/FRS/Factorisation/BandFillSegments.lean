/-
The new segments which join a figure inside a band to a band layout.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandFill

/-!
# Segments into a band

A figure inside the band and the edge on the arc replace the segment across the band: one new
segment runs from the lower end of this segment to the edge, one from the first exit down to the
edge, one from the second exit up to the upper end.  Their ends and velocities are those of slots.

## Main definitions

* `DefectTQFT.FRS.BandFill.newCurve`, `DefectTQFT.FRS.BandFill.newSlot`: the new segments.

## Main results

* `DefectTQFT.FRS.BandFill.exists_arc_eq`: where a new segment lies on the image of the outside.
* `DefectTQFT.FRS.BandFill.newCurve_velocity`: the velocities at the ends.
-/

open CategoryTheory RibbonGraphB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- A height between two others is met on the way. -/
theorem exists_between_eq {lo hi a : ℝ} (ha : a ∈ uIcc lo hi) :
    ∃ s ∈ Icc (0 : ℝ) 1, between lo hi s = a := by
  have h := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
    (contDiff_between lo hi).continuous.continuousOn
    (show a ∈ uIcc (between lo hi 0) (between lo hi 1) by simpa [between] using ha)
  rwa [uIcc_of_le zero_le_one] at h

/-- Between an end and a time of the way lie heights between that end and the height then. -/
theorem between_mem_uIcc_of_mem {lo hi s t s' : ℝ} (h : s' ∈ uIcc t s) :
    between lo hi s' ∈ uIcc (between lo hi t) (between lo hi s) := by
  rcases le_total lo hi with h' | h' <;> rcases mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [mem_uIcc] <;> simp only [between] <;>
    first
    | (left; constructor <;> nlinarith)
    | (right; constructor <;> nlinarith)

section Scalars

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A further positive factor in an equation of scaled velocities. -/
theorem smul_smul_eq_mul_smul {a c t : ℝ} {u w : E} (h : a • u = t • w) :
    a • c • u = (c * t) • w := by
  rw [smul_comm, h, smul_smul]

/-- Two double factors with one product. -/
theorem smul_smul_congr {a c p q : ℝ} (v : E) (h : a * c = p * q) : a • c • v = p • q • v := by
  rw [smul_smul, smul_smul, h]

/-- A linear map applied to an equation of scaled velocities. -/
theorem map_smul_eq_div_smul [TopologicalSpace E] (L : E →L[ℝ] E) {a t t' : ℝ} (ht' : t' ≠ 0)
    {u w : E} (h : t' • a • u = t • w) : a • L u = (t / t') • L w := by
  rw [← map_smul, ← map_smul, div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ ht']

end Scalars

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

namespace BandFill

variable {B : BandLayout hf D} {P : SheetPart X Y} {hc : range B.collar.map ⊆ P.toPart.source}
  (F : BandFill B P hc)

omit [RightRigidCategory C] in
theorem lineStart_ne_lineStop (o : Option Bool) : F.lineStart o ≠ B.lineStop o := by
  have h0 := B.height_zero
  have h1 := B.height_one
  have ha0 := edge_a_mem (B := B) 0
  have ha1 := edge_a_mem (B := B) 1
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  intro h
  rcases o with _ | _ | _ <;>
    simp only [lineStart, BandLayout.lineStop, if_true, Bool.false_eq_true, if_false] at h <;>
    linarith [h0.1, h0.2, h1.1, h1.2, ha0.1, ha0.2, ha1.1, ha1.2]

/-- A new segment on a line. -/
def lineSeg (o : Option Bool) : ℝ → Y.carrier :=
  F.line (lineSide o) ∘ between (F.lineStart o) (B.lineStop o)

omit [RightRigidCategory C] in
/-- **A new segment on the image of the outside** is on the image of the arc, over the ends of the
segment across the band or in the free band. -/
theorem exists_arc_eq (o : Option Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : F.lineSeg o s ∈ P.toPart.target) :
    B.arc (between (F.lineStart o) (B.lineStop o) s) ∈ B.zone ∧
      B.arc (between (F.lineStart o) (B.lineStop o) s) ∈ B.outside ∧
      side (lineSide o) * between (F.lineStart o) (B.lineStop o) s ∈ Ioo (1 / 4) 1 ∧
      F.lineSeg o s = P.toPart (B.arc (between (F.lineStart o) (B.lineStop o) s)) := by
  set a := between (F.lineStart o) (B.lineStop o) s with ha
  have hspan : a ∈ bandLineSpan F.top (lineSide o) := F.between_mem_bandLineSpan o hs
  have hgt : 1 / 4 < side (lineSide o) * a :=
    not_le.1 fun hle => F.line_outside _ a hspan hle h
  have habs : 1 / 4 < |a| ∧ |a| < 1 := by
    generalize lineSide o = b at hgt hspan
    obtain ⟨-, h2⟩ := hspan
    cases b <;> simp [side] at hgt h2
    · rw [abs_of_neg (by linarith)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith)]
      constructor <;> linarith
  refine ⟨?_, B.notMem_bandSet_of_abs_lt habs.1 (habs.2.le.trans (by norm_num)), ⟨hgt, hspan.2⟩,
    F.line_old _ a ⟨hgt, hspan.2⟩⟩
  rcases le_or_gt |a| (13 / 16) with hle | hlt
  · exact Or.inl (bandMap_mem_bandSet f B.width (q := (crossingAngle a, a)) hle)
  · have hmem := between_mem_uIcc (lo := F.lineStart o) (hi := B.lineStop o) hs
    rw [← ha] at hmem
    have ha0 := edge_a_mem (B := B) 0
    have ha1 := edge_a_mem (B := B) 1
    have h0 := B.height_zero
    have h1 := B.height_one
    have hf' := F.top_lt false
    have ht' := F.top_lt true
    simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
    refine B.arc_mem_zone ?_ ?_ <;>
    rcases o with _ | _ | _ <;> simp [lineSide, side] at hgt <;>
      simp only [lineStart, BandLayout.lineStop, if_true, Bool.false_eq_true, if_false] at hmem <;>
      rcases lt_abs.1 hlt with h' | h' <;> rcases mem_uIcc.1 hmem with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
      linarith [h0.1, h0.2, h1.1, h1.2, ha0.1, ha0.2, ha1.1, ha1.2]

/-- The numbers of rays at the new places: two at the edge. -/
def newSize : Option F.Inner → ℕ
  | none => 2
  | some n => F.size n

/-- The rays of the ends of the new segments. -/
def newSlot : (F.InnerSeg ⊕ Option Bool) × Bool →
    (Σ i, Fin (B.layout.size i)) ⊕ Σ n, Fin (F.newSize n)
  | (.inl σ, e) => .inr ⟨some (F.slot (σ, e)).1, (F.slot (σ, e)).2⟩
  | (.inr none, false) => .inl (B.layout.ray (B.seg, false))
  | (.inr none, true) => .inr ⟨none, (1 : Fin 2)⟩
  | (.inr (some false), true) => .inr ⟨none, (0 : Fin 2)⟩
  | (.inr (some true), true) => .inl (B.layout.ray (B.seg, true))
  | (.inr (some b), false) => .inr ⟨some (F.exit b).1, (F.exit b).2⟩

/-- The curves of the new segments. -/
def newCurve : F.InnerSeg ⊕ Option Bool → ℝ → Y.carrier :=
  Sum.elim F.curve F.lineSeg

/-- The points of the new places. -/
def newPoint : Option F.Inner → Y.carrier
  | none => P.toPart B.edge.disc.centrePt
  | some n => F.point n

omit [RightRigidCategory C] in
theorem edge_carrier_subset : B.edge.disc.carrier ⊆ B.outside ∩ bandSet f B.width (13 / 16) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := B.edge.carrier_subset hx
  obtain ⟨hl, hu⟩ := abs_le.1 (show |q.2 - -1 / 2| ≤ 1 / 8 from hq.2)
  refine ⟨fun ⟨q', hq', e⟩ => ?_,
    bandMap_mem_bandSet f B.width (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  obtain ⟨e', -⟩ := (hf.bandMap_eq_iff B.width_pos
    (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul (hq'.2.trans (by norm_num)))
    (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul (abs_le.2 ⟨by linarith, by linarith⟩))).1 e
  have := (abs_le.1 hq'.2).1
  linarith [show q'.2 = q.2 from e']

/-- The disc of a new place. -/
def newDisc : Option F.Inner → Net.Disc Y.carrier
  | none => B.edge.disc.map P.isSmoothPart fun _ hx => F.mem_source (edge_carrier_subset hx).1
  | some n => F.disc n

/-- The rays of a new place. -/
def newAngle : ∀ n, Fin (F.newSize n) → ℝ → ℝ
  | none => B.edge.angle
  | some n => F.angle n

/-- The region of a new place. -/
def newRegion : Option F.Inner → Set Y.carrier
  | none => P.toPart '' B.edge.disc.openPart
  | some n => F.region n

/-- The marks of a new place. -/
def newMarks : Option F.Inner → Set Y.Bulk
  | none => P.bulk '' ∅
  | some n => F.marks n

/-- The piece of a new place: at the edge the carried one. -/
def newPiece : ∀ n, Piece (P.mapCollar B.collar hc) F.carrier (F.newRegion n) (F.newMarks n)
    (F.newPoint n) (F.newDisc n) (F.newAngle n)
  | none => B.edge.piece.carry P.toSheetPatch (P.follows_mapCollar hc)
      (fun _ hx => F.mem_source (edge_carrier_subset hx).1)
      (fun _ hx => F.mem_source
        (edge_carrier_subset (B.edge.disc.openPart_subset_carrier hx)).1)
      B.edge.star
      (F.mem_source (edge_carrier_subset (B.edge.disc.openPart_subset_carrier
        B.edge.disc.centrePt_mem_openPart)).1)
      fun x hx => F.mem_iff x (F.source_eq ▸ hx)
  | some n => F.piece n

omit [RightRigidCategory C] in
theorem carrier_newDisc_none :
    (F.newDisc none).carrier = P.toPart '' B.edge.disc.carrier :=
  Net.Disc.map_carrier B.edge.disc P.isSmoothPart fun _ hx =>
    F.mem_source (edge_carrier_subset hx).1

omit [RightRigidCategory C] in
/-- The point of the edge is on the first line. -/
theorem newPoint_none_eq : F.newPoint none = F.line false (-1 / 2) := by
  refine (congrArg P.toPart B.edge.centre).trans (F.line_old false _ ?_).symm
  norm_num [side]

omit [RightRigidCategory C] in
/-- **The rays of the edge run along the first line.** -/
theorem newRayCurve_none (j : Fin 2) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (1 / 8)) :
    (F.newDisc none).rayCurve (F.newAngle none) j ρ =
      F.line false (-1 / 2 + (if j = 0 then ρ else -ρ)) := by
  refine (congrArg P.toPart (B.edge.rayCurve_eq j ρ hρ)).trans (F.line_old false _ ?_).symm
  fin_cases j <;> simp [side] <;> constructor <;> linarith [hρ.1, hρ.2]

omit [RightRigidCategory C] in
theorem disjoint_curve_target (σ : F.InnerSeg) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : X.carrier}
    (hx : x ∈ B.outside) : F.curve σ s ≠ P.toPart x :=
  fun e => (F.curve_mem σ s hs).2.2.2 (e ▸ F.mem_target hx)

omit [RightRigidCategory C] in
theorem newCurve_ne_kept (τ : F.InnerSeg ⊕ Option Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : X.carrier} (hx : x ∈ B.outside) (hz : x ∉ B.zone) : F.newCurve τ s ≠ P.toPart x := by
  rcases τ with σ | o
  · exact F.disjoint_curve_target σ hs hx
  · intro e
    have ht : F.lineSeg o s ∈ P.toPart.target := by
      rw [show F.lineSeg o s = _ from e]
      exact F.mem_target hx
    obtain ⟨h1, h2, -, h3⟩ := F.exists_arc_eq o hs ht
    exact hz (F.eq_of_apply_eq h2 hx (h3.symm.trans e) ▸ h1)

omit [RightRigidCategory C] in
theorem injective_newPoint : Function.Injective F.newPoint := by
  have h : ∀ n, F.newPoint none ≠ F.point n := fun n e => by
    have h' : F.point n ∈ (F.disc n).carrier :=
      F.centre n ▸ (F.disc n).openPart_subset_carrier (F.disc n).centrePt_mem_openPart
    rw [← e] at h'
    exact disjoint_left.1 (F.disc_outside n) h' (F.mem_target (edge_carrier_subset
      (B.edge.disc.openPart_subset_carrier B.edge.disc.centrePt_mem_openPart)).1)
  rintro (_ | n) (_ | n') e
  exacts [rfl, absurd e (h n'), absurd e.symm (h n), congrArg some (F.injective_point e)]

omit [RightRigidCategory C] in
theorem injective_newSlot : Function.Injective F.newSlot := by
  have hex : ∀ σ e b, F.slot (σ, e) ≠ F.exit b := fun σ e b h =>
    (F.range_slot.subset ⟨(σ, e), rfl⟩) ⟨b, h.symm⟩
  have hl : B.layout.ray (B.seg, false) ≠ B.layout.ray (B.seg, true) := fun h => by
    simpa using B.layout.cuts.bijective.1 h
  have key : ∀ {z z' : Σ n, Fin (F.size n)},
      (⟨some z.1, z.2⟩ : Σ n, Fin (F.newSize n)) = ⟨some z'.1, z'.2⟩ → z = z' := by
    rintro ⟨n, j⟩ ⟨n', j'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := Option.some.inj h1
    exact congrArg (Sigma.mk n) (eq_of_heq h2)
  rintro ⟨σ | _ | _ | _, e⟩ ⟨σ' | _ | _ | _, e'⟩ h <;>
    rcases e with _ | _ <;> rcases e' with _ | _ <;>
    simp only [newSlot, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
    first
    | rfl
    | exact absurd h hl
    | exact absurd h.symm hl
    | exact absurd (key h) (hex _ _ _)
    | exact absurd (key h).symm (hex _ _ _)
    | (have := F.exit_injective (key h); simp at this)
    | (have := F.slot_injective (key h); simp_all)
    | exact absurd (Sigma.mk.inj_iff.1 h).1 (Option.some_ne_none _)
    | exact absurd (Sigma.mk.inj_iff.1 h).1.symm (Option.some_ne_none _)
    | exact absurd (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) Nat.zero_ne_one
    | exact absurd (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) Nat.one_ne_zero

omit [RightRigidCategory C] in
theorem range_newSlot : range F.newSlot =
    Sum.inl '' (B.layout.ray '' {z | z.1 ∈ ({B.seg} : Set B.layout.Seg)}) ∪ range Sum.inr := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨σ | _ | _ | _, _ | _⟩, rfl⟩ <;>
      first
      | exact Or.inr ⟨_, rfl⟩
      | exact Or.inl ⟨_, ⟨(B.seg, _), rfl, rfl⟩, rfl⟩
  · rintro _ (⟨_, ⟨⟨σ, e⟩, (rfl : σ = B.seg), rfl⟩, rfl⟩ | ⟨⟨n, j⟩, rfl⟩)
    · cases e
      exacts [⟨(.inr none, false), rfl⟩, ⟨(.inr (some true), true), rfl⟩]
    · rcases n with _ | n
      · obtain ⟨v, hv⟩ := j
        have h2 : v = 0 ∨ v = 1 := by simp [newSize] at hv; omega
        rcases h2 with rfl | rfl
        exacts [⟨(.inr (some false), true), rfl⟩, ⟨(.inr none, true), rfl⟩]
      · by_cases hb : (⟨n, j⟩ : Σ n, Fin (F.size n)) ∈ range F.exit
        · obtain ⟨b, hb⟩ := hb
          refine ⟨(.inr (some b), false), ?_⟩
          rw [show F.newSlot (.inr (some b), false) =
            .inr ⟨some (F.exit b).1, (F.exit b).2⟩ by cases b <;> rfl, hb]
        · obtain ⟨⟨σ, e⟩, he⟩ := F.range_slot.ge hb
          refine ⟨(.inl σ, e), ?_⟩
          show Sum.inr (⟨some (F.slot (σ, e)).1, (F.slot (σ, e)).2⟩ : Σ n, Fin (F.newSize n)) = _
          rw [he]

omit [RightRigidCategory C] in
theorem contMDiffOn_newCurve (τ : F.InnerSeg ⊕ Option Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (F.newCurve τ) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.newCurve τ) (Icc 0 1) s 1 ≠ 0 := by
  rcases τ with σ | o
  · exact ⟨F.smooth σ, F.regular σ⟩
  · have hspan : ∀ a ∈ uIcc (F.lineStart o) (B.lineStop o), a ∈ bandLineSpan F.top (lineSide o) :=
      fun a ha => by
        obtain ⟨s, hs, rfl⟩ := exists_between_eq ha
        exact F.between_mem_bandLineSpan o hs
    exact regular_comp_between (F.lineStart_ne_lineStop o)
      (fun a ha => F.line_smooth _ a (hspan a ha)) fun a ha => F.line_regular _ a (hspan a ha)

omit [RightRigidCategory C] in
theorem injective_newCurve (τ τ' : F.InnerSeg ⊕ Option Bool) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : F.newCurve τ s = F.newCurve τ' s') : τ = τ' ∧ s = s' := by
  rcases τ with σ | o <;> rcases τ' with σ' | o'
  · obtain ⟨h1, h2⟩ := F.injective σ σ' s hs s' hs' h
    exact ⟨congrArg Sum.inl h1, h2⟩
  · exact absurd h.symm (F.line_ne_curve _ _ (F.between_mem_bandLineSpan o' hs') σ s hs)
  · exact absurd h (F.line_ne_curve _ _ (F.between_mem_bandLineSpan o hs) σ' s' hs')
  obtain ⟨hb, ha⟩ := F.line_injective _ _ _ (F.between_mem_bandLineSpan o hs) _
    (F.between_mem_bandLineSpan o' hs') h
  obtain rfl : o = o' := by
    have hm := between_mem_uIcc (lo := F.lineStart o) (hi := B.lineStop o) hs
    have hm' := between_mem_uIcc (lo := F.lineStart o') (hi := B.lineStop o') hs'
    rw [ha] at hm
    have ha0 := edge_a_mem (B := B) 0
    have ha1 := edge_a_mem (B := B) 1
    have h0 := B.height_zero
    have hf' := F.top_lt false
    simp only [side, Bool.false_eq_true, if_false] at hf'
    rcases o with _ | _ | _ <;> rcases o' with _ | _ | _ <;>
      simp only [lineSide, Option.getD, reduceCtorEq] at hb <;>
      (first | rfl | skip) <;>
      simp only [lineStart, BandLayout.lineStop, Bool.false_eq_true, if_false] at hm hm' <;>
      rcases mem_uIcc.1 hm with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
      rcases mem_uIcc.1 hm' with ⟨hl', hu'⟩ | ⟨hl', hu'⟩ <;>
      exact absurd rfl (fun _ : (0 : ℝ) = 0 => by linarith [h0.1, h0.2, ha0.1, ha0.2, ha1.1, ha1.2])
  exact ⟨rfl, between_injective (F.lineStart_ne_lineStop o) ha⟩

omit [RightRigidCategory C] in
theorem newCurve_mem (τ : F.InnerSeg ⊕ Option Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    F.newCurve τ s ∈ F.carrier ∧ F.newCurve τ s ∈ (𝓡∂ 2).interior Y.carrier ∧
      F.newCurve τ s ∉ range F.newPoint ∧
      ∀ i, F.newCurve τ s ≠ P.toPart (B.layout.point i) := by
  have hold : ∀ i, F.newCurve τ s ≠ P.toPart (B.layout.point i) := fun i =>
    F.newCurve_ne_kept τ hs (B.disc_subset i (B.layout.centre i ▸
      (B.layout.disc i).openPart_subset_carrier (B.layout.disc i).centrePt_mem_openPart))
      (B.point_notMem_zone i)
  rcases τ with σ | o
  · obtain ⟨h1, h2, h3, h4⟩ := F.curve_mem σ s hs
    refine ⟨h1, h2, ?_, hold⟩
    rintro ⟨_ | n, e⟩
    · exact F.disjoint_curve_target σ hs (edge_carrier_subset
        (B.edge.disc.openPart_subset_carrier B.edge.disc.centrePt_mem_openPart)).1 e.symm
    · exact h3 ⟨n, e⟩
  · have hspan := F.between_mem_bandLineSpan o hs
    obtain ⟨h1, h2, h3⟩ := F.line_mem _ _ hspan
    refine ⟨h1, h2, ?_, hold⟩
    rintro ⟨_ | n, e⟩
    · obtain ⟨hb, ha⟩ := F.line_injective _ _ _ hspan (-1 / 2) ⟨by
        have := F.top_lt false
        simp [side] at this ⊢
        linarith, by norm_num [side]⟩ (e.symm.trans F.newPoint_none_eq)
      have hm := between_mem_uIcc (lo := F.lineStart o) (hi := B.lineStop o) hs
      rw [ha] at hm
      have ha0 := edge_a_mem (B := B) 0
      have ha1 := edge_a_mem (B := B) 1
      have h0 := B.height_zero
      have hf' := F.top_lt false
      simp only [side, Bool.false_eq_true, if_false] at hf'
      rcases o with _ | _ | _ <;> simp only [lineSide, Option.getD, reduceCtorEq] at hb <;>
        simp only [lineStart, BandLayout.lineStop, Bool.false_eq_true, if_false] at hm <;>
        rcases mem_uIcc.1 hm with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
        linarith [h0.1, h0.2, ha0.1, ha0.2, ha1.1, ha1.2]
    · exact h3 ⟨n, e⟩

theorem newCurve_point (τ : F.InnerSeg ⊕ Option Bool) (e : Bool) :
    F.newCurve τ (level e) = Sum.elim
      (fun z => P.toPart ((B.layout.disc z.1).rayCurve (B.layout.angle z.1) z.2
        ((B.layout.piece z.1).a z.2)))
      (fun z => (F.newDisc z.1).rayCurve (F.newAngle z.1) z.2 ((F.newPiece z.1).a z.2))
      (F.newSlot (τ, e)) := by
  have hlo : ∀ o, F.lineSeg o (level false) = F.line (lineSide o) (F.lineStart o) := fun o => by
    simp [lineSeg, between_level]
  have hhi : ∀ o, F.lineSeg o (level true) = F.line (lineSide o) (B.lineStop o) := fun o => by
    simp [lineSeg, between_level]
  have hz := B.height_zero
  have ho := B.height_one
  have hend : ∀ (e : Bool), P.toPart ((B.layout.disc (B.layout.ray (B.seg, e)).1).rayCurve
      (B.layout.angle _) (B.layout.ray (B.seg, e)).2
      ((B.layout.piece (B.layout.ray (B.seg, e)).1).a (B.layout.ray (B.seg, e)).2)) =
      F.line e (B.height (level e)) := fun e => by
    refine (congrArg P.toPart ((B.layout.cuts.point B.seg e).symm.trans
      (B.curve_seg _ (Layout.level_mem e)))).trans (F.line_old e _ ?_).symm
    cases e <;> simp [side, level] <;> constructor <;> linarith [hz.1, hz.2, ho.1, ho.2]
  rcases τ with σ | o
  · exact F.curve_point σ e
  rcases o with _ | _ | _ <;> cases e <;>
    simp only [newCurve, newSlot, Sum.elim_inr, Sum.elim_inl, hlo, hhi]
  · refine (hend false).trans ?_ |>.symm
    simp [lineStart, lineSide, level]
  · refine (F.newRayCurve_none 1 (Ioo_subset_Icc_self (edge_a_mem 1))).trans ?_ |>.symm
    simp [BandLayout.lineStop, lineSide, sub_eq_add_neg]
  · exact F.exit_point false
  · refine (F.newRayCurve_none 0 (Ioo_subset_Icc_self (edge_a_mem 0))).trans ?_ |>.symm
    simp [BandLayout.lineStop, lineSide]
  · exact F.exit_point true
  · refine (hend true).trans ?_ |>.symm
    simp [BandLayout.lineStop, lineSide, level]

theorem newSlot_directed (τ : F.InnerSeg ⊕ Option Bool) (e : Bool) :
    Sum.elim (fun z => (B.layout.piece z.1).out z.2) (fun z => (F.newPiece z.1).out z.2)
      (F.newSlot (τ, e)) = !e := by
  rcases τ with σ | _ | _ | _
  · exact F.directed σ e
  all_goals cases e
  exacts [B.layout.directed B.seg false, B.edge.out_eq 1, F.exit_out false, B.edge.out_eq 0,
    F.exit_out true, B.layout.directed B.seg true]

omit [RightRigidCategory C] in
/-- Beyond the band `|a| ≤ 1/4` the velocity of a line is the image of that of the arc. -/
theorem mfderiv_line_old {b : Bool} {a : ℝ} (ha : side b * a ∈ Ioo (1 / 4) 1) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.line b) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      P.deriv (B.arc a) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) B.arc a (1 : ℝ)) := by
  have heq : F.line b =ᶠ[𝓝 a] P.toPart ∘ B.arc :=
    Filter.mem_of_superset ((isOpen_Ioo.preimage (continuous_const.mul continuous_id)).mem_nhds ha)
      fun x hx => F.line_old b x hx
  have habs : 1 / 4 < |a| ∧ |a| < 1 := by
    obtain ⟨h1, h2⟩ := ha
    cases b <;> simp [side] at h1 h2
    · rw [abs_of_neg (by linarith)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith)]
      constructor <;> linarith
  rw [heq.mfderiv_eq, ((P.hasMFDerivAt (F.mem_source (B.notMem_bandSet_of_abs_lt habs.1
    (habs.2.le.trans (by norm_num))))).comp a
    ((hf.contMDiffAt_arcPoint B.width_pos B.width_mul (habs.2.le.trans (by norm_num))
      ).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
  rfl

omit [RightRigidCategory C] in
/-- The velocities of a new segment on a line. -/
theorem mfderivWithin_lineSeg (o : Option Bool) (e : Bool) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.lineSeg o) (Icc 0 1) (level e) 1 :
      EuclideanSpace ℝ (Fin 2)) = (B.lineStop o - F.lineStart o) •
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.line (lineSide o))
      (if e then B.lineStop o else F.lineStart o) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  rw [← between_level (F.lineStart o) (B.lineStop o) e]
  exact mfderivWithin_comp_between
    ((F.line_smooth _ _ (F.between_mem_bandLineSpan o (Layout.level_mem e))).mdifferentiableAt
      (by simp)) (Layout.level_mem e)

omit [RightRigidCategory C] in
/-- The velocity of a ray of the edge. -/
theorem mfderivWithin_newRayCurve_none (j : Fin 2) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (1 / 8)) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((F.newDisc none).rayCurve (F.newAngle none) j)
      (Icc 0 (F.newDisc none).radius) ρ (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
    (if j = 0 then (1 : ℝ) else -1) •
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.line false) (-1 / 2 + (if j = 0 then ρ else -ρ)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := by
  rw [show (F.newDisc none).radius = 1 / 8 from B.edge.radius_eq]
  set h : ℝ → ℝ := fun x => -1 / 2 + (if j = 0 then x else -x) with hh
  have hd : HasDerivAt h (if j = 0 then (1 : ℝ) else -1) ρ := by
    simp only [hh]
    split_ifs
    exacts [(hasDerivAt_id ρ).const_add _, (hasDerivAt_id ρ).neg.const_add _]
  have hspan : h ρ ∈ bandLineSpan F.top false := by
    have := F.top_lt false
    simp [side] at this
    simp only [hh, bandLineSpan, side, mem_ofPred_eq, Bool.false_eq_true, if_false]
    split_ifs <;> constructor <;> linarith [hρ.1, hρ.2]
  have he : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((F.newDisc none).rayCurve (F.newAngle none) j)
      (Icc 0 (1 / 8)) ρ = mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.line false ∘ h) (Icc 0 (1 / 8)) ρ :=
    mfderivWithin_congr (fun x hx => F.newRayCurve_none j hx) (F.newRayCurve_none j hρ)
  rw [he]
  refine (Net.mfderivWithin_comp_apply_one (J := univ)
    ((F.line_smooth _ _ hspan).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    hd.hasDerivWithinAt univ_mem (uniqueDiffOn_Icc (by norm_num) _ hρ)).trans ?_
  rw [mfderivWithin_univ]

omit [RightRigidCategory C] in
include F in
/-- The velocity at an end of the segment across the band, carried. -/
theorem exists_deriv_arc (e : Bool) : ∃ t > (0 : ℝ), -outward e •
    P.deriv (B.arc (B.height (level e)))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) B.arc (B.height (level e)) (1 : ℝ)) = t •
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.toPart ∘ (B.layout.disc (B.layout.ray (B.seg, e)).1).rayCurve
      (B.layout.angle _) (B.layout.ray (B.seg, e)).2)
      (Icc 0 (B.layout.disc (B.layout.ray (B.seg, e)).1).radius)
      ((B.layout.piece (B.layout.ray (B.seg, e)).1).a (B.layout.ray (B.seg, e)).2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨t, ht, hv⟩ := B.layout.cuts.velocity B.seg e
  obtain ⟨t', ht', hv'⟩ := B.velocity_seg e
  set i := (B.layout.ray (B.seg, e)).1
  set j := (B.layout.ray (B.seg, e)).2
  have hpt : (B.layout.disc i).rayCurve (B.layout.angle i) j ((B.layout.piece i).a j) =
      B.arc (B.height (level e)) :=
    (B.layout.cuts.point B.seg e).symm.trans (B.curve_seg _ (Layout.level_mem e))
  have ha : (B.layout.piece i).a j ∈ Icc 0 (B.layout.disc i).radius :=
    Ioo_subset_Icc_self ((B.layout.piece i).a_mem j)
  have hray : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2)
      ((B.layout.disc i).rayCurve (B.layout.angle i) j) (Icc 0 (B.layout.disc i).radius)
      ((B.layout.piece i).a j) :=
    (((B.layout.disc i).contMDiffOn_coord_symm_comp
      (Net.contDiffOn_polar ((B.layout.star i).smooth j) _) ((B.layout.star i).mapsTo_polar j))
        _ ha).mdifferentiableWithinAt (n := ∞) (by simp)
  refine ⟨t / t', div_pos ht ht', ?_⟩
  erw [P.mfderivWithin_comp hray (uniqueDiffOn_Icc (B.layout.disc i).radius_pos _
    ha).uniqueMDiffWithinAt (F.mem_source (B.disc_subset i ((B.layout.star i).rayCurve_mem ha).2))]
  rw [hpt]
  have key : t' • (-outward e •
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) B.arc (B.height (level e)) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) =
      t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((B.layout.disc i).rayCurve (B.layout.angle i) j)
        (Icc 0 (B.layout.disc i).radius) ((B.layout.piece i).a j) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) := by
    rw [smul_comm, ← hv']
    exact hv
  exact map_smul_eq_div_smul _ ht'.ne' key

/-- **The velocities of the new segments.** -/
theorem newCurve_velocity (τ : F.InnerSeg ⊕ Option Bool) (e : Bool) : ∃ t > (0 : ℝ), -outward e •
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.newCurve τ) (Icc 0 1) (level e) 1 :
      EuclideanSpace ℝ (Fin 2)) = t • Sum.elim
    (fun z => (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (P.toPart ∘ (B.layout.disc z.1).rayCurve (B.layout.angle z.1) z.2)
      (Icc 0 (B.layout.disc z.1).radius) ((B.layout.piece z.1).a z.2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)))
    (fun z => (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((F.newDisc z.1).rayCurve (F.newAngle z.1) z.2)
      (Icc 0 (F.newDisc z.1).radius) ((F.newPiece z.1).a z.2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))) (F.newSlot (τ, e)) := by
  rcases τ with σ | o
  · exact F.velocity σ e
  have hz := B.height_zero
  have ho := B.height_one
  have ha0 := edge_a_mem (B := B) 0
  have ha1 := edge_a_mem (B := B) 1
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  have hold : ∀ (o : Option Bool) (e : Bool), 0 < B.lineStop o - F.lineStart o →
      lineSide o = e → (if e then B.lineStop o else F.lineStart o) = B.height (level e) →
      ∃ t > (0 : ℝ), -outward e • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.lineSeg o) (Icc 0 1)
        (level e) 1 : EuclideanSpace ℝ (Fin 2)) = t •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (P.toPart ∘ (B.layout.disc (B.layout.ray (B.seg, e)).1).rayCurve
          (B.layout.angle _) (B.layout.ray (B.seg, e)).2)
        (Icc 0 (B.layout.disc (B.layout.ray (B.seg, e)).1).radius)
        ((B.layout.piece (B.layout.ray (B.seg, e)).1).a (B.layout.ray (B.seg, e)).2) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) := by
    intro o e hpos hside hheight
    obtain ⟨t, ht, hv⟩ := F.exists_deriv_arc e
    refine ⟨(B.lineStop o - F.lineStart o) * t, mul_pos hpos ht, ?_⟩
    refine (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => -outward e • u)
      (F.mfderivWithin_lineSeg o e)).trans ?_
    rw [hheight, hside, F.mfderiv_line_old (by
      cases e <;> simp [side, level] <;> constructor <;> linarith [hz.1, hz.2, ho.1, ho.2])]
    exact smul_smul_eq_mul_smul hv
  have hedge : ∀ (o : Option Bool) (j : Fin 2), lineSide o = false →
      B.lineStop o = -1 / 2 + (if j = 0 then B.edge.piece.a j else -B.edge.piece.a j) →
      0 < -(B.lineStop o - F.lineStart o) * (if j = 0 then (1 : ℝ) else -1) →
      ∃ t > (0 : ℝ), -outward true • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (F.lineSeg o) (Icc 0 1)
        (level true) 1 : EuclideanSpace ℝ (Fin 2)) = t •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((F.newDisc none).rayCurve (F.newAngle none) j)
        (Icc 0 (F.newDisc none).radius) (B.edge.piece.a j) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) := by
    intro o j hside hstop hpos
    refine ⟨_, hpos, ?_⟩
    rw [F.mfderivWithin_lineSeg o true,
      F.mfderivWithin_newRayCurve_none j (Ioo_subset_Icc_self (edge_a_mem j)), if_pos rfl, hside,
      ← hstop]
    exact smul_smul_congr _ (by split_ifs <;> simp [outward])
  rcases o with _ | _ | _ <;> cases e
  · refine hold none false ?_ rfl rfl
    simp only [lineStart, BandLayout.lineStop]
    linarith [hz.2, ha1.2]
  · refine hedge none 1 rfl (by simp [BandLayout.lineStop, sub_eq_add_neg]) ?_
    simp [lineStart, BandLayout.lineStop]
    linarith [hz.2, ha1.2]
  · obtain ⟨t, ht, hv⟩ := F.exit_velocity false
    refine ⟨(F.top false - B.lineStop (some false)) * t, mul_pos ?_ ht, ?_⟩
    · simp [BandLayout.lineStop]
      linarith [ha0.2]
    · exact ((congrArg (fun u : EuclideanSpace ℝ (Fin 2) => -outward false • u)
        (F.mfderivWithin_lineSeg (some false) false)).trans (smul_smul_congr _
          (by simp [outward, side, lineStart]))).trans
        ((congrArg (fun u : EuclideanSpace ℝ (Fin 2) =>
          (F.top false - B.lineStop (some false)) • u) hv).trans (smul_smul _ _ _))
  · refine hedge (some false) 0 rfl (by simp [BandLayout.lineStop]) ?_
    simp [lineStart, BandLayout.lineStop]
    linarith [ha0.2]
  · obtain ⟨t, ht, hv⟩ := F.exit_velocity true
    refine ⟨(B.lineStop (some true) - F.top true) * t, mul_pos ?_ ht, ?_⟩
    · simp [BandLayout.lineStop]
      linarith [ho.1]
    · exact ((congrArg (fun u : EuclideanSpace ℝ (Fin 2) => -outward false • u)
        (F.mfderivWithin_lineSeg (some true) false)).trans (smul_smul_congr _
          (by simp [outward, side, lineStart]))).trans
        ((congrArg (fun u : EuclideanSpace ℝ (Fin 2) =>
          (B.lineStop (some true) - F.top true) • u) hv).trans (smul_smul _ _ _))
  · refine hold (some true) true ?_ rfl rfl
    simp [lineStart, BandLayout.lineStop]
    linarith [ho.1]

end BandFill

end DefectTQFT.FRS

end
