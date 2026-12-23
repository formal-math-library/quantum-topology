/-
The splice of a band layout with a figure inside its band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandFillSegments

/-!
# Splicing a figure into a band

With the edge on the arc and the three new segments into the band, a figure inside the band is a
splice into the band layout in the place of the segment across the band.

## Main definitions

* `DefectTQFT.FRS.BandFill.splice`: the splice.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

namespace BandFill

variable {B : BandLayout hf D} {P : SheetPart X Y} {hc : range B.collar.map ⊆ P.toPart.source}
  (F : BandFill B P hc)

theorem newCurve_cover : ∀ y ∈ F.carrier,
    (∃ x ∈ P.toPart.source, P.toPart x = y ∧ ((∃ i, x = B.layout.point i) ∨
      (∃ i j, ∃ ρ ∈ Ioo 0 ((B.layout.piece i).a j),
        x = (B.layout.disc i).rayCurve (B.layout.angle i) j ρ) ∨
      ∃ σ ∉ ({B.seg} : Set B.layout.Seg), ∃ s ∈ Icc (0 : ℝ) 1, B.layout.curve σ s = x)) ∨
    (∃ n, y = F.newPoint n) ∨
    (∃ n j, ∃ ρ ∈ Ioo 0 ((F.newPiece n).a j),
      y = (F.newDisc n).rayCurve (F.newAngle n) j ρ) ∨
    ∃ τ, ∃ s ∈ Icc (0 : ℝ) 1, F.newCurve τ s = y := by
  intro y hy
  have hz := B.height_zero
  have ho := B.height_one
  have ha0 := edge_a_mem (B := B) 0
  have ha1 := edge_a_mem (B := B) 1
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  by_cases ht : y ∈ P.toPart.target
  · obtain ⟨x, hx, rfl⟩ := P.toPart.image_source_eq_target.ge ht
    have hxo : x ∈ B.outside := F.source_eq ▸ hx
    by_cases hz' : x ∈ B.arc '' Icc (B.height 0) (B.height 1)
    · obtain ⟨a, ⟨h0, h1⟩, rfl⟩ := hz'
      have habs : 1 / 4 < |a| := not_le.1 fun hle =>
        hxo (bandMap_mem_bandSet f B.width (q := (crossingAngle a, a)) hle)
      rcases lt_abs.1 habs with hpos | hneg
      · obtain ⟨s, hs, he⟩ := exists_between_eq (show a ∈ uIcc (F.top true) (B.height 1) from
          mem_uIcc.2 (Or.inl ⟨by linarith, h1⟩))
        refine Or.inr (Or.inr (Or.inr ⟨.inr (some true), s, hs, ?_⟩))
        refine ((congrArg (F.line true) he).trans (F.line_old true a ?_))
        simp [side]
        constructor <;> linarith [ho.2]
      have hline : F.line false a = P.toPart (B.arc a) := F.line_old false a (by
        simp [side]
        constructor <;> linarith [hz.1])
      rcases le_or_gt a (-1 / 2 - B.edge.piece.a 1) with h | h
      · obtain ⟨s, hs, he⟩ := exists_between_eq
          (show a ∈ uIcc (B.height 0) (-1 / 2 - B.edge.piece.a 1) from
            mem_uIcc.2 (Or.inl ⟨h0, h⟩))
        exact Or.inr (Or.inr (Or.inr ⟨.inr none, s, hs,
          (congrArg (F.line false) he).trans hline⟩))
      rcases lt_trichotomy a (-1 / 2) with h' | h' | h'
      · refine Or.inr (Or.inr (Or.inl ⟨none, (1 : Fin 2), -1 / 2 - a,
          ⟨by linarith, show -1 / 2 - a < B.edge.piece.a 1 by linarith⟩, ?_⟩))
        rw [F.newRayCurve_none 1 ⟨by linarith, by linarith [ha1.2]⟩, ← hline]
        congr 1
        simp
      · refine Or.inr (Or.inl ⟨none, ?_⟩)
        rw [F.newPoint_none_eq, ← hline, h']
      rcases lt_or_ge a (-1 / 2 + B.edge.piece.a 0) with h'' | h''
      · refine Or.inr (Or.inr (Or.inl ⟨none, (0 : Fin 2), a + 1 / 2,
          ⟨by linarith, show a + 1 / 2 < B.edge.piece.a 0 by linarith⟩, ?_⟩))
        rw [F.newRayCurve_none 0 ⟨by linarith, by linarith [ha0.2]⟩, ← hline]
        congr 1
        simp
        ring
      · obtain ⟨s, hs, he⟩ := exists_between_eq
          (show a ∈ uIcc (F.top false) (-1 / 2 + B.edge.piece.a 0) from
            mem_uIcc.2 (Or.inr ⟨h'', by linarith⟩))
        exact Or.inr (Or.inr (Or.inr ⟨.inr (some false), s, hs,
          (congrArg (F.line false) he).trans hline⟩))
    · exact Or.inl ⟨x, hx, rfl, B.cover_old ((F.mem_iff x hxo).1 hy) hz'⟩
  · rcases F.cover y hy ht with ⟨n, rfl⟩ | ⟨n, j, ρ, hρ, rfl⟩ | ⟨σ, s, hs, rfl⟩ |
      ⟨b, a, ⟨ha, -⟩, hle, rfl⟩
    · exact Or.inr (Or.inl ⟨some n, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨some n, j, ρ, hρ, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨.inl σ, s, hs, rfl⟩))
    · obtain ⟨s, hs, he⟩ := exists_between_eq (show a ∈ uIcc (F.lineStart (some b))
          (B.lineStop (some b)) by
        cases b <;> simp [side, lineStart, BandLayout.lineStop] at ha hle ⊢ <;> rw [mem_uIcc]
        · exact Or.inr ⟨by linarith [ha0.2], by linarith⟩
        · exact Or.inl ⟨ha, by linarith [ho.1]⟩)
      exact Or.inr (Or.inr (Or.inr ⟨.inr (some b), s, hs, congrArg (F.line b) he⟩))

omit [RightRigidCategory C] in
theorem newCurve_tail_old (i : B.layout.Site) (τ : F.InnerSeg ⊕ Option Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hm : F.newCurve τ s ∈ P.toPart '' (B.layout.disc i).carrier) :
    ∃ e j, F.newSlot (τ, e) = .inl ⟨i, j⟩ ∧
      ∃ ρ ∈ Icc ((B.layout.piece i).a j) (B.layout.disc i).radius,
      F.newCurve τ s = P.toPart ((B.layout.disc i).rayCurve (B.layout.angle i) j ρ) ∧
      ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc ((B.layout.piece i).a j) ρ,
        F.newCurve τ s' = P.toPart ((B.layout.disc i).rayCurve (B.layout.angle i) j ρ') := by
  obtain ⟨x, hx, hxe⟩ := hm
  rcases τ with σ | o
  · exact absurd hxe.symm (F.disjoint_curve_target σ hs (B.disc_subset i hx))
  have htgt : F.lineSeg o s ∈ P.toPart.target := by
    rw [show F.lineSeg o s = P.toPart x from hxe.symm]
    exact F.mem_target (B.disc_subset i hx)
  obtain ⟨-, hout, hsa, heq⟩ := F.exists_arc_eq o hs htgt
  generalize ha : between (F.lineStart o) (B.lineStop o) s = a at hout hsa heq
  obtain rfl : x = B.arc a := F.eq_of_apply_eq (B.disc_subset i hx) hout (hxe.trans heq)
  have hz := B.height_zero
  have ho := B.height_one
  have hbig : 13 / 16 < |a| := not_le.1 fun hle => disjoint_left.1 (B.free i).2.1 hx
    (bandMap_mem_bandSet f B.width (q := (crossingAngle a, a)) hle)
  have ha0 := edge_a_mem (B := B) 0
  have ha1 := edge_a_mem (B := B) 1
  have hmem := between_mem_uIcc (lo := F.lineStart o) (hi := B.lineStop o) hs
  rw [ha] at hmem
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  obtain ⟨e, ho', hend, hsign⟩ : ∃ e, lineSide o = e ∧
      (F.newSlot (.inr o, e) = .inl (B.layout.ray (B.seg, e)) ∧
        between (F.lineStart o) (B.lineStop o) (level e) = B.height (level e)) ∧
      13 / 16 < side e * a := by
    rcases o with _ | _ | _ <;>
      simp only [lineStart, BandLayout.lineStop, lineSide, Option.getD, if_true,
        Bool.false_eq_true, if_false] at hmem hsa ⊢ <;>
      simp [side] at hsa <;> rcases mem_uIcc.1 hmem with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
      rcases lt_abs.1 hbig with hb | hb <;>
      first
      | (exfalso; linarith [hz.1, hz.2, ho.1, ho.2, ha0.1, ha0.2, ha1.1, ha1.2])
      | exact ⟨false, rfl, ⟨rfl, by simp [between, level]⟩, by simp [side]; linarith⟩
      | exact ⟨true, rfl, ⟨rfl, by simp [between, level]⟩, by simp [side]; linarith⟩
  obtain ⟨hab0, hab1⟩ : B.height 0 ≤ a ∧ a ≤ B.height 1 := by
    rcases o with _ | _ | _ <;> subst ho' <;>
      simp [side, lineSide] at hsign <;>
      simp only [lineStart, BandLayout.lineStop, if_true, Bool.false_eq_true, if_false] at hmem <;>
      rcases mem_uIcc.1 hmem with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
      constructor <;> linarith [hz.1, hz.2, ho.1, ho.2, ha0.1, ha0.2, ha1.1, ha1.2]
  obtain ⟨e', j, hray, hsign', ρ, hρ, hρe, hall⟩ := B.tail_seg i hab0 hab1 hx
  obtain rfl : e' = e := by
    cases e <;> cases e' <;> simp [side] at hsign hsign' ⊢ <;> linarith
  refine ⟨e', j, hend.1.trans (congrArg Sum.inl hray), ρ, hρ, heq.trans (congrArg P.toPart hρe),
    fun s' hs' => ?_⟩
  have hm' := between_mem_uIcc_of_mem (lo := F.lineStart o) (hi := B.lineStop o) hs'
  rw [hend.2, ha] at hm'
  obtain ⟨ρ', hρ', he'⟩ := hall _ hm'
  refine ⟨ρ', hρ', (F.line_old _ _ ?_).trans (congrArg P.toPart he')⟩
  rw [ho']
  rcases mem_uIcc.1 hm' with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;> cases e' <;>
    simp [side, level] at hsign hl hu ⊢ <;> constructor <;> linarith [hz.1, hz.2, ho.1, ho.2]

theorem newCurve_tail (n : Option F.Inner) (τ : F.InnerSeg ⊕ Option Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hm : F.newCurve τ s ∈ (F.newDisc n).carrier) :
    ∃ e j, F.newSlot (τ, e) = .inr ⟨n, j⟩ ∧
      ∃ ρ ∈ Icc ((F.newPiece n).a j) (F.newDisc n).radius,
      F.newCurve τ s = (F.newDisc n).rayCurve (F.newAngle n) j ρ ∧
      ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc ((F.newPiece n).a j) ρ,
        F.newCurve τ s' = (F.newDisc n).rayCurve (F.newAngle n) j ρ' := by
  have hz := B.height_zero
  have ho := B.height_one
  have ha0 := edge_a_mem (B := B) 0
  have ha1 := edge_a_mem (B := B) 1
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  rcases n with _ | n
  · obtain ⟨x, hx, hxe⟩ : F.newCurve τ s ∈ P.toPart '' B.edge.disc.carrier :=
      F.carrier_newDisc_none.subset hm
    have hxo := (edge_carrier_subset hx).1
    rcases τ with σ | o
    · exact absurd hxe.symm (F.disjoint_curve_target σ hs hxo)
    have htgt : F.lineSeg o s ∈ P.toPart.target := by
      rw [show F.lineSeg o s = P.toPart x from hxe.symm]
      exact F.mem_target hxo
    obtain ⟨-, hout, hsa, heq⟩ := F.exists_arc_eq o hs htgt
    generalize ha : between (F.lineStart o) (B.lineStop o) s = a at hout hsa heq
    obtain rfl : x = B.arc a := F.eq_of_apply_eq hxo hout (hxe.trans heq)
    obtain ⟨q, hq, hqe⟩ := B.edge.carrier_subset hx
    obtain ⟨hql, hqu⟩ := abs_le.1 (show |q.2 - -1 / 2| ≤ 1 / 8 from hq.2)
    obtain ⟨hqa, -⟩ := (hf.bandMap_eq_iff B.width_pos (q' := (crossingAngle a, a))
      (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul (abs_le.2 ⟨by linarith, by linarith⟩))
      (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul (by
        obtain ⟨h1, h2⟩ := hsa
        rw [abs_le]
        generalize lineSide o = b at h1 h2
        cases b <;> simp [side] at h1 h2 <;> constructor <;> linarith))).1 hqe
    have hmem := between_mem_uIcc (lo := F.lineStart o) (hi := B.lineStop o) hs
    rw [ha] at hmem
    rw [show q.2 = a from hqa] at hql hqu
    obtain ⟨j, hslot, hside, hh, hrange⟩ : ∃ j : Fin 2, F.newSlot (.inr o, true) = .inr ⟨none, j⟩ ∧
        lineSide o = false ∧
        B.lineStop o = -1 / 2 + (if j = 0 then B.edge.piece.a j else -B.edge.piece.a j) ∧
        ∀ x ∈ uIcc (B.lineStop o) a, ∃ ρ ∈ Icc (B.edge.piece.a j) (1 / 8 : ℝ),
          x = -1 / 2 + (if j = 0 then ρ else -ρ) ∧
          (if j = 0 then x ≤ a else a ≤ x) := by
      rcases o with _ | _ | _
      · refine ⟨1, rfl, rfl, by simp [BandLayout.lineStop, sub_eq_add_neg], fun x hx => ?_⟩
        simp only [lineStart, BandLayout.lineStop] at hmem hx
        rw [uIcc_of_le (by linarith [hz.2, ha1.2] : B.height 0 ≤ -1 / 2 - B.edge.piece.a 1)] at hmem
        rw [uIcc_of_ge hmem.2] at hx
        exact ⟨-1 / 2 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp, by simpa using hx.1⟩
      · refine ⟨0, rfl, rfl, by simp [BandLayout.lineStop], fun x hx => ?_⟩
        simp only [lineStart, BandLayout.lineStop, Bool.false_eq_true, if_false] at hmem hx
        rw [uIcc_of_ge (by linarith [ha0.2] : -1 / 2 + B.edge.piece.a 0 ≤ F.top false)] at hmem
        rw [uIcc_of_le hmem.1] at hx
        exact ⟨x + 1 / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp; ring,
          by simpa using hx.2⟩
      · exfalso
        simp [lineSide, side] at hsa
        linarith [hsa.1]
    obtain ⟨ρ, hρ, hρa, -⟩ := hrange a right_mem_uIcc
    refine ⟨true, j, hslot, ρ, ⟨hρ.1, hρ.2.trans_eq B.edge.radius_eq.symm⟩, ?_,
      fun s' hs' => ?_⟩
    · refine Eq.trans ?_ (F.newRayCurve_none j ⟨(edge_a_mem j).1.le.trans hρ.1, hρ.2⟩).symm
      show F.line (lineSide o) (between _ _ s) = _
      rw [ha, hside, hρa]
    · have hm' := between_mem_uIcc_of_mem (lo := F.lineStart o) (hi := B.lineStop o) hs'
      rw [between_level, if_pos rfl, ha] at hm'
      obtain ⟨ρ', hρ', hρa', hle⟩ := hrange _ hm'
      refine ⟨ρ', ⟨hρ'.1, ?_⟩, ?_⟩
      · rw [hρa', hρa] at hle
        split_ifs at hle <;> linarith
      · refine Eq.trans ?_ (F.newRayCurve_none j ⟨(edge_a_mem j).1.le.trans hρ'.1, hρ'.2⟩).symm
        show F.line (lineSide o) _ = _
        rw [hside, hρa']
  rcases τ with σ | o
  · obtain ⟨e, j, hslot, h⟩ := F.tail n σ s hs hm
    refine ⟨e, j, ?_, h⟩
    show Sum.inr (⟨some (F.slot (σ, e)).1, (F.slot (σ, e)).2⟩ : Σ n, Fin (F.newSize n)) = _
    rw [hslot]
  have hspan := F.between_mem_bandLineSpan o hs
  obtain ⟨j, hexit, ρ, hρ, he, hall⟩ := F.exit_tail n _ _ hspan hm
  rcases o with _ | b
  · refine absurd hm fun hm' => disjoint_left.1 (F.disc_outside n) hm' ?_
    have hmem := between_mem_uIcc (lo := F.lineStart none) (hi := B.lineStop none) hs
    show F.line (lineSide none) _ ∈ P.toPart.target
    simp only [lineStart, BandLayout.lineStop, lineSide, Option.getD] at hmem ⊢
    rw [uIcc_of_le (by linarith [hz.2, ha1.2] : B.height 0 ≤ -1 / 2 - B.edge.piece.a 1)] at hmem
    rw [F.line_old false _ (by simp [side]; constructor <;>
      linarith [hmem.1, hmem.2, hz.1, ha1.1])]
    exact F.mem_target (B.notMem_bandSet_of_abs_lt
      (lt_abs.2 (Or.inr (by linarith [hmem.2, ha1.1])))
      (abs_le.2 ⟨by linarith [hmem.1, hz.1], by linarith [hmem.2, ha1.1]⟩))
  refine ⟨false, j, ?_, ρ, hρ, he, fun s' hs' => hall _ ?_⟩
  · rw [show F.newSlot (.inr (some b), false) =
      .inr ⟨some (F.exit b).1, (F.exit b).2⟩ by cases b <;> rfl]
    rw [show F.exit b = ⟨n, j⟩ from hexit]
  · have hm' := between_mem_uIcc_of_mem (lo := F.lineStart (some b)) (hi := B.lineStop (some b)) hs'
    rwa [between_level, if_neg Bool.false_ne_true] at hm'

/-- **The splice of the figure and the edge into the band layout.** -/
def splice : Layout.Splice B.layout P.toSheetPatch (P.mapCollar B.collar hc) where
  follows := P.follows_mapCollar hc
  carrier := F.carrier
  boundary_subset := F.boundary_subset
  faces := F.faces
  mem_iff i _ x hx := F.mem_iff x (hx.elim (B.region_subset i ·) (B.disc_subset i ·))
  dropped := ∅
  dropped_marks _ h := h.elim
  disc_subset i _ x hx := F.mem_source (B.disc_subset i hx)
  region_subset i _ x hx := F.mem_source (B.region_subset i hx)
  removed := {B.seg}
  kept_ray _ _ _ := notMem_empty _
  kept_subset σ hσ s hs := F.mem_source (B.kept_subset hσ hs)
  kept_mem σ hσ s hs := (F.mem_iff _ (B.kept_subset hσ hs)).2 (B.layout.curve_mem σ hs).1
  NewSite := Option F.Inner
  size := F.newSize
  point := F.newPoint
  disc := F.newDisc
  angle := F.newAngle
  region := F.newRegion
  marks := F.newMarks
  piece := F.newPiece
  centre n := match n with
    | none => rfl
    | some n => F.centre n
  injective_point := F.injective_newPoint
  point_ne n i _ e := by
    have hi : B.layout.point i ∈ B.outside := B.disc_subset i (B.layout.centre i ▸
      (B.layout.disc i).openPart_subset_carrier (B.layout.disc i).centrePt_mem_openPart)
    rcases n with _ | n
    · have hc' := edge_carrier_subset (B.edge.disc.openPart_subset_carrier
        B.edge.disc.centrePt_mem_openPart)
      exact (B.free i).1 (F.eq_of_apply_eq hc'.1 hi e ▸ hc'.2)
    · have h' : F.point n ∈ (F.disc n).carrier :=
        F.centre n ▸ (F.disc n).openPart_subset_carrier (F.disc n).centrePt_mem_openPart
      rw [show F.point n = _ from e] at h'
      exact disjoint_left.1 (F.disc_outside n) h' (F.mem_target hi)
  star n := match n with
    | none => B.edge.star.map P.isSmoothPart (fun _ hx => F.mem_source (edge_carrier_subset hx).1)
        fun x hx => F.mem_iff x (edge_carrier_subset hx).1
    | some n => F.star n
  region_apart n n' hne := by
    have h : ∀ n, Disjoint (P.toPart '' B.edge.disc.openPart) (F.region n) := fun n =>
      disjoint_left.2 fun y ⟨x, hx, hxy⟩ h' => disjoint_left.1 (F.region_outside n) h'
        (hxy ▸ F.mem_target (edge_carrier_subset (B.edge.disc.openPart_subset_carrier hx)).1)
    rcases n with _ | n <;> rcases n' with _ | n'
    exacts [absurd rfl hne, h n', (h n).symm, F.region_apart n n' fun e => hne (congrArg some e)]
  region_apart_old n i _ := by
    rcases n with _ | n
    · refine disjoint_left.2 fun y ⟨x, hx, hxy⟩ ⟨x', hx', hxy'⟩ => ?_
      obtain ⟨h1, h2⟩ := edge_carrier_subset (B.edge.disc.openPart_subset_carrier hx)
      exact disjoint_left.1 (B.free i).2.2 hx'
        (F.eq_of_apply_eq h1 (B.region_subset i hx') (hxy.trans hxy'.symm) ▸ h2)
    · exact disjoint_left.2 fun y h ⟨x, hx, hxy⟩ => disjoint_left.1 (F.region_outside n) h
        (hxy ▸ F.mem_target (B.region_subset i hx))
  bulk_iff b := by
    refine (F.bulk_iff b).trans ⟨fun h n => ?_, fun h n => h (some n)⟩
    rcases n with _ | n
    exacts [by simp [newMarks], h n]
  bulk_unique n n' b h h' := by
    rcases n with _ | n <;> rcases n' with _ | n'
    exacts [rfl, absurd h (by simp [newMarks]), absurd h' (by simp [newMarks]),
      congrArg some (F.bulk_unique n n' b h h')]
  bdry b := .inl ((B.layout.exists_apply_point_eq P b).imp fun i hi => ⟨notMem_empty i, hi⟩)
  NewSeg := F.InnerSeg ⊕ Option Bool
  curve := F.newCurve
  slot := F.newSlot
  slot_injective := F.injective_newSlot
  range_slot := F.range_newSlot.trans (by simp)
  smooth τ := (F.contMDiffOn_newCurve τ).1
  regular τ := (F.contMDiffOn_newCurve τ).2
  injective τ τ' _ hs _ hs' h := F.injective_newCurve τ τ' hs hs' h
  curve_mem τ _ hs :=
    let ⟨h1, _, h3, h4⟩ := F.newCurve_mem τ hs
    ⟨h1, h3, fun i _ => h4 i⟩
  sides τ := .inr fun _ hs hb => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
    (F.newCurve_mem τ hs).2.1 hb
  colour τ hb := absurd hb fun hb => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
    (F.newCurve_mem τ (left_mem_Icc.2 zero_le_one)).2.1 hb
  kept_apart σ hσ s hs := by
    refine ⟨fun τ s' hs' e => F.newCurve_ne_kept τ hs' (B.kept_subset hσ hs)
      (B.curve_notMem_zone hσ hs) e.symm, fun n h => ?_⟩
    rcases n with _ | n
    · obtain ⟨x, hx, hxe⟩ : P.toPart (B.layout.curve σ s) ∈ P.toPart '' B.edge.disc.carrier :=
        F.carrier_newDisc_none.subset h
      exact B.curve_notMem hσ hs
        (F.eq_of_apply_eq (edge_carrier_subset hx).1 (B.kept_subset hσ hs) hxe ▸
          (edge_carrier_subset hx).2)
    · exact disjoint_left.1 (F.disc_outside n) h (F.mem_target (B.kept_subset hσ hs))
  curve_point := F.newCurve_point
  velocity := F.newCurve_velocity
  directed := F.newSlot_directed
  cover y hy := (F.newCurve_cover y hy).imp_left fun ⟨x, hx, hxy, h⟩ =>
    ⟨x, hx, hxy, h.imp (fun ⟨i, hi⟩ => ⟨i, notMem_empty i, hi⟩)
      (Or.imp_left fun ⟨i, hj⟩ => ⟨i, notMem_empty i, hj⟩)⟩
  tail_old i _ τ _ hs hm := F.newCurve_tail_old i τ hs hm
  tail n τ _ hs hm := F.newCurve_tail n τ hs hm

end BandFill

end DefectTQFT.FRS

end
