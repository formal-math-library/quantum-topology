/-
The network of a two-point disc is carried where the arc is.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.ArcNet
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Network
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.PlanarFigure
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry

/-!
# The drawing of a two-point disc is carried

Outside the part `|x| ≤ 1/2`, `|y| ≤ 11/40` of the disc, the network of a two-point disc and the
straight arc have one figure: the two segments of the vertical diameter up to the insertions.
Carrying being local, a double that carries the arc carries the network.

## Main definitions

* `DefectTQFT.FRS.TwoPointDisc.columnBox`: that part of the plane.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.agreeOn_discNet`: one figure outside it.
* `DefectTQFT.FRS.TwoPointDisc.exists_isCarried_discNet`: the network is carried.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR DefectTQFT.TwoPointDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

/-- The column `|x| ≤ 1/2`, `|y| ≤ 11/40`. -/
def columnBox : Set (ℝ × ℝ) :=
  Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(11 / 40)) (11 / 40)

theorem mem_columnBox_of_abs {p : ℝ × ℝ} (hx : |p.1| ≤ 1 / 2) (hy : |p.2| ≤ 11 / 40) :
    p ∈ columnBox :=
  ⟨abs_le.1 hx, abs_le.1 hy⟩

/-- The curves of the column lie in it. -/
theorem stroke_capParam_mem_columnBox (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    stroke capParam i s ∈ columnBox := by
  obtain ⟨hx, -, hy⟩ := stroke_cap_bounds i hs
  refine mem_columnBox_of_abs hx.le ?_
  by_cases h : (i = 0 ∨ i = 1) ∧ s = 0
  · obtain ⟨rfl | rfl, rfl⟩ := h
    · rw [(stroke_zero capParam_mem_Icc.1).1, sqrt_radiusSq_capParam]
      norm_num
    · rw [(stroke_zero capParam_mem_Icc.1).2.1, sqrt_radiusSq_capParam]
      norm_num
  · exact (hy h).le

theorem squarePt_mem_columnBox (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    squarePt c q ∈ columnBox := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := squarePt_bounds (c := c) hq
  rcases fin_two_eq c with rfl | rfl <;> simp [squareHeight] at h3 h4 <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem arcSquare_mem_columnBox {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : arcSquare δ q ∈ columnBox := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  obtain ⟨d1, d2⟩ := hδ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [arcSquare] <;> nlinarith

theorem not_mem_columnBox_pole (b : Bool) : ((0 : ℝ), side b) ∉ columnBox := by
  rintro ⟨-, h1, h2⟩
  cases b <;> simp [side] at h1 h2 <;> linarith

variable {C : Type u}

theorem fst_mem_of_tagged {g : ℝ → ℝ × ℝ} {X : C} {z : (ℝ × ℝ) × (ℝ × ℝ) × C} {S : Set (ℝ × ℝ)}
    (hz : z ∈ tagged g X) (h : MapsTo g (Icc 0 1) S) : z.1 ∈ S := by
  obtain ⟨s, hs, a, -, rfl⟩ := hz
  exact h hs

/-- Outside the column the drawing is the two segments of the diameter. -/
theorem mem_tagged_stroke_iff (o : Fin 4 → C) {z : (ℝ × ℝ) × (ℝ × ℝ) × C}
    (hz : z.1 ∉ columnBox) :
    z ∈ ⋃ r, tagged (stroke 1 r) (o r) ↔
      z ∈ tagged (vseg 1 (11 / 40)) (o 0) ∪ tagged (vseg (-1) (-(11 / 40))) (o 1) := by
  have hin : ∀ i X, z ∉ tagged (stroke capParam i) X := fun i X h =>
    hz (fst_mem_of_tagged h fun s hs => stroke_capParam_mem_columnBox i hs)
  have e0 : z ∈ tagged (stroke 1 0) (o 0) ↔ z ∈ tagged (vseg 1 (11 / 40)) (o 0) := by
    rw [show stroke 1 0 = legPt 1 true by simp [stroke], tagged_stroke,
      show legPt capParam true = stroke capParam 0 by simp [stroke]]
    exact or_iff_left (hin 0 (o 0))
  have e1 : z ∈ tagged (stroke 1 1) (o 1) ↔ z ∈ tagged (vseg (-1) (-(11 / 40))) (o 1) := by
    rw [show stroke 1 1 = legPt 1 false by simp [stroke], tagged_stroke,
      show legPt capParam false = stroke capParam 1 by simp [stroke]]
    exact or_iff_left (hin 1 (o 1))
  rw [mem_iUnion, mem_union, ← e0, ← e1]
  refine ⟨fun ⟨r, h⟩ => ?_, fun h => h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩⟩
  rcases fin_four_eq r with rfl | rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd ((show stroke 1 2 = stroke capParam 2 by simp [stroke]) ▸ h) (hin 2 _)
  · exact absurd ((show stroke 1 3 = stroke capParam 3 by simp [stroke]) ▸ h) (hin 3 _)

/-- Outside the column the arc is the two segments of the diameter. -/
theorem mem_tagged_arcLeg_iff (o : Fin 2 → C) {z : (ℝ × ℝ) × (ℝ × ℝ) × C}
    (hz : z.1 ∉ columnBox) :
    z ∈ ⋃ r, tagged (arcLeg r) (o r) ↔
      z ∈ tagged (vseg 1 (11 / 40)) (o 0) ∪ tagged (vseg (-1) (-(11 / 40))) (o 1) := by
  have key : ∀ (r : Fin 2) (a b m : ℝ) (X : C), arcLeg r = vseg a b →
      (a < m ∧ m < b ∨ b < m ∧ m < a) → |m| ≤ 11 / 40 → |b| ≤ 11 / 40 →
      (z ∈ tagged (arcLeg r) X ↔ z ∈ tagged (vseg a m) X) := by
    intro r a b m X hr h hm hb
    rw [hr, tagged_vseg_union h]
    refine or_iff_left fun hmem => hz (fst_mem_of_tagged hmem fun s hs => ?_)
    refine mem_columnBox_of_abs (by norm_num [vseg]) ?_
    exact abs_le.2 ⟨by simp only [vseg]; nlinarith [hs.1, hs.2, abs_le.1 hm, abs_le.1 hb],
      by simp only [vseg]; nlinarith [hs.1, hs.2, abs_le.1 hm, abs_le.1 hb]⟩
  have e0 := key 0 1 (1 / 4) (11 / 40) (o 0)
    (funext fun s => Prod.ext rfl (by simp [arcLeg, vseg]; ring))
    (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  have e1 := key 1 (-1) (-(1 / 4)) (-(11 / 40)) (o 1)
    (funext fun s => Prod.ext rfl (by simp [arcLeg, vseg]; ring))
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  rw [mem_iUnion, mem_union, ← e0, ← e1, Fin.exists_fin_two]

variable {k : Type w} [Semiring k] [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

/-- The network of the disc and the arc have one figure outside the column. -/
theorem agreeOn_discNet (D : Double T.sheet) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (f : U ⟶ U'ᘁ) :
    Network.AgreeOn D.height T.discNet (T.arcNet hδ f) (T.coord ⁻¹' columnBox)ᶜ := by
  have hd := T.strandFigure_drawn D T.discNet (stroke 1) (contDiff_stroke one_pos) mapsTo_stroke
    (fun _ _ => rfl) fun _ _ => rfl
  have ha := T.strandFigure_drawn D (T.arcNet hδ f) arcLeg contDiff_arcLeg mapsTo_arcLeg
    (fun _ _ => rfl) fun _ _ => rfl
  refine ⟨Set.ext fun z => ?_, ?_⟩
  · simp only [hd, ha, mem_ofPred_eq, sliceLift]
    refine and_congr_left fun hzK => exists₃_congr fun p w Y => ?_
    constructor <;> rintro ⟨hP, hin, b, hb, c, rfl⟩
    all_goals
      have hp : p ∉ columnBox := fun hp => hzK (by
        show T.coord (T.pt p) ∈ columnBox
        rwa [T.coord_pt hin.le])
      refine ⟨?_, hin, b, hb, c, rfl⟩
    · exact (mem_tagged_arcLeg_iff ![U, U'] hp).2
        ((mem_tagged_stroke_iff ![U, U', N.X, M.X] hp).1 hP)
    · exact (mem_tagged_stroke_iff ![U, U', N.X, M.X] hp).2
        ((mem_tagged_arcLeg_iff ![U, U'] hp).1 hP)
  · refine (eq_empty_of_forall_notMem ?_).trans (eq_empty_of_forall_notMem ?_).symm
    all_goals
      rintro w ⟨⟨c, -, ρ, hρ, -⟩, q, hq⟩
      refine hq ?_
      rw [hρ q]
    · show T.coord (T.pt (squarePt c (ρ q))) ∈ columnBox
      rw [T.coord_pt (mapsTo_squarePt c (ρ q).2)]
      exact squarePt_mem_columnBox c (ρ q).2
    · show T.coord (T.pt (arcSquare δ (ρ q))) ∈ columnBox
      rw [T.coord_pt (arcSquare_interior hδ (ρ q).2).le]
      exact arcSquare_mem_columnBox hδ (ρ q).2

/-- **The network of a two-point disc is carried** where the straight arc is. -/
theorem exists_isCarried_discNet {D : Double T.sheet} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {f : U ⟶ U'ᘁ} {B : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hB : IsCarried D (T.arcNet hδ f) B) : ∃ M', IsCarried D T.discNet M' := by
  have hL : (1 : ℝ) ∈ Icc (1 / 25 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  refine exists_isCarried_of_agreeOn hB (K := T.coord ⁻¹' columnBox)
    ((isClosed_Icc.prod isClosed_Icc).preimage T.coord_smooth.continuous)
    (T.agreeOn_discNet D hδ f) (fun r s hs => ?_) (fun r s hs hfree => ?_) (fun b hb => ?_)
    (fun m hm => ?_) fun r s _ _ => HasSmoothFramingAt.of_vertical Filter.univ_mem fun _ _ => rfl
  · exact (zero_pow two_ne_zero).trans_le (D.isBoundaryDefining.nonneg _)
  · refine (T.height_pos_iff D (mapsTo_stroke r hs)).2 ((stroke_mem hL r hs).2 ?_)
    by_contra hc
    simp only [lt_irrefl, false_or, not_or, not_not] at hc
    exact hfree false ((isFree_discGraph r false).2 ⟨not_le.1 hc.2, rfl⟩) hc.1
  · obtain ⟨r, e⟩ := b
    obtain ⟨hr, rfl⟩ := (isFree_discGraph r e).1 hb
    obtain ⟨a0, a1, -, -⟩ := stroke_zero (L := 1) (by norm_num)
    obtain ⟨b, hb⟩ : ∃ b, stroke 1 r 0 = ((0 : ℝ), side b) := by
      rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> simp at hr
      · exact ⟨true, a0.trans (by simp [radiusSq, side])⟩
      · exact ⟨false, a1.trans (by simp [radiusSq, side])⟩
    have hmem : ((0 : ℝ), side b) ∈ unitDisc := hb ▸ mapsTo_stroke r ⟨le_rfl, zero_le_one⟩
    refine ⟨fun h => not_mem_columnBox_pole b ?_, ?_⟩
    · rw [← T.coord_pt hmem, ← hb]
      exact h
    · show (0 : ℝ) ^ 2 = D.height (T.pt (stroke 1 r 0))
      refine (zero_pow two_ne_zero).trans ((D.isBoundaryDefining.eq_zero_iff _).2 ?_).symm
      rw [T.mem_boundary_iff, hb, T.coord_pt hmem]
      cases b <;> simp [side]
  · have h := D.marks_over m hm
    intro hK
    rcases h with ⟨i, -⟩ | ⟨i, hi⟩
    · exact T.isEmpty_bulk.false i
    · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective i
      rw [mem_preimage, ← hi, (T.bdry_pole b).1] at hK
      exact not_mem_columnBox_pole b hK

end DefectTQFT.FRS.TwoPointDisc

end
