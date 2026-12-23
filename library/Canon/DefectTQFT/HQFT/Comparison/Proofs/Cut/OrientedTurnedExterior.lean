/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Lift
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.OrientedExterior
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Turned

/-!
# Systems of cut turned books on exteriors are oriented

Some middle flip of the turned layering passes near the outer circle of the page, outside the strip
of the strands.  So a system on an exterior with the tetrahedra of the cut turned book is oriented
as soon as the cut book lies over the turned disc of the binding there.

## Main results

* `FieldTheoryResults.CutOrientation.binding_mem_complement`: outside the strip the disc misses the link.
* `FieldTheoryResults.CutOrientation.isOriented_exterior_turned`: orientation of the system of a cut turned
  book on an exterior.
-/

open Set Function Filter Module CategoryTheory TensorCat
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutOrientation

open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookFlips bookLayering turnedLayering)
open SurgeryHQFT (Filling SurgeryPresentation drawnPoint spacePoint)
open FurtherProofs.HQFTComparison (ExteriorData)

/-- Over every point inside the square lies an inner point of the tetrahedron. -/
theorem exists_pos_proj_eq (ρ : Equiv.Perm (Fin 4)) (r : Ratios) {x : Square}
    (hx : x ∈ innerSquare) : ∃ y, (∀ i, 0 < y i) ∧ proj ρ r y = x := by
  obtain ⟨h₁, h₂, h₃⟩ := exists_proj_eq ρ r x ⟨1 / 2, by norm_num, by norm_num⟩
  have hμ : 0 < 1 - |x.1.1| - |x.1.2| := by
    have h : |x.1.1| + |x.1.2| < 1 := hx
    linarith
  set y := lift ρ r x ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨y, fun i => ?_, h₁⟩
  obtain ⟨a, rfl⟩ := ρ.surjective i
  rw [← coeff_mul_scaled ρ r y a]
  refine mul_pos (r.pos a) ?_
  have hl : 0 < lowWeight ρ r y := by rw [h₂]; exact mul_pos (by norm_num) hμ
  have hh : 0 < highWeight ρ r y := by rw [h₃]; exact mul_pos (by norm_num) hμ
  fin_cases a
  exacts [hl.trans_le (min_le_left _ _), hh.trans_le (min_le_left _ _),
    hl.trans_le (min_le_right _ _), hh.trans_le (min_le_right _ _)]

/-- Along a fibre over the quadrilateral of a flip the height rises with the level. -/
theorem cellHeight_lt {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y}
    (L : Layering Y U μ) (k : Fin L.flips) {a b : stdSimplex ℝ (Fin 4)}
    (ha : proj (L.order k) (L.ratios k) a ∈ innerSquare)
    (e : proj (L.order k) (L.ratios k) a = proj (L.order k) (L.ratios k) b)
    (hl : level (L.order k) a < level (L.order k) b) : L.cellHeight k a < L.cellHeight k b := by
  show (L.cellHeight k a : ℝ) < L.cellHeight k b
  set p := L.quad k (proj (L.order k) (L.ratios k) a) with hp
  have hgap : L.height k p < L.height (k + 1) p :=
    (L.height_lt_succ_iff k p (L.quad_mem k _ ha)).2 ⟨_, ha, rfl⟩
  have hb : L.quad k (proj (L.order k) (L.ratios k) b) = p := by rw [hp, e]
  show L.height k p + level (L.order k) a * (L.height (k + 1) p - L.height k p) <
    L.height k (L.quad k (proj (L.order k) (L.ratios k) b)) + level (L.order k) b *
      (L.height (k + 1) (L.quad k (proj (L.order k) (L.ratios k) b)) -
        L.height k (L.quad k (proj (L.order k) (L.ratios k) b)))
  rw [hb]
  nlinarith

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling S φ} (Q : SurgeryPresentation P)

/-- Outside the strip of the strands the turned disc misses the surgery link. -/
theorem binding_mem_complement {q : ℂ} (hq : ‖q + 9‖ < Q.slots + 9) (hbox : q ∉ box Q.slots)
    (θ : ℝ) : binding Q.slots (q, θ) ∈ Q.link.toSphere.complement := by
  rw [binding_eq_stereoInv (stretchDen_ne_zero hq), Knot.Link.mem_complement]
  intro c u e
  set N := (Function.minimalPeriod (Braid.strandPerm Q.word) (Q.componentSlot c) : ℝ) * u
  change Knot.stereoInv (Q.link c u) = _ at e
  have e' := Knot.stereoInv_injective e
  rw [Q.link_eq c u, spacePoint] at e'
  set z := drawnPoint Q.word (Q.componentSlot c) N with hz
  have hr : 0 ≤ z.re ∧ z.re ≤ (Q.slots : ℝ) - 1 := Braid.strand_re_mem _ _ _
  have hi : |z.im| ≤ 1 / 2 := Braid.strand_abs_im_le _ _ _
  obtain ⟨hp, -⟩ := Braid.ClosedBraid.cyl_eq_cyl
    (show 0 < (Braid.ClosedBraid.pagePos Q.slots z).1 by
      simp only [Braid.ClosedBraid.pagePos]; linarith [hr.2])
    (show 0 < (Braid.ClosedBraid.pagePos Q.slots (stretch Q.slots q)).1 by
      simp only [Braid.ClosedBraid.pagePos]; linarith [re_stretch_lt hq]) e'
  simp only [Braid.ClosedBraid.pagePos, Prod.mk.injEq] at hp
  have hs : stretch Q.slots q = z := Complex.ext (by linarith [hp.1]) (by linarith [hp.2])
  exact stretch_notMem_box hq hbox
    (hs ▸ ⟨by linarith [hr.1], by linarith [hr.2], by linarith⟩)

/-- **The system of a cut turned book on an exterior is oriented**: the tetrahedra of its middle
flips are among those of the system with their signs, and near the outer point `n` of the page the
cut book lies over the turned disc of the binding, at the squeezed times. -/
theorem isOriented_exterior_turned (D : ExteriorData P) [ConnectedSpace D.cob.W]
    {U : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W)} {R : Set (page Q.slots)}
    {d : C(page Q.slots, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
    (j : range ((cutQuot Q.word R).comp
      ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))) → D.cob.W)
    (hU : ∀ i : Fin (bookLayering Q.word).flips, ∃ u : Fin U.card,
      let i' : Fin (turnedLayering Q.word).flips :=
        Fin.natAdd (Q.slots + 1) (Fin.castAdd (Q.slots + 1) i)
      U.positive u = (turnedLayering Q.word).positive i' ∧
        ∀ z, U.cell u z = j (cutBookMap Q.word R d (bookSchedule Q.word).isotopy
          ((turnedLayering Q.word).quad i' (proj ((turnedLayering Q.word).order i')
            ((turnedLayering Q.word).ratios i') z), (turnedLayering Q.word).cellHeight i' z)))
    {Out : Set ℂ} (hOut : IsOpen Out) (hn : (Q.slots : ℂ) ∈ Out)
    (hj : ∀ (p : page Q.slots) (t : Icc (0 : ℝ) 1),
      ((bookSchedule Q.word).isotopy (t, p) : ℂ) ∈ Out →
      (bookSchedule Q.word).isotopy (t, p) ∈ innerPage Q.slots →
      D.place (j (cutBookMap Q.word R d (bookSchedule Q.word).isotopy (p, t))) =
        Q.surgery (binding Q.slots (((bookSchedule Q.word).isotopy (t, p) : ℂ),
          2 * Real.pi *
            (timeLift Q.word d ((bookSchedule Q.word).isotopy (t, p), t)).2))) :
    U.IsOriented D.cob.orientation.toOrientation := by
  set hr := bookSchedule Q.word
  -- a point of the region
  set Far : Set ℂ := Out ∩ {q | q.re < -1 ∨ (Q.slots : ℝ) - 1 / 2 < q.re ∨ 1 < |q.im|}
  have hFar : IsOpen Far := hOut.inter
    (((isOpen_lt Complex.continuous_re continuous_const).union
      ((isOpen_lt continuous_const Complex.continuous_re).union
        (isOpen_lt continuous_const Complex.continuous_im.abs))))
  set A : Set (page Q.slots) := {p | ∀ t, (hr.isotopy (t, p) : ℂ) ∈ Far}
  have hA : IsOpen A := by
    have e : Aᶜ = Prod.snd ''
        ((fun x : Icc (0 : ℝ) 1 × page Q.slots => (hr.isotopy x : ℂ)) ⁻¹' Farᶜ) := by
      ext p
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, mem_image, Prod.exists, mem_preimage]
      exact ⟨fun ⟨t, ht⟩ => ⟨t, p, ht, rfl⟩, fun ⟨t, _, ht, e⟩ => ⟨t, e ▸ ht⟩⟩
    rw [← isClosed_compl_iff, e]
    exact isClosedMap_snd_of_compactSpace _
      (hFar.isClosed_compl.preimage (continuous_subtype_val.comp (map_continuous hr.isotopy)))
  have hout : (Q.slots : ℂ) ∈ page Q.slots := by
    refine ⟨le_of_eq ?_, fun i => ?_⟩
    · rw [show ((Q.slots : ℂ) + 9) = (((Q.slots : ℝ) + 9 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    · have hi : (i.val : ℝ) + 1 ≤ Q.slots := by exact_mod_cast i.isLt
      rw [show ((Q.slots : ℂ) - i.val) = (((Q.slots : ℝ) - i.val : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  have hne : (A ∩ innerPage Q.slots).Nonempty := by
    refine dense_pageInterior.inter_open_nonempty A hA ⟨⟨_, hout⟩, fun t => ?_⟩
    rw [hr.isFixedIsotopy_isotopy.fixed t ⟨_, hout⟩ (fun h => h.1.ne ?_)]
    · refine ⟨hn, Or.inr (Or.inl ?_)⟩
      simp
    · show ‖(Q.slots : ℂ) + 9‖ = Q.slots + 9
      rw [show ((Q.slots : ℂ) + 9) = (((Q.slots : ℝ) + 9 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
  obtain ⟨p, hpA, hp⟩ := hne
  obtain ⟨i, x₀, hx₀, hxp⟩ := (bookLayering Q.word).exists_mem_quad hp
  obtain ⟨u, hpos, hcell⟩ := hU i
  set L := turnedLayering Q.word
  set i' : Fin L.flips := Fin.natAdd (Q.slots + 1) (Fin.castAdd (Q.slots + 1) i)
  have hquad : L.quad i' = hr.quad i := by
    simp only [L, i', turnedLayering, Layering.FirstFlips.layering, Layering.FirstFlips.flipQuad,
      Fin.addCases_right, Fin.addCases_left]
    rfl
  have hord : L.order i' = (bookFlips Q.word)[i.1].order := by
    simp only [L, i', turnedLayering, Layering.FirstFlips.layering, Layering.FirstFlips.flipOrder,
      Fin.addCases_right, Fin.addCases_left]
    rfl
  have hrat : L.ratios i' = hr.ratios i := by
    simp only [L, i', turnedLayering, Layering.FirstFlips.layering, Layering.FirstFlips.flipRatios,
      Fin.addCases_right, Fin.addCases_left]
    rfl
  have hsign : L.positive i' = (bookFlips Q.word)[i.1].positive := by
    simp only [L, i', turnedLayering, Layering.FirstFlips.layering,
      Layering.FirstFlips.flipPositive,
      Fin.addCases_right, Fin.addCases_left]
    rfl
  obtain ⟨y, hy, hyx⟩ := exists_pos_proj_eq (bookFlips Q.word)[i.1].order (hr.ratios i) hx₀
  have hyp : hr.quad i (proj (bookFlips Q.word)[i.1].order (hr.ratios i) y) = p := by
    rw [hyx]
    exact hxp
  set q : stdSimplex ℝ (Fin 4) → page Q.slots := fun z => hr.isotopy (L.cellHeight i' z,
    hr.quad i (proj (bookFlips Q.word)[i.1].order (hr.ratios i) z)) with hqdef
  have hqy : (q y : ℂ) ∈ Far ∧ q y ∈ innerPage Q.slots := by
    rw [hqdef]
    simp only [hyp]
    exact ⟨hpA _, (hr.isFixedIsotopy_isotopy.mem_innerPage_iff _ _).2 hp⟩
  have hc : ∀ z, proj (bookFlips Q.word)[i.1].order (hr.ratios i) z ∈ innerSquare →
      ContinuousAt (L.cellHeight i') z := fun z hz => by
    refine L.continuousAt_cellHeight ((isOpen_pageInterior Q.slots).preimage
      continuous_subtype_val) i' ?_
    rw [hquad, hord, hrat]
    exact hr.quad_mem i hz
  refine isOriented_exterior Q D (i := i) (u := u) (hpos.trans hsign) hy (c := L.cellHeight i') hc
    (fun a b ha e hl => cellHeight_lt L i' (by rwa [hord, hrat]) (by rwa [hord, hrat])
      (by rwa [hord]))
    ⟨fun v => (timeLift Q.word d v).2, continuous_snd.comp (map_continuous _)⟩
    (fun v a b hab => ?_) q (fun _ => rfl) (fun m => ?_)
    (binding_mem_complement Q hqy.2.1 (fun hb => ?_) _) ?_
  · show (timeLift Q.word d (v, a)).2 < (timeLift Q.word d (v, b)).2
    show ((timeLift Q.word d (v, a)).2 : ℝ) < ((timeLift Q.word d (v, b)).2 : ℝ)
    rw [timeLift_snd Q.word hd, timeLift_snd Q.word hd]
    have h₁ := (hd v).2
    have h₂ := (hd (pageMonodromy Q.word v)).2
    have hab' : (a : ℝ) < b := hab
    dsimp only
    nlinarith
  · have hm : (m.val : ℝ) + 1 ≤ Q.slots := by exact_mod_cast m.isLt
    rcases hqy.1.2 with h | h | h
    · refine lt_of_lt_of_le ?_ ((Complex.abs_re_le_norm _).trans_eq rfl)
      rw [Complex.sub_re, Complex.natCast_re, lt_abs]
      right
      linarith [(Nat.cast_nonneg m.val : (0 : ℝ) ≤ m.val)]
    · refine lt_of_lt_of_le ?_ ((Complex.abs_re_le_norm _).trans_eq rfl)
      rw [Complex.sub_re, Complex.natCast_re, lt_abs]
      left
      linarith
    · refine lt_of_lt_of_le ?_ ((Complex.abs_im_le_norm _).trans_eq rfl)
      rw [Complex.sub_im, Complex.natCast_im, sub_zero]
      linarith
  · rcases hqy.1.2 with h | h | h <;> linarith [hb.1, hb.2.1, hb.2.2]
  have hqc : ContinuousAt q y :=
    (map_continuous hr.isotopy).continuousAt.comp ((hc y (proj_mem_innerSquare_of_pos hy)).prodMk
      ((hr.quad i).continuous.comp (continuous_proj _ _)).continuousAt)
  filter_upwards [hqc.eventually_mem (((hOut.preimage continuous_subtype_val).inter
    ((isOpen_pageInterior Q.slots).preimage continuous_subtype_val)).mem_nhds ⟨hqy.1.1, hqy.2⟩)]
    with z hz
  rw [hcell z, hquad, hord, hrat]
  exact hj _ _ hz.1 hz.2

end FieldTheoryResults.CutOrientation

end
