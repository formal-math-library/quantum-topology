import Canon.HigherFusion.Ribbon.Proofs.BeadCrossing
import Canon.HigherFusion.Ribbon.Proofs.BeadFaces
import Canon.HigherFusion.Ribbon.Proofs.BeadSpace
import Canon.HigherFusion.Ribbon.Proofs.SliceEquation
import Canon.HigherFusion.Ribbon.Proofs.TangleNormalField
import Canon.HigherFusion.Ribbon.Proofs.BeadShrink

/-!
# Colours and heights near curves with beads and their faces

Around the curves of a framed spread tube with a tangle, and on its part over the face hyperplanes
of the parameters, a colour and a height with beads on the curves and compatible colours and
heights on the hyperplanes extend to a colour and a height on a neighbourhood, increasing at the
beads along the rescaled coordinates.

## Main definitions

* `HigherFusion.BeadFaceData`: colours, heights and widths of zones on the hyperplanes.

## Main results

* `HigherFusion.BeadFaceData.exists_colour`, `HigherFusion.BeadFaceData.exists_height`: the
  extensions.
-/

open HigherBord Set Filter
open scoped ContDiff Topology
open HigherFusion.Ribbon (spaceCoord continuous_spaceCoord)

noncomputable section

namespace HigherFusion

variable {S : Type} {c p : ℕ} {J : Cell}

/-- The face hyperplanes of the parameters form a closed set. -/
theorem isClosed_hyperplane (j : Fin (p + 1)) : IsClosed {z : SpacePoint p | z.2.1 j = 0} :=
  isClosed_eq ((continuous_apply j).comp' (continuous_subtype_val.comp' continuous_snd))
    continuous_const

/-- Functions that agree near a point in its slice have the same derivative there. -/
theorem sliceDeriv_congr {O : Set (SpacePoint p)} (hO : IsOpen O) {z : SpacePoint p} (hz : z ∈ O)
    {f g : SpacePoint p → ℝ} (h : ∀ y ∈ O, y.2 = z.2 → f y = g y) :
    sliceDeriv f z = sliceDeriv g z := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds
    (show z.1 ∈ (fun u => (u, z.2)) ⁻¹' O from hz)] with u hu
  exact h (u, z.2) hu rfl

/-- Colours, heights and widths of zones with beads on the face hyperplanes of a framed spread
tube with a tangle, with the colour `col` and the height `hgt` on the curves. -/
structure BeadFaceData (c : ℕ) (a : FramedAlignedSimplex J p) (col : SpacePoint p → Option S)
    (hgt : SpacePoint p → ℝ) where
  /-- Open sets around the parts of the tube over the hyperplanes. -/
  U : Fin (p + 1) → Set (SpacePoint p)
  /-- The colours. -/
  colour : Fin (p + 1) → SpacePoint p → Option S
  /-- The heights. -/
  height : Fin (p + 1) → SpacePoint p → ℝ
  /-- The logarithms of the widths of the zones. -/
  rate : Fin (p + 1) → ℝ → ExtSimplex p → ℝ
  isOpen : ∀ j, IsOpen (U j)
  mem_iff : ∀ j z, z.2.1 j = 0 → (z ∈ U j ↔ z ∈ a.W)
  isSome_iff : ∀ j z, z.2.1 j = 0 → ((colour j z).isSome ↔ z ∈ a.W)
  colour_eventually : ∀ j, ∀ z ∈ U j, ∀ᶠ u in 𝓝 z, colour j u = colour j z
  height_eq_zero : ∀ j z, z.2.1 j = 0 → z ∉ a.W → height j z = 0
  smooth_height : ∀ j,
    ContDiffOn ℝ ∞ (fun v => height j (spaceRetract v)) (spaceRetract ⁻¹' U j)
  smooth_rate : ∀ j,
    ContDiff ℝ ∞ fun v : ℝ × (Fin (p + 1) → ℝ) => rate j v.1 (retractToSimplex v.2)
  agree : ∀ i j z, z.2.1 i = 0 → z.2.1 j = 0 → colour i z = colour j z ∧ height i z = height j z
  rate_agree : ∀ i j (s : ExtSimplex p), s.1 i = 0 → s.1 j = 0 → ∀ t, rate i t s = rate j t s
  on_points : ∀ j, ∀ z ∈ a.toAlignedSimplex.toTangle.points, z.2.1 j = 0 →
    colour j z = col z ∧ height j z = hgt z
  zone : ∀ j z, z.2.1 j = 0 → z ∈ a.W → ‖a.φ z‖ ≤ Real.exp (a.δ z) → ∀ i < c,
    abs (height j z - ((i : ℝ) + 1 / 2)) ≤
        zoneWidth (zoneAt (J.restrictParam a.param) (rate j) z) →
      ¬ (J.restrictParam a.param).InSlab 2 z ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        0 < sliceDeriv (height j) z
          (rowCross (sliceDeriv a.φ z - (t • sliceDeriv a.δ z).smulRight (a.φ z)))

namespace BeadFaceData

variable {a : FramedAlignedSimplex J p} {col : SpacePoint p → Option S}
  {hgt : SpacePoint p → ℝ} (d : BeadFaceData c a col hgt)
  (h : IsBeadHeight c a.toAlignedSimplex.toTangle.points (fun x => a.tangle.normal (0, x))
    (InIntervals a.tangle.I) col hgt)
include d

/-- The curves and the part of the tube over the hyperplanes. -/
def base (_ : BeadFaceData c a col hgt) : Set (SpacePoint p) :=
  a.toAlignedSimplex.toTangle.points ∪ {z | z ∈ a.W ∧ ∃ j, z.2.1 j = 0}

/-- The curves and the part over the hyperplanes lie in the tube. -/
theorem base_subset : d.base ⊆ a.W := by
  rintro z (hz | hz)
  · exact a.toAlignedSimplex.mem_of_mem_points hz
  · exact hz.1

include h

/-- **The colour extends.** -/
theorem exists_colour : ∃ (O : Set (SpacePoint p)) (C : SpacePoint p → Option S),
    IsOpen O ∧ O ⊆ a.W ∧ d.base ⊆ O ∧ (∀ z ∈ O, (C z).isSome) ∧
      (∀ z ∈ O, ∀ᶠ u in 𝓝 z, C u = C z) ∧ EqOn C col a.toAlignedSimplex.toTangle.points ∧
      ∀ j, ∀ z ∈ a.W, z.2.1 j = 0 → C z = d.colour j z := by
  classical
  set M := a.toAlignedSimplex.toTangle.points
  let f : SpacePoint p → Option S := fun z =>
    if z ∈ M then col z else if hz : ∃ j, z.2.1 j = 0 then d.colour hz.choose z else none
  have hfM : ∀ z ∈ M, f z = col z := fun z hz => if_pos hz
  have hfj : ∀ j z, z.2.1 j = 0 → f z = d.colour j z := fun j z hz => by
    by_cases hM : z ∈ M
    · exact (hfM z hM).trans (d.on_points j z hM hz).1.symm
    · have he : ∃ j, z.2.1 j = 0 := ⟨j, hz⟩
      simp only [f, if_neg hM, dif_pos he]
      exact (d.agree _ j z he.choose_spec hz).1
  have hf : ∀ x ∈ d.base, ∀ᶠ u in 𝓝[d.base] x, f u = f x := fun x hx => by
    have hxW := d.base_subset hx
    have h₁ : ∀ᶠ u in 𝓝[M] x, f u = f x := by
      by_cases hcl : x ∈ closure M
      · have hxM := a.toAlignedSimplex.mem_points_of_mem_closure (a.isSpreadTube.subset hxW).1 hcl
        filter_upwards [h.colour_eventually x hxM, self_mem_nhdsWithin] with u hu hu'
        rw [hfM u hu', hfM x hxM, hu]
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
        exact eventually_bot
    have h₂ : ∀ᶠ u in 𝓝 x, ∀ j, u.2.1 j = 0 → f u = f x := eventually_all.2 fun j => by
      by_cases hj : x.2.1 j = 0
      · filter_upwards [d.colour_eventually j x ((d.mem_iff j x hj).2 hxW)] with u hu hu'
        rw [hfj j u hu', hfj j x hj, hu]
      · filter_upwards [(isClosed_hyperplane j).isOpen_compl.mem_nhds hj] with u hu hu'
        exact absurd hu' hu
    rw [base, nhdsWithin_union, eventually_sup]
    refine ⟨h₁, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h₂, self_mem_nhdsWithin] with u hu hu'
    obtain ⟨j, hj⟩ := hu'.2
    exact hu j hj
  obtain ⟨O, g, hO, hDO, hgf, hg⟩ := exists_locallyConstant_extension f hf
  refine ⟨O ∩ a.W ∩ {z | (g z).isSome}, g, ?_, fun z hz => hz.1.2, fun z hz => ⟨⟨hDO hz,
    d.base_subset hz⟩, show (g z).isSome = true from ?_⟩, fun z hz => hz.2,
    fun z hz => hg z hz.1.1, fun z hz => (hgf (Or.inl hz)).trans (hfM z hz),
    fun j z hz hj => (hgf (Or.inr ⟨hz, j, hj⟩)).trans (hfj j z hj)⟩
  · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [(hO.inter a.isSpreadTube.isOpen).mem_nhds hz.1, hg z hz.1.1] with u hu he
    exact ⟨hu, show (g u).isSome = true from he ▸ hz.2⟩
  · rcases hz with hz | ⟨hzW, j, hj⟩
    · rw [hgf (Or.inl hz), hfM z hz]
      exact (h.isSome_iff z).2 hz
    · rw [hgf (Or.inr ⟨hzW, j, hj⟩), hfj j z hj]
      exact (d.isSome_iff j z hj).2 hzW

/-- **The height extends**, increasing at the beads. -/
theorem exists_height : ∃ (O : Set (SpacePoint p)) (H : SpacePoint p → ℝ),
    IsOpen O ∧ O ⊆ a.W ∧ d.base ⊆ O ∧
      ContDiffOn ℝ ∞ (fun v => H (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
      EqOn H hgt a.toAlignedSimplex.toTangle.points ∧
      (∀ j, ∀ z ∈ a.W, z.2.1 j = 0 → H z = d.height j z) ∧
      ∀ z ∈ a.toAlignedSimplex.toTangle.points, Bead.IsMiddle c (hgt z) →
        0 < sliceDeriv H z (rowCross (sliceDeriv a.φ z)) := by
  classical
  set M := a.toAlignedSimplex.toTangle.points
  let K := J.restrictParam a.param
  let v : SpacePoint p → ℝ := fun z =>
    if z ∈ M then hgt z else if hz : ∃ j, z.2.1 j = 0 then d.height hz.choose z else 0
  have hvM : ∀ z ∈ M, v z = hgt z := fun z hz => if_pos hz
  have hvj : ∀ j z, z.2.1 j = 0 → v z = d.height j z := fun j z hz => by
    by_cases hM : z ∈ M
    · exact (hvM z hM).trans (d.on_points j z hM hz).2.symm
    · have he : ∃ j, z.2.1 j = 0 := ⟨j, hz⟩
      simp only [v, if_neg hM, dif_pos he]
      exact (d.agree _ j z he.choose_spec hz).2
  obtain ⟨Oy, Hy, hOy, hMOy, hHy, hHyM, hpos⟩ := h.exists_smooth
  let P : Set (SpacePoint p) := {z | z ∈ M ∧ Bead.IsMiddle c (hgt z)}
  let w : SpacePoint p → Fin 3 → ℝ := fun z => rowCross (sliceDeriv a.φ z)
  have hMW : M ⊆ a.W := fun z hz => a.toAlignedSimplex.mem_of_mem_points hz
  have hwc : ContinuousOn w a.W := continuous_rowCross.comp_continuousOn
    (continuousOn_sliceDeriv a.isSpreadTube.isOpen a.isSpreadTube.smooth)
  -- a local function with the values on the hyperplanes
  have hloc : ∀ z ∈ a.W, ∃ (O : Set (SpacePoint p)) (g : SpacePoint p → ℝ), IsOpen O ∧ z ∈ O ∧
      O ⊆ a.W ∧ ContDiffOn ℝ ∞ (fun u => g (spaceRetract u)) (spaceRetract ⁻¹' O) ∧
      ∀ j, ∀ y ∈ O, y.2.1 j = 0 → g y = d.height j y := fun z hz => by
    obtain ⟨O, g, hO, hzO, hg, hgj⟩ := exists_localFaceExtension (J := K) d.U d.isOpen d.height
      d.smooth_height (fun i j y hi hj _ _ => (d.agree i j y hi hj).2)
      fun j hj => (d.mem_iff j z hj).2 hz
    exact ⟨O ∩ a.W, g, hO.inter a.isSpreadTube.isOpen, ⟨hzO, hz⟩, inter_subset_right,
      hg.mono fun u hu => hu.1, fun j y hy hj => (hgj j y hy.1 hj).2⟩
  -- near points of the curves the function is also right on them and increases at the beads
  have hcur : ∀ z ∈ M, ∃ (O : Set (SpacePoint p)) (f : SpacePoint p → ℝ), IsOpen O ∧ z ∈ O ∧
      ContDiffOn ℝ ∞ (fun u => f (spaceRetract u)) (spaceRetract ⁻¹' O) ∧
      (∀ y ∈ O, y ∈ d.base → f y = v y) ∧ ∀ y ∈ O, y ∈ P → 0 < sliceDeriv f y (w y) := by
    intro z hz
    have hpos' : Bead.IsMiddle c (hgt z) → 0 < sliceDeriv Hy z (w z) := fun hm =>
      AreAligned.apply_rowCross_pos (a.aligned _ hz) (hpos z hz hm)
    obtain ⟨OB, B, hOB, hzB, hBW, hB, hBj⟩ := hloc z (hMW hz)
    obtain ⟨-, -, Oπ, π, -, -, -, hOπ, hzπ, hπs, -, -, hπ⟩ := Ribbon.exists_straightening (J := K)
      (M := M) (Ribbon.isFamily_curvePoints (J := K) a.tangle a.tangle_I) hz
    let q : SpacePoint p → SpacePoint p := fun y => (π (spaceCoord y), y.2)
    have hqc : ContinuousOn q (spaceCoord ⁻¹' Oπ) :=
      (hπs.continuousOn.comp (continuous_spaceCoord p).continuousOn fun y hy => hy).prodMk
        continuous_snd.continuousOn
    have hqz : q z = z := Prod.ext ((hπ z hzπ).2 hz) rfl
    let O₁ : Set (SpacePoint p) :=
      (OB ∩ Oy) ∩ ((spaceCoord ⁻¹' Oπ) ∩ q ⁻¹' (OB ∩ Oy))
    have hO₁ : IsOpen O₁ := (hOB.inter hOy).inter (hqc.isOpen_inter_preimage
      (hOπ.preimage (continuous_spaceCoord p)) (hOB.inter hOy))
    have hzO₁ : z ∈ O₁ :=
      ⟨⟨hzB, hMOy hz⟩, hzπ, show q z ∈ OB ∩ Oy by rw [hqz]; exact ⟨hzB, hMOy hz⟩⟩
    let f : SpacePoint p → ℝ := fun y => B y + (Hy (q y) - B (q y))
    have hret : ∀ y : SpacePoint p, spaceRetract (spaceCoord y) = y := fun y => by
      simp [spaceRetract, retractToSimplex_val]
    have hq : ContDiffOn ℝ ∞ (fun u => spaceCoord (q (spaceRetract u))) (spaceRetract ⁻¹' O₁) := by
      have hc : ContDiff ℝ ∞ fun u : (Fin 3 → ℝ) × (Fin (p + 1) → ℝ) =>
          spaceCoord (spaceRetract u) :=
        contDiff_fst.prodMk ((contDiff_retractToSimplex p).comp contDiff_snd)
      exact ((hπs.comp (s := spaceRetract ⁻¹' O₁) hc.contDiffOn fun u hu => hu.2.1).prodMk
        ((contDiff_retractToSimplex p).comp contDiff_snd).contDiffOn :)
    have hfs : ContDiffOn ℝ ∞ (fun u => f (spaceRetract u)) (spaceRetract ⁻¹' O₁) := by
      have hmaps : ∀ u ∈ spaceRetract ⁻¹' O₁,
          spaceRetract (spaceCoord (q (spaceRetract u))) ∈ OB ∩ Oy := fun u hu => by
        rw [hret]
        exact hu.2.2
      have hH := hHy.comp hq fun u hu => (hmaps u hu).2
      have hB' := hB.comp hq fun u hu => (hmaps u hu).1
      refine ((hB.mono fun u hu => hu.1.1).add (hH.sub hB')).congr fun u _ => ?_
      simp only [f, Function.comp_def, hret]
    have hfv : ∀ y ∈ O₁, y ∈ d.base → f y = v y := by
      intro y hy hyD
      rcases hyD with hyM | ⟨-, j, hj⟩
      · have hqy : q y = y := Prod.ext ((hπ y hy.2.1).2 hyM) rfl
        simp only [f, hqy, add_sub_cancel, hvM y hyM]
        exact hHyM hyM
      · have hqM : q y ∈ M := (hπ y hy.2.1).1
        simp only [f, hvj j y hj, hBj j y hy.1.1 hj, hHyM hqM]
        rw [hBj j (q y) hy.2.2.1 hj, (d.on_points j (q y) hqM hj).2, sub_self, add_zero]
    by_cases hface : ∃ j, z.2.1 j = 0
    · obtain ⟨j, hj⟩ := hface
      have hcs : ContinuousOn (fun y => sliceDeriv f y (w y)) O₁ :=
        (continuousOn_sliceDeriv hO₁ hfs).clm_apply (hwc.mono fun y hy => hBW hy.1.1)
      let O₂ : Set (SpacePoint p) := O₁ ∩ (fun y => sliceDeriv f y (w y)) ⁻¹' Ioi 0 ∪
        O₁ ∩ (fun y => Hy y) ⁻¹' {r | Bead.IsMiddle c r}ᶜ
      have hsub : O₂ ⊆ O₁ := union_subset inter_subset_left inter_subset_left
      refine ⟨O₂, f, (hcs.isOpen_inter_preimage hO₁ isOpen_Ioi).union
        (((continuousOn_of_contDiffOn hHy).mono fun y hy => hy.1.2).isOpen_inter_preimage hO₁
          (Bead.isClosed_setOf_isMiddle c).isOpen_compl), ?_, hfs.mono fun u hu => hsub hu,
        fun y hy => hfv y (hsub hy), fun y hy hyP => ?_⟩
      · by_cases hm : Bead.IsMiddle c (hgt z)
        · refine Or.inl ⟨hzO₁, show 0 < sliceDeriv f z (w z) from ?_⟩
          have he : sliceDeriv f z = sliceDeriv (d.height j) z := sliceDeriv_congr
            (hO₁) hzO₁ fun y hy hys => by
              have hj' : y.2.1 j = 0 := hys ▸ hj
              exact (hfv y hy (Or.inr ⟨hBW hy.1.1, j, hj'⟩)).trans (hvj j y hj')
          obtain ⟨i, hi, e⟩ := hm
          have hφ : a.φ z = 0 := ((a.mem_iff (0, z)).1 hz).2
          have hzone := (d.zone j z hj (hMW hz) (by rw [hφ, norm_zero]; exact (Real.exp_pos _).le)
            i hi (by rw [(d.on_points j z hz hj).2, e, sub_self, abs_zero]
                     exact (zoneWidth_pos _).le)).2 0 ⟨le_rfl, zero_le_one⟩
          rw [hφ] at hzone
          rw [he]
          simpa [w] using hzone
        · exact Or.inr ⟨hzO₁, show ¬ Bead.IsMiddle c (Hy z) by rwa [hHyM hz]⟩
      · rcases hy with hy | hy
        · exact hy.2
        · exact absurd (show Bead.IsMiddle c (Hy y) by rw [hHyM hyP.1]; exact hyP.2) hy.2
    · let O₂ : Set (SpacePoint p) := (Oy ∩ a.W) ∩ ⋂ j, {y : SpacePoint p | y.2.1 j = 0}ᶜ
      refine ⟨O₂, Hy, (hOy.inter a.isSpreadTube.isOpen).inter
          (isOpen_iInter_of_finite fun j => (isClosed_hyperplane j).isOpen_compl),
        ⟨⟨hMOy hz, hMW hz⟩, mem_iInter.2 fun j hj => hface ⟨j, hj⟩⟩,
        hHy.mono fun u hu => hu.1.1, fun y hy hyD => ?_, fun y _ hyP => ?_⟩
      · rcases hyD with hyM | ⟨-, j, hj⟩
        · rw [hvM y hyM]
          exact hHyM hyM
        · exact absurd hj (mem_iInter.1 hy.2 j)
      · exact AreAligned.apply_rowCross_pos (a.aligned _ hyP.1) (hpos y hyP.1 hyP.2)
  -- gluing
  obtain ⟨O, H, hO, hDO, hH, hHv, hHw⟩ := exists_glued_slope (J := K) (D := d.base) (E := d.base)
    (P := P) (fun y hy => Or.inl hy.1) v w fun z hz => by
      by_cases hzM : z ∈ M
      · exact hcur z hzM
      · obtain ⟨OB, B, hOB, hzB, hBW, hB, hBj⟩ := hloc z (d.base_subset hz)
        refine ⟨OB ∩ (closure M)ᶜ, B, hOB.inter isClosed_closure.isOpen_compl,
          ⟨hzB, fun hcl => hzM (a.toAlignedSimplex.mem_points_of_mem_closure
            (a.isSpreadTube.subset (hBW hzB)).1 hcl)⟩, hB.mono fun u hu => hu.1,
          fun y hy hyD => ?_, fun y hy hyP => absurd (subset_closure hyP.1) hy.2⟩
        rcases hyD with hyM | ⟨-, j, hj⟩
        · exact absurd (subset_closure hyM) hy.2
        · rw [hvj j y hj]
          exact hBj j y hy.1 hj
  refine ⟨O ∩ a.W, H, hO.inter a.isSpreadTube.isOpen, inter_subset_right,
    fun z hz => ⟨hDO hz, d.base_subset hz⟩, hH.mono fun u hu => hu.1,
    fun z hz => (hHv z (hDO (Or.inl hz)) (Or.inl hz)).trans (hvM z hz),
    fun j z hz hj => (hHv z (hDO (Or.inr ⟨hz, j, hj⟩)) (Or.inr ⟨hz, j, hj⟩)).trans (hvj j z hj),
    fun z hz hm => hHw z (hDO (Or.inl hz)) ⟨hz, hm⟩⟩

end BeadFaceData

end HigherFusion

end
