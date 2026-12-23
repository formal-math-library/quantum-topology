import Canon.HigherFusion.Ribbon.Proofs.BeadExtension
import Canon.HigherFusion.Ribbon.Proofs.RelativeSpreadTube

/-!
# Fillers of spread tubes with beads around tangles with beads

A framed spread tube with a tangle, with colours, heights and widths of zones on the face
hyperplanes of the parameters and a colour and a height with beads on the curves, gives a spread
tube with beads that keeps the data on the curves and on the hyperplanes: colour and height extend
near them, the logarithm of the radius is lowered until at bad points within the radius the height
avoids the middles, and the zones are narrowed until they avoid the bad points.

## Main results

* `HigherFusion.BeadFaceData.exists_filler`: the fillers.
-/

open HigherBord Set Filter
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion

variable {S : Type} {c p : ℕ} {J : Cell}

/-- A width of zones is below a distance when the logarithm is large enough. -/
theorem zoneWidth_lt_of_inv_lt {u d : ℝ} (hd : 0 < d) (h : d⁻¹ - 8 < Real.exp u) :
    zoneWidth u < d :=
  (inv_lt_comm₀ (by positivity) hd).2 (by linarith)

/-- A distance above a width bounds the logarithm from below. -/
theorem inv_sub_lt_exp {u d : ℝ} (h : zoneWidth u < d) : d⁻¹ - 8 < Real.exp u := by
  have := (inv_lt_comm₀ (by positivity) ((zoneWidth_pos u).trans h)).1 h
  linarith

namespace BeadFaceData

variable {a : FramedAlignedSimplex J p} {col : SpacePoint p → Option S}
  {hgt : SpacePoint p → ℝ}

/-- **Fillers of spread tubes with beads.** -/
theorem exists_filler (d : BeadFaceData c a col hgt)
    (h : IsBeadHeight c a.toAlignedSimplex.toTangle.points (fun x => a.tangle.normal (0, x))
      (InIntervals a.tangle.I) col hgt)
    (hrot : a.rot = ContinuousMap.const _ 1) :
    ∃ b : BeadAlignedSimplex S c J p,
      b.toFramedAlignedSimplex.toFramedTangle = a.toFramedTangle ∧
      (∀ z ∈ a.toAlignedSimplex.toTangle.points, b.colour z = col z ∧ b.height z = hgt z) ∧
      (∀ j s, s.1 j = 0 → ∀ t, b.zoneRate t s = d.rate j t s) ∧
      ∀ j z, z.2.1 j = 0 → (z ∈ b.W ↔ z ∈ a.W) ∧ b.φ z = a.φ z ∧ b.δ z = a.δ z ∧
        b.frame z = a.frame z ∧ b.colour z = d.colour j z ∧ b.height z = d.height j z := by
  classical
  set M := a.toAlignedSimplex.toTangle.points
  obtain ⟨OC, C, hOC, hOCW, hDC, hCsome, hCev, hCcol, hCj⟩ := d.exists_colour h
  obtain ⟨OH, H, hOH, -, hDH, hH, hHgt, hHj, hHpos⟩ := d.exists_height h
  let F : Set (ExtSimplex p) := {s | ∃ j, s.1 j = 0}
  have hF : IsClosed F := isClosed_setOf_exists_eq_zero p
  obtain ⟨b₀, hb₀, hb₀O, hb₀W, hb₀F⟩ := exists_framedAligned_shrink a hF (hOC.inter hOH)
    (fun z hz => hOCW hz.1) (fun z hz => ⟨hDC (Or.inl hz), hDH (Or.inl hz)⟩)
    fun z hz hzS => ⟨hDC (Or.inr ⟨hz, hzS⟩), hDH (Or.inr ⟨hz, hzS⟩)⟩
  have hp : b₀.param = a.param := congrArg (fun e => e.toTangleSimplex.param) hb₀
  have ht : b₀.tangle = a.tangle := congrArg (fun e => e.toTangleSimplex.tangle) hb₀
  have hM : b₀.toAlignedSimplex.toTangle.points = M :=
    congrArg (fun e => e.toTangleSimplex.points) hb₀
  let K := J.restrictParam b₀.param
  have hT : IsSpreadTube K b₀.W b₀.φ b₀.δ := b₀.isSpreadTube
  have hWC : ∀ z ∈ b₀.W, z ∈ OC := fun z hz => (hb₀O hz).1
  have hWa : ∀ z ∈ b₀.W, z ∈ a.W := fun z hz => hOCW (hWC z hz)
  have hHW : ContDiffOn ℝ ∞ (fun v => H (spaceRetract v)) (spaceRetract ⁻¹' b₀.W) :=
    hH.mono fun v hv => (hb₀O hv).2
  have hHc : ContinuousOn H b₀.W := continuousOn_of_contDiffOn hHW
  have hWbox : ∀ z ∈ b₀.W, z ∈ boxFamily K.I := fun z hz => (hT.subset hz).1
  -- the slopes, and the bad points
  let slope : ℝ → SpacePoint p → ℝ := fun t z => sliceDeriv H z
    (rowCross (sliceDeriv b₀.φ z - (t • sliceDeriv b₀.δ z).smulRight (b₀.φ z)))
  let Bad : SpacePoint p → Prop := fun z =>
    K.InSlab 2 z ∨ ∃ t ∈ Icc (0 : ℝ) 1, slope t z ≤ 0
  have hslope : ∀ z ∈ b₀.W, ∀ t : ℝ, ContinuousAt (fun q : SpacePoint p × ℝ => slope q.2 q.1)
      (z, t) := fun z hz t => by
    have hn := hT.isOpen.mem_nhds hz
    have h₁ : ContinuousAt (fun q : SpacePoint p × ℝ => sliceDeriv H q.1) (z, t) :=
      ((continuousOn_sliceDeriv hT.isOpen hHW).continuousAt hn).comp' continuousAt_fst
    have h₂ : ContinuousAt (fun q : SpacePoint p × ℝ => sliceDeriv b₀.φ q.1) (z, t) :=
      ((continuousOn_sliceDeriv hT.isOpen hT.smooth).continuousAt hn).comp' continuousAt_fst
    have h₃ : ContinuousAt (fun q : SpacePoint p × ℝ => sliceDeriv b₀.δ q.1) (z, t) :=
      ((continuousOn_sliceDeriv K.isOpen_box hT.smooth_log).continuousAt
        (K.isOpen_box.mem_nhds (hWbox z hz))).comp' continuousAt_fst
    have h₄ : ContinuousAt (fun q : SpacePoint p × ℝ => b₀.φ q.1) (z, t) :=
      (hT.continuousOn.continuousAt hn).comp' continuousAt_fst
    exact h₁.clm_apply (continuous_rowCross.continuousAt.comp'
      (h₂.sub ((isBoundedBilinearMap_smulRight.continuous.continuousAt).comp'
        ((continuousAt_snd.smul h₃).prodMk h₄))))
  have hgood : ∀ z ∈ b₀.W, ¬ Bad z → ∀ᶠ u in 𝓝 z, ¬ Bad u := fun z hz hb => by
    simp only [Bad, not_or, not_exists, not_and, not_le] at hb ⊢
    exact ((K.isClosed_setOf_inSlab 2).isOpen_compl.eventually_mem hb.1).and
      (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        (hslope z hz t).eventually (Ioi_mem_nhds (hb.2 t ht)))
  -- bad points within a radius are closed in the box
  have hclosed : ∀ δ', IsSpreadTube K b₀.W b₀.φ δ' → ∀ z ∈ boxFamily K.I,
      z ∈ closure {u | u ∈ b₀.W ∧ ‖b₀.φ u‖ ≤ Real.exp (δ' u) ∧ Bad u} →
        z ∈ b₀.W ∧ ‖b₀.φ z‖ ≤ Real.exp (δ' z) ∧ Bad z := fun δ' hδ' z hz hcl => by
    obtain ⟨hzW, hle⟩ := hδ'.closed z hz (closure_mono (fun u hu =>
      show u ∈ {y | y ∈ b₀.W ∧ ‖b₀.φ y‖ ≤ Real.exp (δ' y)} from ⟨hu.1, hu.2.1⟩) hcl)
    refine ⟨hzW, hle, by_contra fun hb => ?_⟩
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 hcl _ (hgood z hzW hb)
    exact hu hu'.2.2
  -- on the hyperplanes there are no bad points in the zones
  have hface : ∀ j z, z.2.1 j = 0 → z ∈ b₀.W → ‖b₀.φ z‖ ≤ Real.exp (b₀.δ z) → Bad z →
      ∀ i < c, zoneWidth (zoneAt K (d.rate j) z) < abs (H z - ((i : ℝ) + 1 / 2)) := by
    intro j z hj hz hle hb i hi
    obtain ⟨-, hφ, hδ, -⟩ := hb₀F z ⟨j, hj⟩
    refine lt_of_not_ge fun hge => ?_
    obtain ⟨hs, hsl⟩ := d.zone j z hj (hWa z hz) (by rwa [← hφ, ← hδ]) i hi
      (by rw [← hHj j z (hWa z hz) hj, ← hp]; exact hge)
    rcases hb with hb | ⟨t, ht, hle'⟩
    · exact hs (hp ▸ hb)
    · refine hle'.not_gt ?_
      have e₁ : sliceDeriv H z = sliceDeriv (d.height j) z :=
        sliceDeriv_congr hT.isOpen hz fun u hu hus => hHj j u (hWa u hu) (hus ▸ hj)
      have e₂ : sliceDeriv b₀.δ z = sliceDeriv a.δ z :=
        sliceDeriv_congr isOpen_univ (mem_univ z) fun u _ hus =>
          (hb₀F u ⟨j, hus ▸ hj⟩).2.2.1
      show 0 < sliceDeriv H z _
      rw [e₁, e₂, (hb₀W z hz).2, hφ]
      exact hsl t ht
  -- lowering the logarithm of the radius
  let A : Set (SpacePoint p) :=
    {u | u ∈ b₀.W ∧ ‖b₀.φ u‖ ≤ Real.exp (b₀.δ u) ∧ Bad u ∧ Bead.IsMiddle c (H u)}
  have hAφ : ∀ z ∈ A, b₀.φ z ≠ 0 := by
    rintro z ⟨hz, -, hb, hm⟩ h0
    have hzM : z ∈ M := hM ▸ (b₀.mem_iff (0, z)).2 ⟨hz, h0⟩
    rw [hHgt hzM] at hm
    rcases hb with ⟨i, hi₁, hi₂⟩ | ⟨t, -, hle⟩
    · have hI : b₀.tangle.I = a.tangle.I := congrArg (fun e => e.I) ht
      refine h.not_cut z hzM hm ⟨2, i, ?_, ?_⟩
      · rw [← hI, b₀.tangle_I]
        exact hi₁
      · rw [← hI, b₀.tangle_I]
        exact hi₂
    · refine hle.not_gt (show 0 < sliceDeriv H z _ from ?_)
      rw [h0, (hb₀W z hz).2]
      simpa using hHpos z hzM hm
  obtain ⟨Γ, hΓd, hΓ0, hΓS, hΓA⟩ := exists_lowering (J := K) (A := A) hF
    (fun z hz => hT.subset hz.1)
    (fun z hz hcl => by
      obtain ⟨hzW, hle, hb⟩ := hclosed b₀.δ hT z hz
        (closure_mono (fun u hu => show u ∈ {y | _ ∧ _ ∧ Bad y} from ⟨hu.1, hu.2.1, hu.2.2.1⟩) hcl)
      exact ⟨hzW, hle, hb, closure_minimal (t := {r : ℝ | Bead.IsMiddle c r})
        (by rintro _ ⟨u, hu, rfl⟩; exact hu.2.2.2) (Bead.isClosed_setOf_isMiddle c)
        (((hHc z hzW).mono fun u hu => hu.1).mem_closure_image hcl)⟩)
    (f := fun z => b₀.δ z - Real.log ‖b₀.φ z‖)
    ((hT.continuousOn_log.mono fun z hz => hWbox z hz.1).sub
      ((hT.continuousOn.mono fun z hz => hz.1).norm.log fun z hz =>
        (norm_pos_iff.2 (hAφ z hz)).ne'))
    fun z ⟨hz, hle, hb, i, hi, e⟩ hzS => absurd
      ((zoneWidth_pos _).trans (hface hzS.choose z hzS.choose_spec hz hle hb i hi))
      (by rw [e, sub_self, abs_zero]; exact lt_irrefl _)
  let δ₂ : SpacePoint p → ℝ := fun z => b₀.δ z - Γ (endHeight K z, z.2.1)
  have hT₂ : IsSpreadTube K b₀.W b₀.φ δ₂ := hT.lower hΓd hΓ0
  have hδF : ∀ z, z.2 ∈ F → δ₂ z = b₀.δ z := fun z hz => by
    simp [δ₂, hΓS (endHeight K z, z.2.1) z.2 hz rfl]
  have hle₂ : ∀ z, ‖b₀.φ z‖ ≤ Real.exp (δ₂ z) → ‖b₀.φ z‖ ≤ Real.exp (b₀.δ z) := fun z hz =>
    hz.trans (Real.exp_le_exp.2 (sub_le_self _ (hΓ0 _)))
  let B : Set (SpacePoint p) := {u | u ∈ b₀.W ∧ ‖b₀.φ u‖ ≤ Real.exp (δ₂ u) ∧ Bad u}
  have hBd : ∀ z ∈ B, ∀ i < c, 0 < abs (H z - ((i : ℝ) + 1 / 2)) := by
    rintro z ⟨hz, hle, hb⟩ i hi
    refine abs_pos.2 fun e => ?_
    have hzA : z ∈ A := ⟨hz, hle₂ z hle, hb, i, hi, sub_eq_zero.1 e⟩
    have hlt : b₀.δ z - Real.log ‖b₀.φ z‖ < Γ (endHeight K z, z.2.1) := hΓA z hzA
    refine hle.not_gt ?_
    rw [← Real.exp_log (norm_pos_iff.2 (hAφ z hzA))]
    exact Real.exp_lt_exp.2 (show b₀.δ z - Γ (endHeight K z, z.2.1) < _ by linarith)
  -- the widths
  obtain ⟨OG, G, -, hOGu, hGs, hGv, -⟩ := exists_glued_slope (J := K) (D := univ)
    (E := {z : SpacePoint p | z.2 ∈ F}) (P := ∅) (empty_subset _)
    (fun z => if hz : ∃ j, z.2.1 j = 0 then d.rate hz.choose (z.1 0) z.2 else 0) (fun _ => 0)
    fun z _ => by
      obtain ⟨O, g, hO, hzO, hg, hgj⟩ := exists_localFaceExtension (J := K) (fun _ => univ)
        (fun _ => isOpen_univ) (fun j y => d.rate j (y.1 0) y.2)
        (fun j => ((d.smooth_rate j).comp
          (((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_fst).prodMk contDiff_snd)).contDiffOn)
        (fun i j y hi hj _ _ => d.rate_agree i j y.2 hi hj _) (x := z) fun _ _ => mem_univ _
      refine ⟨O, g, hO, hzO, hg, fun y hy hyE => ?_, fun _ _ hyP => hyP.elim⟩
      have he : ∃ j, y.2.1 j = 0 := hyE
      rw [dif_pos he]
      exact (hgj he.choose y hy he.choose_spec).2
  have hOG : ∀ z : SpacePoint p, z ∈ OG := fun z => hOGu (mem_univ z)
  let g₀ : ℝ → ExtSimplex p → ℝ := fun t s => G (fun _ => t, s)
  have hg₀ : ∀ j s, s.1 j = 0 → ∀ t, g₀ t s = d.rate j t s := fun j s hs t => by
    have he : ∃ i, s.1 i = 0 := ⟨j, hs⟩
    refine (hGv (fun _ => t, s) (hOG _) he).trans ?_
    refine (dif_pos he).trans ?_
    exact d.rate_agree _ j s he.choose_spec hs t
  have hg₀s : ContDiff ℝ ∞ fun v : ℝ × (Fin (p + 1) → ℝ) => g₀ v.1 (retractToSimplex v.2) :=
    contDiffOn_univ.1 ((hGs.mono fun u _ => hOG _).comp
      ((contDiff_pi.2 fun _ : Fin 3 => contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ _ => mem_univ _)
  let L : ℕ → SpacePoint p → ℝ := fun i z => max ((abs (H z - ((i : ℝ) + 1 / 2)))⁻¹ - 8)
    (Real.exp (zoneAt K g₀ z) / 2)
  have hLpos : ∀ i z, 0 < L i z := fun i z =>
    lt_max_of_lt_right (half_pos (Real.exp_pos _))
  have hg₀c : ContinuousOn (zoneAt K g₀) (boxFamily K.I) := by
    refine continuousOn_of_contDiffOn ((hg₀s.comp_contDiffOn (contDiffOn_endHeight.prodMk
      ((contDiff_retractToSimplex _).comp contDiff_snd).contDiffOn)).congr fun v _ => ?_)
    exact congrArg (g₀ _) (retractToSimplex_val (retractToSimplex v.2)).symm
  have key : ∀ i : Fin c, ∃ g : ℝ × (Fin (p + 1) → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, 0 ≤ g z) ∧
      (∀ z, ∀ s ∈ F, s.1 = z.2 → g z = 0) ∧
      ∀ z ∈ B, Real.log (L i z) - zoneAt K g₀ z < g (endHeight K z, z.2.1) := fun i => by
    refine exists_lowering (J := K) (A := B) hF (fun z hz => hT.subset hz.1)
      (fun z hz hcl => hclosed δ₂ hT₂ z hz hcl) ?_ fun z hz hzS => ?_
    · refine ContinuousOn.sub (ContinuousOn.log (ContinuousOn.sup ?_ ?_) fun z _ => (hLpos i z).ne')
        (hg₀c.mono fun z hz => hWbox z hz.1)
      · exact ((((hHc.mono fun z hz => hz.1).sub continuousOn_const).abs).inv₀
          fun z hz => (hBd z hz i i.2).ne').sub continuousOn_const
      · exact (Real.continuous_exp.comp_continuousOn
          (hg₀c.mono fun z hz => hWbox z hz.1)).div_const 2
    · obtain ⟨j, hj⟩ := hzS
      have hw := hface j z hj hz.1 (hle₂ z hz.2.1) hz.2.2 i i.2
      rw [show zoneAt K (d.rate j) z = zoneAt K g₀ z from (hg₀ j z.2 hj _).symm] at hw
      rw [sub_neg, Real.log_lt_iff_lt_exp (hLpos i z)]
      exact max_lt (inv_sub_lt_exp hw) (half_lt_self (Real.exp_pos _))
  choose Γ' hΓ'd hΓ'0 hΓ'S hΓ'B using key
  let rate : ℝ → ExtSimplex p → ℝ := fun t s => g₀ t s + ∑ i : Fin c, Γ' i (t, s.1)
  -- the filler
  let b₁ : FramedAlignedSimplex J p :=
    ⟨⟨⟨b₀.param, b₀.W, b₀.φ, δ₂, hT₂⟩, b₀.tangle, b₀.tangle_I, b₀.mem_iff, b₀.aligned⟩,
      b₀.rot, b₀.frame, b₀.isFrame⟩
  have htube : IsBeadTube c K b₀.W b₀.φ δ₂ (colourOn b₀.W C) (b₀.W.indicator H) rate := by
    refine ⟨fun z => ?_, fun z hz => ?_, fun z hz => indicator_of_notMem hz _,
      hHW.congr fun v hv => indicator_of_mem (s := b₀.W) hv H, ?_, fun z hz hle i hi hzone => ?_⟩
    · by_cases hz : z ∈ b₀.W
      · exact iff_of_true ((congrArg Option.isSome (colourOn_of_mem (M := b₀.W) C hz)).trans
          (hCsome z (hWC z hz))) hz
      · refine iff_of_false (fun h' => ?_) hz
        exact absurd ((congrArg Option.isSome (colourOn_of_notMem (M := b₀.W) C hz)).symm.trans h')
          (by simp)
    · filter_upwards [hT.isOpen.mem_nhds hz, hCev z (hWC z hz)] with u hu he
      exact (colourOn_of_mem _ hu).trans (he.trans (colourOn_of_mem _ hz).symm)
    · exact hg₀s.add (ContDiff.sum fun i _ => (hΓ'd i).comp
        (contDiff_fst.prodMk ((contDiff_retractToSimplex _).comp contDiff_snd)))
    · replace hzone : abs (H z - ((i : ℝ) + 1 / 2)) ≤ zoneWidth (zoneAt K rate z) :=
        (congrArg (fun r : ℝ => abs (r - ((i : ℝ) + 1 / 2))) (indicator_of_mem hz H)).symm.trans_le
          hzone
      have hb : ¬ Bad z := fun hb => by
        have hzB : z ∈ B := ⟨hz, hle, hb⟩
        have hlt : Real.log (L i z) < zoneAt K rate z := by
          have h₁ : Real.log (L i z) - zoneAt K g₀ z < Γ' ⟨i, hi⟩ (endHeight K z, z.2.1) :=
            hΓ'B ⟨i, hi⟩ z hzB
          have h₂ : Γ' ⟨i, hi⟩ (endHeight K z, z.2.1) ≤ ∑ k, Γ' k (endHeight K z, z.2.1) :=
            Finset.single_le_sum (fun k _ => hΓ'0 k _) (Finset.mem_univ _)
          show _ < g₀ (endHeight K z) z.2 + _
          simp only [zoneAt] at h₁
          linarith
        rw [Real.log_lt_iff_lt_exp (hLpos i z)] at hlt
        exact hzone.not_gt
          (zoneWidth_lt_of_inv_lt (hBd z hzB i hi) ((le_max_left _ _).trans_lt hlt))
      simp only [Bad, not_or, not_exists, not_and, not_le] at hb
      refine ⟨hb.1, fun t ht => ?_⟩
      have hd : sliceDeriv δ₂ z = sliceDeriv b₀.δ z :=
        (sliceDeriv_sub_endHeight hT.smooth_log hΓd (hWbox z hz)).trans
          (sub_eq_self.2 ((sliceDeriv_endHeight hΓd (hWbox z hz)).2 hb.1))
      show 0 < sliceDeriv (b₀.W.indicator H) z (rowCross (sliceDeriv b₀.φ z -
        (t • sliceDeriv δ₂ z).smulRight (b₀.φ z)))
      refine (hb.2 t ht).trans_eq ?_
      exact congrArg₂ (fun A D => A (rowCross (sliceDeriv b₀.φ z -
        (t • (D : (Fin 3 → ℝ) →L[ℝ] ℝ)).smulRight (b₀.φ z))))
          (sliceDeriv_indicator hT.isOpen H hz).symm hd.symm
  have hrot' : b₁.rot = ContinuousMap.const _ 1 :=
    (show b₀.rot = a.rot from congrArg (fun e : FramedTangleSimplex J p => e.rot) hb₀).trans hrot
  refine ⟨⟨b₁, hrot', colourOn b₀.W C, b₀.W.indicator H, rate, htube⟩, hb₀, fun z hz => ?_,
    fun j s hs t => ?_, fun j z hj => ?_⟩
  · have hzW : z ∈ b₀.W := ((b₀.mem_iff (0, z)).1 (show ((0, z) : Total 0 3 p) ∈ b₀.tangle.M by
      rw [ht]; exact hz)).1
    exact ⟨(colourOn_of_mem _ hzW).trans (hCcol hz), (indicator_of_mem hzW _).trans (hHgt hz)⟩
  · show g₀ t s + ∑ i : Fin c, Γ' i (t, s.1) = _
    rw [Finset.sum_eq_zero fun i _ => hΓ'S i (t, s.1) s ⟨j, hs⟩ rfl, add_zero, hg₀ j s hs t]
  · obtain ⟨hW, hφ, hδ, hfr⟩ := hb₀F z ⟨j, hj⟩
    refine ⟨hW, hφ, (hδF z ⟨j, hj⟩).trans hδ, hfr, ?_, ?_⟩
    · by_cases hz : z ∈ b₀.W
      · exact (colourOn_of_mem _ hz).trans (hCj j z (hW.1 hz) hj)
      · exact (colourOn_of_notMem _ hz).trans (Option.not_isSome_iff_eq_none.1 fun hs =>
          hz (hW.2 ((d.isSome_iff j z hj).1 hs))).symm
    · by_cases hz : z ∈ b₀.W
      · exact (indicator_of_mem hz _).trans (hHj j z (hW.1 hz) hj)
      · exact (indicator_of_notMem hz _).trans
          (d.height_eq_zero j z hj fun h => hz (hW.2 h)).symm

end BeadFaceData

end HigherFusion

end
