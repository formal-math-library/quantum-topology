/-
The lines near the ends and over the slots in a figure that reads the layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Shown
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RayLines

/-!
# The lines of the strands

Near its end the leg towards an end of the cylinder runs over the rest place of its strand, so in
the frame of a figure that reads the layers it is the line over that place, in some parameter, and
is framed along the page.  Over a slot the line is straight in the band of times of the frame.

This file is a lemma library.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.ReadsLayers.endLine_shown`: the line over a triangle.
* `FurtherProofs.Orbifold.slotLine_shown`: the line over a slot.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open CategoryTheory
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ} {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀} {S : LayerSeparation P d w₁ w₂ σ}
  {C : Type u} [Category.{v} C]
  {R : ℝ → ℝ × ℝ → ℝ × ℝ} {hc : IsBandLevel g μ cl}
  {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C} {T : C} {fin : ℝ}

/-- A signed distance short of one half from the middle is at a time inside the unit interval. -/
theorem mem_Ioo_of_sheetTime {c : Bool} {z : ℝ} (h₀ : 0 < fin)
    (hz : sheetTime c z ∈ Ico fin (1 / 2)) : z ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := hz
  cases c <;> simp [sheetTime, outward] at h₁ h₂ <;> constructor <;> linarith

/-- **The line over a triangle near the ends**: the leg towards the end shows it there. -/
theorem LayerSeparation.ReadsLayers.endLine_shown (h : S.ReadsLayers (R 1) hc Φ F T fin)
    (sl : Fin g → C) (x : RegionIndex g) (c : Bool)
    (hcol : regionFactor T sl (.inl x) =
      (T, (layerPositive x c == DualModel.isUpper (freshLeg x)) == c))
    (hΦ : ∀ z ∈ Ioo (0 : ℝ) 1,
      let q := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))
      ContDiffAt ℝ ∞ Φ (q.1, q.2, z) ∧ (Φ (q.1, q.2, z)).2.2 = z ∧
        (∀ w, (fderiv ℝ Φ (q.1, q.2, z) w).2.2 = w.2.2) ∧
        |(Φ (q.1, q.2, z)).2.1 - rayPlace (.inl x)| < rayGap g ∧
        0 < (fderiv ℝ Φ (q.1, q.2, z)
          (1, frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)), 0)).1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (ht₂ : t₂ < 1)
    (hleg : ∀ t ∈ Ioo t₁ 1,
      let a := (layerTetrahedron hδ hK x c, freshLeg x)
      let q := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))
      1 / 2 ≤ S.legHeight a t ∧ S.legHeight a t < 1 ∧
      0 < outward c * (deriv (S.legView (R 1) hc a) t).2.2 ∧
      ((S.legView id hc a t).1, (S.legView id hc a t).2.1) = q ∧
      ∃ k > (0 : ℝ), ∃ m : ℝ,
        fderiv ℝ (fun p => frameRead N id hc
            (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p))))
          (DualModel.leg (freshLeg x) t) (DualModel.legFraming (freshLeg x) t) -
            m • deriv (S.legView id hc a) t =
          k • (1, frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)), 0))
    (hend : Tendsto
      (fun t => (S.legView (R 1) hc (layerTetrahedron hδ hK x c, freshLeg x) t).2.2) (𝓝[<] 1)
      (𝓝 (1 / 2 + outward c * (1 / 2))))
    (hfin : sheetTime c (S.legView (R 1) hc (layerTetrahedron hδ hK x c, freshLeg x) t₂).2.2 = fin)
    (hfin₀ : 0 < fin) :
    let q := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))
    let line := fun z => Φ (q.1, q.2, z)
    ShowsThread F (regionFactor T sl (.inl x)) line {z | sheetTime c z ∈ Ico fin (1 / 2)} ∧
      (∀ z, sheetTime c z ∈ Ico fin (1 / 2) → |(line z).2.1 - rayPlace (.inl x)| < rayGap g) ∧
      ∀ t ∈ Ico t₂ 1,
        let y := frameRead N id hc (S.move (P.legPlace (layerTetrahedron hδ hK x c, freshLeg x) t))
        sheetTime c y.2.2 ∈ Ico fin (1 / 2) ∧ Φ y = line y.2.2 := by
  intro q line
  set a := (layerTetrahedron hδ hK x c, freshLeg x)
  set τ : ℝ → ℝ := fun t => (S.legView (R 1) hc a t).2.2
  set dir : ℝ × ℝ × ℝ := (1, frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)), 0)
  have hplace : ∀ t ∈ Ioo t₁ 1, S.legView id hc a t = (q.1, q.2, τ t) := fun t hm => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hleg t hm).2.2.2.1
    exact Prod.ext h₁ (Prod.ext h₂ rfl)
  -- the time rises away from the middle
  have hτ : ∀ t ∈ Ioo t₁ 1, HasDerivAt τ (deriv τ t) t ∧ 0 < outward c * deriv τ t := by
    intro t hm
    have h₀ := (hleg t hm).2.2.1
    have hd : DifferentiableAt ℝ (S.legView (R 1) hc a) t := by
      by_contra hn
      rw [deriv_zero_of_not_differentiableAt hn] at h₀
      simp at h₀
    have h' := hd.hasDerivAt.hasFDerivAt.snd.snd.hasDerivAt
    refine ⟨h'.differentiableAt.hasDerivAt, ?_⟩
    rw [h'.deriv]
    simpa using h₀
  have hmono : StrictMonoOn (fun t => sheetTime c (τ t)) (Ioo t₁ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t hm => (((hτ t hm).1.continuousAt.sub continuousAt_const).const_mul
        _).continuousWithinAt) fun t hm => ?_
    rw [interior_Ioo] at hm
    exact (hτ t hm).2.trans_le (((hτ t hm).1.sub_const _).const_mul _).deriv.ge
  have hlim : Tendsto (fun t => sheetTime c (τ t)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    refine ((hend.sub_const (1 / 2)).const_mul (outward c)).trans ?_
    cases c <;> simp [outward]
  have hrange : ∀ t ∈ Ico t₂ 1, sheetTime c (τ t) ∈ Ico fin (1 / 2) := fun t hm => by
    refine ⟨hfin ▸ hmono.monotoneOn ⟨ht, ht₂⟩ ⟨ht.trans_le hm.1, hm.2⟩ hm.1, ?_⟩
    obtain ⟨t', h', h''⟩ := exists_between hm.2
    refine (hmono ⟨ht.trans_le hm.1, hm.2⟩ ⟨by linarith [hm.1, ht], h''⟩ h').trans_le
      (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsLT h''] with r hr
    exact hmono.monotoneOn ⟨by linarith [hm.1, ht], h''⟩ ⟨by linarith [hm.1, hr.1, ht], hr.2⟩
      hr.1.le
  -- every time of the band is met
  have hmeet : ∀ z, sheetTime c z ∈ Ico fin (1 / 2) → ∃ t ∈ Ico t₂ 1, τ t = z := fun z hz => by
    obtain ⟨T₀, hT, hT₀⟩ := (hlim.eventually (eventually_gt_nhds hz.2)).and
      (Ioo_mem_nhdsLT ht₂) |>.exists
    obtain ⟨t, hm, e⟩ := intermediate_value_Icc hT₀.1.le
      (fun t hm => (((hτ t ⟨ht.trans_le hm.1, hm.2.trans_lt hT₀.2⟩).1.continuousAt.sub
        continuousAt_const).const_mul _).continuousWithinAt)
      (show sheetTime c z ∈ Icc (sheetTime c (τ t₂)) (sheetTime c (τ T₀)) from
        ⟨hfin.le.trans hz.1, hT.le⟩)
    refine ⟨t, ⟨hm.1, hm.2.trans_lt hT₀.2⟩, ?_⟩
    simp only [sheetTime, Pi.sub_apply] at e
    linarith [mul_left_cancel₀ (show outward c ≠ 0 by cases c <;> simp [outward]) e]
  refine ⟨⟨fun z hz => ?_, fun z hz => (hΦ z (mem_Ioo_of_sheetTime hfin₀ hz)).2.1⟩,
    fun z hz => (hΦ z (mem_Ioo_of_sheetTime hfin₀ hz)).2.2.2.1, fun t hm => ⟨hrange t hm,
      congrArg Φ (hplace t ⟨ht.trans_le hm.1, hm.2⟩)⟩⟩
  obtain ⟨t, hm, rfl⟩ := hmeet z hz
  have hm' : t ∈ Ioo t₁ 1 := ⟨ht.trans_le hm.1, hm.2⟩
  have h01 : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hm.1], hm.2⟩
  obtain ⟨hsmooth, -, hthird, -, hfirst⟩ := hΦ _ (mem_Ioo_of_sheetTime hfin₀ hz)
  obtain ⟨hlo, hhi, -, -, k, hk, m, hframe⟩ := hleg t hm'
  set DΦ := fderiv ℝ Φ (q.1, q.2, τ t)
  have hvert : HasDerivAt (fun z : ℝ => (q.1, q.2, z)) ((0, 0, 1) : ℝ × ℝ × ℝ) (τ t) :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hline : HasDerivAt line (DΦ (0, 0, 1)) (τ t) :=
    (hsmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hvert
  have hev : S.legView id hc a =ᶠ[𝓝 t] fun s => (q.1, q.2, τ s) := by
    filter_upwards [Ioo_mem_nhds hm'.1 hm'.2] with s hs using hplace s hs
  have hy : HasDerivAt (S.legView id hc a) (deriv τ t • ((0, 0, 1) : ℝ × ℝ × ℝ)) t :=
    (hvert.scomp t (hτ t hm').1).congr_of_eventuallyEq hev
  have hγ : HasDerivAt (fun s => Φ (S.legView id hc a s)) (deriv τ t • DΦ (0, 0, 1)) t :=
    (hline.scomp t (hτ t hm').1).congr_of_eventuallyEq (hev.mono fun s hs => congrArg Φ hs)
  set G := fun p => frameRead N id hc
    (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)))
  have hG₀ : G (DualModel.leg (freshLeg x) t) = S.legView id hc a t := by
    rw [LayerSeparation.legView, P.legPlace_of_le a hm.2.le]
    rfl
  have hG : DifferentiableAt ℝ G (DualModel.leg (freshLeg x) t) := by
    have hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move (P.map
        ((doubleCollar hδ hK).chart a.1 (DualModel.leg a.2 t))))).1 : ℝ) < 1 := by
      rwa [LayerSeparation.legHeight, P.legPlace_of_le a hm.2.le] at hhi
    exact ((((contMDiffAt_frameRead_id hK hc hz).comp
      (P.map ((doubleCollar hδ hK).chart a.1 (DualModel.leg a.2 t)))
        S.move.contMDiff.contMDiffAt).comp (DualModel.leg a.2 t)
          (P.contMDiffAt_chart a h01)).contDiffAt).differentiableAt (by simp)
  have hview : IsToViewer (DΦ (0, 0, 1)) (DΦ dir) := fun e => by
    have h₃ : (DΦ dir).2.2 = 0 := hthird _
    rw [hthird, h₃] at e
    have h₂ : (DΦ dir).2.1 = 0 := by simpa using e
    simp only [Diagram.viewerPart, h₂, h₃, hthird]
    simp
    positivity
  refine ⟨?_, fun e₂ => ?_, DΦ dir, ?_, ?_⟩
  · exact hsmooth.comp (τ t)
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  · rw [hline.deriv] at e₂
    have := congrArg Prod.snd e₂
    rw [hthird] at this
    simp at this
  · rw [hline.deriv]
    exact hview
  -- the member of the figure
  have hpos := (hτ t hm').2
  have hmem := h.mem a t h01 hlo hhi (1 / (outward c * deriv τ t)) (by positivity) (1 / k)
    (by positivity) (-(m / k))
  have hDG : fderiv ℝ (fun p => Φ (G p)) (DualModel.leg (freshLeg x) t)
      (DualModel.legFraming (freshLeg x) t) =
        k • DΦ dir + m • (deriv τ t • DΦ (0, 0, 1)) := by
    have hΦ' : DifferentiableAt ℝ Φ (G (DualModel.leg (freshLeg x) t)) := by
      rw [hG₀, hplace t hm']
      exact hsmooth.differentiableAt (by simp)
    rw [← comp_def Φ G, fderiv_comp _ hΦ' hG, ContinuousLinearMap.comp_apply,
      eq_add_of_sub_eq hframe, hy.deriv, hG₀, hplace t hm', map_add, map_smul, map_smul, map_smul]
  simp only [a, positive_layerTetrahedron] at hmem
  change (Φ (S.legView id hc a t), _ • deriv (fun s => Φ (S.legView id hc a s)) t,
    (1 / k) • fderiv ℝ (fun p => Φ (G p)) (DualModel.leg (freshLeg x) t)
      (DualModel.legFraming (freshLeg x) t) +
        -(m / k) • deriv (fun s => Φ (S.legView id hc a s)) t, T) ∈ F.1 at hmem
  rw [hDG, hγ.deriv, hplace t hm', smul_add, smul_smul (1 / k) k, one_div_mul_cancel hk.ne',
    one_smul, smul_smul (1 / k) m,
    show 1 / k * m = m / k from one_div_mul_eq_div k m, neg_smul, add_neg_cancel_right,
    smul_smul] at hmem
  rw [hcol, hline.deriv, outward_beq]
  convert hmem using 4
  have hne : deriv τ t ≠ 0 := right_ne_zero_of_mul hpos.ne'
  generalize (layerPositive x c == DualModel.isUpper (freshLeg x)) = o
  cases c <;> cases o <;> simp [outward] <;> field_simp

/-- **The lines over the slots**: in the band they are straight, beyond it the frame shows them. -/
theorem slotLine_shown (sl : Fin g → C) (k : Fin g) (hfin : fin ∈ Ioo (0 : ℝ) (1 / 2))
    (hΦ : ∀ z ∈ Ioo (0 : ℝ) 1,
      let q := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inr k)))
      let γ := fun z => Φ (q.1, q.2, z)
      ContDiffAt ℝ ∞ Φ (q.1, q.2, z) ∧ (γ z).2.2 = z ∧
        |(γ z).2.1 - rayPlace (.inr k)| < rayGap g ∧
        (|z - 1 / 2| ≤ fin → γ z = (1 / 2, rayPlace (.inr k), z)) ∧
        ∃ ν, IsToViewer (deriv γ z) ν ∧
          (γ z, outward (regionFactor T sl (.inr k)).2 • deriv γ z, ν,
            (regionFactor T sl (.inr k)).1) ∈ F.1) :
    let q := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inr k)))
    let line := fun z => Φ (q.1, q.2, z)
    let slot := fun z : ℝ => ((1 / 2 : ℝ), rayPlace (.inr k), z)
    ShowsThread F (regionFactor T sl (.inr k)) slot (Icc (1 / 2 - fin) (1 / 2 + fin)) ∧
      ∀ c, ShowsThread F (regionFactor T sl (.inr k)) line
          {z | sheetTime c z ∈ Ico fin (1 / 2)} ∧
        (∀ z, sheetTime c z ∈ Ico fin (1 / 2) → |(line z).2.1 - rayPlace (.inr k)| < rayGap g) ∧
        line (1 / 2 + outward c * fin) = slot (1 / 2 + outward c * fin) := by
  intro q line slot
  obtain ⟨hfin₀, hfin₁⟩ := hfin
  have hsm : ∀ z ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ line z := fun z hz =>
    (hΦ z hz).1.comp z (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have hband : ∀ z ∈ Icc (1 / 2 - fin) (1 / 2 + fin), z ∈ Ioo (0 : ℝ) 1 ∧ line z = slot z :=
    fun z hz =>
    have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    ⟨hz', (hΦ z hz').2.2.2.1 (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)⟩
  have hslot : ∀ z, HasDerivAt slot ((0, 0, 1) : ℝ × ℝ × ℝ) z := fun z =>
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  refine ⟨⟨fun z hz => ?_, fun z _ => rfl⟩, fun c => ⟨⟨fun z hz => ?_, fun z hz => ?_⟩,
    fun z hz => ?_, ?_⟩⟩
  · obtain ⟨hz', e⟩ := hband z hz
    obtain ⟨-, -, -, -, ν, hν, hmem⟩ := hΦ z hz'
    have hd : deriv line z = (0, 0, 1) := by
      have hu := uniqueDiffOn_Icc (show 1 / 2 - fin < 1 / 2 + fin by linarith) z hz
      rw [← ((hsm z hz').differentiableAt (by simp)).derivWithin hu,
        derivWithin_congr (fun y hy => (hband y hy).2) e, (hslot z).hasDerivWithinAt.derivWithin hu]
    rw [hd] at hν hmem
    rw [(hslot z).deriv]
    exact ⟨contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id), by simp, ν, hν,
      by rwa [show slot z = line z from e.symm]⟩
  · have hz' := mem_Ioo_of_sheetTime hfin₀ hz
    obtain ⟨-, -, -, -, ν, hν, hmem⟩ := hΦ z hz'
    refine ⟨hsm z hz', fun e => ?_, ν, hν, hmem⟩
    have h' := ((hsm z hz').differentiableAt (by simp)).hasDerivAt.hasFDerivAt.snd.snd.hasDerivAt
    have hid : HasDerivAt (fun y => (line y).2.2) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq <|
      (eventually_of_mem (Ioo_mem_nhds hz'.1 hz'.2) fun y hy => (hΦ y hy).2.1)
    have h₁ := h'.unique hid
    simp at h₁
    simpa [h₁] using congrArg Prod.snd e
  · exact (hΦ z (mem_Ioo_of_sheetTime hfin₀ hz)).2.1
  · exact (hΦ z (mem_Ioo_of_sheetTime hfin₀ hz)).2.2.1
  · refine (hband _ ⟨?_, ?_⟩).2 <;> cases c <;> simp [outward] <;> linarith

end FurtherProofs.Orbifold

end
