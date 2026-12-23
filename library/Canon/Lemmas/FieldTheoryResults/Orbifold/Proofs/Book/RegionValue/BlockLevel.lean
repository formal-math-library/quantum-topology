/-
The family of the heights from the height zero to the chart of a region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockFamily

/-!
# From the height zero to every height

Straight points of the reference region at a height move to a region by the motion read at a
fraction of their height, which grows from nothing to all of it; the slots move by the shift.
Near the middles of the triangles the motion does not depend on the height, so this family rests
there, as it does about the slots.

## Main definitions

* `FieldTheoryResults.Orbifold.heightOf`: the height of a fraction of the thickness.

## Main results

* `FieldTheoryResults.Orbifold.eventually_regionPoint`: about a middle all points are of its triangle.
* `FieldTheoryResults.Orbifold.exists_blockLevels`: the family.
-/

open Set Filter Function Topology Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightDomain straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (openHexagon isOpen_openHexagon
  restPath_mem_openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath slots rowTable)
open Canon.HandlebodyProfile (edge edge_pos)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- The height over a point at the fraction `u` of the thickness, from below. -/
def heightOf (u : ℝ) : ℝ :=
  √edge * (2 * u - 1)

/-- **About the middle of a triangle of the reference every straight point is of this triangle**,
with weights as near the middle as desired. -/
theorem eventually_regionPoint (h₀ : 1 + g ≤ g + 2) (x : RegionIndex g)
    {p : stdSimplex ℝ (Fin 3) → Prop} (hp : ∀ᶠ q in 𝓝 stdSimplex.barycenter, p q) :
    ∀ᶠ w in 𝓝 (restPath (g + 2) (.inl (regionTri h₀ x))),
      ∃ q, regionPoint h₀ x q = w ∧ p q := by
  set P : Fin 3 → ℂ := fun l =>
    position (slots (g + 2)) ((rowTable (g + 2) (regionTri h₀ x)).1 l)
  let LA : ℝ × ℝ →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℝ ℝ).smulRight (P 0 - P 2) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (P 1 - P 2)
  have hinj : Injective LA := by
    refine (injective_iff_map_eq_zero LA).2 fun v hv => ?_
    have harea : 0 < (bif !regionClockwise x then 1 else -1) *
        Model.cross (position (slots (g + 2)) (regionCorner x 0))
          (position (slots (g + 2)) (regionCorner x 1))
          (position (slots (g + 2)) (regionCorner x 2)) := area_regionCorner_sign x
    simp only [P, LA, rowTable_regionCorner, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Complex.ext_iff, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul,
      Complex.zero_re, Complex.zero_im] at hv
    set c₀ := position (slots (g + 2)) (regionCorner x 0)
    set c₁ := position (slots (g + 2)) (regionCorner x 1)
    set c₂ := position (slots (g + 2)) (regionCorner x 2)
    have hX : Model.cross c₀ c₁ c₂ ≠ 0 := fun e => by simp [e] at harea
    unfold Model.cross at hX
    refine Prod.ext (mul_right_cancel₀ hX ?_) (mul_right_cancel₀ hX ?_)
    · simp only [Prod.fst_zero, zero_mul]
      linear_combination (c₁.im - c₂.im) * hv.1 - (c₁.re - c₂.re) * hv.2
    · simp only [Prod.snd_zero, zero_mul]
      linear_combination (c₀.re - c₂.re) * hv.2 - (c₀.im - c₂.im) * hv.1
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := (LA.linearEquivOfInjective hinj
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hA : ∀ z : ℝ × ℝ, (hz : centreWeights z ∈ stdSimplex ℝ (Fin 3)) →
      regionPoint h₀ x ⟨_, hz⟩ = restPath (g + 2) (.inl (regionTri h₀ x)) + e z := fun z hz => by
    have hez : e z = LA z := rfl
    have hco : ∀ l, (⟨_, hz⟩ : stdSimplex ℝ (Fin 3)) l = centreWeights z l := fun _ => rfl
    rw [hez]
    simp only [regionPoint, point, hco]
    apply Complex.ext <;>
      simp [LA, P, restPath, centroid, centreWeights, Fin.sum_univ_three] <;> ring
  have hc : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∃ hz : centreWeights z ∈ stdSimplex ℝ (Fin 3), p ⟨_, hz⟩ := by
    obtain ⟨S, hS, hSp⟩ := eventually_iff_exists_mem.1 hp
    obtain ⟨U, hUS, hUo, hbU⟩ := mem_nhds_iff.1 hS
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hUo
    have hcw : Continuous centreWeights := by unfold centreWeights; fun_prop
    have h0 : centreWeights 0 = ⇑(stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) := by
      funext l
      fin_cases l <;> simp [centreWeights, stdSimplex.barycenter] <;> rfl
    filter_upwards [eventually_centreWeights, (hVo.preimage hcw).mem_nhds
      (show (0 : ℝ × ℝ) ∈ centreWeights ⁻¹' V by rw [mem_preimage, h0]; exact hbU)] with z ⟨hz, _⟩
      hV
    exact ⟨hz, hSp _ (hUS hV)⟩
  set c := restPath (g + 2) (.inl (regionTri h₀ x))
  have hlim : Tendsto (fun w : ℂ => e.symm (w - c)) (𝓝 c) (𝓝 0) := by
    have h := (e.symm.continuous.comp (continuous_id.sub (continuous_const (y := c)))).tendsto c
    simp only [comp_apply, Pi.sub_apply, id, sub_self, map_zero] at h
    exact h
  filter_upwards [hlim.eventually hc] with w ⟨hz, hw⟩
  exact ⟨_, by rw [hA _ hz]; simp, hw⟩

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℝ × ℝ × ℝ → ℂ}
  {h₀ : 1 + g ≤ g + 2}

/-- The points under a lens contain with every height all smaller ones. -/
theorem IsRegionChart.mem_image_scale (hK : IsRegionChart h₀ δ K₀) {w : ℂ} {z z' : ℝ}
    (hz : (w, z) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g) (h : |z'| ≤ |z|) :
    (w, z') ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g := by
  rw [hK.image_inside] at hz ⊢
  obtain ⟨x, q, e, hlt⟩ := hz
  exact ⟨x, q, e, (sq_le_sq.2 h).trans_lt hlt⟩

/-- **The family of the heights**, on a room about a compact part under the lens and at the
middles, and about the slots. -/
theorem exists_blockLevels (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K₀)
    (h : a + g ≤ n) {W : ℝ → ℂ × ℝ → ℂ}
    (hW : IsRegionChart h δ fun p => W 1 (K₀ p, p.2.2))
    (hWs : ∃ e > (0 : ℝ), ContDiffOn ℝ ∞ (uncurry W)
      (Ioo (-e) (1 + e) ×ˢ ((fun p => (K₀ p, p.2.2)) '' openRounded g)))
    (hWm : ∀ x, ∀ᶠ q in 𝓝 (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)), ∀ z,
      ∀ s ∈ Icc (0 : ℝ) 1,
        W s (regionPoint h₀ x q, z) = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q)
    (hWc : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ z, InjOn (fun w => W s (w, z))
        {w | (w, z) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g}) ∧
      ∀ r ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g,
        0 < (fderiv ℝ (fun w => W s (w, r.2)) r.1).det ∧
        (∃ x q, W s r = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q ∧
          r.2 ^ 2 < planeProfile g (δ x q)) ∧
        ∀ k : Fin g, W s r - ((s * ((a : ℝ) - 1) : ℝ) : ℂ) ∉
          segment ℝ (position (slots (g + 2)) (.leftEnd ⟨k + 1, by omega⟩))
            (position (slots (g + 2)) (.rightEnd ⟨k + 1, by omega⟩)))
    {K' : Set (ℝ × ℝ × ℝ)} (hK' : IsCompact K')
    (hK'I : ∀ p ∈ K',
      (straightPoint p, heightOf p.2.2) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g ∨
      ∃ x, straightPoint p = restPath (g + 2) (.inl (regionTri h₀ x))) :
    ∃ (O : Set (ℝ × ℝ × ℝ)) (V : ℝ → ℝ × ℝ × ℝ → ℂ), IsOpen O ∧
      ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ O) ∧
      (∀ p ∈ O, straightPoint p ∈ openHexagon (g + 2) ∧ ∀ l, V l p ∈ openHexagon n) ∧
      (∀ l, InjOn (fun p => (V l p, p.2.2)) O ∧ ∀ p ∈ O,
        0 < (fderiv ℝ (fun w => V l (w.re, w.im, p.2.2)) (straightPoint p)).det) ∧
      (∀ p ∈ K', p ∈ O ∧ ∀ᶠ p' in 𝓝 p, V 0 p' = W 1 (straightPoint p', 0) ∧
        V 1 p' = W 1 (straightPoint p', heightOf p'.2.2) ∧
        ((∃ x, straightPoint p = restPath (g + 2) (.inl (regionTri h₀ x))) →
          ∀ l, V l p' = V 0 p')) ∧
      (∀ (k : Fin g) (u : ℝ), (((1 + k : ℕ) : ℝ), (0 : ℝ), u) ∈ O ∧
        ∀ᶠ p in 𝓝 (((1 + k : ℕ) : ℝ), (0 : ℝ), u), ∀ l,
          V l p = straightPoint p + ((a : ℝ) - 1 : ℝ)) ∧
      ∀ p ∈ K', V 1 p ∈ regionSet h := by
  classical
  obtain ⟨hI₀, hdom⟩ := hK.zeroHeight
  obtain ⟨e, he, hWs⟩ := hWs
  set I := (fun p => (K₀ p, p.2.2)) '' openRounded g
  set I₀ := {w : ℂ | (w, (0 : ℝ)) ∈ I}
  have hI : IsOpen I := Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp)
    (isOpen_openRounded g) (((hK.continuousOn.mono fun p hp =>
      (show p.2.2 ^ 2 < planeProfile g (p.1, p.2.1) from hp).le)).prodMk (by fun_prop)) hK.injOn
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hσ : ∀ l z : ℝ, |smoothTransition l * z| ≤ |z| := fun l z => by
    rw [abs_mul, abs_of_nonneg (smoothTransition_mem l).1]
    exact mul_le_of_le_one_left (abs_nonneg z) (smoothTransition_mem l).2
  -- the middles
  set M' : Set ℂ := {w | w ∈ I₀ ∧ (∀ z, W 1 (w, z) = W 1 (w, 0)) ∧
    ∃ x q, regionPoint h₀ x q = w ∧ W 1 (w, 0) = regionPoint h x q ∧
      planeProfile g (δ x q) = edge}
  set M := interior M'
  have hM : ∀ x, restPath (g + 2) (.inl (regionTri h₀ x)) ∈ M := fun x => by
    refine mem_interior_iff_mem_nhds.2 ?_
    have hflat : ∀ᶠ q in 𝓝 (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)),
        planeProfile g (δ x q) = edge := (δ x).continuous.continuousAt.eventually (hδ.flat x)
    filter_upwards [eventually_regionPoint h₀ x ((hWm x).and hflat),
      hI₀.mem_nhds (hK.middle_zeroHeight hδ x)] with w ⟨q, hqw, hq, hq'⟩ hw
    subst hqw
    refine ⟨hw, fun z => ?_, x, q, rfl, ?_, hq'⟩
    · rw [hq z 1 h1, hq 0 1 h1]
    · rw [hq 0 1 h1]
      simp
  have hMsub : ∀ w ∈ M, w ∈ I₀ ∧ (∀ z, W 1 (w, z) = W 1 (w, 0)) ∧
      ∃ x q, regionPoint h₀ x q = w ∧ W 1 (w, 0) = regionPoint h x q ∧
        planeProfile g (δ x q) = edge := fun w hw => (interior_subset hw : w ∈ M')
  have hsp : Continuous straightPoint :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  have hht : Continuous fun p : ℝ × ℝ × ℝ => heightOf p.2.2 := by
    unfold heightOf
    fun_prop
  set O₁ := {p | (straightPoint p, heightOf p.2.2) ∈ I} ∪ straightPoint ⁻¹' M
  have hO₁ : IsOpen O₁ := (hI.preimage (hsp.prodMk hht)).union (isOpen_interior.preimage hsp)
  have hO₁0 : ∀ p ∈ O₁, straightPoint p ∈ I₀ := by
    rintro p (hp | hp)
    · exact hK.mem_image_scale hp (by simp)
    · exact (hMsub _ hp).1
  set Vm : ℝ → ℝ × ℝ × ℝ → ℂ := fun l p =>
    W 1 (straightPoint p, smoothTransition l * heightOf p.2.2)
  have hin : ∀ l, ∀ p ∈ O₁, ∃ x q, Vm l p = regionPoint h x q ∧
      0 < planeProfile g (δ x q) ∧
      (∀ k : Fin g, Vm l p - (((a : ℝ) - 1 : ℝ) : ℂ) ≠ ((1 + k : ℕ) : ℂ)) := by
    have hcen : ∀ k : Fin g, ((1 + k : ℕ) : ℂ) ∈
        segment ℝ (position (slots (g + 2)) (.leftEnd ⟨k + 1, by omega⟩))
          (position (slots (g + 2)) (.rightEnd ⟨k + 1, by omega⟩)) := fun k => by
      obtain ⟨el, er⟩ := position_slit (n := g + 2) ⟨k + 1, by omega⟩
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [el, er]
      apply Complex.ext <;> simp
      ring
    have key : ∀ r ∈ I, ∃ x q, W 1 r = regionPoint h x q ∧ 0 < planeProfile g (δ x q) ∧
        ∀ k : Fin g, W 1 r - (((a : ℝ) - 1 : ℝ) : ℂ) ≠ ((1 + k : ℕ) : ℂ) := fun r hr => by
      obtain ⟨-, ⟨x, q, e', hlt⟩, hoff⟩ := (hWc 1 h1).2 r hr
      refine ⟨x, q, by simpa using e', (sq_nonneg _).trans_lt hlt, fun k ek => hoff k ?_⟩
      rw [one_mul, ek]
      exact hcen k
    rintro l p (hp | hp)
    · exact key _ (hK.mem_image_scale hp (hσ _ _))
    · have := key (straightPoint p, 0) (hMsub _ hp).1
      simpa [Vm, (hMsub _ hp).2.1] using this
  obtain ⟨N, hN, hKN, hNO₁, hNc⟩ := exists_open_between_and_isCompact_closure hK' hO₁ fun p hp =>
    (hK'I p hp).imp id fun ⟨x, hx⟩ => (hx ▸ hM x : straightPoint p ∈ M)
  have hVmO : ContDiffOn ℝ ∞ (uncurry Vm) (univ ×ˢ O₁) := by
    have hI' : ∀ r ∈ I, ContDiffAt ℝ ∞ (fun r => W 1 r) r := fun r hr =>
      ((hWs.contDiffAt ((isOpen_Ioo.prod hI).mem_nhds
        (⟨⟨by linarith, by linarith⟩, hr⟩ : ((1 : ℝ), r) ∈ Ioo (-e) (1 + e) ×ˢ I))).comp r
          (contDiffAt_const.prodMk contDiffAt_id))
    have hspd : ContDiff ℝ ∞ straightPoint := by
      unfold straightPoint
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        (contDiff_fst.prodMk contDiff_snd.fst)
    rintro ⟨l, p⟩ ⟨-, hp | hp⟩ <;> refine ContDiffAt.contDiffWithinAt ?_
    · exact (hI' _ (hK.mem_image_scale hp (hσ _ _))).comp
        (f := fun r : ℝ × ℝ × ℝ × ℝ =>
          (straightPoint r.2, smoothTransition r.1 * heightOf r.2.2.2)) (l, p)
        ((hspd.comp contDiff_snd).prodMk ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          (show ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ × ℝ => heightOf r.2.2.2 by
            unfold heightOf; fun_prop))).contDiffAt
    · refine ContDiffAt.congr_of_eventuallyEq
        ((hI' (straightPoint p, 0) (hMsub _ hp).1).comp (f := fun r : ℝ × ℝ × ℝ × ℝ =>
          (straightPoint r.2, (0 : ℝ))) (l, p)
          ((hspd.comp contDiff_snd).prodMk contDiff_const).contDiffAt) ?_
      filter_upwards [(isOpen_interior.preimage (hsp.comp continuous_snd)).mem_nhds
        (show ((l, p) : ℝ × ℝ × ℝ × ℝ) ∈ (straightPoint ∘ Prod.snd) ⁻¹' M from hp)] with r hr
      exact (hMsub _ hr).2.1 _
  -- the rooms about the slots
  set shift : ℂ := (((a : ℝ) - 1 : ℝ) : ℂ)
  set moved := (fun r : ℝ × ℝ × ℝ × ℝ => Vm r.1 r.2 - shift) '' (Icc (0 : ℝ) 1 ×ˢ closure N)
  have hmoved : IsCompact moved := (isCompact_Icc.prod hNc).image_of_continuousOn
    ((hVmO.continuousOn.mono (prod_mono (subset_univ _) hNO₁)).sub continuousOn_const)
  set B : Set ℂ := {z | z ∈ openHexagon (g + 2) ∧ z + shift ∈ openHexagon n ∧ z ∉ moved ∧
    z ∉ straightPoint '' closure N}
  have hB : IsOpen B := (isOpen_openHexagon _).inter
    (((isOpen_openHexagon n).preimage (by fun_prop : Continuous fun z : ℂ => z + shift)).inter
      (hmoved.isClosed.isOpen_compl.inter (hNc.image hsp).isClosed.isOpen_compl))
  have hcB : ∀ k : Fin g, ((1 + k : ℕ) : ℂ) ∈ B := fun k => by
    have e₀ : restPath (g + 2) (regionEmb h₀ (.inr k)) = ((1 + k : ℕ) : ℂ) := by
      apply Complex.ext <;> simp [regionEmb, restPath, slots]
    have e₁ : restPath n (regionEmb h (.inr k)) = ((1 + k : ℕ) : ℂ) + shift := by
      apply Complex.ext <;> simp [regionEmb, restPath, slots, shift]
      ring
    refine ⟨e₀ ▸ restPath_mem_openHexagon _, e₁ ▸ restPath_mem_openHexagon _, ?_, ?_⟩
    · rintro ⟨⟨l, p⟩, ⟨-, hp⟩, e'⟩
      obtain ⟨_, _, _, _, hne⟩ := hin l p (hNO₁ hp)
      exact hne k e'
    · rintro ⟨p, hp, hk⟩
      refine (hdom _ (hk ▸ hO₁0 p (hNO₁ hp))).2 ⟨1 + k, by omega⟩ ?_
      rw [Cell.mem_slit_iff]
      simp [slots, Model.frame]
  set V : ℝ → ℝ × ℝ × ℝ → ℂ := fun l p =>
    if straightPoint p ∈ B then straightPoint p + shift else Vm l p
  set O := N ∪ straightPoint ⁻¹' B
  have hV₁ : ∀ p ∈ N, ∀ l, V l p = Vm l p := fun p hp l =>
    if_neg fun hb => hb.2.2.2 (mem_image_of_mem _ (subset_closure hp))
  have hV₂ : ∀ p, straightPoint p ∈ B → ∀ l, V l p = straightPoint p + shift := fun p hp l =>
    if_pos hp
  have hmid : ∀ l, ∀ p ∈ O₁, straightPoint p ∈ M → Vm l p = Vm 0 p := fun l p _ hp => by
    simp only [Vm]
    rw [(hMsub _ hp).2.1, (hMsub _ hp).2.1 (smoothTransition 0 * _)]
  refine ⟨O, V, hN.union (hB.preimage hsp), ?_, ?_, fun l => ⟨?_, ?_⟩, fun p hp => ?_,
    fun k u => ?_, fun p hp => ?_⟩
  · rintro ⟨l, p⟩ ⟨-, hp | hp⟩
    · refine ((hVmO.contDiffAt ((isOpen_univ.prod hO₁).mem_nhds
        ⟨mem_univ l, hNO₁ (subset_closure hp)⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(hN.preimage continuous_snd).mem_nhds
        (show ((l, p) : ℝ × ℝ × ℝ × ℝ) ∈ Prod.snd ⁻¹' N from hp)] with r hr
      exact hV₁ _ hr _
    · refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq (f := fun
          r : ℝ × ℝ × ℝ × ℝ =>
        straightPoint r.2 + shift) ?_ ?_)
      · exact ((Complex.equivRealProdCLM.symm.contDiff.comp
          (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)).add contDiff_const).contDiffAt
      filter_upwards [((hB.preimage hsp).preimage continuous_snd).mem_nhds
        (show ((l, p) : ℝ × ℝ × ℝ × ℝ) ∈ Prod.snd ⁻¹' (straightPoint ⁻¹' B) from hp)] with r hr
      exact hV₂ _ hr _
  · rintro p (hp | hp)
    · refine ⟨(hdom _ (hO₁0 p (hNO₁ (subset_closure hp)))).1, fun l => ?_⟩
      obtain ⟨x, q, e', hpos, -⟩ := hin l p (hNO₁ (subset_closure hp))
      rw [hV₁ p hp, e']
      exact ((hW.profile_pos_iff x q).1 hpos).2.1
    · exact ⟨hp.1, fun l => (hV₂ p hp l).symm ▸ hp.2.1⟩
  · have hcross : ∀ p p', p ∈ N → straightPoint p' ∈ B → V l p ≠ V l p' := fun p p' hp hp' e' => by
      rw [hV₁ p hp, hV₂ p' hp'] at e'
      refine hp'.2.2.1 ⟨(projIcc (0 : ℝ) 1 zero_le_one l, p),
        ⟨(projIcc (0 : ℝ) 1 zero_le_one l).2, subset_closure hp⟩, ?_⟩
      simp only [Vm, smoothTransition.projIcc] at e' ⊢
      rw [e', add_sub_cancel_right]
    intro p hp p' hp' e'
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
    suffices hw : straightPoint p = straightPoint p' from
      Prod.ext (congrArg Complex.re hw :) (Prod.ext (congrArg Complex.im hw :) e₂)
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · simp only [hV₁ p hp, hV₁ p' hp', Vm] at e₁
      rw [show p'.2.2 = p.2.2 from e₂.symm] at e₁
      set ζ := smoothTransition l * heightOf p.2.2
      have hcases : ∀ q, q ∈ N → q.2.2 = p.2.2 →
          (straightPoint q, ζ) ∈ I ∨ straightPoint q ∈ M := fun q hq hu =>
        (hNO₁ (subset_closure hq)).imp (fun h' => hK.mem_image_scale h' (hu ▸ hσ _ _)) id
      have hmix : ∀ w w', w ∈ M → (w', ζ) ∈ I → W 1 (w, ζ) = W 1 (w', ζ) → (w, ζ) ∈ I :=
        fun w w' hw hw' e'' => by
          obtain ⟨-, ⟨x', q', ev, hlt⟩, -⟩ := (hWc 1 h1).2 _ hw'
          obtain ⟨-, hzero, x, q, rfl, eq, hflat⟩ := hMsub w hw
          show _ ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g
          rw [hK.image_inside]
          refine ⟨x, q, rfl, ?_⟩
          rw [hW.profile_eq x x' q q' (by
            rw [← eq, ← hzero ζ, e'', ev]
            simp)]
          exact hlt
      rcases hcases p hp rfl with hI₁ | hI₁ <;> rcases hcases p' hp' e₂.symm with hI₂ | hI₂
      · exact (hWc 1 h1).1 ζ hI₁ hI₂ e₁
      · exact (hWc 1 h1).1 ζ hI₁ (hmix _ _ hI₂ hI₁ e₁.symm) e₁
      · exact (hWc 1 h1).1 ζ (hmix _ _ hI₁ hI₂ e₁) hI₂ e₁
      · rw [(hMsub _ hI₁).2.1, (hMsub _ hI₂).2.1] at e₁
        exact (hWc 1 h1).1 0 (hMsub _ hI₁).1 (hMsub _ hI₂).1 e₁
    · exact absurd e₁ (hcross p p' hp hp')
    · exact absurd e₁.symm (hcross p' p hp' hp)
    · simp only [hV₂ p hp, hV₂ p' hp'] at e₁
      exact add_right_cancel e₁
  · intro p hp
    have hline : Continuous fun w : ℂ => ((w.re, w.im, p.2.2) : ℝ × ℝ × ℝ) := by fun_prop
    rcases hp with hp | hp
    · have hev : (fun w => V l (w.re, w.im, p.2.2)) =ᶠ[𝓝 (straightPoint p)] fun w =>
          W 1 (w, smoothTransition l * heightOf p.2.2) := by
        filter_upwards [(hN.preimage hline).mem_nhds (show straightPoint p ∈
          (fun w : ℂ => ((w.re, w.im, p.2.2) : ℝ × ℝ × ℝ)) ⁻¹' N from hp)] with w hw
        exact hV₁ _ hw l
      rw [hev.fderiv_eq]
      rcases hNO₁ (subset_closure hp) with hI₁ | hI₁
      · exact ((hWc 1 h1).2 _ (hK.mem_image_scale hI₁ (hσ l _))).1
      · rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_interior.mem_nhds hI₁)
          fun w hw => (hMsub w hw).2.1 _)]
        exact ((hWc 1 h1).2 (straightPoint p, 0) (hMsub _ hI₁).1).1
    · have hev : (fun w => V l (w.re, w.im, p.2.2)) =ᶠ[𝓝 (straightPoint p)] fun w => w + shift :=
        eventually_of_mem (hB.mem_nhds hp) fun w hw => hV₂ (w.re, w.im, p.2.2) hw l
      have hd : HasFDerivAt (fun w => w + shift) (ContinuousLinearMap.id ℝ ℂ) (straightPoint p) :=
        (hasFDerivAt_id (straightPoint p)).add_const shift
      rw [hev.fderiv_eq, hd.fderiv]
      simp [ContinuousLinearMap.det]
  · refine ⟨Or.inl (hKN hp), ?_⟩
    have hm : ∀ᶠ p' in 𝓝 p, (∃ x, straightPoint p = restPath (g + 2) (.inl (regionTri h₀ x))) →
        straightPoint p' ∈ M := by
      by_cases hx : ∃ x, straightPoint p = restPath (g + 2) (.inl (regionTri h₀ x))
      · obtain ⟨x, hx'⟩ := hx
        filter_upwards [(isOpen_interior.preimage hsp).mem_nhds
          (show p ∈ straightPoint ⁻¹' M by rw [mem_preimage, hx']; exact hM x)] with p' hp' _
        exact hp'
      · exact Eventually.of_forall fun _ h' => absurd h' hx
    filter_upwards [hm, hN.mem_nhds (hKN hp)] with p' hp'' hp'
    refine ⟨?_, ?_, fun hx l => ?_⟩
    · rw [hV₁ p' hp']
      simp [Vm, smoothTransition.zero_of_nonpos le_rfl]
    · rw [hV₁ p' hp']
      simp [Vm, smoothTransition.one_of_one_le le_rfl]
    · rw [hV₁ p' hp', hV₁ p' hp', hmid l p' (hNO₁ (subset_closure hp')) (hp'' hx)]
  · have hk : straightPoint (((1 + k : ℕ) : ℝ), (0 : ℝ), u) ∈ B := by
      convert hcB k using 1
      apply Complex.ext <;> simp [straightPoint]
    exact ⟨Or.inr hk, eventually_of_mem ((hB.preimage hsp).mem_nhds hk) fun p' hp' => hV₂ p' hp'⟩
  · obtain ⟨x, q, e', -⟩ := hin 1 p (hNO₁ (subset_closure (hKN hp)))
    rw [hV₁ p (hKN hp), e']
    exact mem_iUnion.2 ⟨x, q, rfl⟩

end FieldTheoryResults.Orbifold

end
