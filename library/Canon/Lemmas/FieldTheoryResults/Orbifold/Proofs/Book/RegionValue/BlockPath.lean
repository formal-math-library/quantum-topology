/-
The path of the plane from the reference seam to a region in the fan coordinate.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.FanBoundary

/-!
# From the reference seam to a region

The reference seam is unwound to its page, the page goes to the window at the region, the region
is moved there and the page of the row goes to the fan coordinate.  Along this path the strands of
the reference keep framings with a positive first coordinate and end at the middle depth at the
fan coordinates of the strands of the region, framed towards the viewer; on the way two of them
meet across only at different depths, the upper one behind.

## Main results

* `FieldTheoryResults.Orbifold.exists_blockPath`: the path.
* `FieldTheoryResults.Orbifold.seamPlace_lt_of_segPlace_lt`: strands of one depth keep the order of the
  sweep at the seam.
-/

open Set Filter Function Topology Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace seamPlace_lt_iff slant slant_re
  straightScale straightScale_pos openHexagon isOpen_openHexagon restPath_mem_openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- The linear part of the place at a framing. -/
theorem pageVec_eq {v : ℂ} (hv : v.im ≠ 0) :
    pageVec n v = (-(straightScale n * v.im)) • ((1 : ℝ), -(4 / 3) * v.re / v.im) := by
  refine Prod.ext (by simp [pageVec]) ?_
  simp only [pageVec, Prod.smul_snd, smul_eq_mul]
  field_simp

/-- **At one depth the order of the sweep is kept at the seam.** -/
theorem seamPlace_lt_of_segPlace_lt {x x' : PageStrand n} (hd : segDepth n x = segDepth n x')
    (h : segPlace n x < segPlace n x') : (seamPlace n x).2 < (seamPlace n x').2 := by
  have hne : x ≠ x' := fun e => h.ne (by rw [e])
  have h₀ := restPath_re_lt hd h
  rw [seamPlace_lt_iff, slant_re, slant_re]
  by_contra hle
  set p := (restPath n x').re - (restPath n x).re
  set q := (restPath n x').im - (restPath n x).im
  have hp : 0 < p := sub_pos.2 h₀
  have hpq : p + q / 20 ≤ 0 := by linarith
  have hq : q ≠ 0 := by intro hq; linarith
  refine restPath_shifted_ne hne hd (c := -(20 * p) / q) ⟨?_, ?_⟩ ?_
  · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rw [div_le_one_of_neg (by linarith)]
    linarith
  · field_simp
    simp only [p, q]
    ring

/-- Two regions have their strands in one order. -/
theorem segPlace_regionEmb_lt {n' a' : ℕ} (h : a + g ≤ n) (h' : a' + g ≤ n') {y y' : RegionStrand g}
    (hlt : segPlace n (regionEmb h y) < segPlace n (regionEmb h y')) :
    segPlace n' (regionEmb h' y) < segPlace n' (regionEmb h' y') := by
  let R := fun u v : RegionStrand g =>
    segPlace n (regionEmb h u) < segPlace n (regionEmb h v) →
      segPlace n' (regionEmb h' u) < segPlace n' (regionEmb h' v)
  have h₁ := List.pairwise_map.1 (pairwise_regionOrder h)
  have h₂ := List.pairwise_map.1 (pairwise_regionOrder h')
  have hR : (regionOrder g).Pairwise fun u v => R u v ∧ R v u :=
    (h₁.and h₂).imp fun {u v} e => ⟨fun _ => e.2, fun e' => absurd e' e.1.not_gt⟩
  have : Std.Symm fun u v : RegionStrand g => R u v ∧ R v u := ⟨fun _ _ e => ⟨e.2, e.1⟩⟩
  exact (hR.forall (mem_regionOrder y) (mem_regionOrder y') fun e => hlt.ne (by rw [e])).1 hlt

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℝ × ℝ × ℝ → ℂ}
  {h₀ : 1 + g ≤ g + 2} {w₀ : List (Fin (g + 2 - 1) × Bool)} {s₀ : BookShears w₀} {slack₀ : ℝ}
  {C₀ : BookChoices s₀ slack₀}

/-- **The path from the reference seam to a region**: on a room about a compact part of the
height zero, the middles and the slots. -/
theorem exists_blockPath (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K₀)
    (E₀ : BookScene C₀) (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {W : ℝ → ℂ × ℝ → ℂ}
    (hW : IsRegionChart h δ fun p => W 1 (K₀ p, p.2.2)) (hW0 : ∀ r, W 0 r = r.1)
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
    {Pf : ℝ → ℝ × ℝ → ℝ × ℝ} (hPf : IsPlanePath fanDomain Pf)
    (hfan : ∀ x, pagePlace n (restPath n x) ∈ fanDomain ∧
      (∀ t, (fderiv ℝ (Pf t) (pagePlace n (restPath n x)) (1, frameSlope n x)).1 = 1) ∧
      Pf 1 (pagePlace n (restPath n x)) = (1 / 2, fanHeight n (fanAcross n (restPath n x))) ∧
      fderiv ℝ (Pf 1) (pagePlace n (restPath n x)) (1, frameSlope n x) = (1, 0))
    (hlay : ∀ t x x', x ≠ x' →
      (Pf t (pagePlace n (restPath n x))).2 = (Pf t (pagePlace n (restPath n x'))).2 →
      segDepth n x ≠ segDepth n x' ∧ (segDepth n x < segDepth n x' →
        (Pf t (pagePlace n (restPath n x))).1 < (Pf t (pagePlace n (restPath n x'))).1))
    {K₁ : Set ℂ} (hK₁ : IsCompact K₁)
    (hK₁I : ∀ w ∈ K₁, (w, (0 : ℝ)) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g) :
    ∃ (U : Set (ℝ × ℝ)) (P : ℝ → ℝ × ℝ → ℝ × ℝ), IsPlanePath U P ∧
      (∀ w ∈ K₁, ∀ᶠ w' in 𝓝 w, seamRead E₀ w' ∈ U ∧
        P 1 (seamRead E₀ w') = Pf 1 (pagePlace n (W 1 (w', 0)))) ∧
      (∀ k : Fin g, ∀ᶠ w' in 𝓝 ((1 + k : ℕ) : ℂ), seamRead E₀ w' ∈ U ∧
        P 1 (seamRead E₀ w') = Pf 1 (pagePlace n (w' + ((a : ℝ) - 1 : ℝ)))) ∧
      (∀ y, seamPlace (g + 2) (regionEmb h₀ y) ∈ U ∧
        (∀ t, 0 < (fderiv ℝ (P t) (seamPlace (g + 2) (regionEmb h₀ y)) (1, 0)).1) ∧
        P 1 (seamPlace (g + 2) (regionEmb h₀ y)) = (1 / 2, fanPlace n (regionEmb h y)) ∧
        (fderiv ℝ (P 1) (seamPlace (g + 2) (regionEmb h₀ y)) (1, 0)).2 = 0) ∧
      ∀ t y y', y ≠ y' →
        (P t (seamPlace (g + 2) (regionEmb h₀ y))).2 =
          (P t (seamPlace (g + 2) (regionEmb h₀ y'))).2 →
        segDepth n (regionEmb h y) ≠ segDepth n (regionEmb h y') ∧
          (segDepth n (regionEmb h y) < segDepth n (regionEmb h y') →
            (P t (seamPlace (g + 2) (regionEmb h₀ y))).1 <
              (P t (seamPlace (g + 2) (regionEmb h₀ y'))).1) := by
  obtain ⟨Pu, hPu, hPu1, hPux, hPul⟩ := exists_seamUnwind E₀
  obtain ⟨D, F, hD, hFs, hF, hDF, hFK, hFslot, hFy⟩ :=
    exists_blockFamily hδ hK h ha hn hW hW0 hWs hWm hWc hK₁ hK₁I
  -- the three phases
  set U : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => seamRead E₀ ⟨q.1, q.2⟩) '' {q | ⟨q.1, q.2⟩ ∈
    openHexagon (g + 2)} ∩ Pu 1 ⁻¹' (pageInv (g + 2) ⁻¹' D)
  have hU : IsOpen U := ((hPu.smooth.comp (f := fun q => ((1 : ℝ), q))
    (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨mem_univ _, hq⟩)
      |>.continuousOn).isOpen_inter_preimage hPu.isOpen
        (hD.preimage contDiff_pageInv.continuous)
  have hUmem : ∀ z : ℂ, ((z.re, z.im) : ℝ × ℝ) ∈ D →
      seamRead E₀ z ∈ U ∧ Pu 1 (seamRead E₀ z) = pagePlace (g + 2) z := fun z hz => by
    have hz' : z ∈ openHexagon (g + 2) := (hDF _ hz).1
    refine ⟨⟨⟨(z.re, z.im), hz', rfl⟩, ?_⟩, hPu1 z hz'⟩
    simpa [mem_preimage, hPu1 z hz', pageInv_pagePlace] using hz
  have hPu' := hPu.mono hU inter_subset_left
  have hle : g + 2 + (a - 1) ≤ n := by omega
  set Pw : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q =>
    (1 - t) • q + t • pagePlace n (windowPoint (g + 2) (a - 1) q)
  have hPw : IsPlanePath openSquare Pw := isPlanePath_window hle
  have hMw : MapsTo (Pu 1) U openSquare := fun q hq =>
    hPu'.mem 1 (right_mem_Icc.2 zero_le_one) q hq
  set shift : ℂ := (((a : ℝ) - 1 : ℝ) : ℂ)
  have hwin : ∀ z : ℂ, Pw 1 (pagePlace (g + 2) z) = pagePlace n (z + shift) := fun z => by
    simp only [Pw, sub_self, zero_smul, one_smul, zero_add]
    refine congrArg (pagePlace n) ?_
    apply Complex.ext <;> simp [windowPoint, pageInv_pagePlace, shift, Nat.cast_sub ha]
  obtain ⟨Pg, hPg, hPgF⟩ := exists_pathOfFamily hD hFs (fun t ht => (hF t ht).1)
    (fun t ht => (hF t ht).2.1) fun t ht => (hF t ht).2.2
  have h₁₂ := hPu'.then hPw hMw
  have hMg : MapsTo (thenPath Pu Pw 1) U (F 0 '' D) := by
    rintro q ⟨⟨⟨r₁, r₂⟩, hr, rfl⟩, hq⟩
    have e : Pu 1 (seamRead E₀ ⟨r₁, r₂⟩) = pagePlace (g + 2) ⟨r₁, r₂⟩ := hPu1 _ hr
    simp only [mem_preimage, e, pageInv_pagePlace] at hq
    refine ⟨_, hq, ?_⟩
    rw [thenPath_one, comp_apply, e, hwin, (hDF _ hq).2.1]
  have h₁₃ := h₁₂.then hPg hMg
  have hMf : MapsTo (thenPath (thenPath Pu Pw) Pg 1) U fanDomain := by
    intro q hq
    obtain ⟨r, hr, e⟩ := hMg hq
    rw [thenPath_one, comp_apply, ← e, (hPgF 1 r hr).1]
    obtain ⟨z, hz, e'⟩ := (hDF r hr).2.2
    rw [e']
    exact pagePlace_mem_fanDomain hz
  have hP := h₁₃.then hPf hMf
  have hend : ∀ z : ℂ, ((z.re, z.im) : ℝ × ℝ) ∈ D →
      thenPath (thenPath (thenPath Pu Pw) Pg) Pf 1 (seamRead E₀ z) = Pf 1 (F 1 (z.re, z.im)) :=
    fun z hz => by
      have e₀ : pagePlace n (z + shift) = F 0 (z.re, z.im) := ((hDF _ hz).2.1).symm
      simp only [thenPath_one, comp_apply, (hUmem z hz).2, hwin, e₀, (hPgF 1 _ hz).1]
  refine ⟨U, _, hP, fun w hw => ?_, fun k => ?_, fun y => ?_, fun t y y' hne e => ?_⟩
  · filter_upwards [((by fun_prop : Continuous fun w' : ℂ => ((w'.re, w'.im) : ℝ × ℝ)).tendsto
      w).eventually (hFK w hw)] with w' hw'
    exact ⟨(hUmem w' hw'.1).1, by rw [hend w' hw'.1, hw'.2]⟩
  · have hlim : Tendsto (fun w' : ℂ => ((w'.re, w'.im) : ℝ × ℝ)) (𝓝 ((1 + k : ℕ) : ℂ))
        (𝓝 (((1 + k : ℕ) : ℝ), (0 : ℝ))) := by
      simpa using (by fun_prop : Continuous fun w' : ℂ => ((w'.re, w'.im) : ℝ × ℝ)).tendsto
        ((1 + k : ℕ) : ℂ)
    filter_upwards [hlim.eventually (hFslot k)] with w' hw'
    exact ⟨(hUmem w' hw'.1).1, by rw [hend w' hw'.1, hw'.2]⟩
  · set x₀ := regionEmb h₀ y
    set x := regionEmb h y
    set z₀ := restPath (g + 2) x₀
    set G₀ := restFraming (g + 2) x₀
    obtain ⟨hz₀, hFt⟩ := hFy y
    obtain ⟨hpu, hu1⟩ := hUmem z₀ hz₀
    rw [seamRead_restPath] at hpu hu1
    obtain ⟨hu, -, hu1'⟩ := hPux x₀
    set p := seamPlace (g + 2) x₀
    set l := straightScale n / straightScale (g + 2)
    have hl : 0 < l := div_pos (straightScale_pos _) (straightScale_pos _)
    have hwd : ∀ (s : ℝ) (q v : ℝ × ℝ), fderiv ℝ (Pw s) q v = (1 - s + s * l) • v := by
      intro s q v
      have hd : HasFDerivAt (Pw s) ((1 - s + s * l) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
        have e' : Pw s = fun q : ℝ × ℝ => (1 - s + s * l) • q + s • ((1 - l) / 2,
            (1 - l) / 2 + 4 / 3 * (straightScale n *
              (mid (g + 2) + ((a - 1 : ℕ) : ℝ) - mid n))) := by
          funext q
          simp only [Pw, pagePlace_windowPoint, l]
          module
        rw [e']
        exact ((hasFDerivAt_id q).const_smul (1 - s + s * l)).add_const _
      rw [hd.fderiv]
      rfl
    have hlpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s + s * l := fun s hs => by
      rcases hs.1.eq_or_lt with rfl | h0
      · norm_num
      · linarith [mul_pos h0 hl, hs.2]
    have hS := straightScale_pos n
    have hG₀ := restFraming_im_neg x₀
    have hGn := restFraming_im_neg x
    set κ := l / (-(straightScale n * G₀.im))
    have hκ : 0 < κ := div_pos hl (neg_pos.2 (mul_neg_of_pos_of_neg hS hG₀))
    have hv₂ : fderiv ℝ (thenPath Pu Pw 1) p (1, 0) =
        κ • fderiv ℝ (F 0) (z₀.re, z₀.im) (G₀.re, G₀.im) := by
      rw [hPu'.fderiv_then_one hPw hMw hpu, hu1', hwd, (hFt 0).2,
        smoothTransition.zero_of_nonpos le_rfl]
      simp only [blockFraming, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, one_mul]
      rw [pageVec_eq hG₀.ne, smul_smul, div_mul_cancel₀ _
        (neg_ne_zero.2 (mul_ne_zero hS.ne' hG₀.ne))]
      rfl
    have hv₁₂ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (thenPath Pu Pw s) p (1, 0)).1 := by
      intro s _
      rcases hPu'.then_cases hPw hMw s hpu with ⟨r, -, -, e'⟩ | ⟨r, hr, -, e'⟩
      · rw [e', hu]
        exact one_pos
      · rw [e', hwd, hu1']
        simpa using hlpos r hr
    have hF0 : F 0 (z₀.re, z₀.im) = thenPath Pu Pw 1 p := by
      rw [thenPath_one, comp_apply, hu1, hwin, (hDF _ hz₀).2.1]
    have hv₃ : ∀ r, fderiv ℝ (Pg r) (thenPath Pu Pw 1 p) (fderiv ℝ (thenPath Pu Pw 1) p (1, 0)) =
        κ • pageVec n (blockFraming h₀ h (smoothTransition r) y) := fun r => by
      rw [hv₂, ← hF0, map_smul, (hPgF r _ hz₀).2, (hFt r).2]
    have hend₃ : thenPath (thenPath Pu Pw) Pg 1 p = pagePlace n (restPath n x) := by
      rw [thenPath_one, comp_apply, ← hF0, (hPgF 1 _ hz₀).1, (hFt 1).1,
        smoothTransition.one_of_one_le le_rfl]
      simp [blockPoint, x]
    have hv₄ : fderiv ℝ (thenPath (thenPath Pu Pw) Pg 1) p (1, 0) =
        (κ * -(straightScale n * (restFraming n x).im)) • ((1 : ℝ), frameSlope n x) := by
      rw [h₁₂.fderiv_then_one hPg hMg hpu, hv₃, smoothTransition.one_of_one_le le_rfl]
      simp only [blockFraming, sub_self, zero_smul, one_smul, zero_add]
      rw [pageVec_eq hGn.ne, smul_smul]
      rfl
    refine ⟨hpu, fun t => ?_, ?_, ?_⟩
    · have hv₁₃ : ∀ s ∈ Icc (0 : ℝ) 1,
          0 < (fderiv ℝ (thenPath (thenPath Pu Pw) Pg s) p (1, 0)).1 := by
        intro s _
        rcases h₁₂.then_cases hPg hMg s hpu with ⟨r, hr, -, e'⟩ | ⟨r, -, -, e'⟩
        · rw [e']
          exact hv₁₂ r hr
        · rw [e', hv₃]
          obtain ⟨s₀, s₁⟩ := smoothTransition_mem r
          have him : (blockFraming h₀ h (smoothTransition r) y).im < 0 := by
            simp only [blockFraming, Complex.add_im, Complex.smul_im, smul_eq_mul]
            rcases s₀.eq_or_lt with e₀ | e₀
            · rw [← e₀]
              linarith [show G₀.im < 0 from hG₀]
            · nlinarith [mul_neg_of_pos_of_neg e₀ hGn,
                mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s₁) hG₀.le]
          simp only [pageVec, Prod.smul_fst, smul_eq_mul]
          exact mul_pos hκ (neg_pos.2 (mul_neg_of_pos_of_neg hS him))
      rcases h₁₃.then_cases hPf hMf t hpu with ⟨r, hr, -, e'⟩ | ⟨r, -, -, e'⟩
      · rw [e']
        exact hv₁₃ r hr
      · rw [e', hv₄, hend₃, map_smul]
        simp only [Prod.smul_fst, smul_eq_mul, (hfan x).2.1 r, mul_one]
        exact mul_pos hκ (neg_pos.2 (mul_neg_of_pos_of_neg hS hGn))
    · rw [thenPath_one, comp_apply, hend₃, (hfan x).2.2.1]
      rfl
    · rw [h₁₃.fderiv_then_one hPf hMf hpu, hv₄, hend₃, map_smul, (hfan x).2.2.2]
      simp
  · have hd : ∀ u, segDepth (g + 2) (regionEmb h₀ u) = segDepth n (regionEmb h u) :=
      segDepth_regionEmb h₀ h
    have hne₀ : regionEmb h₀ y ≠ regionEmb h₀ y' := by
      intro hh
      rcases y with x | k <;> rcases y' with x' | k' <;>
        simp [regionEmb] at hh
      · exact hne (by rw [regionTri_injective _ hh])
      · exact hne (by rw [Fin.ext (show (k : ℕ) = k' by simpa [Fin.ext_iff] using hh)])
    have hneN : regionEmb h y ≠ regionEmb h y' := by
      intro hh
      rcases y with x | k <;> rcases y' with x' | k' <;>
        simp [regionEmb] at hh
      · exact hne (by rw [regionTri_injective _ hh])
      · exact hne (by rw [Fin.ext (show (k : ℕ) = k' by simpa [Fin.ext_iff] using hh)])
    have hp : ∀ u, seamPlace (g + 2) (regionEmb h₀ u) ∈ U ∧
        Pu 1 (seamPlace (g + 2) (regionEmb h₀ u)) =
          pagePlace (g + 2) (restPath (g + 2) (regionEmb h₀ u)) := fun u => by
      have := hUmem _ (hFy u).1
      rwa [seamRead_restPath] at this
    have hp₂ : ∀ u, thenPath Pu Pw 1 (seamPlace (g + 2) (regionEmb h₀ u)) =
        F 0 ((restPath (g + 2) (regionEmb h₀ u)).re, (restPath (g + 2) (regionEmb h₀ u)).im) :=
      fun u => by rw [thenPath_one, comp_apply, (hp u).2, hwin, (hDF _ (hFy u).1).2.1]
    have hg : ∀ r u, Pg r (thenPath Pu Pw 1 (seamPlace (g + 2) (regionEmb h₀ u))) =
        pagePlace n (blockPoint h₀ h (smoothTransition r) u) :=
      fun r u => by rw [hp₂, (hPgF r _ (hFy u).1).1, ((hFy u).2 r).1]
    have hunwind : ∀ r, (Pu r (seamPlace (g + 2) (regionEmb h₀ y))).2 =
          (Pu r (seamPlace (g + 2) (regionEmb h₀ y'))).2 →
        segDepth n (regionEmb h y) ≠ segDepth n (regionEmb h y') ∧
          (segDepth n (regionEmb h y) < segDepth n (regionEmb h y') →
            (Pu r (seamPlace (g + 2) (regionEmb h₀ y))).1 <
              (Pu r (seamPlace (g + 2) (regionEmb h₀ y'))).1) := fun r he => by
      simpa only [hd] using hPul r _ _ hne₀ he
    rcases le_or_gt t (1 / 2) with ht | ht
    · simp only [thenPath_of_le ht] at e ⊢
      rcases le_or_gt (smoothTransition (3 * t)) (1 / 2) with ht₂ | ht₂
      · simp only [thenPath_of_le ht₂] at e ⊢
        set s := smoothTransition (3 * smoothTransition (3 * t))
        rcases le_or_gt s (1 / 2) with ht₃ | ht₃
        · simp only [thenPath_of_le ht₃] at e ⊢
          exact hunwind _ e
        · simp only [thenPath_of_gt ht₃, comp_apply, Pw, pagePlace_windowPoint] at e ⊢
          set r := smoothTransition (3 * s - 2)
          set L := straightScale n / straightScale (g + 2)
          have hL : 0 < L := div_pos (straightScale_pos _) (straightScale_pos _)
          have hrl : 0 < 1 - r + r * L := by
            obtain ⟨r₀, r₁⟩ : r ∈ Icc (0 : ℝ) 1 := smoothTransition_mem _
            rcases r₀.eq_or_lt with e₀ | e₀
            · rw [← e₀]; norm_num
            · linarith [mul_pos e₀ hL]
          simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.smul_fst, Prod.fst_add] at e ⊢
          have e₁ := hunwind 1 (mul_left_cancel₀ hrl.ne' (by linear_combination e))
          exact ⟨e₁.1, fun hlt => by nlinarith [mul_lt_mul_of_pos_left (e₁.2 hlt) hrl]⟩
      · simp only [thenPath_of_gt ht₂, comp_apply, hg] at e ⊢
        set r := smoothTransition (smoothTransition (3 * smoothTransition (3 * t) - 2))
        obtain ⟨r₀, r₁⟩ : r ∈ Icc (0 : ℝ) 1 := smoothTransition_mem _
        have hS := straightScale_pos n
        simp only [pagePlace, blockPoint, Complex.add_re, Complex.add_im, Complex.smul_re,
          Complex.smul_im, smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im, add_zero] at e ⊢
        refine ⟨fun hdd => ?_, fun hlt => ?_⟩
        · have e' : (1 - r) * (restPath (g + 2) (regionEmb h₀ y)).re +
              r * (restPath n (regionEmb h y)).re =
              (1 - r) * (restPath (g + 2) (regionEmb h₀ y')).re +
              r * (restPath n (regionEmb h y')).re :=
            mul_left_cancel₀ hS.ne' (by linear_combination (3 / 4 : ℝ) * e)
          rcases lt_trichotomy (segPlace n (regionEmb h y)) (segPlace n (regionEmb h y')) with
            hlt | heq | hgt
          · have a₁ := restPath_re_lt hdd hlt
            have a₀ := restPath_re_lt (((hd y).trans hdd).trans (hd y').symm)
              (segPlace_regionEmb_lt h h₀ hlt)
            rcases r₀.eq_or_lt with e₀ | e₀
            · rw [← e₀] at e'; linarith
            · nlinarith [mul_lt_mul_of_pos_left a₁ e₀,
                mul_le_mul_of_nonneg_left a₀.le (sub_nonneg.2 r₁)]
          · exact absurd heq fun heq => by
              have := segPlace_apart hneN
              rw [heq, sub_self, abs_zero] at this
              linarith
          · have a₁ := restPath_re_lt hdd.symm hgt
            have a₀ := restPath_re_lt (((hd y').trans hdd.symm).trans (hd y).symm)
              (segPlace_regionEmb_lt h h₀ hgt)
            rcases r₀.eq_or_lt with e₀ | e₀
            · rw [← e₀] at e'; linarith
            · nlinarith [mul_lt_mul_of_pos_left a₁ e₀,
                mul_le_mul_of_nonneg_left a₀.le (sub_nonneg.2 r₁)]
        · have a₁ := restPath_im_lt hlt
          have a₀ := restPath_im_lt (x := regionEmb h₀ y) (x' := regionEmb h₀ y')
            (by rwa [hd, hd])
          refine sub_lt_sub_left (mul_lt_mul_of_pos_left ?_ hS) _
          rcases r₀.eq_or_lt with e₀ | e₀
          · rw [← e₀]; linarith
          · nlinarith [mul_lt_mul_of_pos_left a₁ e₀,
              mul_le_mul_of_nonneg_left a₀.le (sub_nonneg.2 r₁)]
    · have he : ∀ u, thenPath (thenPath Pu Pw) Pg 1 (seamPlace (g + 2) (regionEmb h₀ u)) =
          pagePlace n (restPath n (regionEmb h u)) := fun u => by
        rw [thenPath_one, comp_apply, hg, smoothTransition.one_of_one_le le_rfl]
        simp [blockPoint]
      simp only [thenPath_of_gt ht, comp_apply, he] at e ⊢
      exact hlay _ _ _ hneN e

end FieldTheoryResults.Orbifold

end
