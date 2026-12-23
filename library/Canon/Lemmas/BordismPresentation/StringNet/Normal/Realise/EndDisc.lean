import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants

/-!
# A disc at a vertex with one leg upwards

Every vertex has a disc in which it sits in the lower half, one chosen leg runs straight up
through the centre to the top and all other legs end below the middle line.

## Main results

* `BordismPresentation.StringNets.exists_endDisc`: the disc.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- The middle of the lower half. -/
noncomputable def lowerCentre : ℂ :=
  ⟨1 / 2, 1 / 4⟩

/-- Squeezing the horizontal direction is a positive cone map. -/
theorem isPositiveConeMap_squeeze {a : ℝ} (ha : 0 < a) :
    IsPositiveConeMap fun w : ℂ => (⟨a * w.re, w.im⟩ : ℂ) where
  continuous := by
    have : (fun w : ℂ => (⟨a * w.re, w.im⟩ : ℂ)) =
        fun w => ((a * w.re : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
      funext w
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  injective w w' e := by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 e
    exact Complex.ext (mul_left_cancel₀ ha.ne' h1) h2
  smul r _ w := by apply Complex.ext <;> (simp; try ring)
  pieces := by
    let l : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun w => ⟨a * w.re, w.im⟩
        map_add' := fun w w' => by apply Complex.ext <;> simp [mul_add]
        map_smul' := fun r w => by apply Complex.ext <;> (simp; try ring) }
    refine ⟨{l}, fun b hb => ?_, fun w => ⟨l, Finset.mem_singleton_self l, rfl⟩⟩
    rw [Finset.mem_singleton] at hb
    subst hb
    rw [det_eq_cross]
    simp [l, cross, ha]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- **A disc at a vertex in which one leg runs up and the others end below the middle line.** It
lies in any given neighbourhood of the vertex. -/
theorem exists_endDisc (G : ColouredGraph C σ U) (v : Fin G.numVertices) {i : ℕ}
    (hi : i < (G.halfEdges v).length) {W : Set S} (hW : W ∈ 𝓝[U] G.vertex v) :
    ∃ (T : ℂ → S) (q : ℕ → ℂ), IsEmbeddedDisc σ (U ∩ W) T ∧ q i = ⟨1 / 2, 1⟩ ∧
      (∀ j < (G.halfEdges v).length, j ≠ i → (q j).im < 1 / 2) ∧
      G.IsStar T unitSquare v lowerCentre ((List.range (G.halfEdges v).length).map q) := by
  obtain ⟨h, hd, hs⟩ := G.star v
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    comp_def] at hs
  obtain ⟨hm, hfr, -, hv, hlegs, huniq, hedge⟩ := hs
  set n := (G.halfEdges v).length with hn
  set d : ℕ → ℂ := fun j => bottomPoint n j - squareCentre with hd'
  set e : ℂ := -(Complex.I * d i) with he
  have hdim : ∀ j, (d j).im = -(1 / 2) := fun j => by simp [hd', squareCentre]
  have hd0 : ∀ j, d j ≠ 0 := fun j h => by simpa [h] using hdim j
  have he0 : e ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (hd0 i))
  -- coordinates of the legs
  set γ : ℕ → ℂ := fun j => d j / e with hγ
  have hdγ : ∀ j, d j = e * γ j := fun j => by rw [hγ]; field_simp
  have hα : ∀ j, j ≠ i → (γ j).re ≠ 0 := by
    intro j hj h0
    have h1 : d j = (γ j).im • d i := by
      rw [hdγ j, show γ j = ((γ j).im : ℂ) * Complex.I from Complex.ext (by simp [h0]) (by simp),
        he, Complex.real_smul]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linear_combination -((γ j).im : ℂ) * d i * Complex.I_mul_I
    have h2 : (γ j).im = 1 := by
      have := congrArg Complex.im h1
      rw [Complex.smul_im, hdim, hdim, smul_eq_mul] at this
      linarith
    rw [h2, one_smul] at h1
    have h3 := congrArg Complex.re h1
    simp [hd', bottomPoint] at h3
    exact hj (by
      have h4 : (j : ℝ) = i := by field_simp at h3; linarith
      exact_mod_cast h4)
  obtain ⟨a, ha, ha1, ha2⟩ : ∃ a : ℝ, 0 < a ∧
      (∀ j < n, j ≠ i → a * |(γ j).im| < |(γ j).re| / 2) ∧
      ∀ j < n, j ≠ i → a < |(γ j).re| := by
    have h1 : ∀ᶠ a : ℝ in 𝓝 0, ∀ j ∈ Finset.range n, j ≠ i →
        a * |(γ j).im| < |(γ j).re| / 2 ∧ a < |(γ j).re| := by
      refine (eventually_all_finite (Finset.range n).finite_toSet).2 fun j _ => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun a h => absurd hj h
      · have hp : 0 < |(γ j).re| := abs_pos.2 (hα j hj)
        filter_upwards [((continuous_id.mul continuous_const).tendsto' 0 0
            (by simp)).eventually_lt_const (half_pos hp), eventually_lt_nhds hp] with a h2 h3 _
        exact ⟨h2, h3⟩
    obtain ⟨a, h2, ha⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      eventually_mem_nhdsWithin).exists
    exact ⟨a, ha, fun j hj hji => (h2 j (Finset.mem_range.2 hj) hji).1,
      fun j hj hji => (h2 j (Finset.mem_range.2 hj) hji).2⟩
  -- the map of the square
  have hF : IsPositiveConeMap fun w : ℂ => e * (⟨a * w.re, w.im⟩ : ℂ) :=
    (IsPositiveConeMap.mul_left he0).comp (isPositiveConeMap_squeeze ha)
  have hsq : ∀ᶠ z in 𝓝 squareCentre, z ∈ openUnitSquare :=
    isOpen_openUnitSquare.mem_nhds (interior_unitSquare ▸ squareCentre_mem_interior)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hsq.and ((tendsto_nhdsWithin_iff.2
    ⟨(continuousOn_disc hd).continuousAt (hsq.mono fun _ hz => openUnitSquare_subset hz),
      hsq.mono fun _ hz => hd.mapsTo (openUnitSquare_subset hz)⟩).eventually (hv ▸ hW)))
  obtain ⟨M, hM⟩ := ((isCompact_unitSquare).image (hF.continuous.comp
    (continuous_id.sub (continuous_const (y := lowerCentre))))).isBounded.exists_norm_le
  obtain ⟨ε, hε, hεM, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (|M| + 1) < δ ∧ ε ≤ 1 := by
    refine ⟨min 1 (δ / (2 * (|M| + 1))), lt_min one_pos (by positivity), ?_, min_le_left _ _⟩
    calc min 1 (δ / (2 * (|M| + 1))) * (|M| + 1) ≤ δ / (2 * (|M| + 1)) * (|M| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < δ := by field_simp; linarith
  set R : ℂ → ℂ := fun w => squareCentre + ε • (e * (⟨a * (w - lowerCentre).re,
    (w - lowerCentre).im⟩ : ℂ)) with hR
  have hRW : ∀ w ∈ unitSquare, R w ∈ openUnitSquare ∧ h (R w) ∈ W := fun w hw => hball (by
    rw [Metric.mem_ball, dist_eq_norm, hR, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left ((hM _ (mem_image_of_mem _ hw)).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) hε.le).trans_lt hεM)
  have hRs : ∀ w ∈ unitSquare, R w ∈ openUnitSquare := fun w hw => (hRW w hw).1
  have hRi : Injective R := fun w w' h => sub_left_injective (hF.injective
    (smul_right_injective ℂ hε.ne' (add_right_injective squareCentre h)))
  -- the ends of the legs and their factors
  set ρ : ℕ → ℝ := fun j => if j = i then 3 / 4 else a / (2 * |(γ j).re|) with hρ
  set q : ℕ → ℂ := fun j => if j = i then ⟨1 / 2, 1⟩ else
    lowerCentre + ⟨ρ j * ((γ j).re / a), ρ j * (γ j).im⟩ with hq
  have hρ0 : ∀ j, j ≠ i → 0 < ρ j := fun j hj => by
    rw [hρ]; simp only [hj, if_false]; have := abs_pos.2 (hα j hj); positivity
  have hρ1 : ∀ j < n, ε * ρ j ≤ 1 ∧ 0 < ε * ρ j := fun j hj => by
    rcases eq_or_ne j i with rfl | hji
    · simp only [hρ, if_true]
      exact ⟨by linarith, by positivity⟩
    · refine ⟨mul_le_one₀ hε1 (hρ0 j hji).le ?_, mul_pos hε (hρ0 j hji)⟩
      simp only [hρ, hji, if_false]
      rw [div_le_one (by have := abs_pos.2 (hα j hji); positivity)]
      linarith [ha2 j hj hji, abs_nonneg (γ j).re]
  have hqR : ∀ j (r : ℝ), R (lowerCentre + r • (q j - lowerCentre)) =
      squareCentre + (ε * ρ j * r) • d j := fun j r => by
    rw [hR]
    simp only [add_sub_cancel_left]
    rw [hdγ j, mul_assoc, mul_smul, mul_smul]
    congr 2
    rcases eq_or_ne j i with rfl | hji
    · have hγi : γ j = Complex.I := by
        rw [hγ, he]
        field_simp [hd0 j, Complex.I_ne_zero]
        simp
      rw [hγi, hq, hρ]
      simp only [if_true, Complex.real_smul]
      have : (⟨a * (r * ((⟨1 / 2, 1⟩ : ℂ) - lowerCentre) : ℂ).re,
          (r * ((⟨1 / 2, 1⟩ : ℂ) - lowerCentre) : ℂ).im⟩ : ℂ) =
            ((3 / 4 : ℝ) : ℂ) * (r : ℂ) * Complex.I := by
        apply Complex.ext <;> (simp [lowerCentre]; try ring)
      rw [this]
      ring
    · rw [hq]
      simp only [hji, if_false, add_sub_cancel_left, Complex.real_smul]
      have : (⟨a * ((r : ℂ) * (⟨ρ j * ((γ j).re / a), ρ j * (γ j).im⟩ : ℂ)).re,
          ((r : ℂ) * (⟨ρ j * ((γ j).re / a), ρ j * (γ j).im⟩ : ℂ)).im⟩ : ℂ) =
            (ρ j : ℂ) * (r : ℂ) * γ j := by
        apply Complex.ext <;> simp
        · field_simp
        · ring
      rw [this]
      ring
  have hside : ∀ j < n, j ≠ i →
      ((q j).re = 0 ∨ (q j).re = 1) ∧ 0 < (q j).im ∧ (q j).im < 1 / 2 := fun j hj hji => by
    have hp : 0 < |(γ j).re| := abs_pos.2 (hα j hji)
    have hre : (q j).re = 1 / 2 + (γ j).re / |(γ j).re| / 2 := by
      simp only [hq, hji, if_false, hρ, Complex.add_re, lowerCentre]
      field_simp
    have him : |(q j).im - 1 / 4| < 1 / 4 := by
      simp only [hq, hji, if_false, hρ, Complex.add_im, lowerCentre, add_sub_cancel_left, abs_mul,
        abs_div, abs_of_pos ha, abs_two, abs_abs]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith [ha1 j hj hji]
    obtain ⟨h1, h2⟩ := abs_lt.1 him
    refine ⟨?_, by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hα j hji) with h | h
    · left
      rw [hre, abs_of_neg h, div_neg, div_self h.ne]
      norm_num
    · right
      rw [hre, abs_of_pos h, div_self h.ne']
      norm_num
  have hqfr : ∀ j < n, q j ∈ frontier unitSquare := fun j hj => by
    rcases eq_or_ne j i with rfl | hji
    · refine ⟨subset_closure (by simp [hq]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num,
        by norm_num⟩), fun h => ?_⟩
      rw [interior_unitSquare] at h
      simp [hq] at h
      exact lt_irrefl (1 : ℝ) h.2.2
    · obtain ⟨hre, h0, h1⟩ := hside j hj hji
      refine ⟨subset_closure ⟨?_, h0.le, by linarith⟩, fun h => ?_⟩
      · rcases hre with h | h <;> simp [h]
      · rw [interior_unitSquare] at h
        rcases hre with hh | hh
        · exact absurd h.1.1 (by rw [hh]; exact lt_irrefl 0)
        · exact absurd h.1.2 (by rw [hh]; exact lt_irrefl 1)
  have hmI : lowerCentre ∈ interior unitSquare := interior_unitSquare ▸
    ⟨⟨by norm_num [lowerCentre], by norm_num [lowerCentre]⟩, by norm_num [lowerCentre],
      by norm_num [lowerCentre]⟩
  have hsegR : ∀ j (t : ℝ), R (((1 - t : ℝ) : ℂ) * lowerCentre + (t : ℂ) * q j) =
      ((1 - ε * ρ j * t : ℝ) : ℂ) * squareCentre + ((ε * ρ j * t : ℝ) : ℂ) * bottomPoint n j :=
    fun j t => by
    rw [show ((1 - t : ℝ) : ℂ) * lowerCentre + (t : ℂ) * q j =
      lowerCentre + t • (q j - lowerCentre) by simp [Complex.real_smul]; ring, hqR]
    simp [hd', Complex.real_smul]
    ring
  have hT : IsEmbeddedDisc σ U (h ∘ R) := isEmbeddedDisc_comp hd (continuous_const.add
    ((hF.continuous.comp (continuous_id.sub continuous_const)).const_smul ε)) hRi
    (fun w hw => openUnitSquare_subset (hRs w hw))
    (fun w hw => hRs w (openUnitSquare_subset hw))
    (isSignedAffineSelectionAt_coneMap hF hε squareCentre lowerCentre)
  refine ⟨h ∘ R, q, ⟨hT.isPLMap, hT.injOn, fun w hw => ⟨hT.mapsTo hw, (hRW w hw).2⟩, hT.positive⟩,
    by simp [hq], fun j hj hji => (hside j hj hji).2.2,
    hmI, fun x hx => ?_, by simp [hn], ?_, fun j x z hx hz => ?_,
    fun w hw => huniq w ?_, fun f t ht hft => ?_⟩
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact hqfr j hj
  · rw [hv, Function.comp_apply, hR]
    simp [lowerCentre, squareCentre, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  · obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hx
    have hjn : (List.range n)[j]? = some j := List.getElem?_range (by omega)
    obtain rfl : q j = z := by
      rw [List.getElem?_map, hjn] at hz
      simpa using hz
    obtain ⟨ψ, p0, pm, pc, pI, pg⟩ :=
      hlegs j x (bottomPoint n j) hx (by rw [List.getElem?_map, hjn]; rfl)
    obtain ⟨hr1, hr0⟩ := hρ1 j hj
    have hI : MapsTo (fun t => ε * ρ j * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg hr0.le ht.1, mul_le_one₀ hr1 ht.1 ht.2⟩
    refine ⟨fun t => ψ (ε * ρ j * t), by simp [p0],
      fun s hs t ht hst => pm (hI hs) (hI ht) (mul_lt_mul_of_pos_left hst hr0),
      pc.comp (by fun_prop) hI, pI.comp hI, fun t ht => ?_⟩
    rw [pg _ (hI ht), Function.comp_apply, hsegR]
  · obtain ⟨x, hx, hxw⟩ := hw
    exact ⟨_, openUnitSquare_subset (hRs x hx), hxw⟩
  · obtain ⟨w, hw, hwt⟩ := hft
    obtain ⟨z, hz, y, hy, hye⟩ := hedge f t ht ⟨_, openUnitSquare_subset (hRs w hw), hwt⟩
    simp only [List.mem_map, List.mem_range] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    refine ⟨q j, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, w, ?_, hwt⟩
    obtain ⟨hr1, hr0⟩ := hρ1 j hj
    have hyR : y = R w := hd.injOn (isPiece_unitSquare.segment_subset squareCentre_mem_interior
      (bottomPoint_mem_frontier hj) hy) (openUnitSquare_subset (hRs w hw)) (hye.trans hwt.symm)
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht', rfl⟩ := hy
    set r := t / (ε * ρ j)
    have hwr : w = lowerCentre + r • (q j - lowerCentre) := hRi (by
      rw [← hyR, hqR, show ε * ρ j * r = t from mul_div_cancel₀ _ hr0.ne'])
    have hr : 0 ≤ r := div_nonneg ht'.1 hr0.le
    have hr' : r ≤ 1 := by
      by_contra hlt
      have hre := congrArg Complex.re hwr
      have him := congrArg Complex.im hwr
      rcases eq_or_ne j i with rfl | hji
      · simp [hq, lowerCentre] at him
        linarith [hw.2.2, not_le.1 hlt]
      · simp [lowerCentre] at hre
        rcases (hside j hj hji).1 with h | h <;> rw [h] at hre <;>
          linarith [hw.1.1, hw.1.2, not_le.1 hlt]
    rw [hwr]
    exact ⟨1 - r, r, by linarith, hr, by ring, by module⟩

end BordismPresentation.StringNets
