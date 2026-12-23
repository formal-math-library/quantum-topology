/-
Lemmas only: flat coordinates at the node of a curve.
-/
import Canon.Lemmas.BareCurves.Node.Directions
import Canon.Lemmas.BareCurves.Node.SheetSeries
import Canon.Lemmas.BareCurves.Node.SmallSheets

/-!
# Coordinates at a node

The threefold is `ℝ³` in flat coordinates.  After a real linear change of the coordinates, a curve
with a node is near the node the union of two graphs over a half disc, or one graph over a disc.

## Main results

* `BareCurves.IsHyperbolic.exists_hasSheets`: coordinates at a hyperbolic node.
* `BareCurves.IsElliptic.exists_hasSheets`: coordinates at an elliptic node.
-/

open Filter Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

/-- The power series of a function on a half disc. -/
theorem Series.exists_inner_eq_mul {f : ℂ → ℂ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ * 2 ≤ r)
    (hf : ContDiffOn ℝ ∞ f (halfDisc r)) (hd : DifferentiableOn ℂ f (interior (halfDisc r)))
    (hr : ∀ a ∈ halfDisc r, a.im = 0 → (f a).im = 0) :
    ∃ s : Series, ∀ a : ℂ, 0 ≤ a.im → ‖a‖ ≤ 1 → f (ρ * a) = ρ * s.inner a := by
  have hn (a : ℂ) : ‖ρ * a‖ = ρ * ‖a‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h1 {a : ℂ} (ha : a ∈ halfDisc 2) : ρ * a ∈ halfDisc r := by
    refine ⟨by simpa using mul_nonneg hρ.le ha.1, ?_⟩
    rw [hn]
    exact (mul_lt_mul_of_pos_left ha.2 hρ).trans_le hρr
  have h2 : MapsTo (fun a : ℂ => ρ * a) (interior (halfDisc 2)) (interior (halfDisc r)) :=
    fun a ha => by
      rw [interior_halfDisc] at ha ⊢
      refine ⟨?_, mem_ball_zero_iff.2 (h1 ⟨ha.1.le, mem_ball_zero_iff.1 ha.2⟩).2⟩
      simpa using mul_pos hρ ha.1
  obtain ⟨s, -, hs⟩ := exists_contDiffOn_inner (P := ℝ) isOpen_univ one_lt_two
    (f := fun _ a => (ρ : ℂ)⁻¹ * f (ρ * a))
    (contDiffOn_const.mul (hf.comp (contDiff_const.mul contDiff_snd).contDiffOn
      fun q hq => h1 hq.2))
    (fun _ _ => (hd.comp (differentiableOn_id.const_mul _) h2).const_mul _)
    fun _ _ a ha h0 => by
      rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, hr _ (h1 ha) (by simp [h0]), mul_zero]
  refine ⟨s 0, fun a ha ha' => ?_⟩
  rw [hs 0 (mem_univ _) a ⟨ha, ha'.trans_lt one_lt_two⟩ ha', mul_inv_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 hρ.ne'

/-- The power series of a holomorphic function on a disc. -/
theorem Series.exists_inner_add_eq_mul {f : ℂ → ℂ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ * 2 ≤ r)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) (hd : DifferentiableOn ℂ f (ball 0 r)) :
    ∃ s s' : Series, ∀ a : ℂ, ‖a‖ ≤ 1 →
      f (ρ * a) = ρ * (s.inner a + Complex.I * s'.inner a) := by
  have h1 {a : ℂ} (ha : a ∈ ball (0 : ℂ) 2) : ρ * a ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 ha) hρ).trans_le hρr
  obtain ⟨s, s', -, -, hs⟩ := Series.exists_contDiffOn_inner_add (P := ℝ) isOpen_univ one_lt_two
    (f := fun _ a => (ρ : ℂ)⁻¹ * f (ρ * a))
    (contDiffOn_const.mul (hf.comp (contDiff_const.mul contDiff_snd).contDiffOn
      fun q hq => h1 hq.2))
    (fun _ _ => (hd.comp (differentiableOn_id.const_mul _) fun a ha => h1 ha).const_mul _)
  refine ⟨s 0, s' 0, fun a ha => ?_⟩
  rw [hs 0 (mem_univ _) a ha, mul_inv_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 hρ.ne'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {u : BareMap (range i)} {w : ℝ → u.carrier → X}

/-- Flat coordinates at a hyperbolic node, in which the boundary has the directions `(1, 1, 0)` and
`(1, -1, 0)`. -/
theorem IsHyperbolic.exists_isFlatChart (hflat : IsFlat J' i (range u.toFun) t₀)
    (hu : u.IsHolomorphic (fun _ => J' t₀)) (hw : IsMotion J' t₀ u w)
    (hw' : IsHyperbolic E t₀ u w) :
    ∃ P : Fin 2 → u.carrier, (∀ k, P k ∈ (𝓡∂ 2).boundary u.carrier) ∧ Function.Injective P ∧
      (∀ x y, u.toFun x = u.toFun y → x = y ∨ ∃ k, y = P k) ∧
      ∃ (φ : ℝ → X → Fin 3 → ℂ) (U : Set (ℝ × X)), IsFlatChart J' i φ U ∧
        (∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), ∃ x, (t₀, x) ∈ U ∧ φ t₀ x = z) ∧
        ∀ k, (t₀, u.toFun (P k)) ∈ U ∧ φ t₀ (u.toFun (P k)) = 0 ∧
          ∀ j, partialDeriv (fun x => φ t₀ (u.toFun x) j) 1 (P k) =
            (![1, ![1, -1] k, 0] : Fin 3 → ℂ) j := by
  obtain ⟨-, p, hp, q, hq, hpq, hinj, hli⟩ := hw'
  have hupq : u.toFun p = u.toFun q := (hinj p q).2 (.inr rfl)
  obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
  obtain ⟨U, φ, hUo, hmU, hφ, hφi, h⟩ := hflat m ⟨p, hm.symm⟩
  have hfc : IsFlatChart J' i φ U := ⟨hUo, hφ, hφi, fun q hq => (h q hq).1,
    fun q hq => (h q hq).2.1, fun q hq => (h q hq).2.2⟩
  rw [hm] at hmU
  obtain ⟨D, hD, hDi, hDJ⟩ := hfc.exists_hasMFDerivAt hmU
  obtain ⟨hs, b, hb, hli', hb0, hb1, -⟩ := hfc.exists_hyperbolic hu hw hp hq hupq hli hmU hD
  obtain ⟨L, hL, hLb⟩ := exists_continuousLinearEquiv (b' := ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]])
    hb (by
      intro k j
      fin_cases k <;> fin_cases j <;> simp) hli' (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h3 := congrFun hg
      simp only [Fin.sum_univ_three] at h3
      have h4 : (g 0 : ℂ) + g 1 = 0 := by simpa using h3 0
      have h5 : (g 0 : ℂ) - g 1 = 0 := by simpa [← sub_eq_add_neg] using h3 1
      have h6 : (g 2 : ℂ) = 0 := by simpa using h3 2
      norm_cast at h4 h5 h6
      intro k
      fin_cases k
      · change g 0 = 0
        linarith
      · change g 1 = 0
        linarith
      · exact h6)
  have hc (j) : (φ t₀ (u.toFun p) j).im = 0 := (hfc.mem_range_iff _ hmU).1 (u.mapsTo_boundary hp) j
  have h0 : L (φ t₀ (u.toFun p) - φ t₀ (u.toFun p)) = 0 := by rw [sub_self, map_zero]
  have hP (k : Fin 2) : u.toFun (![p, q] k) = u.toFun p := by
    fin_cases k
    exacts [rfl, hupq.symm]
  refine ⟨![p, q], fun k => ?_, ?_, fun x y hxy => ?_, fun t x => L (φ t x - φ t₀ (u.toFun p)), U,
    hfc.affine hL hc, ?_, fun k => ⟨?_, ?_, fun j => ?_⟩⟩
  · fin_cases k
    exacts [hp, hq]
  · intro k l hkl
    fin_cases k <;> fin_cases l
    exacts [rfl, (hpq hkl).elim, (hpq hkl.symm).elim, rfl]
  · refine ((hinj x y).1 hxy).imp_right fun h3 => ?_
    rcases Sym2.eq_iff.1 h3 with ⟨-, h4⟩ | ⟨-, h4⟩
    exacts [⟨1, h4⟩, ⟨0, h4⟩]
  · have h3 := (hfc.affine hL hc).eventually_exists_eq hmU (hasMFDerivAt_affine hD L _)
      (L.surjective.comp hs)
    rwa [h0] at h3
  · rwa [hP]
  · rw [hP]
    exact h0
  · rw [partialDeriv_apply hu.1 (hasMFDerivAt_affine (by rwa [hP]) L _)]
    fin_cases k
    exacts [congrFun ((congrArg L hb0).trans (hLb 0)) j,
      congrFun ((congrArg L hb1).trans (hLb 1)) j]

/-- **Coordinates at a hyperbolic node**: in a flat chart the curve is there the union of two graphs
over a half disc, and the first component of their difference is close to `2 * a`. -/
theorem IsHyperbolic.exists_hasSheets (hflat : IsFlat J' i (range u.toFun) t₀)
    (hu : u.IsHolomorphic (fun _ => J' t₀)) (hw : IsMotion J' t₀ u w)
    (hw' : IsHyperbolic E t₀ u w) :
    ∃ (φ : ℝ → X → Fin 3 → ℂ) (U : Set (ℝ × X)) (κ : Fin 2 → ℂ → u.carrier),
      HasSheets J' i t₀ u.toFun φ U (halfDisc 2) κ ∧ ∃ (x y : Series × Series) (β : Series),
        HasSheetSeries φ (halfDisc 2) κ ![1, -1] t₀ u.toFun x y ∧ ‖y.1 - monomial 1‖ ≤ 1 / 8 ∧
          y.1 0 = 0 ∧ y.2 = mulInner β y.1 := by
  obtain ⟨P, hP, hPi, hinj, φ, U, hφ, hs, hk⟩ := hw'.exists_isFlatChart hflat hu hw
  have hN : IsOpen {x | (t₀, u.toFun x) ∈ U} :=
    hφ.isOpen.preimage (continuous_const.prodMk u.continuous_toFun)
  have hf := hφ.isHolomorphicFunctionOn hu.1 hu.2
  have hfb {x : u.carrier} (hx : (t₀, u.toFun x) ∈ U) (hxb : x ∈ (𝓡∂ 2).boundary u.carrier)
      (j : Fin 3) : (φ t₀ (u.toFun x) j).im = 0 :=
    (hφ.mem_range_iff _ hx).1 (u.mapsTo_boundary hxb) j
  choose r hr G hG hG0 hGN using fun k => exists_isEdgeDisc hN (hf 0)
    (fun x hx hxb => hfb hx hxb 0) (hk k).1 (hP k) (congrFun (hk k).2.1 0) (by
      rw [(hk k).2.2 0]
      exact one_pos)
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ k, ρ * 2 ≤ r k := by
    refine ⟨min (r 0) (r 1) / 2, half_pos (lt_min (hr 0) (hr 1)), fun k => ?_⟩
    rw [div_mul_cancel₀ _ two_ne_zero]
    fin_cases k
    exacts [min_le_left _ _, min_le_right _ _]
  choose s hs' using fun k (j : Fin 3) => Series.exists_inner_eq_mul
    (f := fun a => φ t₀ (u.toFun (G k a)) j) hρ (hρr k)
    (contMDiffOn_iff_contDiffOn.1 ((hf j).1.comp (hG k).contMDiffOn fun a ha => (hGN k a ha).1))
    (differentiableOn_comp_coordinate hN (hf 0) (hf j) isOpen_interior
      ((hG k).contMDiffOn.mono interior_subset) fun a ha => hGN k a (interior_subset ha))
    fun a ha h0 => hfb (hGN k a ha).1 (((hG k).mem_boundary_iff a ha).2 h0) j
  have hC (k) : {a : ℂ | 0 ≤ a.im} ∩ ball 0 (r k) = halfDisc (r k) := (halfDisc_eq _).symm
  have := BareCurves.exists_hasSheets hφ hu.1 hs (C := {a | 0 ≤ a.im}) (.inl rfl) hr
    (fun k => by
      rw [hC]
      exact (hG k).isOpenEmbedding)
    (fun k => by
      rw [hC]
      exact (hG k).contMDiffOn) (fun k a ha => by
      rw [hC] at ha
      rw [(hG k).mem_boundary_iff a ha, Complex.interior_setOfPred_le_im]
      exact ⟨fun h => h.not_gt, fun h => le_antisymm (not_lt.1 h) ha.1⟩)
    (by simpa only [hG0] using hPi) (fun k a ha => by
      rw [hC] at ha
      exact hGN k a ha) (by simpa only [hG0] using hinj) (ε := ![1, -1]) (fun k => by
      fin_cases k <;> simp) (fun α β h => by
      have h1 : (α : ℂ) + β = 0 := by simpa using h 0
      have h2 : (α : ℂ) - β = 0 := by simpa [← sub_eq_add_neg] using h 1
      norm_cast at h1 h2
      constructor <;> linarith) hρ (x := ((2 : ℝ)⁻¹ • (s 0 1 + s 1 1), (2 : ℝ)⁻¹ • (s 0 2 + s 1 2)))
      (y := ((2 : ℝ)⁻¹ • (s 0 1 - s 1 1), (2 : ℝ)⁻¹ • (s 0 2 - s 1 2))) (fun k a ha ha1 => ?_)
      (fun k => by rw [hG0, (hk k).2.1]) fun k j => by rw [hG0, (hk k).2.2 j]
  · rw [← halfDisc_eq] at this
    exact this.imp fun φ' h => ⟨U, h⟩
  · have h1 : ρ * a ∈ halfDisc (r k) := by
      refine ⟨by simpa using mul_nonneg hρ.le ha, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      nlinarith [hρr k]
    have h2 (j : Fin 3) : (s k j).inner a = ((2 : ℝ)⁻¹ • (s 0 j + s 1 j)).inner a +
        (![1, -1] k : ℂ) * ((2 : ℝ)⁻¹ • (s 0 j - s 1 j)).inner a := by
      simp only [inner_eq_sum ha1, map_smul, map_add, map_sub, Complex.real_smul]
      fin_cases k <;> simp <;> ring
    ext j
    fin_cases j
    exacts [(hGN k _ h1).2, (hs' k 1 a ha ha1).trans (congrArg ((ρ : ℂ) * ·) (h2 1)),
      (hs' k 2 a ha ha1).trans (congrArg ((ρ : ℂ) * ·) (h2 2))]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Flat coordinates at an elliptic node, in which the curve has the direction `(1, i, 0)`. -/
theorem IsElliptic.exists_isFlatChart (hflat : IsFlat J' i (range u.toFun) t₀)
    (hu : u.IsHolomorphic (fun _ => J' t₀)) (hw' : IsElliptic E t₀ u w) :
    ∃ p ∈ (𝓡∂ 2).interior u.carrier, ∃ (φ : ℝ → X → Fin 3 → ℂ) (U : Set (ℝ × X)),
      IsFlatChart J' i φ U ∧ (∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), ∃ x, (t₀, x) ∈ U ∧ φ t₀ x = z) ∧
        (t₀, u.toFun p) ∈ U ∧ φ t₀ (u.toFun p) = 0 ∧
          ∀ j, partialDeriv (fun x => φ t₀ (u.toFun x) j) 1 p =
            (![1, Complex.I, 0] : Fin 3 → ℂ) j := by
  obtain ⟨-, p, hp, hpi, hli⟩ := hw'
  obtain ⟨m, hm⟩ := (hpi p hp).2 rfl
  obtain ⟨U, φ, hUo, hmU, hφ, hφi, h⟩ := hflat m ⟨p, hm.symm⟩
  have hfc : IsFlatChart J' i φ U := ⟨hUo, hφ, hφi, fun q hq => (h q hq).1,
    fun q hq => (h q hq).2.1, fun q hq => (h q hq).2.2⟩
  have hpU : (t₀, u.toFun p) ∈ U := hm ▸ hmU
  obtain ⟨D, hD, hDi, hDJ⟩ := hfc.exists_hasMFDerivAt hpU
  obtain ⟨hs, b, hb, hli', hb0, -⟩ := hfc.exists_elliptic hu hm (hli m hm) hpU hD
  obtain ⟨L, hL, hLb⟩ := exists_continuousLinearEquiv (b' := fun k => Pi.single k 1) hb (by
    intro k j
    rw [Pi.single_apply]
    split_ifs <;> simp) hli' (by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    simpa [Pi.single_apply] using congrFun hg k)
  have hc (j) : (φ t₀ (u.toFun p) j).im = 0 :=
    (hfc.mem_range_iff _ hpU).1 ((hpi p hp).2 rfl) j
  refine ⟨p, hp, fun t x => L (φ t x - φ t₀ (u.toFun p)), U, hfc.affine hL hc, ?_, hpU, ?_,
    fun j => ?_⟩
  · have h3 := (hfc.affine hL hc).eventually_exists_eq hpU (hasMFDerivAt_affine hD L _)
      (L.surjective.comp hs)
    rwa [sub_self, map_zero] at h3
  · beta_reduce
    rw [sub_self, map_zero]
  · rw [partialDeriv_apply hu.1 (hasMFDerivAt_affine hD L _)]
    have h2 : L (b 0 + Complex.I • b 1) = Pi.single 0 1 + Complex.I • Pi.single 1 1 := by
      rw [map_add, map_smul, hLb, hLb]
    refine (congrFun ((congrArg L hb0).trans h2) j).trans ?_
    fin_cases j <;> simp

/-- **Coordinates at an elliptic node**: in a flat chart the curve is there a graph over a disc, and
the imaginary part of its second component is close to `a`. -/
theorem IsElliptic.exists_hasSheets (hflat : IsFlat J' i (range u.toFun) t₀)
    (hu : u.IsHolomorphic (fun _ => J' t₀)) (hw' : IsElliptic E t₀ u w) :
    ∃ (φ : ℝ → X → Fin 3 → ℂ) (U : Set (ℝ × X)) (κ : Fin 1 → ℂ → u.carrier),
      HasSheets J' i t₀ u.toFun φ U (ball 0 2) κ ∧ ∃ (x y : Series × Series) (β : Series),
        HasSheetSeries φ (ball 0 2) κ ![Complex.I] t₀ u.toFun x y ∧ ‖y.1 - monomial 1‖ ≤ 1 / 8 ∧
          y.1 0 = 0 ∧ y.2 = mulInner β y.1 := by
  obtain ⟨p, hp, φ, U, hφ, hs, hpU, hp0, hpd⟩ := hw'.exists_isFlatChart hflat hu
  have hN : IsOpen {x | (t₀, u.toFun x) ∈ U} :=
    hφ.isOpen.preimage (continuous_const.prodMk u.continuous_toFun)
  have hf := hφ.isHolomorphicFunctionOn hu.1 hu.2
  obtain ⟨r, hr, G, hG, hGs, hGi, hG0, hGN⟩ := exists_isOpenEmbedding_ball hN (hf 0) hpU hp
    (congrFun hp0 0) (by
      rw [hpd 0]
      exact one_ne_zero)
  have hρ : 0 < r / 2 := half_pos hr
  choose s s' hs' using fun j : Fin 3 => Series.exists_inner_add_eq_mul
    (f := fun a => φ t₀ (u.toFun (G a)) j) hρ (div_mul_cancel₀ r two_ne_zero).le
    (contMDiffOn_iff_contDiffOn.1 ((hf j).1.comp hGs fun a ha => (hGN a ha).1))
    (differentiableOn_comp_coordinate hN (hf 0) (hf j) isOpen_ball hGs hGN)
  have := BareCurves.exists_hasSheets hφ hu.1 hs (C := univ) (.inr rfl) (G := fun _ : Fin 1 => G)
    (r := fun _ => r) (fun _ => hr) (fun _ => by rwa [univ_inter]) (fun _ => by rwa [univ_inter])
    (fun _ a ha => by
      rw [interior_univ, ← ModelWithCorners.compl_interior]
      exact iff_of_false (not_not_intro (hGi a ha.2)) (not_not_intro (mem_univ a)))
    (Function.injective_of_subsingleton _) (fun _ a ha => hGN a ha.2) (fun x y h => .inl (hw'.1 h))
    (ε := ![Complex.I]) (fun k => by
      fin_cases k
      simp) (fun α β h => by
      have h1 := h 0
      exact ⟨by simpa using congrArg Complex.re h1, by simpa using congrArg Complex.im h1⟩) hρ
      (x := (s 1, s 2)) (y := (s' 1, s' 2)) (fun k a _ ha1 => ?_) (fun _ => by rw [hG0, hp0])
      fun k j => by
        rw [hG0, hpd j]
        fin_cases k
        rfl
  · rw [univ_inter] at this
    exact this.imp fun φ' h => ⟨U, h⟩
  · have h1 : (r / 2 : ℝ) * a ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      nlinarith
    fin_cases k
    ext j
    fin_cases j
    exacts [(hGN _ h1).2, hs' 1 a ha1, hs' 2 a ha1]

end BareCurves
