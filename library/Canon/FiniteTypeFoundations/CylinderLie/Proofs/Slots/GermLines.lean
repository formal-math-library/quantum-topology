/-
A germ at the lines which turns along no line is a homeomorphism supported near them.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermStraighten
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineGerm

/-!
# Germs at the straight lines

Read in the coordinates round one of the lines, a germ for the straight tangle is a germ along a
line as in `FiniteTypeFoundations.LineGerms`.  Its conformal factor is a path of nonzero numbers
which is one at both ends; when it has a logarithm that vanishes at both ends on every line, the
germ is near the lines a homeomorphism of space supported in a compact set off any given closed
set away from the lines, and this homeomorphism keeps the orientation.

## Main definitions and results

* `FiniteTypeFoundations.Slots.lineAxisChart`: the coordinates round a line.
* `FiniteTypeFoundations.Slots.lineFactor`: the conformal factor along a line.
* `FiniteTypeFoundations.Slots.IsLineGerm.exists_homeomorph`: the homeomorphism.
-/

open Set Filter Metric Topology TopManifold FiniteTypeFoundations.LocalDegree
open FiniteTypeFoundations.LineGerms
open Canon.SlabTangle (straight)
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations.LineGerms

/-- The determinant of `x ↦ α x + β x̄`. -/
theorem det_eq_sq_sub_sq (A : ℂ →L[ℝ] ℂ) :
    A.det = ‖confPart A‖ ^ 2 - ‖antiPart A‖ ^ 2 := by
  show LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, ContinuousLinearMap.coe_coe,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_basisOneI_repr,
    apply_eq_confPart_add A (1 : ℂ), apply_eq_confPart_add A Complex.I]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- The determinant of a map of `ℂ × ℝ` which sends the axis into itself. -/
theorem det_eq_mul (A : ℂ × ℝ →L[ℝ] ℂ × ℝ) (h : (A (0, 1)).1 = 0) :
    A.det = (A (0, 1)).2 *
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (A.comp (ContinuousLinearMap.inl ℝ ℂ ℝ))).det := by
  set B := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (A.comp (ContinuousLinearMap.inl ℝ ℂ ℝ))
  let w : ℂ × ℝ →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℂ ℝ).comp
    ((A : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ).comp ((LinearMap.inl ℝ ℂ ℝ).comp (LinearMap.fst ℝ ℂ ℝ))) +
      ((A (0, 1)).2 - 1) • LinearMap.snd ℝ ℂ ℝ
  have e : (A : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) = ((B : ℂ →ₗ[ℝ] ℂ).prodMap LinearMap.id).comp
      (LinearMap.id + w.smulRight ((0 : ℂ), (1 : ℝ))) := by
    refine LinearMap.ext fun q => ?_
    have hq : q = (q.1, (0 : ℝ)) + q.2 • ((0 : ℂ), (1 : ℝ)) := by simp
    show A q = _
    conv_lhs => rw [hq, map_add, map_smul]
    refine Prod.ext ?_ ?_
    · simp [B, w, h]
    · simp [B, w]
      ring
  show LinearMap.det (A : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) = _
  rw [e, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id,
    LinearMap.det_id_add_smulRight]
  simp [w, ContinuousLinearMap.det, ← Prod.zero_eq_mk]
  ring

end FiniteTypeFoundations.LineGerms

namespace FiniteTypeFoundations.Slots

variable {m : ℕ}

/-- The coordinates round the line of index `i`. -/
def lineAxisChart (i : Fin m) : Space ≃ₜ ℂ × ℝ where
  toFun x := (lineCoord i x, x 2)
  invFun q := !₂[q.1.re + ((i : ℝ) + 1), q.1.im, q.2]
  left_inv x := by
    ext k
    fin_cases k <;> simp [lineCoord]
  right_inv q := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [lineCoord]
  continuous_toFun := (continuous_lineCoord i).prodMk (by fun_prop)
  continuous_invFun := by fun_prop

theorem lineCoord_eq_zero_iff_straight (i : Fin m) {x : Space} :
    lineCoord i x = 0 ↔ x ∈ range ((straight m 0).toFun i) := by
  simp only [mem_range, Canon.SlabTangle.straight_toFun]
  constructor
  · intro h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp [lineCoord] at h0 h1
    refine ⟨x 2, ?_⟩
    ext l
    fin_cases l <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    simp [lineCoord, Complex.ext_iff]

/-- Different lines are at distance at least one. -/
theorem one_le_add_norm {i j : Fin m} (h : i ≠ j) (x : Space) :
    1 ≤ ‖lineCoord i x‖ + ‖lineCoord j x‖ := by
  have h1 : (1 : ℝ) ≤ |((i : ℝ) + 1) - ((j : ℝ) + 1)| := by
    rw [show ((i : ℝ) + 1) - ((j : ℝ) + 1) = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) by push_cast; ring,
      ← Int.cast_abs]
    exact Int.cast_one.symm.le.trans (Int.cast_le.2 (Int.one_le_abs (sub_ne_zero.2 (fun e =>
      h (Fin.ext (Int.ofNat_inj.1 e))))))
  have h2 := Complex.abs_re_le_norm (lineCoord i x)
  have h3 := Complex.abs_re_le_norm (lineCoord j x)
  simp only [lineCoord] at h2 h3 ⊢
  have h4 := abs_sub (x 0 - ((j : ℝ) + 1)) (x 0 - ((i : ℝ) + 1))
  rw [show x 0 - ((j : ℝ) + 1) - (x 0 - ((i : ℝ) + 1)) = ((i : ℝ) + 1) - ((j : ℝ) + 1) by ring]
    at h4
  linarith

/-- The coordinates round a line read a map of space. -/
def axisRead (i : Fin m) (ψ : Space → Space) : ℂ × ℝ → ℂ × ℝ :=
  fun q => lineAxisChart i (ψ ((lineAxisChart i).symm q))

/-- The conformal factor along a line of a map of space which keeps the line. -/
def lineFactor (i : Fin m) (ψ : Space → Space) (t : ℝ) : ℂ :=
  confPart (crossDeriv (fun q => (axisRead i ψ q).1) (0, t))

variable {ψ : Space → Space} {U : Set Space}

/-- The coordinates round a line as an affine map. -/
theorem lineAxisChart_eq (i : Fin m) : ∃ L : Space ≃L[ℝ] ℂ × ℝ,
    (∀ x, lineAxisChart i x = L (x - !₂[(i : ℝ) + 1, 0, 0])) ∧
      ∀ q, (lineAxisChart i).symm q = L.symm q + !₂[(i : ℝ) + 1, 0, 0] := by
  let L : Space ≃L[ℝ] ℂ × ℝ := (LinearEquiv.mk (LinearMap.mk
    ⟨fun x : Space => ((⟨x 0, x 1⟩ : ℂ), x 2), fun x y => by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp⟩ fun c x => by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp)
    (fun q => !₂[q.1.re, q.1.im, q.2]) (fun x => by ext k; fin_cases k <;> simp)
    (fun q => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp)).toContinuousLinearEquiv
  refine ⟨L, fun x => ?_, fun q => ?_⟩
  · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [lineAxisChart, lineCoord, L]
  · ext k
    fin_cases k <;> simp [lineAxisChart, L]

/-- The read map is differentiable with the same determinant. -/
theorem det_fderiv_axisRead (i : Fin m) {q : ℂ × ℝ}
    (hψ : DifferentiableAt ℝ ψ ((lineAxisChart i).symm q)) :
    DifferentiableAt ℝ (axisRead i ψ) q ∧
      (fderiv ℝ (axisRead i ψ) q).det = (fderiv ℝ ψ ((lineAxisChart i).symm q)).det := by
  obtain ⟨L, hL, hL'⟩ := lineAxisChart_eq i
  have e : axisRead i ψ =
      fun q => L (ψ (L.symm q + !₂[(i : ℝ) + 1, 0, 0]) - !₂[(i : ℝ) + 1, 0, 0]) :=
    funext fun q => by rw [axisRead, hL, hL']
  rw [hL'] at hψ ⊢
  have h1 : HasFDerivAt (fun q => L.symm q + !₂[(i : ℝ) + 1, 0, 0])
      (L.symm : ℂ × ℝ →L[ℝ] Space) q := L.symm.hasFDerivAt.add_const _
  have h2 := (L : Space →L[ℝ] ℂ × ℝ).hasFDerivAt.comp q
    ((hψ.hasFDerivAt.comp q h1).sub_const !₂[(i : ℝ) + 1, 0, 0])
  rw [e]
  refine ⟨h2.differentiableAt, ?_⟩
  rw [show (fun q => L (ψ (L.symm q + !₂[(i : ℝ) + 1, 0, 0]) - !₂[(i : ℝ) + 1, 0, 0])) =
    (L : Space →L[ℝ] ℂ × ℝ) ∘ fun x => (ψ ∘ fun q => L.symm q + !₂[(i : ℝ) + 1, 0, 0]) x -
      !₂[(i : ℝ) + 1, 0, 0] from rfl, h2.fderiv]
  exact LinearMap.det_conj _ L.toLinearEquiv

/-- A map which is the identity outside a compact set is the identity at great heights. -/
theorem exists_height_bound (i : Fin m) {C : Set Space} (hC : IsCompact C) :
    ∃ T : ℝ, 0 < T ∧ ∀ q : ℂ × ℝ, T ≤ |q.2| → (lineAxisChart i).symm q ∉ C := by
  obtain ⟨r, hr⟩ := (hC.image (lineAxisChart i).continuous).isBounded.subset_ball 0
  refine ⟨max r 1, lt_max_of_lt_right one_pos, fun q hq hm => ?_⟩
  have h := mem_ball_zero_iff.1 (hr ⟨_, hm, (lineAxisChart i).apply_symm_apply q⟩)
  have := (norm_snd_le q).trans_lt h
  rw [Real.norm_eq_abs] at this
  linarith [le_max_left r 1]

/-- A germ at the straight lines reads round one of them as a map which is differentiable there,
keeps the line, moves the heights upwards and is positive across the line. -/
theorem IsLineGerm.axisRead_spec (hψ : IsLineGerm (straight m 0) ψ U) (i : Fin m) :
    ContDiffOn ℝ 1 (axisRead i ψ) ((lineAxisChart i).symm ⁻¹' U) ∧
      (∀ t, (lineAxisChart i).symm (0, t) ∈ U) ∧ (∀ t, (axisRead i ψ (0, t)).1 = 0) ∧
      ∀ t, 0 < fderiv ℝ (fun q => (axisRead i ψ q).2) (0, t) (0, 1) ∧
        ‖antiPart (crossDeriv (fun q => (axisRead i ψ q).1) (0, t))‖ < ‖lineFactor i ψ t‖ := by
  obtain ⟨C, hC, -, hid⟩ := hψ.eventually_id
  obtain ⟨T, hT, hTC⟩ := exists_height_bound i hC
  set κ := lineAxisChart i
  set V : Set (ℂ × ℝ) := κ.symm ⁻¹' U
  have hV : IsOpen V := hψ.isOpen.preimage κ.symm.continuous
  have hline : ∀ t, κ.symm (0, t) ∈ range ((straight m 0).toFun i) := fun t => by
    rw [← lineCoord_eq_zero_iff_straight]
    exact congrArg Prod.fst (κ.apply_symm_apply (0, t))
  have hlU : ∀ t, κ.symm (0, t) ∈ U := fun t => hψ.lines_subset
    ((lineTubes_zero_eq_iUnion m).ge (mem_iUnion.2 ⟨i, hline t⟩))
  obtain ⟨L, hL, hL'⟩ := lineAxisChart_eq i
  have hcd : ContDiff ℝ ∞ κ.symm := by
    rw [show (κ.symm : ℂ × ℝ → Space) = fun q => L.symm q + !₂[(i : ℝ) + 1, 0, 0] from funext hL']
    fun_prop
  have hcd' : ContDiff ℝ ∞ κ := by
    rw [show (κ : Space → ℂ × ℝ) = fun x => L (x - !₂[(i : ℝ) + 1, 0, 0]) from funext hL]
    fun_prop
  have hv : ContDiffOn ℝ 1 (axisRead i ψ) V :=
    ((hcd'.comp_contDiffOn (hψ.contDiffOn.comp hcd.contDiffOn fun q hq => hq))).of_le
      (by simp)
  have h0 : ∀ t, (axisRead i ψ (0, t)).1 = 0 := fun t =>
    (lineCoord_eq_zero_iff_straight i).2
      ((hψ.image_line i).subset (mem_image_of_mem ψ (hline t)))
  have hout : ∀ q : ℂ × ℝ, T ≤ |q.2| → axisRead i ψ q = q := fun q hq => by
    show κ (ψ (κ.symm q)) = q
    rw [hid _ (hTC q hq), κ.apply_symm_apply]
  have hdiff : ∀ t, DifferentiableAt ℝ ψ (κ.symm (0, t)) := fun t =>
    (hψ.contDiffOn.contDiffAt (hψ.isOpen.mem_nhds (hlU t))).differentiableAt (by simp)
  -- the derivative on the line
  set A := fun t => fderiv ℝ (axisRead i ψ) (0, t) with hA
  have hA' : ∀ t, DifferentiableAt ℝ (axisRead i ψ) (0, t) ∧ 0 < (A t).det := fun t => by
    obtain ⟨h1, h2⟩ := det_fderiv_axisRead i (hdiff t)
    exact ⟨h1, h2 ▸ hψ.det_pos _ (hlU t)⟩
  have hfst : ∀ t, fderiv ℝ (fun q => (axisRead i ψ q).1) (0, t) =
      (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (A t) := fun t =>
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp _ (hA' t).1.hasFDerivAt).fderiv
  have hsnd : ∀ t, fderiv ℝ (fun q => (axisRead i ψ q).2) (0, t) =
      (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (A t) := fun t =>
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp _ (hA' t).1.hasFDerivAt).fderiv
  have hax : ∀ t, (A t (0, 1)).1 = 0 := fun t => by
    have := fderiv_eq_crossDeriv (a := fun q => (axisRead i ψ q).1)
      ((hA' t).1.fst) h0 ((0 : ℂ), (1 : ℝ))
    rw [hfst] at this
    simpa using this
  have hprod : ∀ t, 0 < (A t (0, 1)).2 *
      (crossDeriv (fun q => (axisRead i ψ q).1) (0, t)).det := fun t => by
    have := (hA' t).2
    rw [det_eq_mul _ (hax t)] at this
    convert this using 3
    rw [crossDeriv, hfst]
    rfl
  have hβ : ∀ t, 0 < (A t (0, 1)).2 := by
    have hc : Continuous fun t => (A t (0, 1)).2 := continuous_snd.comp
      (((hv.continuousOn_fderiv_of_isOpen hV le_rfl).comp_continuous (by fun_prop)
        fun t => hlU t).clm_apply continuous_const)
    have h1 : (A (T + 1) (0, 1)).2 = 1 := by
      have he : axisRead i ψ =ᶠ[𝓝 ((0 : ℂ), T + 1)] id := by
        have ho : IsOpen {q : ℂ × ℝ | T < |q.2|} :=
          isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
        filter_upwards [ho.mem_nhds (show T < |T + 1| by
          linarith [le_abs_self (T + 1)])] with q hq
        exact hout q (le_of_lt hq)
      simp [hA, he.fderiv_eq]
    intro t
    by_contra hn
    obtain ⟨s, hs⟩ := intermediate_value_univ t (T + 1) hc
      (⟨not_lt.1 hn, by simp [h1]⟩ : (0 : ℝ) ∈ Icc ((A t (0, 1)).2) ((A (T + 1) (0, 1)).2))
    simpa [hs] using hprod s
  refine ⟨hv, hlU, h0, fun t => ⟨by rw [hsnd]; exact hβ t, ?_⟩⟩
  have h := (pos_iff_pos_of_mul_pos (hprod t)).1 (hβ t)
  rw [det_eq_sq_sub_sq, sub_pos] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

/-- A germ at the straight lines, read round one of them, is a germ along a line. -/
theorem IsLineGerm.exists_axisHomeomorph (hψ : IsLineGerm (straight m 0) ψ U) (i : Fin m)
    (hℓ : ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, Complex.exp (ℓ t) = lineFactor i ψ t) ∧
      ∃ T, ∀ t, T ≤ |t| → ℓ t = 0) {F : Set Space} (hF : IsClosed F)
    (hFl : Disjoint F (lineTubes m 0)) :
    ∃ (Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)) (T r ρ : ℝ), 0 < r ∧ r ≤ 1 / 4 ∧ 0 < ρ ∧ ρ ≤ r ∧
      (∀ x ∈ F, r < ‖lineCoord i x‖ ∨ T < |x 2|) ∧
      (∀ q, r ≤ ‖q.1‖ ∨ T ≤ |q.2| → Φ q = q) ∧
      ∀ x ∈ U, ‖lineCoord i x‖ < ρ → (lineAxisChart i).symm (Φ (lineAxisChart i x)) = ψ x := by
  obtain ⟨ℓ, hℓc, hℓe, T₁, hℓT⟩ := hℓ
  obtain ⟨C, hC, -, hid⟩ := hψ.eventually_id
  obtain ⟨T₀, hT₀, hT₀C⟩ := exists_height_bound i hC
  set T := max T₀ T₁
  set κ := lineAxisChart i
  set V : Set (ℂ × ℝ) := κ.symm ⁻¹' U
  have hV : IsOpen V := hψ.isOpen.preimage κ.symm.continuous
  obtain ⟨hv, hlU, h0, hpos⟩ := hψ.axisRead_spec i
  have hline : ∀ t, κ.symm (0, t) ∈ range ((straight m 0).toFun i) := fun t => by
    rw [← lineCoord_eq_zero_iff_straight]
    exact congrArg Prod.fst (κ.apply_symm_apply (0, t))
  have hout : ∀ q : ℂ × ℝ, T ≤ |q.2| → axisRead i ψ q = q := fun q hq => by
    show κ (ψ (κ.symm q)) = q
    rw [hid _ (hT₀C q ((le_max_left _ _).trans hq)), κ.apply_symm_apply]
  obtain ⟨s, hs, hsF⟩ := exists_tube (hF.isOpen_compl.preimage κ.symm.continuous) (T := T)
    fun t _ => fun hm => disjoint_left.1 hFl hm
      ((lineTubes_zero_eq_iUnion m).ge (mem_iUnion.2 ⟨i, hline t⟩))
  obtain ⟨r, hr, hrs, hr4⟩ : ∃ r > 0, r ≤ s ∧ r ≤ 1 / 4 :=
    ⟨min s (1 / 4), lt_min hs (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Φ, hΦ, ρ, hρ, hΦρ⟩ := exists_homeomorph_eq_germ (T := T) hV hlU hv h0
    (fun q _ => hout q)
    (fun t => (hpos t).1.ne') (fun t => (hpos t).2)
    hℓc hℓe (fun t ht => hℓT t ((le_max_right _ _).trans ht)) hr
  refine ⟨Φ, T, r, min ρ r, hr, hr4, lt_min hρ hr, min_le_right _ _, fun x hx => ?_, hΦ,
    fun x hx hxρ => ?_⟩
  · by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    exact hsF (κ x) (hn.1.trans hrs) (abs_le.1 hn.2) (by simpa using hx)
  · have hxV : κ x ∈ V := by simpa [V] using hx
    rw [hΦρ _ hxV (hxρ.trans_le (min_le_left _ _))]
    simp [axisRead, κ]

/-- **A germ which turns along no line.**  It is near the lines a homeomorphism of space which
keeps the orientation and moves only a compact set off a given closed set away from the lines. -/
theorem IsLineGerm.exists_homeomorph (hψ : IsLineGerm (straight m 0) ψ U)
    (hℓ : ∀ i : Fin m, ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, Complex.exp (ℓ t) = lineFactor i ψ t) ∧
      ∃ T, ∀ t, T ≤ |t| → ℓ t = 0) {F : Set Space} (hF : IsClosed F)
    (hFl : Disjoint F (lineTubes m 0)) :
    ∃ H : Space ≃ₜ Space, (∀ x, Carries spaceClass spaceClass H x) ∧
      (∃ C, IsCompact C ∧ Disjoint C F ∧ ∀ x ∉ C, H x = x) ∧
      ∃ U' ⊆ U, IsOpen U' ∧ lineTubes m 0 ⊆ U' ∧ IsCompact U'ᶜ ∧ EqOn H ψ U' := by
  classical
  choose Φ T r ρ hr hr4 hρ hρr hFr hΦ hΦψ using
    fun i => hψ.exists_axisHomeomorph i (hℓ i) hF hFl
  let h : Fin m → Space ≃ₜ Space := fun i =>
    ((lineAxisChart i).trans (Φ i)).trans (lineAxisChart i).symm
  have hfix : ∀ i x, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2| → h i x = x := fun i x hx => by
    simp only [h, Homeomorph.trans_apply]
    rw [hΦ i (lineAxisChart i x) hx, Homeomorph.symm_apply_apply]
  have hfix' : ∀ i x, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2| → (h i).symm x = x := fun i x hx =>
    (h i).symm_apply_eq.2 (hfix i x hx).symm
  have hfar : ∀ {i j : Fin m}, i ≠ j → ∀ x, ‖lineCoord i x‖ ≤ 1 / 2 → r j ≤ ‖lineCoord j x‖ :=
    fun hij x hx => by linarith [one_le_add_norm hij x, hr4 ‹_›]
  -- one of the tubes at most matters at each point
  have key : ∀ (k : Fin m → Space ≃ₜ Space),
      (∀ i x, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2| → k i x = x) →
      ∃ K : Space → Space, Continuous K ∧ (∀ i x, ‖lineCoord i x‖ ≤ 1 / 2 → K x = k i x) ∧
        ∀ x, (∀ i, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2|) → K x = x := by
    intro k hk
    let K : Space → Space := fun x =>
      if hx : ∃ i, ‖lineCoord i x‖ < r i then k hx.choose x else x
    have hK1 : ∀ i x, ‖lineCoord i x‖ ≤ 1 / 2 → K x = k i x := fun i x hx => by
      simp only [K]
      split_ifs with h'
      · by_cases he : h'.choose = i
        · rw [he]
        · exact absurd h'.choose_spec (not_lt.2 (hfar (Ne.symm he) x hx))
      · exact (hk i x (Or.inl (not_lt.1 fun hl => h' ⟨i, hl⟩))).symm
    have hK2 : ∀ x, (∀ i, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2|) → K x = x := fun x hx => by
      simp only [K]
      split_ifs with h'
      · exact hk _ x (hx _)
      · rfl
    refine ⟨K, continuous_iff_continuousAt.2 fun x => ?_, hK1, hK2⟩
    by_cases hx : ∃ i : Fin m, ‖lineCoord i x‖ < 1 / 2
    · obtain ⟨i, hi⟩ := hx
      refine (k i).continuous.continuousAt.congr ?_
      filter_upwards [(continuous_lineCoord i).norm.continuousAt.eventually
        (eventually_lt_nhds hi)] with y hy
      exact (hK1 i y (le_of_lt hy)).symm
    · refine continuousAt_id.congr ?_
      have hev : ∀ᶠ y in 𝓝 x, ∀ i : Fin m, r i ≤ ‖lineCoord i y‖ := eventually_all.2 fun i =>
        ((continuous_lineCoord i).norm.continuousAt.eventually (eventually_gt_nhds
          (show r i < ‖lineCoord i x‖ by linarith [hr4 i, not_lt.1 fun hl => hx ⟨i, hl⟩]))).mono
            fun y hy => le_of_lt hy
      filter_upwards [hev] with y hy
      exact (hK2 y fun i => Or.inl (hy i)).symm
  obtain ⟨K, hKc, hK1, hK2⟩ := key h hfix
  obtain ⟨K', hK'c, hK'1, hK'2⟩ := key (fun i => (h i).symm) hfix'
  have hstay : ∀ (k : Space ≃ₜ Space) (i : Fin m),
      (∀ x, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2| → k x = x) →
      ∀ x, ‖lineCoord i x‖ < r i → ‖lineCoord i (k x)‖ ≤ 1 / 2 := fun k i hk x hx => by
    by_contra hn
    have he : k (k x) = k x := hk _ (Or.inl (by linarith [hr4 i, not_le.1 hn]))
    rw [k.injective he] at hn
    linarith [hr4 i, not_le.1 hn]
  have hinv : ∀ (k : Fin m → Space ≃ₜ Space) (f g : Space → Space),
      (∀ i x, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2| → k i x = x) →
      (∀ i x, ‖lineCoord i x‖ ≤ 1 / 2 → f x = k i x) →
      (∀ x, (∀ i, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2|) → f x = x) →
      (∀ i x, ‖lineCoord i x‖ ≤ 1 / 2 → g x = (k i).symm x) →
      (∀ x, (∀ i, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2|) → g x = x) → ∀ x, g (f x) = x := by
    intro k f g hk hf1 hf2 hg1 hg2 x
    by_cases hx : ∃ i, ‖lineCoord i x‖ < r i
    · obtain ⟨i, hi⟩ := hx
      rw [hf1 i x (by linarith [hr4 i]), hg1 i _ (hstay (k i) i (hk i) x hi)]
      exact (k i).symm_apply_apply x
    · have hall : ∀ i, r i ≤ ‖lineCoord i x‖ ∨ T i ≤ |x 2| := fun i =>
        Or.inl (not_lt.1 fun hl => hx ⟨i, hl⟩)
      rw [hf2 x hall, hg2 x hall]
  let H : Space ≃ₜ Space :=
    { toFun := K
      invFun := K'
      left_inv := hinv h K K' hfix hK1 hK2 hK'1 hK'2
      right_inv := hinv (fun i => (h i).symm) K' K hfix' hK'1 hK'2 hK1 hK2
      continuous_toFun := hKc
      continuous_invFun := hK'c }
  -- the moved part
  set C : Set Space := ⋃ i, (lineAxisChart i).symm '' (closedBall (0 : ℂ) (r i) ×ˢ Icc (-T i) (T i))
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_support (r i) (T i)).image (lineAxisChart i).symm.continuous
  have hCF : Disjoint C F := disjoint_left.2 fun x hx hxF => by
    obtain ⟨i, q, ⟨hq1, hq2⟩, rfl⟩ := mem_iUnion.1 hx
    have h1 := congrArg Prod.fst ((lineAxisChart i).apply_symm_apply q)
    have h2 := congrArg Prod.snd ((lineAxisChart i).apply_symm_apply q)
    replace h1 : lineCoord i ((lineAxisChart i).symm q) = q.1 := h1
    replace h2 : (lineAxisChart i).symm q 2 = q.2 := h2
    rcases hFr i _ hxF with h | h
    · rw [h1] at h
      linarith [mem_closedBall_zero_iff.1 hq1]
    · rw [h2] at h
      linarith [abs_le.2 ⟨hq2.1, hq2.2⟩]
  have hCfix : ∀ x ∉ C, H x = x := fun x hx => hK2 x fun i => by
    by_contra hn
    rw [not_or, not_le, not_le] at hn
    exact hx (mem_iUnion.2 ⟨i, lineAxisChart i x, ⟨mem_closedBall_zero_iff.2 hn.1.le,
      abs_le.1 hn.2.le⟩, (lineAxisChart i).symm_apply_apply x⟩)
  obtain ⟨C₀, hC₀, -, hid⟩ := hψ.eventually_id
  refine ⟨H, fun x => ?_, ⟨C, hC, hCF, hCfix⟩,
    U ∩ ((⋃ i, {x | ‖lineCoord i x‖ < ρ i}) ∪ (C ∪ C₀)ᶜ), inter_subset_left,
    hψ.isOpen.inter ((isOpen_iUnion fun i => isOpen_lt (continuous_lineCoord i).norm
      continuous_const).union (hC.union hC₀).isClosed.isOpen_compl), fun x hx => ?_, ?_, ?_⟩
  · -- far away nothing moves
    obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem C).1 hC.ne_univ
    refine carries_of_carries isFamilyOn_spaceClass isFamilyOn_spaceClass isPreconnected_univ
      (H.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mapsTo_univ _ _)
      (mem_univ p) ((Carries.self spaceClass p).congr ?_) (mem_univ x)
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hp] with y hy
    exact (hCfix y hy).symm
  · obtain ⟨i, hi⟩ := hx
    exact ⟨hψ.lines_subset ⟨i, hi⟩, Or.inl (mem_iUnion.2 ⟨i, hi.trans_lt (hρ i)⟩)⟩
  · refine (hψ.isCompact_compl.union (hC.union hC₀)).of_isClosed_subset ?_ ?_
    · exact (hψ.isOpen.inter ((isOpen_iUnion fun i => isOpen_lt (continuous_lineCoord i).norm
        continuous_const).union (hC.union hC₀).isClosed.isOpen_compl)).isClosed_compl
    · intro x hx
      by_contra hn
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
      exact hx ⟨hn.1, Or.inr fun hm => hm.elim hn.2.1 hn.2.2⟩
  · rintro x ⟨hxU, hx | hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      show K x = ψ x
      rw [hK1 i x (by linarith [hρr i, hr4 i, (show ‖lineCoord i x‖ < ρ i from hi)]),
        ← hΦψ i x hxU hi]
      rfl
    · rw [hCfix x fun hm => hx (Or.inl hm), hid x fun hm => hx (Or.inr hm)]

end FiniteTypeFoundations.Slots

end
