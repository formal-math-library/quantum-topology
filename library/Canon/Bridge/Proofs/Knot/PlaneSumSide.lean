/-
The left summand of a plane sum in normal form, with the isotopy that brings it there.
-/
import Canon.Bridge.Proofs.Knot.ArcMove
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.NormalForm

/-!
# The side of a plane sum, carrying the other components

`Canon.Knot.exists_leftSummand` brings a closed-up side of a plane sum to normal form up to
isotopy of knots. Here the isotopy is kept: on a closed set of `x < 0` it is the straightening of
the sum, so that it carries along the other components on that side.

## Main results

* `Canon.Knot.exists_leftSummand_move`
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function

namespace Canon.Knot

open CapMoves

/-- A planar closure of the side `x < 0`, in the normal form of the sum: near the crossings and on
`x ≥ 0` it is the round circle, and on `x < 0` it has the points of the straightened sum. The
isotopy that brings it to this form straightens like that of the sum on a given closed set in
`x < 0`. -/
theorem exists_leftSummand_move {M M₁ : Knot} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hMx : ∀ t, |(|t| - 1 / 4)| ≤ δ → M.curve t 0 = unknot.curve t 0)
    (hpos : ∀ t, |t| < 1 / 4 → 0 < M.curve t 0)
    (hneg : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → M.curve t 0 < 0)
    (hy : M.curve (-(1 / 4)) 1 < M.curve (1 / 4) 1)
    (h : Link.IsPlanarClosure (-1) M₁.1 M.1)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F) (hF0 : ∀ x ∈ F, x 0 < 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ψ : AmbientIsotopy, (∀ p, ψ.toFun 1 p = straightenMap η M p) →
      ∃ (A : Knot) (δ' : ℝ) (g : CircleReparam) (Φ : AmbientIsotopy), 0 < δ' ∧ δ' ≤ 1 / 8 ∧
        (∀ t, Φ.toFun 1 (M₁.curve (g.toFun t)) = A.curve t) ∧
        (∀ p ∈ F, Φ.toFun 1 p = ψ.toFun 1 p) ∧
        (∀ t, |t| ≤ 1 / 4 + δ' → A.curve t = unknot.curve t) ∧
        (∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → A.curve t 0 < 0) ∧
        range A.curve ∩ {p | p 0 < 0} = range (M.move ψ).curve ∩ {p | p 0 < 0} := by
  have hq : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
  have hband : ∀ t, |(|t| - 1 / 4)| ≤ δ → |t - 1 / 4| ≤ δ ∨ |t - -(1 / 4)| ≤ δ := fun t ht => by
    rcases abs_choice t with e | e <;> rw [e] at ht
    · exact Or.inl ht
    · exact Or.inr (by rw [show t - -(1 / 4) = -(-t - 1 / 4) by ring, abs_neg]; exact ht)
  have h0 : M.curve (1 / 4) 0 = 0 ∧ M.curve (-(1 / 4)) 0 = 0 := by
    constructor
    · rw [hMx _ (by rw [hq]; simpa using hδ.le), unknot_quarter.1]; simp
    · rw [hMx _ (by rw [abs_neg, hq]; simpa using hδ.le), unknot_quarter.2]; simp
  have hd : ∀ t₀, (t₀ = 1 / 4 ∨ t₀ = -(1 / 4)) → ∀ J : Knot, ∀ δ : ℝ, 0 < δ →
      (∀ t, |(|t| - 1 / 4)| ≤ δ → J.curve t 0 = unknot.curve t 0) →
      deriv J.curve t₀ 0 = -sin (2 * π * t₀) * (2 * π) := by
    intro t₀ ht₀ J δ hδ hJ
    have habs : |t₀| = 1 / 4 := by rcases ht₀ with rfl | rfl <;> simp [abs_of_pos]
    have he : (fun u => J.curve u 0) =ᶠ[𝓝 t₀] fun u => cos (2 * π * u) := by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      rw [hJ u ((abs_le.2 ⟨?_, ?_⟩)), unknot_curve]
      · simp
      · linarith [abs_sub_abs_le_abs_sub t₀ u, abs_sub_comm t₀ u]
      · linarith [abs_sub_abs_le_abs_sub u t₀]
    have hc : HasDerivAt (fun u => cos (2 * π * u)) (-sin (2 * π * t₀) * (2 * π)) t₀ := by
      have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul (2 * π)
      exact ha.cos
    rw [← deriv_coord, he.deriv_eq, hc.deriv]
  have hdM := hd (1 / 4) (Or.inl rfl) M δ hδ hMx
  have hdM' := hd (-(1 / 4)) (Or.inr rfl) M δ hδ hMx
  rw [show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two] at hdM
  rw [show 2 * π * -(1 / 4) = -(π / 2) by ring, sin_neg, sin_pi_div_two] at hdM'
  -- the closing arc and its parameters
  have hout : ∀ t ∈ Ioo (1 / 4 : ℝ) (-(1 / 4) + 1), M.curve t 0 < 0 := fun t ht => by
    rcases le_or_gt t (1 / 2) with h | h
    · exact hneg t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
        (by rw [abs_of_pos (by linarith [ht.1])]; exact h)
    · rw [show M.curve t = M.curve (t - 1) by simpa using (M.periodic_curve (t - 1))]
      exact hneg _ (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
        (by rw [abs_of_neg (by linarith [ht.2])]; linarith)
  have hinI : ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4), 0 ≤ M.curve t 0 := fun t ht => by
    rcases (abs_le.2 ht).lt_or_eq with h | h
    · exact (hpos t h).le
    · rw [hMx t (by rw [h]; simpa using hδ.le), unknot_curve]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 h with rfl | rfl
      · rw [show 2 * π * (1 / 4) = π / 2 by ring]; simp
      · rw [show 2 * π * -(1 / 4) = -(π / 2) by ring]; simp
  obtain ⟨a, b, hab, hba, ea, eb, da, db, hge, hlt⟩ := exists_closingArc h
    (show -(1 / 4) < (1 / 4 : ℝ) by norm_num) (by norm_num) h0.2 h0.1
    (by rw [hdM']; nlinarith [pi_pos]) (by rw [hdM]; nlinarith [pi_pos]) hout hinI
  obtain ⟨g, ga, gb, δ₁, hδ₁, hNx⟩ := M₁.exists_reparam_crossing hab hba (ea ▸ h0.2) (eb ▸ h0.1)
    da db
  set N := M₁.reparam g with hN
  have hN4 : N.curve (1 / 4) = M.curve (1 / 4) := by rw [hN, reparam_curve, gb, eb]
  have hN4' : N.curve (-(1 / 4)) = M.curve (-(1 / 4)) := by rw [hN, reparam_curve, ga, ea]
  have hNge : ∀ t, |t| ≤ 1 / 4 → 0 ≤ N.curve t 0 := fun t ht => by
    rw [hN, reparam_curve]
    exact hge _ ⟨ga ▸ g.strictMono.monotone (abs_le.1 ht).1,
      gb ▸ g.strictMono.monotone (abs_le.1 ht).2⟩
  have hNlt : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → N.curve t 0 < 0 := fun t ht ht' => by
    rw [hN, reparam_curve]
    have key : ∀ u ∈ Ioo (1 / 4 : ℝ) (-(1 / 4) + 1), M₁.curve (g.toFun u) 0 < 0 := fun u hu =>
      hlt _ ⟨gb ▸ g.strictMono hu.1, by rw [← ga, ← g.map_add_one]; exact g.strictMono hu.2⟩
    rcases abs_choice t with e | e <;> rw [e] at ht ht'
    · exact key t ⟨ht, by linarith⟩
    · have := key (t + 1) ⟨by linarith, by linarith⟩
      rwa [g.map_add_one, M₁.periodic_curve] at this
  have hcl : Link.IsPlanarClosure (-1) N.1 M.1 := by
    have hid : M.reparam .id = M := Subtype.ext (by
      rcases M with ⟨⟨n, c, h1, h2, h3, h4⟩, (hn : n = 1)⟩
      subst hn
      simp only [reparam, ofCurve, curve, CircleReparam.id]
      congr 1
      funext i
      rw [Subsingleton.elim i ⟨0, by norm_num⟩])
    exact hid ▸ isPlanarClosure_reparam g .id h
  obtain ⟨hr, -, hz, -⟩ := isPlanarClosure_iff.1 hcl
  simp only [neg_mul, one_mul, neg_pos] at hr hz
  have hNz : ∀ t, |t| ≤ 1 / 4 → N.curve t 2 = 0 := fun t ht => hz t (by linarith [hNge t ht])
  -- the two parametrisations agree just past the crossings
  have hδm : 0 < min δ δ₁ := lt_min hδ hδ₁
  have near : ∀ t₀, (t₀ = 1 / 4 ∨ t₀ = -(1 / 4)) → ∀ t, |t - t₀| ≤ min δ δ₁ →
      |(|t| - 1 / 4)| ≤ min δ δ₁ := by
    intro t₀ ht₀ t ht
    have habs : |t₀| = 1 / 4 := by rcases ht₀ with rfl | rfl <;> simp [abs_of_pos]
    exact abs_le.2 ⟨by linarith [abs_sub_abs_le_abs_sub t₀ t, abs_sub_comm t₀ t],
      by linarith [abs_sub_abs_le_abs_sub t t₀]⟩
  have side : ∀ t₀, (t₀ = 1 / 4 ∨ t₀ = -(1 / 4)) → ∀ (F : Filter ℝ), F ≤ 𝓝 t₀ →
      (∀ᶠ t in F, 1 / 4 < |t|) → M.curve t₀ = N.curve t₀ → ∀ᶠ t in F, M.curve t = N.curve t := by
    intro t₀ ht₀ F hF habs he
    refine eventually_curve_eq ht₀ hδm
      (fun t ht => hMx t ((near t₀ ht₀ t ht).trans (min_le_left _ _)))
      (fun t ht => hNx t ((near t₀ ht₀ t ht).trans (min_le_right _ _))) he hF ?_
    have hh : ∀ᶠ t in F, |t| ≤ 1 / 2 := by
      refine (continuous_abs.continuousAt.eventually_lt_const
        (show |t₀| < 1 / 2 by rcases ht₀ with rfl | rfl <;> norm_num [abs_of_pos])).filter_mono
        hF |>.mono fun t ht => ht.le
    filter_upwards [habs, hh] with t h1 h2
    exact (hr.symm.le ⟨mem_range_self t, hneg t h1 h2⟩).1
  obtain ⟨δ₂, hδ₂, hMN⟩ : ∃ δ₂ > 0, ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 4 + δ₂ →
      M.curve t = N.curve t := by
    have hP := side (1 / 4) (Or.inl rfl) _ nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun t (ht : (1 / 4 : ℝ) < t) => ht.trans_le (le_abs_self t))
      hN4.symm
    have hQ := side (-(1 / 4)) (Or.inr rfl) _ nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun t (ht : t < -(1 / 4 : ℝ)) =>
        lt_of_lt_of_le (by linarith) (neg_le_abs t)) hN4'.symm
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hP
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hQ
    refine ⟨min (u - 1 / 4) (-(1 / 4) - l) / 2,
      half_pos (lt_min (sub_pos.2 hu) (sub_pos.2 hl)), fun t h1 h2 => ?_⟩
    have := min_le_left (u - 1 / 4) (-(1 / 4) - l)
    have := min_le_right (u - 1 / 4) (-(1 / 4) - l)
    have : 0 < min (u - 1 / 4) (-(1 / 4) - l) := lt_min (sub_pos.2 hu) (sub_pos.2 hl)
    rcases h1.eq_or_lt with e | e
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 e.symm with rfl | rfl
      · exact hN4.symm
      · exact hN4'.symm
    · rcases abs_choice t with a | a <;> rw [a] at e h2
      · exact hu' ⟨e, by linarith⟩
      · exact hl' ⟨by linarith, by linarith⟩
  have hang : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, |x| ≤ η → x ≤ 0 → circleAngle x ≤ 1 / 4 + δ₂ := by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1
      (((continuous_arccos.div_const (2 * π)).continuousAt (x := 0)).eventually_lt_const
        (show arccos 0 / (2 * π) < 1 / 4 + δ₂ by
          rw [← circleAngle, circleAngle_zero]; linarith))
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with η hη x hx _
    exact (hb (by rw [Real.dist_eq, sub_zero]; linarith)).le
  filter_upwards [eventually_isStraightenable M hy,
    eventually_isStraightenable N (by rw [hN4, hN4']; exact hy), hang] with η hηM hηN hηa ψ hψ
  obtain ⟨χ, hχ⟩ := exists_ambientIsotopy_straighten hηN
  have hagree : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 ≤ 0 → ψ.toFun 1 p = χ.toFun 1 p :=
      fun p hp => by
    rw [hψ, hχ]; exact straightenMap_congr hηa hMN hηM.1 p hp
  set N' := N.move χ with hN'
  have hN'0 : ∀ t, N'.curve t 0 = N.curve t 0 := fun t => by
    rw [hN', move_curve_apply, hχ, straightenMap_zero]
  set δ₃ := min (min (1 / 8) δ₁) (η / (4 * π)) with hδ₃
  have hη := hηN.1
  have hδ₃0 : 0 < δ₃ := lt_min (lt_min (by norm_num) hδ₁) (by positivity)
  have hδ₃1 : δ₃ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hC : ∀ t, |(|t| - 1 / 4)| ≤ δ₃ → N'.curve t = unknot.curve t := fun t ht => by
    have hx := hNx t (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : |t| ≤ 1 / 2 := by linarith [(abs_le.1 ht).2]
    have hsmall : |N.curve t 0| ≤ η / 2 := by
      rw [hx, unknot_curve]
      simp only [Matrix.cons_val_zero]
      rw [show cos (2 * π * t) = cos (2 * π * |t|) by
        rw [← cos_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]]
      calc |cos (2 * π * |t|)| = |cos (2 * π * |t|) - cos (π / 2)| := by simp
        _ ≤ |2 * π * |t| - π / 2| := abs_cos_sub_cos_le _ _
        _ = 2 * π * |(|t| - 1 / 4)| := by
          rw [show 2 * π * |t| - π / 2 = 2 * π * (|t| - 1 / 4) by ring, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        _ ≤ 2 * π * (η / (4 * π)) := by gcongr; exact ht.trans (min_le_right _ _)
        _ = η / 2 := by field_simp; ring
    rw [hN', move_curve_apply, hχ, straightenMap_eq_unknot hηN h2 hx hsmall]
  have hproj : ∀ t, |t| ≤ 1 / 4 →
      deriv N'.curve t 0 ≠ 0 ∨ deriv N'.curve t 1 ≠ 0 := fun t ht => by
    by_contra! hc
    obtain ⟨c0, c1⟩ := hc
    set p := N.curve t
    set u := deriv N.curve t
    have hu2 : u 2 = 0 := by
      simp only [u, ← deriv_coord]
      exact (uniqueDiffOn_Icc (by norm_num : -(1 / 4 : ℝ) < 1 / 4) t (abs_le.1 ht)).eq_deriv
        (Icc (-(1 / 4) : ℝ) (1 / 4))
        ((N.contDiff_curve_apply 2).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun s hs => hNz s (abs_le.2 hs))
          (hNz t ht))
    have hu0 : u 0 = 0 := by
      rw [← c0, ← deriv_coord N', ← deriv_coord N]
      exact congrArg (deriv · t) (funext fun s => (hN'0 s).symm)
    have hline : HasDerivAt (fun s : ℝ => χ.toFun 1 (p + s • u) 1)
        ((fderiv ℝ (χ.toFun 1) p u) 1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => p + s • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        ((((χ.smooth_at 1).differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt_of_eq 0 h1
          (by simp))
    set α := 1 + plateau (η / 2) η (p 0) * (legScale N (p 0) - 1)
    have hline' : HasDerivAt (fun s : ℝ => χ.toFun 1 (p + s • u) 1) (α * u 1) 0 := by
      have he : (fun s : ℝ => χ.toFun 1 (p + s • u) 1) = fun s => α * (p 1 + s * u 1) +
          plateau (η / 2) η (p 0) *
            (√(1 - p 0 ^ 2) - legScale N (p 0) * N.curve (circleAngle (p 0)) 1) :=
          funext fun s => by
        simp [hχ, straightenMap, sliceMap, hu0, α]
      rw [he]
      simpa using
        ((((hasDerivAt_id (0 : ℝ)).mul_const (u 1)).const_add (p 1)).const_mul α).add_const
        (plateau (η / 2) η (p 0) *
          (√(1 - p 0 ^ 2) - legScale N (p 0) * N.curve (circleAngle (p 0)) 1))
    have e : α * u 1 = 0 := by
      rw [hline'.unique hline, ← deriv_move]; exact c1
    refine N.deriv_curve_ne_zero t ?_
    ext j
    fin_cases j
    · simpa using hu0
    · simpa using (mul_eq_zero.1 e).resolve_left (stretch_pos hηN _).ne'
    · simpa using hu2
  have hFclosed : IsClosed (χ.toFun 1 '' F) := by
    rw [image_eq_preimage_of_inverse (χ.left_inv 1) (χ.right_inv 1)]
    exact hF.preimage (χ.smooth_inv_at 1).continuous
  have hFneg : ∀ x ∈ χ.toFun 1 '' F, x 0 < 0 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hχ, straightenMap_zero]
    exact hF0 p hp
  obtain ⟨A, ⟨Θ, hΘ, hΘF⟩, hAin, hAout⟩ := N'.exists_isMovedOff_planarClosure (hF := hFclosed)
    (hF0 := hFneg) hδ₃0 (by linarith) hC
    (fun t h h' => by rw [hN'0]; exact hNlt t h h') (fun t ht => by rw [hN'0]; exact hNge t ht)
    (fun s t hs ht e0 e1 => by
      rw [hN'0, hN'0] at e0
      rw [hN', move_curve_apply, move_curve_apply, hχ, hχ] at e1
      simp only [Fin.isValue, straightenMap, sliceMap, e0, mul_neg, neg_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, add_left_inj, mul_eq_mul_left_iff] at e1
      rcases e1 with e1 | e1
      · have heq : N.curve s = N.curve t := by
          ext j; fin_cases j
          · exact e0
          · exact e1
          · exact (hNz s hs).trans (hNz t ht).symm
        obtain ⟨-, k, hk⟩ := N.1.eq_imp _ _ s t heq
        have := abs_le.1 hs
        have := abs_le.1 ht
        have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
        have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
        rw [Int.cast_lt] at h1 h2
        rw [hk, show k = 0 by omega]; simp
      · exact absurd e1 (stretch_pos hηN _).ne')
    hproj
  refine ⟨A, δ₃, g, χ.trans Θ, hδ₃0, hδ₃1, fun t => hΘ t, fun p hp => ?_,
    fun t ht => ?_, fun t h h' => ?_, ?_⟩
  · change Θ.toFun 1 (χ.toFun 1 p) = _
    rw [hΘF _ (mem_image_of_mem _ hp), hagree p (hF0 p hp).le]
  · rcases le_or_gt |t| (1 / 4) with h | h
    · exact hAin t h
    · rw [hAout t h.le (by linarith), hC t (abs_le.2 ⟨by linarith, by linarith⟩)]
  · rw [hAout t h.le h', hN'0]; exact hNlt t h h'
  · have hside : ∀ J : Knot, ∀ φ : AmbientIsotopy, (∀ p, φ.toFun 1 p 0 = p 0) →
        range (J.move φ).curve ∩ {p | p 0 < 0} =
          φ.toFun 1 '' (range J.curve ∩ {p | p 0 < 0}) := fun J φ hφ => by
      rw [range_move, image_inter (φ.injective_at 1)]
      ext p
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hp⟩
        exact ⟨⟨q, hq, rfl⟩, q, (hφ q).symm.trans_lt hp, rfl⟩
      · rintro ⟨hp, q, hq, rfl⟩
        exact ⟨hp, (hφ q).trans_lt hq⟩
    rw [show range A.curve ∩ {p | p 0 < 0} = range N'.curve ∩ {p | p 0 < 0} from ?_,
      hN', hside N χ (fun p => by rw [hχ, straightenMap_zero]),
      hside M ψ (fun p => by rw [hψ, straightenMap_zero]), hr]
    · exact image_congr fun p hp => (hagree p (le_of_lt hp.2)).symm
    · ext p
      constructor <;> rintro ⟨⟨t, rfl⟩, hp⟩ <;> refine ⟨?_, hp⟩
      · obtain ⟨u, hu, e⟩ := A.periodic_curve.exists_mem_Ico one_pos t (-(1 / 2))
        rw [e] at hp ⊢
        have hu2 : |u| ≤ 1 / 2 := abs_le.2 ⟨hu.1, by linarith [hu.2]⟩
        rcases le_or_gt |u| (1 / 4) with h | h
        · exfalso
          rw [mem_ofPred_eq, hAin u h, unknot_curve] at hp
          simp only [Matrix.cons_val_zero] at hp
          have := abs_le.1 h
          linarith [cos_nonneg_of_mem_Icc (x := 2 * π * u)
            ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩]
        · exact ⟨u, (hAout u h.le hu2).symm⟩
      · obtain ⟨u, hu, e⟩ := N'.periodic_curve.exists_mem_Ico one_pos t (-(1 / 2))
        rw [e] at hp ⊢
        have hu2 : |u| ≤ 1 / 2 := abs_le.2 ⟨hu.1, by linarith [hu.2]⟩
        rcases le_or_gt |u| (1 / 4) with h | h
        · rw [mem_ofPred_eq, hN'0] at hp; linarith [hNge u h]
        · exact ⟨u, hAout u h.le hu2⟩

end Canon.Knot
