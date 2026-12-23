/-
The auxiliary family next to the crossings of the lower circles with the coarse picture.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxFamily

/-!
# The auxiliary family next to a crossing

Next to a core the auxiliary family is a small wave in the coordinates of the tunnel.  Off the
origin it is a small graph over the longitude, and, the inverse of the graph being the graph with
the opposite constant, also over the meridian.  So a lower circle meets it once in each window.

## Main results

* `FloerAnalysis.Surgery.auxHeight_small`: the graph is flat off the integers.
* `FloerAnalysis.Surgery.TriangleFrame.exists_meetsOnce_aux_core`,
  `exists_meetsOnce_aux_longitude`, `exists_meetsOnce_aux_meridian`: one crossing in a window.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

/-- **Off the integers the auxiliary graph is flat.**  When the constant `c` carries the middle
interval into the interval about the integer `N`, the graph moved by the integer part and `N` is
small with its derivative for small `ε`. -/
theorem auxHeight_small {c : ℝ} {N : ℤ} (h₀ : |1 / 2 - c - N| < 1 / 4) {u₀ : ℝ}
    (hu₀ : ∀ m : ℤ, u₀ ≠ m) :
    ∃ r > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ u, |u - u₀| < r →
      |auxHeight hε hε' c u - ((⌊u₀⌋ + N : ℤ) : ℝ)| < δ ∧
        |deriv (auxHeight hε hε' c) u| < δ := by
  set M := ⌊u₀⌋ with hM
  have h1 : 0 < u₀ - M := sub_pos.2 ((Int.floor_le u₀).lt_of_ne fun h => hu₀ M h.symm)
  have h2 : 0 < M + 1 - u₀ := sub_pos.2 (Int.lt_floor_add_one u₀)
  refine ⟨min (u₀ - M) (M + 1 - u₀) / 2, half_pos (lt_min h1 h2), fun δ hδ => ?_⟩
  -- the constant `7 / 20` of the diagonal is only used for its interval
  obtain ⟨ε₀, hε₀, hsmall⟩ := diagonalHeight_small (η := 1 / 8) (by norm_num) (by norm_num)
    (half_pos (lt_min h1 h2)) (c := 7 / 20) (by norm_num) (by norm_num) hδ
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, fun ε hε hε' hlt u hu => ?_⟩
  obtain ⟨hlt, hεδ⟩ := lt_min_iff.1 hlt
  set σ := (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').symm with hσ
  set I := Ioo (u₀ - min (u₀ - M) (M + 1 - u₀) / 2) (u₀ + min (u₀ - M) (M + 1 - u₀) / 2) with hI
  have huI : u ∈ I := by
    rw [abs_lt] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmem : ∀ w ∈ I, w - M ∈ Icc (min (u₀ - M) (M + 1 - u₀) / 2)
      (1 - min (u₀ - M) (M + 1 - u₀) / 2) := fun w hw =>
    ⟨by linarith [hw.1, min_le_left (u₀ - M) (M + 1 - u₀)],
      by linarith [hw.2, min_le_right (u₀ - M) (M + 1 - u₀)]⟩
  -- on the interval both graphs are affine in the parameter of the squeeze
  have key : ∀ w ∈ I,
      auxHeight hε hε' c w = ((M + N : ℤ) : ℝ) + ε * (7 / 20 - c - N) -
          diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (7 / 20) (w - M) ∧
        |σ (w - M) - c - N| < 3 / 8 := by
    intro w hw
    obtain ⟨hs, -, -⟩ := hsmall ε hε hε' hlt _ (hmem w hw)
    rw [← hσ] at hs
    rw [abs_lt] at hs h₀
    have hc : |σ (w - M) - c - N| < 3 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨?_, hc⟩
    have e : auxHeight hε hε' c w = auxHeight hε hε' c (w - M) + M := by
      have := auxHeight_add_intCast hε hε' c (w - M) M
      rwa [sub_add_cancel] at this
    rw [e, auxHeight, diagonalHeight, ← hσ, squeeze_eighth_of_abs_lt (m := N) hc,
      squeeze_eighth_of_abs_lt (s := 7 / 20 - σ (w - M)) (m := 0)
        (by push_cast; rw [abs_lt]; constructor <;> linarith)]
    push_cast
    ring
  obtain ⟨-, -, hd⟩ := hsmall ε hε hε' hlt _ (hmem u huI)
  obtain ⟨-, hc⟩ := key u huI
  refine ⟨?_, ?_⟩
  · have e : auxHeight hε hε' c u = auxHeight hε hε' c (u - M) + M := by
      have := auxHeight_add_intCast hε hε' c (u - M) M
      rwa [sub_add_cancel] at this
    rw [e, auxHeight, ← hσ, squeeze_eighth_of_abs_lt (m := N) hc,
      show (N : ℝ) + ε * (σ (u - M) - c - N) + M - ((M + N : ℤ) : ℝ) = ε * (σ (u - M) - c - N) by
        push_cast; ring, abs_mul, abs_of_pos hε]
    have : ε * |σ (u - M) - c - N| ≤ ε * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      linarith
    linarith
  · have hev : auxHeight hε hε' c =ᶠ[𝓝 u] fun w => ((M + N : ℤ) : ℝ) + ε * (7 / 20 - c - N) -
        diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (7 / 20) (w - M) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds huI) fun w hw => (key w hw).1
    rw [hev.deriv_eq, deriv_const_sub, deriv_comp_sub_const, abs_neg]
    exact hd

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The auxiliary curve of the torus, by the second coordinate. -/
theorem torus_mem_auxSystem_iff' {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hr : ε ≤ F.radius)
    {x : ℝ × ℝ} (hx : x ∈ cross F.radius) :
    F.torus x ∈ circleSet (F.auxSystem hε hε'.le) ↔
      ∃ n : ℤ, x.1 = auxHeight hε hε'.le (-(7 / 20)) x.2 + n := by
  rw [F.torus_mem_auxSystem_iff hε hε' hr hx]
  have hinv := auxHeight_auxHeight_neg hε hε'.le (-(7 / 20)) x.2
  rw [neg_neg] at hinv
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨-n, ?_⟩
  · rw [hn, auxHeight_add_intCast, auxHeight_auxHeight_neg]
    push_cast
    ring
  · rw [hn, auxHeight_add_intCast, hinv]
    push_cast
    ring

variable [RiemannSurface S]

/-- **Next to a core** a lower circle meets the auxiliary family once. -/
theorem exists_meetsOnce_aux_core {k : Fin (t + 1)} {i : Fin t} {θ₀ s₀ lo hi : ℝ}
    (hθ : θ₀ ∈ Ioo lo hi) (hθ₀ : F.lower k (Circle.exp θ₀) = F.band i (s₀, 0))
    (honly : ∀ θ ∈ Icc lo hi, F.lower k (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε < 1 / 2), ε ≤ F.radius → ε < ε₀ →
        Disjoint C (circleSet (F.auxSystem hε (hε'.le.trans (by norm_num)))) →
          MeetsOnce (F.lower k) (F.auxSystem hε (hε'.le.trans (by norm_num))) lo hi := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨C, hC, hCA, δ, hδ, key⟩ := exists_forall_existsUnique_crossing (ha.contMDiff k)
    ((F.isBand i).isLocalDiffeomorphAt (s₀, 0) (by simp)) rfl hθ hθ₀
    (F.lower_transverse_core k θ₀ i s₀ hθ₀) honly
    ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (show |((s₀, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp))
  refine ⟨C, hC, hCA, δ, hδ, fun ε hε hε' hr hlt hdis => ?_⟩
  refine key (fun s => -(ε * Real.cos s)) _ (fun s _ => ⟨by fun_prop,
    (abs_auxGraph_le hε s).trans hlt.le, ?_⟩)
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (F.isSmoothEmbedding_auxSystem hε (by linarith) hr)
      (F.disjoint_auxSystem hε (by linarith) hr)).contMDiff hdis (fun x hx => ?_) fun s _ => ?_
  · rw [deriv.fun_neg, deriv_const_mul_field, Real.deriv_cos, abs_neg, abs_mul, abs_of_pos hε,
      abs_neg]
    nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s)]
  · rw [circleSet_auxSystem]
    exact F.band_mem_iff i (periodic_auxGraph ε)
      (fun s => (abs_auxGraph_le hε s).trans_lt (by linarith))
      (F.range_auxTorus_subset hε (by linarith) (by linarith)) hx
  · refine ⟨Fin.castSucc i, id, differentiableAt_id, Eventually.of_forall fun u => ?_⟩
    simp only [auxSystem, Fin.snoc_castSucc, graphCircle, id]
    exact circleDescent_exp ((F.isBand i).periodic_graph (periodic_auxGraph ε)) u

/-- **Next to the longitude**, off the origin, a lower circle meets the auxiliary family once. -/
theorem exists_meetsOnce_aux_longitude {k : Fin (t + 1)} {θ₀ u₀ lo hi : ℝ} (hθ : θ₀ ∈ Ioo lo hi)
    (hθ₀ : F.lower k (Circle.exp θ₀) = F.torus (u₀, 0)) (hu₀ : ∀ m : ℤ, u₀ ≠ m)
    (honly : ∀ θ ∈ Icc lo hi, F.lower k (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε < 1 / 2), ε ≤ F.radius → ε < ε₀ →
        Disjoint C (circleSet (F.auxSystem hε (hε'.le.trans (by norm_num)))) →
          MeetsOnce (F.lower k) (F.auxSystem hε (hε'.le.trans (by norm_num))) lo hi := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have h2π := Real.two_pi_pos
  obtain ⟨r, hr, hsm⟩ := auxHeight_small (c := 7 / 20) (N := 0) (by norm_num [abs_lt]) hu₀
  set U : Set (ℝ × ℝ) :=
    {x | |x.2| < min F.radius (1 / 4) ∧ |x.1 / (2 * π) - u₀| < r} with hU
  have hUmem : U ∈ 𝓝 ((u₀ * (2 * π), 0) : ℝ × ℝ) :=
    ((isOpen_lt continuous_snd.abs continuous_const).inter (isOpen_lt
      ((continuous_fst.div_const _).sub continuous_const).abs continuous_const)).mem_nhds
      ⟨by simp [F.radius_pos], by simp [hr, h2π.ne']⟩
  have hcross : ∀ x ∈ U, ((x.1 / (2 * π), x.2) : ℝ × ℝ) ∈ cross F.radius := fun x hx =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hx.1.trans_le (min_le_left _ _)⟩)
  have hu : u₀ * (2 * π) / (2 * π) = u₀ := by field_simp
  obtain ⟨C, hC, hCA, δ, hδ, key⟩ := exists_forall_existsUnique_crossing (ha.contMDiff k)
    (F.isLocalDiffeomorphAt_longitudeChart (p := (u₀ * (2 * π), 0))
      (by rw [hu]; exact F.longitude_mem_cross u₀)) rfl hθ
    (by rw [hθ₀, longitudeChart, hu])
    (by
      rw [mfderiv_longitudeChart]
      exact (signedArea_smul_right _ _ _).trans_ne
        (mul_ne_zero (inv_ne_zero h2π.ne') (F.lower_transverse_longitude k θ₀ u₀ hθ₀)))
    honly hUmem
  obtain ⟨ε₀, hε₀, hsm⟩ := hsm (min δ (1 / 4)) (lt_min hδ (by norm_num))
  refine ⟨C, hC, hCA, ε₀, hε₀, fun ε hε hε' hrad hlt hdis => ?_⟩
  have hε1 : ε ≤ 1 := hε'.le.trans (by norm_num)
  have hsm := hsm ε hε hε1 hlt
  simp only [add_zero] at hsm
  refine key (fun s => auxHeight hε hε1 (7 / 20) (s / (2 * π)) + ((-⌊u₀⌋ : ℤ) : ℝ)) _
    (fun s hs => ⟨?_, ?_, ?_⟩)
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (F.isSmoothEmbedding_auxSystem hε (by linarith) hrad)
      (F.disjoint_auxSystem hε (by linarith) hrad)).contMDiff hdis (fun x hx => ?_) fun s _ => ?_
  · exact (((contDiff_auxHeight hε hε1 _).differentiable (by simp) _).comp s
      (differentiableAt_id.div_const _)).add_const _
  · rw [Int.cast_neg, ← sub_eq_add_neg]
    exact (hsm _ hs.2).1.le.trans (min_le_left _ _)
  · exact abs_deriv_comp_div_le ((contDiff_auxHeight hε hε1 _).differentiable (by simp) _)
      ((hsm _ hs.2).2.le.trans (min_le_left _ _))
  · rw [longitudeChart, F.torus_mem_auxSystem_iff hε (by linarith) hrad (hcross x hx)]
    refine small_integer_shift (hx.1.trans_le (min_le_right _ _)) ?_
    rw [Int.cast_neg, ← sub_eq_add_neg]
    exact (hsm _ hx.2).1.trans_le (min_le_right _ _)
  · refine ⟨Fin.last t, id, differentiableAt_id, Eventually.of_forall fun u => ?_⟩
    simp only [auxSystem, Fin.snoc_last, graphCircle, id]
    rw [circleDescent_exp (F.periodic_longitudeChart (exists_auxHeight_add_one hε hε1 _))]
    have hp := F.torus_periodic (u / (2 * π), auxHeight hε hε1 (7 / 20) (u / (2 * π))) 0 (-⌊u₀⌋)
    simp only [Int.cast_zero, add_zero] at hp
    exact hp.symm

/-- **Next to the meridian**, off the origin, a lower circle meets the auxiliary family once. -/
theorem exists_meetsOnce_aux_meridian {k : Fin (t + 1)} {θ₀ v₀ lo hi : ℝ} (hθ : θ₀ ∈ Ioo lo hi)
    (hθ₀ : F.lower k (Circle.exp θ₀) = F.torus (0, v₀)) (hv₀ : ∀ m : ℤ, v₀ ≠ m)
    (honly : ∀ θ ∈ Icc lo hi, F.lower k (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε < 1 / 2), ε ≤ F.radius → ε < ε₀ →
        Disjoint C (circleSet (F.auxSystem hε (hε'.le.trans (by norm_num)))) →
          MeetsOnce (F.lower k) (F.auxSystem hε (hε'.le.trans (by norm_num))) lo hi := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have h2π := Real.two_pi_pos
  obtain ⟨r, hr, hsm⟩ := auxHeight_small (c := -(7 / 20)) (N := 1) (by norm_num [abs_lt]) hv₀
  set U : Set (ℝ × ℝ) :=
    {x | |x.2| < min F.radius (1 / 4) ∧ |x.1 / (2 * π) - v₀| < r} with hU
  have hUmem : U ∈ 𝓝 ((v₀ * (2 * π), 0) : ℝ × ℝ) :=
    ((isOpen_lt continuous_snd.abs continuous_const).inter (isOpen_lt
      ((continuous_fst.div_const _).sub continuous_const).abs continuous_const)).mem_nhds
      ⟨by simp [F.radius_pos], by simp [hr, h2π.ne']⟩
  have hcross : ∀ x ∈ U, ((x.2, x.1 / (2 * π)) : ℝ × ℝ) ∈ cross F.radius := fun x hx =>
    mem_cross.2 (Or.inl ⟨0, by simpa using hx.1.trans_le (min_le_left _ _)⟩)
  have hv : v₀ * (2 * π) / (2 * π) = v₀ := by field_simp
  obtain ⟨C, hC, hCA, δ, hδ, key⟩ := exists_forall_existsUnique_crossing (ha.contMDiff k)
    (F.isLocalDiffeomorphAt_meridianChart (p := (v₀ * (2 * π), 0))
      (by rw [hv]; exact F.meridian_mem_cross v₀)) rfl hθ
    (by rw [hθ₀, meridianChart, hv])
    (by
      rw [mfderiv_meridianChart]
      exact (signedArea_smul_right _ _ _).trans_ne
        (mul_ne_zero (inv_ne_zero h2π.ne') (F.lower_transverse_meridian k θ₀ v₀ hθ₀)))
    honly hUmem
  obtain ⟨ε₀, hε₀, hsm⟩ := hsm (min δ (1 / 4)) (lt_min hδ (by norm_num))
  refine ⟨C, hC, hCA, ε₀, hε₀, fun ε hε hε' hrad hlt hdis => ?_⟩
  have hε1 : ε ≤ 1 := hε'.le.trans (by norm_num)
  have hsm := hsm ε hε hε1 hlt
  set n : ℤ := -(⌊v₀⌋ + 1) with hn
  have hsm' : ∀ u, |u - v₀| < r → |auxHeight hε hε1 (-(7 / 20)) u + n| < min δ (1 / 4) := by
    intro u hu
    rw [hn, Int.cast_neg, ← sub_eq_add_neg]
    exact (hsm u hu).1
  refine key (fun s => auxHeight hε hε1 (-(7 / 20)) (s / (2 * π)) + n) _
    (fun s hs => ⟨?_, (hsm' _ hs.2).le.trans (min_le_left _ _), ?_⟩)
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (F.isSmoothEmbedding_auxSystem hε (by linarith) hrad)
      (F.disjoint_auxSystem hε (by linarith) hrad)).contMDiff hdis (fun x hx => ?_) fun s _ => ?_
  · exact (((contDiff_auxHeight hε hε1 _).differentiable (by simp) _).comp s
      (differentiableAt_id.div_const _)).add_const _
  · exact abs_deriv_comp_div_le ((contDiff_auxHeight hε hε1 _).differentiable (by simp) _)
      ((hsm _ hs.2).2.le.trans (min_le_left _ _))
  · rw [meridianChart, F.torus_mem_auxSystem_iff' hε (by linarith) hrad (hcross x hx)]
    exact small_integer_shift (hx.1.trans_le (min_le_right _ _))
      ((hsm' _ hx.2).trans_le (min_le_right _ _))
  · set H := fun s : ℝ => auxHeight hε hε1 (-(7 / 20)) (s / (2 * π)) + n with hH
    refine ⟨Fin.last t, fun u => H u * (2 * π),
      ((((contDiff_auxHeight hε hε1 _).differentiable (by simp) _).comp s
        (differentiableAt_id.div_const _)).add_const _).mul_const _,
      Eventually.of_forall fun u => ?_⟩
    simp only [auxSystem, Fin.snoc_last, graphCircle]
    rw [circleDescent_exp (F.periodic_longitudeChart (exists_auxHeight_add_one hε hε1 _))]
    simp only [longitudeChart, meridianChart, mul_div_assoc, div_self h2π.ne', mul_one]
    have hinv := auxHeight_auxHeight_neg hε hε1 (-(7 / 20)) (u / (2 * π))
    rw [neg_neg] at hinv
    rw [show auxHeight hε hε1 (7 / 20) (H u) = u / (2 * π) + n by
      simp only [hH]
      rw [auxHeight_add_intCast, hinv]]
    simpa using F.torus_periodic (H u, u / (2 * π)) 0 n

end TriangleFrame

end FloerAnalysis.Surgery
