/-
The thin families next to the crossings of the lower circles with the coarse picture.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCrossing
import Canon.Lemmas.FloerAnalysis.SURG.TriangleNear

/-!
# The thin families next to a crossing

Next to a core both thin families are small graphs in the coordinates of the tunnel.  Next to the
longitude, off the origin, the middle curve is a small graph over it and the third family is the
longitude itself; next to the meridian the middle curve is a small graph over it, being its own
inverse, and the third family is away.  So a lower circle meets them once in each window.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_meetsOnce_core`, `exists_meetsOnce_longitude`,
  `exists_meetsOnce_meridian`, `exists_disjoint_meridian`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

/-- The height of the middle curve over the torus. -/
abbrev middleHeight {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) : ℝ → ℝ :=
  diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10)

/-- Away from the integers the middle height, moved by the integer part, is small with its
derivative when `ε` is small. -/
theorem middleHeight_small {u₀ : ℝ} (hu₀ : ∀ m : ℤ, u₀ ≠ m) :
    ∃ r > 0, (∀ u, |u - u₀| < r → ∀ m : ℤ, u ≠ m) ∧ ∀ δ > 0, ∃ ε₀ > 0,
      ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ u, |u - u₀| < r →
        |middleHeight hε hε' u + (⌊u₀⌋ : ℝ)| < δ ∧ |deriv (middleHeight hε hε') u| < δ := by
  set M := ⌊u₀⌋
  have h1 : 0 < u₀ - M := sub_pos.2 ((Int.floor_le u₀).lt_of_ne fun h => hu₀ M h.symm)
  have h2 : 0 < M + 1 - u₀ := sub_pos.2 (Int.lt_floor_add_one u₀)
  refine ⟨min (u₀ - M) (M + 1 - u₀) / 2, half_pos (lt_min h1 h2), fun u hu m he => ?_, ?_⟩
  · rw [abs_lt] at hu
    have a : (M : ℝ) < m := by linarith [min_le_left (u₀ - M) (M + 1 - u₀)]
    have b : (m : ℝ) < M + 1 := by linarith [min_le_right (u₀ - M) (M + 1 - u₀)]
    have a' : M < m := by exact_mod_cast a
    have b' : m < M + 1 := by exact_mod_cast b
    omega
  intro δ hδ
  obtain ⟨ε₀, hε₀, hsmall⟩ := diagonalHeight_small (η := 1 / 8) (by norm_num) (by norm_num)
    (half_pos (lt_min h1 h2)) (c := 3 / 10) (by norm_num) (by norm_num) hδ
  refine ⟨ε₀, hε₀, fun ε hε hε' hlt u hu => ?_⟩
  rw [abs_lt] at hu
  obtain ⟨-, hv, hd⟩ := hsmall ε hε hε' hlt (u - M)
    ⟨by linarith [min_le_left (u₀ - M) (M + 1 - u₀)],
      by linarith [min_le_right (u₀ - M) (M + 1 - u₀)]⟩
  have hshift : ∀ v, middleHeight hε hε' (v - M) = middleHeight hε hε' v + M := fun v => by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10)
      (v - M) M
    rw [sub_add_cancel] at this
    simp only [middleHeight]
    linarith
  refine ⟨hshift u ▸ hv, ?_⟩
  rw [← deriv_comp_sub_const] at hd
  simp only [hshift, deriv_add_const] at hd
  exact hd

/-- A scalar comes out of an area. -/
theorem signedArea_smul_right (u v : ℂ) (c : ℝ) : signedArea u (c • v) = c * signedArea u v := by
  simp [signedArea]
  ring

/-- Stretching the variable by `2 π` does not increase a slope. -/
theorem abs_deriv_comp_div_le {f : ℝ → ℝ} {c δ s : ℝ}
    (hf : DifferentiableAt ℝ f (s / (2 * Real.pi))) (hd : |deriv f (s / (2 * Real.pi))| ≤ δ) :
    |deriv (fun u => f (u / (2 * Real.pi)) + c) s| ≤ δ := by
  rw [deriv_add_const, show deriv (fun u => f (u / (2 * Real.pi))) s =
    deriv f (s / (2 * Real.pi)) * (1 / (2 * Real.pi)) from
      (hf.hasDerivAt.comp s ((hasDerivAt_id' s).div_const _)).deriv, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hd
  rw [abs_of_pos (by positivity), div_le_one Real.two_pi_pos]
  linarith [Real.two_le_pi]

/-- Two small numbers that differ by an integer are equal. -/
theorem small_integer_shift {y v : ℝ} {M : ℤ} (hy : |y| < 1 / 4) (hv : |v + M| < 1 / 4) :
    (∃ n : ℤ, y = v + n) ↔ y = v + M := by
  refine ⟨?_, fun h => ⟨M, h⟩⟩
  rintro ⟨n, rfl⟩
  rw [abs_lt] at hy hv
  have a : (n : ℝ) < ((M + 1 : ℤ) : ℝ) := by push_cast; linarith
  have b : ((M - 1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
  have a' := Int.cast_lt.1 a
  have b' := Int.cast_lt.1 b
  rw [show n = M by omega]

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- A point of a tunnel is on a family of thin graphs when its height is that of the graph. -/
theorem band_mem_iff (i : Fin t) {h : ℝ → ℝ} (hper : Periodic h (2 * Real.pi))
    (hsmall : ∀ s, |h s| < 1) {T : Set S} (hT : T ⊆ F.torus '' cross F.radius) {x : ℝ × ℝ}
    (hx : |x.2| < 1) :
    F.band i x ∈ (⋃ j, range fun s => F.band j (s, h s)) ∪ T ↔ x.2 = h x.1 := by
  refine ⟨?_, fun he => Or.inl (mem_iUnion.2 ⟨i, x.1, by simp only [← he]⟩)⟩
  rintro (h' | h')
  · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h'
    obtain rfl := F.band_disjoint j i _ x (hsmall s) hx hs
    obtain ⟨h2, k, hk⟩ := (F.isBand j).injective _ _ (hsmall s) hx hs
    simp only at h2 hk
    rw [← h2, show x.1 = s - k * (2 * Real.pi) from eq_sub_iff_add_eq'.2
        (eq_sub_iff_add_eq.1 hk.symm), hper.sub_int_mul_eq]
  · obtain ⟨y, hy, he⟩ := hT h'
    exact absurd he.symm (F.band_ne_torus i x hx y hy)

/-- The middle curve on the torus, by either coordinate. -/
theorem torus_mem_middleSystem_iff {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius)
    {x : ℝ × ℝ} (hx : x ∈ cross F.radius) :
    (F.torus x ∈ circleSet (F.middleSystem hε hε') ↔
      ∃ n : ℤ, x.2 = middleHeight hε hε' x.1 + n) ∧
    (F.torus x ∈ circleSet (F.middleSystem hε hε') ↔
      ∃ n : ℤ, x.1 = middleHeight hε hε' x.2 + n) := by
  have hper : ∀ (u : ℝ) (m : ℤ), middleHeight hε hε' (u + m) = middleHeight hε hε' u - m :=
    diagonalHeight_add_intCast _ _ hε hε' _
  have hinv : ∀ u : ℝ, middleHeight hε hε' (middleHeight hε hε' u) = u :=
    diagonalHeight_diagonalHeight _ _ hε hε' _
  have key : F.torus x ∈ circleSet (F.middleSystem hε hε') ↔
      ∃ n : ℤ, x.2 = middleHeight hε hε' x.1 + n := by
    rw [circleSet_middleSystem]
    constructor
    · rintro (h | ⟨u, hu⟩)
      · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
        refine absurd hs (F.band_ne_torus j _ ?_ x hx)
        show |ε * Real.sin s| < 1
        have h3 := F.radius_lt
        rw [abs_mul, abs_of_pos hε]
        nlinarith [Real.abs_sin_le_one s]
      · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _
          (diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) hr u) x hx hu
        simp only at hm hn
        refine ⟨-n - m, ?_⟩
        have := hper x.1 m
        rw [show x.1 + m = u by linarith] at this
        push_cast
        linarith
    · rintro ⟨n, hn⟩
      refine Or.inr ⟨x.1, ?_⟩
      show F.torus (x.1, middleHeight hε hε' x.1) = F.torus x
      rw [← F.torus_periodic (x.1, middleHeight hε hε' x.1) 0 n]
      simp [← hn]
  refine ⟨key, key.trans ⟨?_, ?_⟩⟩ <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
  · rw [hn, hper, hinv]
    ring
  · rw [hn, hper, hinv]
    ring

/-- The coordinates along the meridian are local diffeomorphisms on the cross. -/
theorem isLocalDiffeomorphAt_meridianChart {p : ℝ × ℝ}
    (hp : (p.2, p.1 / (2 * Real.pi)) ∈ cross F.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ F.meridianChart p := by
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))) with hL
  have hL' : ∀ q : ℝ × ℝ, L q = (q.2, q.1 / (2 * Real.pi)) := fun q => by
    simp [hL, div_eq_mul_inv]
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L p :=
    L.toDiffeomorph.isLocalDiffeomorph p
  have h2 := IsLocalDiffeomorphAt.comp (hf := h1) (g := F.torus)
    (hg := F.torus_isLocalDiffeomorphAt (L p) (by rwa [hL']))
  rwa [show F.torus ∘ L = F.meridianChart from funext fun q => by
    simp [meridianChart, hL']] at h2

variable [RiemannSurface S]

/-- **Next to a core** a lower circle meets each thin family once. -/
theorem exists_meetsOnce_core {k : Fin (t + 1)} {i : Fin t} {θ₀ s₀ lo hi : ℝ}
    (hθ : θ₀ ∈ Ioo lo hi) (hθ₀ : F.lower k (Circle.exp θ₀) = F.band i (s₀, 0))
    (honly : ∀ θ ∈ Icc lo hi, F.lower k (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε < 1 / 2), ε ≤ F.radius → ε < ε₀ →
        (Disjoint C (circleSet (F.middleSystem hε (hε'.le.trans (by norm_num)))) →
          MeetsOnce (F.lower k) (F.middleSystem hε (hε'.le.trans (by norm_num))) lo hi) ∧
        (Disjoint C (circleSet (F.longitudeSystem ε)) →
          MeetsOnce (F.lower k) (F.longitudeSystem ε) lo hi) := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨C, hC, hCA, δ, hδ, key⟩ := exists_forall_existsUnique_crossing (ha.contMDiff k)
    ((F.isBand i).isLocalDiffeomorphAt (s₀, 0) (by simp)) rfl hθ hθ₀
    (F.lower_transverse_core k θ₀ i s₀ hθ₀) honly
    ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (show |((s₀, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp))
  have hbound : ∀ a : ℝ, 0 ≤ a → a ≤ δ → ∀ y : ℝ, |y| ≤ 1 → |a * y| ≤ δ := fun a ha0 haδ y hy => by
    rw [abs_mul, abs_of_nonneg ha0]
    nlinarith [abs_nonneg y]
  refine ⟨C, hC, hCA, δ / 2, half_pos hδ, fun ε hε hε' hr hlt => ⟨fun hdis => ?_, fun hdis => ?_⟩⟩
  · refine key (fun s => ε * Real.sin s) _ (fun s _ => ⟨(Real.differentiableAt_sin).const_mul _,
      hbound ε hε.le (by linarith) _ (Real.abs_sin_le_one s), ?_⟩)
      (Diag.isCurveFamily_of_isSmoothEmbedding
        (F.isSmoothEmbedding_middleSystem hε (hε'.trans_le (by norm_num)) hr)
        (F.disjoint_middleSystem hε (hε'.trans_le (by norm_num)) hr)).contMDiff hdis
            (fun x hx => ?_) fun s _ => ?_
    · rw [deriv_const_mul_field, Real.deriv_sin]
      exact hbound ε hε.le (by linarith) _ (Real.abs_cos_le_one s)
    · rw [circleSet_middleSystem]
      exact F.band_mem_iff i (fun s => by simp) (abs_middleGraph_lt hε (hε'.trans_le (by norm_num)))
        (range_subset_iff.2 fun u => ⟨_, diagonalHeight_mem_cross _ _ hε _ (by norm_num)
          (by norm_num) hr u, rfl⟩) hx
    · refine ⟨Fin.castSucc i, id, differentiableAt_id, Eventually.of_forall fun u => ?_⟩
      simp only [middleSystem, Fin.snoc_castSucc, graphCircle, id]
      exact circleDescent_exp ((F.isBand i).periodic_graph fun s => by simp) u
  · refine key (fun s => 2 * ε * Real.sin (s - Real.pi / 3)) _ (fun s _ => ⟨by fun_prop,
      hbound (2 * ε) (mul_nonneg zero_le_two hε.le) (by linarith) _ (Real.abs_sin_le_one _), ?_⟩)
      (Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_longitudeSystem hε hε')
        (F.disjoint_longitudeSystem hε hε')).contMDiff hdis (fun x hx => ?_) fun s _ => ?_
    · rw [deriv_const_mul_field, deriv_comp_sub_const (f := Real.sin), Real.deriv_sin]
      exact hbound (2 * ε) (mul_nonneg zero_le_two hε.le) (by linarith) _ (Real.abs_cos_le_one _)
    · rw [circleSet_longitudeSystem]
      exact F.band_mem_iff i
        (fun s => by rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi from
            add_sub_right_comm _ _ _,
          Real.sin_add_two_pi]) (abs_longitudeGraph_lt hε hε')
        (range_subset_iff.2 fun u => ⟨_, F.longitude_mem_cross u, rfl⟩) hx
    · refine ⟨Fin.castSucc i, id, differentiableAt_id, Eventually.of_forall fun u => ?_⟩
      simp only [longitudeSystem, Fin.snoc_castSucc, graphCircle, id]
      exact circleDescent_exp ((F.isBand i).periodic_graph fun s => by
        rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi from
            add_sub_right_comm _ _ _,
          Real.sin_add_two_pi]) u

omit [RiemannSurface S] in
/-- The coordinates along the longitude turn a horizontal step into one along the longitude. -/
theorem mfderiv_longitudeChart (u₀ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.longitudeChart (u₀ * (2 * Real.pi), 0) ((1 : ℝ), (0 : ℝ)) =
      ((2 * Real.pi)⁻¹ : ℝ) •
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (u₀, 0) ((1 : ℝ), (0 : ℝ)) : ℂ) := by
  have hu : u₀ * (2 * Real.pi) / (2 * Real.pi) = u₀ := by field_simp
  have h1 := curveVelocity_comp (G := F.longitudeChart) (q := fun s => (s, (0 : ℝ)))
    (θ := u₀ * (2 * Real.pi)) ((F.isLocalDiffeomorphAt_longitudeChart
      (F.longitude_mem_cross _)).mdifferentiableAt (by simp))
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0 : ℝ))) EventuallyEq.rfl
  have h2 := curveVelocity_comp (G := F.torus) (q := fun s => (s / (2 * Real.pi), (0 : ℝ)))
    (θ := u₀ * (2 * Real.pi)) ((F.torus_isLocalDiffeomorphAt _
      (F.longitude_mem_cross _)).mdifferentiableAt (by simp))
    (((hasDerivAt_id' _).div_const _).prodMk (hasDerivAt_const _ (0 : ℝ)))
    (c := F.longitudeChart ∘ fun s => (s, (0 : ℝ))) (Eventually.of_forall fun s => rfl)
  have h3 := h1.symm.trans h2
  have h4 := (Isotopy.bandDeriv F.torus (u₀, 0)).map_smul ((2 * Real.pi)⁻¹ : ℝ) ((1 : ℝ), (0 : ℝ))
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Isotopy.bandDeriv] at h4
  refine h3.trans (Eq.trans ?_ h4)
  rw [one_div]
  congr 2
  exact Prod.ext hu rfl

omit [RiemannSurface S] in
/-- The coordinates along the meridian turn a horizontal step into one along the meridian. -/
theorem mfderiv_meridianChart (v₀ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.meridianChart (v₀ * (2 * Real.pi), 0) ((1 : ℝ), (0 : ℝ)) =
      ((2 * Real.pi)⁻¹ : ℝ) •
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (0, v₀) ((0 : ℝ), (1 : ℝ)) : ℂ) := by
  have hv : v₀ * (2 * Real.pi) / (2 * Real.pi) = v₀ := by field_simp
  have h1 := curveVelocity_comp (G := F.meridianChart) (q := fun s => (s, (0 : ℝ)))
    (θ := v₀ * (2 * Real.pi)) ((F.isLocalDiffeomorphAt_meridianChart
      (F.meridian_mem_cross _)).mdifferentiableAt (by simp))
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0 : ℝ))) EventuallyEq.rfl
  have h2 := curveVelocity_comp (G := F.torus) (q := fun s => ((0 : ℝ), s / (2 * Real.pi)))
    (θ := v₀ * (2 * Real.pi)) ((F.torus_isLocalDiffeomorphAt _
      (F.meridian_mem_cross _)).mdifferentiableAt (by simp))
    ((hasDerivAt_const _ (0 : ℝ)).prodMk ((hasDerivAt_id' _).div_const _))
    (c := F.meridianChart ∘ fun s => (s, (0 : ℝ))) (Eventually.of_forall fun s => rfl)
  have h3 := h1.symm.trans h2
  have h4 := (Isotopy.bandDeriv F.torus (0, v₀)).map_smul ((2 * Real.pi)⁻¹ : ℝ) ((0 : ℝ), (1 : ℝ))
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Isotopy.bandDeriv] at h4
  refine h3.trans (Eq.trans ?_ h4)
  rw [one_div]
  congr 2
  exact Prod.ext rfl hv

/-- **Next to the longitude**, off the origin, a lower circle meets each thin family once. -/
theorem exists_meetsOnce_longitude {k : Fin (t + 1)} {θ₀ u₀ lo hi : ℝ} (hθ : θ₀ ∈ Ioo lo hi)
    (hθ₀ : F.lower k (Circle.exp θ₀) = F.torus (u₀, 0)) (hu₀ : ∀ m : ℤ, u₀ ≠ m)
    (honly : ∀ θ ∈ Icc lo hi, F.lower k (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε < 1 / 2), ε ≤ F.radius → ε < ε₀ →
        (Disjoint C (circleSet (F.middleSystem hε (hε'.le.trans (by norm_num)))) →
          MeetsOnce (F.lower k) (F.middleSystem hε (hε'.le.trans (by norm_num))) lo hi) ∧
        (Disjoint C (circleSet (F.longitudeSystem ε)) →
          MeetsOnce (F.lower k) (F.longitudeSystem ε) lo hi) := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have h2π := Real.two_pi_pos
  obtain ⟨r, hr, -, hsm⟩ := middleHeight_small hu₀
  set U : Set (ℝ × ℝ) :=
    {x | |x.2| < min F.radius (1 / 4) ∧ |x.1 / (2 * Real.pi) - u₀| < r} with hU
  have hUmem : U ∈ 𝓝 ((u₀ * (2 * Real.pi), 0) : ℝ × ℝ) :=
    ((isOpen_lt continuous_snd.abs continuous_const).inter (isOpen_lt
      ((continuous_fst.div_const _).sub continuous_const).abs continuous_const)).mem_nhds
      ⟨by simp [F.radius_pos], by simp [hr, h2π.ne']⟩
  have hcross : ∀ x ∈ U, ((x.1 / (2 * Real.pi), x.2) : ℝ × ℝ) ∈ cross F.radius := fun x hx =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hx.1.trans_le (min_le_left _ _)⟩)
  have hu : u₀ * (2 * Real.pi) / (2 * Real.pi) = u₀ := by field_simp
  obtain ⟨C, hC, hCA, δ, hδ, key⟩ := exists_forall_existsUnique_crossing (ha.contMDiff k)
    (F.isLocalDiffeomorphAt_longitudeChart (p := (u₀ * (2 * Real.pi), 0))
      (by rw [hu]; exact F.longitude_mem_cross u₀)) rfl hθ
    (by rw [hθ₀, longitudeChart, hu])
    (by
      rw [mfderiv_longitudeChart]
      exact (signedArea_smul_right _ _ _).trans_ne
        (mul_ne_zero (inv_ne_zero h2π.ne') (F.lower_transverse_longitude k θ₀ u₀ hθ₀)))
    honly hUmem
  obtain ⟨ε₀, hε₀, hsm⟩ := hsm (min δ (1 / 4)) (lt_min hδ (by norm_num))
  refine ⟨C, hC, hCA, ε₀, hε₀, fun ε hε hε' hrad hlt => ?_⟩
  have hsm := hsm ε hε (hε'.le.trans (by norm_num)) hlt
  refine ⟨fun hdis => ?_, fun hdis => ?_⟩
  · refine key (fun s => middleHeight hε (hε'.le.trans (by norm_num)) (s / (2 * Real.pi)) + ⌊u₀⌋) _
      (fun s hs => ⟨?_, (hsm _ hs.2).1.le.trans (min_le_left _ _), ?_⟩)
      (Diag.isCurveFamily_of_isSmoothEmbedding
        (F.isSmoothEmbedding_middleSystem hε (by linarith) hrad)
        (F.disjoint_middleSystem hε (by linarith) hrad)).contMDiff hdis (fun x hx => ?_)
      fun s _ => ?_
    · exact (((contDiff_diagonalHeight _ _ _ _ _).differentiable (by simp) _).comp s
        (differentiableAt_id.div_const _)).add_const _
    · exact abs_deriv_comp_div_le ((contDiff_diagonalHeight _ _ _ _ _).differentiable (by simp) _)
        ((hsm _ hs.2).2.le.trans (min_le_left _ _))
    · rw [longitudeChart, (F.torus_mem_middleSystem_iff hε _ hrad (hcross x hx)).1]
      exact small_integer_shift (hx.1.trans_le (min_le_right _ _))
        ((hsm _ hx.2).1.trans_le (min_le_right _ _))
    · refine ⟨Fin.last t, id, differentiableAt_id, Eventually.of_forall fun u => ?_⟩
      simp only [middleSystem, Fin.snoc_last, graphCircle, id]
      rw [circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
        have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε
          (hε'.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (3 / 10) u 1
        push_cast at this ⊢
        linarith⟩)]
      simp only [longitudeChart]
      have hp := F.torus_periodic (u / (2 * Real.pi),
        middleHeight hε (hε'.le.trans (by norm_num)) (u / (2 * Real.pi))) 0 ⌊u₀⌋
      simp only [Int.cast_zero, add_zero] at hp
      exact hp.symm
  · refine key (fun _ => 0) _ (fun s _ => ⟨differentiableAt_const _, by simpa using hδ.le,
      by simpa using hδ.le⟩) (Diag.isCurveFamily_of_isSmoothEmbedding
        (F.isSmoothEmbedding_longitudeSystem hε hε') (F.disjoint_longitudeSystem hε hε')).contMDiff
      hdis (fun x hx => ?_) fun s _ => ?_
    · rw [circleSet_longitudeSystem, longitudeChart]
      refine ⟨?_, fun h0 => Or.inr ⟨x.1 / (2 * Real.pi), by simp only [h0]⟩⟩
      rintro (h | ⟨u, hu'⟩)
      · obtain ⟨j, s', hs'⟩ := mem_iUnion.1 h
        exact absurd hs' (F.band_ne_torus j _ (abs_longitudeGraph_lt hε hε' s') _ (hcross x hx))
      · obtain ⟨-, n, hn⟩ := F.torus_injective _ (F.longitude_mem_cross u) _ (hcross x hx) hu'
        simp only at hn
        have h4 := hx.1.trans_le (min_le_right F.radius (1 / 4))
        have : n = 0 := by
          rw [abs_lt] at h4
          have a : (n : ℝ) < 1 := by linarith
          have b : (-1 : ℝ) < n := by linarith
          have a' : n < 1 := by exact_mod_cast a
          have b' : -1 < n := by exact_mod_cast b
          omega
        rw [this, Int.cast_zero] at hn
        linarith
    · refine ⟨Fin.last t, id, differentiableAt_id, Eventually.of_forall fun u => ?_⟩
      simp only [longitudeSystem, Fin.snoc_last, graphCircle, id, Pi.zero_apply]
      exact circleDescent_exp (F.periodic_longitudeChart (h := fun _ => 0) fun _ => ⟨0, by simp⟩) u

/-- **Next to the meridian**, off the origin, a lower circle meets the middle family once. -/
theorem exists_meetsOnce_meridian {k : Fin (t + 1)} {θ₀ v₀ lo hi : ℝ} (hθ : θ₀ ∈ Ioo lo hi)
    (hθ₀ : F.lower k (Circle.exp θ₀) = F.torus (0, v₀)) (hv₀ : ∀ m : ℤ, v₀ ≠ m)
    (honly : ∀ θ ∈ Icc lo hi, F.lower k (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε < 1 / 2), ε ≤ F.radius → ε < ε₀ →
        Disjoint C (circleSet (F.middleSystem hε (hε'.le.trans (by norm_num)))) →
          MeetsOnce (F.lower k) (F.middleSystem hε (hε'.le.trans (by norm_num))) lo hi := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have h2π := Real.two_pi_pos
  obtain ⟨r, hr, -, hsm⟩ := middleHeight_small hv₀
  set U : Set (ℝ × ℝ) :=
    {x | |x.2| < min F.radius (1 / 4) ∧ |x.1 / (2 * Real.pi) - v₀| < r} with hU
  have hUmem : U ∈ 𝓝 ((v₀ * (2 * Real.pi), 0) : ℝ × ℝ) :=
    ((isOpen_lt continuous_snd.abs continuous_const).inter (isOpen_lt
      ((continuous_fst.div_const _).sub continuous_const).abs continuous_const)).mem_nhds
      ⟨by simp [F.radius_pos], by simp [hr, h2π.ne']⟩
  have hcross : ∀ x ∈ U, ((x.2, x.1 / (2 * Real.pi)) : ℝ × ℝ) ∈ cross F.radius := fun x hx =>
    mem_cross.2 (Or.inl ⟨0, by simpa using hx.1.trans_le (min_le_left _ _)⟩)
  have hv : v₀ * (2 * Real.pi) / (2 * Real.pi) = v₀ := by field_simp
  obtain ⟨C, hC, hCA, δ, hδ, key⟩ := exists_forall_existsUnique_crossing (ha.contMDiff k)
    (F.isLocalDiffeomorphAt_meridianChart (p := (v₀ * (2 * Real.pi), 0))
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
  refine key (fun s => middleHeight hε hε1 (s / (2 * Real.pi)) + ⌊v₀⌋) _
    (fun s hs => ⟨?_, (hsm _ hs.2).1.le.trans (min_le_left _ _), ?_⟩)
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (F.isSmoothEmbedding_middleSystem hε (hε'.trans_le (by norm_num)) hrad)
      (F.disjoint_middleSystem hε (by linarith) hrad)).contMDiff hdis (fun x hx => ?_)
    fun s _ => ?_
  · exact (((contDiff_diagonalHeight _ _ _ _ _).differentiable (by simp) _).comp s
      (differentiableAt_id.div_const _)).add_const _
  · exact abs_deriv_comp_div_le ((contDiff_diagonalHeight _ _ _ _ _).differentiable (by simp) _)
      ((hsm _ hs.2).2.le.trans (min_le_left _ _))
  · rw [meridianChart, (F.torus_mem_middleSystem_iff hε _ hrad (hcross x hx)).2]
    exact small_integer_shift (hx.1.trans_le (min_le_right _ _))
      ((hsm _ hx.2).1.trans_le (min_le_right _ _))
  · set H := fun s : ℝ => middleHeight hε hε1 (s / (2 * Real.pi)) + ⌊v₀⌋ with hH
    refine ⟨Fin.last t, fun u => H u * (2 * Real.pi),
      ((((contDiff_diagonalHeight _ _ _ _ _).differentiable (by simp) _).comp s
        (differentiableAt_id.div_const _)).add_const _).mul_const _,
      Eventually.of_forall fun u => ?_⟩
    simp only [middleSystem, Fin.snoc_last, graphCircle]
    rw [circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
      have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε1
        (3 / 10) u 1
      push_cast at this ⊢
      linarith⟩)]
    simp only [longitudeChart, meridianChart, mul_div_assoc, div_self h2π.ne', mul_one]
    have e : diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε1 (3 / 10) (H u) =
        u / (2 * Real.pi) + ((-⌊v₀⌋ : ℤ) : ℝ) := by
      simp only [hH, middleHeight]
      rw [diagonalHeight_add_intCast, diagonalHeight_diagonalHeight]
      push_cast
      ring
    rw [e]
    simpa using F.torus_periodic (H u, u / (2 * Real.pi)) 0 (-⌊v₀⌋)

/-- **Next to the meridian**, off the origin, the third family is away. -/
theorem exists_disjoint_meridian {k : Fin (t + 1)} {θ₀ v₀ lo hi : ℝ}
    (hθ₀ : F.lower k (Circle.exp θ₀) = F.torus (0, v₀)) (hv₀ : ∀ m : ℤ, v₀ ≠ m)
    (honly : ∀ θ ∈ Icc lo hi, F.lower k (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∀ ε, 0 < ε → ε ≤ 1 / 4 → Disjoint C (circleSet (F.longitudeSystem ε)) →
        ∀ θ ∈ Icc lo hi, F.lower k (Circle.exp θ) ∉ circleSet (F.longitudeSystem ε) := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  set W : Set S := (⋃ i, F.band i '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) ∪
    range (graphCircle F.longitudeChart 0) with hW
  have hWc : IsClosed W := (isClosed_iUnion_of_finite fun i => (F.isBand i).isClosed_image_middle).union
    (isCompact_range ((F.isSmoothEmbedding_longitudeChart (h := fun _ => 0) contDiff_const
      (fun _ => ⟨0, by simp⟩) F.longitude_mem_cross).isEmbedding.continuous)).isClosed
  refine ⟨(fun θ => F.lower k (Circle.exp θ)) '' (Icc lo hi ∩
      (fun θ => F.lower k (Circle.exp θ)) ⁻¹' W),
    (isCompact_Icc.inter_right (hWc.preimage (ha.contMDiff k).continuous)).image
      (ha.contMDiff k).continuous, disjoint_left.2 ?_, fun ε hε hε' hdis θ hθ hmem => ?_⟩
  · rintro _ ⟨θ, ⟨hθ, hθW⟩, rfl⟩ hA
    obtain rfl := honly θ hθ hA
    simp only [hW, mem_preimage, hθ₀, mem_union, mem_iUnion, mem_image] at hθW
    rcases hθW with ⟨i, p, hp, hp'⟩ | h
    · exact F.band_ne_torus i p ((abs_le.2 hp.2).trans_lt (by norm_num)) _
        (F.meridian_mem_cross v₀) hp'
    · rw [range_longitude] at h
      obtain ⟨u, hu⟩ := h
      obtain ⟨-, n, hn⟩ := F.torus_injective _ (F.longitude_mem_cross u) _
        (F.meridian_mem_cross v₀) hu
      simp only at hn
      exact hv₀ (-n) (by push_cast; linarith)
  · refine disjoint_left.1 hdis ⟨θ, ⟨hθ, ?_⟩, rfl⟩ hmem
    rw [circleSet_longitudeSystem, ← range_longitude] at hmem
    rcases hmem with h | h
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      refine Or.inl (mem_iUnion.2 ⟨i, _, ⟨trivial, abs_le.1 ?_⟩, hs⟩)
      show |2 * ε * Real.sin (s - Real.pi / 3)| ≤ 1 / 2
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
      nlinarith [Real.abs_sin_le_one (s - Real.pi / 3), abs_nonneg (Real.sin (s - Real.pi / 3))]
    · exact Or.inr h

end TriangleFrame

end FloerAnalysis.Surgery
