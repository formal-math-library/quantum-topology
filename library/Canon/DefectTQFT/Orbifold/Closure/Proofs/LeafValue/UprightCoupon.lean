/-
The coupons of the layers, turned upright in their screens and read in a lens.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.FlatScreen
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingTwist
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerData
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LensReading

/-!
# The upright coupons of the layers

A turning of a crossing of small size carries the square of the piece to depth zero, near the
centre of the screen and affinely.  There the triangles of the reference are flat for a large
exponent, so in a lens the coupon is an immersed square whose time falls when the turning is
chosen by the sheet and the sign of the tetrahedron.

## Main results

* `FurtherProofs.Orbifold.screen_square_of_isCrossingTwist`: the screen of a small coupon.
* `FurtherProofs.Orbifold.eventually_flat_screen`: the feet of the coupons are in the flat part.
* `FurtherProofs.Orbifold.exists_descendingSquare`: the square in the lens.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (openTetrahedron vertex leg side isUpper)
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open TangleB (spaceEquiv)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (sign)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-! ### The turning -/

/-- The square of the piece is well inside the ball where a turning is linear. -/
theorem norm_spaceEquiv_square {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ‖spaceEquiv (DualModel.square q)‖ ≤ 17 / 40 := by
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := hq
  have h : ‖spaceEquiv (DualModel.square q)‖ ^ 2 ≤ (17 / 40) ^ 2 := by
    rw [norm_spaceEquiv_sq]
    have e : (3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2)) ^ 2 = 9 / 50 * (q.1 - 1 / 2) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]
      ring
    simp only [DualModel.square, e]
    nlinarith [mul_nonneg a₀ (sub_nonneg.2 a₁), mul_nonneg b₀ (sub_nonneg.2 b₁)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h

/-- **The square of a small turning**: it lies at depth zero near the centre of the screen, and
the turning keeps the open tetrahedron. -/
theorem screen_square_of_isCrossingTwist {above i : Bool} {K r lam : ℝ} (hK : 1 ≤ K)
    (hr : r ≤ 1 / (100 * K)) (hlam : 0 < lam)
    {R : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ℝ × ℝ × ℝ}
    (hR : IsCrossingTwist above i K r lam R) :
    (∀ p ∈ openTetrahedron, R p ∈ openTetrahedron) ∧
      ∀ q ∈ unitSquare, ∃ P W : ℝ,
        P = lam * (outward i * (3 * Real.sqrt 2 / 5)) * (q.1 - 1 / 2) ∧
        W = lam * (outward i / 10) * (q.2 - 1 / 2) + outward i * K * P ∧
        |P| ≤ 1 / 20 ∧ |W| ≤ 1 / 20 ∧
        layerScreen above (R (DualModel.square q)) = (0, P, W) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨?_, ?_⟩
  · obtain ⟨C, -, hC, hfix⟩ := hR.support
    intro p hp
    by_cases h : R p ∈ C
    · exact hC h
    · have e : R p = p := R.injective (hfix _ h)
      rwa [e]
  -- the size of the image of the coupon
  set x₀ : ℝ × ℝ × ℝ := (0, 0, 1 / 10) with hx₀
  have hn₀ : ‖spaceEquiv x₀‖ ≤ 17 / 40 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [norm_spaceEquiv_sq, hx₀]
    norm_num
  have e₀ : R x₀ = (lam * (outward i / 10), lam * (outward i / 10),
      2 * outward above * (lam * (outward i / 10))) := by
    refine (poleChart above i K).injective ((hR.coupon x₀ hn₀).trans ?_)
    cases above <;> cases i <;>
      simp [hx₀, couponChart_apply, poleChart_apply, poleScreen, outward] <;>
      constructor <;> ring
  have hne : lam * (outward i / 10) ≠ 0 :=
    mul_ne_zero hlam.ne' (by cases i <;> simp [outward])
  have hsmall : lam < 5 * (1 / (100 * K)) := by
    by_contra hle
    push Not at hle
    have hn : lam / 5 ≤ ‖R x₀‖ := by
      refine le_trans (le_of_eq ?_) ((norm_snd_le _).trans (norm_snd_le _))
      rw [e₀, Real.norm_eq_abs]
      cases above <;> cases i <;> simp [outward, abs_of_pos hlam] <;> ring
    obtain ⟨c, -, hc⟩ := hR.radial x₀ ((hr).trans (le_trans (by linarith) hn))
    exact hne (by simpa [hx₀] using congrArg Prod.fst (e₀.symm.trans hc))
  have hlK : lam * K ≤ 1 / 20 := by
    have h := mul_le_mul_of_nonneg_right hsmall.le hK0.le
    rw [show 5 * (1 / (100 * K)) * K = 1 / 20 by field_simp; ring] at h
    exact h
  have hlam' : lam ≤ 1 / 20 := (le_mul_of_one_le_right hlam.le hK).trans hlK
  intro q hq
  set u := q.1 - 1 / 2 with hu
  set v := q.2 - 1 / 2 with hv
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := hq
  have hua : |u| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hva : |v| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have ho : ∀ b : Bool, |outward b| = 1 := fun b => by cases b <;> simp [outward]
  set P := lam * (outward i * (3 * Real.sqrt 2 / 5)) * u with hP
  have hPb : |P| ≤ lam / 2 := by
    have h2 : Real.sqrt 2 ≤ 5 / 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [hP, abs_mul, abs_mul, abs_mul, ho, one_mul, abs_of_pos hlam,
      abs_of_nonneg (by positivity)]
    calc lam * (3 * Real.sqrt 2 / 5) * |u| ≤ lam * 1 * (1 / 2) := by gcongr; linarith
      _ = lam / 2 := by ring
  refine ⟨P, _, rfl, rfl, hPb.trans (by linarith), ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, ho, one_mul, abs_of_pos hlam, abs_of_pos hK0,
      show |(10 : ℝ)| = 10 by norm_num]
    have h₁ : lam * (1 / 10) * |v| ≤ lam * (1 / 10) * (1 / 2) := by gcongr
    have h₂ : K * |P| ≤ K * (lam / 2) := by gcongr
    nlinarith
  · have h := hR.coupon _ (norm_spaceEquiv_square ⟨⟨a₀, a₁⟩, b₀, b₁⟩)
    simp only [poleChart_apply, couponChart_apply, Prod.smul_mk, smul_eq_mul, Prod.ext_iff] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    rw [layerScreen_apply]
    simp only [poleScreen] at h₂ h₃
    have hP' : (outward above * ((R (DualModel.square q)).1 + (R (DualModel.square q)).2.1) -
        (R (DualModel.square q)).2.2) / 2 = P := by
      rw [hP]
      exact h₂.trans (by simp only [DualModel.square]; ring)
    refine Prod.ext (h₁.trans (by simp [DualModel.square])) (Prod.ext hP' ?_)
    rw [← hP']
    simp only [DualModel.square] at h₃ ⊢
    linear_combination h₃

/-! ### The feet -/

/-- **The feet of the coupons are in the flat part** for a large exponent. -/
theorem eventually_flat_screen (g : ℕ) : ∀ᶠ N in atTop, ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ)
    (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
    (layerScreen (regionAbove x) p).1 = 0 → |(layerScreen (regionAbove x) p).2.1| ≤ 1 / 20 →
      ∀ᶠ u in 𝓝 (referenceTriangle g N x
        (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)),
        planeProfile g u = edge := by
  filter_upwards [eventually_flat_foot g (show (0 : ℝ) < 1 / 5 by norm_num)] with N hN x p hp hD hP
  obtain ⟨-, e₁, e₂⟩ := collapse_layerScreen (regionAbove x) hp
  refine hN x p hp (by rw [hD]; norm_num) (by rw [hD]; norm_num) fun e he => Or.inl ?_
  obtain ⟨P₀, P₁⟩ := abs_le.1 hP
  rcases (idx_cases (regionAbove x) e).resolve_left he with rfl | rfl
  · rw [e₁, hD]; linarith
  · rw [e₂, hD]; linarith

/-! ### The square in the lens -/

/-- The coupon of a piece in the lens: the straight point and the time of its screen. -/
theorem lensPlace_layerChart {N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
    {h : 1 + g ≤ g + 2} {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ)
    (hK : IsRegionChart h δ K) (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    {x : RegionIndex g} {c : Bool} {m : ℝ} {cl f : ℝ → ℝ} (hc : IsBandLevel g m cl)
    {p : ℝ × ℝ × ℝ} (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4))
    {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hfoot : (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 =
      (BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)).2)
    (hheight : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) =
      f ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)).1 : ℝ))
    (hflat : ∀ᶠ u in 𝓝 (referenceTriangle g N x
      (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    (t₂ m₂ : ℝ) :
    lensPlace (referenceChart g N) t₂ m₂ (bandMap hc z).1 =
      ((layerFoot x (layerScreen (regionAbove x) p)).re,
        (layerFoot x (layerScreen (regionAbove x) p)).im,
        m₂ - (m₂ - t₂) * layerTime f cl c (layerScreen (regionAbove x) p).2.2) := by
  obtain ⟨e₁, e₂⟩ := cylinderDiffeomorph_layerChart (T := doubleCollar hδ hK) hδ hK hN
    (cell_layerTetrahedron hδ hK x c) hp
  set u := referenceTriangle g N x (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)
  have hz : (bandMap hc z).1 = (u.1, u.2, sign c *
      √(edge - cl (f (7 / 8 - (layerScreen (regionAbove x) p).2.2 / 2)))) := by
    show bandPoint g (_, cl _) = _
    rw [hfoot, e₂, hheight, e₁]
    refine bandPoint_lift c hflat (hc.mem_Ico ?_)
    rw [← e₁, ← hheight]
    exact Subtype.coe_prop _
  have hs : (√edge : ℝ) ≠ 0 := (Real.sqrt_pos.2 edge_pos).ne'
  rw [lensPlace, hz, referenceChart_triangle, regionPoint_layerFoot x hp]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [slabTime, layerTime]
  field_simp
  ring

/-- A smooth map of the line into `[-1 / 10, 1 / 10]` that is the identity about
`[-1 / 20, 1 / 20]`. -/
theorem exists_clamp : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, |ρ s| ≤ 1 / 10) ∧
    ∀ s, |s| ≤ 1 / 20 → ρ =ᶠ[𝓝 s] id := by
  let χ : ContDiffBump (0 : ℝ) := ⟨3 / 40, 1 / 10, by norm_num, by norm_num⟩
  refine ⟨fun s => s * χ s, contDiff_id.mul χ.contDiff, fun s => ?_, fun s hs => ?_⟩
  · rcases lt_or_ge |s| (1 / 10) with h | h
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg s) χ.le_one).trans h.le
    · have h0 : χ s = 0 := χ.zero_of_le_dist (by simpa [χ, Real.dist_eq] using h)
      simp [h0]
  · filter_upwards [(continuous_abs.continuousAt (x := s)).eventually
      (Iio_mem_nhds (show |s| < 3 / 40 by linarith))] with r hr
    have h1 : χ r = 1 := χ.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall, Real.dist_eq] using (mem_Iio.1 hr).le)
    simp [h1]

/-- **The square in the lens.**  With the straight point of depth zero at a multiple of the first
coordinate across and the time of an affine third coordinate of the screen, a square is the
restriction of a global one, immersed and falling in time when that coordinate has the right
slope for the sheet. -/
theorem exists_descendingSquare (x : RegionIndex g) (c : Bool) {m : ℝ} {cl f : ℝ → ℝ}
    (hc : IsBandLevel g m cl) (hf : ContDiff ℝ ∞ f) (hfd : ∀ h, 0 < deriv f h) (hf0 : f 0 = 0)
    (hf1 : f 1 = 1) {t₂ m₂ : ℝ} (ht : t₂ < m₂) {a b e : ℝ} (ha : a ≠ 0) (hb : sign c * b < 0)
    (hW : ∀ q ∈ unitSquare, |b * (q.2 - 1 / 2) + e * (q.1 - 1 / 2)| ≤ 1 / 20) :
    ∃ F : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ F ∧ ∀ q ∈ unitSquare,
      F q = ((layerFoot x (0, a * (q.1 - 1 / 2), 0)).re, (layerFoot x (0, a * (q.1 - 1 / 2), 0)).im,
          m₂ - (m₂ - t₂) * layerTime f cl c (b * (q.2 - 1 / 2) + e * (q.1 - 1 / 2))) ∧
        Function.Injective (fderiv ℝ F q) ∧ (fderiv ℝ F q (0, 1)).2.2 < 0 := by
  obtain ⟨ρ, hρ, hρb, hρid⟩ := exists_clamp
  set ℓ : ℝ × ℝ → ℝ := fun q => b * (q.2 - 1 / 2) + e * (q.1 - 1 / 2)
  have hmono : StrictMono f := strictMono_of_deriv_pos hfd
  have hmem : ∀ W, |W| ≤ 1 / 10 → f (7 / 8 - W / 2) ∈ Icc (0 : ℝ) 1 := fun W hW => by
    obtain ⟨h₀, h₁⟩ := abs_le.1 hW
    exact ⟨hf0 ▸ hmono.monotone (by linarith), hf1 ▸ hmono.monotone (by linarith)⟩
  set L : ℝ × ℝ × ℝ := layerFrame x (0, a, 0)
  set T : ℝ → ℝ := fun W => m₂ - (m₂ - t₂) * layerTime f cl c W
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    ((layerBase x).1 + (q.1 - 1 / 2) * L.1, (layerBase x).2.1 + (q.1 - 1 / 2) * L.2.1,
      T (ρ (ℓ q)))
  have hT : ∀ W, |W| ≤ 1 / 10 → ContDiffAt ℝ ∞ T W := fun W hW =>
    contDiffAt_const.sub
      (contDiffAt_const.mul (contDiffAt_layerTime hc c hf.contDiffAt (hmem W hW)))
  have hℓ : ∀ q, HasFDerivAt ℓ (b • ContinuousLinearMap.snd ℝ ℝ ℝ +
      e • ContinuousLinearMap.fst ℝ ℝ ℝ) q := fun q =>
    ((hasFDerivAt_snd.sub_const _).const_mul b).add ((hasFDerivAt_fst.sub_const _).const_mul e)
  have hF : ContDiff ℝ ∞ F := by
    refine (by fun_prop :
        ContDiff ℝ ∞ fun q : ℝ × ℝ => (layerBase x).1 + (q.1 - 1 / 2) * L.1).prodMk
      ((by fun_prop : ContDiff ℝ ∞
        fun q : ℝ × ℝ => (layerBase x).2.1 + (q.1 - 1 / 2) * L.2.1).prodMk ?_)
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    exact ContDiffAt.comp (g := T) (f := fun q => ρ (ℓ q)) q (hT _ (hρb _))
      (hρ.contDiffAt.comp q (by fun_prop))
  refine ⟨F, hF, fun q hq => ?_⟩
  have hℓq : |ℓ q| ≤ 1 / 20 := hW q hq
  have hρe : ρ (ℓ q) = ℓ q := (hρid _ hℓq).self_of_nhds
  have hℓ' : |ℓ q| ≤ 1 / 10 := hℓq.trans (by norm_num)
  obtain ⟨d, hd, hsign⟩ := exists_hasDerivAt_layerTime hc c
    (hf.differentiable (by simp) _).hasDerivAt (hfd _) (hmem _ hℓ')
  have hTd : HasDerivAt T (-((m₂ - t₂) * d)) (ℓ q) :=
    (hd.const_mul (m₂ - t₂)).const_sub m₂
  have h3 : HasFDerivAt (fun q => T (ρ (ℓ q))) ((-((m₂ - t₂) * d)) •
      (b • ContinuousLinearMap.snd ℝ ℝ ℝ + e • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    have hρd : HasDerivAt ρ 1 (ℓ q) :=
      (hasDerivAt_id (ℓ q)).congr_of_eventuallyEq (hρid _ hℓq)
    have hTρ : HasDerivAt (T ∘ ρ) (-((m₂ - t₂) * d) * 1) (ℓ q) :=
      HasDerivAt.comp (ℓ q) (by rw [hρe]; exact hTd) hρd
    rw [mul_one] at hTρ
    exact hTρ.comp_hasFDerivAt q (hℓ q)
  have hFd : HasFDerivAt F (((L.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      ((L.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((-((m₂ - t₂) * d)) •
        (b • ContinuousLinearMap.snd ℝ ℝ ℝ + e • ContinuousLinearMap.fst ℝ ℝ ℝ)))) q :=
    (((hasFDerivAt_fst.sub_const _).mul_const L.1).const_add _).prodMk
      ((((hasFDerivAt_fst.sub_const _).mul_const L.2.1).const_add _).prodMk h3)
  have hdb : 0 < d * b := by
    cases c <;> simp [sign] at hsign hb
    · exact mul_pos hsign hb
    · exact mul_pos_of_neg_of_neg hsign hb
  refine ⟨?_, ?_, ?_⟩
  · have hfoot : layerFrame x (0, a * (q.1 - 1 / 2), 0) = (q.1 - 1 / 2) • L := by
      rw [← map_smul]
      exact congrArg _ (by simp [mul_comm])
    simp only [F, hρe, T, layerFoot, hfoot, ℓ, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
  · rw [hFd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hL : L.2.1 = a * (slitDir.im / 20) := by
      simp [L, layerFrame_apply]
    have hs : slitDir.im ≠ 0 := by norm_num [slitDir]
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, add_apply,
      hL] at hv
    obtain ⟨-, h₂, h₃⟩ := hv
    have hv₁ : v.1 = 0 :=
      (mul_eq_zero.1 h₂).resolve_left (mul_ne_zero ha (div_ne_zero hs (by norm_num)))
    simp only [hv₁, mul_zero, add_zero] at h₃
    have h : (m₂ - t₂) * (d * b) * v.2 = 0 := by linear_combination -h₃
    exact Prod.ext hv₁ ((mul_eq_zero.1 h).resolve_left (mul_ne_zero (by linarith) hdb.ne'))
  · rw [hFd.fderiv]
    simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, add_apply, mul_one, mul_zero, add_zero]
    nlinarith

end FurtherProofs.Orbifold

end
