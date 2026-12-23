/-
Rays of stars and rectangles in twisted polar coordinates.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Tail
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Annulus
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart

/-!
# Rays in twisted polar coordinates

Where the cut misses the rays of a star, each ray is the graph of an angle over the radius, and a
rectangle with one base at a radius has the rays there, which leave it outwards.

## Main results

* `DefectTQFT.FRS.exists_constant_cut`: near the centre some constant angle is a cut.
* `DefectTQFT.FRS.exists_rayAngles`: the angles of the rays.
* `DefectTQFT.FRS.mfderivWithin_comp_rayCurve`: their velocities.
* `DefectTQFT.FRS.exists_rectangle`: the rectangle of the orientation of the map.
-/

open Set Metric Filter Real RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane Disc polar dir upper IsStar)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {W : Disc X} {G : Set X} {n : ℕ} {θ : Fin n → ℝ → ℝ} {τ : ℝ → ℝ} {r R : ℝ}

/-- Near the centre some constant angle misses all rays. -/
theorem exists_constant_cut (h : IsStar G W θ) :
    ∃ t₀ : ℝ, ∃ R₀ > 0, R₀ ≤ W.radius ∧
      ∀ ρ ∈ Icc 0 R₀, ∀ j, ∀ m : ℤ, t₀ ≠ θ j ρ + m * (2 * π) := by
  have hc : (range fun p : Fin n × ℤ => θ p.1 0 + p.2 * (2 * π)).Countable := countable_range _
  obtain ⟨t₀, ht₀⟩ := (hc.dense_compl ℝ).nonempty
  -- the condition is open
  have hev : ∀ j, ∀ᶠ ρ in 𝓝 (0 : ℝ), dir (θ j ρ) ≠ dir t₀ := fun j => by
    refine ((Net.continuous_dir.comp (h.continuous j)).continuousAt).eventually_ne fun e => ?_
    obtain ⟨m, hm⟩ := Net.dir_eq_dir_iff.1 e
    exact ht₀ ⟨(j, m), hm.symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
  refine ⟨t₀, min (ε / 2) W.radius, lt_min (half_pos hε) W.radius_pos, min_le_right _ _,
    fun ρ hρ j m e => hball (y := ρ) ?_ j (Net.dir_eq_dir_iff.2 ⟨m, e⟩)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
  linarith [hρ.2, min_le_left (ε / 2) W.radius]

variable (h : IsStar G W θ) (hin : W.radius < W.centre 0) (hr : 0 < r) (hR : R ≤ W.radius)
  (hrR : r ≤ R) (hτ : ContDiffOn ℝ ∞ τ (Icc r R))
include h hin hr hR hrR hτ

/-- **The angles of the rays** from a cut which misses them. -/
theorem exists_rayAngles (hoff : ∀ ρ ∈ Icc r R, ∀ j, ∀ m : ℤ, τ ρ ≠ θ j ρ + m * (2 * π)) :
    ∃ φ : Fin n → ℝ → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (φ j) (Icc r R) ∧ MapsTo (φ j) (Icc r R) (Ioo 0 (2 * π))) ∧
      (∀ (f : X → X) j, ∀ ρ ∈ Icc r R, annulusMap f W τ !₂[φ j ρ, ρ] = f (W.rayCurve θ j ρ)) ∧
      (∀ ρ ∈ Icc r R, Function.Injective fun j => φ j ρ) ∧
      ∀ z ∈ band r R, W.coord.symm (polar W.centre (z 1) (z 0 + τ (z 1))) ∈ G →
        ∃ j, z 0 = φ j (z 1) := by
  have hI : ∀ j, ContDiffOn ℝ ∞ (θ j) (Icc r R) := fun j =>
    (h.smooth j).mono fun ρ hρ => ⟨hr.le.trans hρ.1, hρ.2.trans hR⟩
  choose m hm using fun j => exists_angle_lift (f := fun ρ => θ j ρ - τ ρ) hrR
    ((hI j).continuousOn.sub hτ.continuousOn) fun ρ hρ m e => hoff ρ hρ j (-m) (by
      push_cast
      linarith)
  set φ : Fin n → ℝ → ℝ := fun j ρ => θ j ρ - τ ρ + m j * (2 * π) with hφ
  have hdir : ∀ j ρ, dir (φ j ρ + τ ρ) = dir (θ j ρ) := fun j ρ =>
    (Net.dir_eq_dir_iff.2 ⟨m j, by simp only [hφ]; ring⟩).symm
  refine ⟨φ, fun j => ⟨((hI j).sub hτ).add contDiffOn_const, hm j⟩, fun f j ρ _ => ?_,
    fun ρ hρ i j e => ?_, fun z hz hzG => ?_⟩
  · simp [annulusMap, Disc.rayCurve, polar, hdir]
  · refine h.separated ρ ⟨hr.le.trans hρ.1, hρ.2.trans hR⟩ ?_
    show dir (θ i ρ) = dir (θ j ρ)
    rw [← hdir i ρ, ← hdir j ρ, show φ i ρ = φ j ρ from e]
  · have hz1 : z 1 ∈ Icc 0 W.radius := ⟨hr.le.trans hz.2.1, hz.2.2.trans hR⟩
    have hcoord := coord_symm_polar hin hr.le hR hz.2 (z 0 + τ (z 1))
    have hmem := polar_mem_disc hin hr.le hR hz.2 (z 0 + τ (z 1))
    have hcar : W.coord.symm (polar W.centre (z 1) (z 0 + τ (z 1))) ∈ W.carrier := by
      rw [W.carrier_eq_image]
      exact mem_image_of_mem _ hmem
    have hrays := (h.mem_iff hcar).1 hzG
    rw [hcoord] at hrays
    obtain ⟨-, j, l, hl⟩ := (Net.polar_mem_rays_iff (hr.trans_le hz.2.1)).1 hrays
    refine ⟨j, ?_⟩
    -- two angles in one period
    have hpi : 0 < 2 * π := by positivity
    have hjm := hm j (z 1) hz.2
    have e : z 0 - φ j (z 1) = (l - m j) * (2 * π) := by simp only [hφ]; linarith
    have h2 : -1 < ((l - m j : ℤ) : ℝ) := by
      push_cast
      nlinarith [hz.1.1, hjm.2]
    have h3 : ((l - m j : ℤ) : ℝ) < 1 := by
      push_cast
      nlinarith [hz.1.2, hjm.1]
    have hlm : l - m j = 0 := by
      have : -1 < l - m j ∧ l - m j < 1 := ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
      omega
    have : ((l : ℝ) - m j) = 0 := by exact_mod_cast hlm
    rw [this, zero_mul] at e
    linarith

omit h hrR in
/-- **The velocity of a moved ray** is carried from its graph. -/
theorem mfderivWithin_comp_rayCurve [IsManifold (𝓡∂ 2) ∞ X] {f : X → X}
    (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfi : Function.Injective f)
    (hfd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)) {φ : ℝ → ℝ} {j : Fin n}
    (hφ : ContDiffOn ℝ ∞ φ (Icc r R)) (hφI : MapsTo φ (Icc r R) (Ioo 0 (2 * π)))
    (heq : ∀ ρ ∈ Icc r R, annulusMap f W τ !₂[φ ρ, ρ] = f (W.rayCurve θ j ρ)) {a : ℝ}
    (ha : a ∈ Ioo r R) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (f ∘ W.rayCurve θ j) (Icc 0 W.radius) a (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) =
      drawDeriv (annulusMap f W τ) (band r R) !₂[φ a, a] !₂[deriv φ a, 1] := by
  have hrR' : r < R := ha.1.trans ha.2
  have hD := isDrawingMap_annulusMap hf hfi hfd hin hr hrR' hR hτ
  have hn : Icc r R ∈ 𝓝 a := Icc_mem_nhds ha.1 ha.2
  have hn' : Icc 0 W.radius ∈ 𝓝 a := Icc_mem_nhds (hr.trans ha.1) (ha.2.trans_le hR)
  set γ : ℝ → Plane := fun ρ => !₂[φ ρ, ρ] with hγ
  have hγm : MapsTo γ (Icc r R) (band r R) := fun ρ hρ =>
    ⟨by simpa [hγ] using hφI hρ, by simpa [hγ] using hρ⟩
  have hγd : HasDerivWithinAt γ !₂[deriv φ a, 1] (Icc r R) a := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · simp only [hγ]
      refine ((((hφ.contDiffAt hn).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
        (s := Icc r R)).hasFDerivWithinAt.congr_fderiv ?_)
      ext
      simp
    · simp only [hγ]
      refine ((hasDerivWithinAt_id a (Icc r R)).hasFDerivWithinAt.congr_fderiv ?_)
      ext
      simp
  have hu := ((uniqueDiffOn_Icc hrR') a (Ioo_subset_Icc_self ha)).uniqueMDiffWithinAt
  -- the same for any map of the plane, so that the kernel does not unfold the annulus map
  have gen : ∀ (F : Plane → X) (g : ℝ → X) (D : Plane →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      HasMFDerivWithinAt 𝓘(ℝ, Plane) (𝓡∂ 2) F (band r R) (γ a) D →
      (∀ ρ ∈ Icc r R, F (γ ρ) = g ρ) →
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 W.radius) a (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) = D !₂[deriv φ a, 1] := fun F g D hF hg => by
    have h1 := hF.comp a hγd.hasFDerivWithinAt.hasMFDerivWithinAt hγm
    rw [mfderivWithin_of_mem_nhds hn', ← mfderivWithin_of_mem_nhds hn]
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
      ((mfderivWithin_congr (f := F ∘ γ) (fun ρ hρ => (hg ρ hρ).symm)
        (hg a (Ioo_subset_Icc_self ha)).symm).trans (h1.mfderivWithin hu))).trans ?_
    show D (ContinuousLinearMap.toSpanSingleton ℝ !₂[deriv φ a, (1 : ℝ)] (1 : ℝ)) = _
    simp
  exact gen (annulusMap f W τ) (f ∘ W.rayCurve θ j) _
    (hD.hasMFDerivWithinAt (hγm (Ioo_subset_Icc_self ha))) heq

omit h hin hr hR hrR hτ in
/-- **The rectangle of the rays.** Angles in an interval are places, inside it, on the base at the
radius `a` of a rectangle of the sign `σ` on the side of the smaller radii, its top for `top`; what
moves outwards there leaves it. -/
theorem exists_rectangle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (top : Bool) {lo hi a b : ℝ}
    (hlh : lo < hi) (hba : b < a) :
    ∃ o u v : Plane, 0 < σ * area u v ∧
      (∀ q ∈ unitSquare, affineSquare o u v q 0 ∈ Icc lo hi ∧
        affineSquare o u v q 1 ∈ Icc b a) ∧
      (∀ p ∈ Ioo lo hi, ∃ x ∈ Ioo (0 : ℝ) 1, affineSquare o u v (x, level top) = !₂[p, a]) ∧
      ∀ w : Plane, 0 < w 1 → LeavesSide u v top w := by
  set ζ : ℝ := outward top
  set w₀ := hi - lo
  have hw₀ : 0 < w₀ := sub_pos.2 hlh
  set L := ζ * σ * w₀ with hL
  refine ⟨!₂[(lo + hi) / 2 - L / 2, if top then b else a], !₂[L, 0], !₂[0, ζ * (a - b)],
    ?_, fun q hq => ?_, fun p hp => ⟨(p - (lo + hi) / 2) / L + 1 / 2, ?_, ?_⟩, fun w hw => ?_⟩
  · cases top <;> rcases hσ with rfl | rfl <;> simp [ζ, outward, area, L] <;> nlinarith
  · obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hq
    constructor <;> cases top <;> rcases hσ with rfl | rfl <;>
      simp [affineSquare, ζ, outward, L, w₀] <;> constructor <;> nlinarith
  · have hLw : |L| = w₀ := by
      cases top <;> rcases hσ with rfl | rfl <;> simp [ζ, outward, L, abs_of_pos hw₀]
    have hlt : |(p - (lo + hi) / 2) / L| < 1 / 2 := by
      rw [abs_div, hLw, div_lt_iff₀ hw₀, abs_lt]
      constructor <;> linarith [hp.1, hp.2]
    constructor <;> linarith [(abs_lt.1 hlt).1, (abs_lt.1 hlt).2]
  · have hL0 : L ≠ 0 := by
      cases top <;> rcases hσ with rfl | rfl <;> simp [ζ, outward, L, hw₀.ne']
    ext i
    fin_cases i
    · simp [affineSquare]
      field_simp
      ring
    · cases top <;> simp [affineSquare, ζ, outward, level]
  · refine ⟨w 0 / L, w 1 / (a - b), div_pos hw (sub_pos.2 hba), ?_⟩
    have hL0 : L ≠ 0 := by
      cases top <;> rcases hσ with rfl | rfl <;> simp [ζ, outward, L, hw₀.ne']
    have hne : a - b ≠ 0 := (sub_pos.2 hba).ne'
    ext i
    fin_cases i
    · simp [hL0]
    · cases top <;> simp [ζ, outward]
      all_goals (field_simp; try ring)

end DefectTQFT.FRS

end
