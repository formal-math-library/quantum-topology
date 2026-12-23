/-
The local triangles of the two maps of the surgery triangle on the torus.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleLocalRegion
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleShearedRegion
import Canon.Lemmas.FloerAnalysis.SURG.TriangleSameIndex

/-!
# The local triangles on the torus

In positive coordinates along the meridian or along the longitude, that axis and the middle curve
are two graphs, multiples of the middle height, which part at the top `3 ε / 10`.  At a crossing
of a lower circle with the axis they bound with it, for small `ε`, one small triangle in the thin
cross and off the squares about the integral points.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_meridianTriangle`: the triangle of the first map.
* `FloerAnalysis.Surgery.TriangleFrame.exists_longitudeTriangle`: the triangle of the second map.
-/

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold
open Manifold3 FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- A closed curve that reads `ℓ` in coordinates `G` runs along the direction of `ℓ`. -/
private theorem runsAlong_of_param {S : Type*} {G : ℝ × ℝ → S} {c : Circle → S} {ℓ : ℝ → ℝ × ℝ}
    {v : ℝ × ℝ} {μ u₀ : ℝ} (hc : ∀ u, c (Circle.exp (u * (2 * π))) = G (ℓ u)) (hμ : μ ≠ 0)
    (hℓ : HasDerivAt ℓ (μ • v) u₀) : RunsAlong G c (ℓ u₀) v := by
  have hpi := Real.two_pi_pos.ne'
  refine ⟨_, hc u₀, fun φ => ℓ (u₀ + φ / (2 * π)), 1 / (2 * π) * μ,
    mul_ne_zero (one_div_ne_zero hpi) hμ, ?_, by simp, Eventually.of_forall fun φ => ?_⟩
  · rw [mul_smul]
    exact hℓ.scomp_of_eq (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).div_const (2 * π)).const_add u₀)
      (by simp)
  · simp only [comp_apply]
    rw [← hc, ← Circle.exp_add]
    congr 2
    field_simp

/-- The middle height is differentiable. -/
private theorem differentiable_middleHeight {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    Differentiable ℝ (middleHeight hε hε') :=
  (contDiff_diagonalHeight _ _ hε hε' _).differentiable (by simp)

/-- The quarter turn that puts the meridian on the axis of angles. -/
private def turn : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

/-- The quarter turn in coordinates. -/
private theorem turn_apply (x : ℝ × ℝ) : turn x = (-x.2, x.1) := by
  simp [turn]

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {t : ℕ} (F : TriangleFrame S t)

/-- **The triangle along an axis.**  In coordinates `G` of the torus along an axis let the circles
`β` and `γ` be the graphs of `a` and `a - 1` times the middle height.  Next to a crossing of a
lower circle with the axis they bound with it the local triangle with a vertex at the top. -/
private theorem exists_axisTriangle {G : ℝ × ℝ → S} (hG : ∀ x, ∃ y, F.torus y = G x ∧
      (∀ δ, x ∈ cross δ → y ∈ cross δ) ∧ ∀ δ : ℝ,
        (∀ m n : ℤ, δ ≤ |x.1 - m| ∨ δ ≤ |x.2 - n|) → ∀ m n : ℤ, δ ≤ |y.1 - m| ∨ δ ≤ |y.2 - n|)
    (hper : ∀ (x : ℝ × ℝ) (m : ℤ), G (x.1 + m, x.2) = G x)
    (hloc : ∀ x : ℝ × ℝ, |x.2| < F.radius → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x ∧
      0 < signedArea (Isotopy.bandDeriv G x ((1 : ℝ), (0 : ℝ)))
        (Isotopy.bandDeriv G x ((0 : ℝ), (1 : ℝ))))
    (hinj : ∀ x y : ℝ × ℝ, |x.2| < F.radius → |y.2| < F.radius → G x = G y →
      (∃ m : ℤ, x.1 - y.1 = m) ∧ ∃ n : ℤ, x.2 - y.2 = n)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (β γ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Fin (t + 1) → Circle → S)
    (hβrun : ∀ ε hε hε' s, RunsAlong G (β ε hε hε' (Fin.last t))
      (s, a * middleHeight hε hε' s) (1, a * deriv (middleHeight hε hε') s))
    (hγrun : ∀ ε hε hε' s, RunsAlong G (γ ε hε hε' (Fin.last t))
      (s, (a - 1) * middleHeight hε hε' s) (1, (a - 1) * deriv (middleHeight hε hε') s))
    (hβonly : ∀ ε hε hε', ε ≤ F.radius → ∀ x : ℝ × ℝ, |x.2| < F.radius →
      |middleHeight hε hε' x.1| < 1 / 4 → G x ∈ range (β ε hε hε' (Fin.last t)) →
        x.2 = a * middleHeight hε hε' x.1)
    (hγonly : ∀ ε hε hε', ε ≤ F.radius → ∀ x : ℝ × ℝ, |x.2| < F.radius →
      |middleHeight hε hε' x.1| < 1 / 4 → G x ∈ range (γ ε hε hε' (Fin.last t)) →
        x.2 = (a - 1) * middleHeight hε hε' x.1)
    {k : Fin (t + 1)} {θ₀ v₀ : ℝ} (h₀ : F.lower k (Circle.exp θ₀) = G (v₀, 0))
    (htr : signedArea (curveVelocity (fun θ => F.lower k (Circle.exp θ)) θ₀)
      (Isotopy.bandDeriv G (v₀, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0)
    (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ N ∈ 𝓝 (G (v₀, 0)), ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ u ∈ N, ∀ v ∈ N, u ∈ range (F.lower k) → u ∈ range (β ε hε hε' (Fin.last t)) →
        v ∈ range (F.lower k) → v ∈ range (γ ε hε hε' (Fin.last t)) →
          F.HasLocalTriangle (β ε hε hε') (γ ε hε hε') ε k (Fin.last t) u
            (G (3 / 10 * ε, 0)) v := by
  have hR := F.radius_pos
  have hR2 := F.radius_lt
  have hlow := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨rp, hrp, hin, hprof⟩ := exists_middleHeight_profile hv₀
  obtain ⟨σ, η, r₀, Ls, hηδ, hr₀δ, hσ₀⟩ := exists_isStrand_periodic (half_pos hR) hper
    (fun x hx => (hloc x (hx.trans_lt (half_lt_self hR))).1)
    (fun x y hx hy he => by
      obtain ⟨hm, n, hn⟩ := hinj x y (hx.trans_lt (half_lt_self hR))
        (hy.trans_lt (half_lt_self hR)) he
      have h1 := abs_le.1 hx
      have h2 := abs_le.1 hy
      have h3 : |((n : ℤ) : ℝ)| < 1 := by
        rw [← hn, abs_lt]
        constructor <;> linarith
      rw [← Int.cast_abs] at h3
      have h4 : |n| < 1 := by exact_mod_cast h3
      rw [Int.abs_lt_one_iff.1 h4, Int.cast_zero, sub_eq_zero] at hn
      exact ⟨hn, hm⟩)
    hlow h₀ htr (δ := min rp (F.radius / 2)) (lt_min hrp (half_pos hR))
  have hη := hσ₀.width_pos
  have hηr : η ≤ rp := hηδ.trans (min_le_left _ _)
  have hLs : 0 ≤ Ls :=
    (abs_nonneg _).trans (hσ₀.deriv_le 0 ⟨by linarith [hσ₀.height_pos], hσ₀.height_pos⟩)
  obtain ⟨r, hr, hrr, hσ, hnear⟩ := hσ₀.exists_mono_near
  have hrR : r ≤ F.radius / 2 := hrr.trans (hr₀δ.trans (min_le_right _ _))
  have hedge : ∀ s ∈ Icc (v₀ - η) (v₀ + η), s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    hin ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htop : v₀ + η < 1 := (hedge _ ⟨by linarith, le_rfl⟩).2
  obtain ⟨ε₁, hε₁, hprofile⟩ := hprof (min (r / 8) (1 / (8 * (Ls + 1))))
    (lt_min (by linarith) (by positivity))
  set B : Set (ℝ × ℝ) := Ioo (v₀ - η / 4) (v₀ + η / 4) ×ˢ Ioo (-r) r
  have hBR : ∀ x ∈ B, |x.2| < F.radius := fun x hx =>
    (abs_lt.2 hx.2).trans_le (hrR.trans (half_le_self hR.le))
  refine ⟨G '' B, (isOpen_image_of_isLocalDiffeomorphAt (isOpen_Ioo.prod isOpen_Ioo)
      fun x hx => (hloc x (hBR x hx)).1).mem_nhds
      ⟨(v₀, 0), ⟨⟨by linarith, by linarith⟩, by linarith, hr⟩, rfl⟩,
    min (min ε₁ F.radius) (1 - (v₀ + η)), lt_min (lt_min hε₁ hR) (by linarith),
    fun ε hε hε' hlt u hu v hv huα huβ hvα hvγ => ?_⟩
  obtain ⟨hlt', hεtop⟩ := lt_min_iff.1 hlt
  obtain ⟨hltp, hεR⟩ := lt_min_iff.1 hlt'
  obtain ⟨hθlo, hneg, hflat⟩ := hprofile ε hε hε' hltp
  set d := middleHeight hε hε' with hd
  have hdd : Differentiable ℝ d := differentiable_middleHeight hε hε'
  have hdθ : d (3 / 10 * ε) = 0 := middleHeight_three_tenths hε hε'
  have hθ : (0 : ℝ) < 3 / 10 * ε := by linarith
  -- the size of the middle height on the way
  have hδr : ∀ {x : ℝ}, x < min (r / 8) (1 / (8 * (Ls + 1))) → x < r / 8 :=
    fun hx => hx.trans_le (min_le_left _ _)
  have hdsmall : ∀ s ∈ Icc (3 / 10 * ε) (v₀ + η), |d s| < r / 8 := fun s hs => by
    rcases hs.1.eq_or_lt with e | e
    · rw [← e, hdθ, abs_zero]
      linarith
    · have := hneg s ⟨e, hs.2.trans (by linarith)⟩
      exact hδr (abs_lt.2 ⟨this.1, this.2.trans (lt_min (by linarith) (by positivity))⟩)
  have hmul : ∀ {c x y : ℝ}, |c| ≤ 1 → |x| < y → |c * x| < y := fun hc hx => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans_lt hx
  have hca : |a| ≤ 1 := abs_le.2 ⟨by linarith, ha1⟩
  have hcb : |a - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hderiv : ∀ c : ℝ, deriv (fun s => c * d s) = fun s => c * deriv d s :=
    fun c => funext fun s => ((hdd s).hasDerivAt.const_mul c).deriv
  have hBI : ∀ x ∈ B, x.1 ∈ Icc (3 / 10 * ε) (v₀ + η) := fun x hx =>
    ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hIR : ∀ {x : ℝ × ℝ}, x.1 ∈ Icc (3 / 10 * ε) (v₀ + η) → |d x.1| < 1 / 4 := fun hx =>
    (hdsmall _ hx).trans_le (by linarith)
  have hβ' := hβonly ε hε hε' hεR.le
  have hγ' := hγonly ε hε hε' hεR.le
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hv
  have ex : x = (x.1, a * d x.1) := Prod.ext rfl (hβ' x (hBR x hx) (hIR (hBI x hx)) huβ)
  have ex' : x' = (x'.1, (a - 1) * d x'.1) :=
    Prod.ext rfl (hγ' x' (hBR x' hx') (hIR (hBI x' hx')) hvγ)
  obtain ⟨K, E, Φ, Ψ, φ, hreg, hK, hm, hI, h1⟩ := exists_shearedRegion (G := G) (lo := 0) (hi := 1)
    (L := 3 / 10 * ε) (R := v₀ + η) (ρ := F.radius / 2)
    (fun p hp => (hloc p ((abs_lt.2 hp.2).trans (half_lt_self hR))).1)
    (fun p hp q hq e => by
      obtain ⟨⟨m, hm⟩, n, hn⟩ := hinj p q ((abs_lt.2 hp.2).trans (half_lt_self hR))
        ((abs_lt.2 hq.2).trans (half_lt_self hR)) e
      have key : ∀ {z w : ℝ} {i : ℤ}, |z - w| < 1 → z - w = i → z = w := fun {z w i} h1 h2 => by
        rw [h2, ← Int.cast_abs] at h1
        have h4 : |i| < 1 := by exact_mod_cast h1
        rw [Int.abs_lt_one_iff.1 h4, Int.cast_zero, sub_eq_zero] at h2
        exact h2
      refine Prod.ext (key ?_ hm) (key ?_ hn) <;> rw [abs_lt] <;> constructor <;>
        linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, hp.2.1, hp.2.2, hq.2.1, hq.2.2])
    (fun p hp => by
      have hlp := hloc p ((abs_lt.2 hp.2).trans (half_lt_self hR))
      rw [bandArea_self (hlp.1.mdifferentiableAt (by simp))]
      exact hlp.2)
    hθ htop hlow hσ hrR hnear
    (fun s hs => ⟨by linarith [hs.1], hs.2⟩)
    (θ := 3 / 10 * ε) ⟨le_rfl, by linarith⟩
    (by rw [abs_of_pos (by linarith : 0 < v₀ - 3 / 10 * ε)]; linarith)
    (f := fun s => a * d s) (g := fun s => (a - 1) * d s)
    (contDiff_const.mul (contDiff_diagonalHeight _ _ hε hε' _))
    ((contDiff_const.mul (contDiff_diagonalHeight _ _ hε hε' _)).of_le (by simp))
    (by simp [hdθ])
    (by
      rw [hderiv, hderiv]
      have := deriv_middleHeight_neg hε hε' (3 / 10 * ε)
      simp only [← hd] at this
      linarith)
    (fun s hs hne => by
      have hlt : 3 / 10 * ε < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
      have := (hneg s ⟨hlt, hs.2.trans (by linarith)⟩).2
      nlinarith)
    (fun s hs => ⟨hmul hca (hdsmall s hs), hmul hcb (hdsmall s hs)⟩)
    (τ := 1 / (8 * (Ls + 1)))
    (fun s hs => by
      obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
      have h := ((hflat s ⟨by linarith, by linarith⟩).2).trans_le (min_le_right _ _)
      simp only [hderiv] at h ⊢
      exact ⟨(hmul hca h).le, (hmul hcb h).le⟩)
    (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
    (β := β ε hε hε' (Fin.last t)) (γ := γ ε hε hε' (Fin.last t))
    (fun s _ => by simpa only [hderiv] using hβrun ε hε hε' s)
    (fun s _ => by simpa only [hderiv] using hγrun ε hε hε' s)
    (fun p hp hm => hβ' p ((abs_lt.2 hp.2).trans_le (hrR.trans (half_le_self hR.le))) (hIR hp.1) hm)
    (fun p hp hm => hγ' p ((abs_lt.2 hp.2).trans_le (hrR.trans (half_le_self hR.le))) (hIR hp.1) hm)
    (s₁ := x.1) (s₂ := x'.1) (abs_lt.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
    (ex ▸ mem_iUnion.2 ⟨k, huα⟩) (abs_lt.2 ⟨by linarith [hx'.1.1], by linarith [hx'.1.2]⟩)
    (ex' ▸ hvα) (ex' ▸ hvγ)
  refine ⟨K, E, Φ, Ψ, φ, hreg, by rw [hm, ← ex], by rw [h1, hdθ, mul_zero], by rw [hI, ← ex'],
    fun i hi => absurd hi.symm (Fin.castSucc_ne_last i), fun _ => hK.trans ?_⟩
  rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
  obtain ⟨y, hy, hycross, hysquare⟩ := hG p
  refine ⟨y, ⟨hycross _ (mem_cross.2 ?_), hysquare _ fun m n => Or.inl ?_⟩, hy⟩
  · have hp2' : |p.2| ≤ 2 * |d p.1| := by
      calc |p.2| ≤ |p.2 - a * d p.1| + |a * d p.1| := by
            simpa using abs_add_le (p.2 - a * d p.1) (a * d p.1)
        _ ≤ |d p.1| + |d p.1| := add_le_add
            (hp2.trans (le_of_eq (by rw [← abs_neg]; congr 1; ring)))
            (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hca)
        _ = 2 * |d p.1| := by ring
    rcases mem_cross.1 (diagonalHeight_mem_cross (η := 1 / 8) (c := 3 / 10) (by norm_num)
      (by norm_num) hε hε' (by norm_num) (by norm_num) le_rfl p.1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨m, hm.trans (by linarith)⟩
    · simp only [← hd] at hm
      have h4 := abs_lt.1 (hIR hp)
      have h5 := abs_lt.1 hm
      have a1 : (m : ℝ) < 1 := by linarith
      have a2 : (-1 : ℝ) < m := by linarith
      have a1' : m < 1 := by exact_mod_cast a1
      have a2' : -1 < m := by exact_mod_cast a2
      obtain rfl : m = 0 := by omega
      rw [Int.cast_zero, sub_zero] at hm
      refine Or.inr ⟨0, ?_⟩
      rw [Int.cast_zero, sub_zero]
      linarith
  · rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith [hp.1])]
      linarith [hp.1]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonpos (by linarith [hp.2])]
      linarith [hp.2]

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- The meridian, the longitude and the middle curve by their parameters. -/
private theorem axis_exp {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (u : ℝ) :
    F.meridianSystem (Fin.last t) (Circle.exp (u * (2 * π))) = F.torus (0, u) ∧
      F.middleSystem hε hε' (Fin.last t) (Circle.exp (u * (2 * π))) =
        F.torus (u, middleHeight hε hε' u) ∧
      F.longitudeSystem ε (Fin.last t) (Circle.exp (u * (2 * π))) = F.torus (u, 0) := by
  have hu : u * (2 * π) / (2 * π) = u := mul_div_cancel_right₀ _ Real.two_pi_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [meridianSystem, Fin.snoc_last, graphCircle]
    rw [circleDescent_exp F.periodic_meridianChart]
    simp [meridianChart, hu]
  · simp only [middleSystem, Fin.snoc_last, graphCircle]
    rw [circleDescent_exp (F.periodic_longitudeChart fun w => ⟨-1, by
      have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
        (3 / 10) w 1
      push_cast at this ⊢
      linarith⟩)]
    simp only [longitudeChart, hu]
  · simp only [longitudeSystem, Fin.snoc_last, graphCircle]
    rw [circleDescent_exp F.periodic_longitude]
    simp [longitudeChart, hu]

/-- An integer between numbers that are less than one apart from zero is zero. -/
private theorem eq_zero_of_abs_lt {x y : ℝ} {n : ℤ} (hx : |x| < 1 / 2) (hy : |y| < 1 / 2)
    (h : x = y + n) : n = 0 := by
  rw [abs_lt] at hx hy
  have a1 : (n : ℝ) < 1 := by linarith
  have a2 : (-1 : ℝ) < n := by linarith
  have a1' : n < 1 := by exact_mod_cast a1
  have a2' : -1 < n := by exact_mod_cast a2
  omega

/-- **The triangle of the first map on the torus.**  Next to a crossing of a lower circle with the
meridian its crossing with the middle curve is joined to it through the first top. -/
theorem exists_meridianTriangle {k : Fin (t + 1)} {p : S} (hpk : p ∈ range (F.lower k))
    (hpm : p ∈ range (F.meridianSystem (Fin.last t))) :
    ∃ N ∈ 𝓝 p, ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ v ∈ N, v ∈ range (F.lower k) → v ∈ range (F.middleSystem hε hε' (Fin.last t)) →
        F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k (Fin.last t) p
          (F.torus (0, 3 / 10 * ε)) v := by
  obtain ⟨c, hc⟩ := hpm
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective c
  rw [show φ = φ / (2 * π) * (2 * π) by field_simp, (F.axis_exp one_pos le_rfl _).1] at hc
  subst hc
  set v' := φ / (2 * π)
  obtain ⟨θ', hθ'⟩ := hpk
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective θ'
  have hne : v' ≠ ⌊v'⌋ := F.ne_intCast_of_meridian (mem_iUnion.2 ⟨k, _, hθ'⟩) _
  set v₀ := Int.fract v' with hv₀
  have htor : F.torus (0, v') = F.torus (0, v₀) := by
    refine F.torus_eq_of_sub ⟨0, by simp⟩ ⟨⌊v'⌋, ?_⟩
    simp only [hv₀, Int.fract]
    ring
  rw [htor] at hθ' ⊢
  have hI : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨Int.fract_pos.2 hne, Int.fract_lt_one _⟩
  set G : ℝ × ℝ → S := fun x => F.torus (turn x) with hG
  have hturn : ∀ x, G x = F.torus (-x.2, x.1) := fun x => by simp [hG, turn_apply]
  have hcross : ∀ {x : ℝ × ℝ}, |x.2| < F.radius → turn x ∈ cross F.radius := fun hx => by
    rw [turn_apply]
    exact mem_cross.2 (Or.inl ⟨0, by simpa using hx⟩)
  have hder : ∀ {x : ℝ × ℝ}, |x.2| < F.radius → ∀ v, Isotopy.bandDeriv G x v =
      Isotopy.bandDeriv F.torus (turn x) (turn v) := fun {x} hx v => by
    have h := mfderiv_comp_apply x (g := F.torus) (f := fun y => turn y)
      ((F.torus_isLocalDiffeomorphAt _ (hcross hx)).mdifferentiableAt (by simp))
      turn.differentiableAt.mdifferentiableAt v
    rw [turn.hasFDerivAt.hasMFDerivAt.mfderiv] at h
    exact h
  have h0 : G (v₀, 0) = F.torus (0, v₀) := by simp [hturn]
  obtain ⟨N, hN, ε₀, hε₀, H⟩ := F.exists_axisTriangle (G := G)
    (fun x => ⟨turn x, rfl, fun δ hx => by
        rw [turn_apply]
        rcases mem_cross.1 hx with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact mem_cross.2 (Or.inr ⟨m, hm⟩)
        · exact mem_cross.2 (Or.inl ⟨-m, by rw [← abs_neg]; simpa [sub_eq_add_neg, add_comm] using hm⟩),
      fun δ hx m n => by
        rw [turn_apply]
        rcases hx n (-m) with h | h
        · exact Or.inr h
        · left
          rw [← abs_neg]
          simpa [sub_eq_add_neg, add_comm] using h⟩)
    (fun x m => by
      simp only [hturn]
      simpa using F.torus_periodic (-x.2, x.1) 0 m)
    (fun x hx => by
      have hT := F.torus_isLocalDiffeomorphAt _ (hcross hx)
      refine ⟨IsLocalDiffeomorphAt.comp (hf := turn.toDiffeomorph.isLocalDiffeomorph x)
        (g := F.torus) (hg := hT), ?_⟩
      rw [hder hx, hder hx, turn_apply ((1 : ℝ), (0 : ℝ)), turn_apply ((0 : ℝ), (1 : ℝ))]
      simp only [neg_zero]
      rw [Isotopy.signedArea_map]
      exact mul_pos (by norm_num) (F.torus_pos _ (hcross hx)))
    (fun x y hx hy he => by
      obtain ⟨⟨m, hm⟩, hn⟩ := F.torus_injective _ (hcross hx) _ (hcross hy) he
      simp only [turn_apply] at hm hn
      exact ⟨hn, -m, by push_cast; linarith⟩)
    (a := 0) le_rfl zero_le_one (fun _ _ _ => F.meridianSystem)
    (fun _ hε hε' => F.middleSystem hε hε')
    (fun ε hε hε' s => by
      simpa using runsAlong_of_param (G := G) (ℓ := fun u => (u, (0 : ℝ)))
        (v := ((1 : ℝ), (0 : ℝ))) (μ := 1) (u₀ := s)
        (fun u => by rw [(F.axis_exp hε hε' u).1, hturn]; simp) one_ne_zero
        (by simpa using (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0 : ℝ))))
    (fun ε hε hε' s => by
      have hd := differentiable_middleHeight hε hε'
      have hinv : ∀ w, middleHeight hε hε' (middleHeight hε hε' w) = w :=
        diagonalHeight_diagonalHeight _ _ hε hε' _
      have hone : deriv (middleHeight hε hε') (middleHeight hε hε' s) *
          deriv (middleHeight hε hε') s = 1 := by
        have h := ((hd (middleHeight hε hε' s)).hasDerivAt.comp s (hd s).hasDerivAt).deriv
        rwa [show middleHeight hε hε' ∘ middleHeight hε hε' = id from funext hinv, deriv_id,
          eq_comm] at h
      have := runsAlong_of_param (G := G) (c := F.middleSystem hε hε' (Fin.last t))
        (ℓ := fun u => (middleHeight hε hε' u, -u))
        (v := ((1 : ℝ), -deriv (middleHeight hε hε') s))
        (μ := deriv (middleHeight hε hε') (middleHeight hε hε' s))
        (u₀ := middleHeight hε hε' s)
        (fun u => by rw [(F.axis_exp hε hε' u).2.1, hturn]; simp)
        (deriv_middleHeight_ne_zero hε hε' _)
        (((hd _).hasDerivAt.prodMk (hasDerivAt_id' _).neg).congr_deriv (by simp [hone]))
      simpa [hinv] using this)
    (fun ε hε hε' hr x hx hd hm => by
      rw [meridianSystem, Fin.snoc_last, range_meridian] at hm
      obtain ⟨w, hw⟩ := hm
      rw [hturn] at hw
      obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _ (F.meridian_mem_cross w) _
        (by simpa [turn_apply] using hcross hx) hw
      simp only at hm
      have := eq_zero_of_abs_lt (hx.trans F.radius_lt) (show |(0 : ℝ)| < 1 / 2 by norm_num)
        (show x.2 = 0 + m by linarith)
      rw [this] at hm
      push_cast at hm
      linarith)
    (fun ε hε hε' hr x hx hd hm => by
      have hm' : G x ∈ circleSet (F.middleSystem hε hε') := mem_iUnion.2 ⟨_, hm⟩
      rw [hturn, (F.torus_mem_middleSystem_iff hε hε' hr
        (by simpa [turn_apply] using hcross hx)).2] at hm'
      obtain ⟨n, hn⟩ := hm'
      simp only at hn
      have := eq_zero_of_abs_lt (x := -x.2) (by rw [abs_neg]; exact hx.trans F.radius_lt)
        (hd.trans (by norm_num)) hn
      rw [this] at hn
      push_cast at hn
      linarith)
    (k := k) (θ₀ := θ₀) (v₀ := v₀) (by rw [h0]; exact hθ')
    (by
      rw [hder (by simpa using F.radius_pos), turn_apply, turn_apply]
      simp only [neg_zero]
      exact F.lower_transverse_meridian k θ₀ v₀ hθ')
    hI
  rw [h0] at hN
  refine ⟨N, hN, ε₀, hε₀, fun ε hε hε' hlt v hv hvk hvm => ?_⟩
  have := H ε hε hε' hlt (F.torus (0, v₀)) (mem_of_mem_nhds hN) v hv ⟨_, hθ'⟩
    (by
      rw [meridianSystem, Fin.snoc_last, range_meridian]
      exact ⟨v₀, rfl⟩) hvk hvm
  simpa [hturn] using this

/-- **The triangle of the second map on the torus.**  Next to a crossing of a lower circle with
the longitude its crossing with the middle curve is joined to it through the second top. -/
theorem exists_longitudeTriangle {k : Fin (t + 1)} {p : S} (hpk : p ∈ range (F.lower k))
    (hpl : p ∈ range (F.coreLongitude (Fin.last t))) :
    ∃ N ∈ 𝓝 p, ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ u ∈ N, ∀ v ∈ N, u ∈ range (F.lower k) → u ∈ range (F.middleSystem hε hε' (Fin.last t)) →
        v ∈ range (F.lower k) → v ∈ range (F.longitudeSystem ε (Fin.last t)) →
          F.HasLocalTriangle (F.middleSystem hε hε') (F.longitudeSystem ε) ε k (Fin.last t) u
            (F.torus (3 / 10 * ε, 0)) v := by
  rw [coreLongitude, Fin.snoc_last, range_longitude] at hpl
  obtain ⟨v', rfl⟩ := hpl
  obtain ⟨θ', hθ'⟩ := hpk
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective θ'
  have hne : v' ≠ ⌊v'⌋ := F.ne_intCast_of_longitude (mem_iUnion.2 ⟨k, _, hθ'⟩) _
  set v₀ := Int.fract v' with hv₀
  have htor : F.torus (v', 0) = F.torus (v₀, 0) := by
    refine F.torus_eq_of_sub ⟨⌊v'⌋, ?_⟩ ⟨0, by simp⟩
    simp only [hv₀, Int.fract]
    ring
  simp only [htor] at hθ' ⊢
  have hI : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨Int.fract_pos.2 hne, Int.fract_lt_one _⟩
  have hcross : ∀ {x : ℝ × ℝ}, |x.2| < F.radius → x ∈ cross F.radius := fun hx =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hx⟩)
  exact F.exists_axisTriangle (G := F.torus) (fun x => ⟨x, rfl, fun _ h => h, fun _ h => h⟩)
    (fun x m => by simpa using F.torus_periodic x m 0)
    (fun x hx => ⟨F.torus_isLocalDiffeomorphAt _ (hcross hx), F.torus_pos _ (hcross hx)⟩)
    (fun x y hx hy he => F.torus_injective _ (hcross hx) _ (hcross hy) he)
    (a := 1) zero_le_one le_rfl (fun _ hε hε' => F.middleSystem hε hε')
    (fun ε _ _ => F.longitudeSystem ε)
    (fun ε hε hε' s => by
      simpa using runsAlong_of_param (ℓ := fun u => (u, middleHeight hε hε' u))
        (v := ((1 : ℝ), deriv (middleHeight hε hε') s)) (μ := 1) (u₀ := s)
        (fun u => (F.axis_exp hε hε' u).2.1) one_ne_zero
        (by
          simpa using (hasDerivAt_id' s).prodMk
            (differentiable_middleHeight hε hε' s).hasDerivAt))
    (fun ε hε hε' s => by
      simpa using runsAlong_of_param (ℓ := fun u => (u, (0 : ℝ)))
        (v := ((1 : ℝ), (0 : ℝ))) (μ := 1) (u₀ := s)
        (fun u => (F.axis_exp hε hε' u).2.2) one_ne_zero
        (by simpa using (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0 : ℝ))))
    (fun ε hε hε' hr x hx hd hm => by
      have hm' : F.torus x ∈ circleSet (F.middleSystem hε hε') := mem_iUnion.2 ⟨_, hm⟩
      rw [(F.torus_mem_middleSystem_iff hε hε' hr (hcross hx)).1] at hm'
      obtain ⟨n, hn⟩ := hm'
      have := eq_zero_of_abs_lt (hx.trans F.radius_lt) (hd.trans (by norm_num)) hn
      rw [this] at hn
      push_cast at hn
      linarith)
    (fun ε hε hε' hr x hx hd hm => by
      rw [longitudeSystem, Fin.snoc_last, range_longitude] at hm
      obtain ⟨w, hw⟩ := hm
      obtain ⟨-, n, hn⟩ := F.torus_injective _ (F.longitude_mem_cross w) _ (hcross hx) hw
      simp only at hn
      have := eq_zero_of_abs_lt (show |(0 : ℝ)| < 1 / 2 by norm_num) (hx.trans F.radius_lt)
        (show (0 : ℝ) = x.2 + n by linarith)
      rw [this] at hn
      push_cast at hn
      linarith)
    (k := k) (θ₀ := θ₀) (v₀ := v₀) hθ' (F.lower_transverse_longitude k θ₀ v₀ hθ') hI

end TriangleFrame

end FloerAnalysis.Surgery

end
