/-
Tests for the core circles of solid tori with their inherited framing.
-/
import Canon.Clasper.FramedSurgery
import Canon.Export.TQFT.FramedCores
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Skein.FramedLink
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tests for the framed cores

* The middle line of a band is the core, traversed once.
* A line of fixed height is a parallel of the solid torus, on the side of the sign of the height,
  off the cores and inside the open solid torus.
* For framed solid tori in a manifold without boundary the bands parametrise a framed link.
* In the standard solid torus the band is not twisted and does not close before a full turn.
-/

noncomputable section

namespace Export

open scoped Manifold ContDiff
open Set

variable {M ι : Type*}

/-- The half-width of the band at the height `t` is smaller than `1 / 2`. -/
theorem abs_framedCores_width_lt (t : ℝ) : |t / (2 * Real.sqrt (1 + t ^ 2))| < 1 / 2 := by
  have hs : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg t), sq_abs]
    linarith
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.sqrt (1 + t ^ 2)),
    div_lt_iff₀ (by linarith)]
  linarith

/-- The middle line of a band is the core of its solid torus. -/
theorem framedCores_middle (κ : ι → ℝ × ℂ → M) (i : ι) :
    range (fun s => framedCores κ i (s, 0)) = range fun θ : ℝ => κ i (θ, 0) := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨2 * Real.pi * s, by simp [framedCores]⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨θ / (2 * Real.pi), by
      simp [framedCores, mul_div_cancel₀ θ (by positivity : (2 * Real.pi) ≠ 0)]⟩

/-- The lines of fixed height are parallels of the solid torus, at real points of the meridian
disc on the side of the sign of the height, at distance less than `1 / 2` from the core. -/
theorem framedCores_parallel (κ : ι → ℝ × ℂ → M) (i : ι) (t : ℝ) :
    ∃ r : ℝ, |r| < 1 / 2 ∧ (0 < t → 0 < r) ∧ (t < 0 → r < 0) ∧
      ∀ s, framedCores κ i (s, t) = κ i (2 * Real.pi * s, (r : ℂ)) := by
  have hpos : 0 < 2 * Real.sqrt (1 + t ^ 2) :=
    mul_pos two_pos (Real.sqrt_pos.2 (by positivity))
  exact ⟨_, abs_framedCores_width_lt t, fun ht => div_pos ht hpos,
    fun ht => div_neg_of_neg_of_pos ht hpos, fun s => rfl⟩

/-- The bands lie in the open solid tori. -/
theorem framedCores_mem_openTube (κ : ι → ℝ × ℂ → M) (i : ι) (v : ℝ × ℝ) :
    framedCores κ i v ∈ κ i '' (univ ×ˢ Metric.ball 0 1) := by
  obtain ⟨r, hr, -, -, h⟩ := framedCores_parallel κ i v.2
  refine ⟨_, ⟨mem_univ _, ?_⟩, (h v.1).symm⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- Off the middle line a band does not meet the cores of framed solid tori. -/
theorem framedCores_notMem_tubeCores {κ : ι → ℝ × ℂ → M} (h : Clasper.IsFramedTubes o κ) (i : ι)
    (s : ℝ) {t : ℝ} (ht : t ≠ 0) : framedCores κ i (s, t) ∉ Clasper.GraphClasper.tubeCores κ := by
  obtain ⟨r, hr, hp, hn, he⟩ := framedCores_parallel κ i t
  rw [he]
  refine h.notMem_tubeCores i _ (Complex.ofReal_ne_zero.2 ?_) ?_
  · rcases lt_or_gt_of_ne ht with ht | ht
    exacts [(hn ht).ne, (hp ht).ne']
  · rw [Complex.norm_real, Real.norm_eq_abs]
    linarith

/-- The bands of framed solid tori in a manifold without boundary form a family of bands, so
their union is a framed link. -/
theorem isBandFamily_framedCores [BoundarylessManifold I M] {n : ℕ}
    {κ : Fin n → ℝ × ℂ → M} (h : Clasper.IsFramedTubes o κ) :
    Skein.IsBandFamily I (framedCores κ) := by
  set g : ℝ → ℝ := fun t => t / (2 * Real.sqrt (1 + t ^ 2)) with hg
  have hgd : ∀ t, HasDerivAt g (1 / (2 * Real.sqrt (1 + t ^ 2) ^ 3)) t := by
    intro t
    have hp : 0 < 1 + t ^ 2 := by positivity
    have hs := Real.sqrt_pos.2 hp
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (1 + t ^ 2))
        (2 * ((2 * t) / (2 * Real.sqrt (1 + t ^ 2)))) t := by
      have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      exact (h2.sqrt hp.ne').const_mul 2
    refine (HasDerivAt.fun_div (hasDerivAt_id t) h1 (by positivity)).congr_deriv ?_
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
    simp only [id]
    field_simp
    linear_combination hsq
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_id.div ((contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'))) fun t => ?_
    exact (mul_pos two_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + t ^ 2))).ne'
  set P : ℝ × ℝ → ℝ × ℂ := fun v => (2 * Real.pi * v.1, ((g v.2 : ℝ) : ℂ)) with hP
  have hmem : ∀ v, P v ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := fun v =>
    ⟨mem_univ _, by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_framedCores_width_lt v.2]⟩
  have hmem' : ∀ v, P v ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 := fun v =>
    ⟨mem_univ _, Metric.ball_subset_closedBall (hmem v).2⟩
  have hPs : ContDiff ℝ ∞ P :=
    (contDiff_const.mul contDiff_fst).prodMk
      (Complex.ofRealCLM.contDiff.comp (hgs.comp contDiff_snd))
  refine ⟨fun i => (h.2.1 i).comp_contMDiff hPs.contMDiff hmem', fun i s t => ?_,
    fun i s t _ => ?_, fun i j s t s' t' _ _ e => ?_,
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  · show κ i (2 * Real.pi * (s + 1), _) = κ i (2 * Real.pi * s, _)
    rw [mul_add, mul_one]
    exact h.periodic i _ (mem_closedBall_zero_iff.1 (hmem' (s, t)).2)
  · obtain ⟨A, hA, -⟩ := h.2.2.1 i _ (hmem (s, t))
    have hn : (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 ∈ nhds (P (s, t)) :=
      Filter.mem_of_superset ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds (hmem (s, t)))
        (prod_mono_right Metric.ball_subset_closedBall)
    have hk : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (κ i) (P (s, t)) :=
      ((h.2.1 i).contMDiffAt hn).mdifferentiableAt (by simp)
    have hd : HasFDerivAt P (((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Complex.ofRealCLM.comp ((1 / (2 * Real.sqrt (1 + t ^ 2) ^ 3)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, t) :=
      (hasFDerivAt_fst.const_mul (2 * Real.pi)).prodMk
        (Complex.ofRealCLM.hasFDerivAt.comp (s, t)
          (HasDerivAt.comp_hasFDerivAt (h₂ := g) (s, t) (hgd t) hasFDerivAt_snd))
    have hc := hk.hasMFDerivAt.comp ((s, t) : ℝ × ℝ) hd.hasMFDerivAt
    show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (κ i ∘ P) (s, t))
    erw [hc.mfderiv]
    intro x y hxy
    have hxy' := A.injective ((hA _).trans (Eq.trans hxy (hA _).symm))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy'
    refine Prod.ext ?_ ?_
    · exact mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h1
    · exact mul_left_cancel₀ (by positivity : (1 / (2 * Real.sqrt (1 + t ^ 2) ^ 3)) ≠ 0)
        (Complex.ofReal_injective h2)
  · obtain ⟨rfl, hw, he⟩ := (h.2.2.2 i j _ (hmem' (s, t)) _ (hmem' (s', t'))).1 e
    have hmono : StrictMono g := strictMono_of_deriv_pos fun x => by
      rw [(hgd x).deriv]
      positivity
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he.symm
    refine ⟨rfl, hmono.injective (Complex.ofReal_injective hw), k, ?_⟩
    have h2 : (2 * Real.pi * s' : ℝ) = 2 * Real.pi * s + k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa using this
    apply mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)
    linarith

/-- In the standard solid torus the band makes no twist, and its half turn is the opposite point
of the circle. -/
theorem framedCores_standard (t : ℝ) :
    (framedCores (fun (_ : Fin 1) (q : ℝ × ℂ) => ((Circle.exp q.1 : ℂ), q.2)) 0 (1 / 2, t)).2 =
        (framedCores (fun (_ : Fin 1) (q : ℝ × ℂ) => ((Circle.exp q.1 : ℂ), q.2)) 0 (0, t)).2 ∧
      (framedCores (fun (_ : Fin 1) (q : ℝ × ℂ) => ((Circle.exp q.1 : ℂ), q.2)) 0 (1 / 2, t)).1 =
        -1 := by
  refine ⟨rfl, ?_⟩
  show (Circle.exp (2 * Real.pi * (1 / 2)) : ℂ) = -1
  rw [Circle.coe_exp, show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]

/-- The band which makes a full twist around the core is not the framed core. -/
theorem framedCores_ne_twisted :
    framedCores (fun (_ : Fin 1) (q : ℝ × ℂ) => ((Circle.exp q.1 : ℂ), q.2)) 0 ≠
      fun v : ℝ × ℝ => ((Circle.exp (2 * Real.pi * v.1) : ℂ),
        Complex.exp ((2 * Real.pi * v.1 : ℝ) * Complex.I) *
          ((v.2 / (2 * Real.sqrt (1 + v.2 ^ 2)) : ℝ) : ℂ)) := by
  intro e
  have h := congrArg Prod.snd (congrFun e (1 / 2, 1))
  simp only [framedCores] at h
  have hp : Complex.exp ((2 * Real.pi * (1 / 2) : ℝ) * Complex.I) = -1 := by
    rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
  rw [hp, neg_one_mul] at h
  have h' := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re] at h'
  have : (0 : ℝ) < 1 / (2 * Real.sqrt (1 + 1 ^ 2)) := by positivity
  linarith

end Export

end
