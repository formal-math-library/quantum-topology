import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.CassonGordon.SliceExterior.CutFunction
import Canon.Lemmas.CassonGordon.SliceExterior.PolarRegluing
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The boundary of the root cover of the exterior of a disc

The boundary of the cover of the exterior of the disc by roots of a cut function consists of a
solid torus, which lies over the part of the disc inside the shell, and of a radial graph over
the part of the cover of the sphere where the cut function is not small.  Pushing outwards carries
the complement of the core of the solid torus onto the cover of the sphere off the knot.

## Main definitions and results

* `Knot.ConicalTube.CutFunction.boundaryTube`: the solid torus, as a tube about its core.
* `Knot.ConicalTube.CutFunction.exists_boundaryPush`: the pushing.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Knot.ConicalTube.CutFunction

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}
  (G : CutFunction E) {n : ℕ}

/-- The modulus of the fibre coordinate on the flat part of the boundary. -/
def levelRadius : ℝ := √(1 / 128)

theorem levelRadius_pos : 0 < levelRadius := Real.sqrt_pos.2 (by norm_num)

theorem levelRadius_lt : levelRadius < 1 / 4 := by
  rw [levelRadius, Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The cut-off is one half exactly on the level radius. -/
theorem smoothTransition_eq_half_iff {r : ℝ} (hr : 0 ≤ r) :
    Real.smoothTransition (64 * r ^ 2) = 1 / 2 ↔ r = levelRadius := by
  have e : 64 * levelRadius ^ 2 = 1 / 2 := by
    rw [levelRadius, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨fun h => ?_, fun h => by rw [h, e, Real.smoothTransition_half]⟩
  have h2 : 64 * r ^ 2 = 1 / 2 := Real.smoothTransition_eq_half_iff.1 h
  exact (pow_left_inj₀ hr levelRadius_pos.le two_ne_zero).1 (by linarith)

/-- A point of the boundary has cut function of modulus at least the level radius. -/
theorem levelRadius_le_norm {y : EuclideanSpace ℝ (Fin 4)} (hy : G.level y = 1 / 2) :
    levelRadius ≤ ‖G.toFun y‖ := by
  by_contra h
  have h1 : Real.smoothTransition (64 * ‖G.toFun y‖ ^ 2) < 1 / 2 := by
    refine lt_of_le_of_ne ((Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (not_le.1 h).le 2) (by norm_num))).trans_eq
      ((smoothTransition_eq_half_iff levelRadius_pos.le).2 rfl)) fun he => ?_
    exact (not_le.1 h).ne ((smoothTransition_eq_half_iff (norm_nonneg _)).1 he)
  rw [level] at hy
  have hd : E.depth y ≤ 1 := Real.smoothTransition.le_one _
  nlinarith [Real.smoothTransition.nonneg (64 * ‖G.toFun y‖ ^ 2)]

variable (E)

/-- The radius of the flat part of the boundary. -/
abbrev shellRadius : ℝ := 1 - E.δ / 2

theorem shellRadius_pos : 0 < shellRadius E := by
  simp only [shellRadius]; linarith [E.δ_lt_one]

theorem shellRadius_lt_one : shellRadius E < 1 := by
  simp only [shellRadius]; linarith [E.δ_pos]

/-- The norm of a point of the tube: the modulus of the first coordinate off the smaller disc. -/
theorem norm_toFun_le {z w : ℂ} (hw : ‖w‖ < 1) : ‖E.toFun (z, w)‖ ≤ max ‖z‖ (1 - E.δ) := by
  rcases le_or_gt (1 - E.δ) ‖z‖ with h | h
  · exact (E.norm_apply h hw).le.trans (le_max_left _ _)
  · exact (E.norm_le z w h.le hw).trans (le_max_right _ _)

/-- A point of the tube of norm at least the shell radius keeps the modulus. -/
theorem norm_eq_of_shellRadius_le {z w : ℂ} (hw : ‖w‖ < 1)
    (h : shellRadius E ≤ ‖E.toFun (z, w)‖) : ‖E.toFun (z, w)‖ = ‖z‖ := by
  refine E.norm_apply (le_of_not_gt fun hz => ?_) hw
  have := h.trans (E.norm_le z w hz.le hw)
  simp only [shellRadius] at this
  linarith [E.δ_pos]

variable {E}

theorem norm_levelRadius_mul (v : Circle) (k : ℕ) :
    ‖(levelRadius : ℂ) * (v : ℂ) ^ k‖ = levelRadius := by
  simp [Circle.norm_coe, abs_of_pos levelRadius_pos]

/-- The modulus of the root on the flat part of the boundary. -/
def rootRadius (n : ℕ) : ℝ := levelRadius ^ (n⁻¹ : ℝ)

theorem rootRadius_pos : 0 < rootRadius n := Real.rpow_pos_of_pos levelRadius_pos _

theorem rootRadius_pow (hn : n ≠ 0) : rootRadius n ^ n = levelRadius :=
  Real.rpow_inv_natCast_pow levelRadius_pos.le hn

theorem boundaryDisc_mem (hn : n ≠ 0) (q : closedBall (0 : ℂ) 1 × Circle) :
    (E.toFun (shellRadius E • (q.1 : ℂ), levelRadius * (q.2 : ℂ) ^ n),
      (rootRadius n : ℂ) * q.2) ∈ G.rootExteriorBoundary n := by
  have hlt : ‖(levelRadius : ℂ) * (q.2 : ℂ) ^ n‖ < 1 / 2 := by
    rw [norm_levelRadius_mul]; linarith [levelRadius_lt]
  refine ⟨?_, ?_⟩
  · rw [G.level_apply_tube hlt, norm_levelRadius_mul,
      (smoothTransition_eq_half_iff levelRadius_pos.le).2 rfl, E.depthProfile_of_le
        (norm_nonneg _), one_mul]
    rw [norm_smul, Real.norm_of_nonneg (shellRadius_pos E).le]
    exact mul_le_of_le_one_right (shellRadius_pos E).le (mem_closedBall_zero_iff.1 q.1.2)
  · rw [G.apply_tube _ _ hlt, mul_pow, ← Complex.ofReal_pow, rootRadius_pow hn]

theorem continuous_boundaryDisc_coord (n : ℕ) :
    Continuous fun q : closedBall (0 : ℂ) 1 × Circle =>
      (E.toFun (shellRadius E • (q.1 : ℂ), levelRadius * (q.2 : ℂ) ^ n),
        (rootRadius n : ℂ) * q.2) := by
  refine Continuous.prodMk ?_ (by fun_prop)
  exact E.contDiffOn.continuousOn.comp_continuous (by fun_prop) fun q => ⟨mem_univ _,
    mem_ball_zero_iff.2 (by rw [norm_levelRadius_mul]; linarith [levelRadius_lt])⟩

/-- The flat part of the boundary. -/
def boundaryDisc (hn : n ≠ 0) : C(closedBall (0 : ℂ) 1 × Circle, ↥(G.rootExteriorBoundary n)) :=
  ⟨fun q => ⟨_, G.boundaryDisc_mem hn q⟩, (continuous_boundaryDisc_coord n).subtype_mk _⟩

theorem boundaryDisc_injective (hn : n ≠ 0) : Injective (G.boundaryDisc hn) := by
  rintro ⟨z, v⟩ ⟨z', v'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
  have hv : v = v' := Circle.coe_injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (rootRadius_pos (n := n)).ne') h2)
  subst hv
  have hmem : ∀ x : ℂ, (x, (levelRadius : ℂ) * (v : ℂ) ^ n) ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) 1 :=
    fun x => ⟨mem_univ _, mem_ball_zero_iff.2 (by
      rw [norm_levelRadius_mul]; linarith [levelRadius_lt])⟩
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ (shellRadius_pos E).ne'
    (Prod.ext_iff.1 (E.injOn (hmem _) (hmem _) h1)).1)) rfl

theorem isClosedEmbedding_boundaryDisc (hn : n ≠ 0) : IsClosedEmbedding (G.boundaryDisc hn) :=
  (G.boundaryDisc hn).continuous.isClosedEmbedding (G.boundaryDisc_injective hn)

/-- The points of the flat part of full norm are on its rim. -/
theorem norm_eq_one_of_shellRadius_le (hn : n ≠ 0) {q : closedBall (0 : ℂ) 1 × Circle}
    (h : shellRadius E ≤ ‖(G.boundaryDisc hn q).1.1‖) : ‖(q.1 : ℂ)‖ = 1 := by
  have h1 := h.trans_eq (norm_eq_of_shellRadius_le E
    (by rw [norm_levelRadius_mul]; linarith [levelRadius_lt]) h)
  rw [norm_smul, Real.norm_of_nonneg (shellRadius_pos E).le] at h1
  nlinarith [mem_closedBall_zero_iff.1 q.1.2, shellRadius_pos E]

/-- Every boundary point within the shell radius is on the flat part. -/
theorem exists_boundaryDisc_eq (hn : n ≠ 0) {x : ↥(G.rootExteriorBoundary n)}
    (hx : ‖x.1.1‖ ≤ shellRadius E) : ∃ q, G.boundaryDisc hn q = x := by
  obtain ⟨⟨y, ξ⟩, hlev, hpow⟩ := x
  dsimp only at hlev hpow hx
  have hd : E.depth y = 1 := E.depthProfile_of_le (norm_nonneg y) hx
  have hG : ‖G.toFun y‖ = levelRadius := by
    rw [level, hd, one_mul] at hlev
    exact (smoothTransition_eq_half_iff (norm_nonneg _)).1 hlev
  obtain ⟨z, w, hw, rfl⟩ := G.mem_tube y (hG ▸ levelRadius_lt)
  rw [G.apply_tube z w (by linarith)] at hG hpow
  have hz : ‖z‖ ≤ shellRadius E := by
    rcases le_or_gt (1 - E.δ) ‖z‖ with h | h
    · rwa [E.norm_apply h (by linarith)] at hx
    · simp only [shellRadius]; linarith [E.δ_pos]
  have hξ : ‖ξ‖ = rootRadius n := by
    refine (pow_left_inj₀ (norm_nonneg _) rootRadius_pos.le hn).1 ?_
    rw [← norm_pow, hpow, hG, rootRadius_pow hn]
  have hv : (rootRadius n : ℂ) * Complex.circleArg ξ = ξ := by
    rw [← hξ]; exact Complex.norm_mul_circleArg ξ
  refine ⟨(⟨(shellRadius E)⁻¹ • z, mem_closedBall_zero_iff.2 ?_⟩, Complex.circleArg ξ),
    Subtype.ext (Prod.ext ?_ hv)⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (shellRadius_pos E).le,
      inv_mul_le_iff₀ (shellRadius_pos E), mul_one]
    exact hz
  · change E.toFun (shellRadius E • (shellRadius E)⁻¹ • z,
      (levelRadius : ℂ) * (Complex.circleArg ξ : ℂ) ^ n) = _
    refine congrArg₂ (fun a b => E.toFun (a, b)) (smul_inv_smul₀ (shellRadius_pos E).ne' z) ?_
    rw [← rootRadius_pow hn, Complex.ofReal_pow, ← mul_pow, hv, hpow]

/-- The radial coordinate of the tube about the core. -/
def squeeze (s : ℝ) : ℝ := s * (√(1 + s ^ 2))⁻¹

theorem continuous_squeeze : Continuous squeeze :=
  continuous_id.mul ((by fun_prop : Continuous fun s : ℝ => √(1 + s ^ 2)).inv₀
    fun s => (Real.sqrt_pos.2 (by positivity)).ne')

theorem squeeze_mem (s : I) : squeeze s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg s.2.1 (by positivity), ?_⟩
  rw [squeeze, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 (by positivity))]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The solid torus inside the shell, as a tube about its core. -/
def boundaryTube (hn : n ≠ 0) : C(ℂ × Circle, ↥(G.rootExteriorBoundary n)) :=
  (G.boundaryDisc hn).comp ⟨fun q =>
    (⟨OpenPartialHomeomorph.univUnitBall q.1, ball_subset_closedBall
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ q.1))⟩, q.2),
    ((OpenPartialHomeomorph.univUnitBall.continuousOn.comp_continuous continuous_fst
      fun _ => mem_univ _).subtype_mk _).prodMk continuous_snd⟩

theorem isOpenEmbedding_boundaryTube (hn : n ≠ 0) : IsOpenEmbedding (G.boundaryTube hn) := by
  set j : ℂ × Circle → closedBall (0 : ℂ) 1 × Circle := fun q =>
    (⟨OpenPartialHomeomorph.univUnitBall q.1, ball_subset_closedBall
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ q.1))⟩, q.2)
  have hj : IsEmbedding j := by
    exact IsEmbedding.prodMap ((IsEmbedding.inclusion (ball_subset_closedBall (x := (0 : ℂ))
      (ε := 1))).comp (Homeomorph.unitBall (E := ℂ)).isEmbedding) IsEmbedding.id
  refine ⟨(G.isClosedEmbedding_boundaryDisc hn).isEmbedding.comp hj, ?_⟩
  have e : range (G.boundaryTube hn) = {x | ‖x.1.1‖ < shellRadius E} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      change ‖_‖ < shellRadius E
      refine lt_of_not_ge fun h => ?_
      have h1 := G.norm_eq_one_of_shellRadius_le hn (q := j q) h
      have h2 := mem_ball_zero_iff.1
        (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ q.1))
      exact h2.ne h1
    · intro hx
      obtain ⟨⟨⟨z, hz⟩, v⟩, rfl⟩ := G.exists_boundaryDisc_eq hn hx.le
      have hz1 : ‖z‖ < 1 := by
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => ?_
        refine (show ‖_‖ < shellRadius E from hx).ne ?_
        have hw : ‖(levelRadius : ℂ) * (v : ℂ) ^ n‖ < 1 := by
          rw [norm_levelRadius_mul]; linarith [levelRadius_lt]
        have h3 : ‖shellRadius E • z‖ = shellRadius E := by
          rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (shellRadius_pos E).le]
        exact (E.norm_apply (by rw [h3]; simp only [shellRadius]; linarith [E.δ_pos]) hw).trans h3
      refine ⟨(OpenPartialHomeomorph.univUnitBall.symm z, v), ?_⟩
      refine congrArg (G.boundaryDisc hn) (Prod.ext (Subtype.ext ?_) rfl)
      exact OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hz1)
  rw [e]
  exact isOpen_lt (by fun_prop) continuous_const

/-- The core is the centre of the flat part. -/
theorem mem_tubeCore_iff (hn : n ≠ 0) (q : closedBall (0 : ℂ) 1 × Circle) :
    G.boundaryDisc hn q ∈ CassonGordon.tubeCore (G.boundaryTube hn) ↔ (q.1 : ℂ) = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    rw [← G.boundaryDisc_injective hn hv]
    exact OpenPartialHomeomorph.univUnitBall_apply_zero
  · intro h
    refine ⟨q.2, congrArg (G.boundaryDisc hn) (Prod.ext (Subtype.ext ?_) rfl)⟩
    simp [h]

/-- A positive multiple in the shell or beyond does not change the cut function. -/
theorem toFun_smul {y : EuclideanSpace ℝ (Fin 4)} {c : ℝ} (hc : 0 < c)
    (hy : shellRadius E ≤ ‖y‖) (hcy : shellRadius E ≤ c * ‖y‖) :
    G.toFun (c • y) = G.toFun y := by
  have hn' : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
  rw [← G.radial y hy, ← G.radial (c • y) (by rw [hn']; exact hcy), hn', smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

end Knot.ConicalTube.CutFunction
