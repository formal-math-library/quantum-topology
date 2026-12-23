/-
A normal frame along an immersed disc in four-space.
-/
import Canon.Lemmas.Analysis.NormalPairExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Normal frames along immersed discs

Let `f : ℂ → ℝ⁴` be smooth with injective differential at every point of the closed unit disc. Two
vectors normal at the centre are carried along the radii in finitely many orthogonal projections,
and give a smooth field of planes transverse to the image of the differential on the disc.

## Main results

* `PairPerp.exists_transport`: carrying a normal pair along the radii.
* `PairPerp.exists_normalFrame_closedBall`: the normal frame of an immersed disc.
-/

open Set Metric
open scoped RealInnerProductSpace ContDiff

namespace PairPerp

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two vectors with positive Gram determinant are independent. -/
theorem indep_of_gram_pos {x y : E} (h : 0 < gram x y) : Indep x y := by
  intro a b hab
  have h1 : a * ⟪x, x⟫ + b * ⟪x, y⟫ = 0 := by
    have := congrArg (fun v => ⟪x, v⟫) hab
    simpa [inner_add_right, real_inner_smul_right] using this
  have h2 : a * ⟪x, y⟫ + b * ⟪y, y⟫ = 0 := by
    have := congrArg (fun v => ⟪y, v⟫) hab
    simpa [inner_add_right, real_inner_smul_right, real_inner_comm x y] using this
  have ha : a * gram x y = 0 := by
    rw [gram]; linear_combination ⟪y, y⟫ * h1 - ⟪x, y⟫ * h2
  have hb : b * gram x y = 0 := by
    rw [gram]; linear_combination ⟪x, x⟫ * h2 - ⟪x, y⟫ * h1
  exact ⟨(mul_eq_zero.1 ha).resolve_right h.ne', (mul_eq_zero.1 hb).resolve_right h.ne'⟩

variable {W : Type*} [MetricSpace W] [FiniteDimensional ℝ E]

/-- Near one another the projection onto a new orthogonal complement is injective on the old
one, uniformly on a compact set. -/
theorem exists_uniform_step {x y : W → E} (hx : Continuous x) (hy : Continuous y)
    (hind : ∀ p, Indep (x p) (y p)) {K : Set W} (hK : IsCompact K) :
    ∃ δ > 0, ∀ w ∈ K, ∀ w' ∈ K, dist w w' < δ → ∀ v,
      ⟪x w, v⟫ = 0 → ⟪y w, v⟫ = 0 → proj (x w') (y w') v = 0 → v = 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hf : Continuous fun q : E × W => proj (x q.2) (y q.2) q.1 :=
    continuous_proj (hx.comp continuous_snd) (hy.comp continuous_snd) continuous_fst
      fun _ => hind _
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_closedBall (0 : E) 1).prod hK).uniformContinuousOn_of_continuous hf.continuousOn)
    1 one_pos
  refine ⟨δ, hδ, fun w hw w' hw' hd v hv₁ hv₂ hv₀ => ?_⟩
  by_contra hne
  have he : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hne
  have h1 : proj (x w) (y w) (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v :=
    proj_eq_self (by simp [real_inner_smul_right, hv₁]) (by simp [real_inner_smul_right, hv₂])
  have h2 : proj (x w') (y w') (‖v‖⁻¹ • v) = 0 := by
    have := proj_combination (x w') (y w') v v ‖v‖⁻¹ 0
    simpa [hv₀] using this
  have h3 := hunif (‖v‖⁻¹ • v, w) ⟨by simp [he], hw⟩ (‖v‖⁻¹ • v, w') ⟨by simp [he], hw'⟩
    (by simpa [Prod.dist_eq] using max_lt hδ hd)
  simp only [h1, h2, dist_zero_right, he] at h3
  exact lt_irrefl _ h3

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- A pair orthogonal to two fields at the origin is carried along the segments `[0, r z]` to a
pair orthogonal to them at `r z`. -/
theorem exists_transport {x y : V → E} {n : WithTop ℕ∞} (hx : ContDiff ℝ n x)
    (hy : ContDiff ℝ n y) (hind : ∀ p, Indep (x p) (y p)) {r : F → V} (hr : ContDiff ℝ n r)
    {R : ℝ} (hR : ∀ z, ‖r z‖ ≤ R) {a₀ b₀ : E} (hab : Indep a₀ b₀)
    (hax : ⟪x 0, a₀⟫ = 0) (hay : ⟪y 0, a₀⟫ = 0) (hbx : ⟪x 0, b₀⟫ = 0) (hby : ⟪y 0, b₀⟫ = 0) :
    ∃ a b : F → E, ContDiff ℝ n a ∧ ContDiff ℝ n b ∧ ∀ z,
      Indep (a z) (b z) ∧ ⟪x (r z), a z⟫ = 0 ∧ ⟪y (r z), a z⟫ = 0 ∧
        ⟪x (r z), b z⟫ = 0 ∧ ⟪y (r z), b z⟫ = 0 := by
  obtain ⟨δ, hδ, hstep⟩ := exists_uniform_step hx.continuous hy.continuous hind
    (isCompact_closedBall (0 : V) R)
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have hR0 : R < 0 := by
      rw [Nat.cast_zero, div_lt_iff₀ hδ, zero_mul] at hN
      exact hN
    exact ⟨fun _ => a₀, fun _ => b₀, contDiff_const, contDiff_const,
      fun z => absurd (hR z) (not_le.2 (hR0.trans_le (norm_nonneg _)))⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  let p : ℕ → F → V := fun k z => ((k : ℝ) / N) • r z
  have hp : ∀ k, ContDiff ℝ n (p k) := fun k => hr.const_smul _
  have hmem : ∀ k ≤ N, ∀ z, p k z ∈ closedBall (0 : V) R := fun k hk z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one hNp).2 (Nat.cast_le.2 hk))).trans (hR z)
  have key : ∀ k ≤ N, ∃ a b : F → E, ContDiff ℝ n a ∧ ContDiff ℝ n b ∧ ∀ z,
      Indep (a z) (b z) ∧ ⟪x (p k z), a z⟫ = 0 ∧ ⟪y (p k z), a z⟫ = 0 ∧
        ⟪x (p k z), b z⟫ = 0 ∧ ⟪y (p k z), b z⟫ = 0 := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨fun _ => a₀, fun _ => b₀, contDiff_const, contDiff_const,
        fun z => by simp [p, hab, hax, hay, hbx, hby]⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b, ha, hb, h⟩ := ih (Nat.le_of_succ_le hk)
      have hx' := hx.comp (hp (k + 1))
      have hy' := hy.comp (hp (k + 1))
      refine ⟨fun z => proj (x (p (k + 1) z)) (y (p (k + 1) z)) (a z),
        fun z => proj (x (p (k + 1) z)) (y (p (k + 1) z)) (b z),
        contDiff_proj hx' hy' ha fun _ => hind _, contDiff_proj hx' hy' hb fun _ => hind _,
        fun z => ⟨?_, inner_left_proj (hind _) _, inner_right_proj (hind _) _,
          inner_left_proj (hind _) _, inner_right_proj (hind _) _⟩⟩
      obtain ⟨hi, h1, h2, h3, h4⟩ := h z
      intro α β hαβ
      refine hi α β (hstep _ (hmem k (Nat.le_of_succ_le hk) z) _ (hmem (k + 1) hk z) ?_
        (α • a z + β • b z) ?_ ?_ ?_)
      · simp only [p, dist_eq_norm, ← sub_smul, norm_smul, Nat.cast_succ, ← sub_div,
          sub_add_cancel_left, norm_div, norm_neg, norm_one, Real.norm_natCast]
        calc 1 / (N : ℝ) * ‖r z‖ ≤ 1 / N * R := by gcongr; exact hR z
          _ < δ := by
            rw [one_div, inv_mul_lt_iff₀ hNp]
            exact (div_lt_iff₀ hδ).1 hN
      · simp [inner_add_right, real_inner_smul_right, h1, h3]
      · simp [inner_add_right, real_inner_smul_right, h2, h4]
      · rw [proj_combination]; exact hαβ
  simpa [p, div_self hNp.ne'] using key N le_rfl

end General

/-- A real linear map on the plane is determined by its values at `1` and `I`. -/
theorem apply_eq_re_smul_add_im_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (p : ℂ) : L p = p.re • L 1 + p.im • L Complex.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp [Complex.real_smul, Complex.re_add_im]

/-- Two vectors of four-space have an independent pair orthogonal to both. -/
theorem exists_indep_orthogonal (x y : EuclideanSpace ℝ (Fin 4)) :
    ∃ a b : EuclideanSpace ℝ (Fin 4), Indep a b ∧
      ⟪x, a⟫ = 0 ∧ ⟪y, a⟫ = 0 ∧ ⟪x, b⟫ = 0 ∧ ⟪y, b⟫ = 0 := by
  classical
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
    Submodule.span ℝ (({x, y} : Finset (EuclideanSpace ℝ (Fin 4))) : Set _)
  have hK : 2 ≤ Module.finrank ℝ Kᗮ := by
    have h1 := K.finrank_add_finrank_orthogonal
    have h2 : Module.finrank ℝ K ≤ 2 :=
      (finrank_span_finset_le_card _).trans Finset.card_le_two
    rw [finrank_euclideanSpace_fin] at h1
    omega
  let e := stdOrthonormalBasis ℝ Kᗮ
  let i₀ : Fin (Module.finrank ℝ Kᗮ) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ Kᗮ) := ⟨1, by omega⟩
  have hx : x ∈ K := Submodule.subset_span (by simp)
  have hy : y ∈ K := Submodule.subset_span (by simp)
  refine ⟨e i₀, e i₁, fun a b h => ?_, Submodule.inner_right_of_mem_orthogonal hx (e i₀).2,
    Submodule.inner_right_of_mem_orthogonal hy (e i₀).2,
    Submodule.inner_right_of_mem_orthogonal hx (e i₁).2,
    Submodule.inner_right_of_mem_orthogonal hy (e i₁).2⟩
  have h' : a • e i₀ + b • e i₁ = 0 := Subtype.ext (by simpa using h)
  have hne : (i₀ : Fin (Module.finrank ℝ Kᗮ)) ≠ i₁ := by simp [i₀, i₁]
  exact ⟨by simpa [e.repr_self, hne] using congrArg (fun v => e.repr v i₀) h',
    by simpa [e.repr_self, hne.symm] using congrArg (fun v => e.repr v i₁) h'⟩

/-- Two fields transverse to one another complete one another. -/
theorem injective_add_of_indep {L M : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hL : Indep (L 1) (L Complex.I)) (hM : Indep (M 1) (M Complex.I))
    (h₁ : ⟪L 1, M 1⟫ = 0) (h₂ : ⟪L Complex.I, M 1⟫ = 0) (h₃ : ⟪L 1, M Complex.I⟫ = 0)
    (h₄ : ⟪L Complex.I, M Complex.I⟫ = 0) :
    Function.Injective fun p : ℂ × ℂ => L p.1 + M p.2 := by
  intro p q hpq
  have h : L (p.1 - q.1) + M (p.2 - q.2) = 0 := by
    rw [map_sub, map_sub, sub_add_sub_comm]
    exact sub_eq_zero.2 hpq
  have hz : M (p.2 - q.2) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    have := congrArg (fun v => ⟪v, M (p.2 - q.2)⟫) h
    rw [inner_add_left, inner_zero_left, apply_eq_re_smul_add_im_smul L (p.1 - q.1),
      apply_eq_re_smul_add_im_smul M (p.2 - q.2)] at this
    rw [apply_eq_re_smul_add_im_smul M (p.2 - q.2)]
    simpa [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h₁, h₂, h₃, h₄] using this
  rw [hz, add_zero] at h
  rw [apply_eq_re_smul_add_im_smul] at h hz
  obtain ⟨e1, e2⟩ := hL _ _ h
  obtain ⟨e3, e4⟩ := hM _ _ hz
  simp only [Complex.sub_re, Complex.sub_im, sub_eq_zero] at e1 e2 e3 e4
  exact Prod.ext (Complex.ext e1 e2) (Complex.ext e3 e4)

/-- **Normal frame of an immersed disc.** A smooth map of the plane into four-space whose
differential is injective on the closed unit disc has a smooth field of linear maps completing
the differential to an injective map at every point of the disc. -/
theorem exists_normalFrame_closedBall {f : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiff ℝ ∞ f)
    (hinj : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) :
    ∃ ν : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ ν ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        Function.Injective fun p : ℂ × ℂ => fderiv ℝ f z p.1 + ν z p.2 := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  let X : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => fderiv ℝ f z 1
  let Y : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => fderiv ℝ f z Complex.I
  have hX : ContDiff ℝ ∞ X := hdf.clm_apply contDiff_const
  have hY : ContDiff ℝ ∞ Y := hdf.clm_apply contDiff_const
  have hdisc : ∀ z ∈ closedBall (0 : ℂ) 1, Indep (X z) (Y z) := fun z hz a b hab => by
    have h := hinj z hz (a₁ := ⟨a, b⟩) (a₂ := 0) <| by
      rw [map_zero, apply_eq_re_smul_add_im_smul]
      exact hab
    exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have hU : IsOpen {z | 0 < gram (X z) (Y z)} :=
    isOpen_lt continuous_const
      (((hX.continuous.inner hX.continuous).mul (hY.continuous.inner hY.continuous)).sub
        ((hX.continuous.inner hY.continuous).pow 2))
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU
    fun z hz => gram_pos (hdisc z hz)
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  let φ : ContDiffBump (0 : ℂ) := ⟨1, δ + 1, one_pos, by linarith⟩
  let r : ℂ → ℂ := fun z => φ z • z
  have hr : ContDiff ℝ ∞ r := φ.contDiff.smul contDiff_id
  have hR : ∀ z, ‖r z‖ ≤ δ + 1 := fun z => by
    simp only [r, norm_smul, Real.norm_of_nonneg φ.nonneg]
    rcases le_total (δ + 1) ‖z‖ with h | h
    · rw [φ.zero_of_le_dist (x := z) (by simpa [φ] using h), zero_mul]
      positivity
    · exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans h
  have hone : ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    simp [r, φ.one_of_mem_closedBall hz]
  have hind : ∀ z, Indep (X (r z)) (Y (r z)) := fun z =>
    indep_of_gram_pos (hsub (mem_closedBall_zero_iff.2 (hR z)))
  have h0 : r 0 = 0 := by simp [r]
  obtain ⟨a₀, b₀, hab, hax, hay, hbx, hby⟩ := exists_indep_orthogonal (X 0) (Y 0)
  obtain ⟨a, b, ha, hb, h⟩ := exists_transport (hX.comp hr) (hY.comp hr) hind hr hR hab
    (by simpa [h0] using hax) (by simpa [h0] using hay) (by simpa [h0] using hbx)
    (by simpa [h0] using hby)
  refine ⟨fun z => Complex.reCLM.smulRight (a z) + Complex.imCLM.smulRight (b z),
    (contDiff_const.smulRight ha).add (contDiff_const.smulRight hb), fun z hz => ?_⟩
  obtain ⟨hi, h1, h2, h3, h4⟩ := h z
  simp only [Function.comp_apply, hone z hz] at h1 h2 h3 h4
  apply injective_add_of_indep (hdisc z hz) <;> simp_all [X, Y]

end PairPerp
