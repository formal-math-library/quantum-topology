/-
The cobordism of the saddle from a thin circle to two parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.BandMovie
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ThinCurve
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ThinSaddle
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars

/-!
# The saddle at a thin circle as a cobordism

The saddle from a thin circle to two parallels is a movie in the band of the solid torus.  So its
diagram is the shell of a link cobordism.

## Main results

* `StatementNotions.LikePair.isBandMovie_thinLevel`: the movie.
* `StatementNotions.LikePair.IsThinCircle.exists_isShellOf`: the cobordism and the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Lasagna

noncomputable section

namespace StatementNotions.LikePair

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {s b r : ℝ}

/-- The levels of the saddle in the band, over the times of a cobordism. -/
def thinLevel (s b r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.2 ^ 2 - r ^ 2 * (1 - (1 - Saddle.profile (1 / 2) ((1 + p.1) / 2)) * bump s b p.2.1)

theorem contDiff_thinLevel (hs : 0 < s) (hs1 : s < 1) : ContDiff ℝ ∞ (thinLevel s b r) :=
  ((contDiff_snd.comp contDiff_snd).pow 2).sub (contDiff_const.mul (contDiff_const.sub
    ((contDiff_const.sub ((Saddle.isTimeProfile_profile (r := 1 / 2) (by norm_num)).contDiff.comp
      ((contDiff_const.add contDiff_fst).div_const 2))).mul
        ((contDiff_bump hs hs1).comp (contDiff_fst.comp contDiff_snd)))))

/-- The second function is not stationary where it is `1`. -/
theorem deriv_bump_ne_zero (hs : 0 < s) (hs1 : s < 1) {θ : ℝ} (h : bump s b θ = 1) :
    deriv (bump s b) θ ≠ 0 := by
  have h₁ := one_sub_bump s b θ
  rw [h, sub_self, zero_eq_mul,
    or_iff_left (rate_pos hs hs1 (neg_sq_le_gap s b θ)).ne'] at h₁
  rw [(hasDerivAt_bump hs hs1 b θ).deriv, h₁]
  refine mul_ne_zero (neg_ne_zero.2 (fall_pos hs hs1 (by nlinarith) (by linarith)).ne') fun h₂ => ?_
  have h₃ := Real.sin_sq_add_cos_sq (θ - b)
  rw [h₂] at h₃
  rw [gap] at h₁
  have h₄ : (1 - s ^ 2) ^ 2 = (1 + s ^ 2) ^ 2 := by
    linear_combination ((1 - s ^ 2) + (1 + s ^ 2) * Real.cos (θ - b)) * 2 * h₁ +
      (1 + s ^ 2) ^ 2 * h₃
  nlinarith [sq_nonneg s, pow_pos hs 2]

/-- **The saddle is a movie in the band.** -/
theorem isBandMovie_thinLevel (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r) :
    IsBandMovie (thinLevel s b r) where
  contDiff := contDiff_thinLevel hs hs1
  periodic t θ y := by simp only [thinLevel, periodic_bump s b θ]
  bounded := by
    refine ⟨r, fun t θ y h => abs_le_of_sq_le_sq ?_ hr.le⟩
    have h₁ := mul_nonneg (sub_nonneg.2 (Saddle.profile_mem_Icc (r := 1 / 2) ((1 + t) / 2)).2)
      (bump_nonneg hs hs1 b θ)
    have h₂ : y ^ 2 - r ^ 2 *
        (1 - (1 - Saddle.profile (1 / 2) ((1 + t) / 2)) * bump s b θ) = 0 := h
    nlinarith [mul_nonneg (sq_nonneg r) h₁]
  regular := by
    rintro ⟨t, θ, y⟩ h0 hd
    have hD := ((contDiff_thinLevel (b := b) (r := r) hs hs1).differentiable (by simp)
      (t, θ, y)).hasFDerivAt
    rw [hd] at hD
    set P := Saddle.profile (1 / 2) with hP
    have hπ : Saddle.IsTimeProfile (1 / 2) 1 P := Saddle.isTimeProfile_profile (by norm_num)
    have hy : y = 0 := by
      have h₁ := hD.comp_hasDerivAt_of_eq y ((hasDerivAt_const y t).prodMk
        ((hasDerivAt_const y θ).prodMk (hasDerivAt_id y))) rfl
      have h₂ := ((hasDerivAt_id y).pow 2).sub_const
        (r ^ 2 * (1 - (1 - P ((1 + t) / 2)) * bump s b θ))
      have h₃ := h₁.unique h₂
      simpa using h₃.symm
    have h₀ : (1 - P ((1 + t) / 2)) * bump s b θ = 1 := by
      have h₁ : y ^ 2 - r ^ 2 * (1 - (1 - P ((1 + t) / 2)) * bump s b θ) = 0 := h0
      rw [hy, zero_pow two_ne_zero, zero_sub, neg_eq_zero, mul_eq_zero,
        or_iff_right (by positivity)] at h₁
      linarith
    have hB : bump s b θ ≠ 0 := fun h => by simp [h] at h₀
    have hdP : deriv P ((1 + t) / 2) = 0 := by
      have h₁ := hD.comp_hasDerivAt_of_eq t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (θ, y))) rfl
      have h₂ := ((((((hπ.contDiff.differentiable (by simp) ((1 + t) / 2)).hasDerivAt.comp t
        (((hasDerivAt_id t).const_add 1).div_const 2)).const_sub 1).mul_const
          (bump s b θ)).const_sub 1).const_mul (r ^ 2)).const_sub (y ^ 2)
      simpa [hr.ne', hB] using (h₁.unique h₂).symm
    have hP0 : P ((1 + t) / 2) = 0 := (hπ.flat _ hdP).resolve_right fun h => by simp [h] at h₀
    rw [hP0, sub_zero, one_mul] at h₀
    have h₁ := hD.comp_hasDerivAt_of_eq θ ((hasDerivAt_const θ t).prodMk
      ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ y))) rfl
    have h₂ := (((((contDiff_bump (b := b) hs hs1).differentiable (by simp) θ).hasDerivAt.const_mul
      (1 - P ((1 + t) / 2))).const_sub 1).const_mul (r ^ 2)).const_sub (y ^ 2)
    exact deriv_bump_ne_zero hs hs1 h₀ (by simpa [hr.ne', hP0] using (h₁.unique h₂).symm)
  rest := by
    refine ⟨1 / 4, by norm_num, fun p t => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [thinLevel]
      rw [Saddle.profile_eq_zero (by norm_num) (by linarith),
        Saddle.profile_eq_zero (by norm_num) (by norm_num)]
    · simp only [thinLevel]
      rw [Saddle.profile_eq_one (by norm_num) (by linarith),
        Saddle.profile_eq_one (by norm_num) (by norm_num)]

variable {n m m' : ℕ} {q : Fin n → ℕ} {j : Fin n} {c : ℝ} {L : Knot.Link (𝓡 3) E3 n}
  {T : Knot.Tube L} {Z K : SphereLink} {X : Knot.Link (𝓡 3) E3 m} {Y : Knot.Link (𝓡 3) E3 m'}

/-- A point of a solid torus in the chart about its angle. -/
theorem mem_range_bandChart {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L) (θ κ : ℝ) (z : ℂ) :
    T j (θ, z) ∈ range (bandChart T j θ κ c) :=
  ⟨(⟨0, z.re - c⟩, z.im), by simp [bandChart, bandPoint]⟩

/-- **The saddle from a thin circle to two parallels** as a cobordism. -/
theorem IsThinCircle.exists_linkCobordism
    (hZ : IsThinCircle T.toSphere j s b c r (cable T.toSphere (Function.update q j 0, 0)) Z)
    (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r)
    (hK : IsBandPair T.toSphere j c r (cable T.toSphere (Function.update q j 0, 0)) K)
    (hX : Z.tangents = GlTwo.RoundLink.tangents ⟨m, X.mirror.toSphere⟩)
    (hY : K.tangents = GlTwo.RoundLink.tangents ⟨m', Y.mirror.toSphere⟩) :
    ∃ S : Knot.LinkCobordism X Y, ∀ x t, (x, t) ∈ S.carrier ↔
      Knot.stereoInv (Knot.mirrorMap x) ∈
          (cable T.toSphere (Function.update q j 0, 0)).carrier ∨
        ∃ θ y : ℝ, Knot.stereoInv (Knot.mirrorMap x) = T.toSphere j (θ, (c + y : ℝ)) ∧
          thinLevel s b r (t, θ, y) = 0 := by
  have hg := isBandMovie_thinLevel (b := b) hs hs1 hr
  have h0 : ∀ θ y, thinLevel s b r (0, θ, y) = y ^ 2 - r ^ 2 * (1 - bump s b θ) := fun θ y => by
    rw [thinLevel, Saddle.profile_eq_zero (by norm_num) (by norm_num), sub_zero, one_mul]
  have h1 : ∀ θ y, thinLevel s b r (1, θ, y) = y ^ 2 - r ^ 2 := fun θ y => by
    rw [thinLevel, Saddle.profile_eq_one (by norm_num) (by norm_num), sub_self, zero_mul, sub_zero,
      mul_one]
  refine hg.exists_linkCobordism
    (hg.isZeroLink (c := c) hX (fun x z => ?_) fun v hv => (hZ.mem_iff v ?_).1)
    (hg.isZeroLink (c := c) hY (fun x z => ⟨x, 1, one_pos, mem_range_bandChart _ x 1 z, ?_⟩)
      fun v hv => (hK.mem_iff v hv).1)
  · simp only [h0]
    rcases mem_range_bandChart_or T.toSphere j (θ := b) (c := c) hs.ne' x z with h | h
    · exact ⟨b, s, hs, h, hZ.isPlanarLevel_window hs hs1 hr hK.notMem⟩
    · exact ⟨b + Real.pi, s⁻¹, inv_pos.2 hs, h ▸ mem_range_bandChart _ _ _ z,
        hZ.isPlanarLevel_band hs hs1 hr⟩
  · exact fun ⟨p, hp⟩ => hv ⟨_, hp⟩
  · simp only [h1]
    exact hK.isPlanarLevel x 1 one_pos

/-- **The saddle from a thin circle to two parallels** as a cobordism and as a diagram with these
points. -/
theorem IsThinCircle.exists_isShellOf
    (hZ : IsThinCircle T.toSphere j s b c r (cable T.toSphere (Function.update q j 0, 0)) Z)
    (hs : 0 < s) (hs1 : s < 1 / 2) (hr : 0 < r)
    (hK : IsBandPair T.toSphere j c r (cable T.toSphere (Function.update q j 0, 0)) K)
    (hX : Z.tangents = GlTwo.RoundLink.tangents ⟨m, X.mirror.toSphere⟩)
    (hY : K.tangents = GlTwo.RoundLink.tangents ⟨m', Y.mirror.toSphere⟩) :
    ∃ (S : Knot.LinkCobordism X Y) (E : Diagram (fun _ : Unit => Z) K), E.IsShellOf S ∧
      (∀ x t, (x, t) ∈ S.carrier ↔ Knot.stereoInv (Knot.mirrorMap x) ∈
          (cable T.toSphere (Function.update q j 0, 0)).carrier ∨
        ∃ θ y : ℝ, Knot.stereoInv (Knot.mirrorMap x) = T.toSphere j (θ, (c + y : ℝ)) ∧
          y ^ 2 = r ^ 2 * (1 - (1 - Saddle.profile (1 / 2) ((1 + t) / 2)) * bump s b θ)) ∧
      (∃ δ > (0 : ℝ), ∀ p : S3, ∀ t ∈ Icc (1 / 2) (1 / 2 + δ),
        t • (p : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier ↔ p ∈ Z.carrier) ∧
      (∃ δ > (0 : ℝ), ∀ p : S3, ∀ t ∈ Icc (1 - δ) 1,
        t • (p : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier ↔ p ∈ K.carrier) ∧
      ∀ y : ℝ, y ^ 2 = r ^ 2 → ∀ t ∈ Icc (1 / 2 : ℝ) 1,
        t • (T.toSphere j (b + Real.pi, (c + y : ℝ)) : EuclideanSpace ℝ (Fin 4)) ∈
          E.surface.carrier := by
  obtain ⟨S, hS⟩ := hZ.exists_linkCobordism hs (by linarith) hr hK hX hY
  obtain ⟨E, hb, hcar, hin, hout⟩ := hZ.exists_saddle hs hs1 hr hK (ρ := 1 / 2) (by norm_num)
  simp only [thinLevel, sub_eq_zero] at hS
  have hmem : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, shellPoint (x, t) ∈ E.surface.carrier ↔
      (x, t) ∈ S.carrier := fun x t ht =>
    (hcar _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans (hS x t).symm
  refine ⟨S, E, ⟨fun p _ => hb p, ?_⟩, hS, hin, hout, fun y hy t ht => (hcar _ t ht).2
    (Or.inr ⟨_, y, rfl, by rw [hy, bump_opposite hs hs1, mul_zero, sub_zero, mul_one]⟩)⟩
  ext y
  constructor
  · intro hy
    have ht := (Diagram.norm_mem_of_mem_carrier (fun p _ => hb p) hy).1
    have h0 : 0 < ‖y‖ := by linarith [ht.1]
    have hp : ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    have hyp : ‖y‖ • ((⟨‖y‖⁻¹ • y, hp⟩ : S3) : EuclideanSpace ℝ (Fin 4)) = y :=
      smul_inv_smul₀ h0.ne' y
    obtain ⟨x, hx⟩ : ∃ x, Knot.stereoInv x = (⟨‖y‖⁻¹ • y, hp⟩ : S3) := by
      rcases (hcar ⟨‖y‖⁻¹ • y, hp⟩ ‖y‖ ht).1 (hyp.symm ▸ hy) with h | ⟨θ, z, h, -⟩
      · obtain ⟨a, u, e⟩ := (mem_cable_carrier_iff _ _).1 h
        exact ⟨T a.1 (a.direction * u, a.point), e.symm⟩
      · exact ⟨T j (θ, (c + z : ℝ)), h.symm⟩
    have e : shellPoint (Knot.mirrorMap x, 2 * ‖y‖ - 1) = y := by
      rw [shellPoint, FurtherProofs.LasagnaAlgebra.mirrorMap_mirrorMap, hx]
      refine Eq.trans ?_ hyp
      congr 1
      show (1 + (2 * ‖y‖ - 1)) / 2 = ‖y‖
      ring
    have ht' : 2 * ‖y‖ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨_, ⟨(hmem _ _ ht').1 (e.symm ▸ hy), ht'⟩, e⟩
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact (hmem x t ht).2 hx

end StatementNotions.LikePair

end
