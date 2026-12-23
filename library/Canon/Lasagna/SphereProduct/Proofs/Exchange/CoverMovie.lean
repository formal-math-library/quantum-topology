/-
The movie of equations of a saddle between two parallels of a component.
-/
import Canon.Lasagna.Cable
import Canon.Lasagna.SphereProduct.Proofs.Exchange.MovieCobordism
import Canon.Lasagna.SphereProduct.Proofs.Exchange.MovieShell

/-!
# The movie of a double cover

Two parallels of a component of a tube at `1/2` and `2/3` are joined by the double cover
`(z - 7/12)² = G (t, θ)` of the annulus of the times `t` and angles `θ`, branched at the zeros of
`G`.  With the standing parallels of the other components it is a movie of equations, and it is
framed by a field that is the framing of the cable at the beginning.

## Main definitions

* `Lasagna.IsRestedCover G`: smooth functions `G` with regular zeros, at rest near the ends.
* `Lasagna.coverMovie q i G`: the equations, with `q j` parallels of the `j`-th component.

## Main results

* `Lasagna.IsRestedCover.isTubeMovie`: they are a movie.
* `Lasagna.IsRestedCover.isZeroLink`: links that run forwards along the zeros.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Lasagna

variable {n : ℕ} {q : Fin n → ℕ} {i : Fin n} {G : ℝ × ℝ → ℂ}

/-- A smooth function of the time and the angle with regular zeros, at rest near and beyond the
times `0` and `1`, where it has no zeros; at `0` it gives the two parallels. -/
structure IsRestedCover (G : ℝ × ℝ → ℂ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- It has the period of the circle. -/
  periodic : ∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ)
  /-- Its zeros are regular. -/
  regular : ∀ p, G p = 0 → Surjective (fderiv ℝ G p)
  /-- It is at rest near and beyond the ends. -/
  rest : ∃ δ > 0, ∀ t θ, (t ≤ δ → G (t, θ) = 1 / 144) ∧ (1 - δ ≤ t → G (t, θ) = G (1, θ))
  /-- At the end the two strands do not meet. -/
  end_ne_zero : ∀ θ, G (1, θ) ≠ 0

/-- The polynomial whose zeros are the places of the first `k` parallels. -/
def placePolynomial (k : ℕ) (z : ℂ) : ℂ := ∏ x ∈ Finset.range k, (z - copyRadius x)

/-- Its zeros are these places. -/
theorem placePolynomial_eq_zero {k : ℕ} {z : ℂ} :
    placePolynomial k z = 0 ↔ ∃ x < k, z = copyRadius x := by
  simp [placePolynomial, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- The zeros are simple. -/
theorem exists_hasDerivAt_placePolynomial {k : ℕ} {z : ℂ} (hz : placePolynomial k z = 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ HasDerivAt (placePolynomial k) κ z := by
  obtain ⟨x, hx, rfl⟩ := placePolynomial_eq_zero.1 hz
  have e : placePolynomial k = fun z : ℂ => (z - copyRadius x) *
      ∏ y ∈ (Finset.range k).erase x, (z - copyRadius y) := funext fun z : ℂ =>
    (Finset.mul_prod_erase _ _ (Finset.mem_range.2 hx)).symm
  refine ⟨∏ y ∈ (Finset.range k).erase x, ((copyRadius x : ℂ) - copyRadius y), ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun y hy h => (Finset.mem_erase.1 hy).1 ?_
    exact (Strand.copyRadius_injective (Complex.ofReal_injective (sub_eq_zero.1 h))).symm
  · rw [e]
    have hg : DifferentiableAt ℂ
        (fun z : ℂ => ∏ y ∈ (Finset.range k).erase x, (z - copyRadius y)) (copyRadius x) := by
      fun_prop
    have h := ((hasDerivAt_id' (copyRadius x : ℂ)).sub_const (copyRadius x : ℂ)).fun_mul
      hg.hasDerivAt
    exact h.congr_deriv (by simp)

/-- **The equations of a saddle** between the two parallels of the `i`-th component, with `q j`
standing parallels of each other one. -/
def coverMovie (q : Fin n → ℕ) (i : Fin n) (G : ℝ × ℝ → ℂ) (j : Fin n) (p : ℝ × ℝ × ℂ) : ℂ :=
  if j = i then (p.2.2 - 7 / 12) ^ 2 - G (p.1, p.2.1) else placePolynomial (q j) p.2.2

/-- The differential of the equation of the double cover. -/
theorem hasFDerivAt_cover (hG : ContDiff ℝ ∞ G) (p : ℝ × ℝ × ℂ) :
    ∃ D : ℝ × ℝ × ℂ →L[ℝ] ℂ, HasFDerivAt (coverMovie q i G i) D p ∧ ∀ u, D u =
      2 * (p.2.2 - 7 / 12) * u.2.2 - fderiv ℝ G (p.1, p.2.1) (u.1, u.2.1) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℂ => p.2.2 - 7 / 12)
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) p :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd).sub_const _
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℂ => G (p.1, p.2.1)) _ p :=
    ((hG.differentiable (by simp) (p.1, p.2.1)).hasFDerivAt).comp p (hasFDerivAt_fst.prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd))
  have h := (h1.mul h1).sub h2
  refine ⟨_, (h.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_) :), fun u => ?_⟩
  · simp [coverMovie, sq]
  · simp
    ring

/-- The equations of standing parallels have no time and no angle. -/
theorem hasFDerivAt_standing {j : Fin n} (hj : j ≠ i) {p : ℝ × ℝ × ℂ}
    (hp : coverMovie q i G j p = 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ D : ℝ × ℝ × ℂ →L[ℝ] ℂ, HasFDerivAt (coverMovie q i G j) D p ∧
      ∀ u, D u = κ * u.2.2 := by
  have e : coverMovie q i G j = fun p => placePolynomial (q j) p.2.2 :=
    funext fun p => if_neg hj
  rw [e] at hp ⊢
  obtain ⟨κ, hκ, h⟩ := exists_hasDerivAt_placePolynomial hp
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℂ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd
  have h2 := (h.hasFDerivAt.restrictScalars ℝ).comp p h1
  exact ⟨κ, hκ, _, h2, fun u => by simp [mul_comm]⟩

/-- A rested cover is bounded. -/
theorem IsRestedCover.exists_norm_le (hG : IsRestedCover G) : ∃ C, ∀ p, ‖G p‖ ≤ C := by
  obtain ⟨δ, hδ, hrest⟩ := hG.rest
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi))).exists_bound_of_continuousOn
      hG.contDiff.continuous.continuousOn
  refine ⟨C, fun ⟨t, θ⟩ => ?_⟩
  obtain ⟨θ', hθ', e⟩ := (show Periodic (fun θ => G (t, θ)) (2 * Real.pi) from
    hG.periodic t).exists_mem_Ico₀ Real.two_pi_pos θ
  have e' : G (t, θ) = G (t, θ') := e
  have hθ : θ' ∈ Icc 0 (2 * Real.pi) := ⟨hθ'.1, hθ'.2.le⟩
  rw [e']
  rcases lt_or_ge t 0 with h | h
  · rw [(hrest t θ').1 (by linarith), ← (hrest 0 θ').1 hδ.le]
    exact hC _ ⟨by simp, hθ⟩
  rcases le_or_gt t 1 with h' | h'
  · exact hC _ ⟨⟨h, h'⟩, hθ⟩
  · rw [(hrest t θ').2 (by linarith)]
    exact hC _ ⟨by simp, hθ⟩

/-- **The equations are a movie.** -/
theorem IsRestedCover.isTubeMovie (hG : IsRestedCover G) (q : Fin n → ℕ) (i : Fin n) :
    Knot.IsTubeMovie (coverMovie q i G) where
  contDiff j := by
    by_cases hj : j = i
    · simp only [funext fun p => show coverMovie q i G j p = _ from if_pos hj]
      exact (((contDiff_snd.comp contDiff_snd).sub contDiff_const).pow 2).sub
        (hG.contDiff.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
    · simp only [funext fun p => show coverMovie q i G j p = _ from if_neg hj]
      unfold placePolynomial
      exact contDiff_prod fun x _ => (contDiff_snd.comp contDiff_snd).sub contDiff_const
  periodic j t θ z := by
    simp [coverMovie, hG.periodic]
  bounded := by
    obtain ⟨C, hC⟩ := hG.exists_norm_le
    refine ⟨C + 2, fun j t θ z h => ?_⟩
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    by_cases hj : j = i
    · have e : (z - 7 / 12) ^ 2 = G (t, θ) := sub_eq_zero.1 ((if_pos hj).symm.trans h)
      have h1 : ‖z - 7 / 12‖ ^ 2 ≤ C := by
        rw [← norm_pow, e]
        exact hC _
      have h2 : ‖z‖ ≤ ‖z - 7 / 12‖ + ‖(7 / 12 : ℂ)‖ := by
        simpa using norm_add_le (z - 7 / 12) (7 / 12)
      have h3 : ‖(7 / 12 : ℂ)‖ = 7 / 12 := by simp
      nlinarith [sq_nonneg (‖z - 7 / 12‖ - 1)]
    · obtain ⟨x, -, e⟩ := placePolynomial_eq_zero.1 ((if_neg hj).symm.trans h)
      have h1 : copyRadius x ≤ 1 := by
        unfold copyRadius
        rw [div_le_one (by positivity)]
        linarith
      have e' : z = (copyRadius x : ℂ) := e
      rw [e', Complex.norm_real, Real.norm_of_nonneg (Strand.copyRadius_pos x).le]
      linarith
  regular j p hp w := by
    by_cases hj : j = i
    · subst hj
      obtain ⟨D, hD, hDu⟩ := hasFDerivAt_cover (q := q) (i := j) hG.contDiff p
      rw [hD.fderiv]
      by_cases hz : p.2.2 - 7 / 12 = 0
      · have h0 : G (p.1, p.2.1) = 0 := by
          have h := (if_pos rfl).symm.trans hp
          rwa [hz, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at h
        obtain ⟨u, hu⟩ := hG.regular _ h0 (-w)
        exact ⟨(u.1, u.2, 0), by rw [hDu]; simp [hu]⟩
      · refine ⟨(0, 0, w / (2 * (p.2.2 - 7 / 12))), ?_⟩
        rw [hDu]
        simp only [Prod.mk_zero_zero, map_zero, sub_zero]
        exact mul_div_cancel₀ w (mul_ne_zero two_ne_zero hz)
    · obtain ⟨κ, hκ, D, hD, hDu⟩ := hasFDerivAt_standing hj hp
      rw [hD.fderiv]
      exact ⟨(0, 0, w / κ), (hDu _).trans (mul_div_cancel₀ w hκ)⟩
  rest := by
    obtain ⟨δ, hδ, hrest⟩ := hG.rest
    refine ⟨δ, hδ, fun j p t => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [coverMovie, (hrest t p.1).1 h, (hrest 0 p.1).1 hδ.le]
    · simp only [coverMovie, (hrest t p.1).2 h]

/-- Where the disc coordinate is a coordinate of the equation the sign is that of the angle. -/
theorem normSq_mul_discDet {κ c : ℂ} {v a b : ℝ × ℂ} (hv : c * v.1 + κ * v.2 = 0)
    (ha : c * a.1 + κ * a.2 = 1) (hb : c * b.1 + κ * b.2 = Complex.I) :
    Complex.normSq κ * Knot.discDet v a b = v.1 := by
  have e : Complex.normSq κ * Knot.discDet v a b =
      Knot.discDet (v.1, κ * v.2) (a.1, κ * a.2) (b.1, κ * b.2) := by
    simp only [Knot.discDet, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  rw [e, eq_sub_of_add_eq' hv, eq_sub_of_add_eq' ha, eq_sub_of_add_eq' hb]
  simp [Knot.discDet]
  ring

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {m : ℕ}
  {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **Links that run forwards** along the zeros at a time without branch points. -/
theorem IsRestedCover.isZeroLink (hG : IsRestedCover G) {t : ℝ} (ht : ∀ θ, G (t, θ) ≠ 0)
    (hM : M.carrier = T.zeroSet fun j p => coverMovie q i G j (t, p))
    (hd : ∀ k s, ∃ j p v, T j p = M k s ∧ fderiv ℝ (T j) p v = deriv (M k) s ∧ 0 < v.1) :
    T.IsZeroLink (fun j p => coverMovie q i G j (t, p)) M := by
  refine ⟨hM, fun k s j p hp v a b hv ha hb => ?_⟩
  have hF := hG.isTubeMovie q i
  obtain ⟨j', p', v', hp', hv', hpos⟩ := hd k s
  have e := hp'.trans hp.symm
  obtain ⟨rfl, -⟩ := T.injective (show T j' (p'.1, p'.2) = T j (p.1, p.2) from e)
  obtain rfl : v' = v := (T.bijective_fderiv j' p').1
    (hv'.trans (hv.symm.trans (by rw [T.fderiv_apply_eq_of_apply_eq e])))
  obtain ⟨j'', p'', h0, hp''⟩ := hM.le (M.mem_carrier.2 ⟨k, s, rfl⟩)
  have e' := hp''.trans hp.symm
  obtain ⟨rfl, -⟩ := T.injective (show T j'' (p''.1, p''.2) = T j' (p.1, p.2) from e')
  have h0' : coverMovie q i G j'' (t, p) = 0 :=
    (T.apply_eq_of_apply_eq (f := fun p => coverMovie q i G j'' (t, p))
      (hF.periodic j'' t) e').symm.trans h0
  have hk := hF.fderiv_eq_zero T hM.le hp hv
  have hf : ∀ u, fderiv ℝ (fun p => coverMovie q i G j'' (t, p)) p u =
      fderiv ℝ (coverMovie q i G j'') (t, p) (0, u) := fun u => by
    have h := (((hF.contDiff j'').differentiable (by simp) (t, p)).hasFDerivAt).comp p
      ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
    exact DFunLike.congr_fun h.fderiv u
  rw [hf] at ha hb
  obtain ⟨κ, c, hκ, hD⟩ : ∃ κ c : ℂ, κ ≠ 0 ∧
      ∀ u : ℝ × ℂ, fderiv ℝ (coverMovie q i G j'') (t, p) (0, u) = c * u.1 + κ * u.2 := by
    by_cases hj : j'' = i
    · subst hj
      obtain ⟨D, hD, hDu⟩ := hasFDerivAt_cover (q := q) (i := j'') hG.contDiff (t, p)
      refine ⟨2 * (p.2 - 7 / 12), -fderiv ℝ G (t, p.1) (0, 1), ?_, fun u => ?_⟩
      · refine mul_ne_zero two_ne_zero fun hz => ht p.1 ?_
        have h := (if_pos rfl).symm.trans h0'
        dsimp only at h
        rwa [hz, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at h
      · have h1 : fderiv ℝ G (t, p.1) (0, u.1) = u.1 * fderiv ℝ G (t, p.1) (0, 1) := by
          rw [← Complex.real_smul, ← map_smul]
          simp
        rw [hD.fderiv, hDu]
        simp only [h1]
        ring
    · obtain ⟨κ, hκ, D, hD, hDu⟩ := hasFDerivAt_standing hj h0'
      exact ⟨κ, 0, hκ, fun u => by rw [hD.fderiv, hDu]; simp⟩
  rw [hD] at ha hb hk
  have := normSq_mul_discDet hk ha hb
  rw [← this] at hpos
  exact (mul_pos_iff_of_pos_left (Complex.normSq_pos.2 hκ)).1 hpos

end Lasagna

end
