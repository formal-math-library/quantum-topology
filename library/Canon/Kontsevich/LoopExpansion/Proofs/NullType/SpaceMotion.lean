/-
Maps of space that are ends of families of injective immersions starting at the identity.
-/
import Canon.Knot.Basic
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.ChartStraightening

/-!
# Motions of space

A motion is the end of a smooth family of injective immersions of three-space that starts at the
identity.  Motions compose and carry every link to an isotopic one.  Radial shrinking near a
point and changing the height by a function of the abscissa are motions.

## Main definitions

* `SkeinStructure.NullType.IsMotion Φ`: the map `Φ` is a motion.

## Main results

* `SkeinStructure.NullType.IsMotion.exists_link`: the image of a link, with an isotopy to it.
* `SkeinStructure.NullType.exists_isMotion_shrink`: shrinking a ball about a point.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

/-- The map is the end of a smooth family of injective immersions starting at the identity. -/
def IsMotion (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2) ∧ (∀ x, g 0 x = x) ∧
      g 1 = Φ ∧ (∀ s, Injective (g s)) ∧ ∀ s x, Injective (fderiv ℝ (g s) x)

/-- Motions compose. -/
theorem IsMotion.comp {Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsMotion Φ) (hΨ : IsMotion Ψ) : IsMotion (Φ ∘ Ψ) := by
  obtain ⟨g, hg, hg0, rfl, hgi, hgd⟩ := hΦ
  obtain ⟨h, hh, hh0, rfl, hhi, hhd⟩ := hΨ
  refine ⟨fun s => g s ∘ h s, hg.comp (contDiff_fst.prodMk hh), fun x => ?_, rfl,
    fun s => (hgi s).comp (hhi s), fun s x => ?_⟩
  · show g 0 (h 0 x) = x
    rw [hh0, hg0]
  · have dg : Differentiable ℝ (g s) :=
      (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have dh : Differentiable ℝ (h s) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    show Injective (fderiv ℝ (g s ∘ h s) x)
    rw [fderiv_comp x (dg _) (dh _)]
    exact (hgd s _).comp (hhd s x)

/-- The end of a supported diffeotopy is a motion. -/
theorem IsMotion.of_isSupportedDiffeotopic {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hG : Canon.IsSupportedDiffeotopic G) : IsMotion G := by
  obtain ⟨g, -, -, hg, -, h0, h1, hi, hd⟩ := hG
  exact ⟨g, hg, h0, h1, hi, hd⟩

/-- A map with a differentiable left inverse is an immersion. -/
theorem injective_fderiv_of_leftInverse {f f' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ f') (h : LeftInverse f' f)
    (x : EuclideanSpace ℝ (Fin 3)) : Injective (fderiv ℝ f x) := by
  have e : fderiv ℝ f' (f x) ∘L fderiv ℝ f x = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x (hf' _) (hf x), show f' ∘ f = id from funext h, fderiv_id]
  exact LeftInverse.injective fun v => DFunLike.congr_fun e v

/-- The end of an ambient isotopy is a motion. -/
theorem IsMotion.of_ambientIsotopy (ψ : Canon.AmbientIsotopy) : IsMotion (ψ.toFun 1) := by
  refine ⟨ψ.toFun, ψ.smooth, ψ.map_zero, rfl,
    fun s => LeftInverse.injective (ψ.left_inv s), fun s x => ?_⟩
  exact injective_fderiv_of_leftInverse
    ((ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    ((ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    (ψ.left_inv s) x

/-- **A motion carries a link to an isotopic one.** -/
theorem IsMotion.exists_link {n : ℕ} {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsMotion Φ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ c t, L' c t = Φ (L c t)) ∧ L.IsotopicB L' := by
  obtain ⟨g, hg, hg0, rfl, hgi, hgd⟩ := hΦ
  have hs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hg.comp (contDiff_const.prodMk contDiff_id)
  let F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun s =>
    L.map (g s) (hs s).contMDiff (hgi s) fun x => by
      rw [mfderiv_eq_fderiv]
      exact hgd s x
  refine ⟨F 1, fun c t => rfl, F, fun c => ?_, ?_, rfl⟩
  · have hL : ContDiff ℝ ∞ fun t => L c t := contMDiff_iff_contDiff.1 (L.contMDiff c)
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 (L c p.2) :=
      hg.comp (contDiff_fst.prodMk (hL.comp contDiff_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiff
  · refine Knot.Link.ext fun c t => ?_
    exact hg0 (L c t)

/-- A point moved along its ray by a positive factor that grows with the distance: no other point
goes there, and no tangent vector is killed. -/
theorem injective_radialScale {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hpos : ∀ q, 0 < k q)
    (hmono : ∀ q, 0 ≤ deriv k q) :
    Injective (fun y : EuclideanSpace ℝ (Fin 3) => k (‖y‖ ^ 2) • y) ∧
      ∀ y, Injective (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => k (‖y‖ ^ 2) • y) y) := by
  have hd : Differentiable ℝ k := hk.differentiable (by simp)
  have hm : Monotone k := monotone_of_deriv_nonneg hd hmono
  refine ⟨fun y y' h => ?_, fun y => ?_⟩
  · have hn : k (‖y‖ ^ 2) * ‖y‖ = k (‖y'‖ ^ 2) * ‖y'‖ := by
      have := congrArg norm h
      simpa [norm_smul, abs_of_pos (hpos _)] using this
    have hnorm : ‖y‖ = ‖y'‖ := by
      rcases lt_trichotomy ‖y‖ ‖y'‖ with hlt | heq | hlt
      · have h1 : k (‖y‖ ^ 2) ≤ k (‖y'‖ ^ 2) := hm (pow_le_pow_left₀ (norm_nonneg y) hlt.le 2)
        nlinarith [hpos (‖y‖ ^ 2), hpos (‖y'‖ ^ 2), norm_nonneg y]
      · exact heq
      · have h1 : k (‖y'‖ ^ 2) ≤ k (‖y‖ ^ 2) := hm (pow_le_pow_left₀ (norm_nonneg y') hlt.le 2)
        nlinarith [hpos (‖y‖ ^ 2), hpos (‖y'‖ ^ 2), norm_nonneg y']
    simp only [hnorm] at h
    exact smul_right_injective _ (hpos _).ne' h
  · have hf := ((hd (‖y‖ ^ 2)).hasDerivAt.comp_hasFDerivAt y
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt).smul (hasFDerivAt_id y)
    rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => k (‖y‖ ^ 2) • y) y = _ from hf.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : k (‖y‖ ^ 2) • v + (deriv k (‖y‖ ^ 2) * (2 * inner ℝ y v)) • y = 0 := by
      simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc, add_comm] using hv
    have h2 := congrArg (fun w => inner ℝ y w) hv'
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right]
      at h2
    have hc : 0 < k (‖y‖ ^ 2) + 2 * deriv k (‖y‖ ^ 2) * ‖y‖ ^ 2 := by
      nlinarith [hpos (‖y‖ ^ 2), hmono (‖y‖ ^ 2), sq_nonneg ‖y‖]
    have h3 : inner ℝ y v = 0 :=
      (mul_eq_zero.1 (show (k (‖y‖ ^ 2) + 2 * deriv k (‖y‖ ^ 2) * ‖y‖ ^ 2) * inner ℝ y v = 0 by
        linarith)).resolve_left hc.ne'
    rw [h3, mul_zero, mul_zero, zero_smul, add_zero] at hv'
    exact (smul_eq_zero.1 hv').resolve_left (hpos _).ne'

/-- **Shrinking near a point.** A motion multiplies the vectors from `c` of length at most `R₁` by
`η`, fixes the points of distance at least `R₂`, and multiplies every other vector from `c` by at
least `η`. -/
theorem exists_isMotion_shrink (c : EuclideanSpace ℝ (Fin 3)) {η R₁ R₂ : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    ∃ Φ, IsMotion Φ ∧ (∀ y, ‖y‖ ≤ R₁ → Φ (c + y) = c + η • y) ∧
      (∀ p, R₂ ≤ ‖p - c‖ → Φ p = p) ∧ ∀ y, ∃ k, η ≤ k ∧ Φ (c + y) = c + k • y := by
  let σ : ℝ → ℝ := fun q => Real.smoothTransition ((q - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
  let lam : ℝ → ℝ := fun s => (1 - η) * Real.smoothTransition s
  let k : ℝ → ℝ → ℝ := fun s q => 1 - lam s * (1 - σ q)
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hlam : ∀ s, 0 ≤ lam s ∧ lam s ≤ 1 - η := fun s => by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    exact ⟨mul_nonneg (by linarith) h1, by simp only [lam]; nlinarith⟩
  have hk : ∀ s q, η ≤ k s q := fun s q => by
    have h1 : 0 ≤ σ q := Real.smoothTransition.nonneg _
    have h2 : σ q ≤ 1 := Real.smoothTransition.le_one _
    obtain ⟨h3, h4⟩ := hlam s
    simp only [k]
    nlinarith
  have hks : ∀ s, ContDiff ℝ ∞ (k s) := fun s =>
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub hσ))
  have hmono : ∀ s q, 0 ≤ deriv (k s) q := fun s q => by
    have h : Monotone (k s) := fun a b hab => by
      have := Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right hab (R₁ ^ 2)) hden.le)
      simp only [k, σ]
      nlinarith [(hlam s).1]
    exact h.deriv_nonneg
  refine ⟨fun p => c + k 1 (‖p - c‖ ^ 2) • (p - c),
    ⟨fun s p => c + k s (‖p - c‖ ^ 2) • (p - c), ?_, fun p => ?_, rfl, fun s => ?_, fun s p => ?_⟩,
    fun y hy => ?_, fun p hp => ?_, fun y => ⟨_, hk 1 (‖y‖ ^ 2), by simp⟩⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 - c :=
      contDiff_snd.sub contDiff_const
    have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => k q.1 (‖q.2 - c‖ ^ 2) :=
      contDiff_const.sub ((contDiff_const.mul
        (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          (contDiff_const.sub (hσ.comp ((contDiff_norm_sq ℝ).comp h1))))
    exact contDiff_const.add (h2.smul h1)
  · simp [k, lam]
  · exact fun p p' h => sub_left_injective ((injective_radialScale (hks s)
      (fun q => hη.trans_le (hk s q)) (hmono s)).1 (add_left_cancel h))
  · have h := (injective_radialScale (hks s) (fun q => hη.trans_le (hk s q)) (hmono s)).2 (p - c)
    show Injective (fderiv ℝ (fun q => c + (fun y => k s (‖y‖ ^ 2) • y) (q - c)) p)
    have e : fderiv ℝ (fun q => (fun y => k s (‖y‖ ^ 2) • y) (q - c)) p =
        fderiv ℝ (fun y => k s (‖y‖ ^ 2) • y) (p - c) := by
      have hd : Differentiable ℝ fun y : EuclideanSpace ℝ (Fin 3) => k s (‖y‖ ^ 2) • y :=
        (((hks s).comp (contDiff_norm_sq ℝ)).smul contDiff_id).differentiable (by simp)
      exact (((hd (p - c)).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const c)).fderiv).trans
        (ContinuousLinearMap.comp_id _)
    rw [fderiv_const_add]
    exact e ▸ h
  · have e : σ (‖y‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg y) hy 2))
        hden.le)
    simp [k, lam, e]
  · have e : σ (‖p - c‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hden).2 (sub_le_sub_right (pow_le_pow_left₀ (hR₁.trans hR.le) hp 2) _))
    simp [k, e]

/-- **Changing the height by a function of the abscissa** is a motion. -/
theorem isMotion_heightShift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsMotion fun p : EuclideanSpace ℝ (Fin 3) =>
      p + f (p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s p =>
    p + (s * f (p 0)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hg : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 q.2 :=
    contDiff_snd.add ((contDiff_fst.mul (hf.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd))).smul contDiff_const)
  have h0 : ∀ s p, g s p 0 = p 0 := fun s p => by simp [g]
  have hinv : ∀ s, LeftInverse (g (-s)) (g s) := fun s p => by
    simp only [g]
    rw [show (p + (s * f (p 0)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = p 0 from h0 s p,
      add_assoc, ← add_smul, show s * f (p 0) + -s * f (p 0) = 0 by ring, zero_smul, add_zero]
  have hd : ∀ s, Differentiable ℝ (g s) := fun s =>
    (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  exact ⟨g, hg, fun p => by simp [g], by funext p; simp [g],
    fun s => (hinv s).injective,
    fun s p => injective_fderiv_of_leftInverse (hd s) (hd (-s)) (hinv s) p⟩

end SkeinStructure.NullType

end
