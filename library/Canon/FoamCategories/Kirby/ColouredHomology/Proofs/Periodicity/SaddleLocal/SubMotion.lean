/-
Motions of the narrow tubes about parallels, glued motions and straight motions.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Balanced
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.SubTube
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionBraids
import Canon.Models.StraightBraid

/-!
# Motions in narrow tubes

A motion of parallels of the narrow tubes is one of the tube, with the same map.  A motion
followed by a second one has the composite map.  Parallels at places on the real axis move to any
others along segments bent below the axis, each by its own amount.

## Main definitions and results

* `Lasagna.Shape.linePath`: the bent segments.
* `Lasagna.SubTube.isMotionMap_push`: maps of motions of narrow tubes.
* `Lasagna.Theory.exists_glued_motionMap`: the map of two motions one after the other.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ}

namespace Shape

/-- The segment from the real place `q₀ a` to the real place `q₁ a`, bent down by `lam a`. -/
def linePath (q₀ q₁ lam : σ → ℝ) (a : σ) (s : ℝ) : ℂ :=
  ⟨(1 - s) * q₀ a + s * q₁ a, -(lam a * (s * (1 - s)))⟩

theorem linePath_zero (q₀ q₁ lam : σ → ℝ) (a : σ) : linePath q₀ q₁ lam a 0 = (q₀ a : ℂ) := by
  apply Complex.ext <;> simp [linePath]

theorem linePath_one (q₀ q₁ lam : σ → ℝ) (a : σ) : linePath q₀ q₁ lam a 1 = (q₁ a : ℂ) := by
  apply Complex.ext <;> simp [linePath]

/-- **Parallels moving along bent segments** make a motion. -/
theorem isMotion_linePath {q₀ q₁ lam : σ → ℝ} (hdir : ∀ a, dir a * dir a = 1)
    (hlam : Function.Injective lam) (h₀ : ∀ a b, cmp a = cmp b → q₀ a = q₀ b → a = b)
    (h₁ : ∀ a b, cmp a = cmp b → q₁ a = q₁ b → a = b) :
    IsMotion cmp dir (linePath q₀ q₁ lam) := by
  refine ⟨fun a => Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).prodMk
        (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))).neg), hdir,
    fun a b s hs hc e => ?_⟩
  have hre : (1 - s) * q₀ a + s * q₁ a = (1 - s) * q₀ b + s * q₁ b := congrArg Complex.re e
  have him : lam a * (s * (1 - s)) = lam b * (s * (1 - s)) :=
    neg_injective (congrArg Complex.im e)
  rcases hs.1.eq_or_lt with rfl | h
  · exact h₀ a b hc (by simpa using hre)
  rcases hs.2.eq_or_lt with rfl | h'
  · exact h₁ a b hc (by simpa using hre)
  · exact hlam (mul_right_cancel₀ (mul_pos h (sub_pos.2 h')).ne' him)

/-- The bent segments lie on or below the axis, strictly below inside. -/
theorem im_linePath_le {q₀ q₁ lam : σ → ℝ} (a : σ) (hlam : 0 < lam a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (linePath q₀ q₁ lam a s).im ≤ 0 ∧ (s ∈ Ioo (0 : ℝ) 1 → (linePath q₀ q₁ lam a s).im < 0) :=
  ⟨neg_nonpos.2 (mul_nonneg hlam.le (mul_nonneg hs.1 (sub_nonneg.2 hs.2))),
    fun h => neg_neg_iff_pos.2 (mul_pos hlam (mul_pos h.1 (sub_pos.2 h.2)))⟩

/-- Bent segments between small places stay in the open disc. -/
theorem norm_linePath_lt {q₀ q₁ lam : σ → ℝ} (a : σ) {C η : ℝ} (h₀ : |q₀ a| ≤ C)
    (h₁ : |q₁ a| ≤ C) (hlam : 0 < lam a) (hlam' : lam a ≤ η) (hC : C + η < 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖linePath q₀ q₁ lam a s‖ < 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  show |(1 - s) * q₀ a + s * q₁ a| + |-(lam a * (s * (1 - s)))| < 1
  have hd : 0 ≤ s * (1 - s) ∧ s * (1 - s) ≤ 1 :=
    ⟨mul_nonneg hs.1 (sub_nonneg.2 hs.2), by nlinarith [hs.1, hs.2]⟩
  have hre : |(1 - s) * q₀ a + s * q₁ a| ≤ C := by
    rw [abs_le] at h₀ h₁ ⊢
    constructor <;> nlinarith [hs.1, hs.2]
  rw [abs_neg, abs_of_nonneg (mul_nonneg hlam.le hd.1)]
  nlinarith [mul_le_of_le_one_right hlam.le hd.2]

/-- Amounts to bend by: small, positive and different. -/
theorem exists_bends [Fintype σ] {η : ℝ} (hη : 0 < η) :
    ∃ lam : σ → ℝ, Function.Injective lam ∧ ∀ a, 0 < lam a ∧ lam a ≤ η := by
  let e := Fintype.equivFin σ
  refine ⟨fun a => η / (((e a : ℕ) : ℝ) + 1), fun a b h => e.injective (Fin.ext ?_),
    fun a => ⟨by positivity, div_le_self hη.le (by simp)⟩⟩
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact_mod_cast (add_right_cancel (mul_left_cancel₀ hη.ne' h)).symm

end Shape

open Shape

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {K K' K'' : SphereLink} {R : Type} [CommRing R] {N : ℕ}

/-- **The map of two motions, one after the other.** -/
theorem Theory.exists_glued_motionMap (A : Theory.{0} R N) [Fintype σ] {P P' : σ → ℝ → ℂ}
    (h : IsMotion cmp dir P) (h' : IsMotion cmp dir P') (hend : ∀ a, P a 1 = P' a 0)
    (hball : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ < 1 ∧ ‖P' a s‖ < 1)
    (hK : IsPlaced T K cmp (fun a => P a 0) dir) (hK' : IsPlaced T K' cmp (fun a => P' a 0) dir)
    (hK'' : IsPlaced T K'' cmp (fun a => P' a 1) dir)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d}
    {e' : (⨁ d, A.space K' d) →ₗ[R] ⨁ d, A.space K'' d}
    (he : A.IsMotionMap cmp dir P T 0 1 e) (he' : A.IsMotionMap cmp dir P' T 0 1 e') :
    ∃ Q : σ → ℝ → ℂ, IsMotion cmp dir Q ∧ (∀ a, Q a 0 = P a 0) ∧ (∀ a, Q a 1 = P' a 1) ∧
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖Q a s‖ < 1) ∧
      A.IsMotionMap cmp dir Q T 0 1 (e' ∘ₗ e) := by
  set g₁ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s) with hg₁
  set g₂ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1) with hg₂
  have d₁ : ContDiff ℝ ∞ g₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have d₂ : ContDiff ℝ ∞ g₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have i₁ : ∀ s, g₁ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have i₂ : ∀ s, g₂ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let Q : σ → ℝ → ℂ := fun a s => P a (g₁ s) + P' a (g₂ s) - P' a 0
  have low : ∀ a, ∀ s ≤ (1 / 2 : ℝ), Q a s = P a (g₁ s) := fun a s hs => by
    simp only [Q, hg₂]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_sub_cancel_right]
  have high : ∀ a, ∀ s, (1 / 2 : ℝ) ≤ s → Q a s = P' a (g₂ s) := fun a s hs => by
    simp only [Q, hg₁]
    rw [Real.smoothTransition.one_of_one_le (by linarith), hend, add_sub_cancel_left]
  have hQ : IsMotion cmp dir Q := by
    refine ⟨fun a => (((h.contDiff a).comp d₁).add ((h'.contDiff a).comp d₂)).sub contDiff_const,
      h.dir_sq, fun a b s _ hc e => ?_⟩
    rcases le_total s (1 / 2) with hs | hs
    · rw [low a s hs, low b s hs] at e
      exact h.injective a b _ (i₁ s) hc e
    · rw [high a s hs, high b s hs] at e
      exact h'.injective a b _ (i₂ s) hc e
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    norm_num
  have v0 : ∀ a, Q a 0 = P a 0 := fun a => by
    rw [low a 0 (by norm_num)]; simp [hg₁, Real.smoothTransition.zero]
  have vh : ∀ a, Q a (1 / 2) = P' a 0 := fun a => by
    rw [high a (1 / 2) le_rfl, hg₂]; norm_num [Real.smoothTransition.zero]
  have v1 : ∀ a, Q a 1 = P' a 1 := fun a => by
    rw [high a 1 (by norm_num), hg₂]; norm_num [Real.smoothTransition.one]
  have c0 : IsPlaced T K cmp (fun a => Q a 0) dir := by simp only [v0]; exact hK
  have ch : IsPlaced T K' cmp (fun a => Q a (1 / 2)) dir := by simp only [vh]; exact hK'
  have c1 : IsPlaced T K'' cmp (fun a => Q a 1) dir := by simp only [v1]; exact hK''
  refine ⟨Q, hQ, v0, v1, fun a s _ => ?_, ?_⟩
  · rcases le_total s (1 / 2) with hs | hs
    · rw [low a s hs]; exact (hball a _ (i₁ s)).1
    · rw [high a s hs]; exact (hball a _ (i₂ s)).2
  obtain ⟨u, hu⟩ := A.exists_isMotionMap hQ hI.1 hI.2.1 c0 ch
  obtain ⟨w, hw⟩ := A.exists_isMotionMap hQ hI.2.1 hI.2.2 ch c1
  obtain ⟨z, hz⟩ := A.exists_isMotionMap hQ hI.1 hI.2.2 c0 c1
  have eu : u = e := by
    refine Theory.IsMotionMap.eq_reparam h hQ d₁ i₁ hI.1 hI.2.1 (fun a s hs => low a s ?_)
      c0 ch ?_ hu
    · rw [uIcc_of_le (by norm_num)] at hs; exact hs.2
    · simpa [hg₁, Real.smoothTransition.zero, Real.smoothTransition.one] using he
  have ew : w = e' := by
    refine Theory.IsMotionMap.eq_reparam h' hQ d₂ i₂ hI.2.1 hI.2.2 (fun a s hs => high a s ?_)
      ch c1 ?_ hw
    · rw [uIcc_of_le (by norm_num)] at hs; exact hs.1
    · rw [show g₂ (1 / 2) = 0 by norm_num [hg₂, Real.smoothTransition.zero],
        show g₂ 1 = 1 by norm_num [hg₂, Real.smoothTransition.one]]
      exact he'
  rw [← eu, ← ew, Theory.IsMotionMap.comp hQ hI.1 hI.2.1 hI.2.2 c0 ch c1 hu hw hz]
  exact hz

/-- Parallels that stand still have the identity as the map of their motion. -/
theorem Theory.isMotionMap_still (A : Theory.{0} R N) [Fintype σ] {q : σ → ℂ}
    (hdir : ∀ a, dir a * dir a = 1) (hq : ∀ a b, cmp a = cmp b → q a = q b → a = b)
    (hK : IsPlaced T K cmp q dir) :
    IsMotion cmp dir (fun a _ => q a) ∧
      A.IsMotionMap (K := K) (K' := K) cmp dir (fun a _ => q a) T 0 1 LinearMap.id := by
  have hP : IsMotion cmp dir (fun a (_ : ℝ) => q a) :=
    ⟨fun _ => contDiff_const, hdir, fun a b _ _ => hq a b⟩
  obtain ⟨e, he⟩ := A.exists_isMotionMap hP (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hK hK
  refine ⟨hP, ?_⟩
  rwa [Theory.IsMotionMap.eq_reparam hP hP (g := fun _ => 0) contDiff_const
    (fun _ => left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (fun _ _ _ => rfl) hK hK
    (A.isMotionMap_id hP (left_mem_Icc.2 zero_le_one) hK) he] at he

namespace SubTube

variable {M : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) M} {T' : Knot.Tube L'} {ε : ℝ}
  {c : Fin M → Fin m} {δ p : Fin M → ℝ}

/-- **The map of a motion of the narrow tubes** is that of the motion in the big one. -/
theorem isMotionMap_push (h : IsSubTube T T' ε c δ p) {A : Theory.{0} R N} {τ : Type} [Fintype τ]
    {cmp : τ → Fin M} {dir : τ → ℝ} {P : τ → ℝ → ℂ} (hP : IsMotion cmp dir P)
    (hK : IsPlaced T' K cmp (fun a => P a 0) dir) (hK' : IsPlaced T' K' cmp (fun a => P a 1) dir)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d}
    (he : A.IsMotionMap cmp dir P T' 0 1 e) :
    A.IsMotionMap (fun a => c (cmp a)) (fun a => δ (cmp a) * dir a)
      (fun a s => place ε (δ (cmp a)) (p (cmp a)) (P a s)) T 0 1 e := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨φ, hφ, -⟩ := exists_isSchedule h2.2 h0 h1
  obtain ⟨D, hb, hD⟩ := exists_motionDiagram hP h2 hφ hK hK'
  obtain ⟨e₂, he₂⟩ := A.exists_isMotionMap (isMotion_push h hP) h0 h1 (isPlaced_push h hK)
    (isPlaced_push h hK')
  have := hasShape_push h hD
  rw [push_motionShape h hP h2.2 hφ.contDiff] at this
  rwa [← he _ h2 φ hφ D hb hD, he₂ _ h2 φ hφ D hb this]

end SubTube

end Lasagna

end
