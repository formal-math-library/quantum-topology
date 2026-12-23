/-
The linearised equation of complex surfaces does not depend on the coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEquation
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger

/-!
# The linearised equation of complex surfaces in other coordinates

Let an almost complex structure on a plane be given in two coordinates.  In the first ones it is
standard along the first axis, and in the second ones this complex surface is the graph of a
function.  A normal field that solves the linearised equation of the axis in the first coordinates
solves the linearised equation of the graph in the second ones.  This is the derivative of the
transformation law of the structure along the field.  The second derivatives of the change of
coordinates drop out, as they are symmetric.

## Main results

* `EmbeddedContact.fderiv_planeTerm`: the derivative of the term of the equation for graphs.
* `EmbeddedContact.fderiv_add_eq_fderiv_planeTerm`: **the linearised equation in other
  coordinates**.
-/

open Complex Function Metric Set
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

section Linear

variable {L J₀ : ℂ × ℂ →L[ℝ] ℂ × ℂ} {D M K : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {F E H : ℂ →L[ℝ] ℂ} {G : ℂ →L[ℝ] ℂ →L[ℝ] ℂ} {h₀ η₀ : ℂ}

/-- The linearised equation from the first derivatives `L`, `M`, `K`, `F`, `E`, `H` and the second
derivatives `D`, `G` of the data at one point. -/
private theorem equation_of_jets (hL : Injective L) (ha : ∀ x, J₀ (L x) = L (I • x))
    (hb : ∀ v, (L (v, 0)).2 = F (L (v, 0)).1) (hη : η₀ = (L (0, h₀)).2 - F (L (0, h₀)).1)
    (hD : ∀ x y, D x y = D y x) (hc : ∀ k x, L (M k x) + D k (I • x) = J₀ (D k x) + K (L k) (L x))
    (hd : ∀ v ξ, (D (v, 0) (ξ, 0)).2 = F (D (v, 0) (ξ, 0)).1 + G (L (v, 0)).1 (L (ξ, 0)).1)
    (he : ∀ v, E (L (v, 0)).1 = (L (0, H v)).2 + (D (v, 0) (0, h₀)).2 -
      (F (L (0, H v)).1 + F (D (v, 0) (0, h₀)).1 + G (L (v, 0)).1 (L (0, h₀)).1))
    (hf : ∀ ξ, M (ξ, 0) = 0) (hg : ∀ k x, I • M k x + M k (I • x) = 0)
    (hh : H 1 + I * H I = I * (M (0, h₀) (1, 0)).2) (X : ℂ) :
    (K (0, η₀) (X, F X) + J₀ (0, E X)).2 - F (K (0, η₀) (X, F X) + J₀ (0, E X)).1 =
      E (J₀ (X, F X)).1 := by
  let N : ℂ × ℂ →L[ℝ] ℂ := .snd ℝ ℂ ℂ - F.comp (.fst ℝ ℂ ℂ)
  have hN (w : ℂ × ℂ) : N w = w.2 - F w.1 := rfl
  have hN0 (v : ℂ) : N (L (v, 0)) = 0 := by rw [hN, hb, sub_self]
  -- every tangent vector of the surface comes from the first factor
  have hs (X : ℂ) : ∃ v, L (v, 0) = (X, F X) := by
    have h1 : Injective ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (L.comp (.inl ℝ ℂ ℂ))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 : (L (v, 0)).1 = 0 := hv
      have h3 : L (v, 0) = L 0 := Prod.ext (by rw [h2, map_zero]; rfl)
        (by rw [hb, h2, map_zero, map_zero]; rfl)
      exact congrArg Prod.fst (hL h3)
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 h1 X
    have hv' : (L (v, 0)).1 = X := hv
    exact ⟨v, Prod.ext hv' (by rw [hb, hv'])⟩
  have hJ (w : ℂ × ℂ) : N (J₀ w) = N (J₀ (0, N w)) := by
    obtain ⟨v, hv⟩ := hs w.1
    have h1 : w = L (v, 0) + (0, N w) := by rw [hv, hN]; ext <;> simp
    conv_lhs => rw [h1, map_add, map_add, ha, Prod.smul_mk, smul_zero, hN0, zero_add]
  obtain ⟨v, hv⟩ := hs X
  obtain ⟨ξ, hξ⟩ := hs (L (0, h₀)).1
  have hk : L (-ξ, h₀) = (0, η₀) := by
    have h1 : ((-ξ, h₀) : ℂ × ℂ) = (0, h₀) - (ξ, 0) := by simp
    rw [h1, map_sub, hξ, hη]
    ext <;> simp
  have hMk : M (-ξ, h₀) = M (0, h₀) := by
    have h1 : ((-ξ, h₀) : ℂ × ℂ) = (0, h₀) - (ξ, 0) := by simp
    rw [h1, map_sub, hf, sub_zero]
  have hDk (w : ℂ) : N (D (-ξ, h₀) (w, 0)) = E (L (w, 0)).1 - N (L (0, H w)) := by
    have h1 : ((-ξ, h₀) : ℂ × ℂ) = (0, h₀) - (ξ, 0) := by simp
    have h2 := hd w ξ
    rw [hξ] at h2
    rw [hD, h1, map_sub, map_sub, hN (D (w, 0) (ξ, 0)), h2, he, hN, hN]
    ring
  have hB (v : ℂ) : (M (0, h₀) (v, 0)).2 = H (I * v) - I * H v := by
    have h1 : (M (0, h₀) (1, 0)).2 = H I - I * H 1 := by
      linear_combination I * hh + ((M (0, h₀) (1, 0)).2 - H I) * I_mul_I
    have h2 : (M (0, h₀) (I, 0)).2 = -(I * (M (0, h₀) (1, 0)).2) := by
      simpa using congrArg Prod.snd (eq_neg_of_add_eq_zero_right (hg (0, h₀) (1, 0)))
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, v = a • (1 : ℂ) + b • I := ⟨v.re, v.im, by simp⟩
    have h4 : ((a • (1 : ℂ) + b • I, 0) : ℂ × ℂ) = a • (1, 0) + b • (I, 0) := by ext <;> simp
    have h5 : I * (a • (1 : ℂ) + b • I) = a • I - b • (1 : ℂ) := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, I_mul_I, mul_one, smul_neg, sub_eq_add_neg]
    rw [h4, h5, map_add, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, map_smul,
      map_smul, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, h2, h1]
    simp only [real_smul]
    linear_combination (b * H 1) * I_mul_I
  have h1 := congrArg N (hc (-ξ, h₀) (v, 0))
  rw [Prod.smul_mk, smul_zero, map_add, map_add, hk, hv, hMk, hDk, hJ, hDk, hv] at h1
  have h2 : N (L (M (0, h₀) (v, 0))) = N (L (0, H (I * v))) - N (L (0, I * H v)) := by
    have h3 : M (0, h₀) (v, 0) = ((M (0, h₀) (v, 0)).1, 0) + ((0, H (I * v)) - (0, I * H v)) := by
      rw [Prod.mk_sub_mk, ← hB]
      ext <;> simp
    rw [h3, map_add, map_add, hN0, zero_add, map_sub, map_sub]
  have h3 : N (J₀ (0, N (L (0, H v)))) = N (L (0, I * H v)) := by
    rw [← hJ, ha, Prod.smul_mk, smul_zero, smul_eq_mul]
  have h4 : J₀ (X, F X) = L (I * v, 0) := by rw [← hv, ha, Prod.smul_mk, smul_zero, smul_eq_mul]
  have h5 : ((0, E X - N (L (0, H v))) : ℂ × ℂ) = (0, E X) - (0, N (L (0, H v))) := by simp
  rw [h2, h5, map_sub, map_sub, h3, smul_eq_mul, ← h4] at h1
  rw [← hN, map_add]
  linear_combination -h1

end Linear

/-- The derivative of the term of the equation. -/
theorem fderiv_planeTerm {S : ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {S' : ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {q : ℂ × ℂ × ℂ} (hS : HasFDerivAt S S' q.1) (d : ℂ × ℂ × ℂ) :
    fderiv ℝ (fun q : ℂ × ℂ × ℂ => planeTerm (S q.1) q.2) q d =
      let a := S q.1 (1, q.2.1)
      let a' := S' d.1 (1, q.2.1) + S q.1 (0, d.2.1)
      d.2.1 + I * d.2.2 + I * (a'.2 - (a'.1.re * q.2.1 + a'.1.im * q.2.2) -
        (a.1.re * d.2.1 + a.1.im * d.2.2)) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2.1)
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) q := hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2.2)
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) q := hasFDerivAt_snd.snd
  have h3 := (hS.comp q hasFDerivAt_fst).clm_apply ((hasFDerivAt_const (1 : ℂ) q).prodMk h1)
  have h4 := (ofRealCLM.comp reCLM).hasFDerivAt.comp q h3.fst
  have h5 := (ofRealCLM.comp imCLM).hasFDerivAt.comp q h3.fst
  have h6 := (h1.add (h2.const_mul I)).add (((h3.snd.sub (h4.mul h1)).sub (h5.mul h2)).const_mul I)
  have h7 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => planeTerm (S q.1) q.2) _ q := h6
  rw [h7.fderiv]
  simp
  ring

/-- **The linearised equation of complex surfaces** does not depend on the coordinates: `h` solves
it in coordinates `Ψ` that are standard along the surface, `η` where the surface is a graph. -/
theorem fderiv_add_eq_fderiv_planeTerm {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    {J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hJ : ContDiffOn ℝ ∞ J W)
    (hJ2 : ∀ p ∈ W, ∀ x, J p (J p x) = -x) {Ψ : ℂ × ℂ → ℂ × ℂ} (hΨ : ContDiffOn ℝ ∞ Ψ (ball 0 1))
    (hΨW : MapsTo Ψ (ball 0 1) W)
    (hΨi : ∀ p ∈ ball (0 : ℂ × ℂ) 1, Injective (fderiv ℝ Ψ p))
    (hJ' : ContDiffOn ℝ ∞ J' (ball 0 1))
    (hΨJ : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ x, fderiv ℝ Ψ p (J' p x) = J (Ψ p) (fderiv ℝ Ψ p x))
    (h0 : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ x, J' (ζ, 0) x = I • x) {f h η : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfΨ : ∀ ζ ∈ ball (0 : ℂ) 1, (Ψ (ζ, 0)).1 ∈ U ∧
      (Ψ (ζ, 0)).2 = f (Ψ (ζ, 0)).1) (hh : ContDiffOn ℝ ∞ h (ball 0 1)) (hη : ContDiffOn ℝ ∞ η U)
    (hηh : ∀ ζ ∈ ball (0 : ℂ) 1, η (Ψ (ζ, 0)).1 = (fderiv ℝ Ψ (ζ, 0) (0, h ζ)).2 -
      fderiv ℝ f (Ψ (ζ, 0)).1 (fderiv ℝ Ψ (ζ, 0) (0, h ζ)).1)
    (heq : ∀ ζ ∈ ball (0 : ℂ) 1,
      wirtingerBar h ζ = I / 2 * (fderiv ℝ J' (ζ, 0) (0, h ζ) (1, 0)).2) :
    ∀ ζ ∈ ball (0 : ℂ) 1, let x := (Ψ (ζ, 0)).1
      fderiv ℝ η x 1 + I * fderiv ℝ η x I =
        fderiv ℝ (fun q : ℂ × ℂ × ℂ => planeTerm (J (x, q.1)) q.2)
          (f x, fderiv ℝ f x 1, fderiv ℝ f x I) (η x, fderiv ℝ η x 1, fderiv ℝ η x I) := by
  intro ζ hζ x
  have hd {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
      [NormedSpace ℝ V'] {g : V → V'} {S : Set V} (hS : IsOpen S) (hg : ContDiffOn ℝ ∞ g S) {p : V}
      (hp : p ∈ S) : HasFDerivAt g (fderiv ℝ g p) p ∧
        HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p := by
    have h1 := hg.contDiffAt (hS.mem_nhds hp)
    exact ⟨(h1.differentiableAt (by simp)).hasFDerivAt,
      ((h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt⟩
  have hp {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : ((ζ, 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 1 := by
    simpa [Prod.norm_def] using hζ
  have hι (ζ : ℂ) : HasFDerivAt (fun ζ : ℂ => ((ζ, 0) : ℂ × ℂ)) (.inl ℝ ℂ ℂ) ζ :=
    hasFDerivAt_prodMk_left ζ 0
  have hψ {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) := (hd isOpen_ball hΨ (hp hζ)).1.comp ζ (hι ζ)
  have hψ' {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) := (hd isOpen_ball hΨ (hp hζ)).2.comp ζ (hι ζ)
  have hb {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (v : ℂ) : (fderiv ℝ Ψ (ζ, 0) (v, 0)).2 =
      fderiv ℝ f (Ψ (ζ, 0)).1 (fderiv ℝ Ψ (ζ, 0) (v, 0)).1 := by
    have h1 := (hψ hζ).snd
    have h2 := (hd hU hf (hfΨ ζ hζ).1).1.comp ζ (hψ hζ).fst
    exact congrArg (· v) (h1.unique (h2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ) fun ζ hζ => (hfΨ ζ hζ).2)))
  have hx := (hfΨ ζ hζ).1
  have hpζ := hp hζ
  have hn {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) := isOpen_ball.mem_nhds hζ
  have hnp := isOpen_ball.mem_nhds hpζ
  -- the derivatives of the conditions
  have h1 (v ξ : ℂ) : (fderiv ℝ (fderiv ℝ Ψ) (ζ, 0) (v, 0) (ξ, 0)).2 =
      fderiv ℝ f x (fderiv ℝ (fderiv ℝ Ψ) (ζ, 0) (v, 0) (ξ, 0)).1 +
        fderiv ℝ (fderiv ℝ f) x (fderiv ℝ Ψ (ζ, 0) (v, 0)).1 (fderiv ℝ Ψ (ζ, 0) (ξ, 0)).1 := by
    have h2 := (hψ' hζ).clm_apply (hasFDerivAt_const ((ξ, 0) : ℂ × ℂ) ζ)
    have h3 := ((hd hU hf hx).2.comp ζ (hψ hζ).fst).clm_apply h2.fst
    have h4 := congrArg (· v) (h2.snd.unique (h3.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hn hζ) fun ζ hζ => hb hζ ξ)))
    simpa using h4
  have h2 (v : ℂ) : fderiv ℝ η x (fderiv ℝ Ψ (ζ, 0) (v, 0)).1 =
      (fderiv ℝ Ψ (ζ, 0) (0, fderiv ℝ h ζ v)).2 +
        (fderiv ℝ (fderiv ℝ Ψ) (ζ, 0) (v, 0) (0, h ζ)).2 -
      (fderiv ℝ f x (fderiv ℝ Ψ (ζ, 0) (0, fderiv ℝ h ζ v)).1 +
        fderiv ℝ f x (fderiv ℝ (fderiv ℝ Ψ) (ζ, 0) (v, 0) (0, h ζ)).1 +
        fderiv ℝ (fderiv ℝ f) x (fderiv ℝ Ψ (ζ, 0) (v, 0)).1
          (fderiv ℝ Ψ (ζ, 0) (0, h ζ)).1) := by
    have h2 := (hψ' hζ).clm_apply ((hasFDerivAt_prodMk_right (0 : ℂ) (h ζ)).comp ζ
      (hd isOpen_ball hh hζ).1)
    have h3 := ((hd hU hf hx).2.comp ζ (hψ hζ).fst).clm_apply h2.fst
    have h4 := congrArg (· v) (((hd hU hη hx).1.comp ζ (hψ hζ).fst).unique
      ((h2.snd.sub h3).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hn hζ) fun ζ hζ => hηh ζ hζ)))
    simpa using h4
  have h3 (k y : ℂ × ℂ) : fderiv ℝ Ψ (ζ, 0) (fderiv ℝ J' (ζ, 0) k y) +
      fderiv ℝ (fderiv ℝ Ψ) (ζ, 0) k (I • y) =
        J (Ψ (ζ, 0)) (fderiv ℝ (fderiv ℝ Ψ) (ζ, 0) k y) +
          fderiv ℝ J (Ψ (ζ, 0)) (fderiv ℝ Ψ (ζ, 0) k) (fderiv ℝ Ψ (ζ, 0) y) := by
    have h3 := (hd isOpen_ball hΨ hpζ).2.clm_apply
      ((hd isOpen_ball hJ' hpζ).1.clm_apply (hasFDerivAt_const y ((ζ, 0) : ℂ × ℂ)))
    have h4 := ((hd hW hJ (hΨW hpζ)).1.comp (ζ, 0) (hd isOpen_ball hΨ hpζ).1).clm_apply
      ((hd isOpen_ball hΨ hpζ).2.clm_apply (hasFDerivAt_const y ((ζ, 0) : ℂ × ℂ)))
    have h5 := congrArg (· k) (h3.unique (h4.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnp fun p hp => hΨJ p hp y)))
    simpa [h0 ζ hζ] using h5
  have h4 (k y : ℂ × ℂ) :
      I • fderiv ℝ J' (ζ, 0) k y + fderiv ℝ J' (ζ, 0) k (I • y) = 0 := by
    have h3 := (hd isOpen_ball hJ' hpζ).1.clm_apply
      ((hd isOpen_ball hJ' hpζ).1.clm_apply (hasFDerivAt_const y ((ζ, 0) : ℂ × ℂ)))
    have h5 := congrArg (· k) (h3.unique ((hasFDerivAt_const (-y)
      ((ζ, 0) : ℂ × ℂ)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnp fun p hp =>
        hΨi p hp (by rw [hΨJ p hp, hΨJ p hp, hJ2 _ (hΨW hp), map_neg]))))
    simpa [h0 ζ hζ] using h5
  have h5 (ξ : ℂ) : fderiv ℝ J' (ζ, 0) (ξ, 0) = 0 := by
    have h3 := (hd isOpen_ball hJ' hpζ).1.comp ζ (hι ζ)
    exact congrArg (· ξ) (h3.unique ((hasFDerivAt_const (J' (ζ, 0)) ζ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hn hζ) fun z hz => ContinuousLinearMap.ext fun y =>
        (h0 z hz y).trans (h0 ζ hζ y).symm)))
  have h6 : fderiv ℝ h ζ 1 + I * fderiv ℝ h ζ I =
      I * (fderiv ℝ J' (ζ, 0) (0, h ζ) (1, 0)).2 := by
    have h3 := heq ζ hζ
    rw [wirtingerBar] at h3
    linear_combination 2 * h3
  have h7 : IsSymmSndFDerivAt ℝ Ψ (ζ, 0) := (hΨ.contDiffAt hnp).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  have h8 := equation_of_jets (hΨi _ hpζ) (fun y => by rw [← hΨJ _ hpζ, h0 ζ hζ]) (hb hζ) (hηh ζ hζ)
    (fun y k => h7 y k) h3 h1 h2 h5 h4 h6 1
  -- the derivative of the term
  have hΨx : Ψ (ζ, 0) = (x, f x) := Prod.ext rfl (hfΨ ζ hζ).2
  have hJx := (hd hW hJ (hΨW hpζ)).1
  rw [hΨx] at h8 hJx
  have h9 := fderiv_planeTerm (q := (f x, fderiv ℝ f x 1, fderiv ℝ f x I))
    (hJx.comp (f x) (hasFDerivAt_prodMk_right x (f x))) (η x, fderiv ℝ η x 1, fderiv ℝ η x I)
  have h10 (A : ℂ →L[ℝ] ℂ) (z : ℂ) : A z = z.re * A 1 + z.im * A I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I by simp, map_add, map_smul, map_smul]
    simp
  have h11 (F E : ℂ →L[ℝ] ℂ) (a a' : ℂ × ℂ) (h : a'.2 - F a'.1 = E a.1) :
      E 1 + I * E I = E 1 + I * E I + I * (a'.2 - (a'.1.re * F 1 + a'.1.im * F I) -
        (a.1.re * E 1 + a.1.im * E I)) := by
    rw [← h10, ← h10, h, sub_self, mul_zero, add_zero]
  exact (h11 _ _ _ _ h8).trans h9.symm

end EmbeddedContact
