/-
The linear part of the equation of complex surfaces near a cylinder.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalStructure

/-!
# Complex surfaces near a cylinder, in moving frames

The planes near the tangent planes of a cylinder over a closed orbit that are complex lines for an
almost complex structure are the solutions of an equation.  The structure is taken in frames that
depend on the point of the normal disc.  Where the frame and the structure are near those of the
cylinder, the derivative of the equation is determined by the derivative of the structure.

## Main definitions

* `EmbeddedContact.cylinderFrame`: the frames along a cylinder.
* `EmbeddedContact.framedTerm`: the term of the equation.

## Main results

* `EmbeddedContact.exists_forall_norm_fderiv_framedTerm_sub_le`: its derivative near a cylinder.
-/

open Complex Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace EmbeddedContact

/-- The map `(a, b) ↦ (c a, u b)`, where the first number is a point of the plane. -/
def cylinderFrame (c u : ℂ) : ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  (reCLM.comp (c • .fst ℝ ℂ ℂ)).prod ((imCLM.comp (c • .fst ℝ ℂ ℂ)).prod (u • .snd ℝ ℂ ℂ))

theorem cylinderFrame_apply (c u : ℂ) (w : ℂ × ℂ) :
    cylinderFrame c u w = ((c * w.1).re, (c * w.1).im, u * w.2) := rfl

/-- The term of the equation for planes for the structure `K` in the frame `G`. -/
def framedTerm (x : (ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × ℂ × ℂ) : ℂ :=
  planeTerm (x.1.inverse.comp (x.2.1.comp x.1)) x.2.2

theorem isInvertible_cylinderFrame {c u : ℂ} (hc : c ≠ 0) (hu : u ≠ 0) :
    (cylinderFrame c u).IsInvertible ∧
      ∀ x : ℝ × ℝ × ℂ, ((cylinderFrame c u).inverse x).2 = u⁻¹ * x.2.2 := by
  have h0 : Function.Injective (cylinderFrame c u) :=
    (injective_iff_map_eq_zero _).2 fun w hw => by
      rw [cylinderFrame_apply, Prod.ext_iff, Prod.ext_iff] at hw
      exact Prod.ext ((mul_eq_zero.1 (Complex.ext hw.1 hw.2.1)).resolve_left hc)
        ((mul_eq_zero.1 hw.2.2).resolve_left hu)
  have h1 : (cylinderFrame c u).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ h0
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv, rfl⟩
  refine ⟨h1, fun x => ?_⟩
  obtain ⟨w, rfl⟩ := h1.surjective x
  rw [h1.inverse_apply_self, cylinderFrame_apply, inv_mul_cancel_left₀ hu]

theorem contDiffAt_framedTerm {x : (ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × ℂ × ℂ}
    (hx : x.1.IsInvertible) : ContDiffAt ℝ ∞ framedTerm x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : (ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × ℂ × ℂ =>
      x.1.inverse) x := hx.contDiffAt_map_inverse.comp x contDiffAt_fst
  exact contDiff_planeTerm.contDiffAt.comp x ((h1.clm_comp (contDiffAt_snd.fst.clm_comp
    contDiffAt_fst)).prodMk contDiffAt_snd.snd)

/-- The derivative of this term in the structure. -/
private theorem fderiv_framedTerm {G : ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hG : G.IsInvertible)
    (K D : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) :
    fderiv ℝ framedTerm (G, K, 0) (0, D, 0) = I * (G.inverse (D (G (1, 0)))).2 := by
  have h1 : HasFDerivAt (fun K => framedTerm (G, K, 0)) _ K :=
    HasFDerivAt.comp (f := fun K => (G, K, (0 : ℂ × ℂ))) K
      ((contDiffAt_framedTerm (x := (G, K, 0)) hG).differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_const G K).prodMk ((hasFDerivAt_id K).prodMk (hasFDerivAt_const 0 K)))
  let L : (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) →L[ℝ] ℂ := I • (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (G.inverse.comp (ContinuousLinearMap.apply ℝ _ (G (1, 0))))
  have h2 : (fun K => framedTerm (G, K, 0)) = L := by
    funext K
    simp [framedTerm, planeTerm, L]
  rw [h2] at h1
  exact (DFunLike.congr_fun (h1.unique L.hasFDerivAt) D)

/-- The derivative of an almost complex structure near the standard one commutes with `i` up to the
sign. -/
private theorem norm_fderiv_structure_sub_le {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {q : ℝ × ℂ}
    {ε : ℝ} (hK : DifferentiableAt ℝ K q) (hKK : ∀ᶠ q in 𝓝 q, ∀ x, K q (K q x) = -x)
    {K₀ : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK₀ : ∀ x, K₀ x = (-x.2.1, x.1, I * x.2.2))
    (hε : ‖K q - K₀‖ ≤ ε) (a : ℝ × ℂ) : ‖(fderiv ℝ K q a (1, 0, 0)).2.2 -
      I * (fderiv ℝ K q a (0, 1, 0)).2.2‖ ≤ 2 * ε * ‖fderiv ℝ K q a‖ := by
  set D := fderiv ℝ K q a with hD
  have h0 : ‖((0 : ℝ), (1 : ℝ), (0 : ℂ))‖ = 1 := by simp
  have h1 : D (K q (0, 1, 0)) + K q (D (0, 1, 0)) = 0 := by
    have h2 := hK.hasFDerivAt.clm_apply (hK.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℂ) q))
    have h3 := (h2.unique ((hasFDerivAt_const (-(0, 1, 0)) q).congr_of_eventuallyEq
      (hKK.mono fun q h => h (0, 1, 0))))
    simpa [add_comm] using DFunLike.congr_fun h3 a
  have h2 : D (1, 0, 0) = K₀ (D (0, 1, 0)) + ((K q - K₀) (D (0, 1, 0)) +
      D ((K q - K₀) (0, 1, 0))) := by
    have h3 : K₀ (0, 1, 0) = -(1, 0, 0) := by simp [hK₀]
    rw [sub_apply, sub_apply, h3, map_sub, map_neg]
    linear_combination (norm := module) -h1
  have h3 : (D (1, 0, 0)).2.2 - I * (D (0, 1, 0)).2.2 =
      ((K q - K₀) (D (0, 1, 0)) + D ((K q - K₀) (0, 1, 0))).2.2 := by
    rw [h2, hK₀]
    simp
  rw [h3]
  refine ((norm_snd_le _).trans (norm_snd_le _)).trans ((norm_add_le _ _).trans ?_)
  have h4 := (K q - K₀).le_of_opNorm_le hε (D (0, 1, 0))
  have h5 := D.le_opNorm (0, 1, 0)
  have h6 := D.le_opNorm ((K q - K₀) (0, 1, 0))
  have h7 := (K q - K₀).le_of_opNorm_le hε (0, 1, 0)
  rw [h0, mul_one] at h5 h7
  have hε0 := (norm_nonneg _).trans hε
  nlinarith [norm_nonneg D, mul_le_mul_of_nonneg_left h5 hε0,
    mul_le_mul_of_nonneg_left h7 (norm_nonneg D)]

/-- The derivative of the term in the structure, for a derivative that commutes with `i` up to the
sign. -/
private theorem norm_fderiv_framedTerm_sub_le {c u : ℂ} (hc : c ≠ 0) (hu : ‖u‖ = 1)
    (K D : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) :
    ‖fderiv ℝ framedTerm (cylinderFrame c u, K, 0) (0, D, 0) +
      conj c * u⁻¹ * (D (0, 1, 0)).2.2‖ ≤
        ‖c‖ * ‖(D (1, 0, 0)).2.2 - I * (D (0, 1, 0)).2.2‖ := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
  obtain ⟨hL, hLi⟩ := isInvertible_cylinderFrame hc hu0
  have h1 : cylinderFrame c u (1, 0) = c.re • (1, 0, 0) + c.im • (0, 1, 0) := by
    rw [cylinderFrame_apply]
    simp
  have h2 : fderiv ℝ framedTerm (cylinderFrame c u, K, 0) (0, D, 0) +
      conj c * u⁻¹ * (D (0, 1, 0)).2.2 =
        I * u⁻¹ * c.re * ((D (1, 0, 0)).2.2 - I * (D (0, 1, 0)).2.2) := by
    have h3 : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
    rw [fderiv_framedTerm hL, hLi, h1, map_add, map_smul, map_smul, h3]
    simp only [Prod.snd_add, Prod.smul_snd, real_smul]
    linear_combination (u⁻¹ * c.re * (D (0, 1, 0)).2.2) * I_mul_I
  rw [h2, norm_mul, norm_mul, norm_mul, norm_I, norm_inv, hu, inv_one, one_mul, one_mul]
  gcongr
  exact (norm_real _).trans_le (abs_re_le_norm c)

/-- The derivative of a structure along the normal discs. -/
private theorem norm_snd_snd_sub_le {c u : ℂ} {G : ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    {B : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {C δ : ℝ} (hC : 0 ≤ C) (hB : ‖B‖ ≤ C)
    (hG : ‖G - cylinderFrame c u‖ ≤ δ) (h : ℂ) :
    ‖(B (0, u * h) (0, 1, 0)).2.2 - (B (G (0, h)).2 (0, 1, 0)).2.2‖ ≤ C * (δ * ‖h‖) := by
  have h1 : ‖(0, u * h) - (G (0, h)).2‖ ≤ δ * ‖h‖ := by
    have h2 : (0, u * h) - (G (0, h)).2 = -((G - cylinderFrame c u) (0, h)).2 := by
      rw [sub_apply, cylinderFrame_apply]
      simp
    rw [h2, norm_neg]
    refine (norm_snd_le _).trans ((ContinuousLinearMap.le_of_opNorm_le _ hG _).trans_eq ?_)
    simp
  have h2 : ‖B ((0, u * h) - (G (0, h)).2)‖ ≤ C * (δ * ‖h‖) :=
    (B.le_of_opNorm_le hB _).trans (mul_le_mul_of_nonneg_left h1 hC)
  have h3 := ContinuousLinearMap.le_of_opNorm_le _ h2 (0, 1, 0)
  rw [map_sub] at h3
  refine ((norm_snd_le _).trans (norm_snd_le _)).trans (h3.trans_eq ?_)
  simp

/-- The derivative of the equation in moving frames is near its limit. -/
private theorem exists_norm_fderiv_comp_framedTerm_sub_le {L : ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hL : L.IsInvertible) (K₀ : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Q : ℂ → ℝ × ℂ) (G : ℂ → ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ)
      (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (R : ℂ × ℂ × ℂ → ℂ) (q : ℂ × ℂ × ℂ), ‖q.2‖ < δ →
      HasFDerivAt Q ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp ((G q.1).comp (.inr ℝ ℂ ℂ))) q.1 →
      DifferentiableAt ℝ G q.1 → ‖fderiv ℝ G q.1‖ ≤ C → ‖G q.1 - L‖ < δ →
      DifferentiableAt ℝ K (Q q.1) → ‖fderiv ℝ K (Q q.1)‖ ≤ C → ‖K (Q q.1) - K₀‖ < δ →
      R =ᶠ[𝓝 q] (fun p => framedTerm (G p.1, K (Q p.1), p.2)) → ∀ (h : ℂ) (P : ℂ × ℂ),
        let D := fderiv ℝ K (Q q.1) (G q.1 (0, h)).2
        ‖D‖ ≤ C * (‖L‖ + 1) * ‖h‖ ∧
          ‖fderiv ℝ R q (h, P) - fderiv ℝ framedTerm (L, K₀, 0) (fderiv ℝ G q.1 h, D, P)‖ ≤
            ε * (‖h‖ + ‖P‖) := by
  set x₀ : (ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × ℂ × ℂ := (L, K₀, 0)
  have hΦ : ContDiffAt ℝ ∞ framedTerm x₀ := contDiffAt_framedTerm hL
  set M := C + C * (‖L‖ + 1) + 1
  have hM : 0 < M := by positivity
  have h1 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ framedTerm x :=
    ((hΦ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun q hq =>
      hq.differentiableAt (by simp)
  have h2 : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ framedTerm x - fderiv ℝ framedTerm x₀‖ < ε / M := by
    simpa [dist_eq_norm] using (hΦ.fderiv_right (m := ∞) le_rfl).continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε / M))
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨min δ 1, lt_min hδ one_pos, fun Q G K R q hq hQ hG hGC hGL hK hKC hKK₀ hR h P => ?_⟩
  intro D
  obtain ⟨h4, h5⟩ := h3 (y := (G q.1, K (Q q.1), q.2)) ((by
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    exact max_lt hGL (max_lt hKK₀ hq) : _ < min δ 1).trans_le (min_le_left _ _))
  have hD : ‖D‖ ≤ C * (‖L‖ + 1) * ‖h‖ := by
    have h6 : ‖G q.1‖ ≤ ‖L‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' (G q.1) L, hGL.trans_le (min_le_right δ 1)]
    have h7 : ‖(G q.1 (0, h)).2‖ ≤ (‖L‖ + 1) * ‖h‖ :=
      (norm_snd_le _).trans (((G q.1).le_of_opNorm_le h6 (0, h)).trans_eq (by simp))
    rw [mul_assoc]
    exact ((fderiv ℝ K (Q q.1)).le_of_opNorm_le hKC _).trans (mul_le_mul_of_nonneg_left h7 hC)
  have hder : fderiv ℝ R q (h, P) =
      fderiv ℝ framedTerm (G q.1, K (Q q.1), q.2) (fderiv ℝ G q.1 h, D, P) := by
    have h6 : HasFDerivAt (fun p : ℂ × ℂ × ℂ => G p.1) _ q :=
      hG.hasFDerivAt.comp q hasFDerivAt_fst
    have h7 : HasFDerivAt (fun p : ℂ × ℂ × ℂ => K (Q p.1)) _ q :=
      HasFDerivAt.comp (g := K) q hK.hasFDerivAt (hQ.comp q hasFDerivAt_fst)
    have h8 := HasFDerivAt.comp (g := framedTerm) (f := fun p => (G p.1, K (Q p.1), p.2)) q
      h4.hasFDerivAt (h6.prodMk (h7.prodMk hasFDerivAt_snd))
    exact DFunLike.congr_fun (h8.congr_of_eventuallyEq hR).fderiv (h, P)
  have hn : ‖(fderiv ℝ G q.1 h, D, P)‖ ≤ M * (‖h‖ + ‖P‖) := by
    have h7 := (fderiv ℝ G q.1).le_of_opNorm_le hGC h
    have h8 := norm_nonneg h
    have h9 := norm_nonneg P
    have h10 : 0 ≤ C * (‖L‖ + 1) := by positivity
    have h11 : M * (‖h‖ + ‖P‖) = C * ‖h‖ + C * (‖L‖ + 1) * ‖h‖ + ‖h‖ + C * ‖P‖ +
        C * (‖L‖ + 1) * ‖P‖ + ‖P‖ := by
      simp only [M]
      ring
    have h12 := mul_nonneg hC h8
    have h13 := mul_nonneg hC h9
    have h14 := mul_nonneg h10 h8
    have h15 := mul_nonneg h10 h9
    rw [h11]
    exact norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨hD, ?_⟩
  rw [hder]
  refine (ContinuousLinearMap.le_of_opNorm_le _ h5.le (fderiv ℝ G q.1 h, D, P)).trans
    ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']

/-- **The linear part of the equation** near the cylinder over an orbit. -/
theorem exists_forall_norm_fderiv_framedTerm_sub_le {c u : ℂ} (hc : c ≠ 0) (hu : ‖u‖ = 1)
    {K₀ : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK₀ : ∀ x, K₀ x = (-x.2.1, x.1, I * x.2.2)) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) : ∃ δ > 0, ∀ (Q : ℂ → ℝ × ℂ) (G : ℂ → ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ)
      (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (R : ℂ × ℂ × ℂ → ℂ) (q : ℂ × ℂ × ℂ), ‖q.2‖ < δ →
      HasFDerivAt Q ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp ((G q.1).comp (.inr ℝ ℂ ℂ))) q.1 →
      DifferentiableAt ℝ G q.1 → ‖fderiv ℝ G q.1‖ ≤ C → ‖G q.1 - cylinderFrame c u‖ < δ →
      DifferentiableAt ℝ K (Q q.1) → ‖fderiv ℝ K (Q q.1)‖ ≤ C → ‖K (Q q.1) - K₀‖ < δ →
      (∀ᶠ p in 𝓝 (Q q.1), ∀ x, K p (K p x) = -x) →
      R =ᶠ[𝓝 q] (fun p => framedTerm (G p.1, K (Q p.1), p.2)) → ∀ (h : ℂ) (P : ℂ × ℂ),
        let T := (fderiv ℝ K (Q q.1) (0, u * h) (0, 1, 0)).2.2
        ‖fderiv ℝ R q (h, P) - (fderiv ℝ framedTerm (cylinderFrame c u, K₀, 0)
          (fderiv ℝ G q.1 h, 0, P) - conj c * u⁻¹ * T)‖ ≤ ε * (‖h‖ + ‖P‖) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
  set L := cylinderFrame c u
  obtain ⟨δ, hδ, h1⟩ := exists_norm_fderiv_comp_framedTerm_sub_le
    (isInvertible_cylinderFrame hc hu0).1 K₀ hC (half_pos hε)
  set B := ‖c‖ * (2 * (C * (‖L‖ + 1)) + C)
  have hB : 0 ≤ B := by positivity
  refine ⟨min δ (ε / 2 / (B + 1)), by positivity, fun Q G K R q hq hQ hG hGC hGL hK hKC hKK₀ hKK hR
    h P => ?_⟩
  set δ' := min δ (ε / 2 / (B + 1))
  have hδ0 : 0 ≤ δ' := (norm_nonneg _).trans hq.le
  have hδB : B * δ' ≤ ε / 2 := by
    have h4 : δ' ≤ ε / 2 / (B + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  obtain ⟨hD, h2⟩ := h1 Q G K R q (hq.trans_le (min_le_left _ _)) hQ hG hGC
    (hGL.trans_le (min_le_left _ _)) hK hKC (hKK₀.trans_le (min_le_left _ _)) hR h P
  have h3 := norm_fderiv_structure_sub_le hK hKK hK₀ hKK₀.le (G q.1 (0, h)).2
  have h5 := norm_snd_snd_sub_le hC hKC hGL.le h
  set D := fderiv ℝ K (Q q.1) (G q.1 (0, h)).2
  have h4 := norm_fderiv_framedTerm_sub_le hc hu K₀ D
  have h6 : (fderiv ℝ G q.1 h, D, P) = (fderiv ℝ G q.1 h, 0, P) + (0, D, 0) := by simp
  rw [h6, map_add] at h2
  intro T
  set W := fderiv ℝ framedTerm (L, K₀, 0) (fderiv ℝ G q.1 h, 0, P)
  set V := fderiv ℝ framedTerm (L, K₀, 0) (0, D, 0)
  have h7 : fderiv ℝ R q (h, P) - (W - conj c * u⁻¹ * T) = (fderiv ℝ R q (h, P) - (W + V)) +
      (V + conj c * u⁻¹ * (D (0, 1, 0)).2.2 + conj c * u⁻¹ * (T - (D (0, 1, 0)).2.2)) := by ring
  have h8 : ‖conj c * u⁻¹ * (T - (D (0, 1, 0)).2.2)‖ ≤ ‖c‖ * (C * (δ' * ‖h‖)) := by
    rw [norm_mul, norm_mul, norm_inv, hu, inv_one, mul_one, norm_conj]
    exact mul_le_mul_of_nonneg_left h5 (norm_nonneg c)
  have h9 : ‖c‖ * (2 * δ' * (C * (‖L‖ + 1) * ‖h‖)) + ‖c‖ * (C * (δ' * ‖h‖)) = B * δ' * ‖h‖ := by
    simp only [B]
    ring
  rw [h7]
  refine (norm_add_le _ _).trans ((add_le_add h2 ((norm_add_le _ _).trans (add_le_add (h4.trans
    (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hD (by positivity)))
      (norm_nonneg c))) h8))).trans ?_)
  rw [h9]
  have h10 := mul_le_mul_of_nonneg_right hδB (norm_nonneg h)
  nlinarith [norm_nonneg P]

end EmbeddedContact
