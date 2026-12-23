/-
Two maps of the plane that agree on sets reaching a large circle turn equally between their points.
-/
import Canon.Lemmas.Analysis.PlaneSecant.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.UnitInterval

/-!
# Turning between fixed points

Let `G` and `T` be injective maps of the plane that agree on an open set `U`, where `T` has a
positive Jacobian everywhere and `G` on a connected open set `W ⊇ U`, off which it is only
continuous.  Logarithms of the linear parts of their derivatives differ by a locally constant
multiple of `2πi` on `U`.  The difference is the same at two points `x`, `y` of `U` when connected
parts of `U` through them reach a circle `|z| = R` and a path from `x` to `y` and its image under
`T⁻¹ G` stay inside that circle: secants from points inside to a point of the circle turn by less
than half a turn.

This takes the place of the turning number of embedded arcs with fixed ends.

## Main results

* `PlaneSecant.log_linearPart_sub_eq`: the differences agree.
-/

open Set Filter Function Topology
open scoped Real ComplexConjugate unitInterval

noncomputable section

namespace PlaneSecant

/-- Vectors to a point of a circle from two points inside it make less than a half turn. -/
theorem sub_div_sub_mem_slitPlane {P a c : ℂ} (ha : ‖a‖ < ‖P‖) (hc : ‖c‖ < ‖P‖) :
    (P - c) / (P - a) ∈ Complex.slitPlane := by
  have key : ∀ z : ℂ, ‖z‖ < ‖P‖ → 0 < ((P - z) * conj P).re := by
    intro z hz
    have h1 : (z * conj P).re ≤ ‖z‖ * ‖P‖ :=
      (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
    have h2 : (P * conj P).re = ‖P‖ * ‖P‖ := by
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq]
    rw [sub_mul, Complex.sub_re]
    nlinarith [norm_nonneg z]
  refine Complex.mem_slitPlane_iff.2 (Classical.byContradiction fun h => ?_)
  simp only [not_or, not_lt, not_not] at h
  have hr : (P - c) / (P - a) = (((P - c) / (P - a)).re : ℂ) := Complex.ext rfl (by simp [h.2])
  have hne : P - a ≠ 0 := fun e => by
    have := key a ha
    rw [e] at this
    simp at this
  have hm := congrArg (fun z => (z * conj P).re) ((div_eq_iff hne).1 hr)
  simp only [mul_assoc, Complex.re_ofReal_mul] at hm
  nlinarith [key a ha, key c hc, h.1]

/-- An injective map with positive Jacobian is an open embedding. -/
theorem isOpenEmbedding_of_det_pos {T : ℂ → ℂ} (hT : ContDiff ℝ 1 T) (hinj : Injective T)
    (hpos : ∀ a, 0 < (fderiv ℝ T a).det) : IsOpenEmbedding T := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hT.continuous hinj
    (IsOpenMap.of_nhds_le fun a => ?_)
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ T a : ℂ →ₗ[ℝ] ℂ)
    (by
      have hu : IsUnit (fderiv ℝ T a : ℂ →ₗ[ℝ] ℂ) :=
        LinearMap.isUnit_iff_isUnit_det _ |>.2 (isUnit_iff_ne_zero.2 (hpos a).ne')
      exact (Module.End.isUnit_iff _).1 hu)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt T (e : ℂ →L[ℝ] ℂ) a := by
    have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ T a := ContinuousLinearMap.ext fun v => rfl
    rw [he]
    exact (hT.contDiffAt (x := a)).hasStrictFDerivAt one_ne_zero
  exact hs.map_nhds_eq_of_equiv.ge

/-- **Turning between fixed points.**  The difference of the logarithms of the linear parts is
the same at `x` and at `y`. -/
theorem log_linearPart_sub_eq {G T : ℂ → ℂ} {W : Set ℂ} (hG : Continuous G) (hGi : Injective G)
    (hW : IsOpen W) (hWc : IsPreconnected W) (hGW : ContDiffOn ℝ 1 G W)
    (hGp : ∀ a ∈ W, 0 < (fderiv ℝ G a).det) (hT : ContDiff ℝ 1 T) (hTi : Injective T)
    (hTp : ∀ a, 0 < (fderiv ℝ T a).det) {lG lT : ℂ → ℂ} (hlG : ContinuousOn lG W)
    (hlGe : ∀ a ∈ W, Complex.exp (lG a) = Complex.linearPart (fderiv ℝ G a)) (hlT : Continuous lT)
    (hlTe : ∀ a, Complex.exp (lT a) = Complex.linearPart (fderiv ℝ T a))
    {U : Set ℂ} (hU : IsOpen U) (hUW : U ⊆ W) (hGT : EqOn G T U) {x y Q P : ℂ} {R : ℝ}
    {Cx Cy : Set ℂ} (hCx : IsPreconnected Cx) (hCxU : Cx ⊆ U) (hx : x ∈ Cx) (hQ : Q ∈ Cx)
    (hQR : ‖Q‖ = R) (hCy : IsPreconnected Cy) (hCyU : Cy ⊆ U) (hy : y ∈ Cy) (hP : P ∈ Cy)
    (hPR : ‖P‖ = R) {γ : I → ℂ} (hγ : Continuous γ) (hγ0 : γ 0 = x) (hγ1 : γ 1 = y)
    (hγR : ∀ t, ‖γ t‖ < R) (hTG : ∀ t, ∃ c, ‖c‖ < R ∧ T c = G (γ t)) :
    lG x - lT x = lG y - lT y := by
  have hxW : x ∈ W := hUW (hCxU hx)
  obtain ⟨ΛG, kG, hkG, hkGe, hcG, heG, hsG, hdG⟩ := exists_log hG hGi hW hGW hGp ⟨x, hxW⟩
  obtain ⟨ΛT, kT, hkT', hkTe', hcT, heT, hsT, hdT'⟩ := exists_log hT.continuous hTi isOpen_univ
    hT.contDiffOn (fun a _ => hTp a) univ_nonempty
  have hkT : Continuous kT := continuousOn_univ.1 hkT'
  have hkTe := fun a => hkTe' a (mem_univ a)
  have hdT := fun a => hdT' a (mem_univ a)
  -- any two logarithms differ by constants
  have hG' : ∀ a ∈ W, lG a = kG a + (lG x - kG x) := fun a ha => by
    have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 hWc
    exact eq_of_exp_eq (f := fun a : W => lG a) (g := fun a : W => kG a + (lG x - kG x))
      (continuousOn_iff_continuous_domRestrict.1 hlG)
      ((continuousOn_iff_continuous_domRestrict.1 hkG).add continuous_const) (fun b => by
        rw [Complex.exp_add, Complex.exp_sub, hlGe _ b.2, hlGe _ hxW, hkGe _ b.2, hkGe _ hxW,
          div_self (Complex.linearPart_ne_zero_of_det_pos (hGp x hxW)), mul_one])
      ⟨x, hxW⟩ (by ring) ⟨a, ha⟩
  have hT' : ∀ a, lT a = kT a + (lT 0 - kT 0) := fun a =>
    eq_of_exp_eq (g := fun a => kT a + (lT 0 - kT 0)) hlT (hkT.add continuous_const) (fun b => by
      rw [Complex.exp_add, Complex.exp_sub, hlTe, hlTe, hkTe, hkTe,
        div_self (Complex.linearPart_ne_zero_of_det_pos (hTp 0)), mul_one]) 0 (by ring) a
  suffices h : kG x - kT x = kG y - kT y by
    rw [hG' y (hUW (hCyU hy)), hT' x, hT' y]
    linear_combination h
  set D : ℂ → ℂ → ℂ := fun a b => if b = a then kG a - kT a else ΛG a b - ΛT a b with hD
  have hfd : ∀ a ∈ U, fderiv ℝ G a = fderiv ℝ T a := fun a ha =>
    (hGT.eventuallyEq_of_mem (hU.mem_nhds ha)).fderiv_eq
  -- from a fixed point the difference is constant on connected fixed sets
  have hconst : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ U → ∀ a ∈ U, ∀ b ∈ C, ∀ b' ∈ C,
      D a b = D a b' := by
    intro C hC hCU a ha b hb b' hb'
    have hne : IsOpen {c : ℂ | c ≠ a} := isOpen_ne
    have hcont : Continuous (D a) := by
      refine continuous_iff_continuousAt.2 fun c => ?_
      rcases eq_or_ne c a with rfl | hca
      · refine continuousAt_update_same.2 ?_ |>.congr (Eventually.of_forall fun b => ?_)
          (f := update (fun b => ΛG c b - ΛT c b) c (kG c - kT c))
        · refine ((hdG c (hUW ha)).sub (hdT c)).congr fun b => ?_
          simp only [bend, hfd c ha]
          ring
        · simp [D, update_apply]
      · refine ContinuousAt.congr ?_
          ((hne.eventually_mem hca).mono fun b hb => (if_neg hb).symm)
        have hop : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
        exact ((hcG.continuousAt (hop.mem_nhds (Ne.symm hca))).comp
          (f := fun b => (a, b)) (by fun_prop)).sub
          ((hcT.continuousAt (hop.mem_nhds (Ne.symm hca))).comp
            (f := fun b => (a, b)) (by fun_prop))
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
    have hexp : ∀ c ∈ C, Complex.exp (D a c) = 1 := fun c hc => by
      by_cases h : c = a
      · simp [D, h, Complex.exp_sub, hkGe a (hUW ha), hkTe, hfd a ha,
          div_self (Complex.linearPart_ne_zero_of_det_pos (hTp a))]
      · rw [hD]
        simp only [if_neg h, Complex.exp_sub, heG a c (Ne.symm h), heT a c (Ne.symm h),
          hGT (hCU hc), hGT ha]
        exact div_self (div_ne_zero (sub_ne_zero.2 fun e => h (hTi e)) (sub_ne_zero.2 h))
    exact eq_of_exp_eq (f := fun c : C => D a c) (g := fun _ => D a b')
      (hcont.comp continuous_subtype_val) continuous_const
      (fun c => (hexp c c.2).trans (hexp b' hb').symm) ⟨b', hb'⟩ rfl ⟨b, hb⟩
  have hsymm : ∀ a b, a ≠ b → D a b = D b a := fun a b hab => by
    simp only [D, if_neg hab, if_neg (Ne.symm hab), hsG a b hab, hsT a b hab]
  have hxU := hCxU hx
  have hyU := hCyU hy
  have hxR : ‖x‖ < R := hγ0 ▸ hγR 0
  have hyR : ‖y‖ < R := hγ1 ▸ hγR 1
  -- seen from a point of the circle nothing turns along the path
  have hfar : ∀ Z ∈ U, ‖Z‖ = R → D Z x = D Z y := by
    intro Z hZ hZR
    have hemb := isOpenEmbedding_of_det_pos hT hTi hTp
    choose c hcR hc using hTG
    have hcc : Continuous c := hemb.isInducing.continuous_iff.2
      ((hG.comp hγ).congr fun t => (hc t).symm)
    have hneZ : ∀ w : ℂ, ‖w‖ < R → w ≠ Z := fun w hw e => absurd (e ▸ hw) (by simp [hZR])
    have hop : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    have hL : ∀ {Λ : ℂ → ℂ → ℂ}, ContinuousOn (uncurry Λ) {p | p.1 ≠ p.2} → ∀ {w : I → ℂ},
        Continuous w → (∀ t, ‖w t‖ < R) → Continuous fun t => Λ Z (w t) := fun {Λ} hΛ w hw hwR =>
      hΛ.comp_continuous (f := fun t => (Z, w t)) (continuous_const.prodMk hw)
        fun t => (hneZ _ (hwR t)).symm
    have hslit : ∀ t, (Z - c t) / (Z - γ t) ∈ Complex.slitPlane := fun t =>
      sub_div_sub_mem_slitPlane (hZR.symm ▸ hγR t) (hZR.symm ▸ hcR t)
    have hk := eq_of_exp_eq (A := I) (f := fun t => ΛG Z (γ t) - ΛT Z (γ t))
      (g := fun t => ΛT Z (c t) - ΛT Z (γ t) + Complex.log ((Z - c t) / (Z - γ t)) +
        ((ΛG Z (γ 0) - ΛT Z (γ 0)) - (ΛT Z (c 0) - ΛT Z (γ 0) +
          Complex.log ((Z - c 0) / (Z - γ 0)))))
      ((hL hcG hγ hγR).sub (hL hcT hγ hγR))
      ((((hL hcT hcc hcR).sub (hL hcT hγ hγR)).add
        (((continuous_const.sub hcc).div (continuous_const.sub hγ) fun t =>
          sub_ne_zero.2 (hneZ _ (hγR t)).symm).clog hslit)).add continuous_const)
      (fun t => ?_) 0 (by ring)
    · have hfix : ∀ {t} {w : ℂ}, γ t = w → w ∈ U → c t = w := fun {t w} h hw =>
        hTi (by rw [hc, h, hGT hw])
      have h0 := hk 1
      simp only [hγ0, hγ1, hfix hγ0 hxU, hfix hγ1 hyU,
        div_self (sub_ne_zero.2 (hneZ x hxR).symm), div_self (sub_ne_zero.2 (hneZ y hyR).symm),
        Complex.log_one] at h0
      simp only [D, if_neg (hneZ x hxR), if_neg (hneZ y hyR)]
      linear_combination -h0
    · have key : ∀ t, Complex.exp (ΛG Z (γ t) - ΛT Z (γ t)) = Complex.exp (ΛT Z (c t) -
          ΛT Z (γ t) + Complex.log ((Z - c t) / (Z - γ t))) := fun t => by
        have hs := sub_ne_zero.2 (hneZ _ (hγR t)).symm
        have hs' := sub_ne_zero.2 (hneZ _ (hcR t)).symm
        have hTs : T (γ t) - T Z ≠ 0 := sub_ne_zero.2 fun e => hneZ _ (hγR t) (hTi e)
        have hγZ := sub_ne_zero.2 (hneZ _ (hγR t))
        have hcZ := sub_ne_zero.2 (hneZ _ (hcR t))
        rw [Complex.exp_add, Complex.exp_sub, Complex.exp_sub,
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit t)), heG _ _ (hneZ _ (hγR t)).symm,
          heT _ _ (hneZ _ (hγR t)).symm, heT _ _ (hneZ _ (hcR t)).symm, hGT hZ, hc t]
        field_simp
        ring
      rw [Complex.exp_add (ΛT Z (c t) - _ + _), Complex.exp_sub _ (ΛT Z (c 0) - _ + _), ← key t,
        key 0, div_self (Complex.exp_ne_zero _), mul_one]
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  have hxP : x ≠ P := fun e => absurd (e ▸ hxR) (by simp [hPR])
  have hyP : y ≠ P := fun e => absurd (e ▸ hyR) (by simp [hPR])
  have hxQ : x ≠ Q := fun e => absurd (e ▸ hxR) (by simp [hQR])
  have hyQ : y ≠ Q := fun e => absurd (e ▸ hyR) (by simp [hQR])
  have e1 : D y y = D x y :=
    calc D y y = D y P := hconst hCy hCyU y hyU y hy P hP
      _ = D P y := hsymm y P hyP
      _ = D P x := (hfar P (hCyU hP) hPR).symm
      _ = D x P := hsymm P x hxP.symm
      _ = D x y := hconst hCy hCyU x hxU P hP y hy
  have e2 : D x x = D y x :=
    calc D x x = D x Q := hconst hCx hCxU x hxU x hx Q hQ
      _ = D Q x := hsymm x Q hxQ
      _ = D Q y := hfar Q (hCxU hQ) hQR
      _ = D y Q := hsymm Q y hyQ.symm
      _ = D y x := hconst hCx hCxU y hyU Q hQ x hx
  have := e2.trans ((hsymm y x hxy.symm).trans e1.symm)
  simpa [D] using this

end PlaneSecant
