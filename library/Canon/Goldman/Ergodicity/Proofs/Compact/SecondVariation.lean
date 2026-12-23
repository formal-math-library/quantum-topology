/-
The second variation of a product of commutators in a Lie group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.RelatorIndex
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus

/-!
# The second variation of a product of commutators

Along a family of homomorphisms the derivative of a functional `ν` on the variations, `ν` being
fixed by the adjoint action of the values, is additive up to `-ν ∘ structureForm` of the variation
of the first factor and the translated variation of the second.  So at a critical point of a
function of a product of `g ≥ 1` commutators in a group with an invariant inner product on its Lie
algebra the second derivative is negative on a plane, unless the differential of the function
kills all brackets.

## Main results

* `Goldman.CompactErgodicity.deriv_pairing_rightLogDeriv_mul`: the rule for a product.
* `Goldman.CompactErgodicity.exists_secondVariation`: the second derivative as a second order term.
* `Goldman.CompactErgodicity.exists_negative_submodule`: the plane.
* `Goldman.CompactErgodicity.exists_negative_submodule_comp`: the same for a function on the
  group.
-/

open Filter Function Set LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The derivative at `0` of a functional fixed by the value of the first factor on the variations
of a product of two curves. -/
theorem deriv_pairing_rightLogDeriv_mul {x y : ℝ → G}
    (hx : ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ x t)
    (hy : ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ y t) (ν : E →L[ℝ] ℝ)
    (hν : ∀ z, ν (chartAd 𝓘(ℝ, E) (x 0) z) = ν z) :
    deriv (fun t => ν (rightLogDeriv 𝓘(ℝ, E) (fun s => x s * y s) t 1)) 0 =
      deriv (fun t => ν (rightLogDeriv 𝓘(ℝ, E) x t 1)) 0 + deriv (fun t =>
          ν (rightLogDeriv 𝓘(ℝ, E) y t 1)) 0 -
        ν (structureForm 𝓘(ℝ, E) G (rightLogDeriv 𝓘(ℝ, E) x 0 1)
          (chartAd 𝓘(ℝ, E) (x 0) (rightLogDeriv 𝓘(ℝ, E) y 0 1))) := by
  have hx0 := hx.self_of_nhds
  have hy0 := hy.self_of_nhds
  have hu : ∀ {z : ℝ → G}, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ z 0 →
      DifferentiableAt ℝ (fun t => rightLogDeriv 𝓘(ℝ, E) z t 1) 0 := fun hz =>
    ((contDiffAt_rightLogDeriv 𝓘(ℝ, E) hz).differentiableAt (by simp)).clm_apply
      (differentiableAt_const 1)
  have hA : DifferentiableAt ℝ (fun t => chartAd 𝓘(ℝ, E) (x t)) 0 :=
    (contDiffAt_chartAd 𝓘(ℝ, E) hx0).differentiableAt (by simp)
  have hA' : ∀ z, deriv (fun t => chartAd 𝓘(ℝ, E) (x t)) 0 z =
      -structureForm 𝓘(ℝ, E) G (rightLogDeriv 𝓘(ℝ, E) x 0 1)
          (chartAd 𝓘(ℝ, E) (x 0) z) := fun z => by
    have h := fderiv_chartAd_inv 𝓘(ℝ, E) (y := fun t => (x t)⁻¹)
      (hx.mono fun t ht => ht.inv) (1 : ℝ) z
    simp only [inv_inv] at h
    rw [← fderiv_apply_one_eq_deriv, h,
      show logDeriv 𝓘(ℝ, E) (fun t => (x t)⁻¹) 0 = -rightLogDeriv 𝓘(ℝ, E) x 0 by
        rw [rightLogDeriv_eq_neg 𝓘(ℝ, E) hx0, neg_neg]]
    simp
  have heq : (fun t => ν (rightLogDeriv 𝓘(ℝ, E) (fun s => x s * y s) t 1)) =ᶠ[𝓝 0]
      fun t => ν (rightLogDeriv 𝓘(ℝ, E) x t 1) + ν (chartAd 𝓘(ℝ, E) (x t)
          (rightLogDeriv 𝓘(ℝ, E) y t 1)) :=
    (hx.and hy).mono fun t h => by simp [rightLogDeriv_mul 𝓘(ℝ, E) h.1 h.2]
  have h1 : HasDerivAt (fun t => ν (rightLogDeriv 𝓘(ℝ, E) x t 1))
      (ν (deriv (fun t => rightLogDeriv 𝓘(ℝ, E) x t 1) 0)) 0 :=
    ν.hasFDerivAt.comp_hasDerivAt _ (hu hx0).hasDerivAt
  have h2 : HasDerivAt (fun t => ν (rightLogDeriv 𝓘(ℝ, E) y t 1))
      (ν (deriv (fun t => rightLogDeriv 𝓘(ℝ, E) y t 1) 0)) 0 :=
    ν.hasFDerivAt.comp_hasDerivAt _ (hu hy0).hasDerivAt
  have h3 : HasDerivAt (fun t => ν (chartAd 𝓘(ℝ, E) (x t) (rightLogDeriv 𝓘(ℝ, E) y t 1)))
      (ν (deriv (fun t => chartAd 𝓘(ℝ, E) (x t)) 0 (rightLogDeriv 𝓘(ℝ, E) y 0 1) +
        chartAd 𝓘(ℝ, E) (x 0) (deriv (fun t => rightLogDeriv 𝓘(ℝ, E) y t 1) 0))) 0 :=
    ν.hasFDerivAt.comp_hasDerivAt _ (hA.hasDerivAt.clm_apply (hu hy0).hasDerivAt)
  rw [heq.deriv_eq, (h1.fun_add h3).deriv, h1.deriv, h2.deriv, map_add, hA', hν, map_neg]
  ring

variable {g : ℕ}

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The translated family at the base point sends the generators to the values. -/
theorem translatedFamily_basePoint (x₀ : Fin g ⊕ Fin g → G) :
    translatedFamily 𝓘(ℝ, E) x₀ (basePoint 𝓘(ℝ, E) g G) = FreeGroup.lift x₀ :=
  FreeGroup.ext_hom _ _ fun i => by simp [translatedFamily]

/-- A functional fixed by the adjoint action of the values of the generators is fixed by that of
every word. -/
theorem apply_chartAd_lift {ν : E →L[ℝ] ℝ} {x₀ : Fin g ⊕ Fin g → G}
    (hν : ∀ i z, ν (chartAd 𝓘(ℝ, E) (x₀ i) z) = ν z) (w : FreeGroup (Fin g ⊕ Fin g)) (z : E) :
    ν (chartAd 𝓘(ℝ, E) (FreeGroup.lift x₀ w) z) = ν z := by
  induction w using FreeGroup.induction_on generalizing z with
  | C1 => simp
  | of i => simpa using hν i z
  | inv_of i _ =>
    rw [map_inv, FreeGroup.lift_apply_of, ← hν i (chartAd 𝓘(ℝ, E) (x₀ i)⁻¹ z), chartAd_apply_inv]
  | mul v w hv hw => rw [map_mul, chartAd_mul, ContinuousLinearMap.comp_apply, hv, hw]

/-- **The second derivative of a function of a product of commutators** along a variation is the
value at the relator of a second order term plus a quadratic form of the first order term. -/
theorem exists_secondVariation [FiniteDimensional ℝ E] (x₀ : Fin g ⊕ Fin g → G) {K : E → ℝ}
    (hK : ContDiffAt ℝ 2 K (origin 𝓘(ℝ, E) G))
    (hν : ∀ i z, fderiv ℝ K (origin 𝓘(ℝ, E) G) (chartAd 𝓘(ℝ, E) (x₀ i) z) =
        fderiv ℝ K (origin 𝓘(ℝ, E) G) z) :
    ∃ H : E →L[ℝ] E →L[ℝ] ℝ, ∀ v : Fin g ⊕ Fin g → E,
      ∃ (u : FreeGroup (Fin g ⊕ Fin g) → E) (Q : FreeGroup (Fin g ⊕ Fin g) → ℝ),
        (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (FreeGroup.lift x₀ a) (u b)) ∧
        (∀ a b, Q (a * b) = Q a + Q b - fderiv ℝ K (origin 𝓘(ℝ, E) G)
          (structureForm 𝓘(ℝ, E) G (u a) (chartAd 𝓘(ℝ, E) (FreeGroup.lift x₀ a) (u b)))) ∧
        (∀ i, u (FreeGroup.of i) = chartAd 𝓘(ℝ, E) (x₀ i) (v i)) ∧
        fderiv ℝ (fderiv ℝ fun ξ =>
            K (chart 𝓘(ℝ, E) G (translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g) *
          (FreeGroup.lift x₀ (freeRelator g))⁻¹))) (basePoint 𝓘(ℝ, E) g G) v v =
            Q (freeRelator g) + H (u (freeRelator g)) (u (freeRelator g)) := by
  set T : E → E →L[ℝ] E := fun a => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G a) ∘L chartLogDeriv 𝓘(ℝ, E) G a
  refine ⟨fderiv ℝ (fderiv ℝ K) (origin 𝓘(ℝ, E) G) -
    (ContinuousLinearMap.compL ℝ E E ℝ (fderiv ℝ K (origin 𝓘(ℝ, E) G))) ∘L
      fderiv ℝ T (origin 𝓘(ℝ, E) G), fun v => ?_⟩
  set ξ₀ := basePoint 𝓘(ℝ, E) g G
  set o := origin 𝓘(ℝ, E) G
  set ν := fderiv ℝ K o
  set line : ℝ → Fin g ⊕ Fin g → E := fun t => ξ₀ + t • v
  set F : (Fin g ⊕ Fin g → E) → G := fun ξ =>
    translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g) * (FreeGroup.lift x₀ (freeRelator g))⁻¹
  set q : (Fin g ⊕ Fin g → E) → E := fun ξ => chart 𝓘(ℝ, E) G (F ξ)
  have hline : ∀ t, HasDerivAt line v t := fun t => by
    simpa [line] using ((hasDerivAt_id t).smul_const v).const_add ξ₀
  have hline0 : line 0 = ξ₀ := by simp [line]
  have hsm := eventually_contMDiffAt_translatedFamily 𝓘(ℝ, E) x₀
  have hlim : Tendsto line (𝓝 0) (𝓝 ξ₀) := hline0 ▸ (hline 0).continuousAt
  have hF0 : F ξ₀ = 1 := by simp [F, ξ₀, translatedFamily_basePoint]
  have hF : ∀ᶠ ξ in 𝓝 ξ₀, ContMDiffAt 𝓘(ℝ, Fin g ⊕ Fin g → E) 𝓘(ℝ, E) ∞ F ξ ∧
      F ξ ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source := by
    have h1 := hsm.mono fun ξ hξ => (hξ.2 (freeRelator g)).mul
      (contMDiffAt_const (c := (FreeGroup.lift x₀ (freeRelator g))⁻¹))
    exact h1.and (eventually_mem_chart 𝓘(ℝ, E) h1.self_of_nhds.continuousAt hF0)
  have hq : ∀ᶠ ξ in 𝓝 ξ₀, ContDiffAt ℝ ∞ q ξ := hF.mono fun ξ hξ =>
    contDiffAt_chart_comp 𝓘(ℝ, E) hξ.1 (by simpa using hξ.2)
  have hqo : q ξ₀ = o := by simp [q, hF0, o]
  -- the variations and their second order term
  set U : FreeGroup (Fin g ⊕ Fin g) → ℝ → E := fun w t =>
    rightLogDeriv 𝓘(ℝ, E) (fun s => translatedFamily 𝓘(ℝ, E) x₀ (line s) w) t 1
  have hfam : ∀ w, ∀ᶠ t in 𝓝 (0 : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => translatedFamily 𝓘(ℝ, E) x₀ (line s) w) t := fun w =>
    (hlim.eventually hsm).mono fun t ht => (ht.2 w).comp t
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt
  have hval : ∀ w, translatedFamily 𝓘(ℝ, E) x₀ (line 0) w = FreeGroup.lift x₀ w := fun w => by
    rw [hline0, translatedFamily_basePoint]
  have hU : ∀ a b, U (a * b) 0 = U a 0 + chartAd 𝓘(ℝ, E) (FreeGroup.lift x₀ a)
      (U b 0) := fun a b => by
    simp only [U, map_mul, rightLogDeriv_mul 𝓘(ℝ, E) (hfam a).self_of_nhds (hfam b).self_of_nhds,
      add_apply,
      ContinuousLinearMap.comp_apply, hval]
  have hgen : ∀ i, U (FreeGroup.of i) 0 = chartAd 𝓘(ℝ, E) (x₀ i) (v i) := fun i => by
    have h := rightLogDeriv_comp 𝓘(ℝ, E) (y := fun ξ => translatedFamily 𝓘(ℝ, E) x₀ ξ
        (FreeGroup.of i))
      (f := line) (q := (0 : ℝ)) (by rw [hline0]; exact hsm.self_of_nhds.2 _)
      (hline 0).differentiableAt
    simp only [U, h, ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, (hline 0).deriv,
      hline0]
    rw [rightLogDeriv_translatedFamily_of 𝓘(ℝ, E) x₀ hsm.self_of_nhds.1]
    simp [chartLogDeriv_origin]
  refine ⟨fun w => U w 0, fun w => deriv (fun t => ν (U w t)) 0, hU, fun a b => ?_, hgen, ?_⟩
  · have h := deriv_pairing_rightLogDeriv_mul (hfam a) (hfam b) ν fun z => by
      rw [hval]
      exact apply_chartAd_lift hν a z
    simpa only [U, map_mul, hval] using h
  -- the variation of the relator through the chart
  set qd : ℝ → E := fun t => fderiv ℝ q (line t) v
  have hrel : (fun t => U (freeRelator g) t) =ᶠ[𝓝 0] fun t => T (q (line t)) (qd t) := by
    filter_upwards [hlim.eventually hF, hlim.eventually hsm] with t ht ht'
    have h1 := rightLogDeriv_comp 𝓘(ℝ, E) (y := fun ξ => translatedFamily 𝓘(ℝ, E) x₀ ξ
        (freeRelator g))
      (f := line) (q := t) (ht'.2 _) (hline t).differentiableAt
    simp only [U, h1, ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, (hline t).deriv]
    rw [← rightLogDeriv_mul_const 𝓘(ℝ, E) (ht'.2 _) (FreeGroup.lift x₀ (freeRelator g))⁻¹]
    show rightLogDeriv 𝓘(ℝ, E) F (line t) v = _
    simp only [T, q, qd, rightLogDeriv, ContinuousLinearMap.comp_apply]
    rw [logDeriv_eq_chartLogDeriv_comp 𝓘(ℝ, E) ht.1 ht.2,
      show param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G (F (line t))) = F (line t) from
        (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv ht.2]
    rfl
  have hT0 : T o = ContinuousLinearMap.id ℝ E := by simp [T, o, chartLogDeriv_origin]
  have hqd0 : U (freeRelator g) 0 = qd 0 := by
    have h : U (freeRelator g) 0 = T (q (line 0)) (qd 0) := hrel.self_of_nhds
    rwa [hline0, hqo, hT0, ContinuousLinearMap.id_apply] at h
  have hTd : DifferentiableAt ℝ T o := by
    have hp := contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G))
    exact ((contDiffAt_chartAd 𝓘(ℝ, E) hp).differentiableAt (by simp)).clm_comp
      ((contDiffAt_logDeriv 𝓘(ℝ, E) hp).differentiableAt (by simp))
  have hqd : DifferentiableAt ℝ qd 0 :=
    (((hlim.eventually hq).self_of_nhds.fderiv_right (m := ∞) le_rfl).differentiableAt
      (by simp) |>.comp 0 (hline 0).differentiableAt).clm_apply (differentiableAt_const v)
  have hqline : HasDerivAt (fun t => q (line t)) (qd 0) 0 :=
    ((hlim.eventually hq).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
      (hline 0)
  have hQ : deriv (fun t => ν (U (freeRelator g) t)) 0 =
      ν (fderiv ℝ T o (qd 0) (qd 0)) + ν (deriv qd 0) := by
    have hTline : HasDerivAt (fun t => T (q (line t))) (fderiv ℝ T o (qd 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hTd.hasFDerivAt hqline (by rw [hline0, hqo])
    refine ((show (fun t => ν (U (freeRelator g) t)) =ᶠ[𝓝 0] fun t => ν (T (q (line t)) (qd t))
      from hrel.mono fun t ht => congrArg ν ht).deriv_eq).trans ?_
    refine (ν.hasFDerivAt.comp_hasDerivAt _ (hTline.clm_apply hqd.hasDerivAt)).deriv.trans ?_
    rw [hline0, hqo, hT0, ContinuousLinearMap.id_apply, map_add]
  -- the second derivative
  have hKd : ∀ᶠ a in 𝓝 o, DifferentiableAt ℝ K a :=
    (hK.eventually (by simp)).mono fun a ha => ha.differentiableAt (by simp)
  have hk : fderiv ℝ (fun ξ => K (q ξ)) =ᶠ[𝓝 ξ₀] fun ξ => fderiv ℝ K (q ξ) ∘L fderiv ℝ q ξ := by
    filter_upwards [hq, (hqo ▸ hq.self_of_nhds.continuousAt :
      Tendsto q (𝓝 ξ₀) (𝓝 o)).eventually hKd] with ξ h1 h2
    exact (h2.hasFDerivAt.comp ξ (h1.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hkd : DifferentiableAt ℝ (fderiv ℝ fun ξ => K (q ξ)) ξ₀ := by
    have h2 : ContDiffAt ℝ 2 (fun ξ => K (q ξ)) ξ₀ :=
      (show ContDiffAt ℝ 2 K (q ξ₀) by rw [hqo]; exact hK).comp ξ₀
        (hq.self_of_nhds.of_le (WithTop.coe_le_coe.2 le_top))
    exact (h2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t => fderiv ℝ (fun ξ => K (q ξ)) (line t) v)
      (fderiv ℝ (fderiv ℝ fun ξ => K (q ξ)) ξ₀ v v) 0 := by
    have h := ((hline0.symm ▸ hkd.hasFDerivAt : HasFDerivAt (fderiv ℝ fun ξ => K (q ξ))
      (fderiv ℝ (fderiv ℝ fun ξ => K (q ξ)) ξ₀) (line 0)).comp_hasDerivAt _ (hline 0)).clm_apply
      (hasDerivAt_const (0 : ℝ) v)
    simpa using h
  have hK' : HasDerivAt (fun t => fderiv ℝ K (q (line t)))
      (fderiv ℝ (fderiv ℝ K) o (qd 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hK.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt hqline
      (by rw [hline0, hqo])
  have h2 : HasDerivAt (fun t => fderiv ℝ K (q (line t)) (qd t))
      (fderiv ℝ (fderiv ℝ K) o (qd 0) (qd 0) + ν (deriv qd 0)) 0 := by
    refine (hK'.clm_apply hqd.hasDerivAt).congr_deriv ?_
    simp [hline0, hqo, ν]
  show _ = deriv (fun t => ν (U (freeRelator g) t)) 0 + _
  rw [hQ, h1.unique (h2.congr_of_eventuallyEq ((hlim.eventually hk).mono fun t ht => by
    simp only [ht, qd, ContinuousLinearMap.comp_apply]))]
  simp only [hqd0]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply]
  ring

/-- **The index of a critical point** of a function of a product of commutators: if the
differential of the function does not kill every bracket, the second derivative is negative on a
plane. -/
theorem exists_negative_submodule [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ a b, B a b = B b a) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (hinv : ∀ (k : G) a b, B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b) (hg : 1 ≤ g)
    (x₀ : Fin g ⊕ Fin g → G) {K : E → ℝ} (hK : ContDiffAt ℝ 2 K (origin 𝓘(ℝ, E) G))
    (hne : ∃ a b, fderiv ℝ K (origin 𝓘(ℝ, E) G) (structureForm 𝓘(ℝ, E) G a b) ≠ 0)
    (hcrit : fderiv ℝ (fun ξ => K (chart 𝓘(ℝ, E) G (translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g) *
      (FreeGroup.lift x₀ (freeRelator g))⁻¹))) (basePoint 𝓘(ℝ, E) g G) = 0) :
    ∃ P : Submodule ℝ (Fin g ⊕ Fin g → E), 1 < Module.finrank ℝ P ∧ ∀ v ∈ P, v ≠ 0 →
      fderiv ℝ (fderiv ℝ fun ξ =>
          K (chart 𝓘(ℝ, E) G (translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g) *
        (FreeGroup.lift x₀ (freeRelator g))⁻¹))) (basePoint 𝓘(ℝ, E) g G) v v < 0 := by
  set ν := fderiv ℝ K (origin 𝓘(ℝ, E) G)
  set ρ : Representation ℝ (FreeGroup (Fin g ⊕ Fin g)) E :=
    (chartAdRep (G := G) 𝓘(ℝ, E)).comp (FreeGroup.lift x₀)
  set a : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun i => FreeGroup.of (Sum.inl i)
  set b : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun i => FreeGroup.of (Sum.inr i)
  -- the variations of the generators
  let Ψ : (Fin g → E) × (Fin g → E) →ₗ[ℝ] (Fin g ⊕ Fin g → E) :=
    { toFun := fun ξ i => chartAd 𝓘(ℝ, E) (x₀ i)⁻¹ (Sum.elim ξ.1 ξ.2 i)
      map_add' := fun ξ η => funext fun i => by rcases i <;> simp
      map_smul' := fun r ξ => funext fun i => by rcases i <;> simp }
  have hΨ : ∀ ξ, ((fun i => chartAd 𝓘(ℝ, E) (x₀ (Sum.inl i)) (Ψ ξ (Sum.inl i))),
      fun i => chartAd 𝓘(ℝ, E) (x₀ (Sum.inr i)) (Ψ ξ (Sum.inr i))) = ξ := fun ξ =>
    Prod.ext (funext fun i => chartAd_apply_inv 𝓘(ℝ, E) _ _) (funext fun i =>
        chartAd_apply_inv 𝓘(ℝ, E) _ _)
  -- the first derivative
  have hzero : ∀ ξ, ν (relatorDifferential ρ a b ξ) = 0 := fun ξ => by
    obtain ⟨hξ, hsm⟩ := (eventually_contMDiffAt_translatedFamily 𝓘(ℝ, E) x₀).self_of_nhds
    have hs := hsm (freeRelator g)
    set F : (Fin g ⊕ Fin g → E) → G := fun η =>
      translatedFamily 𝓘(ℝ, E) x₀ η (freeRelator g) * (FreeGroup.lift x₀ (freeRelator g))⁻¹
    have hF0 : F (basePoint 𝓘(ℝ, E) g G) = 1 := by simp [F, translatedFamily_basePoint]
    have hFd := (contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E)
      (hs.mul (contMDiffAt_const (c := (FreeGroup.lift x₀ (freeRelator g))⁻¹))) hF0)
    have hD : fderiv ℝ (fun η => chart 𝓘(ℝ, E) G (F η)) (basePoint 𝓘(ℝ, E) g G) (Ψ ξ) =
        relatorDifferential ρ a b ξ := by
      rw [← logDeriv_of_eq_one 𝓘(ℝ, E) hF0, ← ContinuousLinearMap.id_apply (R₁ := ℝ)
        (logDeriv 𝓘(ℝ, E) F (basePoint 𝓘(ℝ, E) g G) (Ψ ξ)), ← chartAd_one 𝓘(ℝ, E) (G := G), ← hF0]
      show rightLogDeriv 𝓘(ℝ, E) F (basePoint 𝓘(ℝ, E) g G) (Ψ ξ) = _
      rw [rightLogDeriv_mul_const 𝓘(ℝ, E) hs, rightLogDeriv_translatedFamily_relator 𝓘(ℝ, E) x₀ hsm]
      simp only [rightLogDeriv_translatedFamily_of 𝓘(ℝ, E) x₀ hξ, ContinuousLinearMap.comp_apply,
        chartLogDeriv_origin, param_origin, mul_one, translatedFamily_basePoint,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply, hΨ]
      rfl
    have hKo : DifferentiableAt ℝ K (chart 𝓘(ℝ, E) G (F (basePoint 𝓘(ℝ, E) g G))) := by
      rw [hF0]
      exact hK.differentiableAt (by simp)
    have h := (hKo.hasFDerivAt.comp (basePoint 𝓘(ℝ, E) g G)
      (hFd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [← hD]
    have h' := DFunLike.congr_fun (h.symm.trans hcrit) (Ψ ξ)
    simpa [ν, hF0] using h'
  -- hence the differential is fixed by the values of the generators
  have hν : ∀ i z, ν (chartAd 𝓘(ℝ, E) (x₀ i) z) = ν z := by
    have hfix : (ν : E →ₗ[ℝ] ℝ) ∈ fixedSpace ρ.dual a b := by
      refine mem_fixedSpace_of_handles (fun i => LinearMap.ext fun z => ?_)
        fun i => LinearMap.ext fun z => ?_
      · have h := hzero (Pi.single i z, 0)
        rw [relatorDifferential, LinearMap.sum_apply, Finset.sum_eq_single i
          (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at h
        simpa [Representation.dual_apply, Module.Dual.transpose, sub_eq_zero] using h
      · have h := hzero (0, Pi.single i z)
        rw [relatorDifferential, LinearMap.sum_apply, Finset.sum_eq_single i
          (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at h
        simpa [Representation.dual_apply, Module.Dual.transpose, sub_eq_zero] using h
    rintro (i | i) z
    · have h := LinearMap.congr_fun ((mem_fixedSpace.1 hfix i).1)
        (chartAd 𝓘(ℝ, E) (x₀ (Sum.inl i)) z)
      simpa [Representation.dual_apply, Module.Dual.transpose, ρ, a,
        ← ContinuousLinearMap.comp_apply, ← chartAd_mul] using h.symm
    · have h := LinearMap.congr_fun ((mem_fixedSpace.1 hfix i).2)
        (chartAd 𝓘(ℝ, E) (x₀ (Sum.inr i)) z)
      simpa [Representation.dual_apply, Module.Dual.transpose, ρ, b,
        ← ContinuousLinearMap.comp_apply, ← chartAd_mul] using h.symm
  -- the form of the differential
  let β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => -ν (structureForm 𝓘(ℝ, E) G x y))
    (fun _ _ _ => by simp only [map_add, add_apply]; ring) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp only [map_add]; ring) (fun _ _ _ => by simp)
  have halt : ∀ z, β z z = 0 := fun z => by
    have h := congrArg ν (structureForm_swap 𝓘(ℝ, E) G z z)
    rw [map_neg] at h
    show -ν _ = 0
    linarith
  have hβinv : ∀ w z z', β (ρ w z) (ρ w z') = β z z' := fun w z z' => by
    show -ν _ = -ν _
    rw [show ρ w z = chartAd 𝓘(ℝ, E) (FreeGroup.lift x₀ w) z from rfl,
      show ρ w z' = chartAd 𝓘(ℝ, E) (FreeGroup.lift x₀ w) z' from rfl, ← chartAd_structureForm,
      apply_chartAd_lift hν]
  have hβ : β ≠ 0 := fun h => by
    obtain ⟨z, z', hzz'⟩ := hne
    exact hzz' (neg_eq_zero.1 (LinearMap.congr_fun₂ h z z'))
  obtain ⟨H, hH⟩ := exists_secondVariation x₀ hK hν
  obtain ⟨T, hT, hTneg⟩ := exists_plane_relator_neg_of_form (ρ := ρ) B.toLinearMap₁₂ hsym hpos
    (fun w z z' => hinv _ z z') halt hβinv hβ H.toLinearMap₁₂ hg a b
  have hΨinj : Injective Ψ := fun ξ η h => by rw [← hΨ ξ, h, hΨ η]
  refine ⟨T.map Ψ, (Submodule.equivMapOfInjective Ψ hΨinj T).finrank_eq ▸ hT, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩ hne'
  obtain ⟨u, Q, hu, hQ, hgen, hval⟩ := hH (Ψ ξ)
  rw [hval]
  refine hTneg ξ hξ (fun h => hne' (by rw [h, map_zero])) u Q hu
    (fun p q => by rw [hQ, sub_eq_add_neg]; rfl) ?_
  rw [← hΨ ξ]
  exact Prod.ext (funext fun i => hgen _) (funext fun i => hgen _)

/-- The index of a critical point of a function on the group composed with a product of
commutators. -/
theorem exists_negative_submodule_comp [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ a b, B a b = B b a) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (hinv : ∀ (k : G) a b, B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b) (hg : 1 ≤ g)
    (x₀ : Fin g ⊕ Fin g → G) {F : G → ℝ}
    (hK : ContDiffAt ℝ 2 (fun a => F (param 𝓘(ℝ, E) G a * FreeGroup.lift x₀ (freeRelator g)))
      (origin 𝓘(ℝ, E) G))
    (hne : ∃ a b, fderiv ℝ (fun a => F (param 𝓘(ℝ, E) G a * FreeGroup.lift x₀ (freeRelator g)))
      (origin 𝓘(ℝ, E) G) (structureForm 𝓘(ℝ, E) G a b) ≠ 0)
    (hcrit : fderiv ℝ (fun ξ => F (translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g)))
      (basePoint 𝓘(ℝ, E) g G) = 0) :
    ∃ P : Submodule ℝ (Fin g ⊕ Fin g → E), 1 < Module.finrank ℝ P ∧ ∀ v ∈ P, v ≠ 0 →
      fderiv ℝ (fderiv ℝ fun ξ => F (translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g)))
        (basePoint 𝓘(ℝ, E) g G) v v < 0 := by
  set y := FreeGroup.lift x₀ (freeRelator g) with hy
  have heq : (fun ξ => F (translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g)))
      =ᶠ[𝓝 (basePoint 𝓘(ℝ, E) g G)]
      fun ξ => F (param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G (translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g) *
          y⁻¹)) * y) := by
    have h1 := (((eventually_contMDiffAt_translatedFamily 𝓘(ℝ, E) x₀).self_of_nhds.2
        (freeRelator g)).mul
      (contMDiffAt_const (c := y⁻¹))).continuousAt
    filter_upwards [eventually_mem_chart 𝓘(ℝ, E) h1 (by simp [y,
        translatedFamily_basePoint])] with ξ hξ
    rw [show param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G (translatedFamily 𝓘(ℝ, E) x₀ ξ (freeRelator g) *
        y⁻¹)) = _ from
      (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hξ, inv_mul_cancel_right]
  rw [heq.fderiv_eq] at hcrit
  rw [heq.fderiv.fderiv_eq]
  exact exists_negative_submodule B hsym hpos hinv hg x₀ hK hne hcrit

end Goldman.CompactErgodicity
