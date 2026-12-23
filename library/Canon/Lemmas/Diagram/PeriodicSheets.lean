/-
The sheets of a periodic diagram.
-/
import Canon.Lemmas.Diagram.CircleCutNumber
import Canon.Lemmas.Diagram.PeriodicQuotientCode
import Canon.Lemmas.LinkPoly.PeriodicWinding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sheets of a periodic diagram

Let a periodic plane diagram off the origin lie over its quotient by the `p`th power of the
complex coordinate.  The branch of the `p`th root at a crossing, relative to the principal
logarithm downstairs, numbers the sheets; it changes along an arc by the cut number of the arc
below.

* `Diagram.PD.integral_logDeriv_pow`: the integral of `dw / w` along the image of a path under the
  `p`th power is `p` times that along the path.
* `Diagram.PD.CyclicCover.arcIntegral_proj`: the same for an arc of the diagram and the arc below.
* `Diagram.PD.CyclicCover.odd_fixedCircles_of_marking`: with an odd total cut number every lifted
  state has an odd number of invariant circles.
-/

namespace Diagram

namespace PD

/-- The integral of `dw / w` along the image of a path under the `p`th power, in any increasing
parameter, is `p` times the integral along the path. -/
theorem integral_logDeriv_pow {p : ℕ} {x x' y y' : ℝ → ℂ} {ψ : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : Continuous y')
    (hψ : Differentiable ℝ ψ) (hψ' : Continuous (deriv ψ)) (h : ∀ t, y (ψ t) = x t ^ p)
    (hne : ∀ t, x t ≠ 0) (hne' : ∀ t, y t ≠ 0) (a b : ℝ) :
    (∫ t in ψ a..ψ b, y' t / y t) = p * ∫ t in a..b, x' t / x t := by
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  rw [← intervalIntegral.integral_deriv_smul_comp (g := fun t => y' t / y t)
    (fun t _ => (hψ t).hasDerivAt) hψ'.continuousOn (hy'.div hyc hne'),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : HasDerivAt (fun s => y (ψ s)) (deriv ψ t • y' (ψ t)) t :=
    (hy (ψ t)).scomp t (hψ t).hasDerivAt
  have h2 : HasDerivAt (fun s => y (ψ s)) ((p : ℂ) * x t ^ (p - 1) * x' t) t := by
    have := (hasDerivAt_pow p (x t)).comp t (hx t)
    simpa [Function.comp_def, h] using this
  simp only [Function.comp_apply, Complex.real_smul]
  have e := h1.unique h2
  rw [Complex.real_smul] at e
  rw [← mul_div_assoc, e, h t]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left, pow_add, pow_one]
    have := pow_ne_zero n (hne t)
    field_simp [hne t]

namespace CyclicCover

variable {k k' p : ℕ} {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {D : PlaneDiagram k} {D' : PlaneDiagram k'} {P P' : PD} {o : P.Orientation}
  {o' : P'.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k'}
  {par' : P'.Dart → ℝ} (C : CyclicCover P P' p)

/-- The integral of `dw / w` along the arc below a given arc is `p` times that along the given
arc. -/
theorem arcIntegral_proj (h : P.IsMarking o D comp par) (h' : P'.IsMarking o' D' comp' par')
    (ho : ∀ d, o'.out (C.proj d) = o.out d) (κ : Fin k → Fin k') (ψ : Fin k → ℝ → ℝ)
    (hψ : ∀ i, Differentiable ℝ (ψ i)) (hψ' : ∀ i, Continuous (deriv (ψ i)))
    (hψmono : ∀ i, StrictMono (ψ i))
    (hpow : ∀ i t, planeToComplex (D' (κ i) (ψ i t)) = planeToComplex (D i t) ^ p)
    (hcross : ∀ i t, D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings)
    (h0 : ∀ i t, D i t ≠ 0) (h0' : ∀ i t, D' i t ≠ 0)
    (hproj : ∀ d, SameParam (κ (comp d)) (comp' (C.proj d)) (ψ (comp d) (par d))
      (par' (C.proj d)))
    (A : P.toRaw.ComplexDrawing o.toRaw k) (hAcurve : ∀ i t, A.curve i t = planeToComplex (D i t))
    (hAc₀ : A.comp = comp) (hAp₀ : A.par = par) (A' : P'.toRaw.ComplexDrawing o'.toRaw k')
    (hA' : ∀ i t, A'.curve i t = planeToComplex (D' i t)) (hAc : A'.comp = comp')
    (hAp : A'.par = par') {d : P.Dart} (hd : o.out d = true) :
    A'.arcIntegral (C.proj d) 0 = p * A.arcIntegral d 0 := by
  have hd' : o'.out (C.proj d) = true := (ho d).trans hd
  have hz : ∀ v : EuclideanSpace ℝ (Fin 2), planeToComplex v = 0 → v = 0 := fun v hv =>
    planeToComplex_injective (hv.trans (map_zero _).symm)
  have hA : ∀ d : P.Dart, A.point d = planeToComplex (D (comp d) (par d)) := fun d => by
    show A.curve (A.comp d) (A.par d) = _
    rw [hAcurve, hAc₀, hAp₀]
  have hA'' : ∀ d : P'.Dart, A'.point d = planeToComplex (D' (comp' d) (par' d)) := fun d => by
    show A'.curve (A'.comp d) (A'.par d) = _
    rw [hA', hAc, hAp]
  -- the arc below is the image of the arc above
  have hstep : A'.par (C.proj d) + A'.step (C.proj d) =
      A'.par (C.proj d) + (ψ (comp d) (par d + A.step d) - ψ (comp d) (par d)) := by
    obtain ⟨hc, m, hm⟩ := hproj d
    have hsame : ∀ θ, D' (κ (comp d)) (ψ (comp d) (par d) + θ) =
        D' (comp' (C.proj d)) (par' (C.proj d) + θ) := fun θ =>
      D'.apply_eq_of_sameParam ⟨hc, m, by linarith⟩
    have hend : D (comp d) (par d + A.step d) ∈ D.crossings := by
      have e := A.curve_add_step (d := d) hd
      rw [hAc₀, hAp₀] at e
      rw [hAcurve] at e
      rw [planeToComplex_injective (e.trans (hA (P.edge d)))]
      exact h.mem_crossings _
    have hend' : D' (comp' (C.proj d)) (par' (C.proj d) + A'.step (C.proj d)) ∈ D'.crossings := by
      have e := A'.curve_add_step (d := C.proj d) hd'
      rw [hAc, hAp] at e
      rw [hA'] at e
      rw [planeToComplex_injective (e.trans (hA'' (P'.edge (C.proj d))))]
      exact h'.mem_crossings _
    have hfree : ∀ θ ∈ Set.Ioo 0 (A.step d), D (comp d) (par d + θ) ∉ D.crossings := by
      rintro θ hθ ⟨i, i', t, t', e1, e2, hne⟩
      have key : ∀ i t, D i t = D (comp d) (par d + θ) → SameParam i (comp d) t (par d + θ) := by
        intro i t e
        have := A.isSimple_of_mem (d := d) hd hθ i t
          (by rw [hAc₀, hAp₀, hAcurve, hAcurve, e])
        rwa [hAc₀, hAp₀] at this
      exact hne ((key i t e1).trans (key i' t' e2).symm)
    have hfree' : ∀ θ ∈ Set.Ioo 0 (A'.step (C.proj d)),
        D' (comp' (C.proj d)) (par' (C.proj d) + θ) ∉ D'.crossings := by
      rintro θ hθ ⟨i, i', t, t', e1, e2, hne⟩
      have key : ∀ i t, D' i t = D' (comp' (C.proj d)) (par' (C.proj d) + θ) →
          SameParam i (comp' (C.proj d)) t (par' (C.proj d) + θ) := by
        intro i t e
        have := A'.isSimple_of_mem (d := C.proj d) hd' hθ i t
          (by rw [hAc, hAp, hA', hA', e])
        rwa [hAc, hAp] at this
      exact hne ((key i t e1).trans (key i' t' e2).symm)
    have hs := A.step_pos d hd
    have hs' := A'.step_pos _ hd'
    congr 1
    rcases lt_trichotomy (A'.step (C.proj d))
      (ψ (comp d) (par d + A.step d) - ψ (comp d) (par d)) with hlt | heq | hgt
    · exfalso
      obtain ⟨x, hx, hxe⟩ : ψ (comp d) (par d) + A'.step (C.proj d) ∈
          ψ (comp d) '' Set.Ioo (par d) (par d + A.step d) :=
        intermediate_value_Ioo (by linarith) (hψ _).continuous.continuousOn
          ⟨by linarith, by linarith⟩
      rw [← hsame, ← hxe, hcross, show x = par d + (x - par d) by ring] at hend'
      exact hfree _ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hend'
    · exact heq
    · exfalso
      refine hfree' _ ⟨sub_pos.2 (hψmono _ (by linarith)), hgt⟩ ?_
      rw [← hsame, add_sub_cancel, hcross]
      exact hend
  obtain ⟨hc, m, hm⟩ := hproj d
  have hshift' : ∀ t, A'.curve (κ (comp d)) (t + m * (2 * Real.pi)) =
      A'.curve (comp' (C.proj d)) t := fun t =>
    A'.curve_eq_of_sameParam ⟨hc, m, by ring⟩
  have hvel : ∀ t, A'.velocity (κ (comp d)) (t + m * (2 * Real.pi)) =
      A'.velocity (comp' (C.proj d)) t := fun t =>
    A'.velocity_eq_of_sameParam ⟨hc, m, by ring⟩
  have key := integral_logDeriv_pow (p := p) (x := A.curve (comp d))
    (x' := A.velocity (comp d)) (y := A'.curve (κ (comp d))) (y' := A'.velocity (κ (comp d)))
    (A.hasDerivAt _) (A'.hasDerivAt _) (A'.continuous_velocity _) (hψ (comp d)) (hψ' _)
    (fun t => by rw [hA', hAcurve, hpow]) (fun t e => h0 _ t (hz _ (by rw [← hAcurve, e])))
    (fun t e => h0' _ t (hz _ (by rw [← hA', e]))) (par d) (par d + A.step d)
  unfold RawPD.ComplexDrawing.arcIntegral
  rw [hstep, hAc₀, hAp₀, hAc, hAp]
  simp only [sub_zero]
  rw [← key]
  simp only [← hshift', ← hvel]
  rw [intervalIntegral.integral_comp_add_right
    (fun t => A'.velocity (κ (comp d)) t / A'.curve (κ (comp d)) t) (m * (2 * Real.pi))]
  congr 1 <;> linarith

/-- **Parity of the invariant circles of a periodic diagram.**  The covering lies over the `p`th
power of the complex coordinate and over the maps `κ`, `ψ` of components and parameters; `u` are
the cut numbers of the quotient drawing, with odd total along the arcs together with the invariant
components without crossings. -/
theorem odd_fixedCircles_of_marking (hp : p.Prime) (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par') (ho : ∀ d, o'.out (C.proj d) = o.out d)
    (hR : ∀ x, planeToComplex (R x) =
      Complex.exp (2 * Real.pi * Complex.I / p) * planeToComplex x)
    (hdeck : ∀ d, R (D (comp ((C.deck d).1, 0)) (par ((C.deck d).1, 0))) =
      D (comp (d.1, 0)) (par (d.1, 0)))
    (κ : Fin k → Fin k') (ψ : Fin k → ℝ → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i))
    (hψ' : ∀ i, Continuous (deriv (ψ i))) (hψmono : ∀ i, StrictMono (ψ i))
    (hpow : ∀ i t, planeToComplex (D' (κ i) (ψ i t)) = planeToComplex (D i t) ^ p)
    (hcross : ∀ i t, D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings)
    (h0 : ∀ i t, D i t ≠ 0) (h0' : ∀ i t, D' i t ≠ 0)
    (hproj : ∀ d, SameParam (κ (comp d)) (comp' (C.proj d)) (ψ (comp d) (par d))
      (par' (C.proj d)))
    (A' : P'.toRaw.ComplexDrawing o'.toRaw k')
    (hA' : ∀ i t, A'.curve i t = planeToComplex (D' i t)) (hAc : A'.comp = comp')
    (hAp : A'.par = par') {u : P'.Dart → ℤ} (hu : ∀ d, u (P'.edge d) = -u d)
    (hlog : ∀ d, o'.out d = true →
      A'.arcIntegral d 0 = Complex.log (A'.point (P'.edge d)) - Complex.log (A'.point d) +
        u d * (2 * Real.pi * Complex.I))
    (hodd : Odd ((∑ d, if o'.out d = true then u d else 0) + C.fixedLoops)) (s : P'.State) :
    Odd (C.fixedCircles s) := by
  classical
  obtain ⟨A, hAcurve, -, hAc₀, hAp₀⟩ := (IsMarking.toRaw h).exists_complexDrawing
  have hz : ∀ v : EuclideanSpace ℝ (Fin 2), planeToComplex v = 0 → v = 0 := fun v hv =>
    planeToComplex_injective (hv.trans (map_zero _).symm)
  have hA0 : (0 : ℂ) ∉ A.support := by
    rintro ⟨i, t, hit⟩
    exact h0 i t (hz _ (by rw [← hAcurve, hit]))
  have hA0' : (0 : ℂ) ∉ A'.support := by
    rintro ⟨i, t, hit⟩
    exact h0' i t (hz _ (by rw [← hA', hit]))
  obtain ⟨pt, hpt⟩ : ∃ pt : P.Dart → ℂ, ∀ d, pt d = planeToComplex (D (comp d) (par d)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨pt', hpt'⟩ : ∃ pt' : P'.Dart → ℂ,
      ∀ d, pt' d = planeToComplex (D' (comp' d) (par' d)) := ⟨_, fun _ => rfl⟩
  have hA : ∀ d : P.Dart, A.point d = pt d := fun d => by
    show A.curve (A.comp d) (A.par d) = _
    rw [hAcurve, hAc₀, hAp₀, hpt]
  have hA'' : ∀ d : P'.Dart, A'.point d = pt' d := fun d => by
    show A'.curve (A'.comp d) (A'.par d) = _
    rw [hA', hAc, hAp, hpt']
  have hne : ∀ d, pt d ≠ 0 := fun d e => hA0 ((hA d).trans e ▸ A.point_mem_support d)
  have hne' : ∀ d, pt' d ≠ 0 := fun d e => hA0' ((hA'' d).trans e ▸ A'.point_mem_support d)
  have hcr : ∀ c i, pt (c, i) = pt (c, 0) := fun c i => by
    rw [← hA, ← hA]
    exact A.point_eq c i
  have hroot : ∀ d, pt d ^ p = pt' (C.proj d) := fun d => by
    rw [hpt, hpt', ← hpow, D'.apply_eq_of_sameParam (hproj d)]
  -- the branches of the root
  have hbranch : ∀ d, ∃ j : ℤ, (p : ℂ) * Complex.log (pt d) =
      Complex.log (pt' (C.proj d)) + j * (2 * Real.pi * Complex.I) := fun d => by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [Complex.exp_nat_mul, Complex.exp_log (hne d), hroot, Complex.exp_log (hne' _)]
  choose j hj using hbranch
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hj0 : ∀ d : P.Dart, j d = j (d.1, 0) := fun d => by
    have a := hj d
    have b := hj (d.1, 0)
    have e1 : pt d = pt (d.1, 0) := hcr d.1 d.2
    have e2 : pt' (C.proj d) = pt' (C.proj (d.1, 0)) := by rw [← hroot, ← hroot, e1]
    rw [e1, e2, b, add_right_inj] at a
    exact_mod_cast (mul_right_cancel₀ hpi a).symm
  let sheet : P.Dart → ZMod p := fun d => -(j (d.1, 0) : ZMod p)
  have hshift : ∀ d, sheet (C.deck d) = sheet d + 1 := fun d => by
    have a := hj d
    have b := hj (C.deck d)
    rw [C.proj_deck] at b
    have e : pt d = Complex.exp (2 * Real.pi * Complex.I / p) * pt (C.deck d) := by
      rw [show pt d = pt (d.1, 0) from hcr d.1 d.2,
        show pt (C.deck d) = pt ((C.deck d).1, 0) from hcr _ _, hpt, hpt, ← hR, hdeck]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (Complex.log (pt d)) =
        Complex.exp (2 * Real.pi * Complex.I / p + Complex.log (pt (C.deck d))) by
      rw [Complex.exp_add, Complex.exp_log (hne d), Complex.exp_log (hne _), e])
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hJ : ((j d : ℤ) : ℂ) = (j (C.deck d) + 1 + p * n : ℤ) := by
      refine mul_right_cancel₀ hpi ?_
      rw [hn] at a
      push_cast
      field_simp at a
      linear_combination -a + b
    have hJ' : j d = j (C.deck d) + 1 + p * n := by exact_mod_cast hJ
    simp only [sheet]
    rw [← hj0, ← hj0, hJ']
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hout_edge : ∀ d, o.out d = true →
      sheet (P.edge d) = sheet d + ((-u (C.proj d) : ℤ) : ZMod p) := by
    intro d hd
    have hd' : o'.out (C.proj d) = true := (ho d).trans hd
    have hI : A'.arcIntegral (C.proj d) 0 = Complex.log (pt' (P'.edge (C.proj d))) -
        Complex.log (pt' (C.proj d)) + u (C.proj d) * (2 * Real.pi * Complex.I) := by
      rw [← hA'', ← hA'']
      exact hlog _ hd'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (A.arcIntegral d 0 + Complex.log (pt d)) =
        Complex.exp (Complex.log (pt (P.edge d))) by
      have h1 : Complex.exp (A.arcIntegral d 0) * (A.point d - 0) = A.point (P.edge d) - 0 :=
        A.exp_arcIntegral hd hA0
      rw [hA, hA, sub_zero, sub_zero] at h1
      rw [Complex.exp_add, Complex.exp_log (hne _), Complex.exp_log (hne _), h1])
    have hint : A'.arcIntegral (C.proj d) 0 = p * A.arcIntegral d 0 :=
      C.arcIntegral_proj h h' ho κ ψ hψ hψ' hψmono hpow hcross h0 h0' hproj A hAcurve hAc₀ hAp₀
        A' hA' hAc hAp hd
    have hJ : ((u (C.proj d) : ℤ) : ℂ) = (j (P.edge d) - j d + p * n : ℤ) := by
      refine mul_right_cancel₀ hpi ?_
      rw [hint] at hI
      have a := hj d
      have b := hj (P.edge d)
      rw [C.proj_edge] at b
      push_cast
      linear_combination -hI + (p : ℂ) * hn + b - a
    have hJ' : u (C.proj d) = j (P.edge d) - j d + p * n := by exact_mod_cast hJ
    simp only [sheet]
    rw [← hj0, ← hj0, hJ']
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hedge : ∀ d, sheet (P.edge d) = sheet d + ((-u (C.proj d) : ℤ) : ZMod p) := fun d => by
    by_cases hd : o.out d = true
    · exact hout_edge d hd
    · have e := hout_edge (P.edge d) (by rw [o.out_edge]; simpa using hd)
      rw [P.edge_edge, C.proj_edge, hu] at e
      rw [e]
      push_cast
      ring
  obtain ⟨χ, h1, h2⟩ := P'.isPlanar.exists_checkerboard
  refine C.odd_fixedCircles hp.ne_one sheet hshift (fun d => rfl) h1 h2 (fun d => -u d) hedge
    (fun s C' => ?_) ?_ s
  · refine le_of_eq_of_le ?_
      (abs_crossingNumber_cutNumber_le_one A' hA0' h1 h2 hu hlog s C')
    rw [← abs_neg]
    refine congrArg abs ?_
    rw [crossingNumber, crossingNumber, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  · have h2u : ∀ f : P'.Dart → Bool, (∀ d, f (P'.edge d) = !f d) →
        ((∑ d, if f d = true then u d else 0 : ℤ) : ZMod 2) =
          ∑ d, if o'.out d = true then (u d : ZMod 2) else 0 := by
      intro f hf
      push_cast
      have hu2 : ∀ d, (u (P'.edge d) : ZMod 2) = u d := fun d => by
        rw [hu, Int.cast_neg, ZMod.neg_eq_self_mod_two]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => if o'.out d = true then d else P'.edge d)
        (fun d _ => ?_) (fun a ha b hb e => ?_) (fun d hd => ?_) (fun d _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hd
        · exact hd
        · rw [o'.out_edge]; simpa using hd
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        split_ifs at e
        · exact e
        · rw [e, hf, hb] at ha; exact absurd ha (by decide)
        · rw [← e, hf, ha] at hb; exact absurd hb (by decide)
        · simpa [P'.edge_edge] using congrArg P'.edge e
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        by_cases hfd : f d = true
        · exact ⟨d, hfd, if_pos hd⟩
        · refine ⟨P'.edge d, by rw [hf]; simpa using hfd, ?_⟩
          rw [o'.out_edge, hd, P'.edge_edge]
          rfl
      · split_ifs
        · rfl
        · exact (hu2 d).symm
    rw [← ZMod.intCast_eq_one_iff_odd] at hodd ⊢
    rw [← hodd]
    push_cast
    have a := h2u χ h2
    push_cast at a
    rw [← a, ← Finset.sum_congr rfl fun d (_ : d ∈ Finset.univ) =>
      show (if χ d = true then ((-u d : ℤ) : ZMod 2) else 0) =
        if χ d = true then (u d : ZMod 2) else 0 by
          rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]]
    push_cast
    rfl

end CyclicCover

end PD

end Diagram
