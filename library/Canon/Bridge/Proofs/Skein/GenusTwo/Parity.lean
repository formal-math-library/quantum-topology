/-
The signs of flat links round the holes and their crossings with the curves across the holes.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.GapCurve
import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatShadow
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutSign
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideArcs

/-!
# Signs round the holes as parities of crossings

High in the standard collar the points are near their feet, so the winding of a link of the collar
round a hole is that of its shadow seen from above.  Its parity is the parity of the crossings
with the curve across the hole, and that of the sum over two neighbouring holes is the parity of
the crossings with the curve between them.

## Main results

* `Canon.StandardSurface.collarSigns_eq_neg_one_pow_arcCurve`
* `Canon.StandardSurface.collarSigns_mul_eq_neg_one_pow_gapCurve`
-/

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff ComplexConjugate

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open BHMVPlanar (Hole holeAngle holeVec upPoint)

variable {g k : ℕ}

/-- The direction of a complex number. -/
private def dir (v : ℂ) : Circle :=
  Circle.exp v.arg

private theorem coe_dir {v : ℂ} (h : v ≠ 0) : (dir v : ℂ) = v / (‖v‖ : ℂ) := by
  rw [dir, Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

private theorem continuous_dir {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => dir (f x) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (Continuous.congr
    (f := fun x => f x / (‖f x‖ : ℂ)) ?_ fun x => (coe_dir (h x)).symm)
  exact hf.div (Complex.continuous_ofReal.comp hf.norm) fun x =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h x))

private theorem dir_mul_conj {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    dir (v * conj w) * dir w = dir v := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_dir (mul_ne_zero hv (by simpa)), coe_dir hw, coe_dir hv, norm_mul,
    Complex.norm_conj]
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have hc : conj w * w = (‖w‖ : ℂ) ^ 2 := Complex.conj_mul' w
  have hv' : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
  push_cast
  field_simp
  exact hc

private theorem dir_eq_upPoint_iff {v : ℂ} (h : v ≠ 0) :
    dir v = upPoint ↔ v.re = 0 ∧ 0 < v.im := by
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 h
  rw [← Circle.coe_inj, coe_dir h]
  show v / (‖v‖ : ℂ) = Complex.I ↔ _
  rw [div_eq_iff (Complex.ofReal_ne_zero.2 hn.ne'), Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, one_mul, zero_add]
  refine ⟨fun ⟨hr, hi⟩ => ⟨hr, hi ▸ hn⟩, fun ⟨hr, hi⟩ => ⟨hr, ?_⟩⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, hr]
  simpa using (Real.sqrt_sq hi.le).symm

private theorem dir_eq_exp_pi_iff {v : ℂ} (h : v ≠ 0) :
    dir v = Circle.exp Real.pi ↔ v.im = 0 ∧ v.re < 0 := by
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 h
  rw [← Circle.coe_inj, coe_dir h, Circle.coe_exp, Complex.exp_pi_mul_I,
    div_eq_iff (Complex.ofReal_ne_zero.2 hn.ne'), Complex.ext_iff]
  simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
    neg_one_mul]
  refine ⟨fun ⟨hr, hi⟩ => ⟨hi, by linarith⟩, fun ⟨hi, hr⟩ => ⟨?_, hi⟩⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, hi]
  simpa [Real.sqrt_sq_eq_abs] using by linarith [abs_of_neg hr]

/-- Where a linear form vanishes on a moving number and not on its velocity, the direction
moves. -/
private theorem deriv_dir_ne_zero {v : ℝ → ℂ} {v' : ℂ} {t : ℝ} (hv : HasDerivAt v v' t)
    (h0 : ∀ s, v s ≠ 0) (f : ℂ →L[ℝ] ℝ) (hf : f (v t) = 0) (hf' : f v' ≠ 0) :
    deriv (fun s => (dir (v s) : ℂ)) t ≠ 0 := fun he => by
  have hdiff : DifferentiableAt ℝ (fun s => ‖v s‖⁻¹) t :=
    (hv.differentiableAt.norm ℝ (h0 t)).inv (norm_ne_zero_iff.2 (h0 t))
  have hw : (fun s => (dir (v s) : ℂ)) = fun s => ‖v s‖⁻¹ • v s := funext fun s => by
    rw [coe_dir (h0 s), Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  have hd := hdiff.hasDerivAt.smul hv
  rw [hw, HasDerivAt.deriv (f := fun s => ‖v s‖⁻¹ • v s) hd] at he
  have := congrArg f he
  rw [map_add, map_smul, map_smul, hf, smul_zero, add_zero, map_zero, smul_eq_mul] at this
  exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (h0 t))) hf') this

private theorem differentiable_dir {v : ℝ → ℂ} (hv : Differentiable ℝ v) (h0 : ∀ s, v s ≠ 0) :
    Differentiable ℝ fun s => (dir (v s) : ℂ) := fun t => by
  rw [show (fun s => (dir (v s) : ℂ)) = fun s => ‖v s‖⁻¹ • v s from funext fun s => by
    rw [coe_dir (h0 s), Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]]
  exact (((hv t).norm ℝ (h0 t)).inv (norm_ne_zero_iff.2 (h0 t))).smul (hv t)

/-- The vector from the centre of a hole to a point of the surface seen from above. -/
private def holeDir (k : ℕ) (p : Surface g) : ℂ := ⟨incl p 0 - holeAbscissa k, incl p 1⟩

private theorem one_le_norm_holeDir (hk : k < g) (p : Surface g) : 1 ≤ ‖holeDir k p‖ := by
  have h := factor_incl_nonneg p (some ⟨k, hk⟩)
  simp only [factor] at h
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.one_le_sqrt.2 ?_
  simp only [holeDir, holeAbscissa]
  linarith

private theorem holeDir_ne_zero (hk : k < g) (p : Surface g) : holeDir k p ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le one_pos (one_le_norm_holeDir hk p))

private theorem continuous_holeDir (k : ℕ) : Continuous (holeDir (g := g) k) := by
  have h : ∀ i : Fin 3, Continuous fun p : Surface g => incl p i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp contMDiff_incl.continuous
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((h 0).sub continuous_const).prodMk (h 1))

/-- **The winding round a hole is seen from above.** -/
private theorem collarSigns_eq_windingSign (hk : k < g) (q : Hole [g])
    (hq : (q.2 : ℕ) = k)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)) :
    collarSigns (StandardCollar.collar g) L q = L.windingSign fun p => dir (holeDir k p.1) := by
  obtain ⟨j, i⟩ := q
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  simp only at hq
  subst hq
  set q : Hole [g] := ⟨0, i⟩
  -- a height over which the points drift less than one half
  obtain ⟨G, hG⟩ := (isCompact_univ (X := Surface g)).bddAbove_image
    (f := fun a : Surface g => ‖StandardCollar.gradient g (incl a)‖)
    (continuous_norm.comp ((StandardCollar.contDiff_gradient g).continuous.comp
      contMDiff_incl.continuous)).continuousOn
  have hw := (StandardCollar.width_spec g).1
  set ε := min (StandardCollar.width g) (1 / (2 * (max G 0 + 1))) with hε
  have hε0 : 0 < ε := lt_min hw (by positivity)
  have hεw : ε ≤ StandardCollar.width g := min_le_left _ _
  have hband : ∀ a : Surface g, (a, ε) ∈ StandardCollar.band g := fun a =>
    ⟨mem_univ _, by linarith, by linarith⟩
  obtain ⟨m, hm, hmle⟩ := (isCompact_univ (X := Surface g)).exists_forall_le' (a := 0)
    (f := fun a => rounded g (StandardCollar.normalMap g (a, ε)))
    (((contDiff_rounded g).continuous.comp ((StandardCollar.contMDiff_normalMap g).continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn)
    fun a _ => (StandardCollar.rounded_normalMap_pos_iff g (hband a)).2 hε0
  have hL := (StandardCollar.level_spec g).1
  obtain ⟨u, hu⟩ : ∃ u : openUnitInterval, 1 - m / StandardCollar.level g < u := by
    have h1 : max 0 (1 - m / StandardCollar.level g) < 1 :=
      max_lt one_pos (by linarith [div_pos hm hL])
    refine ⟨⟨(max 0 (1 - m / StandardCollar.level g) + 1) / 2, ?_, ?_⟩, ?_⟩
    · linarith [le_max_left 0 (1 - m / StandardCollar.level g)]
    · linarith
    · show _ < (max 0 _ + 1) / 2
      linarith [le_max_right 0 (1 - m / StandardCollar.level g)]
  have hnear : ∀ a : Surface g,
      ‖holeVec q (StandardCollar.collar g (a, u)) - holeDir i a‖ < 1 / 2 := by
    intro a
    have hlow : StandardCollar.level g * (1 - u) < m := by
      have h := mul_lt_mul_of_pos_left hu hL
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hL.ne'] at h
      linarith
    have hy := StandardCollar.sink_spec g (StandardCollar.levelPoint_snd_mem g (a, u))
    have hr := StandardCollar.rounded_pos g (a, u)
    have hv := StandardCollar.rounded_normalMap_sink g (a, u)
    have he : unsqueeze g (StandardCollar.collar g (a, u)).1 = StandardCollar.normalMap g
        (StandardCollar.sink g (StandardCollar.levelPoint g (a, u))) := unsqueeze_squeeze hr
    set y := StandardCollar.sink g (StandardCollar.levelPoint g (a, u))
    obtain ⟨b, w⟩ := y
    obtain rfl : b = a := congrArg Prod.fst hy.2
    have hw0 : 0 < w := (StandardCollar.rounded_normalMap_pos_iff g hy.1).1 hr
    have hwε : w < ε := ((StandardCollar.strictMonoOn_rounded_normalMap g b).lt_iff_lt hy.1.2
      (hband b).2).1 (by rw [hv]; exact hlow.trans_le (hmle b (mem_univ _)))
    have hb : ‖StandardCollar.gradient g (incl b)‖ ≤ max G 0 :=
      (hG ⟨b, mem_univ _, rfl⟩).trans (le_max_left _ _)
    set c := (StandardCollar.collar g (b, u) : EuclideanSpace ℝ (Fin 3)) with hc
    have hc2 : c 2 ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨j, -, -, h⟩ := mem_standardHandlebodyUnion.1 (StandardCollar.collar g (b, u)).2
      simpa [Fin.fin_one_eq_zero j, hc] using h
    have e0 := congrArg (· 0) he
    have e1 := congrArg (· 1) he
    simp [unsqueeze, StandardCollar.normalMap] at e0 e1
    have hz : holeVec q (StandardCollar.collar g (b, u)) - holeDir i b =
        (w : ℂ) * planeCoord (StandardCollar.gradient g (incl b)) := by
      rw [holeVec, if_pos (by simpa [q] using hc2), planeCoord_apply, planeCoord_apply, ← hc]
      apply Complex.ext <;> simp [holeDir, holeAbscissa, BHMVPlanar.holeX, q, e0, e1]
    rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
    have hp : ‖planeCoord (StandardCollar.gradient g (incl b))‖ ≤ max G 0 := by
      refine le_trans ?_ hb
      rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp [Fin.sum_univ_three]
      positivity
    calc w * ‖planeCoord (StandardCollar.gradient g (incl b))‖ ≤ ε * max G 0 := by gcongr
      _ < ε * (max G 0 + 1) := by gcongr; linarith
      _ ≤ 1 / (2 * (max G 0 + 1)) * (max G 0 + 1) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  simp only [collarSigns, FramedLink.windingSign]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hx : Continuous fun t => (L.curve c t).1 := (L.contMDiff_curve_fst c).continuous
  have hper : ∀ t, L.curve c (t + 1) = L.curve c t := L.periodic_band_proj c
  -- lift to the height
  let z : ℝ × ℝ → openUnitInterval := fun p =>
    ⟨(1 - Real.smoothTransition p.1) * (L.curve c p.2).2 + Real.smoothTransition p.1 * u,
      (convex_Ioo (0 : ℝ) 1) (L.curve c p.2).2.2 u.2
        (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
        (sub_add_cancel _ _)⟩
  have hz : Continuous z := by
    have hst := Real.smoothTransition.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
    exact (((continuous_const.sub hst).mul
      ((L.contDiff_curve_snd c).continuous.comp continuous_snd)).add
        (hst.mul continuous_const)).subtype_mk _
  have h1 := loopSign_eq_of_homotopy
    (G := fun p : ℝ × ℝ => holeAngle q (StandardCollar.collar g ((L.curve c p.2).1, z p)))
    ((BHMVPlanar.continuous_holeAngle q).comp
      ((StandardCollar.isBoundaryCollar g).contMDiff.continuous.comp
        ((hx.comp continuous_snd).prodMk hz)))
    (fun s t => by simp only [z, hper t]) 0 1
  -- straighten to the feet
  set a : ℝ → ℂ := fun t => holeVec q (StandardCollar.collar g ((L.curve c t).1, u)) with ha
  have hac : Continuous a := (BHMVPlanar.contMDiff_holeVec q).continuous.comp
    ((StandardCollar.isBoundaryCollar g).contMDiff.continuous.comp
      (hx.prodMk continuous_const))
  set b : ℝ → ℂ := fun t => holeDir i (L.curve c t).1
  have hne : ∀ p : ℝ × ℝ, b p.2 + (Real.smoothTransition p.1 : ℂ) * (a p.2 - b p.2) ≠ 0 := by
    intro p h
    have h1 := one_le_norm_holeDir hk (L.curve c p.2).1
    have h2 : ‖(Real.smoothTransition p.1 : ℂ) * (a p.2 - b p.2)‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        (hnear _).le
    rw [eq_neg_of_add_eq_zero_right h, norm_neg] at h2
    change ‖holeDir i (L.curve c p.2).1‖ ≤ 1 / 2 at h2
    linarith
  have h2 := loopSign_eq_of_homotopy
    (G := fun p : ℝ × ℝ => dir (b p.2 + (Real.smoothTransition p.1 : ℂ) * (a p.2 - b p.2)))
    (continuous_dir (((continuous_holeDir i).comp (hx.comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp (Real.smoothTransition.continuous.comp continuous_fst)).mul
        ((hac.comp continuous_snd).sub ((continuous_holeDir i).comp (hx.comp continuous_snd)))))
      hne)
    (fun s t => by simp only [a, b, hper t]) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, Complex.ofReal_zero,
    Complex.ofReal_one, zero_mul, add_zero, one_mul, add_sub_cancel] at h2
  have e0 : (fun t => holeAngle q (StandardCollar.collar g ((L.curve c t).1, z (0, t)))) =
      fun t => holeAngle q (StandardCollar.collar g (L.curve c t)) := funext fun t => by
    congr 2
    exact Prod.ext rfl (Subtype.ext (by simp [z]))
  have e1 : (fun t => holeAngle q (StandardCollar.collar g ((L.curve c t).1, z (1, t)))) =
      fun t => dir (a t) := funext fun t => by
    rw [show z (1, t) = u from Subtype.ext (by simp [z])]
    exact Circle.ext (coe_dir (BHMVPlanar.holeVec_ne_zero q _)).symm
  rw [e0, e1] at h1
  exact h1.trans h2.symm

/-- The velocity of a curve in space. -/
private theorem hasDerivAt_incl_comp {x : ℝ → Surface g} (hx : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ x)
    (t : ℝ) : HasDerivAt (fun s => incl (x s))
      (differential (𝓡 2) (𝓡 3) incl (x t) (curveVelocity (𝓡 2) x t)) t := by
  have hd : DifferentiableAt ℝ (fun s => incl (x s)) t :=
    (contMDiff_incl.comp hx).contDiff.differentiable (by simp) t
  refine hd.hasDerivAt.congr_deriv ?_
  have h := mfderiv_comp t (contMDiff_incl.mdifferentiableAt (by simp) : MDifferentiableAt
    (𝓡 2) (𝓡 3) (incl (f := regular g)) (x t)) (hx.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  rw [← fderiv_apply_one_eq_deriv]
  exact congrArg (fun D => D (1 : ℝ)) h

/-- A transversal strand moves in a coordinate that is constant on the curve and not on the
tangent plane. -/
private theorem coord_velocity_ne_zero {x : ℝ → Surface g}
    (γ : SimpleClosedCurve (𝓡 2) (Surface g)) {i : Fin 3} {c : ℝ}
    (hγ : ∀ p ∈ γ.range, incl p i = c) {t s : ℝ} (e : x t = γ s)
    (hli : LinearIndependent ℝ ![curveVelocity (𝓡 2) x t, γ.velocity s])
    (hv : ∃ v, differential (𝓡 2) (𝓡 3) incl (x t) v i ≠ 0) :
    differential (𝓡 2) (𝓡 3) incl (x t) (curveVelocity (𝓡 2) x t) i ≠ 0 := by
  obtain ⟨v, hv⟩ := hv
  intro h0
  have hγ0 : differential (𝓡 2) (𝓡 3) incl (x t) (γ.velocity s) i = 0 := by
    rw [e]
    refine ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_incl_comp γ.contMDiff_toFun s)).unique ((hasDerivAt_const s c).congr_of_eventuallyEq
        (.of_forall fun r => ?_))
    simpa using hγ _ ⟨r, rfl⟩
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![curveVelocity (𝓡 2) x t, γ.velocity s]
  have hspan : Submodule.span ℝ (range w) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank (show LinearIndependent ℝ w from hli)
      (by simp)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (show v ∈ Submodule.span ℝ (range w) from hspan.symm ▸ Submodule.mem_top)
  refine hv ?_
  rw [map_sum]
  simp [Fin.sum_univ_two, w, h0, hγ0]

/-- Over the axis the tangent planes are not in the plane of the axis. -/
private theorem exists_one_ne_zero {p : Surface g} (hp : incl p 1 = 0) :
    ∃ v, differential (𝓡 2) (𝓡 3) incl p v 1 ≠ 0 := by
  by_contra h
  push Not at h
  set D := differential (𝓡 2) (𝓡 3) incl p
  have hdot : ∀ v, StandardCollar.gradient g (incl p) 0 * D v 0 +
      StandardCollar.gradient g (incl p) 2 * D v 2 = 0 := fun v => by
    have hz := StandardCollar.fderiv_rounded_differential_incl g p v
    have hD : D v = ∑ l, D v l • EuclideanSpace.single l (1 : ℝ) := by
      ext l; fin_cases l <;> simp [Fin.sum_univ_three]
    rw [show differential (𝓡 2) (𝓡 3) incl p v = D v from rfl, hD, map_sum] at hz
    simp [Fin.sum_univ_three, h v] at hz
    simp [StandardCollar.gradient]
    linarith
  have hg : StandardCollar.gradient g (incl p) 0 ≠ 0 ∨
      StandardCollar.gradient g (incl p) 2 ≠ 0 := by
    by_contra h'
    push Not at h'
    refine StandardCollar.gradient_ne_zero g p ?_
    ext l
    fin_cases l <;> simp [h'.1, h'.2, gradient_one_of_axis hp]
  set a := D (EuclideanSpace.single 0 1)
  set b := D (EuclideanSpace.single 1 1)
  have hinj : ∀ r s : ℝ, r • a + s • b = 0 → r = 0 ∧ s = 0 := fun r s e => by
    rw [← map_smul, ← map_smul, ← map_add] at e
    have e' := (injective_iff_map_eq_zero _).1 (injective_differential_incl p) _ e
    exact ⟨by simpa using congrArg (· 0) e', by simpa using congrArg (· 1) e'⟩
  have ha : a 1 = 0 := h _
  have hb : b 1 = 0 := h _
  have hdet : a 0 * b 2 - a 2 * b 0 = 0 := by
    rcases hg with hg | hg
    · exact (mul_eq_zero.1 (show StandardCollar.gradient g (incl p) 0 *
        (a 0 * b 2 - a 2 * b 0) = 0 by linear_combination (b 2) * hdot (EuclideanSpace.single 0 1) - (a 2) * hdot (EuclideanSpace.single 1 1))
        ).resolve_left hg
    · exact (mul_eq_zero.1 (show StandardCollar.gradient g (incl p) 2 *
        (a 0 * b 2 - a 2 * b 0) = 0 by linear_combination (a 0) * hdot (EuclideanSpace.single 1 1) - (b 0) * hdot (EuclideanSpace.single 0 1))
        ).resolve_left hg
  obtain ⟨h2, h2'⟩ := hinj (b 2) (-a 2) (by
    ext l; fin_cases l <;> simp [ha, hb] <;> linarith)
  obtain ⟨h0, h0'⟩ := hinj (b 0) (-a 0) (by
    ext l; fin_cases l <;> simp [ha, hb] <;> linarith)
  refine one_ne_zero (hinj 1 0 ?_).1
  ext l
  fin_cases l <;> simp [ha] <;> linarith

/-- The shadow of a flat link meets a fibre of a map of the surface in as many points as the link
meets it. -/
private theorem ncard_inter_preimage {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)}
    (hL : L.IsFlat) {φ : Surface g → Circle} {c : Circle} {X : Set (Surface g)}
    (hφ : ∀ p, φ p = c ↔ p ∈ X) :
    (L.image ∩ (fun p => φ p.1) ⁻¹' {c}).ncard = (L.shadow ∩ X).ncard := by
  rw [← (hL.injOn_fst.mono inter_subset_left).ncard_image]
  congr 1
  ext y
  simp only [FramedLink.shadow, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff, hφ]
  exact ⟨fun ⟨p, ⟨hp, hy⟩, e⟩ => ⟨⟨p, hp, e⟩, e ▸ hy⟩,
    fun ⟨⟨p, hp, e⟩, hy⟩ => ⟨p, ⟨hp, e ▸ hy⟩, e⟩⟩

variable {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)}

private theorem hasDerivAt_holeDir (c : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (fun s => holeDir k (L.curve c s).1)
      (planeCoord (differential (𝓡 2) (𝓡 3) incl (L.curve c t).1
        (L.shadowVelocity (𝓡 2) Prod.fst c t))) t := by
  refine ((planeCoord.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_incl_comp (L.contMDiff_curve_fst c) t)).sub_const
      (holeAbscissa k : ℂ)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  apply Complex.ext <;> simp [holeDir, planeCoord_apply]

/-- **The sign round a hole is the parity of the crossings with the curve across it.** -/
theorem collarSigns_eq_neg_one_pow_arcCurve (hk : k < g) (q : Hole [g]) (hq : (q.2 : ℕ) = k)
    (hL : L.IsFlat) (ht : L.IsShadowTransverse (arcCurve g true hk)) :
    collarSigns (StandardCollar.collar g) L q =
      (-1) ^ (L.shadow ∩ (arcCurve g true hk).range).ncard := by
  have hup : ∀ p : Surface g, dir (holeDir k p) = upPoint ↔ p ∈ (arcCurve g true hk).range := by
    intro p
    rw [dir_eq_upPoint_iff (holeDir_ne_zero hk p), mem_range_arcCurve_iff hk true]
    simp [holeDir, sign, sub_eq_zero]
  rw [collarSigns_eq_windingSign hk q hq, L.windingSign_eq_neg_one_pow_ncard (c := upPoint)
    (fun c => differentiable_dir (fun t => (hasDerivAt_holeDir c t).differentiableAt)
      fun _ => holeDir_ne_zero hk _)
    (fun c t e => ?_), ncard_inter_preimage hL hup]
  obtain ⟨θ, hθ⟩ := (hup _).1 e
  refine deriv_dir_ne_zero (hasDerivAt_holeDir c t) (fun _ => holeDir_ne_zero hk _) Complex.reCLM
    ((dir_eq_upPoint_iff (holeDir_ne_zero hk _)).1 e).1 ?_
  have := coord_velocity_ne_zero (x := fun u => (L.curve c u).1) (arcCurve g true hk) (i := 0)
    (fun p hp => (arcCurve_coord hk hp).1) hθ.symm (ht c t θ hθ.symm) ?_
  · simpa [FramedLink.shadowVelocity, planeCoord_apply] using this
  have hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (arcBand g k true) (θ, 0) :=
    (isAnnularBand_arcBand hk true).contMDiff.mdifferentiable (by simp) _
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (arcBand g k true) (θ, 0) ((0 : ℝ), (1 : ℝ)), ?_⟩
  have hc := mfderiv_comp (θ, (0 : ℝ)) (contMDiff_incl.mdifferentiableAt (by simp) :
    MDifferentiableAt (𝓡 2) (𝓡 3) (incl (f := regular g)) (arcBand g k true (θ, 0))) hb
  rw [show incl ∘ arcBand g k true = arcPoint g k true from funext (incl_arcBand hk true),
    mfderiv_eq_fderiv] at hc
  rw [show (L.curve c t).1 = arcBand g k true (θ, 0) from hθ.symm]
  rw [show differential (𝓡 2) (𝓡 3) incl (arcBand g k true (θ, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (arcBand g k true) (θ, 0) ((0 : ℝ), (1 : ℝ))) =
      fderiv ℝ (arcPoint g k true) (θ, 0) ((0 : ℝ), (1 : ℝ)) from
    (congrArg (fun D => D ((0 : ℝ), (1 : ℝ))) hc).symm]
  have h1 := ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp (θ, (0 : ℝ))
    (((contDiff_arcPoint hk true).differentiable (by simp) _).hasFDerivAt)).unique
    ((((Real.hasDerivAt_arctan 0).div_const Real.pi).const_add (holeAbscissa k)).comp_hasFDerivAt
      (f := fun u : ℝ × ℝ => u.2) (θ, (0 : ℝ)) hasFDerivAt_snd |>.congr_of_eventuallyEq
        (f₁ := fun u => arcPoint g k true u 0)
        (.of_forall fun u => by simp [arcPoint, arcPlane, arcAbscissa]))
  have h2 := congrArg (fun D => D ((0 : ℝ), (1 : ℝ))) h1
  simp at h2
  rw [h2]
  simp [Real.pi_ne_zero]

/-- **The product of the signs round two neighbouring holes is the parity of the crossings with
the curve between them.** -/
theorem collarSigns_mul_eq_neg_one_pow_gapCurve (hk : k + 1 < g) (q q' : Hole [g])
    (hq : (q.2 : ℕ) = k) (hq' : (q'.2 : ℕ) = k + 1)
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : γ.range = gapSet g k)
    (hL : L.IsFlat) (ht : L.IsShadowTransverse γ) :
    collarSigns (StandardCollar.collar g) L q * collarSigns (StandardCollar.collar g) L q' =
      (-1) ^ (L.shadow ∩ γ.range).ncard := by
  have hk0 : k < g := k.lt_succ_self.trans hk
  set v : Surface g → ℂ := fun p => holeDir k p * conj (holeDir (k + 1) p) with hv
  have hv0 : ∀ p, v p ≠ 0 := fun p =>
    mul_ne_zero (holeDir_ne_zero hk0 p) ((map_ne_zero _).2 (holeDir_ne_zero hk p))
  have him : ∀ p, (v p).im = -3 * incl p 1 := fun p => by
    simp [v, holeDir, holeAbscissa]; ring
  have hset : ∀ p : Surface g, dir (v p) = Circle.exp Real.pi ↔ p ∈ γ.range := by
    intro p
    rw [dir_eq_exp_pi_iff (hv0 p), him, hγ]
    simp only [gapSet, mem_ofPred_eq]
    constructor
    · rintro ⟨h0, hr⟩
      have hy : incl p 1 = 0 := by linarith
      refine ⟨hy, ?_⟩
      simp [v, holeDir, hy, holeAbscissa] at hr
      have h1 := factor_incl_nonneg p (some ⟨k, hk0⟩)
      have h2 := factor_incl_nonneg p (some ⟨k + 1, hk⟩)
      simp only [factor, hy] at h1 h2
      push_cast at h2
      simp only [holeAbscissa, mem_Icc]
      constructor <;> nlinarith
    · rintro ⟨hy, hx1, hx2⟩
      refine ⟨by simp [hy], ?_⟩
      simp [v, holeDir, hy, holeAbscissa] at hx1 hx2 ⊢
      nlinarith
  have hfac : ∀ c, loopSign (fun t => dir (v (L.curve c t).1)) =
      loopSign (fun t => dir (holeDir k (L.curve c t).1)) *
        loopSign (fun t => dir (holeDir (k + 1) (L.curve c t).1)) := fun c => by
    have hx : Continuous fun t => (L.curve c t).1 := (L.contMDiff_curve_fst c).continuous
    have hper : ∀ t, L.curve c (t + 1) = L.curve c t := L.periodic_band_proj c
    obtain ⟨θ, m, hθ, hl, hm⟩ := exists_angle
      (continuous_dir (f := fun t => holeDir k (L.curve c t).1) ((continuous_holeDir k).comp hx)
        fun _ => holeDir_ne_zero hk0 _)
      (fun t => congrArg (fun p : Surface g × openUnitInterval => dir (holeDir k p.1)) (hper t))
    obtain ⟨θ', m', hθ', hl', hm'⟩ := exists_angle
      (continuous_dir (f := fun t => holeDir (k + 1) (L.curve c t).1)
        ((continuous_holeDir (k + 1)).comp hx) fun _ => holeDir_ne_zero hk _)
      (fun t => congrArg (fun p : Surface g × openUnitInterval => dir (holeDir (k + 1) p.1))
        (hper t))
    rw [loopSign_eq_negOnePow (hasLogShift_of_angle hθ hl hm),
      loopSign_eq_negOnePow (hasLogShift_of_angle hθ' hl' hm'),
      loopSign_eq_negOnePow (k := m - m') (hasLogShift_of_angle (θ := fun t => θ t - θ' t)
        (hθ.sub hθ') (fun t => ?_) fun t => by rw [hm, hm']; push_cast; ring), Int.negOnePow_sub]
    rw [Circle.exp_sub, hl, hl', div_eq_iff_eq_mul]
    exact (dir_mul_conj (holeDir_ne_zero hk0 _) (holeDir_ne_zero hk _)).symm
  rw [collarSigns_eq_windingSign hk0 q hq, collarSigns_eq_windingSign hk q' hq',
    ← ncard_inter_preimage hL hset, ← L.windingSign_eq_neg_one_pow_ncard
      (π := fun p => dir (v p.1)) ?_ ?_]
  · simp only [FramedLink.windingSign, hfac, Finset.prod_mul_distrib]
  · refine fun c => differentiable_dir (fun t => ?_) fun _ => hv0 _
    exact (hasDerivAt_holeDir c t).differentiableAt.mul
      (Complex.conjCLE.differentiableAt.comp t (hasDerivAt_holeDir c t).differentiableAt)
  intro c t e
  obtain ⟨s, hs⟩ := (hset _).1 e
  have hy : incl (L.curve c t).1 1 = 0 := by
    have := ((hγ.subset ⟨s, hs⟩ : (L.curve c t).1 ∈ gapSet g k)).1
    exact this
  have hne := coord_velocity_ne_zero (x := fun u => (L.curve c u).1) γ (i := 1) (c := 0)
    (fun p hp => (hγ.subset hp).1) hs.symm (ht c t s hs.symm) (exists_one_ne_zero hy)
  set d := differential (𝓡 2) (𝓡 3) incl (L.curve c t).1 (L.shadowVelocity (𝓡 2) Prod.fst c t)
  refine deriv_dir_ne_zero (v' := planeCoord d * conj (holeDir (k + 1) (L.curve c t).1) +
    holeDir k (L.curve c t).1 * conj (planeCoord d))
    ((hasDerivAt_holeDir c t).mul
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_holeDir c t)))
    (fun _ => hv0 _) Complex.imCLM ((dir_eq_exp_pi_iff (hv0 _)).1 e).1 ?_
  have hd : differential (𝓡 2) (𝓡 3) incl (L.curve c t).1
      (curveVelocity (𝓡 2) (fun u => (L.curve c u).1) t) 1 = d 1 := rfl
  simp [planeCoord_apply, holeDir, holeAbscissa, hy]
  intro h
  exact hne (hd.trans (by linarith))

end Canon.StandardSurface

end
