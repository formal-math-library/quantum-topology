/-
A box at a crossing of a plane diagram whose twist switches the crossing.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Kirby.CrossingCircle.Box
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.CrossingChart

/-!
# A crossing circle at a crossing

At a crossing of a plane diagram of a link the coordinates of `Canon.Link.crossingLift`, composed
with a shear of the window, give a box of the link at the two branches of the crossing, one run
forwards and the other backwards.  The twist of this box keeps the projection of the link and the
height over every other crossing, and exchanges the heights over this one.

## Main definitions

* `Kirby.CrossingCircle.shear`: the shear of the window into the coordinates at a crossing.

## Main results

* `Kirby.CrossingCircle.exists_isBox_of_crossing`: the box, with the switched diagram.
-/

noncomputable section

open Set Function Filter Complex
open scoped Manifold ContDiff Topology Real

namespace Kirby.CrossingCircle

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The window sheared into the coordinates `(y, w, x)` at a crossing: with `p = z (1 + u i)` the
point `(u, z)` goes to `y = -(u + Im p) / 16`, `w = 3 (1 + Re p) / 2`, `x = (u - Im p) / 16`. -/
def shear (q : ℝ × ℂ) : E :=
  !₂[-(q.1 + (q.2 * (1 + (q.1 : ℂ) * I)).im) / 16,
    3 / 2 * (1 + (q.2 * (1 + (q.1 : ℂ) * I)).re),
    (q.1 - (q.2 * (1 + (q.1 : ℂ) * I)).im) / 16]

theorem contDiff_shear : ContDiff ℝ ∞ shear := by
  have hp : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2 * (1 + (q.1 : ℂ) * I) :=
    contDiff_snd.mul (contDiff_const.add ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp only [shear]
  · exact ((contDiff_fst.add (imCLM.contDiff.comp hp)).neg).div_const _
  · exact contDiff_const.mul (contDiff_const.add (reCLM.contDiff.comp hp))
  · exact (contDiff_fst.sub (imCLM.contDiff.comp hp)).div_const _

theorem shear_injective : Injective shear := fun q q' e => by
  have e0 := congrArg (fun x : E => x 0) e
  have e1 := congrArg (fun x : E => x 1) e
  have e2 := congrArg (fun x : E => x 2) e
  simp only [shear, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, WithLp.ofLp_toLp] at e0 e1 e2
  have h1 : q.1 = q'.1 := by linarith
  have hp : q.2 * (1 + (q.1 : ℂ) * I) = q'.2 * (1 + (q'.1 : ℂ) * I) :=
    Complex.ext (by linarith) (by linarith)
  rw [← h1] at hp
  exact Prod.ext h1 (mul_right_cancel₀ (shearPoint_ne_zero q.1) hp)

/-- The derivative of the shear is injective. -/
theorem fderiv_shear_injective (q : ℝ × ℂ) : Injective (fderiv ℝ shear q) := by
  -- the shear has a smooth left inverse
  let G : E → ℝ × ℂ := fun x => ((x 2 - x 0) * 8,
    (((2 / 3 * x 1 - 1 : ℝ) : ℂ) + ((-(x 2 + x 0) * 8 : ℝ) : ℂ) * I) /
      (1 + (((x 2 - x 0) * 8 : ℝ) : ℂ) * I))
  have hpr : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : E => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hG : ContDiff ℝ ∞ G := by
    have h8 : ContDiff ℝ ∞ fun x : E => (x 2 - x 0) * 8 :=
      ((hpr 2).sub (hpr 0)).mul contDiff_const
    refine h8.prodMk (ContDiff.mul ?_ ((contDiff_const.add
      ((ofRealCLM.contDiff.comp h8).mul contDiff_const)).inv fun x => shearPoint_ne_zero _))
    exact (ofRealCLM.contDiff.comp ((contDiff_const.mul (hpr 1)).sub contDiff_const)).add
      ((ofRealCLM.contDiff.comp (((hpr 2).add (hpr 0)).neg.mul contDiff_const)).mul contDiff_const)
  have hid : G ∘ shear = id := funext fun x => by
    have hn := shearPoint_ne_zero x.1
    have h8 : (shear x 2 - shear x 0) * 8 = x.1 := by simp [shear]; ring
    refine Prod.ext h8 ?_
    show _ / (1 + (((shear x 2 - shear x 0) * 8 : ℝ) : ℂ) * I) = x.2
    rw [h8, div_eq_iff hn]
    refine Complex.ext ?_ ?_ <;> simp [shear] <;> ring
  have h := (fderiv_comp q (hG.differentiable (by simp) _)
    (contDiff_shear.differentiable (by simp) q)).symm
  rw [hid, fderiv_id] at h
  exact Injective.of_comp (f := fderiv ℝ G (shear q)) fun v w e => by
    simpa using (DFunLike.congr_fun h v).symm.trans (Eq.trans e (DFunLike.congr_fun h w))

/-- A sheared point of the window lies in the slab of a crossing. -/
theorem shear_mem_crossingSlab {q : ℝ × ℂ} (hq : q ∈ window) :
    shear q ∈ Canon.Link.crossingSlab := by
  obtain ⟨h1, h2⟩ := hq
  have hsq : normSq (1 + (q.1 : ℂ) * I) ≤ 5 := by
    simp [normSq_apply]
    nlinarith [sq_abs q.1, abs_nonneg q.1]
  have hp : ‖q.2 * (1 + (q.1 : ℂ) * I)‖ < 12 := by
    rw [norm_mul]
    have h3 : ‖1 + (q.1 : ℂ) * I‖ ≤ 12 / 5 := by
      rw [Complex.norm_def, Real.sqrt_le_left (by norm_num)]
      linarith
    nlinarith [norm_nonneg q.2, norm_nonneg (1 + (q.1 : ℂ) * I)]
  have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hp)
  have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hp)
  have hu := abs_lt.1 h1
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;>
    simp only [shear, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, WithLp.ofLp_toLp] <;> linarith

/-- The first strand is sheared to the branch `b`. -/
theorem shear_one (u : ℝ) : shear (u, 1) = !₂[-u / 8, 3, 0] := by
  ext j
  fin_cases j <;> simp [shear] <;> ring

/-- The second strand is sheared to the branch `a`. -/
theorem shear_neg_one (u : ℝ) : shear (u, -1) = !₂[0, 0, u / 8] := by
  ext j
  fin_cases j <;> simp [shear] <;> ring

/-- After the switch the first strand keeps its place in the plane and changes its height. -/
theorem shear_twistFactor (u : ℝ) :
    shear (u, twistFactor u) = !₂[-u / 8, 3 / 2 * (1 + switchProfile u), 0] := by
  ext j
  fin_cases j <;> simp [shear, twistFactor_mul_shearPoint] <;> ring

/-- After the switch the second strand keeps its place in the plane and changes its height. -/
theorem shear_neg_twistFactor (u : ℝ) :
    shear (u, -twistFactor u) = !₂[0, 3 / 2 * (1 - switchProfile u), u / 8] := by
  ext j
  fin_cases j <;> simp [shear, neg_mul, twistFactor_mul_shearPoint] <;> ring

/-- The first strand is what is sheared into the branch `b`. -/
theorem eq_one_of_shear {q : ℝ × ℂ} (h1 : shear q 1 = 3) (h2 : shear q 2 = 0) : q.2 = 1 := by
  simp only [shear, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_zero, WithLp.ofLp_toLp] at h1 h2
  refine mul_right_cancel₀ (shearPoint_ne_zero q.1) ?_
  rw [one_mul]
  refine Complex.ext ?_ ?_
  · rw [show (1 + (q.1 : ℂ) * I).re = 1 by simp]
    linarith
  · rw [show (1 + (q.1 : ℂ) * I).im = q.1 by simp]
    linarith

/-- The second strand is what is sheared into the branch `a`. -/
theorem eq_neg_one_of_shear {q : ℝ × ℂ} (h0 : shear q 0 = 0) (h1 : shear q 1 = 0) :
    q.2 = -1 := by
  simp only [shear, Matrix.cons_val_one, Matrix.cons_val_zero, WithLp.ofLp_toLp] at h0 h1
  refine mul_right_cancel₀ (shearPoint_ne_zero q.1) ?_
  rw [neg_one_mul]
  refine Complex.ext ?_ ?_
  · rw [show (-(1 + (q.1 : ℂ) * I)).re = -1 by simp]
    linarith
  · rw [show (-(1 + (q.1 : ℂ) * I)).im = -q.1 by simp]
    linarith

variable {n : ℕ} {L : Knot.Link (𝓡 3) E n} {D : Diagram.PlaneDiagram n}

/-- At a crossing of a diagram of a link there is a box of the link whose twist gives a link with
the same projection, the same heights over the other crossings and exchanged heights over this
one. -/
theorem exists_isBox_of_crossing (hD : D.IsProjectionOf L) {a b : Fin n} {s t : ℝ}
    (hst : D a s = D b t) (hne : ¬ Diagram.SameParam a b s t) :
    ∃ (Φ : ℝ × ℂ → E) (L' : Knot.Link (𝓡 3) E n) (D' : Diagram.PlaneDiagram n),
      IsBox L a b Φ ∧ (∀ k u, L' k u = twistMap Φ (L k u)) ∧ D'.IsProjectionOf L' ∧
        (∀ k u, D' k u = D k u) ∧
        (∀ k u, D k u ∈ D.crossings → D k u ≠ D a s → L' k u = L k u) ∧
        L' a s 2 = L b t 2 ∧ L' b t 2 = L a s 2 := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  set P := L.toPeriodOne
  have hval : ∀ (i : Fin n) (u : ℝ), P.curve i (u / (2 * π)) = L i u := fun i u => by
    show L i (2 * π * (u / (2 * π))) = _
    rw [mul_div_cancel₀ u hp.ne']
  have hne' : ¬ Canon.SameParam (a, s / (2 * π)) (b, t / (2 * π)) := by
    rintro ⟨hab, k, hk⟩
    exact hne ⟨hab, -k, by field_simp at hk; push_cast; linear_combination -hk⟩
  have hs : P.shadow a (s / (2 * π)) = P.shadow b (t / (2 * π)) :=
    (Diagram.shadow_eq_shadow_iff hD).2 (by
      rwa [mul_div_cancel₀ s hp.ne', mul_div_cancel₀ t hp.ne'])
  obtain ⟨c, hc⟩ := (Canon.Link.eventually_isCrossingChart hD.isGeneric_toPeriodOne hne' hs).exists
  set Ψ := Canon.Link.crossingLift P a b (s / (2 * π)) (t / (2 * π)) c
  set Φ : ℝ × ℂ → E := Ψ ∘ shear
  have hs0 : L a s 0 = L b t 0 ∧ L a s 1 = L b t 1 := by
    simpa [Canon.Link.shadow, hval] using hs
  have hb : ∀ u : ℝ, L b (t - 2 * π * c / 8 * u) = P.curve b (t / (2 * π) + c * (-u / 8)) :=
    fun u => by
      show _ = L b (2 * π * (t / (2 * π) + c * (-u / 8)))
      congr 1
      field_simp
      ring
  have ha : ∀ u : ℝ, L a (s + 2 * π * c / 8 * u) = P.curve a (s / (2 * π) + c * (u / 8)) :=
    fun u => by
      show _ = L a (2 * π * (s / (2 * π) + c * (u / 8)))
      congr 1
      field_simp
  have hbu : ∀ u : ℝ, Φ (u, 1) = L b (t - 2 * π * c / 8 * u) := fun u => by
    show Ψ (shear (u, 1)) = _
    rw [shear_one, hb]
    ext j
    fin_cases j <;> simp [Ψ, Canon.Link.crossingLift, hval, hs0.1, hs0.2]
  have hau : ∀ u : ℝ, Φ (u, -1) = L a (s + 2 * π * c / 8 * u) := fun u => by
    show Ψ (shear (u, -1)) = _
    rw [shear_neg_one, ha]
    ext j
    fin_cases j <;> simp [Ψ, Canon.Link.crossingLift, hval]
  have hd : ∀ q, fderiv ℝ Φ q = (fderiv ℝ Ψ (shear q)).comp (fderiv ℝ shear q) := fun q =>
    fderiv_comp q (Canon.Link.contDiff_crossingLift.differentiable (by simp) _)
      (contDiff_shear.differentiable (by simp) q)
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  have hr : 0 < 2 * π * c / 8 := by have := hc.pos; positivity
  have hbox : IsBox L a b Φ := by
    refine ⟨((Canon.Link.contDiff_crossingLift.comp contDiff_shear).contMDiff).contMDiffOn,
      fun q hq q' hq' e => shear_injective
        (hc.injOn (shear_mem_crossingSlab hq) (shear_mem_crossingSlab hq') e),
      fun q hq => ?_, fun k u q hq e => ?_, ⟨t, _, hr, fun u _ => hbu u⟩,
      ⟨s, _, hr, fun u _ => hau u⟩⟩
    · rw [mfderiv_eq_fderiv, hd q]
      have hinj := (hc.immersed _ (shear_mem_crossingSlab hq)).comp (fderiv_shear_injective q)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
        (f := ((fderiv ℝ Ψ (shear q)).comp (fderiv ℝ shear q)).toLinearMap)).1 hinj⟩
    · rcases hc.inter _ (shear_mem_crossingSlab hq) k (u / (2 * π))
        ((hval k u).trans e) with ⟨hk, h0, h1, -⟩ | ⟨hk, h1, h2, -⟩
      · exact .inr ⟨hk, eq_neg_one_of_shear h0 h1⟩
      · exact .inl ⟨hk, eq_one_of_shear h1 h2⟩
  obtain ⟨L', hL'⟩ := hbox.exists_twistedLink
  -- the twisted link has the same projection
  have hwin : ∀ k u, L k u ∈ Φ '' window → ∃ y : ℝ, |y| < 2 ∧
      ((L k u = Φ (y, 1) ∧ L' k u = Φ (y, twistFactor y)) ∨
        (L k u = Φ (y, -1) ∧ L' k u = Φ (y, -twistFactor y))) := by
    rintro k u ⟨⟨y, z⟩, hy, e⟩
    refine ⟨y, hy.1, ?_⟩
    rcases hbox.inter k u _ hy e.symm with ⟨-, h2⟩ | ⟨-, h2⟩ <;> obtain rfl : z = _ := h2
    · exact .inl ⟨e.symm, by rw [hL', ← e, hbox.twistMap_segment_one hy.1]⟩
    · exact .inr ⟨e.symm, by rw [hL', ← e, hbox.twistMap_segment_neg_one hy.1]⟩
  have hfix : ∀ k u, L k u ∉ Φ '' window → L' k u = L k u := fun k u hu => by
    rw [hL', hbox.twistMap_of_notMem fun h => hu (image_mono core_subset_window h)]
  have hproj : ∀ k u, L' k u 0 = L k u 0 ∧ L' k u 1 = L k u 1 := fun k u => by
    by_cases hu : L k u ∈ Φ '' window
    · obtain ⟨y, -, ⟨e, e'⟩ | ⟨e, e'⟩⟩ := hwin k u hu <;> rw [e, e'] <;>
        simp [Φ, Ψ, Canon.Link.crossingLift, shear_one, shear_neg_one, shear_twistFactor,
          shear_neg_twistFactor]
    · rw [hfix k u hu]
      exact ⟨rfl, rfl⟩
  have hgen' : L'.toPeriodOne.IsGeneric := by
    have hsh : L'.toPeriodOne.shadow = P.shadow := funext fun i => funext fun v =>
      Prod.ext (hproj i _).1 (hproj i _).2
    have h := hD.isGeneric_toPeriodOne
    refine ⟨fun i v => ?_, fun p q r hp hq hr e e' => ?_, fun p q hp hq hpq e => ?_⟩
    · rw [hsh]; exact h.immersed i v
    · rw [hsh] at e e'; exact h.double p q r hp hq hr e e'
    · rw [hsh] at e ⊢; exact h.transverse p q hp hq hpq e
  obtain ⟨D', hD'⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne hgen'
  have hD'D : ∀ k u, D' k u = D k u := fun k u => by
    rw [hD'.1, hD.1]
    simp [Diagram.vertProj, (hproj k u).1, (hproj k u).2]
  refine ⟨Φ, L', D', hbox, hL', hD', hD'D, fun k u hcr hks => ?_, ?_, ?_⟩
  · by_cases hu : L k u ∈ Φ '' window
    · exfalso
      obtain ⟨⟨y, z⟩, hy, e⟩ := hu
      have hku : D k u = Diagram.vertProj (Φ (y, z)) := by rw [e]; exact hD.1 k u
      obtain ⟨⟨l, v⟩, -, hlv, hsh⟩ := (Diagram.isDoublePoint_toPeriodOne_iff hD k
        (u / (2 * π))).2 (by rwa [mul_div_cancel₀ u hp.ne'])
      have hy0 : y ≠ 0 := fun h0 => hks <| by
        rw [hku, hD.1]
        rcases hbox.inter k u _ hy e.symm with ⟨-, h2⟩ | ⟨-, h2⟩ <;> obtain rfl : z = _ := h2
        · rw [h0, hbu, mul_zero, sub_zero]
          ext j
          fin_cases j <;> simp [Diagram.vertProj, hs0.1, hs0.2]
        · rw [h0, hau, mul_zero, add_zero]
      have hch := hc.shadow_inter _ (shear_mem_crossingSlab hy) l v (by
        rw [hsh]
        show P.shadow k (u / (2 * π)) = (Φ (y, z) 0, Φ (y, z) 1)
        rw [e]
        exact Prod.ext (by simp [Canon.Link.shadow, hval]) (by simp [Canon.Link.shadow, hval]))
      rcases hbox.inter k u _ hy e.symm with ⟨hk, h2⟩ | ⟨hk, h2⟩ <;> obtain rfl : z = _ := h2
      · -- the branch `b`
        rcases hch with ⟨-, h0, -⟩ | ⟨hl, -, m, hm⟩
        · rw [shear_one] at h0
          exact hy0 (by simpa using h0)
        · obtain ⟨-, j, hj⟩ := L.injective' k b u (t - 2 * π * c / 8 * y) (e.symm.trans (hbu y))
          rw [shear_one] at hm
          refine hlv ⟨hl.trans hk.symm, j - m, ?_⟩
          simp only [Matrix.cons_val_zero] at hm ⊢
          rw [div_eq_iff hp.ne', hm]
          push_cast
          field_simp at hj ⊢
          linear_combination hj
      · -- the branch `a`
        rcases hch with ⟨hl, -, m, hm⟩ | ⟨-, h0, -⟩
        · obtain ⟨-, j, hj⟩ := L.injective' k a u (s + 2 * π * c / 8 * y) (e.symm.trans (hau y))
          rw [shear_neg_one] at hm
          refine hlv ⟨hl.trans hk.symm, j - m, ?_⟩
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hm ⊢
          rw [div_eq_iff hp.ne', hm]
          push_cast
          field_simp at hj ⊢
          linear_combination hj
        · rw [shear_neg_one] at h0
          exact hy0 (by simpa using h0)
    · exact hfix k u hu
  · have h0 : L a s = Φ (0, -1) := by rw [hau, mul_zero, add_zero]
    rw [hL', h0, hbox.twistMap_segment_neg_one (by simp)]
    show Ψ (shear (0, -twistFactor 0)) 2 = _
    rw [shear_neg_twistFactor]
    simp [Ψ, Canon.Link.crossingLift, hval, switchProfile_of_abs_le]
    ring
  · have h0 : L b t = Φ (0, 1) := by rw [hbu, mul_zero, sub_zero]
    rw [hL', h0, hbox.twistMap_segment_one (by simp)]
    show Ψ (shear (0, twistFactor 0)) 2 = _
    rw [shear_twistFactor]
    simp [Ψ, Canon.Link.crossingLift, hval, switchProfile_of_abs_le]

end Kirby.CrossingCircle

end
