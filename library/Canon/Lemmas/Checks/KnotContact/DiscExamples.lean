/-
Discs without a sign, and the translates of a disc.
-/
import Canon.Lemmas.Supplements.KnotContact.CanonicalSigns
import Canon.Lemmas.KnotContact.DiscTranslate
import Canon.Lemmas.KnotContact.StripMap

/-!
# Discs for the algebra of a conormal torus

Every chord has a disc without a sign, the cylinder over it.  A disc can be translated in the
symplectisation, so that there are infinitely many discs in each class.

## Main definition

* `Checks.ConormalDGA.translate`: the disc with its covectors multiplied by a positive number.

## Main results

* `Checks.ConormalDGA.exists_forall_not_hasSign`: a disc without a sign.
* `Checks.ConormalDGA.infinite_setOf_isRigid`: the translates of a rigid disc.
-/

noncomputable section

namespace Checks.ConormalDGA

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- **The cylinder over a chord has no sign.** -/
theorem exists_forall_not_hasSign (hJ : IsCylindrical J) (c : ReebChord K) :
    ∃ D : ConeDisc K J, D.positive = c ∧ ∀ (cap : ∀ c : ReebChord K, CappingOperator J c) σ,
      ¬ D.HasSign cap σ := by
  have h (σ : ℝ) : IsAsymptoticTo (stripMap c 0) 0 σ c := ⟨1, one_pos, fun n =>
    ⟨1, one_pos, 0, 0, fun w hw _ => by
      rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase)) (fun v hv => by
        simp [stripMap_exp c 0 hv.1 hv.2, chordCylinder, smul_smul]) hw n]
      simp⟩⟩
  refine ⟨⟨1, fun _ => 0, Subsingleton.strictMono _, stripMap c 0, c, fun _ => c, fun z hz =>
    (contDiffAt_stripMap c 0 hz.1 (by simpa using hz.2 0)).contDiffWithinAt,
    fun z _ => stripMap_snd_ne_zero c 0 z,
    fun z hz => fderivWithin_stripMap hJ c 0 hz.1 (by simpa using hz.2 0),
    fun s hs => stripMap_mem_cone c 0 (hs 0), h 1, fun _ => h (-1), hJ⟩, rfl, fun cap σ hσ => ?_⟩
  simpa [ConeDisc.IsRigid] using Supplements.isRigid_of_hasSign hσ

/-- Convergence to a chord is kept by scaling the covectors. -/
theorem isAsymptoticTo_scale {u : ℂ → Phase} {x σ a : ℝ} {c : ReebChord K}
    (hu : IsAsymptoticTo u x σ c) (ha : 0 < a) :
    IsAsymptoticTo (fun z => covectorScale ha.ne' (u z)) x σ c := by
  obtain ⟨b, hb, hd⟩ := hu
  refine ⟨a * b, mul_pos ha hb, fun n => ?_⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := hd n
  set L : Phase →L[ℝ] Phase := (covectorScale ha.ne').toContinuousLinearMap
  refine ⟨δ, hδ, ‖L‖ * C, R, fun w hw hr => ?_⟩
  have e : (fun w => ((covectorScale ha.ne' (u (x + Complex.exp w))).1 - (chordCylinder c w).1,
      (Real.exp (c.length / Real.pi * w.re))⁻¹ • (covectorScale ha.ne' (u (x + Complex.exp w))).2 -
        (a * b) • c.start.2)) = covectorScale ha.ne' ∘ fun w =>
      ((u (x + Complex.exp w)).1 - (chordCylinder c w).1,
        (Real.exp (c.length / Real.pi * w.re))⁻¹ • (u (x + Complex.exp w)).2 - b • c.start.2) :=
    funext fun w => Prod.ext rfl (by
      simp only [Function.comp_apply, covectorScale_apply]
      rw [smul_sub, smul_smul a b, smul_comm])
  rw [e, ContinuousLinearEquiv.iteratedFDerivWithin_comp_left _ _ uniqueDiffOn_endStrip hw,
    mul_assoc]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hC w hw hr) (norm_nonneg _))

/-- The disc with its covectors multiplied by `a`. -/
def translate (D : ConeDisc K J) {a : ℝ} (ha : 0 < a) : ConeDisc K J where
  arity := D.arity
  puncture := D.puncture
  puncture_strictMono := D.puncture_strictMono
  toFun z := covectorScale ha.ne' (D.toFun z)
  positive := D.positive
  negative := D.negative
  contDiffOn := (covectorScale ha.ne').contDiff.comp_contDiffOn D.contDiffOn
  fibre_ne_zero z hz := smul_ne_zero ha.ne' (D.fibre_ne_zero z hz)
  holomorphic z hz := by
    show fderivWithin ℝ (covectorScale ha.ne' ∘ D.toFun) upperHalf z 1 +
      J (covectorScale ha.ne' (D.toFun z))
        (fderivWithin ℝ (covectorScale ha.ne' ∘ D.toFun) upperHalf z Complex.I) = 0
    rw [ContinuousLinearEquiv.comp_fderivWithin _
      (show UniqueDiffWithinAt ℝ upperHalf z from uniqueDiffWithinAt_upper hz.1)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      covectorScale_apply, D.cylindrical.apply_scale _ a (D.fibre_ne_zero z hz) ha]
    exact (map_add (covectorScale ha.ne') _ _).symm.trans
      ((congrArg (covectorScale ha.ne') (D.holomorphic z hz)).trans (map_zero _))
  boundary s hs := by
    obtain ⟨h0, t, ht, hi⟩ := D.boundary s hs
    exact ⟨smul_ne_zero ha.ne' h0, t, ht, by
      rw [covectorScale_apply, real_inner_smul_left, hi, mul_zero]⟩
  asymptotic_positive := isAsymptoticTo_scale D.asymptotic_positive ha
  asymptotic_negative i := isAsymptoticTo_scale (D.asymptotic_negative i) ha
  cylindrical := D.cylindrical

/-- **A rigid disc has infinitely many translates.** -/
theorem infinite_setOf_isRigid (D : ConeDisc K J) (hD : D.IsRigid) :
    {E : ConeDisc K J | E.positive = D.positive ∧ E.IsRigid}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => translate D n.cast_add_one_pos)
    (fun m n h => ?_) fun n => ⟨rfl, hD⟩
  have hI : Complex.I ∈ puncturedHalf D.puncture := ⟨zero_le_one, fun i h => by
    simpa using congrArg Complex.im h⟩
  have h1 := congrArg (fun E => (E.toFun Complex.I).2) h
  simpa using smul_left_injective ℝ (D.fibre_ne_zero _ hI) h1

end Checks.ConormalDGA

end
