import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Twists

variable (c : ℂ)

lemma T_norm (θ : ℝ → ℝ) (z : ℂ) : ‖rotAbout c θ z - c‖ = ‖z - c‖ := by
  simp [rotAbout]

lemma T_comp (θ θ' : ℝ → ℝ) (z : ℂ) :
    rotAbout c θ (rotAbout c θ' z) = rotAbout c (θ + θ') z := by
  rw [rotAbout, T_norm]
  simp only [rotAbout, add_sub_cancel_left, Pi.add_apply, Circle.exp_add, Circle.coe_mul]
  ring

lemma T_zero (z : ℂ) : rotAbout c 0 z = z := by
  simp [rotAbout]

lemma T_neg (θ : ℝ → ℝ) (z : ℂ) : rotAbout c (-θ) (rotAbout c θ z) = z := by
  rw [T_comp, neg_add_cancel, T_zero]

lemma T_neg' (θ : ℝ → ℝ) (z : ℂ) : rotAbout c θ (rotAbout c (-θ) z) = z := by
  simpa using T_neg c (-θ) z

lemma T_cont (θ θ₀ : ℝ → ℝ) (hθ : Continuous θ) (hθ₀ : Continuous θ₀) :
    Continuous fun p : ℝ × ℂ => rotAbout c (p.1 • θ + θ₀) p.2 := by
  simp only [rotAbout, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : Continuous fun x : ℝ => (Circle.exp x : ℂ) :=
    continuous_subtype_val.comp Circle.exp.continuous
  fun_prop

lemma T_eq_of_exp (θ θ' : ℝ → ℝ) (h : ∀ ρ, Circle.exp (θ ρ) = Circle.exp (θ' ρ)) (z : ℂ) :
    rotAbout c θ z = rotAbout c θ' z := by
  simp [rotAbout, h]

end Twists

namespace Twists

lemma T_cont1 (c : ℂ) (θ : ℝ → ℝ) (hθ : Continuous θ) : Continuous (rotAbout c θ) := by
  unfold rotAbout
  have : Continuous fun x : ℝ => (Circle.exp x : ℂ) :=
    continuous_subtype_val.comp Circle.exp.continuous
  fun_prop

variable {n : ℕ} {j : Fin n} {a b : ℝ}

/-- the rotation angle is trivial at model points off the annulus -/
def Fix (n : ℕ) (j : Fin n) (a b : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ z ∈ modelSurface n, ‖z - ctr n j‖ ∉ Icc a b → Circle.exp (θ ‖z - ctr n j‖) = 1

lemma maps (hR : Room n j a b) {θ : ℝ → ℝ} (hθ : Fix n j a b θ) {z : ℂ}
    (hz : z ∈ modelSurface n) : rotAbout (ctr n j) θ z ∈ modelSurface n := by
  by_cases h : ‖z - ctr n j‖ ∈ Icc a b
  · exact hR.mem_model _ (by rwa [T_norm])
  · rw [rotAbout, hθ z hz h]
    simpa using hz

lemma fix_neg {θ : ℝ → ℝ} (hθ : Fix n j a b θ) : Fix n j a b (-θ) := by
  intro z hz h
  simp [hθ z hz h]

lemma fix_of_profile {k : ℤ} {θ : ℝ → ℝ} (hp : IsProfile a b k θ) : Fix n j a b θ := by
  intro z _ h
  rcases lt_or_ge (‖z - ctr n j‖) a with h' | h'
  · rw [hp.eq_zero _ h'.le, Circle.exp_zero]
  · have : b ≤ ‖z - ctr n j‖ := by
      by_contra h''
      exact h ⟨h', (not_le.mp h'').le⟩
    rw [hp.eq_turns _ this, Circle.exp_two_pi_mul_int]

/-- the profile normalised to vanish at the free end of the annulus -/
def tilde (n : ℕ) (j : Fin n) (k : ℤ) (θ : ℝ → ℝ) : ℝ → ℝ :=
  if (j : ℕ) = 0 then θ else fun ρ => θ ρ - 2 * π * k

lemma tilde_cont {k : ℤ} {θ : ℝ → ℝ} (hθ : Continuous θ) : Continuous (tilde n j k θ) := by
  unfold tilde
  split_ifs
  · exact hθ
  · fun_prop

lemma tilde_exp (k : ℤ) (θ : ℝ → ℝ) (ρ : ℝ) :
    Circle.exp (tilde n j k θ ρ) = Circle.exp (θ ρ) := by
  unfold tilde
  split_ifs
  · rfl
  · rw [Circle.exp_sub, Circle.exp_two_pi_mul_int, div_one]

lemma fix_tilde (hR : Room n j a b) {k : ℤ} {θ : ℝ → ℝ} (hp : IsProfile a b k θ) (u : ℝ) :
    Fix n j a b (u • tilde n j k θ) := by
  intro z hz h
  suffices tilde n j k θ ‖z - ctr n j‖ = 0 by simp [this]
  have hR3 := hR.edge
  unfold tilde
  by_cases hj : (j : ℕ) = 0
  · simp only [hj, if_true] at hR3 ⊢
    have h1 : ‖z - ctr n j‖ ≤ b := by
      simp only [ctr, hj, if_true, sub_zero, hR3]
      exact hz.1
    have : ‖z - ctr n j‖ < a := by
      by_contra h'
      exact h ⟨not_lt.1 h', h1⟩
    exact hp.eq_zero _ this.le
  · simp only [hj, if_false] at hR3 ⊢
    have h1 : a ≤ ‖z - ctr n j‖ := by
      simp only [ctr, hj, if_false, hR3]
      exact hz.2 j hj
    have : b ≤ ‖z - ctr n j‖ := by
      by_contra h'
      exact h ⟨h1, (not_le.mp h').le⟩
    rw [hp.eq_turns _ this, sub_self]

/-- the model boundary circles meet no open annulus that lies in the model -/
lemma not_mem_aux (hR : Room n j a b) (z : ℂ) (g : ℝ → ℂ) (hg : Continuous g) (hg0 : g 0 = z)
    (hout : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∉ modelSurface n) : ‖z - ctr n j‖ ∉ Ioo a b := by
  intro hz
  have hU : IsOpen (g ⁻¹' {w : ℂ | ‖w - ctr n j‖ ∈ Ioo a b}) :=
    isOpen_Ioo.preimage (by fun_prop) |>.preimage hg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 (by simpa [hg0] using hz)
  set s : ℝ := min (ε / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsε : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact hout s ⟨hs0, hs1⟩ (hR.mem_model _ (Ioo_subset_Icc_self (hball hsε)))

lemma not_mem (hR : Room n j a b) (i : Fin n) (w : Circle) :
    ‖modelParam n i w - ctr n j‖ ∉ Ioo a b := by
  by_cases hi : (i : ℕ) = 0
  · refine not_mem_aux hR _ (fun s => ((1 + s : ℝ) : ℂ) * w) (by fun_prop)
      (by simp [modelParam, hi]) ?_
    intro s hs hm
    have := hm.1
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [hs.1])] at this
    linarith [hs.1]
  · have hn : 0 < n := Fin.pos i
    have hr : 0 < modelRadius n := by unfold modelRadius; positivity
    refine not_mem_aux hR _
      (fun s => modelCentre n i + (((1 - s) * modelRadius n : ℝ) : ℂ) * conj (w : ℂ))
      (by fun_prop) (by simp [modelParam, hi]) ?_
    intro s hs hm
    have := hm.2 i hi
    rw [add_sub_cancel_left, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith [hs.2])] at this
    nlinarith [hs.1]

end Twists

namespace Twists

lemma T_cont0 (c : ℂ) (θ : ℝ → ℝ) (hθ : Continuous θ) :
    Continuous fun p : ℝ × ℂ => rotAbout c (p.1 • θ) p.2 := by
  simp only [rotAbout, Pi.smul_apply, smul_eq_mul]
  have : Continuous fun x : ℝ => (Circle.exp x : ℂ) :=
    continuous_subtype_val.comp Circle.exp.continuous
  fun_prop

lemma T_inj (c : ℂ) (θ : ℝ → ℝ) {z w : ℂ} (h : rotAbout c θ z = rotAbout c θ w) : z = w := by
  rw [← T_neg c θ z, h, T_neg]

lemma prof_ioo {a b : ℝ} {k : ℤ} {θ : ℝ → ℝ} (hp : IsProfile a b k θ) (ρ : ℝ)
    (hρ : ρ ∉ Ioo a b) : Circle.exp (θ ρ) = 1 := by
  rcases le_or_gt ρ a with h | h
  · rw [hp.eq_zero _ h, Circle.exp_zero]
  · have : b ≤ ρ := by
      by_contra h'
      exact hρ ⟨h, not_le.mp h'⟩
    rw [hp.eq_turns _ this, Circle.exp_two_pi_mul_int]

lemma prof_mix {a b : ℝ} {k : ℤ} {θ θ' : ℝ → ℝ} (hp : IsProfile a b k θ)
    (hp' : IsProfile a b k θ') (u : ℝ) : IsProfile a b k (u • (θ' - θ) + θ) := by
  refine ⟨by have := hp.continuous; have := hp'.continuous; fun_prop, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · simp [hp.eq_zero ρ hρ, hp'.eq_zero ρ hρ]
  · simp [hp.eq_turns ρ hρ, hp'.eq_turns ρ hρ]

variable {n : ℕ} (Q : StandardSurface n) {j : Fin n} {a b : ℝ}

/-- the chart conjugate of a rotation preserving the model -/
def hm (hR : Room n j a b) (θ : ℝ → ℝ) (hc : Continuous θ) (hθ : Fix n j a b θ) :
    Q.carrier ≃ₜ Q.carrier where
  toFun x := Q.chart.symm ⟨rotAbout (ctr n j) θ (Q.chart x), maps hR hθ (Q.chart x).2⟩
  invFun x :=
    Q.chart.symm ⟨rotAbout (ctr n j) (-θ) (Q.chart x), maps hR (fix_neg hθ) (Q.chart x).2⟩
  left_inv x := by
    apply Q.chart.injective
    apply Subtype.ext
    simp [T_neg]
  right_inv x := by
    apply Q.chart.injective
    apply Subtype.ext
    simp [T_neg']
  continuous_toFun := Q.chart.symm.continuous.comp
    (((T_cont1 _ θ hc).comp (continuous_subtype_val.comp Q.chart.continuous)).subtype_mk _)
  continuous_invFun := Q.chart.symm.continuous.comp
    (((T_cont1 _ (-θ) hc.neg).comp (continuous_subtype_val.comp Q.chart.continuous)).subtype_mk _)

lemma hm_chart (hR : Room n j a b) (θ : ℝ → ℝ) (hc : Continuous θ) (hθ : Fix n j a b θ)
    (x : Q.carrier) : (Q.chart (hm Q hR θ hc hθ x) : ℂ) = rotAbout (ctr n j) θ (Q.chart x) := by
  show (Q.chart (Q.chart.symm _) : ℂ) = _
  rw [Homeomorph.apply_symm_apply]

lemma hm_param (hR : Room n j a b) (θ : ℝ → ℝ) (hc : Continuous θ) (hθ : Fix n j a b θ)
    (hθ' : ∀ ρ, ρ ∉ Ioo a b → Circle.exp (θ ρ) = 1) (i : Q.boundaryIndex) (t : stdPLCircle) :
    hm Q hR θ hc hθ (Q.param i t) = Q.param i t := by
  apply Q.chart.injective
  apply Subtype.ext
  rw [hm_chart]
  obtain ⟨i', rfl⟩ := Q.numbering.surjective i
  rw [Q.chart_param, rotAbout, hθ' _ (not_mem hR i' _)]
  simp

/-- the extended-surface homeomorphism of a profile -/
def hom (hI : IdIso) (hR : Room n j a b) {k : ℤ} {θ : ℝ → ℝ} (hp : IsProfile a b k θ) :
    Homeo Q.toExtendedSurface Q.toExtendedSurface where
  toHomeomorph := hm Q hR θ hp.continuous (fix_of_profile hp)
  map_param i := ⟨i, hm_param Q hR θ hp.continuous _ (prof_ioo hp) i⟩
  isOrientationPreserving := by
    let H : C(unitInterval × Q.carrier, Q.carrier) :=
      ⟨fun p => Q.chart.symm ⟨rotAbout (ctr n j) ((p.1 : ℝ) • tilde n j k θ) (Q.chart p.2),
        maps hR (fix_tilde hR hp p.1) (Q.chart p.2).2⟩,
       Q.chart.symm.continuous.comp (((T_cont0 _ _ (tilde_cont hp.continuous)).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (Q.chart.continuous.comp continuous_snd)))).subtype_mk _)⟩
    have key := hI Q.toExtendedSurface H (fun t x y hxy => by
      have h1 := congrArg (fun w => (Q.chart w : ℂ)) hxy
      simp only [H, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at h1
      exact Q.chart.injective (Subtype.ext (T_inj _ _ h1))) (fun x => by
      apply Q.chart.injective
      apply Subtype.ext
      simp [H, T_zero])
    convert key using 2
    ext x
    apply Q.chart.injective
    apply Subtype.ext
    rw [ContinuousMap.coe_mk, hm_chart]
    simp only [Homeomorph.apply_symm_apply, Set.Icc.coe_one, one_smul]
    exact T_eq_of_exp _ _ _ (fun ρ => (tilde_exp k θ ρ).symm) _
  map_form x y := by
    rw [Q.form_eq_zero]
    rfl

end Twists

open StandardSurfaceConstruction.Twists in
theorem profEx (hI : IdIso) : ProfEx := by
  intro n Q j a b k θ hR hp
  refine ⟨⟨hom Q hI hR hp, fun x => hm_chart Q hR θ hp.continuous (fix_of_profile hp) x,
    fun i t => hm_param Q hR θ hp.continuous (fix_of_profile hp) (prof_ioo hp) i t⟩, ?_⟩
  intro θ' h h' hp' hh hh'
  have hpu : ∀ u : unitInterval, IsProfile a b k ((u : ℝ) • (θ' - θ) + θ) :=
    fun u => prof_mix hp hp' u
  refine ⟨⟨⟨fun p => Q.chart.symm ⟨rotAbout (ctr n j) ((p.1 : ℝ) • (θ' - θ) + θ) (Q.chart p.2),
      maps hR (fix_of_profile (hpu p.1)) (Q.chart p.2).2⟩,
    Q.chart.symm.continuous.comp (((T_cont _ _ _ (hp'.continuous.sub hp.continuous) hp.continuous).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (Q.chart.continuous.comp continuous_snd)))).subtype_mk _)⟩,
    fun x => ?_, fun x => ?_⟩, fun t => ⟨hom Q hI hR (hpu t), fun x => rfl⟩⟩
  · apply Q.chart.injective
    apply Subtype.ext
    simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    rw [hh x]
    simp
  · apply Q.chart.injective
    apply Subtype.ext
    simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    rw [hh' x]
    simp

end StandardSurfaceConstruction

end
