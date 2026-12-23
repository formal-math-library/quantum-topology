/-
The term of interpolating data is continuous in the connection and the extra coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermParts
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularHomotopy
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianContinuity
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingFields

/-!
# Nearby terms of interpolating data

On a fixed path of frames the term beside the moving Hessian is Lipschitz, uniformly in the time,
in the supremum of the connection and the norm of the sequence of extra coefficients, in the
operator norm of square mean.

* `FarTopology.InstantonClosed.Cylinder.exists_norm_homotopyTerm_withPath_sub_le`: the bound.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] in
/-- A continuous map on a compact space is bounded by a constant that is not negative. -/
theorem exists_norm_le_of_compact {Y : Type*} [NormedAddCommGroup Y] {Z : M → Y}
    (hZ : Continuous Z) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ‖Z x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn hZ.continuousOn
  exact ⟨max R 0, le_max_right _ _, fun x => (hR x trivial).trans (le_max_left _ _)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] in
/-- A smooth family that rests outside `[0, 1]` is bounded. -/
theorem exists_norm_le_of_rest {Y : Type*} [NormedAddCommGroup Y] {Z : ℝ → M → Y}
    (hZ : Continuous fun p : ℝ × M => Z p.1 p.2) (hl : ∀ t ≤ 0, Z t = Z 0)
    (hr : ∀ t, 1 ≤ t → Z t = Z 1) : ∃ R : ℝ, 0 ≤ R ∧ ∀ t x, ‖Z t x‖ ≤ R := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hZ.continuousOn
  refine ⟨max R 0, le_max_right _ _, fun t x => le_trans ?_ (le_max_left _ _)⟩
  rcases le_total t 0 with h | h
  · rw [hl t h]
    exact hR (0, x) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
  rcases le_total 1 t with h1 | h1
  · rw [hr t h1]
    exact hR (1, x) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  · exact hR (t, x) ⟨⟨h, h1⟩, trivial⟩

/-- A multiplication is bounded by the supremum of its values. -/
theorem norm_mulField_le {Z : M → imaginaryValues →L[ℝ] imaginaryValues}
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x, ‖Z x‖ ≤ R) (u : PairFields e) : ‖mulField Z hZ u‖ ≤ R * ‖u‖ :=
  norm_le_mul_of_pointwise hR fun x => by
    rw [mulField_apply]
    exact ((Z x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))

/-- Switched sums are near if their parts are. -/
theorem norm_switch_sub_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) {x x' y y' z z' : V} {a b c : ℝ} (hx : ‖x' - x‖ ≤ a)
    (hy : ‖y' - y‖ ≤ b) (hz : ‖z' - z‖ ≤ c) :
    ‖(1 - σ) • x' + σ • y' + z' - ((1 - σ) • x + σ • y + z)‖ ≤ a + b + c := by
  rw [add_sub_add_comm, add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) hz)
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hσ.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hσ.1)).trans hx
  · rw [norm_smul, Real.norm_of_nonneg hσ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans hy

/-- Differences with a common first part. -/
theorem norm_sub_sub_sub_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (L : V →ₗ[ℝ] V)
    {p b b' x x' : V} {β δ : ℝ} (hb : ‖b' - b‖ ≤ β) (hx : ‖L (x' - x)‖ ≤ δ) :
    ‖p - b' - L x' - (p - b - L x)‖ ≤ β + δ := by
  rw [show p - b' - L x' - (p - b - L x) = -(b' - b) + -L (x' - x) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le hb) ((norm_neg _).trans_le hx))

variable (H : Homotopy P π P' π')

/-- The matrices back from the moving frame are bounded for all times. -/
theorem exists_abs_transition_from_frame_le :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t x a b, |(H.frame t).transition e x a b| ≤ R := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_rest
    (Z := fun t x => fun a b => (H.frame t).transition e x a b)
    (continuous_pi fun a => continuous_pi fun b =>
      (contMDiff_transition_from_frame H a b).continuous)
    (fun t ht => by rw [H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
  refine ⟨R, hR0, fun t x a b => le_trans ?_ (hR t x)⟩
  exact le_trans (norm_le_pi_norm (fun b => (H.frame t).transition e x a b) b)
    (norm_le_pi_norm (fun a b => (H.frame t).transition e x a b) a)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- A matrix moves the supremum of a difference boundedly. -/
theorem norm_matForm_sub_le {T : M → Matrix (Fin 3) (Fin 3) ℝ} {R ρ : ℝ} (hR : 0 ≤ R)
    (hT : ∀ x a b, |T x a b| ≤ R) {A A' : Form M} (hd : ∀ a x, ‖A' a x - A a x‖ ≤ ρ) (a : Fin 3)
    (x : M) : ‖matForm T A' a x - matForm T A a x‖ ≤ 3 * R * ρ := by
  simp only [matForm, ← Finset.sum_sub_distrib, ← smul_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => R * ρ) fun b _ => ?_).trans_eq
    (by simp; ring))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hT x a b) (hd b x) (norm_nonneg _) hR

/-- The bracket with a form is bounded by its supremum. -/
theorem exists_norm_bracketMap_formField_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : Form M}
    (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ), (∀ a x, ‖A' a x - A a x‖ ≤ ρ) →
      ∀ u : PairFields e, 0 ≤ ρ →
        ‖bracketMap (formField e A' hA') u - bracketMap (formField e A hA) u‖ ≤ C * ρ * ‖u‖ := by
  obtain ⟨Cv, hCv, hCvb⟩ := exists_norm_formField_apply_le (e := e)
  refine ⟨‖hessianBracket‖ * Cv, by positivity, fun {A A'} hA hA' ρ hd u hρ => ?_⟩
  have hdd : IsConnection (A' - A) := by
    simpa [sub_eq_add_neg] using hA'.add (hA.smul (-1))
  have heq : formField e A' hA' - formField e A hA = formField e (A' - A) hdd :=
    toPair_injective (by
      rw [map_sub, toPair_formField, toPair_formField, toPair_formField]
      exact Prod.ext (sub_zero _) rfl)
  rw [← LinearMap.sub_apply, ← map_sub, heq]
  refine norm_le_mul_of_pointwise (by positivity) fun x => ?_
  rw [bracketMap_apply, mul_assoc ‖hessianBracket‖]
  exact (hessianBracket.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hCvb _ hdd ρ hd x) (norm_nonneg _)) (norm_nonneg _))

/-- **The parts of two terms**: if the parts are near, so are the terms. -/
theorem norm_term_sub_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (Z Om Im : Module.End ℝ V) (b b' X Y Y' W X' W' : Module.End ℝ V) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) {O I β x y z : ℝ} (hO0 : 0 ≤ O) (hxyz : 0 ≤ x + y + z)
    (hO : ∀ v, ‖Om v‖ ≤ O * ‖v‖) (hI : ∀ v, ‖Im v‖ ≤ I * ‖v‖) (hb : ∀ v, ‖b' v - b v‖ ≤ β * ‖v‖)
    (hX : ∀ v, ‖X' v - X v‖ ≤ x * ‖v‖) (hY : ∀ v, ‖Y' v - Y v‖ ≤ y * ‖v‖)
    (hW : ∀ v, ‖W' v - W v‖ ≤ z * ‖v‖) (u : V) :
    ‖(Z - b' - Om * ((1 - σ) • X' + σ • Y' + W') * Im) u -
      (Z - b - Om * ((1 - σ) • X + σ • Y + W) * Im) u‖ ≤
        (β + O * (x + y + z) * I) * ‖u‖ := by
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  have h := norm_switch_sub_le hσ (hX (Im u)) (hY (Im u)) (hW (Im u))
  rw [← add_mul, ← add_mul] at h
  refine (norm_sub_sub_sub_le Om (hb u) ((hO _).trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (hI u) hxyz)) hO0))).trans_eq ?_
  ring

variable [T2Space M]

/-- The moved derivatives of the second gradient are near. -/
theorem exists_norm_movedDeriv_sub_le (e : OrientedFrame o) (P' : PerturbationFamily e')
    (π' : P'.Element) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ), 0 < ρ →
      (∀ a x, ‖A' a x - A a x‖ ≤ ρ) → ∀ v : PairFields e,
        ‖((mulField (e := e) _ (contMDiff_secondOuter (e := e) (e' := e')) *
            (frameFields e e').toLinearEquiv.conj (gradientDerivEnd P' π' hA') *
            mulField (e := e) _ (contMDiff_secondInner (e := e) (e' := e'))) : End ℝ (PairFields e)) v -
          ((mulField (e := e) _ (contMDiff_secondOuter (e := e) (e' := e')) *
            (frameFields e e').toLinearEquiv.conj (gradientDerivEnd P' π' hA) *
            mulField (e := e) _ (contMDiff_secondInner (e := e) (e' := e'))) : End ℝ (PairFields e)) v‖ ≤ C * ρ * ‖v‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_sub_le_mul P'
  obtain ⟨O, hO0, hO⟩ :=
    exists_norm_le_of_compact (contMDiff_secondOuter (e := e) (e' := e')).continuous
  obtain ⟨I, hI0, hI⟩ :=
    exists_norm_le_of_compact (contMDiff_secondInner (e := e) (e' := e')).continuous
  have hn : 0 ≤ P'.norm π' := tsum_nonneg fun i => mul_nonneg (P'.weight_pos i).le (abs_nonneg _)
  refine ⟨O * (K * P'.norm π') * I, by positivity, fun {A A'} hA hA' ρ hρ hd v => ?_⟩
  set J := mulField (e := e) _ (contMDiff_secondInner (e := e) (e' := e'))
  have hJ : ‖J v‖ ≤ I * ‖v‖ := norm_mulField_le _ hI0 hI v
  simp only [Module.End.mul_apply, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm]
  rw [← map_sub, ← map_sub]
  refine (norm_mulField_le _ hO0 hO _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (mul_le_mul_of_nonneg_left ((hK π' hA hA' ρ hρ hd _).trans ?_) hO0).trans_eq
    (show O * (K * P'.norm π' * ρ * (I * ‖v‖)) = _ by ring)
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left hJ (by positivity)

/-- The derivatives of the gradients of nearby extra coefficients are near. -/
theorem exists_norm_coeffDeriv_sub_le (a : lp (fun _ : ℕ => P.Element) 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : lp (fun _ : ℕ => P.Element) 1) (t : ℝ) {A A' : Form M} (hA : IsConnection A)
      (hA' : IsConnection A') (ρ : ℝ), 0 < ρ → (∀ i x, ‖A' i x - A i x‖ ≤ ρ) →
        ∀ v : PairFields e, ‖gradientDerivEnd P (coeffElement (withPath H q) t) hA' v -
          gradientDerivEnd P (coeffElement (withPath H a) t) hA v‖ ≤ C * (ρ + ‖q - a‖) * ‖v‖ := by
  have := P.completeSpace_element
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_sub_le_mul P
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradientDerivEnd_le_norm P
  obtain ⟨-, hpath⟩ := contDiff_coefficientPath P
  obtain ⟨L₀, hL₀, hpath₀⟩ := hpath 0
  have hpath₀' : ∀ b t, P.norm (coefficientPath P b t) ≤ L₀ * ‖b‖ := fun b t =>
    (norm_iteratedFDeriv_zero (f := coefficientPath P b) (x := t)).symm.trans_le (hpath₀ b t)
  obtain ⟨Kc, hKc⟩ := H.coeff_bound 0
  have hcb : ∀ t, P.norm (coeffElement H t) ≤ |Kc| := fun t => by
    have h := (hKc t).2
    simp only [iteratedDeriv_zero] at h
    exact h.trans (le_abs_self _)
  refine ⟨K * (|Kc| + L₀ * ‖a‖) + L * L₀, by positivity, fun q t {A A'} hA hA' ρ hρ hd v => ?_⟩
  have hc : ∀ b, coeffElement (withPath H b) t = coeffElement H t + coefficientPath P b t :=
    fun b => Subtype.ext rfl
  have hsub : coefficientPath P q t = coefficientPath P a t + coefficientPath P (q - a) t := by
    have h := coefficientPath_add_smul P a (q - a) 1 t
    rwa [one_smul, one_smul, add_sub_cancel] at h
  rw [hc, hc, hsub, ← add_assoc, gradientDerivEnd_add_element, add_sub_right_comm]
  have k1 := hK (coeffElement H t + coefficientPath P a t) hA hA' ρ hρ hd v
  have k2 := hL (coefficientPath P (q - a) t) hA' v
  have hn : P.norm (coeffElement H t + coefficientPath P a t) ≤ |Kc| + L₀ * ‖a‖ :=
    (norm_add_le (coeffElement H t) _).trans (add_le_add (hcb t) (hpath₀' a t))
  refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
  rw [show ‖coefficientPath P (q - a) t‖ = P.norm (coefficientPath P (q - a) t) from rfl]
  calc K * P.norm (coeffElement H t + coefficientPath P a t) * ρ +
        L * P.norm (coefficientPath P (q - a) t)
      ≤ K * (|Kc| + L₀ * ‖a‖) * ρ + L * (L₀ * ‖q - a‖) := by gcongr; exact hpath₀' _ _
    _ ≤ (K * (|Kc| + L₀ * ‖a‖) + L * L₀) * (ρ + ‖q - a‖) := by
      rw [add_mul, ← mul_assoc L]
      gcongr
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left hρ.le

/-- **The terms of nearby extra coefficients at nearby connections are near**, at all times. -/
theorem exists_norm_homotopyTerm_withPath_sub_le (a : lp (fun _ : ℕ => P.Element) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : lp (fun _ : ℕ => P.Element) 1) (t : ℝ) {A A' : Form M}
      (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ), 0 < ρ →
        (∀ i x, ‖A' i x - A i x‖ ≤ ρ) → ∀ u : PairFields e,
          ‖homotopyTerm (withPath H q) t hA' u - homotopyTerm (withPath H a) t hA u‖ ≤
            C * (ρ + ‖q - a‖) * ‖u‖ := by
  obtain ⟨C₀, hC₀, hbr⟩ := exists_norm_bracketMap_formField_sub_le (e := e)
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_sub_le_mul P
  obtain ⟨C₁, hC₁, hmoved⟩ := exists_norm_movedDeriv_sub_le e P' π'
  obtain ⟨C₂, hC₂, hcoeff⟩ := exists_norm_coeffDeriv_sub_le H a
  obtain ⟨R, hR0, hR⟩ := exists_abs_transition_from_frame_le H
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_of_compact (Z := fun x => fun a b => e.transition e' x a b)
    (continuous_pi fun a => continuous_pi fun b => (contMDiff_transition e e' a b).continuous)
  have hl : ∀ t ≤ 0, H.frame t = H.frame 0 := fun t ht => by
    rw [H.frame_left t ht, H.frame_left 0 le_rfl]
  have hr : ∀ t, 1 ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  obtain ⟨O, hO0, hO⟩ := exists_norm_le_of_rest (Z := fun t x =>
      rootDensity e (H.frame t) x • componentMap 0 (cofactorField e (H.frame t) x))
    (isSmoothFamily_outerMultiplier H).continuous
    (fun t ht => by funext x; rw [hl t ht]) (fun t ht => by funext x; rw [hr t ht])
  obtain ⟨I, hI0, hI⟩ := exists_norm_le_of_rest (Z := fun t x =>
      (rootDensity e (H.frame t) x)⁻¹ • componentMap 0 ((H.frame t).transition e x))
    (isSmoothFamily_innerMultiplier H).continuous
    (fun t ht => by funext x; rw [hl t ht]) (fun t ht => by funext x; rw [hr t ht])
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set M₁ := 3 * R + 1
  set M₂ := 3 * S * M₁ + 1
  set D := K * P.norm π * M₁ + C₁ * M₂ + C₂ * (M₁ + 1)
  refine ⟨C₀ + O * D * I, by positivity, fun q t {A A'} hA hA' ρ hρ hd u => ?_⟩
  set T := (H.frame t).transition e
  have hA₁ : IsConnection (matForm T A) := isConnection_matForm (H.frame t) e hA
  have hA₁' : IsConnection (matForm T A') := isConnection_matForm (H.frame t) e hA'
  have hM₁ : 0 < M₁ := by positivity
  have hd₁ : ∀ i x, ‖matForm T A' i x - matForm T A i x‖ ≤ M₁ * ρ := fun i x =>
    (norm_matForm_sub_le hR0 (hR t) hd i x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ.le)
  have hd₂ : ∀ i x, ‖matForm (e.transition e') (matForm T A') i x -
      matForm (e.transition e') (matForm T A) i x‖ ≤ M₂ * ρ := fun i x =>
    (norm_matForm_sub_le hS0 (fun y a b => le_trans (norm_le_pi_norm
      (fun b => e.transition e' y a b) b) ((norm_le_pi_norm
        (fun a b => e.transition e' y a b) a).trans (hS y))) hd₁ i x).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ.le)
  rw [homotopyTerm_eq (withPath H q) t hA' hA₁' rfl (isConnection_matForm e e' hA₁') rfl,
    homotopyTerm_eq (withPath H a) t hA hA₁ rfl (isConnection_matForm e e' hA₁) rfl]
  set d := ρ + ‖q - a‖
  have hρd : ρ ≤ d := le_add_of_nonneg_right (norm_nonneg _)
  refine (norm_term_sub_le
    (mulField _ (contMDiff_slice (isSmoothFamily_velocityMultiplier H) t))
    (mulField _ (contMDiff_slice (isSmoothFamily_outerMultiplier H) t))
    (mulField _ (contMDiff_slice (isSmoothFamily_innerMultiplier H) t))
    _ _ _ _ _ _ _ _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ hO0
    (β := C₀ * ρ) (x := K * P.norm π * (M₁ * ρ)) (y := C₁ * (M₂ * ρ))
    (z := C₂ * (M₁ * ρ + ‖q - a‖)) (by positivity)
    (norm_mulField_le _ hO0 (hO t)) (norm_mulField_le _ hI0 (hI t))
    (fun v => hbr hA hA' ρ hd v hρ.le) (hK π hA₁ hA₁' _ (by positivity) hd₁)
    (hmoved _ _ _ (by positivity) hd₂) (hcoeff q t hA₁ hA₁' _ (by positivity) hd₁) u).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
  calc C₀ * ρ + O * (K * P.norm π * (M₁ * ρ) + C₁ * (M₂ * ρ) + C₂ * (M₁ * ρ + ‖q - a‖)) * I
      ≤ C₀ * d + O * (K * P.norm π * (M₁ * d) + C₁ * (M₂ * d) + C₂ * (M₁ * d + d)) * I := by
        gcongr
        exact le_add_of_nonneg_left hρ.le
    _ = (C₀ + O * D * I) * d := by simp only [D]; ring

end FarTopology.InstantonClosed.Cylinder

end
