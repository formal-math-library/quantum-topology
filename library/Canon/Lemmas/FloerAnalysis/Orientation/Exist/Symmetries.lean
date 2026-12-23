/-
Translations and turns of normal forms and their effect on orientations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps

/-!
# Symmetries of normal forms

An invertible change of sections that carries the normal forms of one pair of ends to those of
another, continuously, pulls orientations back.  Translations form a connected group, so they
keep every orientation.

## Main results

* `FloerAnalysis.Orientation.IsModelSign.pullback`: orientations are pulled back.
* `FloerAnalysis.Orientation.IsModelSign.translate`: translations keep orientations.
* `FloerAnalysis.Orientation.IsModelSign.pullback_turn`: turns pull orientations back.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {R : Realisation (sectionSubmodule d) (targetSubmodule d) (stripForms d) W E}
  {L : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → W →L[ℝ] E} {a b : Fin d → ℝ}
  {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Carrying a border along two pairs of maps in turn. -/
theorem transport_transport {U T : Type*} (e₁ e₂ : T → T) (e₁' e₂' : U → U) (f : Border U T) :
    (f.transport e₁ e₁').transport e₂ e₂' = f.transport (e₂ ∘ e₁) (e₁' ∘ e₂') := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  rfl

/-- Carrying a border along identities. -/
theorem transport_id {U T : Type*} (f : Border U T) : f.transport id id = f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  rfl

omit [CompleteSpace W] [CompleteSpace E] in
/-- An orientation pulled back along a change of sections. -/
theorem IsModelSign.pullback {a' b' : Fin d → ℝ} (hM : ModelRealisation R L) (ha : IsGeneric a)
    (hb : IsGeneric b)
    (C : SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d))
    (Φ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (hP : ∀ S, IsPotential a b S → IsPotential a' b' (Φ S))
    (hc : ∀ (S : ℝ → _), IsSupContinuous S (Icc 0 1) →
      IsSupContinuous (fun τ => Φ (S τ)) (Icc 0 1))
    (hC : ∀ S, IsPotential a b S → ∀ u ∈ stripSections d,
      modelOperator (Φ S) u = C.out (modelOperator S (C.back u)))
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign a' b' sgn) :
    IsModelSign a b (fun S f => sgn (Φ S) (f.transport C.out C.back)) := by
  have hI : ∀ S, IsPotential a b S → C.Intertwines (modelOperator S) (modelOperator (Φ S)) :=
    fun S hS => ⟨(hM.realises a b S ha hb hS).isLinearMap,
      fun u hu => (hM.realises a b S ha hb hS).mapsTo ⟨u, hu⟩, hC S hS⟩
  refine ⟨fun S f hS hf => h.eq_one_or _ _ (hP S hS) (C.isFraming (hI S hS) hf),
    fun S f g hS hf hg => ?_, fun S f g σ hS hSc hf hg hσ => ?_⟩
  · rw [h.mul_relSign _ _ _ (hP S hS) (C.isFraming (hI S hS) hf) (C.isFraming (hI S hS) hg)]
    exact congrArg _ (C.relSign_transport (hI S hS) hf hg)
  · exact h.transport (fun τ => Φ (S τ)) _ _ σ (fun τ hτ => hP _ (hS τ hτ)) (hc S hSc)
      (C.isFraming (hI _ (hS 0 (left_mem_Icc.2 zero_le_one))) hf)
      (C.isFraming (hI _ (hS 1 (right_mem_Icc.2 zero_le_one))) hg)
      (C.transportSign (fun τ hτ => hI _ (hS τ hτ)) hf hg hσ)

/-- A translated function has the same limits at the ends. -/
theorem convergesAtEnd_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : ConvergesAtEnd f l σ) (c : ℝ) :
    ConvergesAtEnd (fun q => f (q.1, q.2 - c)) l σ := by
  intro n
  obtain ⟨δ, hδ, C, R₀, hC⟩ := h n
  refine ⟨δ, hδ, |C| * Real.exp (δ * |c|), R₀ + |c|, fun p hp hR => ?_⟩
  have he : (fun q => f (q.1, q.2 - c) - l q.1) =
      fun q => (fun q => f q - l q.1) (q + ((0 : ℝ), -c)) := by
    funext q
    simp [sub_eq_add_neg, Prod.add_def]
  rw [he, iteratedFDerivWithin_comp_add_right (f := fun q => f q - l q.1) n, vadd_strip, mul_assoc,
    ← Real.exp_add]
  have hR' : R₀ ≤ ((σ : ℤ) : ℝ) * (p + ((0 : ℝ), -c)).2 := by
    simp only [Prod.snd_add]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hR ⊢ <;>
      linarith [abs_le.1 (le_refl |c|)]
  refine (hC _ ⟨by simpa using hp.1, mem_univ _⟩ hR').trans ?_
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans ?_
  gcongr
  have h := abs_sub_abs_le_abs_sub p.2 c
  simp only [Prod.snd_add]
  rw [← sub_eq_add_neg]
  nlinarith

/-- A translated potential. -/
theorem IsPotential.translate (hS : IsPotential a b S) (c : ℝ) :
    IsPotential a b fun q => S (q.1, q.2 - c) :=
  ⟨hS.contDiffOn.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
    fun _ hp => ⟨hp.1, mem_univ _⟩, convergesAtEnd_translate hS.left c,
    convergesAtEnd_translate hS.right c⟩

/-- Translated paths of potentials stay continuous. -/
theorem IsSupContinuous.translate {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    {S : P → ℝ × ℝ → F} {K : Set P} (h : IsSupContinuous S K) (c : ℝ) :
    IsSupContinuous (fun τ q => S τ (q.1, q.2 - c)) K := fun τ₀ hτ₀ ε hε =>
  (h τ₀ hτ₀ ε hε).mono fun _ hτ _ hp => hτ _ ⟨hp.1, mem_univ _⟩

/-- The translated normal form is conjugate to the normal form. -/
theorem modelOperator_translate (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℝ)
    (u : ℝ × ℝ → Fin d → ℂ) : modelOperator (fun q => S (q.1, q.2 - c)) u =
      (shiftChange d c).out (modelOperator S ((shiftChange d c).back u)) := by
  show _ = stripShift c (modelOperator S (stripShift (-c) u))
  rw [← fieldOperator_stripShift, stripShift_stripShift, add_neg_cancel, stripShift_zero]

/-- **Translations keep orientations.** -/
theorem IsModelSign.translate (hM : ModelRealisation R L) (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign a b sgn) (c : ℝ) (f : StripBorder d) (hS : IsPotential a b S)
    (hf : IsModelFraming f S) :
    sgn (fun q => S (q.1, q.2 - c)) (f.transport (stripShift c) (stripShift (-c))) = sgn S f := by
  have hpull : ∀ c : ℝ, IsModelSign a b fun S f =>
      sgn (fun q => S (q.1, q.2 - c)) (f.transport (shiftChange d c).out (shiftChange d c).back) :=
    fun c => h.pullback hM ha hb (shiftChange d c) (fun S q => S (q.1, q.2 - c))
      (fun S hS => hS.translate c) (fun S hS => hS.translate c)
      (fun S _ u _ => modelOperator_translate S c u)
  -- the sign of a translation is the square of that of half of it
  obtain ⟨η, hη, hall⟩ := h.exists_eq_mul hM ha hb (hpull (c / 2))
  have hI : (shiftChange d (c / 2)).Intertwines (modelOperator S)
      (modelOperator fun q => S (q.1, q.2 - c / 2)) :=
    ⟨(hM.realises a b S ha hb hS).isLinearMap,
      fun u hu => (hM.realises a b S ha hb hS).mapsTo ⟨u, hu⟩,
      fun u _ => modelOperator_translate S (c / 2) u⟩
  have h1 := hall S f hS hf
  have h2 := hall _ _ (hS.translate (c / 2)) ((shiftChange d (c / 2)).isFraming hI hf)
  simp only [transport_transport] at h2
  have e : ((shiftChange d (c / 2)).out : _ → _) ∘ (shiftChange d (c / 2)).out =
      (stripShift c : (ℝ × ℝ → Fin d → ℂ) → _) := funext fun u => by
    show stripShift (c / 2) (stripShift (c / 2) u) = _
    rw [stripShift_stripShift, add_halves]
  have e' : ((shiftChange d (c / 2)).back : _ → _) ∘ (shiftChange d (c / 2)).back =
      (stripShift (-c) : (ℝ × ℝ → Fin d → ℂ) → _) := funext fun u => by
    show stripShift (-(c / 2)) (stripShift (-(c / 2)) u) = _
    rw [stripShift_stripShift, ← neg_add, add_halves]
  rw [e, e', h1, ← mul_assoc,
    show η * η = 1 by rcases hη with e | e <;> simp [e], one_mul] at h2
  convert h2 using 2
  funext q
  rw [sub_sub, add_halves]

/-- The rotation of the first coordinate is smooth with bounded derivatives. -/
theorem hasBoundedDeriv_endRotation (φ : Fin d → ℝ) :
    HasBoundedDeriv (fun q : ℝ × ℝ => TR.endRotation φ q.1) strip :=
  hasBoundedDeriv_of_endLimits ((TR.contDiff_endRotation φ).comp contDiff_fst).contDiffOn
    (EndLimit.of_fst (TR.contDiff_endRotation φ).contDiffOn 1)
    (EndLimit.of_fst (TR.contDiff_endRotation φ).contDiffOn (-1))

/-- Rotations compose by adding their speeds. -/
theorem endRotation_comp (φ ψ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    TR.endRotation φ s (TR.endRotation ψ s v) = TR.endRotation (φ + ψ) s v := by
  funext k
  simp only [TR.endRotation_apply, Pi.add_apply, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The rotation of speed zero is the identity. -/
theorem endRotation_zero_speed (s : ℝ) (v : Fin d → ℂ) :
    TR.endRotation (0 : Fin d → ℝ) s v = v := by
  funext k
  simp

/-- The two turns are inverse to each other. -/
theorem turn_inv (k : ℤ) (s : ℝ) (v : Fin d → ℂ) :
    TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s
      (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s v) = v := by
  rw [endRotation_comp, show shiftEnd (-k) (0 : Fin d → ℝ) + shiftEnd k 0 = 0 from funext fun i => by
    simp only [shiftEnd, Pi.add_apply, Pi.zero_apply]
    split <;> push_cast <;> ring, endRotation_zero_speed]

/-- A turn is one on the two edges. -/
theorem endRotation_shiftEnd_edge (k : ℤ) {s : ℝ} (he : s = 0 ∨ s = 1) (v : Fin d → ℂ) :
    TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s v = v := by
  funext i
  rcases he with h | h
  · simp [TR.endRotation_apply, h]
  · simp only [TR.endRotation_apply, h, shiftEnd, Complex.ofReal_one, mul_one]
    split
    · rw [show ((((0 : Fin d → ℝ) i + 2 * Real.pi * k : ℝ)) : ℂ) * Complex.I =
          k * (2 * Real.pi * Complex.I) by push_cast [Pi.zero_apply]; ring,
        Complex.exp_int_mul_two_pi_mul_I, one_mul]
    · simp

/-- The derivatives of a field of turns. -/
theorem fderivWithin_turn (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    fderivWithin ℝ (fun q : ℝ × ℝ => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) strip p
        (1, 0) =
      (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1).comp (diagI (shiftEnd k (0 : Fin d → ℝ))) ∧
    fderivWithin ℝ (fun q : ℝ × ℝ => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) strip p
        (0, 1) = 0 := by
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1
  have h := ((TR.hasDerivAt_endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).hasFDerivWithinAt (s := strip)
  have := h.fderivWithin (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp)
  rw [show fderivWithin ℝ G strip p = _ from this]
  exact ⟨by simp [diagI], by simp⟩

variable (d) in
/-- The change of sections by a turn of the first coordinate. -/
def turnChange (k : ℤ) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) :=
  fieldChange (G := fun q => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1)
    (H := fun q => TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) q.1)
    (hasBoundedDeriv_endRotation _) (hasBoundedDeriv_endRotation _)
    (fun q _ v => ⟨turn_inv k q.1 v, by simpa using turn_inv (-k) q.1 v⟩)
    fun q _ he _ hv => ⟨(endRotation_shiftEnd_edge k he _).symm ▸ hv,
      (endRotation_shiftEnd_edge (-k) he _).symm ▸ hv⟩

/-- The change of sections by a turn is that of `turnSection`. -/
theorem turnChange_maps (k : ℤ) : (turnChange d k).out = turnSection k ∧
    (turnChange d k).back = turnSection (-k) := by
  refine ⟨rfl, LinearMap.ext fun u => funext fun q => ?_⟩
  show TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1 (u q) = _
  simp [turnSection]

/-- The end of a turned potential. -/
theorem diagI_shiftEnd (k : ℤ) (a : Fin d → ℝ) (s : ℝ) :
    (TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s).comp
        ((diagI a).comp (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s)) +
      diagI (shiftEnd k (0 : Fin d → ℝ)) = diagI (shiftEnd k a) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e : TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s
      (diagI a (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s v)) = diagI a v := by
    conv_rhs => rw [← turn_inv k s v]
    funext i
    simp only [diagI, CR.diagTerm_apply, TR.endRotation_apply]
    ring
  simp only [add_apply, ContinuousLinearMap.comp_apply, e]
  funext i
  simp only [diagI, CR.diagTerm_apply, Pi.add_apply, shiftEnd, Pi.zero_apply]
  split <;> push_cast <;> ring

/-- A turned potential has the shifted ends. -/
theorem IsPotential.turn (hS : IsPotential a b S) (k : ℤ) :
    IsPotential (shiftEnd k a) (shiftEnd k b) (turnPotential k S) := by
  have hG : ∀ n : ℤ, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      TR.endRotation (shiftEnd n (0 : Fin d → ℝ)) q.1 := fun n =>
    (TR.contDiff_endRotation _).comp contDiff_fst
  have key : ∀ {c : Fin d → ℝ} {σ : ℤˣ}, ConvergesAtEnd S (fun _ => diagI c) σ →
      ConvergesAtEnd (turnPotential k S) (fun _ => diagI (shiftEnd k c)) σ := by
    intro c σ h
    have h1 := endLimit_of_convergesAtEnd (R := 0) (hS.contDiffOn.mono inter_subset_left)
      contDiffOn_const h
    have h2 := (((EndLimit.of_fst (TR.contDiff_endRotation (shiftEnd (-k) (0 : Fin d → ℝ))).contDiffOn
      σ).mul (h1.mul (EndLimit.of_fst
        (TR.contDiff_endRotation (shiftEnd k (0 : Fin d → ℝ))).contDiffOn σ)))).add
      (EndLimit.const (diagI (shiftEnd k (0 : Fin d → ℝ))) σ)
    exact (h2.congr_limit (m := fun _ => diagI (shiftEnd k c))
      fun s _ => (diagI_shiftEnd k c s).symm).convergesAtEnd
  exact ⟨((hG (-k)).contDiffOn.clm_comp (hS.contDiffOn.clm_comp (hG k).contDiffOn)).add
    contDiffOn_const, key hS.left, key hS.right⟩

/-- Turned paths of potentials stay continuous. -/
theorem IsSupContinuous.turn {P : Type*} [TopologicalSpace P]
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set P} (h : IsSupContinuous S K)
    (k : ℤ) : IsSupContinuous (fun τ => turnPotential k (S τ)) K := by
  obtain ⟨C, hC⟩ := (hasBoundedDeriv_endRotation (shiftEnd (-k) (0 : Fin d → ℝ))).2 0
  obtain ⟨C', hC'⟩ := (hasBoundedDeriv_endRotation (shiftEnd k (0 : Fin d → ℝ))).2 0
  intro τ₀ hτ₀ ε hε
  filter_upwards [h τ₀ hτ₀ (ε / ((|C| + 1) * (|C'| + 1))) (by positivity)] with τ hτ p hp
  have a₁ := hC p hp
  have a₂ := hC' p hp
  rw [norm_iteratedFDerivWithin_zero] at a₁ a₂
  set G := TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1
  set G' := TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1
  calc ‖turnPotential k (S τ) p - turnPotential k (S τ₀) p‖
      = ‖G.comp ((S τ p - S τ₀ p).comp G')‖ := by
        simp only [turnPotential, add_sub_add_right_eq_sub, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.sub_comp, G, G']
    _ ≤ ‖G‖ * (‖S τ p - S τ₀ p‖ * ‖G'‖) := (G.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (|C| + 1) * (ε / ((|C| + 1) * (|C'| + 1)) * (|C'| + 1)) := by
        gcongr
        · linarith [le_abs_self C]
        · exact hτ p hp
        · linarith [le_abs_self C']
    _ = ε := by field_simp

/-- The turned normal form is conjugate to the normal form. -/
theorem modelOperator_turn (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k : ℤ) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : u ∈ stripSections d) : modelOperator (turnPotential k S) u =
      (turnChange d k).out (modelOperator S ((turnChange d k).back u)) := by
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1 with hG
  show _ = fieldMul _ (fieldOperator (fun _ => Gauge.mulI d) S (fieldMul G u))
  rw [fieldOperator_fieldMul (G := G) ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn hu.1.2.1
    (A' := fun _ => Gauge.mulI d) (B' := turnPotential k S)
    (fun p _ v => by simp only [Gauge.mulI_apply, hG, TR.endRotation_smul_I])
    fun p hp v => ?_]
  · funext p
    exact (turn_inv k p.1 _).symm
  · rw [show fderivWithin ℝ G strip p (1, 0) = _ from (fderivWithin_turn k hp).1,
      show fderivWithin ℝ G strip p (0, 1) = _ from (fderivWithin_turn k hp).2]
    simp only [zero_apply, map_zero, add_zero, hG, turnPotential, add_apply, map_add,
      ContinuousLinearMap.comp_apply]
    rw [show TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1
      (TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1
        (S p (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 v))) =
        S p (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 v) from by
      simpa using turn_inv (-k) p.1 (S p (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 v))]
    rw [add_comm]

omit [CompleteSpace W] [CompleteSpace E] in
/-- Turns pull orientations back. -/
theorem IsModelSign.pullback_turn (hM : ModelRealisation R L) (ha : IsGeneric a) (hb : IsGeneric b)
    (k : ℤ) {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign (shiftEnd k a) (shiftEnd k b) sgn) :
    IsModelSign a b fun S f =>
      sgn (turnPotential k S) (f.transport (turnSection k) (turnSection (-k))) := by
  have := h.pullback hM ha hb (turnChange d k) (turnPotential k) (fun S hS => hS.turn k)
    (fun S hS => hS.turn k) fun S _ u hu => modelOperator_turn S k hu
  simpa only [(turnChange_maps (d := d) k).1, (turnChange_maps (d := d) k).2] using this

end FloerAnalysis.Orientation
