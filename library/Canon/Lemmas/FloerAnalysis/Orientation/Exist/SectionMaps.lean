/-
Changes of sections by fields of linear maps and by shifts of time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.BoundedDeriv
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Conjugation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming

/-!
# Changes of sections of the strip

A field of invertible linear maps with bounded derivatives that is real on the edges, and a shift
of time, change the decaying sections linearly, with the point evaluations corresponding; both
carry a Cauchy-Riemann operator to another one.

## Main definitions

* `FloerAnalysis.Orientation.fieldMul`: multiplication by a field.
* `FloerAnalysis.Orientation.fieldChange`: the change of sections by a field.
* `FloerAnalysis.Orientation.shiftChange`: the change of sections by a shift of time.

## Main results

* `FloerAnalysis.Orientation.fieldOperator_fieldMul`: the conjugate of an operator by a field.
* `FloerAnalysis.Orientation.fieldOperator_stripShift`: the shifted operator.
-/

open scoped ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Multiplication by a field of linear maps. -/
def fieldMul (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun ξ p := G p (ξ p)
  map_add' ξ η := by
    funext p
    simp only [Pi.add_apply, map_add]
  map_smul' c ξ := by
    funext p
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- The value of the product. -/
@[simp]
theorem fieldMul_apply (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ξ : ℝ × ℝ → Fin d → ℂ)
    (p : ℝ × ℝ) : fieldMul G ξ p = G p (ξ p) :=
  rfl

/-- Fields inverse to each other, with bounded derivatives and real on the edges, change the
sections: `G` carries new unknowns to old ones and `H` old right-hand sides to new ones. -/
def fieldChange (hG : HasBoundedDeriv G strip) (hH : HasBoundedDeriv H strip)
    (hinv : ∀ p ∈ strip, ∀ v, H p (G p v) = v ∧ G p (H p v) = v)
    (hre : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v, v ∈ realVectors d → G p v ∈ realVectors d ∧
      H p v ∈ realVectors d) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) where
  out := fieldMul H
  back := fieldMul G
  bijOn_out := by
    have off : ∀ {f : ℝ × ℝ → Fin d → ℂ}, f ∈ stripTargets d → ∀ p ∉ strip, f p = 0 :=
      fun hf => hf.1
    refine ⟨fun f hf => clm_apply_mem_stripTargets hH hf, fun f hf g hg e => funext fun p => ?_,
      fun f hf => ⟨fieldMul G f, clm_apply_mem_stripTargets hG hf, funext fun p => ?_⟩⟩
    · by_cases hp : p ∈ strip
      · have := congrArg (G p) (congrFun e p)
        simpa [fieldMul_apply, (hinv p hp _).2] using this
      · rw [off hf p hp, off hg p hp]
    · by_cases hp : p ∈ strip
      · simp [fieldMul_apply, (hinv p hp _).1]
      · simp [fieldMul_apply, off hf p hp]
  bijOn_back := by
    have hm : ∀ {K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, HasBoundedDeriv K strip →
        (∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v, v ∈ realVectors d → K p v ∈ realVectors d) →
        ∀ ξ ∈ stripSections d, fieldMul K ξ ∈ stripSections d := fun hK hr ξ hξ =>
      ⟨clm_apply_mem_stripTargets hK hξ.1, fun t =>
        ⟨hr _ ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩ (Or.inl rfl) _ (hξ.2 t).1,
          hr _ ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩ (Or.inr rfl) _ (hξ.2 t).2⟩⟩
    refine ⟨fun ξ hξ => hm hG (fun p hp he v hv => (hre p hp he v hv).1) ξ hξ,
      fun f hf g hg e => funext fun p => ?_, fun f hf => ⟨fieldMul H f,
        hm hH (fun p hp he v hv => (hre p hp he v hv).2) f hf, funext fun p => ?_⟩⟩
    · by_cases hp : p ∈ strip
      · have := congrArg (H p) (congrFun e p)
        simpa [fieldMul_apply, (hinv p hp _).1] using this
      · rw [hf.1.1 p hp, hg.1.1 p hp]
    · by_cases hp : p ∈ strip
      · simp [fieldMul_apply, (hinv p hp _).2]
      · simp [fieldMul_apply, hf.1.1 p hp]
  form_mem := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨p, ℓ.comp (G p), hp, rfl⟩
  exists_form := by
    rintro q' ⟨p, ℓ, hp, rfl⟩
    refine ⟨_, ⟨p, ℓ.comp (H p), hp, rfl⟩, fun u _ => ?_⟩
    simp [fieldMul_apply, (hinv p hp _).1]

/-- Shifts of time as linear maps. -/
def shiftMap (c : ℝ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun := stripShift c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two shifts add. -/
theorem stripShift_stripShift (a b : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    stripShift a (stripShift b f) = stripShift (a + b) f := by
  funext p
  simp [stripShift, sub_sub]

/-- No shift changes nothing. -/
theorem stripShift_zero (f : ℝ × ℝ → Fin d → ℂ) : stripShift 0 f = f := by
  funext p
  simp [stripShift]

/-- Shifts of time keep the admitted unknowns. -/
theorem stripShift_mem_stripSections (c : ℝ) {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripSections d) :
    stripShift c f ∈ stripSections d :=
  ⟨stripShift_mem_stripTargets c hf.1, fun t => hf.2 (t - c)⟩

variable (d) in
/-- A shift of time changes the sections. -/
def shiftChange (c : ℝ) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) where
  out := shiftMap c
  back := shiftMap (-c)
  bijOn_out :=
    ⟨fun f hf => stripShift_mem_stripTargets c hf, fun f _ g _ e => by
      have h := congrArg (stripShift (-c)) (show stripShift c f = stripShift c g from e)
      simpa [stripShift_stripShift, stripShift_zero] using h,
    fun f hf => ⟨stripShift (-c) f, stripShift_mem_stripTargets (-c) hf,
      show stripShift c (stripShift (-c) f) = f by simp [stripShift_stripShift, stripShift_zero]⟩⟩
  bijOn_back :=
    ⟨fun f hf => stripShift_mem_stripSections (-c) hf, fun f _ g _ e => by
      have h := congrArg (stripShift c) (show stripShift (-c) f = stripShift (-c) g from e)
      simpa [stripShift_stripShift, stripShift_zero] using h,
    fun f hf => ⟨stripShift c f, stripShift_mem_stripSections c hf,
      show stripShift (-c) (stripShift c f) = f by simp [stripShift_stripShift, stripShift_zero]⟩⟩
  form_mem := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨(p.1, p.2 - -c), ℓ, ⟨hp.1, mem_univ _⟩, rfl⟩
  exists_form := by
    rintro q' ⟨p, ℓ, hp, rfl⟩
    refine ⟨_, ⟨(p.1, p.2 - c), ℓ, ⟨hp.1, mem_univ _⟩, rfl⟩, fun u _ => ?_⟩
    show ℓ (u p) = ℓ (u (p.1, p.2 - c - -c))
    simp

/-- The operator applied to a multiple `G ξ` is `G` applied to the conjugate operator. -/
theorem fieldOperator_fieldMul {A B A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {ξ : ℝ × ℝ → Fin d → ℂ} (hG : ContDiffOn ℝ ∞ G strip) (hξ : ContDiffOn ℝ ∞ ξ strip)
    (hA : ∀ p ∈ strip, ∀ v, A p (G p v) = G p (A' p v))
    (hB : ∀ p ∈ strip, ∀ v, fderivWithin ℝ G strip p (1, 0) v +
      A p (fderivWithin ℝ G strip p (0, 1) v) + B p (G p v) = G p (B' p v)) :
    fieldOperator A B (fieldMul G ξ) = fieldMul G (fieldOperator A' B' ξ) := by
  funext p
  by_cases hp : p ∈ strip
  · have hu : UniqueDiffWithinAt ℝ strip p :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp
    have hd := fderivWithin_clm_apply hu ((hG p hp).differentiableWithinAt (by simp))
      ((hξ p hp).differentiableWithinAt (by simp))
    have hmul : fieldMul G ξ = fun q => G q (ξ q) := rfl
    simp only [fieldOperator, if_pos hp, hmul, hd, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_add, fieldMul_apply, hA p hp]
    rw [← hB p hp (ξ p)]
    abel
  · simp [fieldOperator, hp, fieldMul_apply]

/-- The operator commutes with a shift of time that moves its coefficients along. -/
theorem fieldOperator_stripShift (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℝ)
    (ξ : ℝ × ℝ → Fin d → ℂ) :
    fieldOperator (fun p => A (p.1, p.2 - c)) (fun p => B (p.1, p.2 - c)) (stripShift c ξ) =
      stripShift c (fieldOperator A B ξ) := by
  funext p
  have hiff : (p.1, p.2 - c) ∈ strip ↔ p ∈ strip := by simp [strip]
  by_cases hp : p ∈ strip
  · have he : stripShift c ξ = fun q => ξ (((0 : ℝ), -c) + q) := by
      funext q
      simp [stripShift, sub_eq_add_neg, Prod.add_def, add_comm]
    have hd : fderivWithin ℝ (stripShift c ξ) strip p = fderivWithin ℝ ξ strip (p.1, p.2 - c) := by
      rw [he, fderivWithin_comp_add_left, vadd_strip]
      congr 1
      simp [sub_eq_add_neg, Prod.add_def, add_comm]
    simp [fieldOperator, stripShift, hp, hiff.2 hp, ← hd]
  · simp [fieldOperator, stripShift, hp, hiff]

end FloerAnalysis.Orientation
