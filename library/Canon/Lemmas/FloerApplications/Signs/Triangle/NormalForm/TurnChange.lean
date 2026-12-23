/-
The turns of the triangle as changes of sections of normal forms.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Turn
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Potential

/-!
# Turns carry normal forms to normal forms

A function on the triangle that is an integer on the edges and tends at the three corners to
integral affine functions of the first coordinate there turns normal forms into normal forms whose
ends are shifted by the three slopes, continuously, so it pulls orientations back.

## Main definitions

* `FarFloer.Signs.IsTurnPhase`: such functions, with their limits.
* `FarFloer.Signs.phaseRate`: the derivative `∂φ/∂s + i ∂φ/∂t`.
* `FarFloer.Signs.IsTurnPhase.change`: the change of sections.

## Main results

* `FarFloer.Signs.isTurnPhase_sidePhase`, `FarFloer.Signs.isTurnPhase_middlePhase`: the two turns.
* `FarFloer.Signs.IsTurnPhase.isTrianglePotential`: turned potentials.
* `FarFloer.Signs.IsTurnPhase.isModelSign`: orientations are pulled back.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation Complex
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative scaleBy triangleSections triangleTargets triangleForms)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {φ : ℝ × ℝ → ℝ} {l m r : ℤ × ℤ} {k : ℤ}
  {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The phase is an integer on the edges and tends at the left end, at the middle corner and at
the right end to the integral affine functions of `s` given by `l`, `m` and `r`. -/
structure IsTurnPhase (φ : ℝ × ℝ → ℝ) (l m r : ℤ × ℤ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ φ triangleStrip
  edge : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∃ n : ℤ, φ p = n
  left : EndLimit φ (fun s => (l.1 : ℝ) * s + l.2) (-1)
  corner : EndLimit (fun q => φ (cornerPoint q)) (fun s => (m.1 : ℝ) * s + m.2) (-1)
  right : EndLimit φ (fun s => (r.1 : ℝ) * s + r.2) 1

/-- The derivative `∂φ/∂s + i ∂φ/∂t`. -/
def phaseRate (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨fderivWithin ℝ φ strip p (1, 0), fderivWithin ℝ φ strip p (0, 1)⟩

/-- Turns by integers and opposite turns. -/
theorem phaseField_neg (φ : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) (v : Fin d → ℂ) :
    phaseField φ (-k) p (phaseField φ k p v) = v ∧ phaseField φ k p (phaseField φ (-k) p v) = v :=
  ⟨turn_inv k _ v, by simpa [phaseField] using turn_inv (-k) (φ p) v⟩

/-- A turn by an integral affine function is the turn by the multiple of the first coordinate. -/
theorem endRotation_affine (k : ℤ) (n : ℤ × ℤ) (s : ℝ) :
    FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) ((n.1 : ℝ) * s + n.2) =
      FloerAnalysis.TR.endRotation (shiftEnd (k * n.1) (0 : Fin d → ℝ)) s := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp only [FloerAnalysis.TR.endRotation_apply, shiftEnd, Pi.zero_apply]
  split
  · congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k * n.2, ?_⟩
    push_cast
    ring
  · simp

/-- A turn does not change the norm of a vector by more than a factor one. -/
theorem norm_phaseField_le (φ : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) :
    ‖(phaseField φ k p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [phaseField, FloerAnalysis.TR.endRotation_apply, norm_mul, Complex.norm_exp]
    simpa using norm_le_pi_norm v i

/-- The derivative of a turn. -/
theorem fderivWithin_phaseField {p : ℝ × ℝ} (hφ : DifferentiableWithinAt ℝ φ strip p)
    (hp : p ∈ strip) (k : ℤ) (v : ℝ × ℝ) :
    fderivWithin ℝ (phaseField φ k : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) strip p v =
      fderivWithin ℝ φ strip p v •
        (phaseField φ k p).comp (diagI (shiftEnd k (0 : Fin d → ℝ))) := by
  have h := ((FloerAnalysis.TR.hasDerivAt_endRotation (shiftEnd k (0 : Fin d → ℝ))
    (φ p)).hasFDerivAt.comp_hasFDerivWithinAt p hφ.hasFDerivWithinAt).fderivWithin
      (FloerAnalysis.TR.uniqueDiffOn_strip p hp)
  show fderivWithin ℝ ((FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ))) ∘ φ)
    strip p v = _
  rw [h]
  simp [diagI]
  rfl

/-- **The potential of a turned normal form.** -/
theorem phasePotential_eq (hφ : ContDiffOn ℝ ∞ φ triangleStrip) (k : ℤ) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    phasePotential φ k S p = (phaseField φ (-k) p).comp ((S p).comp (phaseField φ k p)) +
      (scaleBy (phaseRate φ p) (FloerAnalysis.Gauge.mulI d)).comp
        (diagI (shiftEnd k (0 : Fin d → ℝ))) := by
  have hd : DifferentiableWithinAt ℝ φ strip p :=
    (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
      ((hφ p hp).differentiableWithinAt (by simp))
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [phasePotential, fderivWithin_phaseField hd hp.1, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, map_add, map_smul, scaleBy_mulI_apply, (phaseField_neg φ k p _).1,
    FloerAnalysis.Gauge.mulI_apply]
  rw [show phaseField φ (-k) p (Complex.I • phaseField φ k p
      (diagI (shiftEnd k (0 : Fin d → ℝ)) v) : Fin d → ℂ) =
        Complex.I • diagI (shiftEnd k (0 : Fin d → ℝ)) v by
    rw [phaseField, FloerAnalysis.TR.endRotation_smul_I]
    exact congrArg _ (phaseField_neg φ k p _).1]
  funext i
  simp [phaseRate, Complex.ext_iff]
  constructor <;> ring

/-- Late at an end one is in the triangle. -/
theorem mem_of_end {σ : ℤˣ} {p : ℝ × ℝ} (hp : p ∈ strip) (ht : 1 ≤ ((σ : ℤ) : ℝ) * p.2) :
    p ∈ triangleStrip :=
  ⟨hp, fun e => by simp [mem_singleton_iff.1 e] at ht; linarith⟩

namespace IsTurnPhase

variable (h : IsTurnPhase φ l m r)
include h

/-- A turn is smooth. -/
theorem contDiffOn_phaseField (k : ℤ) :
    ContDiffOn ℝ ∞ (phaseField φ k : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) triangleStrip :=
  (FloerAnalysis.TR.contDiff_endRotation _).comp_contDiffOn h.contDiffOn

/-- The limits of a turn at the three corners. -/
theorem endLimit_phaseField (k : ℤ) :
    EndLimit (phaseField φ k) (fun s =>
        FloerAnalysis.TR.endRotation (shiftEnd (k * l.1) (0 : Fin d → ℝ)) s) (-1) ∧
      EndLimit (fun q => phaseField φ k (cornerPoint q)) (fun s =>
        FloerAnalysis.TR.endRotation (shiftEnd (k * m.1) (0 : Fin d → ℝ)) s) (-1) ∧
      EndLimit (phaseField φ k) (fun s =>
        FloerAnalysis.TR.endRotation (shiftEnd (k * r.1) (0 : Fin d → ℝ)) s) 1 := by
  have hE : ContDiff ℝ ∞ (FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ))) :=
    FloerAnalysis.TR.contDiff_endRotation _
  exact ⟨(h.left.comp_contDiff hE).congr_limit fun s _ => (endRotation_affine k l s).symm,
    (h.corner.comp_contDiff hE).congr_limit fun s _ => (endRotation_affine k m s).symm,
    (h.right.comp_contDiff hE).congr_limit fun s _ => (endRotation_affine k r s).symm⟩

/-- A turn is real on the edges. -/
theorem phaseField_edge (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (he : p.1 = 0 ∨ p.1 = 1) :
    (phaseField φ k p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨n, hn⟩ := h.edge p hp he
  rw [phaseField, hn]
  have := endRotation_affine (d := d) k (0, n) 0
  simp only [Int.cast_zero, zero_add, mul_zero] at this
  rw [this]
  exact ContinuousLinearMap.ext fun v => endRotation_shiftEnd_edge 0 (Or.inl rfl) v

/-- The rates at the three corners. -/
theorem endLimit_phaseRate :
    EndLimit (phaseRate φ) (fun _ => ((l.1 : ℝ) : ℂ)) (-1) ∧
      EndLimit (fun q => conj (cornerDerivative q) * phaseRate φ (cornerPoint q))
        (fun _ => ((m.1 : ℝ) : ℂ)) (-1) ∧
      EndLimit (phaseRate φ) (fun _ => ((r.1 : ℝ) : ℂ)) 1 := by
  have key : ∀ {f : ℝ × ℝ → ℝ} {n : ℤ × ℤ} {σ : ℤˣ},
      EndLimit f (fun s => (n.1 : ℝ) * s + n.2) σ →
        EndLimit (phaseRate f) (fun _ => ((n.1 : ℝ) : ℂ)) σ := fun {f n σ} hf => by
    refine (((hf.fderivWithin_apply (1, 0)).prodMk (hf.fderivWithin_apply (0, 1))).comp_contDiff
      Complex.equivRealProdCLM.symm.contDiff).congr_limit fun s hs => ?_
    beta_reduce
    rw [show derivWithin (fun x : ℝ => (n.1 : ℝ) * x + n.2) (Icc 0 1) s = (n.1 : ℝ) * 1 from
      (((hasDerivWithinAt_id s _).const_mul (n.1 : ℝ)).add_const (n.2 : ℝ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)]
    simp [Complex.ext_iff]
  refine ⟨key h.left, (key h.corner).congr (T₀ := 1) fun q hq ht => ?_, key h.right⟩
  have hτ : q.2 < 0 := by simp at ht; linarith
  have hp := (cornerPoint_mem hq hτ).1
  have hd : DifferentiableWithinAt ℝ φ strip (cornerPoint q) :=
    (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
      ((h.contDiffOn _ hp).differentiableWithinAt (by simp))
  simp [phaseRate, show (fun q => φ (cornerPoint q)) = φ ∘ cornerPoint from rfl,
    fderivWithin_comp_cornerPoint hq hτ hd, Complex.ext_iff]
  ring_nf

/-- **A turned potential has the shifted ends.** -/
theorem isTrianglePotential (hS : IsTrianglePotential a b c S) :
    IsTrianglePotential (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b) (shiftEnd (k * r.1) c)
      (phasePotential φ k S) := by
  have hE : ∀ σ : ℤˣ, endRegion σ 0 ⊆ triangleStrip := fun σ p hp =>
    ⟨hp.1, fun e => by simpa [mem_singleton_iff.1 e] using hp.2⟩
  have hsc : ∀ {f : ℝ × ℝ → ℂ} {n : ℤ} {σ : ℤˣ}, EndLimit f (fun _ => ((n : ℝ) : ℂ)) σ →
      EndLimit (fun p => scaleBy (f p) (FloerAnalysis.Gauge.mulI d) *
        diagI (shiftEnd k (0 : Fin d → ℝ))) (fun _ => diagI (shiftEnd (k * n) (0 : Fin d → ℝ))) σ :=
    fun {f n σ} hf => (hf.comp_contDiff
      (Φ := fun z : ℂ => scaleBy z (FloerAnalysis.Gauge.mulI d) *
        diagI (shiftEnd k (0 : Fin d → ℝ)))
      (((Complex.reCLM.contDiff.smul contDiff_const).add
        (Complex.imCLM.contDiff.smul contDiff_const)).clm_comp
          contDiff_const)).congr_limit fun s _ =>
      ContinuousLinearMap.ext fun v => funext fun i => by
        simp [scaleBy_mulI_apply, diagI, shiftEnd]
        split <;> push_cast <;> ring
  have hconj : ∀ {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {x : Fin d → ℝ} {n : ℤ} {σ : ℤˣ}
      {E E' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      EndLimit A (fun _ => diagI x) σ →
      EndLimit E (fun s => FloerAnalysis.TR.endRotation (shiftEnd n (0 : Fin d → ℝ)) s) σ →
      EndLimit E' (fun s => FloerAnalysis.TR.endRotation (shiftEnd (-n) (0 : Fin d → ℝ)) s) σ →
      EndLimit R (fun _ => diagI (shiftEnd n (0 : Fin d → ℝ))) σ →
      EndLimit (fun p => E' p * (A p * E p) + R p) (fun _ => diagI (shiftEnd n x)) σ :=
    fun hA hE₁ hE₂ hR => ((hE₂.mul (hA.mul hE₁)).add hR).congr_limit
      fun s _ => (diagI_shiftEnd _ _ s).symm
  obtain ⟨f₁, f₂, f₃⟩ := h.endLimit_phaseField (d := d) k
  obtain ⟨g₁, g₂, g₃⟩ := h.endLimit_phaseField (d := d) (-k)
  obtain ⟨r₁, r₂, r₃⟩ := h.endLimit_phaseRate
  simp only [neg_mul] at g₁ g₂ g₃
  have hl := endLimit_of_convergesAtEnd (hS.contDiffOn.mono (hE (-1))) contDiffOn_const hS.left
  have hr := endLimit_of_convergesAtEnd (hS.contDiffOn.mono (hE 1)) contDiffOn_const hS.right
  have hc := endLimit_of_convergesAtEnd (R := 0)
    ((contDiffOn_cornerPotential hS.contDiffOn).mono endRegion_subset_corner)
    contDiffOn_const hS.corner
  have hrate : ContDiffOn ℝ ∞ (phaseRate φ) triangleStrip := by
    have hd : ∀ v : ℝ × ℝ, ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ φ strip p v) triangleStrip :=
      fun v => ((h.contDiffOn.fderivWithin uniqueDiffOn_triangleStrip le_rfl).clm_apply
        contDiffOn_const).congr fun p hp => by rw [fderivWithin_triangleStrip φ hp]
    exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn ((hd _).prodMk (hd _))
  refine ⟨((h.contDiffOn_phaseField _).clm_comp
      (hS.contDiffOn.clm_comp (h.contDiffOn_phaseField _))).add
      ((((Complex.reCLM.contDiff.comp_contDiffOn hrate).smul contDiffOn_const).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hrate).smul contDiffOn_const)).clm_comp
          contDiffOn_const) |>.congr fun p hp => phasePotential_eq h.contDiffOn k hp S, ?_, ?_, ?_⟩
  · exact ((hconj hl f₁ g₁ (hsc r₁)).congr (T₀ := 1) fun p hp ht =>
      phasePotential_eq h.contDiffOn k (mem_of_end hp ht) S).convergesAtEnd
  · refine ((hconj hc f₂ g₂ (hsc r₂)).congr (T₀ := 1) fun q hq ht => ?_).convergesAtEnd
    have hτ : q.2 < 0 := by simp at ht; linarith
    rw [cornerPotential, phasePotential_eq h.contDiffOn k (cornerPoint_mem hq hτ).1 S]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [cornerPotential, ContinuousLinearMap.comp_apply, mul_apply_eq_comp, add_apply,
      scaleBy_mulI_apply, smul_add, smul_smul]
    congr 1
    funext i
    simp [phaseField, mul_left_comm]
  · exact ((hconj hr f₃ g₃ (hsc r₃)).congr (T₀ := 1) fun p hp ht =>
      phasePotential_eq h.contDiffOn k (mem_of_end hp ht) S).convergesAtEnd

/-- Turned families of potentials stay continuous. -/
theorem isTriangleSupContinuous {P : Type*} [TopologicalSpace P]
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set P}
    (hS : IsTriangleSupContinuous S K) :
    IsTriangleSupContinuous (fun τ => phasePotential φ k (S τ)) K := by
  intro τ₀ hτ₀ ε hε
  filter_upwards [hS τ₀ hτ₀ ε hε] with τ hτ p hp
  rw [phasePotential_eq h.contDiffOn k hp, phasePotential_eq h.contDiffOn k hp,
    add_sub_add_right_eq_sub, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
    norm_smul]
  refine le_trans ?_ (hτ p hp)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    (norm_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_phaseField_le φ (-k) p)).trans
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_phaseField_le φ k p)))

/-- A turn keeps the admitted right-hand sides. -/
theorem mapsTo_targets (k : ℤ) :
    MapsTo (fieldMul (phaseField φ k)) (triangleTargets d) (triangleTargets d) := fun f hf => by
  obtain ⟨f₁, f₂, f₃⟩ := h.endLimit_phaseField (d := d) k
  refine fieldMul_mem_triangleTargets (h.contDiffOn_phaseField k) (fun σ => ?_) ⟨_, f₂⟩ hf
  rcases Int.units_eq_one_or σ with rfl | rfl
  exacts [⟨_, f₃⟩, ⟨_, f₁⟩]

/-- A turn keeps the admitted unknowns. -/
theorem mapsTo_sections (k : ℤ) :
    MapsTo (fieldMul (phaseField φ k)) (triangleSections d) (triangleSections d) := fun ξ hξ =>
  have key : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → ξ x ∈ realVectors d →
      fieldMul (phaseField φ k) ξ x ∈ realVectors d := fun x hx hv => by
    rw [fieldMul_apply]
    by_cases h0 : x ∈ triangleStrip
    · rw [h.phaseField_edge k h0 hx]
      exact hv
    · rw [hξ.1.1 _ h0] at hv ⊢
      rwa [map_zero]
  ⟨h.mapsTo_targets k hξ.1, fun t =>
    ⟨key _ (Or.inl rfl) (hξ.2 t).1, key _ (Or.inr rfl) (hξ.2 t).2⟩⟩

/-- The change of sections by a turn. -/
def change (k : ℤ) :
    SectionChange (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d) where
  out := fieldMul (phaseField φ (-k))
  back := fieldMul (phaseField φ k)
  bijOn_out := InvOn.bijOn (f' := fieldMul (phaseField φ k))
    ⟨fun f _ => funext fun p => (phaseField_neg φ k p _).2,
      fun f _ => funext fun p => (phaseField_neg φ k p _).1⟩
    (h.mapsTo_targets _) (h.mapsTo_targets _)
  bijOn_back := InvOn.bijOn (f' := fieldMul (phaseField φ (-k)))
    ⟨fun f _ => funext fun p => (phaseField_neg φ k p _).1,
      fun f _ => funext fun p => (phaseField_neg φ k p _).2⟩
    (h.mapsTo_sections _) (h.mapsTo_sections _)
  form_mem := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨p, ℓ.comp (phaseField φ k p), hp, rfl⟩
  exists_form := by
    rintro q' ⟨p, ℓ, hp, rfl⟩
    refine ⟨_, ⟨p, ℓ.comp (phaseField φ (-k) p), hp, rfl⟩, fun u _ => ?_⟩
    simp [(phaseField_neg φ k p _).1]

/-- The turned normal form is conjugate to the normal form. -/
theorem triangleModelOperator_phase {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ContDiffOn ℝ ∞ ξ triangleStrip) :
    triangleModelOperator (phasePotential φ k S) ξ =
      fieldMul (phaseField φ (-k)) (triangleModelOperator S (fieldMul (phaseField φ k) ξ)) := by
  funext p
  rw [fieldMul_apply]
  by_cases hp : p ∈ triangleStrip
  · have hd := fderivWithin_clm_apply (FloerAnalysis.TR.uniqueDiffOn_strip p hp.1)
      ((differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        (((h.contDiffOn_phaseField (d := d) k) p hp).differentiableWithinAt (by simp)))
      (differentiableWithinAt_strip hξ hp)
    simp only [triangleModelOperator, if_pos hp, phasePotential,
      show (fieldMul (phaseField φ k) ξ) = fun q => phaseField φ k q (ξ q) from rfl, hd, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add, map_smul,
      (phaseField_neg φ k p _).1]
    simp only [phaseField, FloerAnalysis.Gauge.mulI_apply, FloerAnalysis.TR.endRotation_smul_I,
      (turn_inv k _ _)]
    module
  · simp [triangleModelOperator, hp]

/-- The turn intertwines the normal forms. -/
theorem intertwines (hS : IsTrianglePotential a b c S) (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) : (h.change k).Intertwines (triangleModelOperator S)
      (triangleModelOperator (phasePotential φ k S)) :=
  ⟨(realises_triangleModelMap ha hb hc hS).isLinearMap,
    fun u hu => (realises_triangleModelMap ha hb hc hS).mapsTo ⟨u, hu⟩,
    fun _ hu => h.triangleModelOperator_phase hu.1.2.1⟩

/-- **Turns pull orientations back.** -/
theorem isModelSign (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : IsTriangleModelSign (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c) sgn) :
    IsTriangleModelSign a b c fun S f => sgn (phasePotential φ k S)
      (f.transport (fieldMul (phaseField φ (-k))) (fieldMul (phaseField φ k))) := by
  have hI := fun S (hS : IsTrianglePotential a b c S) => h.intertwines (k := k) hS ha hb hc
  refine ⟨fun S f hS hf => hsgn.eq_one_or _ _ (h.isTrianglePotential hS)
      ((h.change k).isFraming (hI S hS) hf),
    fun S f g hS hf hg => ?_, fun S f g σ hS hSc hf hg hσ => ?_⟩
  · refine (hsgn.mul_relSign (phasePotential φ k S) _ _ (h.isTrianglePotential hS)
      ((h.change k).isFraming (hI S hS) hf) ((h.change k).isFraming (hI S hS) hg)).trans ?_
    exact congrArg _ ((h.change k).relSign_transport (hI S hS) hf hg)
  · exact hsgn.transport (fun τ => phasePotential φ k (S τ)) _ _ σ
      (fun τ hτ => h.isTrianglePotential (hS τ hτ)) (h.isTriangleSupContinuous hSc)
      ((h.change k).isFraming (hI _ (hS 0 (left_mem_Icc.2 zero_le_one))) hf)
      ((h.change k).isFraming (hI _ (hS 1 (right_mem_Icc.2 zero_le_one))) hg)
      ((h.change k).transportSign (fun τ hτ => hI _ (hS τ hτ)) hf hg hσ)

end IsTurnPhase

/-- The bump is smooth. -/
theorem contDiff_cornerBump : ContDiff ℝ ∞ cornerBump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))

/-- The turn at the two ends is a turn phase. -/
theorem isTurnPhase_sidePhase : IsTurnPhase sidePhase (1, 0) (0, 0) (1, 0) := by
  obtain ⟨R, -, hR⟩ := phases_cornerPoint
  have hfst : ∀ σ : ℤˣ, EndLimit sidePhase (fun s => ((1 : ℤ) : ℝ) * s + ((0 : ℤ) : ℝ)) σ :=
    fun σ => ((EndLimit.of_fst contDiffOn_id σ).congr (T₀ := 1) fun p _ ht =>
      sidePhase_tail p.1 (ht.trans (by
        rcases Int.units_eq_one_or σ with rfl | rfl <;>
          simp [le_abs_self, neg_le_abs]))).congr_limit
      fun s _ => by simp
  refine ⟨((contDiff_const.sub contDiff_cornerBump).mul contDiff_fst).contDiffOn,
    fun p _ he => ?_, hfst _, ?_, hfst _⟩
  · rcases he with he | he
    · exact ⟨0, by simp [sidePhase, he]⟩
    · exact ⟨1, by simp [sidePhase, he, cornerBump_eq_zero (p := p) (Or.inl (by norm_num [he]))]⟩
  · refine ((EndLimit.const (0 : ℝ) (-1)).congr (T₀ := R) fun q hq ht => ?_).congr_limit
      fun s _ => by simp
    exact (hR q hq.1 (by simp at ht; linarith)).1

/-- The turn at the middle corner and the right end is a turn phase. -/
theorem isTurnPhase_middlePhase : IsTurnPhase middlePhase (0, 0) (1, -1) (1, -1) := by
  obtain ⟨R, -, hR⟩ := phases_cornerPoint
  refine ⟨fun p hp => ?_, fun p hp he => ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge p.1 (1 / 2) with hs | hs
    · refine (((contDiff_cornerBump.contDiffOn.mul
        ((contDiff_fst.comp_contDiffOn contDiffOn_cornerCoordinate).sub contDiffOn_const)).add
        ((contDiff_const.sub contDiff_cornerBump).mul
          ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
            (contDiff_fst.sub contDiff_const))).contDiffOn) p ⟨hp, hs⟩).mono_of_mem_nhdsWithin ?_
      exact inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_fst).mem_nhds hs)
    · have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (4 * q.2) * (q.1 - 1) :=
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
          (contDiff_fst.sub contDiff_const)
      refine (hf.contDiffWithinAt (x := p)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds
          (show p ∈ Prod.fst ⁻¹' Ioi (3 / 8 : ℝ) from show (3 / 8 : ℝ) < p.1 by
            linarith))] with q hq
        simp [middlePhase, cornerBump_eq_zero (p := q) (Or.inl
          ((le_of_lt (show (3 / 8 : ℝ) < q.1 from hq)).trans (le_abs_self _)))]
      · simp [middlePhase, cornerBump_eq_zero (p := p) (Or.inl
          ((show (3 / 8 : ℝ) ≤ p.1 by linarith).trans (le_abs_self _)))]
  · rcases he with he | he
    · obtain ⟨s, t⟩ := p
      simp only at he
      subst he
      rcases lt_trichotomy t 0 with ht | ht | ht
      · refine ⟨0, ?_⟩
        simp [middlePhase, cornerCoordinate_edge.2 ht,
          Real.smoothTransition.zero_of_nonpos (show 4 * t ≤ 0 by linarith)]
      · exact absurd (by rw [ht]; rfl) hp.2
      · refine ⟨-1, ?_⟩
        rcases le_or_gt (1 / 4 : ℝ) t with h4 | h4
        · simp [middlePhase, cornerCoordinate_edge.1 ht,
            Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * t by linarith)]
          ring
        · have hb : cornerBump (0, t) = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
          simp [middlePhase, cornerCoordinate_edge.1 ht, hb]
    · exact ⟨0, by simp [middlePhase, he, cornerBump_eq_zero (p := p) (Or.inl (by norm_num [he]))]⟩
  · exact ((EndLimit.const (0 : ℝ) (-1)).congr (T₀ := 1) fun p _ ht =>
      (middlePhase_tail p.1).1 (by simp at ht; linarith)).congr_limit fun s _ => by simp
  · exact (((EndLimit.of_fst (l := fun s : ℝ => s - 1)
      (contDiff_id.sub contDiff_const).contDiffOn (-1))).congr (T₀ := R) fun q hq ht =>
      (hR q hq.1 (by simp at ht; linarith)).2).congr_limit fun s _ => by simp [sub_eq_add_neg]
  · exact (((EndLimit.of_fst (l := fun s : ℝ => s - 1)
      (contDiff_id.sub contDiff_const).contDiffOn 1)).congr (T₀ := 1) fun p _ ht =>
      (middlePhase_tail p.1).2 (by simpa using ht)).congr_limit fun s _ => by simp [sub_eq_add_neg]

end FarFloer.Signs
