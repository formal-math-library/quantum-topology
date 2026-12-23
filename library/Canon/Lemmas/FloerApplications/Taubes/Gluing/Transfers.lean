/-
Transfers of functions: composition, products with cut-offs, and motions of the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.TubeTransfer

/-!
# More transfers

Transfers between test spaces can be composed.  The cylinder is moved along its axis, and turned
round if its two ends are exchanged.

## Main definitions

* `FarFloer.Taubes.TestSpace.Transfer.comp`
* `FarFloer.Taubes.endMotion s c`: the motion `(x, t) ↦ (s x + c, s t)` of the cylinder.
* `FarFloer.Taubes.productTransfer`: the products with a function on a surface.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

namespace TestSpace.Transfer

variable {X Y Z : Type*} {𝒳 : TestSpace X} {𝒴 : TestSpace Y} {𝒵 : TestSpace Z}

/-- The composition of real linear maps, point by point. -/
def _root_.FarFloer.Taubes.Coefficient.compMap (B : Coefficient Z) (κ : Z → Y) (A : Coefficient Y) :
    Coefficient Z :=
  .mk (fun z => (B z).comp (A (κ z))) ⟨‖B‖ * ‖A‖, fun z => ((B z).opNorm_comp_le _).trans
    (mul_le_mul (B.norm_apply_le z) (A.norm_apply_le _) (norm_nonneg _) (norm_nonneg _))⟩

/-- The composition of two transfers. -/
def comp (s : Transfer 𝒴 𝒵) (t : Transfer 𝒳 𝒴) : Transfer 𝒳 𝒵 where
  map := t.map ∘ s.map
  m := s.m.compMap s.map t.m
  n := s.n.compMap s.map t.n
  q := s.n.compMap s.map t.q + s.q.compMap s.map t.m
  mem hf := s.mem (t.mem hf)
  mem' hf := s.mem' (t.mem' hf)
  dbar_eq hf z := by
    refine (s.dbar_eq (t.mem hf) z).trans ?_
    rw [t.dbar_eq hf, map_add, add_assoc]
    rfl

theorem comp_map_apply (s : Transfer 𝒴 𝒵) (t : Transfer 𝒳 𝒴) (z : Z) :
    (s.comp t).map z = t.map (s.map z) := rfl

theorem comp_m_apply (s : Transfer 𝒴 𝒵) (t : Transfer 𝒳 𝒴) (z : Z) (c : ℂ) :
    (s.comp t).m z c = s.m z (t.m (s.map z) c) := rfl

theorem comp_n_apply (s : Transfer 𝒴 𝒵) (t : Transfer 𝒳 𝒴) (z : Z) (c : ℂ) :
    (s.comp t).n z c = s.n z (t.n (s.map z) c) := rfl

theorem comp_q_apply (s : Transfer 𝒴 𝒵) (t : Transfer 𝒳 𝒴) (z : Z) (c : ℂ) :
    (s.comp t).q z c = s.n z (t.q (s.map z) c) + s.q z (t.m (s.map z) c) := rfl

end TestSpace.Transfer

/-- The motion `(x, t) ↦ (s x + c, s t)` of the cylinder. -/
def endMotion (s : ℤˣ) (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := ((s : ℤ) * q.1 + c, (s : ℤ) * q.2)

theorem endMotion_endMotion (s : ℤˣ) (c : ℝ) (q : ℝ × ℝ) :
    endMotion s c (endMotion s (-((s : ℤ) * c)) q) = q := by
  have h : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  refine Prod.ext ?_ ?_
  · change (s : ℤ) * ((s : ℤ) * q.1 + -((s : ℤ) * c)) + c = q.1
    linear_combination (q.1 - c) * h
  · change (s : ℤ) * ((s : ℤ) * q.2) = q.2
    linear_combination q.2 * h

/-- Moving back, up to full turns. -/
theorem endMotion_neg_add (s : ℤˣ) (c : ℝ) (q : ℝ × ℝ) (n : ℤ) : endMotion s (-((s : ℤ) * c))
    ((endMotion s c q).1, (endMotion s c q).2 + n) = (q.1, q.2 + ((s : ℤ) * n : ℤ)) := by
  have h : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  refine Prod.ext ?_ ?_
  · change (s : ℤ) * ((s : ℤ) * q.1 + c) + -((s : ℤ) * c) = q.1
    linear_combination q.1 * h
  · change (s : ℤ) * ((s : ℤ) * q.2 + n) = q.2 + ((s : ℤ) * n : ℤ)
    push_cast
    linear_combination q.2 * h

private theorem endMotion_mem (s : ℤˣ) (c : ℝ) {f : ℝ × ℝ → ℂ} (hf : f ∈ cylinderSpace.tests) :
    (fun q => f (endMotion s c q)) ∈ cylinderSpace.tests := by
  obtain ⟨h, R, hR⟩ := hf
  refine ⟨⟨h.smooth.comp (f := endMotion s c) ?_, fun x t => ?_⟩, R + |c|, fun x t hx => hR _ _ ?_⟩
  · exact ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
      (contDiff_const.mul contDiff_snd)
  · have h1 := (h.periodic ((s : ℤ) * x + c)).int_mul (s : ℤ) ((s : ℤ) * t)
    rw [mul_one] at h1
    exact (congrArg (fun y => f ((s : ℤ) * x + c, y)) (mul_add_one _ _)).trans h1
  · have h1 : |((s : ℤ) : ℝ) * x| = |x| := by
      rcases Int.units_eq_one_or s with h | h <;> simp [h]
    have h2 := abs_sub_abs_le_abs_sub (((s : ℤ) : ℝ) * x) (-c)
    rw [abs_neg, sub_neg_eq_add, h1] at h2
    linarith

private theorem dbarField_endMotion (s : ℤˣ) (c : ℝ) {f : ℝ × ℝ → ℂ} (hf : f ∈ cylinderSpace.tests)
    (q : ℝ × ℝ) : dbarField (fun x t => f (endMotion s c (x, t))) q.1 q.2 =
      (s : ℤ) * dbarField (fun x t => f (x, t)) (endMotion s c q).1 (endMotion s c q).2 := by
  have h : Differentiable ℝ f := hf.1.smooth.differentiable (by simp)
  have h1 : HasDerivAt (fun x : ℝ => ((s : ℤ) : ℝ) * x + c) (s : ℤ) q.1 := by
    simpa using ((hasDerivAt_id q.1).const_mul ((s : ℤ) : ℝ)).add_const c
  have h2 : HasDerivAt (fun t : ℝ => ((s : ℤ) : ℝ) * t) (s : ℤ) q.2 := by
    simpa using (hasDerivAt_id q.2).const_mul ((s : ℤ) : ℝ)
  have h3 : DifferentiableAt ℝ (fun x => f (x, (endMotion s c q).2)) (((s : ℤ) : ℝ) * q.1 + c) := by
    fun_prop
  have h4 : DifferentiableAt ℝ (fun t => f ((endMotion s c q).1, t)) (((s : ℤ) : ℝ) * q.2) := by
    fun_prop
  have h5 := (h3.hasDerivAt.scomp q.1 h1).deriv
  have h6 := (h4.hasDerivAt.scomp q.2 h2).deriv
  refine (congrArg₂ (fun a b => a + I * b) h5 h6).trans ?_
  simp only [dbarField, timeDerivative, circleDerivative, real_smul, endMotion]
  push_cast
  ring

/-- Functions on the cylinder after a motion. -/
def motionTransfer (s : ℤˣ) (c : ℝ) : TestSpace.Transfer cylinderSpace cylinderSpace where
  map := endMotion s c
  m := .ofMul (fun _ => 1) ⟨1, fun _ => by simp⟩
  n := .ofMul (fun _ => (s : ℤ)) ⟨1, fun _ => by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]⟩
  q := 0
  mem hf := by simpa using endMotion_mem s c hf
  mem' hf := by
    have h := cylinderSpace.tests.smul_mem ((s : ℤ) : ℝ) (endMotion_mem s c hf)
    simpa [Pi.smul_def] using h
  dbar_eq hf q := by
    simp only [Coefficient.ofMul_apply, one_mul]
    exact (dbarField_endMotion s c hf q).trans (add_zero _).symm

theorem motionTransfer_map (s : ℤˣ) (c : ℝ) : (motionTransfer s c).map = endMotion s c := rfl

theorem motionTransfer_m_apply (s : ℤˣ) (c : ℝ) (q : ℝ × ℝ) (z : ℂ) :
    (motionTransfer s c).m q z = z := one_mul z

theorem motionTransfer_n_apply (s : ℤˣ) (c : ℝ) (q : ℝ × ℝ) (z : ℂ) :
    (motionTransfer s c).n q z = (s : ℤ) * z := rfl

theorem motionTransfer_q_apply (s : ℤˣ) (c : ℝ) (q : ℝ × ℝ) (z : ℂ) :
    (motionTransfer s c).q q z = 0 := rfl

section Composition

variable {X : Type*} {𝒳 : TestSpace X} (s : ℤˣ) (c : ℝ)

/-- A transfer to the cylinder, followed by a motion. -/
theorem motionTransfer_comp_apply (t : TestSpace.Transfer 𝒳 cylinderSpace) (q : ℝ × ℝ) (z : ℂ) :
    ((motionTransfer s c).comp t).m q z = t.m (endMotion s c q) z ∧
      ((motionTransfer s c).comp t).n q z = (s : ℤ) * t.n (endMotion s c q) z ∧
      ((motionTransfer s c).comp t).q q z = (s : ℤ) * t.q (endMotion s c q) z :=
  ⟨one_mul _, rfl, add_zero _⟩

/-- A transfer from the cylinder, after a motion. -/
theorem comp_motionTransfer_apply (t : TestSpace.Transfer cylinderSpace 𝒳) (x : X) (z : ℂ) :
    (t.comp (motionTransfer s c)).m x z = t.m x z ∧
      (t.comp (motionTransfer s c)).n x z = t.n x ((s : ℤ) * z) ∧
      (t.comp (motionTransfer s c)).q x z = t.q x z :=
  ⟨congrArg (t.m x) (one_mul z), rfl, (congrArg₂ (· + ·) (map_zero (t.n x))
    (congrArg (t.q x) (one_mul z))).trans (zero_add _)⟩

end Composition

theorem units_mul_units_mul (s : ℤˣ) (z : ℂ) : ((s : ℤ) : ℂ) * ((s : ℤ) * z) = z := by
  rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

section Product

variable {M : Type u} {v : Parametrisation M} {ρ : v.Domain → ℝ}

private theorem smul_mem_surfaceTests (hρ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ v.interior)
    {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v) : (fun z => (ρ z : ℂ) * f z) ∈ surfaceTests v :=
  ⟨hρ.smul hf.1, fun p hp => (hf.2 p hp).mono fun z hz => by simp [hz]⟩

/-- The products with a bounded function with a bounded derivative. -/
def productTransfer [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {X : v.Domain → ℂ} (hX : IsSurfaceField v σ l X)
    (hρ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ v.interior) (hb : ∃ C, ∀ z, |ρ z| ≤ C)
    (hb' : ∃ C, ∀ z, ‖surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z‖ ≤ C) :
    TestSpace.Transfer (testSpace hX) (testSpace hX) where
  map := id
  m := .ofMul (fun z => ρ z) (hb.imp fun _ hC z => (norm_real _).trans_le (hC z))
  n := .ofMul (fun z => ρ z) (hb.imp fun _ hC z => (norm_real _).trans_le (hC z))
  q := .ofMul (surfaceOperator v X 0 fun z => (ρ z : ℂ)) hb'
  mem hf := smul_mem_surfaceTests hρ hf
  mem' hf := smul_mem_surfaceTests hρ hf
  dbar_eq hf z := surfaceOperator_mul (fun _ => mdifferentiableAt_of_contMDiffOn hf.1)
    (fun _ => mdifferentiableAt_of_contMDiffOn (ofRealCLM.contMDiff.comp_contMDiffOn hρ)) z

end Product

end FarFloer.Taubes
