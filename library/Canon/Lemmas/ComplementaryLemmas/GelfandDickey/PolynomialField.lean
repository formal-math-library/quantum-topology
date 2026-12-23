/-
Polynomial functions and polynomial vector fields of finite rank on a space with a bilinear form.
-/
import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.LinearTerm
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Polynomial functions and their gradients

Let `B` be a symmetric bilinear form on a vector space `V`, of infinite dimension in general. The
polynomials in the functions `η ↦ B u η` have a gradient for the form `B`, which is a vector field
whose values lie in a space of finite dimension, and a symmetric second derivative.

* `ComplementaryLemmas.GelfandDickey.polynomialFunctions B`: the polynomials in the functions `η ↦ B u η`.
* `ComplementaryLemmas.GelfandDickey.polynomialFields B`: the finite sums `η ↦ ∑ aᵢ η • wᵢ` with such
  coefficients.
* `ComplementaryLemmas.GelfandDickey.exists_gradient`: the gradient and the second derivative.
-/

namespace ComplementaryLemmas.GelfandDickey

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (B : LinearMap.BilinForm k V)

/-- The polynomial functions on `V`: the polynomials in the functions `η ↦ B u η`. -/
def polynomialFunctions : Subalgebra k (V → k) :=
  (SymmetricAlgebra.lift (LinearMap.pi fun η => B.flip η)).range

/-- The polynomial vector fields of finite rank: the sums of fields `η ↦ a η • w`. -/
def polynomialFields : Submodule k (V → V) :=
  Submodule.span k {G | ∃ a ∈ polynomialFunctions B, ∃ w, G = fun η => a η • w}

variable {B}

/-- The linear functions are polynomial. -/
theorem apply_mem_polynomialFunctions (u : V) : (fun η => B u η) ∈ polynomialFunctions B :=
  ⟨SymmetricAlgebra.ι k V u, by
    change SymmetricAlgebra.lift _ _ = _
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl⟩

/-- The values of a polynomial vector field lie in a space of finite dimension. -/
theorem exists_fg_forall_mem {G : V → V} (hG : G ∈ polynomialFields B) :
    ∃ W : Submodule k V, W.FG ∧ ∀ η, G η ∈ W := by
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨a, -, w, rfl⟩ := h
    exact ⟨k ∙ w, Submodule.fg_span_singleton w, fun η =>
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)⟩
  | zero => exact ⟨⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
  | add G G' _ _ h h' =>
    obtain ⟨W, hW, h⟩ := h
    obtain ⟨W', hW', h'⟩ := h'
    exact ⟨W ⊔ W', hW.sup hW', fun η =>
      add_mem (Submodule.mem_sup_left (h η)) (Submodule.mem_sup_right (h' η))⟩
  | smul c G _ h =>
    obtain ⟨W, hW, h⟩ := h
    exact ⟨W, hW, fun η => W.smul_mem c (h η)⟩

/-- A linear map takes polynomial vector fields to polynomial vector fields. -/
theorem map_mem_polynomialFields (T : V →ₗ[k] V) {G : V → V} (hG : G ∈ polynomialFields B) :
    (fun η => T (G η)) ∈ polynomialFields B := by
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨a, ha, w, rfl⟩ := h
    exact Submodule.subset_span ⟨a, ha, T w, funext fun η => map_smul T _ _⟩
  | zero => convert zero_mem (polynomialFields B); simp
  | add G G' _ _ h h' => convert add_mem h h' using 1; ext; simp
  | smul c G _ h => convert Submodule.smul_mem _ c h using 1; ext; simp

/-- The product of a polynomial function and a polynomial vector field. -/
theorem smul_mem_polynomialFields {a : V → k} (ha : a ∈ polynomialFunctions B) {G : V → V}
    (hG : G ∈ polynomialFields B) : (fun η => a η • G η) ∈ polynomialFields B := by
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨a', ha', w, rfl⟩ := h
    exact Submodule.subset_span ⟨a * a', mul_mem ha ha', w, funext fun η => smul_smul _ _ _⟩
  | zero => convert zero_mem (polynomialFields B); simp
  | add G G' _ _ h h' => convert add_mem h h' using 1; ext; simp
  | smul c G _ h => convert Submodule.smul_mem _ c h using 1; ext; simp [smul_comm c]

/-- A pairing of two polynomial vector fields whose coefficients are polynomial functions. -/
theorem pairing_mem_polynomialFunctions {C : V → LinearMap.BilinForm k V}
    (hC : ∀ v w, (fun η => C η v w) ∈ polynomialFunctions B) {G G' : V → V}
    (hG : G ∈ polynomialFields B) (hG' : G' ∈ polynomialFields B) :
    (fun η => C η (G η) (G' η)) ∈ polynomialFunctions B := by
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨a, ha, w, rfl⟩ := h
    induction hG' using Submodule.span_induction with
    | mem G' h' =>
      obtain ⟨a', ha', w', rfl⟩ := h'
      convert mul_mem (mul_mem ha ha') (hC w w') using 1
      funext η
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Pi.mul_apply]
      ring
    | zero => convert zero_mem (polynomialFunctions B); simp
    | add G' G'' _ _ h' h'' => convert add_mem h' h'' using 1; ext; simp [mul_add]
    | smul c G' _ h' => convert Subalgebra.smul_mem _ h' c using 1; ext; simp
  | zero => convert zero_mem (polynomialFunctions B); simp
  | add G G'' _ _ h h'' => convert add_mem h h'' using 1; ext; simp
  | smul c G _ h => convert Subalgebra.smul_mem _ h c using 1; ext; simp

/-- Every polynomial function `f` has a gradient `G` for the form `B`, a polynomial vector field
of finite rank, and the derivative `H` of the gradient is symmetric. -/
theorem exists_gradient {f : V → k} (hf : f ∈ polynomialFunctions B) :
    ∃ G ∈ polynomialFields B, ∃ H : V → V → V,
      (∀ η v, HasLinearTerm (fun s : k => f (η + s • v)) (B (G η) v)) ∧
      (∀ η v, HasLinearTerm (fun s : k => G (η + s • v)) (H η v)) ∧
      ∀ η v w, B (H η v) w = B (H η w) v := by
  obtain ⟨F, rfl⟩ := hf
  change ∃ G ∈ polynomialFields B, ∃ H : V → V → V, (∀ η v, HasLinearTerm (fun s : k =>
    SymmetricAlgebra.lift (LinearMap.pi fun η => B.flip η) F (η + s • v)) _) ∧ _
  have hF (F) : SymmetricAlgebra.lift (LinearMap.pi fun η => B.flip η) F ∈
    polynomialFunctions B := ⟨F, rfl⟩
  induction F using SymmetricAlgebra.induction with
  | algebraMap r =>
    refine ⟨0, zero_mem _, 0, fun η v => ?_, fun η v => ?_, fun η v w => by simp⟩
    · simpa using HasLinearTerm.const r
    · exact HasLinearTerm.const 0
  | ι x =>
    refine ⟨fun _ => x, Submodule.subset_span ⟨1, one_mem _, x, by simp⟩, 0, fun η v => ?_,
      fun η v => HasLinearTerm.const x, fun η v w => by simp⟩
    refine ((HasLinearTerm.affine η v).map (B x)).congr (fun s => ?_) rfl
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  | mul a b iha ihb =>
    obtain ⟨G, hG, H, h₁, h₂, h₃⟩ := iha
    obtain ⟨G', hG', H', h₁', h₂', h₃'⟩ := ihb
    set α := SymmetricAlgebra.lift (LinearMap.pi fun η => B.flip η) a
    set β := SymmetricAlgebra.lift (LinearMap.pi fun η => B.flip η) b
    refine ⟨fun η => β η • G η + α η • G' η,
      add_mem (smul_mem_polynomialFields (hF b) hG) (smul_mem_polynomialFields (hF a) hG'),
      fun η v => (B (G' η) v • G η + β η • H η v) + (B (G η) v • G' η + α η • H' η v),
      fun η v => ?_, fun η v => ?_, fun η v w => ?_⟩
    · refine ((h₁ η v).bilin (LinearMap.mul k k) (h₁' η v)).congr (fun s => ?_) ?_
      · rw [map_mul]
        rfl
      · simp [mul_comm]
    · refine (((h₁' η v).bilin (LinearMap.lsmul k V) (h₂ η v)).add
        ((h₁ η v).bilin (LinearMap.lsmul k V) (h₂' η v))).congr (fun s => rfl) ?_
      simp
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h₃ η v w, h₃' η v w]
      ring
  | add a b iha ihb =>
    obtain ⟨G, hG, H, h₁, h₂, h₃⟩ := iha
    obtain ⟨G', hG', H', h₁', h₂', h₃'⟩ := ihb
    refine ⟨G + G', add_mem hG hG', H + H', fun η v => ?_,
      fun η v => (h₂ η v).add (h₂' η v), fun η v w => ?_⟩
    · refine ((h₁ η v).add (h₁' η v)).congr (fun s => ?_) (by simp)
      rw [map_add]
      rfl
    · simp [h₃ η v w, h₃' η v w]

end ComplementaryLemmas.GelfandDickey
