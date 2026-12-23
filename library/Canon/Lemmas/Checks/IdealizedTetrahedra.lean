/-
The modular triples of charged tetrahedra are the cross-ratios of idealized cocycles.
-/
import Canon.QuantumHyperbolic.MatrixDilogarithm
import Canon.RingTheory.KTheory.PreBloch
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Modular triples as cross-ratios

Baseilhac and Benedetti (p. 13) obtain a modular triple from a `PSL(2, ℂ)`-valued cocycle `z` on a
tetrahedron with ordered vertices `v₀, …, v₃`: the values on the edges from `v₀` move the point `0`
of `ℂ ∪ {∞}` to four points, which have to be distinct and in `ℂ`; the moduli are the cross-ratios
of these points at the edges `v₀v₁`, `v₁v₂`, `v₀v₂`.  The library defines a modular triple by the
law `w (j+1) = 1 / (1 - w j)` and `w j ≠ 0`.

## Main results

* `Checks.IdealizedTetrahedra.exists_modulus_eq_iff`: the two notions agree.
* `Checks.IdealizedTetrahedra.edgeModulus_eq_div`: the formula of the source for the moduli.
* `Checks.IdealizedTetrahedra.sign_im_modulus`: the imaginary parts of the moduli have one sign.
-/

open QuantumHyperbolic PreBloch
open scoped LinearAlgebra.Projectivization

namespace Checks.IdealizedTetrahedra

/-- The point of the projective line with the affine coordinate `x`. -/
noncomputable def affinePoint (x : ℂ) : ℙ ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ ![x, 1] fun h => one_ne_zero (congrFun h 1)

/-- The `PSL(2, ℂ)`-valued cocycle `z` on a tetrahedron is idealizable with the points `u`: its
values on the edges from the vertex `0` move the point `0` to the four distinct numbers `u k`. -/
structure IsIdealization (z : Fin 4 → Fin 4 → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (u : Fin 4 → ℂ) : Prop where
  mul : ∀ a b c, z a b * z b c = z a c
  injective : Function.Injective u
  smul : ∀ k, z 0 k • affinePoint 0 = affinePoint (u k)

/-- The modulus at the edge between `v j` and `v (j+1)`, for `j` modulo `3`: the number to which
`u₃` is moved when `u j`, `u (j+1)`, `u (j+2)` are moved to `0`, `∞`, `1`. -/
noncomputable def edgeModulus (u : Fin 4 → ℂ) (j : Fin 3) : ℂ :=
  crossRatio (u j.castSucc) (u (j + 1).castSucc) (u (j + 2).castSucc) (u 3)

/-- The numerators `p₀ = u₁ (u₃ - u₂)`, `p₁ = (u₂ - u₁) u₃`, `p₂ = -u₂ (u₃ - u₁)`. -/
def numerators (u : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * (u 3 - u 2), (u 2 - u 1) * u 3, -(u 2 * (u 3 - u 1))]

/-- Points with `u₀ = 0` have the moduli `w j = -p (j+1) / p (j+2)`. -/
theorem edgeModulus_eq_div {u : Fin 4 → ℂ} (h0 : u 0 = 0) (j : Fin 3) :
    edgeModulus u j = -numerators u (j + 1) / numerators u (j + 2) := by
  fin_cases j <;> simp [edgeModulus, numerators, crossRatio, det, coord, h0]
  · ring
  · ring
  · rw [← neg_sub (u 2) (u 1), mul_neg, div_neg]
    ring

/-- The moduli of four distinct points are not `0`, and each determines the next. -/
theorem edgeModulus_succ {u : Fin 4 → ℂ} (hu : Function.Injective u) (j : Fin 3) :
    edgeModulus u j ≠ 0 ∧ edgeModulus u (j + 1) = 1 / (1 - edgeModulus u j) := by
  have hj : Function.Injective ![j.castSucc, (j + 1).castSucc, (j + 2).castSucc, 3] := by
    revert j
    decide
  have h := crossRatio_spec (a := u j.castSucc) (b := u (j + 1).castSucc)
    (c := u (j + 2).castSucc) (d := u 3) (by
      have e := (OnePoint.coe_injective.comp hu).comp hj
      convert e using 1
      funext k
      fin_cases k <;> rfl)
  refine ⟨h.1, ?_⟩
  rw [edgeModulus, edgeModulus, h.2.2, one_div_div, crossRatio]
  rw [show j + 1 + 1 = j + 2 by fin_cases j <;> rfl, show j + 1 + 2 = j by fin_cases j <;> rfl]
  simp only [det, coord]
  rw [← neg_div_neg_eq]
  ring

/-- A triple of moduli in which each determines the next is given by the first. -/
theorem eq_of_succ {w w' : Fin 3 → ℂ} (h : ∀ j, w (j + 1) = 1 / (1 - w j))
    (h' : ∀ j, w' (j + 1) = 1 / (1 - w' j)) (h0 : w 0 = w' 0) : w = w' := by
  have h1 : w 1 = w' 1 := (h 0).trans (h0 ▸ (h' 0).symm)
  have h2 : w 2 = w' 2 := (h 1).trans (h1 ▸ (h' 1).symm)
  funext j
  fin_cases j
  exacts [h0, h1, h2]

/-- The matrix of the translation by `x`. -/
def translation (x : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, x; 0, 1], by simp⟩

/-- The translation by `x` moves `0` to `x`. -/
theorem translation_smul (x : ℂ) : translation x • affinePoint 0 = affinePoint x := by
  refine (Projectivization.smul_mk _ _).trans ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨1, ?_⟩)
  rw [one_smul]
  change _ = (translation x).1.mulVec ![0, 1]
  funext i
  fin_cases i <;> simp [translation, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

/-- Every family of four distinct numbers with `u₀ = 0` comes from an idealizable cocycle. -/
theorem exists_isIdealization {u : Fin 4 → ℂ} (hu : Function.Injective u) (h0 : u 0 = 0) :
    ∃ z, IsIdealization z u := by
  refine ⟨fun a b => QuotientGroup.mk (translation (u b - u a)), fun a b c => ?_, hu, fun k => ?_⟩
  · refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    change !![1, u b - u a; 0, 1] * !![1, u c - u b; 0, 1] = !![1, u c - u a; 0, 1]
    simp
  · rw [h0, sub_zero]
    exact translation_smul (u k)

/-- **Modular triples are the moduli of idealizable cocycles.**  A triple `w` is the modular triple
of a charged tetrahedron exactly when some idealizable `PSL(2, ℂ)`-valued cocycle on a tetrahedron
has the moduli `w`. -/
theorem exists_modulus_eq_iff (w : Fin 3 → ℂ) : (∃ D : ChargedTetrahedron, D.modulus = w) ↔
    ∃ z u, IsIdealization z u ∧ edgeModulus u = w := by
  constructor
  · rintro ⟨D, rfl⟩
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1, D.modulus 0} : Finset ℂ)
    have hw1 : D.modulus 0 ≠ 1 := fun h => D.modulus_ne_zero 1 (by
      rw [show (1 : Fin 3) = 0 + 1 from rfl, D.modulus_succ, h, sub_self, div_zero])
    have hw0 := D.modulus_ne_zero 0
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hv : Function.Injective ![x, 0, D.modulus 0, 1] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [hx, hw0, hw1, hw1.symm, eq_comm (b := x), eq_comm (a := (0 : ℂ))] at hab ⊢
    let u : Fin 4 → ℂ := fun k => (x - ![x, 0, D.modulus 0, 1] k)⁻¹
    have hu : Function.Injective u := inv_injective.comp (sub_right_injective.comp hv)
    have h0 : u 0 = 0 := by simp [u]
    obtain ⟨z, hz⟩ := exists_isIdealization hu h0
    refine ⟨z, u, hz, eq_of_succ (fun j => (edgeModulus_succ hu j).2) D.modulus_succ ?_⟩
    have h1 : x - D.modulus 0 ≠ 0 := sub_ne_zero.2 hx.2.2
    have h2 : x - 1 ≠ 0 := sub_ne_zero.2 hx.2.1
    have h3 := hx.1
    rw [edgeModulus_eq_div h0]
    simp [numerators, u]
    field_simp
    ring
  · rintro ⟨z, u, hz, rfl⟩
    exact ⟨{ orientation := 1, rank := 1, modulus := edgeModulus u,
             modulus_ne_zero := fun j => (edgeModulus_succ hz.injective j).1,
             modulus_succ := fun j => (edgeModulus_succ hz.injective j).2,
             charge := fun s => if s.1 = {0, 1} ∨ s.1 = {2, 3} then 1 else 0,
             charge_opposite := by decide, charge_sum := by decide }, rfl⟩

/-- The imaginary parts of the three moduli are all positive, all zero or all negative. -/
theorem sign_im_modulus (D : ChargedTetrahedron) (i j : Fin 3) :
    SignType.sign (D.modulus i).im = SignType.sign (D.modulus j).im := by
  have h : ∀ j, SignType.sign (D.modulus (j + 1)).im = SignType.sign (D.modulus j).im := by
    intro j
    have h1 : 1 - D.modulus j ≠ 0 := fun h => D.modulus_ne_zero (j + 1) (by
      rw [D.modulus_succ, h, div_zero])
    rw [D.modulus_succ, one_div, Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg,
      div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 (Complex.normSq_pos.2 h1)), mul_one]
  have h0 : ∀ j, SignType.sign (D.modulus j).im = SignType.sign (D.modulus 0).im :=
    Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨h 0, (h 1).trans (h 0)⟩⟩
  exact (h0 i).trans (h0 j).symm

end Checks.IdealizedTetrahedra
