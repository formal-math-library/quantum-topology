/-
The trivial character of the commutative quantum torus over the field with three elements.
-/
import Canon.Lemmas.DAHA.RankOne.PolynomialsInX
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The first-order neighbourhood of the trivial character

At `q = 1` over `ZMod 3` the monomial `e a` of the torus goes to `1 + a` in the square-zero
extension of the field by the plane.  Symmetric elements go to scalars.  With the two coefficients
of an element of the crossed product this gives the functionals by which modules induced from
the trivial character are computed.

## Main results

* `DAHA.RankOne.firstOrder_of_mem`: symmetric elements go to scalars.
* `DAHA.RankOne.coeff_mul_ofTorus`, `DAHA.RankOne.coeff_mul_s`: right multiplication by symmetric
  elements and by `s` on the coefficients.
-/

open Skein

noncomputable section

namespace DAHA.RankOne

section

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- Right multiplication by a symmetric element multiplies both coefficients. -/
theorem coeff_mul_ofTorus (c : CrossedProduct R q) (g : Multiplicative (ZMod 2))
    {w : QuantumTorus R q detForm} (hw : w ∈ QuantumTorus.symmetricSubalgebra q detForm) :
    (c * ofTorus q w).coeff g = c.coeff g * w := by
  have h : g • w = w := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd with hg | hg
    · rw [show g = 1 from hg, one_smul]
    · rw [show g = Multiplicative.ofAdd 1 from hg]
      exact hw
  rw [ofTorus_apply, SkewMonoidAlgebra.coeff_mul_single_one, h]

/-- Right multiplication by `s` exchanges the coefficients. -/
theorem coeff_mul_s (c : CrossedProduct R q) (g : Multiplicative (ZMod 2)) :
    (c * s q).coeff g = c.coeff (g * Multiplicative.ofAdd 1) := by
  induction c using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | add a b ha hb => simp [add_mul, ha, hb]
  | single h x =>
    rw [s, SkewMonoidAlgebra.single_mul_single, smul_one, mul_one]
    have key : ∀ a b : Multiplicative (ZMod 2),
        a * Multiplicative.ofAdd 1 = b ↔ a = b * Multiplicative.ofAdd 1 := by decide
    simp only [SkewMonoidAlgebra.coeff_single, Finsupp.single_apply, key]

end

namespace TrivialPoint

/-- The field with three elements. -/
abbrev F₃ : Type := ZMod 3

/-- The parameter `q = 1`. -/
abbrev q₃ : F₃ˣ := 1

/-- The first-order neighbourhood of a point of the plane. -/
abbrev U₃ : Type := TrivSqZeroExt F₃ (F₃ × F₃)

end TrivialPoint

/-- The monomial `e a` goes to `1 + a`, to first order at the trivial character. -/
def firstOrder :
    QuantumTorus (ZMod 3) (1 : (ZMod 3)ˣ) detForm →ₐ[ZMod 3]
      TrivSqZeroExt (ZMod 3) (ZMod 3 × ZMod 3) :=
  QuantumTorus.lift
    (fun a => TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr ((a.1 : ZMod 3), (a.2 : ZMod 3)))
    (fun a b => by
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [add_comm])
    (by refine TrivSqZeroExt.ext ?_ ?_ <;> simp)

/-- The values on monomials. -/
theorem firstOrder_e (a : ℤ × ℤ) :
    firstOrder (QuantumTorus.e _ detForm a) =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr ((a.1 : ZMod 3), (a.2 : ZMod 3)) :=
  QuantumTorus.lift_e _ _ _ _

/-- Symmetric elements go to scalars. -/
theorem firstOrder_of_mem {w : QuantumTorus (ZMod 3) (1 : (ZMod 3)ˣ) detForm}
    (hw : w ∈ QuantumTorus.symmetricSubalgebra (1 : (ZMod 3)ˣ) detForm) :
    firstOrder w = TrivSqZeroExt.inl (firstOrder w).fst := by
  let D : QuantumTorus (ZMod 3) (1 : (ZMod 3)ˣ) detForm →ₗ[ZMod 3] ZMod 3 × ZMod 3 :=
    (TrivSqZeroExt.sndHom (ZMod 3) (ZMod 3 × ZMod 3)).comp firstOrder.toLinearMap
  have hD : D.comp (QuantumTorus.sigma (1 : (ZMod 3)ˣ) detForm).toLinearMap = -D :=
    QuantumTorus.linearMap_ext fun a => by
      simp [D, QuantumTorus.sigma_e, firstOrder_e]
  have hfix : D w = -D w := by
    have h := LinearMap.congr_fun hD w
    simpa [show QuantumTorus.sigma (1 : (ZMod 3)ˣ) detForm w = w from hw] using h
  refine TrivSqZeroExt.ext (by simp) ?_
  have h0 : ∀ x : ZMod 3 × ZMod 3, x = -x → x = 0 := by decide
  simpa [D] using h0 _ hfix

end DAHA.RankOne

end
