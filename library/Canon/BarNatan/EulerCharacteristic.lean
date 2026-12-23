/-
The extension of a trace to formal direct sums, and the Euler characteristic of a formal complex
with respect to a trace.
-/
import Canon.BarNatan.FormalComplex
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Euler characteristics with respect to a trace

A trace `τ` on a preadditive category `C`, with values in an abelian group `A`, gives every
object the dimension `τ (𝟙 X)`.  The trace extends to the formal direct sums of objects of `C`,
and a complex of finite length over `C`, or over the formal direct sums, has an Euler
characteristic in `A`: the alternating sum of the dimensions of its chain objects.

## Main definitions

* `CategoryTheory.Preadditive.Trace.mat τ`: the extension of `τ` to `Mat_ C`, the sum of the
  values of `τ` on the diagonal entries of a matrix of morphisms.
* `CategoryTheory.Preadditive.Trace.eulerCharacteristic τ K`: the Euler characteristic of the
  formal complex `K` with respect to `τ`.
-/

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddCommGroup A]

/-- The extension of a trace `τ` on `C` to the category `Mat_ C` of the formal direct sums of
objects of `C`, whose morphisms are the matrices of morphisms of `C`: the value of the extended
trace on an endomorphism `(F i j)` of a formal direct sum is the sum over `i` of the values of
`τ` on the diagonal entries `F i i`.

See more: bar-natan-tangles-cobordisms p.45 -/
def Trace.mat (τ : Trace C A) : Trace (Mat_ C) A where
  toFun M := AddMonoidHom.mk' (fun F => ∑ i, τ.toFun (M.X i) (F i i)) fun F G => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => map_add (τ.toFun (M.X i)) (F i i) (G i i)
  comp_comm {M N} F G := by
    change ∑ i, τ.toFun (M.X i) (∑ j, F i j ≫ G j i) = ∑ j, τ.toFun (N.X j) (∑ i, G j i ≫ F i j)
    simp only [map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => τ.comp_comm _ _

/-- The Euler characteristic `χ_τ(K)` of a formal complex `K` over `C`, a complex of finite
length, with respect to a trace `τ` on `C` with values in `A`: the sum over all degrees `r` of
`(-1) ^ r` times the dimension `τ (𝟙 (K r))` of the chain object of `K` in degree `r`.  Only
finitely many chain objects are not zero objects, so only finitely many terms of the sum are not
zero.  For a complex over the formal direct sums `Mat_ C`, the trace to take is the extension
`τ.mat` of `τ`.

See more: bar-natan-tangles-cobordisms p.45
See more: standard textbooks
Convention: the sum over all the integers is Mathlib's `finsum`; a formal complex has finite length, so only finitely many of its terms are not zero and the value that `finsum` gives to a sum with infinitely many non-zero terms is never taken. -/
def Trace.eulerCharacteristic (τ : Trace C A) (K : BarNatan.Kom C) : A :=
  ∑ᶠ r : ℤ, r.negOnePow • τ.toFun (K.obj.X r) (𝟙 (K.obj.X r))

end CategoryTheory.Preadditive
