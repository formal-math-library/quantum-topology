/-
The shift of a cochain complex without signs.
-/
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The shift `Ω[s]` of a complex, without signs

For a complex `Ω` with differentials `d^r : Ω^r ⟶ Ω^{r+1}` in a preadditive category and an
integer `s`, the complex `Ω[s]` has `Ω^{r+s}` in degree `r`, with the differentials of `Ω`
unchanged.  This is the convention of Bar-Natan's complexes of cobordisms; Mathlib's shift functor
on cochain complexes has the same objects and multiplies the differentials by `(-1)^s`.  The tests
compare the two and compute the shifts of a complex concentrated in one degree.
-/

open CategoryTheory

namespace CochainComplex

/-- The shift `Ω[s]` of a complex `Ω` with differentials of degree `+1`, by an integer `s`: the
complex whose object in degree `r` is `Ω^{r+s}` and whose differential out of degree `r` is the
differential `d^{r+s}` of `Ω`, with no sign.  It moves `Ω` by `s` steps towards lower degrees.

See more: bar-natan-tangles-cobordisms p.18; bar-natan-tangles-cobordisms p.18 -/
def unsignedShift {C : Type*} [Category C] [Preadditive C] (Ω : CochainComplex C ℤ) (s : ℤ) :
    CochainComplex C ℤ where
  X r := Ω.X (r + s)
  d r r' := Ω.d (r + s) (r' + s)
  shape r r' h := Ω.shape _ _ fun h' => h (by
    have h₁ : r + s + 1 = r' + s := h'
    have h₂ : r + 1 = r' := by omega
    exact h₂)
  d_comp_d' _ _ _ _ _ := Ω.d_comp_d _ _ _

end CochainComplex
