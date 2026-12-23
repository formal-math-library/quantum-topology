/-
The one-object bicategory of pairs of finite-dimensional vector spaces.
-/
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.Bicategory.Presemisimple.VectPair
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect

/-!
# The one-object bicategory of pairs of vector spaces

The category of pairs of finite-dimensional rational vector spaces, with the tensor product
taken part by part, is finite semisimple and its unit, a line in each part, is not simple.  So
the one-object bicategory of this monoidal category is a linear 2-category with finite
semisimple categories of 1-morphisms and one object, which is not presemisimple: the identity of
a simple object of a presemisimple 2-category is simple.

## Main results

* `CategoryTheory.VectPair.not_presemisimple_deloop`: the one-object bicategory is not
  presemisimple.
-/

namespace CategoryTheory.VectPair

open Limits MonoidalCategory

attribute [local instance] preadditive linear monoidalPreadditive monoidalLinear
  MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom locallyLinear_deloop

/-- The one-object bicategory of pairs of vector spaces is not presemisimple: its object would be
a direct sum of simple objects, hence itself simple with a simple identity, or zero. -/
theorem not_presemisimple_deloop :
    ¬Bicategory.Presemisimple ℚ (MonoidalSingleObj VectPair) := fun h => by
  obtain ⟨hls, -, hsum, hinf⟩ := h
  obtain ⟨n, Y, S, hY, ⟨ι, ρ, -, -, c, ⟨hc⟩, ⟨e⟩⟩, -⟩ :=
    hsum (MonoidalSingleObj.star VectPair)
  rcases n with _ | n
  · have h0 : 𝟙 c.pt = 0 := by rw [← IsBilimit.total hc]; simp
    have hz : IsZero (𝟙_ VectPair) := ((IsZero.iff_id_eq_zero c.pt).2 h0).of_iso e.symm
    exact MonoidalSingleObj.id_unit_fgModuleCat_ne_zero ℚ (congrArg _root_.Prod.fst ((IsZero.iff_id_eq_zero _).1 hz))
  · exact not_simple_tensorUnit (hinf (Y 0) (hY 0)).2.2

end CategoryTheory.VectPair
