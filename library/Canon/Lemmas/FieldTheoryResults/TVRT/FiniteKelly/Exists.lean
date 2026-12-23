/-
Existence of finite Kelly products.
-/
import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.Lemmas.TensorCat.DeligneKellyExists

/-!
# Products in `Cat_ℂ`

Two essentially small finitely cocomplete complex linear categories have a Deligne–Kelly product
that is essentially small again.

* `FieldTheoryResults.TVRT.exists_catCProduct`: the products.
-/

open HigherFusion

namespace FieldTheoryResults.TVRT

/-- Two objects of `Cat_ℂ` have a product. -/
theorem exists_catCProduct (A B : CatCObj) : ∃ E : CatCObj, Nonempty (CatCProduct A B E) := by
  obtain ⟨P, _, _, _, T, _, h⟩ := TensorCat.exists_isDeligneKellyProduct (k := ℂ) (A := A) (B := B)
  have := h.hasFiniteColimits
  exact ⟨⟨⟨P⟩⟩, ⟨⟨T, h⟩⟩⟩

end FieldTheoryResults.TVRT
