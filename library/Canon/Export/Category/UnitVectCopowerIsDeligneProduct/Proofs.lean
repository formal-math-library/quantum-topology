/-
Proof: finite-dimensional vector spaces are a unit for the Deligne tensor product.
-/
import Canon.Export.Category.UnitVectCopowerIsDeligneProduct.Statements
import Canon.Lemmas.Export.Category.DeligneVectUnit

/-!
# Vector spaces as a unit for the Deligne tensor product: proof

Evaluation at the one-dimensional space inverts composition with the tensoring.
-/

open CategoryTheory Limits

namespace Export

universe w

/- The imports of this file add a second linear structure on vector spaces; the one of the statement
file gets priority, so that the theorem below has the type of the statement term for term. -/
attribute [local instance 2000] ModuleCat.instLinear

variable {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C]

/-- A copower by finite-dimensional vector spaces is a Deligne tensor product with `Vect`, and
every other one is equivalent to it.

Route: right exactness is `Export.isRightExactBilinear_of_unit_iso` (a space is a sum of lines,
and additive functors out of `Vect` are exact); the universal property is
`TensorCat.isDeligneTensorProduct_of_unitIso`, whose inverse is evaluation at the line; uniqueness
of the product is `IsDeligneTensorProduct.exists_equivalence`. Departure: this redoes the older
`UnitVect.Copower.isDeligneProduct` over this library's notions, splitting each space
into lines by a basis, so the direct sums of the copower are not used. -/
theorem copower_isDeligneTensorProduct_proved (act : FGModuleCat.{w} k ⥤ C ⥤ C)
    (hact : TensorCat.IsFiniteCopower k act) :
    TensorCat.IsRightExactBilinear k act ∧ TensorCat.IsDeligneTensorProduct k act ∧
      ∀ (P : Type (w + 1)) [Category.{w} P] [Abelian P] [Linear k P]
        (T : FGModuleCat.{w} k ⥤ C ⥤ P), TensorCat.IsDeligneTensorProduct k T →
        ∃ e : C ≌ P, e.functor.Additive ∧ e.functor.Linear k ∧
          Nonempty (act ⋙ (Functor.whiskeringRight C C P).obj e.functor ≅ T) := by
  obtain ⟨h₁, h₂, -, ⟨unitIso⟩, -⟩ := hact
  refine ⟨isRightExactBilinear_of_unit_iso h₁ h₂ unitIso,
    isDeligneTensorProduct_of_bilinear_of_unit_iso h₁ h₂ unitIso, fun P _ _ _ T hT => ?_⟩
  obtain ⟨e, ⟨he₁, he₂, -⟩, he₃⟩ :=
    exists_equivalence_of_deligneTensorProduct_vect h₁ h₂ unitIso hT
  exact ⟨e, he₁, he₂, he₃⟩

end Export
