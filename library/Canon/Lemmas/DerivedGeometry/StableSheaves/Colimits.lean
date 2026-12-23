import Canon.Lemmas.DerivedGeometry.StableSheaves.Sheaves

/-!
# Colimits of sheaves on a prestack

The sheaves on a prestack have small colimits, and a cocone of sheaves is a colimit cocone exactly
when its values at all dg points are.

## Main results

* `DerivedGeometry.StableSheaves.exists_colimits_qcoh`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory

noncomputable section

namespace DerivedGeometry.StableSheaves

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k)

/-- **The sheaves on a prestack have small colimits, detected by the values.** -/
theorem exists_colimits_qcoh :
    SSet.IsCocomplete.{u} (Prestack.QCoh Y : SSet.{u + 1}) ∧
      ∀ {K : SSet.{u + 1}} (_ : ∀ n, Small.{u} (K.obj n))
        {d : K ⊗ Δ[1] ⟶ (Prestack.QCoh Y : SSet.{u + 1})}
        {x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (_ : SSet.ι₁ ≫ d = SSet.const x),
          InfinityCat.IsColimitCocone d x ↔
            ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
              InfinityCat.IsColimitCocone (d ≫ Prestack.underlyingEvaluation Y y)
                ((Prestack.underlyingEvaluation Y y).app _ x) :=
  have := quasicategory_dgAlgebra k
  have h := (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    (fun R => ⟨quasicategory_moduleCategory R,
      @isPresentable_moduleCategory _ _ _ R (quasicategory_moduleCategory R)⟩)
    (fun R => isStableCategory_moduleCategory R) (fun R S φ =>
      let ⟨F, F₁, G, hF, _, hF₁, _, h⟩ := exists_transport_restriction (R := R) (S := S) φ
      ⟨F, F₁, G, hF, hF₁, h⟩) Y).2
  ⟨h.1, fun {K} hK {d} {x} hx => h.2 K hK d x hx⟩

end DerivedGeometry.StableSheaves

end
