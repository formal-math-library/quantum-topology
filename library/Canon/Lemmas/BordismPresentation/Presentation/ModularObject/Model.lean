/-
Models of the anomaly-free modular presentation from anomaly-free modular categories.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The model of an anomaly-free modular category

* `ModularObjectOfCategory.dataOfModel_modelOfData`: the data of the model of data are these data.
* `ModularObjectOfCategory.exists_model`: an anomaly-free modular category gives a model of the
  anomaly-free modular presentation in `LinCat^ss_k`.
-/

universe w v u₁ u u₂

open CategoryTheory CategoryTheory.Bicategory

namespace BordismPresentation

namespace ModularObjectOfCategory

/-- The data of the model of an anomaly-free modular object are its data. -/
theorem dataOfModel_modelOfData {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)
    (hD : D.IsAnomalyFree) : dataOfModel (modelOfData.{w, v, u₁, u} D hD) = D := by
  cases D
  rfl

open FinSemisimpleLinCat in
/-- An anomaly-free modular category gives, for every Deligne structure, a model of the
anomaly-free modular presentation on its category, whose product and
unit are those of cells of the category. -/
theorem exists_model {k : Type w} [Field k] [IsAlgClosed k]
    (V : DeligneSymMonBicat.{w, v, u} k) (C : TensorCat.ModularCat.{w, v, u} k)
    (h : TensorCat.IsAnomalyFree k C.twist) :
    letI : MonoidalCategory (ofModularCat C).carrier := C.monoidalCategory
    letI : BraidedCategory (ofModularCat C).carrier := C.braidedCategory
    ∃ (K : V.BraidedCells (ofModularCat C))
      (φ : anomalyFreeModularPresentation.{u₂}.Model V.toSymMonBicat),
        ∃ (Δ : ofModularCat C ⟶ V.monoidal.tensorObj (ofModularCat C) (ofModularCat C))
          (cap : ofModularCat C ⟶ V.monoidal.tensorUnit.unit)
          (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
          (tA : LinearTrace k (ofModularCat C).carrier)
          (t₂ : LinearTrace k
            (V.monoidal.tensorObj (ofModularCat C) (ofModularCat C)).carrier)
          (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier),
          dataOfModel φ = data K C.twist adjm adje tA t₂ t₁ := by
  obtain ⟨K, D, hD, -, Δ, cap, adjm, adje, tA, t₂, t₁, rfl⟩ := exists_modularObject V C h
  exact ⟨K, modelOfData _ hD, Δ, cap, adjm, adje, tA, t₂, t₁, dataOfModel_modelOfData _ hD⟩

end ModularObjectOfCategory

end BordismPresentation
