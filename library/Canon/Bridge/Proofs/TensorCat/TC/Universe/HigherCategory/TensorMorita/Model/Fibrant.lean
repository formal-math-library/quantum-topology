import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.TensorMorita.Model

/-!
# Fibrancy of models of the Morita 3-category

The diagram of a model is injectively fibrant, so that homotopy fixed points and mapping spaces
into it are formed strictly.
-/

universe w

namespace Canon

/-- The diagram of a model is injectively fibrant. -/
theorem TensorMoritaModel.isInjectivelyFibrant {k : Type w} [Field k] (T : TensorMoritaModel k) :
    IsInjectivelyFibrant T.category.space :=
  T.exhaustive.1

end Canon
