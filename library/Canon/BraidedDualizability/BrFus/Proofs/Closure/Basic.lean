import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion

/-!
# Ind-completions of multifusion categories as a property of a tensor category

The condition that the proofs of closure of `BrFus` pass through, on a tensor category of the
library of Brochier, Jordan and Snyder's cells: it is abelian and is the ind-completion of a
multifusion category.
-/

universe u

namespace BraidedDualizability.Closure

/-- A tensor category is abelian and is, as a tensor category, the ind-completion of a
multifusion category. -/
def IsIndMultifusionTensorCat {k : Type u} [Field k] (C : Canon.TensorCat.{u, u, u + 1} k) :
    Prop :=
  ∃ h : Canon.IsAbelianCategory C.carrier,
    letI := h.abelian
    Canon.IsIndMultifusionCategory k C.carrier

end BraidedDualizability.Closure
