import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic
import Canon.AlgebraicTopology.Quasicategory.Enriched.Dual
import Canon.AlgebraicTopology.Quasicategory.Enriched.FibreArrows
import Canon.InfinityFoundations.Yoneda

/-!
# The presheaf of a V-∞-category

Let `V` be a monoidal ∞-category and `V^{∨⊗} → Δ` the Cartesian fibration of the functor
`Δᵒᵖ → Cat∞` that `V` is. An object `x = (V_1, …, V_n)` of it stands for the free V-∞-category `Δ_x`
on the graph `0 ⟶ 1 ⟶ ⋯ ⟶ n` with the mapping objects `V_1, …, V_n`. A V-∞-category `C` is sent to
the presheaf `x ↦ Map(Δ_x, C)` on `V^{∨⊗}`.

## Main definitions

* `ComplementaryLemmas.functorsFromStrings`: the V-functors `Δ_x ⟶ C`, for all `x`.
* `SSet.PresheafEmbedding`: the presheaf `Map(–, C)`.
-/

universe u

open CategoryTheory Simplicial SSet

noncomputable section

namespace ComplementaryLemmas

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- The V-functors from the V-∞-categories `Δ_x` to `C`, for all objects `x` of `V^{∨⊗}` at once.

The V-∞-category `Δ_x` of an object `x = (V_1, …, V_n)` is the free one on the graph
`0 ⟶ 1 ⟶ ⋯ ⟶ n` with the mapping objects `V_1, …, V_n`. So a V-functor `Δ_x ⟶ C` is a list `ξ` of
`n + 1` objects of `C` and an arrow from `x` to `(C(ξ_0, ξ_1), …, C(ξ_{n-1}, ξ_n))`, the value of
`C` at `ξ`, in the fibre of `V^⊗` over `[n]`. The objects of this simplicial set are the `x` with
such a pair.

See more: gepner-haugseng-enriched p.18 ; gepner-haugseng-enriched p.49 -/
def functorsFromStrings (D : DualCartesianFibration q) (C : CategoricalAlgebraOnSpace q) :
    SSet.{u} :=
  arrowsBetween (opFunctor.map D.dualToNerve ≫ opFunctorCompOpFunctorIso.hom.app _)
    (C.toHom ≫ D.toNerve)

/-- The object `x` of `V^{∨⊗}` that belongs to a V-functor `Δ_x ⟶ C`. -/
def functorsFromStrings.proj (D : DualCartesianFibration q) (C : CategoricalAlgebraOnSpace q) :
    functorsFromStrings D C ⟶ D.total.op :=
  arrowsBetween.fst _ _

end ComplementaryLemmas

namespace SSet

variable {W : SSet.{u + 1}} {r : W ⟶ deltaOpNerve.{u + 1}}

/-- The presheaf `Map(–, C) : (V^{∨⊗})ᵒᵖ → S` of a V-∞-category `C`, the image of `C` under the
embedding of V-∞-categories into the presheaves on `V^{∨⊗}`. Its value at `x = (V_1, …, V_n)` is the
space of V-functors `Δ_x ⟶ C`: it classifies the left fibration of these V-functors.

The spaces of `S` are small. A V-∞-category has such a presheaf if its space of objects is small and
the mapping spaces of `V` are, up to equivalence, and not in general. The maps of presheaves that
V-functors induce are not part of this structure.

See more: gepner-haugseng-enriched p.18 -/
structure PresheafEmbedding (D : DualCartesianFibration r) (C : CategoricalAlgebraOnSpace r) where
  /-- The presheaf. -/
  presheaf : (presheaves.{u} D.total) _⦋0⦌
  isClassified : InfinityFoundations.IsClassifiedBySpaces
    (ComplementaryLemmas.functorsFromStrings.proj D C) (presheaves.toHom presheaf)

end SSet
