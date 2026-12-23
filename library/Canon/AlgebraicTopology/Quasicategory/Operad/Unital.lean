import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {O : SSet.{u}}

/-- Auxiliary: only the unitality condition of HA Definition 2.3.1.1, on any map
`p : O^⊗ ⟶ N(Fin∗)`: for every vertex `X₀` over `⟨0⟩` and every object `Y` over `⟨1⟩` the space
of nullary operations `Mul_O(∅, Y) = Map_{O^⊗}(X₀, Y)` is contractible. It does not say that `p`
is an ∞-operad, and it holds vacuously when nothing lies over `⟨0⟩`; it is meaningful only at the
structure map of an ∞-operad, as in `InfinityOperad.IsUnitalization` (at `O₀.proj` and `C.proj`).
The printed notion is `IsInfinityOperadUnital`.
See more: Lurie, Higher Algebra, Definition 2.3.1.1 (auxiliary; the printed notion is
`IsInfinityOperadUnital`).
Catalogue: ht-def-unital-operad-2.
Catalogue: ht-def-unitalization. -/
def IsUnitalInfinityOperad (p : O ⟶ finPointedNerve.{u}) : Prop :=
  ∀ x₀ y : O _⦋0⦌, p.app _ x₀ = finStarVertex 0 → p.app _ y = finStarVertex 1 →
    trivialFibrations (toUnit (homSpace O x₀ y))

/-- `p : O^⊗ ⟶ N(Fin∗)` is a *unital ∞-operad* (HA Definition 2.3.1.1): `p` is an ∞-operad
(HA Definition 2.1.1.10, `IsInfinityOperad`) and, for every object `Y` of `O` (a vertex over
`⟨1⟩`), the space `Mul_O(∅, Y)` is contractible, read as: `Map_{O^⊗}(X₀, Y)` is contractible for
every vertex `X₀` over `⟨0⟩` (`IsUnitalInfinityOperad`).
Not claimed: that the condition for one `X₀` over `⟨0⟩` gives it for every `X₀`.
See more: Lurie, Higher Algebra, Definition 2.3.1.1.
Catalogue: ht-def-unital-operad-2. -/
def IsInfinityOperadUnital (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsInfinityOperad p ∧ IsUnitalInfinityOperad p

namespace InfinityOperad

/-- A map of ∞-operads `f : O₀^⊗ → O^⊗` *exhibits `O₀^⊗` as a unitalization of `O^⊗`*. This
means that `O₀^⊗` is unital (HA 2.3.1.1) and that, for every unital ∞-operad `C^⊗`,
postcomposition with `f` restricts to a map `θ : Alg_C(O₀) → Alg_C(O)` between `C`-algebra
objects which is an equivalence of ∞-categories.
See more: Lurie, Higher Algebra, Definition 2.3.1.10.
Catalogue: ht-def-unitalization. -/
def IsUnitalization {O₀ O : InfinityOperad.{u}} (f : O₀.toSSet ⟶ O.toSSet) : Prop :=
  ∃ hf : IsOperadMap O₀.proj O.proj f, IsUnitalInfinityOperad O₀.proj ∧
    ∀ C : InfinityOperad.{u}, IsUnitalInfinityOperad C.proj →
      ∃ θ : (operadAlgebras C.proj O₀.proj : SSet.{u}) ⟶ operadAlgebras C.proj O.proj,
        θ ≫ (operadAlgebras C.proj O.proj).ι = (operadAlgebras C.proj O₀.proj).ι ≫
          pullback.map _ _ _ _ ((ihom C.toSSet).map f) (𝟙 _) (𝟙 _)
            (by rw [Category.comp_id, ← Functor.map_comp, hf.1])
            (by simp only [Category.comp_id, Category.id_comp]) ∧
        IsCategoricalEquivalence θ

/-- A *unitalization of `O^⊗`*, bundled: an ∞-operad `O₀^⊗` and a map of ∞-operads
`O₀^⊗ → O^⊗` that exhibits `O₀^⊗` as a unitalization of `O^⊗` (`IsUnitalization`). HA calls
such a map ⸢a unitalization⸣ and says that it is determined up to equivalence when it exists.
See more: Lurie, Higher Algebra, Definition 2.3.1.10.
Catalogue: ht-def-unitalization. -/
structure Unitalization (O : InfinityOperad.{u}) where
  /-- The unital ∞-operad `O₀^⊗`. -/
  source : InfinityOperad.{u}
  /-- The map of ∞-operads `f : O₀^⊗ → O^⊗`. -/
  map : source.toSSet ⟶ O.toSSet
  /-- `map` exhibits `source` as a unitalization of `O^⊗`. -/
  isUnitalization : IsUnitalization map

end InfinityOperad

end SSet
