import Canon.AlgebraicTopology.Operad.Augmentation
import Canon.Topology.Homotopy.Path
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Data.Fin.Tuple.Sort

universe u v w

open Topology unitInterval Topology.Homotopy

namespace GenLoop
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {M N : Type w}
  {x₀ : X} {y₀ : Y}
/-- The smash pairing `Ωᴹ X × Ωᴺ Y → Ωᴹ⊕ᴺ(X ∧ Y)`, `(f ∧ g)(s, t) = f(s) ∧ g(t)`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 71.
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
def smash (f : Ω^ M X x₀) (g : Ω^ N Y y₀) :
    Ω^ (M ⊕ N) (SmashProduct x₀ y₀) (SmashProduct.base x₀ y₀) :=
  ⟨⟨fun t => SmashProduct.mk x₀ y₀ (f (t ∘ Sum.inl)) (g (t ∘ Sum.inr)), continuous_quot_mk.comp
      ((f.1.continuous.comp (continuous_pi fun i => continuous_apply (Sum.inl i))).prodMk
        (g.1.continuous.comp (continuous_pi fun i => continuous_apply (Sum.inr i))))⟩,
    fun _ ht => Quot.sound ⟨(Cube.boundary_sum_iff.mp ht).imp (GenLoop.boundary f _)
      (GenLoop.boundary g _), Or.inl rfl⟩⟩

/-- The smash pairing `Ωᵐ X × Ωⁿ Y → Ωᵐ⁺ⁿ(X ∧ Y)`, coordinates of `Iᵐ⁺ⁿ` split by
`finSumFinEquiv`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 71.
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
def smashFin {m n : ℕ} (f : Ω^ (Fin m) X x₀) (g : Ω^ (Fin n) Y y₀) :
    Ω^ (Fin (m + n)) (SmashProduct x₀ y₀) (SmashProduct.base x₀ y₀) :=
  GenLoop.congr _ finSumFinEquiv (smash f g)
end GenLoop
