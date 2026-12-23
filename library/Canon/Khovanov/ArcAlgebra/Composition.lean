/-
The canonical comparison map from the tensor product of two tangle complexes to the complex of
the stacked diagram.
-/
import Canon.Khovanov.ArcAlgebra.Compose
import Canon.Khovanov.ArcAlgebra.TangleComplex

/-!
# The complex of stacked diagrams

The canonical map `F(D₂) ⊗ F(D₁) → F(D₂ D₁)` is, on each summand, Khovanov's contraction `ψ` with
the sign that the shifts of the complexes produce.

## Main definitions

* `KhovanovArc.IsContraction`: being that map.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {o₂ : D₂.Orientation}
  {o₁ : D₁.Orientation}

/-- A map of complexes `Φ : F(D₂) ⊗ F(D₁) → F(D₂ D₁)`, the tensor product over `Hᵐ`, is the
contraction when for all sets `L₂`, `L₁` of crossings of the two diagrams with the 1-resolution it
sends `v₂ ⊗ v₁`, for `v₂` in `F(D₂(L₂))` and `v₁` in `F(D₁(L₁))`, to `(-1) ^ (x₁ |L₂|)` times
`ψ (v₂, v₁)` in the summand of the resolution of `D₂ D₁` that restricts to the two resolutions.
There is at most one such map.

See more: khovanov-functor-valued-tangles p.35
See more: khovanov-functor-valued-tangles p.24
Convention: the source leaves the identification of the shifts implicit; moving `[x₁]` past the first factor gives the sign, with which the maps commute with the differentials. -/
def IsContraction (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)))
    (Φ : GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁) ⟶
      tangleComplex (D₂.stack D₁) (o₂.stack o₁ h)) : Prop :=
  ∀ (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) (L : Finset (D₂.stack D₁).Crossing)
    (hL : resolutionAt (D₂.stack D₁) L = Fin.append (resolutionAt D₂ L₂) (resolutionAt D₁ L₁))
    {i₂ i₁ i : ℤ} (hi : i₂ + i₁ = i) (h₂ : (L₂.card : ℤ) = i₂ + D₂.xCount o₂)
    (h₁ : (L₁.card : ℤ) = i₁ + D₁.xCount o₁)
    (h' : (L.card : ℤ) = i + (D₂.stack D₁).xCount (o₂.stack o₁ h))
    (v₂ : Generator D₂ (resolutionAt D₂ L₂) → ℤ) (v₁ : Generator D₁ (resolutionAt D₁ L₁) → ℤ),
    (HomologicalComplex.ιMapBifunctor (tangleComplex D₂ o₂) (tangleComplex D₁ o₁)
        (GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m)
          (ArcAlgebra.grading n) ℤ) (ComplexShape.up ℤ) i₂ i₁ i hi ≫ Φ.f i).1
        (GradedBimodule.tmulHom (vertexInclusion D₂ o₂ L₂ h₂ v₂) (vertexInclusion D₁ o₁ L₁ h₁ v₁)) =
      vertexInclusion (D₂.stack D₁) (o₂.stack o₁ h) L h'
        ((-1 : ℤ) ^ (D₁.xCount o₁ * L₂.card) • composeMap hL v₂ v₁)

end KhovanovArc
