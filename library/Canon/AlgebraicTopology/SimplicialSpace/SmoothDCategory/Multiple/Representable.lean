import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple

open CategoryTheory Opposite Simplicial

noncomputable section

namespace CategoryTheory

/-- `c ↦ Y_c`, the levelwise discrete representables as one functor `Kᵒᵖ ⥤ (K ⥤ sSet)`:
`coyoneda` followed by the inclusion of sets as constant simplicial sets. Its value at `op c`
is `discreteCorepr c`. For `K = (Δ^S)ᵒᵖ` and `c = op m`, `discreteCorepr (op m)` renders only
the first two arrows `∆S ֒→ PSh(∆S) ֒→ PSh∆(∆S)` of `j∆S`, on objects; its value at `op n` is
the constant simplicial set on `op m ⟶ op n`, and `(op m ⟶ op n) ≃ (n ⟶ m)` (`opEquiv`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.2, p. 8.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
def discreteCoreprFunctor (K : Type) [SmallCategory K] : Kᵒᵖ ⥤ K ⥤ SSet.{0} :=
  coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

namespace Multisimplex
variable {ι : Type} (S : Set ι) {A : Type*} [Category A]

/-- `j_{Δ^S}(m)`, pulled back to `A × Δ^ι` (`A = Cart × Γ`): `(a, n) ↦ Hom(n_S, m)`, constant
in `A` and in the directions not in `S`. On `Δ^ι` alone, `j∆S(m)` is
`(restrict S).op ⋙ discreteCorepr (op m)`: restriction along the projection `∆×d → ∆S`
(`n ↦ n_S`) of the discrete representable of `m`; `Prod.snd` adds the factor `A`. Its value at
`(a, op n)` is the constant simplicial set on `op m ⟶ op n_S`, and
`(op m ⟶ op n_S) ≃ (n_S ⟶ m)` (`opEquiv`). The module's `externalTensor S m` is tensoring
with this presheaf after `c_S`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.2, p. 8.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
def discreteRepr (m : S → SimplexCategory) : A × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Prod.snd _ _ ⋙ (restrict S).op ⋙ discreteCorepr (op m)

/-- `m ↦ j_{Δ^S}(m)`, pulled back to `A × Δ^ι`, as a functor of `m ∈ Δ^S`: a map `m ⟶ m'` acts
on `Hom(n_S, m)` by composition. It is `discreteCoreprFunctor` on `(Δ^S)ᵒᵖ` (after
`Δ^S ≌ (Δ^S)ᵒᵖᵒᵖ`) followed by restriction along `A × (Δ^ι)ᵒᵖ → (Δ^S)ᵒᵖ`, `(a, n) ↦ n_S`; its
value at `m` is `discreteRepr S m`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.2, p. 8.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
def discreteReprFunctor :
    (S → SimplexCategory) ⥤ (A × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  opOp _ ⋙ discreteCoreprFunctor _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (Prod.snd _ _ ⋙ (restrict S).op)

end Multisimplex

end CategoryTheory
