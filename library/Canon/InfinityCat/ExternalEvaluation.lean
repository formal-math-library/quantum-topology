import Canon.InfinityCat.StableTensorProduct
import Canon.InfinityCat.TensoredMappingObject

/-!
# The exterior product of two evaluations

Let `⊠ : C × D ⟶ T` be the tensor product of two presentable stable infinity-categories.  Spectra
act on `C`, `D` and `T`, and for objects `x`, `x'` of `C` and `y`, `y'` of `D` there is a canonical
map of spectra `Maps (x, x') ⊗ Maps (y, y') ⟶ Maps (x ⊠ y, x' ⊠ y')`.  Its adjoint is the composite
`(M ⊗ N) ⊗ (x ⊠ y) ≃ (M ⊗ x) ⊠ (N ⊗ y) ⟶ x' ⊠ y'` of an interchange with the exterior product of the
evaluations of `M = Maps (x, x')` and `N = Maps (y, y')`.

## Main definitions

* `InfinityCat.IsExternalEvaluation`: an edge is this composite.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (spectra)

namespace InfinityCat

section Interchange

variable {U C D T : SSet.{u}}

/-- The component at a vertex of a transformation. -/
noncomputable def componentSimplex {X : SSet.{u}} (h : X ⊗ Δ[1] ⟶ T) (v : X _⦋0⦌) : T _⦋1⦌ :=
  yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)

/-- The invertible transformation `θ` identifies `a_T (M ⊗ N, P (x, y))` with
`P (a_C (M, x), a_D (N, y))` naturally in the four variables, and at `M = N = S` its components
agree up to homotopy with the identifications given by the unit constraints. -/
def IsInterchange (S : U _⦋0⦌) (aU : U ⊗ U ⟶ U) (ηU : U ⊗ Δ[1] ⟶ U) (aC : U ⊗ C ⟶ C)
    (ηC : C ⊗ Δ[1] ⟶ C) (aD : U ⊗ D ⟶ D) (ηD : D ⊗ Δ[1] ⟶ D) (aT : U ⊗ T ⟶ T)
    (ηT : T ⊗ Δ[1] ⟶ T) (P : C ⊗ D ⟶ T) (θ : ((U ⊗ U) ⊗ (C ⊗ D)) ⊗ Δ[1] ⟶ T) : Prop :=
  ι₀ ≫ θ = (aU ⊗ₘ P) ≫ aT ∧ ι₁ ≫ θ = tensorμ U U C D ≫ (aC ⊗ₘ aD) ≫ P ∧
    IsInvertibleTransformation θ ∧
    ∀ (x : C _⦋0⦌) (y : D _⦋0⦌), ∃ σ τ : T _⦋2⦌,
      T.δ 2 σ = aT.app (op ⦋1⦌) (componentSimplex ηU S, T.σ 0 (P.app (op ⦋0⦌) (x, y))) ∧
        T.δ 0 σ = componentSimplex ηT (P.app (op ⦋0⦌) (x, y)) ∧
        T.δ 2 τ = componentSimplex θ ((S, S), (x, y)) ∧
        T.δ 0 τ = P.app (op ⦋1⦌) (componentSimplex ηC x, componentSimplex ηD y) ∧
        T.δ 1 σ = T.δ 1 τ

/-- The edge `h` is a composite of a component of an interchange with the image of the pair
`(f, g)` under `P`. -/
def IsExternalEvaluation.IsComposite (S : U _⦋0⦌) (aU : U ⊗ U ⟶ U) (ηU : U ⊗ Δ[1] ⟶ U)
    (aC : U ⊗ C ⟶ C) (ηC : C ⊗ Δ[1] ⟶ C) (aD : U ⊗ D ⟶ D) (ηD : D ⊗ Δ[1] ⟶ D)
    (aT : U ⊗ T ⟶ T) (ηT : T ⊗ Δ[1] ⟶ T) (P : C ⊗ D ⟶ T)
    {M N : U _⦋0⦌} {x x' : C _⦋0⦌} {y y' : D _⦋0⦌}
    (f : Edge (aC.app (op ⦋0⦌) (M, x)) x') (g : Edge (aD.app (op ⦋0⦌) (N, y)) y')
    (h : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (M, N), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x', y'))) : Prop :=
  ∃ θ, IsInterchange S aU ηU aC ηC aD ηD aT ηT P θ ∧
    ∃ σ : T _⦋2⦌, T.δ 2 σ = componentSimplex θ ((M, N), (x, y)) ∧
      T.δ 0 σ = P.app (op ⦋1⦌) (f.edge, g.edge) ∧ T.δ 1 σ = h.edge

end Interchange

/-- Let `P : C × D ⟶ T`, written `⊠`, exhibit `T` as the tensor product of the presentable stable
infinity-categories `C` and `D`.  Spectra act on themselves, `C`, `D` and `T` by the unitors, with
the sphere `S` as unit.  Let `evC : M ⊗ x ⟶ x'` and `evD : N ⊗ y ⟶ y'` exhibit `M` and `N` as the
mapping spectra `Maps (x, x')` and `Maps (y, y')`.  An edge `ε : (M ⊗ N) ⊗ (x ⊠ y) ⟶ x' ⊠ y'` is
the *exterior product* of the two evaluations when it is a composite of the interchange
`(M ⊗ N) ⊗ (x ⊠ y) ≃ (M ⊗ x) ⊠ (N ⊗ y)` with `evC ⊠ evD`.  Its adjoint is the canonical map
`Maps (x, x') ⊗ Maps (y, y') ⟶ Maps (x ⊠ y, x' ⊠ y')`.

See more: gaitsgory-rozenblyum-vol1 p.106 ; gaitsgory-rozenblyum-vol1 p.95 ; gaitsgory-rozenblyum-vol1 p.97
Convention: auxiliary construction: the canonical map `Maps(x, x') ⊗ Maps(y, y') ⟶ Maps(x ⊠ y, x' ⊠ y')` of 7.4.2(b) in adjoint form. An interchange is any natural equivalence extending the unitors' identification at the sphere; for spectra any two have homotopic components -/
def IsExternalEvaluation {C D T : SSet.{w + 1}} (S : spectra.{w} _⦋0⦌)
    (aU : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}) (ηU : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w})
    (aC : spectra.{w} ⊗ C ⟶ C) (ηC : C ⊗ Δ[1] ⟶ C) (aD : spectra.{w} ⊗ D ⟶ D)
    (ηD : D ⊗ Δ[1] ⟶ D) (aT : spectra.{w} ⊗ T ⟶ T) (ηT : T ⊗ Δ[1] ⟶ T) (P : C ⊗ D ⟶ T)
    {M N : spectra.{w} _⦋0⦌} {x x' : C _⦋0⦌} {y y' : D _⦋0⦌}
    (evC : Edge (aC.app (op ⦋0⦌) (M, x)) x') (evD : Edge (aD.app (op ⦋0⦌) (N, y)) y')
    (ε : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (M, N), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x', y'))) : Prop :=
  IsStableTensorProduct.{w} P ∧
    (IsUnitor.{w} S aU ηU ∧ IsUnitor.{w} S aC ηC ∧ IsUnitor.{w} S aD ηD ∧ IsUnitor.{w} S aT ηT) ∧
    (IsMappingObject aC x evC ∧ IsMappingObject aD y evD) ∧
    IsExternalEvaluation.IsComposite S aU ηU aC ηC aD ηD aT ηT P evC evD ε

end InfinityCat
