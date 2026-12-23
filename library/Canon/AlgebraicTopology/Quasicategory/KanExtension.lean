import Canon.AlgebraicTopology.Quasicategory.Colimit

/-!
# Kan extensions along a functor of quasi-categories

Let `F : D ⟶ C` be a functor of quasi-categories and let `E` be a quasi-category.  Restriction
along `F` is the functor `F^* : Fun(C, E) ⟶ Fun(D, E)`, `Ψ ↦ Ψ ∘ F`.  The functor of left Kan
extension along `F` is the partially defined left adjoint of `F^*`, and the functor of right Kan
extension along `F` is its partially defined right adjoint.  Each is defined on the full
subcategory of the functors `Φ : D ⟶ E` at which the adjoint has a value, and takes its values in
`Fun(C, E)`.

A value at `Φ` is given with its universal transformation: for the left adjoint a functor
`Ψ : C ⟶ E` with a unit `Φ ⟶ Ψ ∘ F`, for the right adjoint a functor `Ψ` with a counit
`Ψ ∘ F ⟶ Φ`.

## Main definitions

* `SSet.IsUniversalUnit`, `SSet.IsUniversalCounit`: the universal properties of a unit and of a
  counit, for maps of simplicial sets.
* `SSet.IsLeftKanExtension F Φ Ψ η`: the functor `Ψ` with the unit `η` is a left Kan extension of
  `Φ` along `F`.
* `SSet.IsRightKanExtension F Φ Ψ ε`: the functor `Ψ` with the counit `ε` is a right Kan extension
  of `Φ` along `F`.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

variable {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E)

/-- The map `η : Δ[1] ⊗ D ⟶ E` is a universal unit from `Φ : D ⟶ E` to the restriction `Ψ ∘ F`
of `Ψ : C ⟶ E` along `F : D ⟶ C`.

The restriction map `F^* : Fun(C, E) ⟶ Fun(D, E)` and the vertex `Φ` of `Fun(D, E)` have a comma
`Φ ↓ F^*`, whose vertices are the pairs of a vertex `Ψ'` of `Fun(C, E)` and an arrow from `Φ` to
`Ψ' ∘ F` in `Fun(D, E)`.  The condition is that the pair of `Ψ` and `η`, the latter read as an
arrow of `Fun(D, E)`, is a vertex of this comma, and that this vertex is initial
(`SSet.IsHomInitial`). -/
def IsUniversalUnit (Ψ : C ⟶ E) (η : Δ[1] ⊗ D ⟶ E) : Prop :=
  ∃ v : (comma (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E) (eHomWhiskerRight SSet F E)) _⦋0⦌,
    yonedaEquiv.symm v ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ η)) ∧
      yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = curry (fst C Δ[0] ≫ Ψ) ∧
      IsHomInitial _ v

/-- The map `ε : Δ[1] ⊗ D ⟶ E` is a universal counit from the restriction `Ψ ∘ F` of `Ψ : C ⟶ E`
along `F : D ⟶ C` to `Φ : D ⟶ E`.

The restriction map `F^* : Fun(C, E) ⟶ Fun(D, E)` and the vertex `Φ` of `Fun(D, E)` have a comma
`F^* ↓ Φ`, whose vertices are the pairs of a vertex `Ψ'` of `Fun(C, E)` and an arrow from
`Ψ' ∘ F` to `Φ` in `Fun(D, E)`.  The condition is that the pair of `Ψ` and `ε`, the latter read as
an arrow of `Fun(D, E)`, is a vertex of this comma, and that this vertex is terminal: the mapping
space to it from every vertex of the comma is contractible. -/
def IsUniversalCounit (Ψ : C ⟶ E) (ε : Δ[1] ⊗ D ⟶ E) : Prop :=
  ∃ v : (comma (eHomWhiskerRight SSet F E) (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E)) _⦋0⦌,
    yonedaEquiv.symm v ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ ε)) ∧
      yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ fst _ _ = curry (fst C Δ[0] ≫ Ψ) ∧
      ∀ w, trivialFibrations (toUnit (homSpace _ w v))

/-- The functor `Ψ : C ⟶ E` with the unit `η : Φ ⟶ Ψ ∘ F` is a **left Kan extension** of the
functor `Φ : D ⟶ E` along the functor `F : D ⟶ C`, where `C`, `D` and `E` are quasi-categories.
When the diagrams of `Φ` on the slices of `F` have colimits, this is the pointwise left Kan
extension (`InfinityFoundations.isLeftKanExtension_iff_isPointwiseLeftKanExtension`).

The functor of left Kan extension along `F` is the partially defined left adjoint of the
restriction functor `F^* : Fun(C, E) ⟶ Fun(D, E)`.  The predicate says that this adjoint is
defined at `Φ` with value `Ψ` and unit `η`: the pair of `Ψ` and `η` is an initial object of the
comma quasi-category `Φ ↓ F^*` (`SSet.IsUniversalUnit`).

See more: standard textbooks
See more: gaitsgory-rozenblyum-vol1 p.64
Convention: LKE_F is given by its values: Ψ with the unit η : Δ¹ ⊗ D ⟶ E (Φ at the vertex 0, Ψ ∘ F at the vertex 1) is its value at Φ when (Ψ, η) is an initial vertex of the comma Φ ↓ F^*; false unless C, D and E are quasi-categories. -/
def IsLeftKanExtension (Ψ : C ⟶ E) (η : Δ[1] ⊗ D ⟶ E) : Prop :=
  Quasicategory C ∧ Quasicategory D ∧ Quasicategory E ∧ IsUniversalUnit F Φ Ψ η

/-- The functor `Ψ : C ⟶ E` with the counit `ε : Ψ ∘ F ⟶ Φ` is a **right Kan extension** of the
functor `Φ : D ⟶ E` along the functor `F : D ⟶ C`, where `C`, `D` and `E` are quasi-categories.

The functor of right Kan extension along `F` is the partially defined right adjoint of the
restriction functor `F^* : Fun(C, E) ⟶ Fun(D, E)`.  The predicate says that this adjoint is
defined at `Φ` with value `Ψ` and counit `ε`: the pair of `Ψ` and `ε` is a terminal object of the
comma quasi-category `F^* ↓ Φ` (`SSet.IsUniversalCounit`).

See more: gaitsgory-rozenblyum-vol1 p.64
See more: gaitsgory-rozenblyum-vol1 p.63
See more: gaitsgory-rozenblyum-vol1 p.64
Convention: RKE_F is given by its values: Ψ with the counit ε : Δ¹ ⊗ D ⟶ E (Ψ ∘ F at the vertex 0, Φ at the vertex 1) is its value at Φ when (Ψ, ε) is a terminal vertex of the comma F^* ↓ Φ; false unless C, D and E are quasi-categories. -/
def IsRightKanExtension (Ψ : C ⟶ E) (ε : Δ[1] ⊗ D ⟶ E) : Prop :=
  Quasicategory C ∧ Quasicategory D ∧ Quasicategory E ∧ IsUniversalCounit F Φ Ψ ε

end SSet
