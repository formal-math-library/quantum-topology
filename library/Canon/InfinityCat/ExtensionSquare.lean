import Canon.InfinityCat.Equivalence

/-!
# Extensions of squares of functors

A square of functors that commutes up to a transformation is extended, along maps at its four
corners, by a square of extensions of the four functors when the transformation of the big square
restricts to the small one through the identifications of the extensions.

## Main definitions

* `InfinityCat.IsExtensionOfSquare`: a transformation extends the transformation of a square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {A B C D A' B' C' D' : SSet.{u}}

/-- Let `a ≫ b` and `c ≫ d` be the two sides of a square of functors, with corners mapped by
`jA`, `jB`, `jC`, `jD` to those of a square with sides `a' ≫ b'` and `c' ≫ d'`, and let the
invertible transformations `θa`, `θb`, `θc`, `θd` identify the restrictions of the primed
functors with the unprimed ones.  A transformation `α` from `a' ≫ b'` to `c' ≫ d'` *extends* a
transformation `β` from `a ≫ b` to `c ≫ d` if, as transformations of functors on `A` and up to
homotopy, `θa` and `θb` followed by `β` is `α` restricted along `jA` followed by `θc` and `θd`.
Such an `α` need not be unique.  It is unique if `jA` is the inclusion of an ordinary category in
its Ind-category and `a' ≫ b'` preserves filtered colimits; neither is part of the condition.

See more: lurie-htt p.424 ; gaitsgory-rozenblyum-vol1 p.222
Convention: each composite is witnessed by a prism, the two last prisms sharing their third face; the corners are any simplicial sets, in the sources infinity-categories and their Ind-completions. -/
def IsExtensionOfSquare (jA : A ⟶ A') (jB : B ⟶ B') (jC : C ⟶ C') (jD : D ⟶ D') (a : A ⟶ B)
    (b : B ⟶ D) (c : A ⟶ C) (d : C ⟶ D) (a' : A' ⟶ B') (b' : B' ⟶ D') (c' : A' ⟶ C')
    (d' : C' ⟶ D') (θa : A ⊗ Δ[1] ⟶ B') (θb : B ⊗ Δ[1] ⟶ D') (θc : A ⊗ Δ[1] ⟶ C')
    (θd : C ⊗ Δ[1] ⟶ D') (β : A ⊗ Δ[1] ⟶ D) (α : A' ⊗ Δ[1] ⟶ D') : Prop :=
  (ι₀ ≫ θa = jA ≫ a' ∧ ι₁ ≫ θa = a ≫ jB ∧ IsInvertibleTransformation θa) ∧
    (ι₀ ≫ θb = jB ≫ b' ∧ ι₁ ≫ θb = b ≫ jD ∧ IsInvertibleTransformation θb) ∧
    (ι₀ ≫ θc = jA ≫ c' ∧ ι₁ ≫ θc = c ≫ jC ∧ IsInvertibleTransformation θc) ∧
    (ι₀ ≫ θd = jC ≫ d' ∧ ι₁ ≫ θd = d ≫ jD ∧ IsInvertibleTransformation θd) ∧
    (ι₀ ≫ β = a ≫ b ∧ ι₁ ≫ β = c ≫ d) ∧
    (ι₀ ≫ α = a' ≫ b' ∧ ι₁ ≫ α = c' ≫ d') ∧
    ∃ σ σ' τ τ' : A ⊗ Δ[2] ⟶ D',
      (A ◁ stdSimplex.δ 2) ≫ σ = θa ≫ b' ∧
        (A ◁ stdSimplex.δ 0) ≫ σ = (a ▷ Δ[1]) ≫ θb ∧
        (A ◁ stdSimplex.δ 2) ≫ σ' = (A ◁ stdSimplex.δ 1) ≫ σ ∧
        (A ◁ stdSimplex.δ 0) ≫ σ' = β ≫ jD ∧
        (A ◁ stdSimplex.δ 2) ≫ τ = (jA ▷ Δ[1]) ≫ α ∧
        (A ◁ stdSimplex.δ 0) ≫ τ = θc ≫ d' ∧
        (A ◁ stdSimplex.δ 2) ≫ τ' = (A ◁ stdSimplex.δ 1) ≫ τ ∧
        (A ◁ stdSimplex.δ 0) ≫ τ' = (c ▷ Δ[1]) ≫ θd ∧
        (A ◁ stdSimplex.δ 1) ≫ σ' = (A ◁ stdSimplex.δ 1) ≫ τ'

end InfinityCat
