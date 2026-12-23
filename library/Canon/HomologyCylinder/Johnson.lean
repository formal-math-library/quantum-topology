/-
The Johnson filtration of the monoid of homology cylinders.
-/
import Canon.HomologyCylinder.Basic

/-!
# The Johnson filtration of homology cylinders

The embeddings `i₊`, `i₋` of a homology cylinder agree at the base point `*` of `Σ`, so both give
homomorphisms `π₁(Σ, *) → π₁(M, i₊(*))`, and the cylinder lies in the term `H[n]` of the
filtration when the two agree modulo `Γ_n`.

## Main definitions

* `HomologyCylinder.piPlus`, `HomologyCylinder.piMinus`: the maps of fundamental groups.
* `HomologyCylinder.InJohnsonTerm M n`: membership in `H[n]`.
-/

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The homomorphism `(i₊)_* : π₁(Σ, *) → π₁(M, i₊(*))`.

See more: garoufalidis-levine-tree-level-invariants p.7 -/
def piPlus :
    FundamentalGroup S.carrier S.basepoint →* FundamentalGroup M.carrier (M.plus S.basepoint) :=
  FundamentalGroup.map M.plus S.basepoint

/-- The homomorphism `(i₋)_* : π₁(Σ, *) → π₁(M, i₊(*))`, as `i₋(*) = i₊(*)`.

See more: garoufalidis-levine-tree-level-invariants p.7
Convention: the base point of M is the common image of the base point of Σ. -/
def piMinus :
    FundamentalGroup S.carrier S.basepoint →* FundamentalGroup M.carrier (M.plus S.basepoint) :=
  FundamentalGroup.mapOfEq M.minus (M.eq_on_boundary S.basepoint S.basepoint_mem).symm

/-- The homology cylinder `M` lies in the term `H[n]` of the **Johnson filtration**, the kernel of
`σ_n`: `(i₊)_*` and `(i₋)_*` induce the same map `π ⧸ Γ_n π → π₁(M) ⧸ Γ_n π₁(M)`, where
`Γ_1 π = π`.  As both induced maps are bijective, this says that the automorphism
`σ_n(M) = (i₋)_*⁻¹ ∘ (i₊)_*` of `π ⧸ Γ_n π` is the identity.  So `H[1]` is everything, and `H[2]`
consists of the cylinders acting as the identity on the first homology.

See more: garoufalidis-levine-tree-level-invariants p.8
See more: garoufalidis-levine-tree-level-invariants p.7
See more: habiro-claspers p.79
Convention: written without inverting a map; the indexing is the printed one, so Γ_n is Mathlib's index n - 1; it is meant for n ≥ 1 and at n = 0 is the whole set too; Johnson's k-th term, as used for mapping classes, is H[k + 1]. -/
def InJohnsonTerm (n : ℕ) : Prop :=
  QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ (n - 1)) =
      QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ (n - 1))

end HomologyCylinder
