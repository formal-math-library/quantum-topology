/-
The commutator subgroup, the derived series and solvability of affine algebraic groups.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic

/-!
# The derived series of an affine algebraic group

An affine group scheme over a field `K` is a group functor on `K`-algebras whose functor of
points is corepresentable, and a closed subgroup of it is a morphism `D ⟶ H` that is a closed
embedding.

## Main definitions

* `AlgebraicGeometry.AffineGroupScheme.IsCommutatorSubgroup`: the closed subgroup `D ⟶ H` is
  the commutator subgroup `[H, H]`, the smallest closed subgroup of `H` that contains the
  commutators of the points of `H`.
* `AlgebraicGeometry.AffineGroupScheme.IsDerivedSeries`: the subgroups `G_n ⟶ G` form the
  derived series of the smooth group `G`, with `G_0 = G` and `G_{n+1} = [G_n, G_n]`.
* `AlgebraicGeometry.AffineGroupScheme.IsSolvable`: `G` is smooth and a term of its derived
  series is trivial.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K]

/-- The morphism `ι : D ⟶ H` of affine group schemes over the field `K` is the commutator
subgroup `[H, H]` of `H`. It is a closed embedding; the commutator `g h g⁻¹ h⁻¹` of any two
points `g, h` of `H` over any `K`-algebra `R` is the image of a point of `D` over `R`, so that
`D` contains the scheme-theoretic image of the commutator morphism `H × H → H`; and the image
of `D(R)` lies in the image of `D'(R)` for every closed embedding `D' ⟶ H` with the same
property and every `R`, so that `D` is the intersection of these closed subgroups. -/
def IsCommutatorSubgroup {D H : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(D ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable]
    (ι : D ⟶ H) : Prop :=
  IsClosedEmbedding ι ∧
    (∀ (R : CommAlgCat.{u} K) (g h : H.obj R), g * h * g⁻¹ * h⁻¹ ∈ (ι.app R).hom.range) ∧
    ∀ (D' : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(D' ⋙ forget GrpCat).IsCorepresentable]
      (ι' : D' ⟶ H), IsClosedEmbedding ι' →
      (∀ (R : CommAlgCat.{u} K) (g h : H.obj R), g * h * g⁻¹ * h⁻¹ ∈ (ι'.app R).hom.range) →
      ∀ R : CommAlgCat.{u} K, (ι.app R).hom.range ≤ (ι'.app R).hom.range

/-- The morphisms `i n : H n ⟶ G` of affine group schemes over the field `K` form the derived
series `G = G_0 ▷ G_1 ▷ G_2 ▷ ⋯` of the smooth affine algebraic group `G`: the group `G` is
smooth (`IsSmooth`: an algebraic group whose coordinate ring is geometrically reduced), the
morphism `i 0` is an isomorphism, and for every `n` there is a morphism `j : H (n + 1) ⟶ H n`
with `j ≫ i n = i (n + 1)` that is the commutator subgroup `[H n, H n]` of `H n`
(`IsCommutatorSubgroup`).

See more: Conrad, Reductive group schemes, §5.3 (derived group)
Original citation: Poonen (2017), Rational points on varieties, p.147.
See more: Druţu, Kapovich, Geometric Group Theory; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, 1.4.3; Sharifi, Abstract Algebra
Original citation: Poonen (2017), Rational points on varieties, p.146.
See more: Conrad, Reductive group schemes, §5.3 (derived group)
Convention: the terms are affine group schemes `H n` with morphisms to `G`, not subfunctors of `G`; no sequence is a derived series of a group that is not smooth. -/
def IsDerivedSeries {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    {H : ℕ → CommAlgCat.{u} K ⥤ GrpCat.{u}} [∀ n, (H n ⋙ forget GrpCat).IsCorepresentable]
    (i : ∀ n, H n ⟶ G) : Prop :=
  IsSmooth G ∧ IsIso (i 0) ∧
    ∀ n, ∃ j : H (n + 1) ⟶ H n, IsCommutatorSubgroup j ∧ j ≫ i n = i (n + 1)

/-- The affine group scheme `G` over the field `K` is solvable: it is smooth (`IsSmooth`: an
algebraic group whose coordinate ring is geometrically reduced), and it has a derived series
`i n : H n ⟶ G` (`IsDerivedSeries`) with a trivial term, that is, for some `n` the image of
`H n` in the group of points of `G` over every `K`-algebra is the trivial subgroup.

Original citation: Poonen (2017), Rational points on varieties, p.146.
See more: Conrad, Reductive group schemes, §5.3 (derived group)
See more: Druţu, Kapovich, Geometric Group Theory; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, 1.4.3; Sharifi, Abstract Algebra
Original citation: Poonen (2017), Rational points on varieties, p.147.
See more: Druţu, Kapovich, Geometric Group Theory; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, 1.4.3; Sharifi, Abstract Algebra
Convention: a group that is not smooth is not solvable in this sense; solvability is defined here for smooth groups only. -/
def IsSolvable (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    Prop :=
  IsSmooth G ∧ ∃ (H : ℕ → CommAlgCat.{u} K ⥤ GrpCat.{u})
    (_ : ∀ n, (H n ⋙ forget GrpCat).IsCorepresentable) (i : ∀ n, H n ⟶ G),
    IsDerivedSeries i ∧ ∃ n, ∀ R, ((i n).app R).hom.range = ⊥

end AlgebraicGeometry.AffineGroupScheme
