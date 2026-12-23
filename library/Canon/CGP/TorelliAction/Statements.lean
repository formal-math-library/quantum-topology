/-
Johnson's generators of the Torelli group act with infinite order in the graded theory of
Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.CGP.IrrationalClass
import Canon.CGP.MappingClassAction
import Canon.Surface.Basic
import Canon.Surface.DehnTwist
import Canon.Surface.Torelli

/-!
# The action of Johnson's generators of the Torelli group

The statement that, for a decorated surface of genus at least three whose cohomology class is
irrational, the mapping classes `T_a T_b⁻¹` of the bounding pairs of genus one, which generate
the Torelli group, act with infinite order on the graded vector space `𝕍(Σ)`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory

namespace CGP

/-- **Johnson's generators of the Torelli group act with infinite order** (Blanchet, Costantino,
Geer, Patureau-Mirand, Theorem 1.2).  Let `r ≥ 3` be a level not divisible by `4`, and let `S`
be a decorated surface at level `r` whose surface is connected of genus `g ≥ 3`, whose marked
points have non-zero colours, and whose class is irrational: its value on every non-zero class
of the first integral homology of the complement of the marked points lies outside `ℚ / 2ℤ`.
Let the curves `a` and `b` form a bounding pair of genus one in the complement of the marked
points, and let `φ_a` and `φ_b` be Dehn twists about them.  Then:

* the mapping class `φ_a φ_b⁻¹` lies in the Torelli group;
* it operates on the graded vector space `𝕍(S)`: for every `n ≥ 1` some diffeomorphism of the
  class `(φ_a φ_b⁻¹)ⁿ` has an operator on `𝕍(S)`;
* it operates with infinite order: for no `n ≥ 1` is the operator of a diffeomorphism of the
  class `(φ_a φ_b⁻¹)ⁿ` the multiplication by a non-zero scalar.

The marked points may lie in the subsurface of genus one that the two curves bound, or outside it.

Catalogue: qt-thm-infinite-order-of-johnson-generators-of-the-torelli-group-on
Convention: the colours of the marked points are asked to be non-zero modules, as the source's degree of a colour presupposes: the zero module is homogeneous of every degree, and the vector spaces of a surface with a point coloured by it are zero, where every map is the identity.
First proved or stated (we believe): Blanchet, Costantino, Geer, Patureau-Mirand (2016), Non-semi-simple TQFTs, Reidemeister torsion and Kashaev's invariants. -/
theorem johnson_generator_infinite_order {r : ℕ} [NeZero r] (hr : 3 ≤ r) (h4 : ¬ 4 ∣ r) {g : ℕ}
    (hg : 3 ≤ g) (S : DecoratedSurface r) (hS : Surface.IsOfType S.surface.carrier g 0 0)
    (hcol : ∀ p ∈ S.marks, Nontrivial p.colour.obj.V) (hω : S.IsIrrational)
    (a b : Set S.surface.carrier)
    (hab : Surface.IsGenusOneBoundingPair (MarkedPoint.pt '' S.marks) a b)
    (φa φb : Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks))
    (ha : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) a φa)
    (hb : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) b φb) :
    φa * φb⁻¹ ∈ Surface.torelli S.surface.orientation (MarkedPoint.pt '' S.marks) ∧
      ∀ n : ℕ, 1 ≤ n →
        (∃ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
          (hf : f.toHomeomorph ∈
            Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)),
          QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ = (φa * φb⁻¹) ^ n ∧
            ∃ L, IsDiffeomorphismOperator S f L) ∧
        ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
          (hf : f.toHomeomorph ∈
            Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)),
          QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ = (φa * φb⁻¹) ^ n →
            ∀ L : GradedStateSpace S ⟶ GradedStateSpace S, IsDiffeomorphismOperator S f L →
              ∀ c : ℂ, c ≠ 0 →
                ¬ ∀ (m : ℤ) (x : StateSpace r (S.sum (sphere r (-m)))), (L m).hom x = c • x :=
  sorry

end CGP
