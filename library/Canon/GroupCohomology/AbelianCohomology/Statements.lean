import Canon.Algebra.QuadraticForm.MulQuadraticForms
import Canon.GroupCohomology.AbelianCohomology
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The theorem of Eilenberg and Mac Lane on abelian cohomology

For an abelian group and the units of an algebraically closed field, the third abelian cohomology
group is the group of quadratic forms.
-/

universe w x

namespace groupCohomology

/-- Eilenberg–Mac Lane: for an abelian group `A` and an algebraically closed field `k`, the map
sending the class of an abelian 3-cocycle `(ω, c)` to the function `a ↦ c a a` is an isomorphism
from `H³_ab(A, kˣ)` onto the group of quadratic forms on `A` with values in `kˣ`.

Catalogue: qt-thm-w-eilenbergmac-lane-isomorphism-third-abelian-coho
First proved or stated (we believe): Eilenberg, Mac Lane (1950–1954), Cohomology theory of abelian groups and homotopy theory; On the groups H(Π,n), II. -/
theorem exists_mulAbelianCohomology₃_mulEquiv_quadraticForms (k : Type w) [Field k]
    [IsAlgClosed k] (A : Type x) [CommGroup A] :
    ∃ e : mulAbelianCohomology₃ A kˣ ≃* mulQuadraticForms A kˣ,
      ∀ (ζ : mulAbelianCocycles₃ A kˣ) (a : A),
        (e (QuotientGroup.mk ζ)).1 a = ζ.1.2 a a := sorry

end groupCohomology
