/-
The universal pairing along a surface is a well-defined Hermitian form.
-/
import Canon.Bordism.UniversalPairing.Statements
import Canon.Lemmas.UniversalPairing.WellDefined

/-!
# The universal pairing is well defined and Hermitian

Unions along a surface exist for every pair of collars and depend only on the classes of the two
pieces; so the sesquilinear extension of the union exists, is unique, and is Hermitian.

## Main results

* `BordismB.universalPairing_wellDefined_proved`: the catalogued statement.
-/

noncomputable section

namespace BordismB

/-- The universal pairing along a closed oriented surface is a well-defined Hermitian form.

Route: the source takes the gluing for granted and cites no result; collars come from
`BordismB.SigmaManifold.exists_isCollar`, unions from the gluing of collared bordisms
(`BordismB.SigmaManifold.exists_isUnionAlong`), their independence of collars and representatives
from uniqueness of collars and of gluings (`BordismB.SigmaManifold.IsUnion.diffeomorphic_of_equiv`),
the symmetry from `BordismB.SigmaManifold.IsUnion.symm_reverse`. -/
theorem universalPairing_wellDefined_proved (S : ClosedOrientedManifold 2) :
    ((∀ A : SigmaManifold S, ∃ a, A.IsCollar a) ∧
      (∀ (A B : SigmaManifold S) (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
        (b : EuclideanHalfSpace 1 × S.carrier → B.carrier), A.IsCollar a → B.IsCollar b →
          ∃ (X : ClosedOrientedManifold 3) (i : A.carrier → X.carrier)
            (j : B.carrier → X.carrier), A.IsUnionAlong B a b X i j) ∧
      ∀ (A A' B B' : SigmaManifold S) (X X' : ClosedOrientedManifold 3),
        SigmaManifold.Class.mk A = SigmaManifold.Class.mk A' →
          SigmaManifold.Class.mk B = SigmaManifold.Class.mk B' →
            A.IsUnion B X → A'.IsUnion B' X' → DiffeoClass.mk X = DiffeoClass.mk X') ∧
    (∃! f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ),
      IsUniversalPairing S f) ∧
    ∀ f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ),
      IsUniversalPairing S f → ∀ x y, f y x = DiffeoClass.reverseConj 3 (f x y) :=
  ⟨⟨fun A => A.exists_isCollar,
      fun _ _ _ _ ha hb => SigmaManifold.exists_isUnionAlong ha hb,
      fun _ _ _ _ _ _ hA hB h h' => h.mk_eq_mk hA hB h'⟩,
    existsUnique_isUniversalPairing S, fun _ hf => hf.apply_swap⟩

end BordismB
