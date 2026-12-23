import Canon.AlgebraicGeometry.Group.Reductive.GeometricSplitting
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Corepresentable
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.NormTorus
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.SplitTorus

/-!
# The splitting of the torus of elements of norm one
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.Kottwitz.NormTorus

variable {F : Type} [Field F] (d : F) {Ω : Type} [Field Ω] [Algebra F Ω] {s : Ω}
  (hs : s * s = algebraMap F Ω d) (h : (2 : Ω) * s ≠ 0)

/-- The splitting of the torus over `Ω ∋ √d`. -/
def splitting : GeometricSplitting (group d) Ω Empty ℤ ℤ where
  isCorepresentable := isCorepresentable_of_universalPoint (universalPoint d)
  coord := AddMonoidAlgebra Ω ℤ
  split := splitTorus Ω
  points R _ _ _ _ := (torusEquiv d R hs h).trans (gmPoints Ω R).symm
  points_map R S _ _ _ _ _ _ _ _ φ g := (gmPoints Ω S).injective <| by
    refine ((gmPoints Ω S).apply_symm_apply _).trans ((torusEquiv_map d hs h φ g).trans ?_)
    exact (congrArg (Units.map (φ : R →* S))
      ((gmPoints Ω R).apply_symm_apply (torusEquiv d R hs h g))).symm

/-- The cocharacter `n` of the torus, in terms of the coordinate `x + y √d ↦ x + y s`. -/
theorem torusEquiv_cocharacterValue (n : ℤ) (z : Ωˣ) :
    torusEquiv d Ω hs h ((splitting d hs h).cocharacterValue n z) = z ^ n :=
  ((torusEquiv d Ω hs h).apply_symm_apply _).trans (gmPoints_torusPoint n z)

end ComplementaryLemmas.Kottwitz.NormTorus
