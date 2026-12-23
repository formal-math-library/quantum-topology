/-
The cospan of the unipotent radical on two charts, twisted by a point of the torus.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Radical
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Subgroup

/-!
# The cospan of the unipotent radical on two charts

For algebra maps `a₀ : R₀ → R`, `a₁ : R₁ → R` and a point `t` of the torus over `R` the cospan
`N(R₀ ⊗ A) → N(R ⊗ A) ← N(R₁ ⊗ A)`, the right leg followed by conjugation by `t`.

## Main definitions

* `BunUnipotent.pointsFunctor`: the points of an affine group as a group functor.
* `HopfAlgebra.BorelTorus.radicalCospan`: the cospan.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

open HopfAlgebra

/-- The points of an affine group, as a group functor. -/
def pointsFunctor (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] : GroupFunctor k where
  obj A := GrpCat.of (Points k H A)
  map f := GrpCat.ofHom (pointsMap k H f.hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

end BunUnipotent

namespace HopfAlgebra.BorelTorus

open BunUnipotent PositiveGradedBialgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  [P.radical.IsHopfIdeal k]

/-- A point of the torus over a chart, over the base change of the chart. -/
def chartCharacter {R : CommAlgCat.{u} k} (t : Multiplicative X →* R) (A : CommAlgCat.{u} k) :
    Multiplicative X →* (chartFunctor R).obj A :=
  (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A).toRingHom.toMonoidHom.comp t

/-- Conjugation by a point of the torus over a chart. -/
def radicalTwist {R : CommAlgCat.{u} k} (t : Multiplicative X →* R) :
    chartFunctor R ⋙ pointsFunctor k (H ⧸ P.radical) ⟶
      chartFunctor R ⋙ pointsFunctor k (H ⧸ P.radical) where
  app A := GrpCat.ofHom (MonoidHom.mk'
    ((CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter t A))
    ((CharacterAction.conjugation P.isNormalised_radical).act_mul (chartCharacter t A)))
  naturality A B f := by
    ext g
    refine Eq.trans ?_ ((CharacterAction.conjugation P.isNormalised_radical).map_act
      ((chartFunctor R).map f).hom (chartCharacter t A) g).symm
    refine congrArg (fun s => (CharacterAction.conjugation P.isNormalised_radical).act s _) ?_
    refine MonoidHom.ext fun x => ?_
    simp [chartCharacter, chartFunctor]

/-- The cospan of the unipotent radical on two charts, twisted by `t`. -/
def radicalCospan {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R)
    (t : Multiplicative X →* R) : Cospan k :=
  chartCospan (pointsFunctor k (H ⧸ P.radical)) a₀ a₁ (P.radicalTwist t)

end HopfAlgebra.BorelTorus
