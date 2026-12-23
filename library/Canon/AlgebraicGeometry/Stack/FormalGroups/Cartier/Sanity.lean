import Canon.AlgebraicGeometry.Stack.FormalGroups.Cartier
import Mathlib.CategoryTheory.Comma.Over.Pullback

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.CartierSanity

/-- If the fpqc sheaf `X` over `Spec R` is represented by `Y → Spec R`, then its base change along
`f : R → S` is represented by the fibre product `Y ×_{Spec R} Spec S → Spec S`. -/
theorem fpqcBaseChange_representable {R S : CommRingCat.{u}} (f : R ⟶ S)
    (X : Sheaf (Scheme.fpqcTopology.over (Spec R)) (Type u)) (Y : Over (Spec R))
    (e : X.obj ≅ yoneda.obj Y) :
    Nonempty (((fpqcBaseChange f).obj X).obj ≅
      yoneda.obj ((Over.pullback (Spec.map f)).obj Y)) :=
  ⟨Functor.isoWhiskerLeft (Over.map (Spec.map f)).op e ≪≫
    ((Over.mapPullbackAdj (Spec.map f)).compYonedaIso.app Y).symm⟩

/-- Base change along the identity of `R` gives back the sheaf: `X ⊗_R R ≅ X`. -/
theorem fpqcBaseChange_self (R : Type u) [CommRing R]
    (X : Sheaf (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) (Type u)) :
    Nonempty (X ⊗ᶠ[R] R ≅ X) :=
  ⟨(Scheme.fpqcTopology.overMapPullbackCongr (Type u)
      (by rw [Algebra.algebraMap_self]; exact Spec.map_id _)).app X ≪≫
    (Scheme.fpqcTopology.overMapPullbackId (Type u) _).app X⟩

/-- Base change is transitive: base change along `f : R → S` followed by base change along
`g : S → S'` is base change along `g ∘ f`, naturally in the sheaf. -/
theorem fpqcBaseChange_comp {R S S' : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ S') :
    Nonempty (fpqcBaseChange f ⋙ fpqcBaseChange g ≅ fpqcBaseChange (f ≫ g)) :=
  ⟨Scheme.fpqcTopology.overMapPullbackComp (Type u) (Spec.map g) (Spec.map f) ≪≫
    Scheme.fpqcTopology.overMapPullbackCongr (Type u) (Spec.map_comp f g).symm⟩

end AlgebraicGeometry.CartierSanity
