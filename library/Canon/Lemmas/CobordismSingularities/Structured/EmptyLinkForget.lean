import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift
import Canon.Lemmas.CobordismSingularities.Structured.SimpleSmoothing

/-!
# Forgetting the smoothings over empty links

Over empty links every family of frames has exactly one smoothing, so that forgetting it is an
isomorphism, in every dimension; then so is restriction of equivariant maps along it.

## Main results

* `HigherCat.equivariantHom.isIso_precomp_equivariantVertex`: restriction along an equivariant
  isomorphism is an isomorphism.
* `CobordismSingularities.SimpleData.isIso_forgetSmoothing_emptyDatum`: forgetting the smoothings
  over empty links is an isomorphism.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

/-- Restriction of equivariant maps along an equivariant isomorphism of their sources is an
isomorphism. -/
theorem equivariantHom.isIso_precomp_equivariantVertex {G P P' Y : SSet.{u}} [GrpObj G]
    [ModObj G P] [ModObj G P'] [ModObj G Y] (v : P' ⟶ P) [IsModHom G v] [IsIso v] :
    IsIso (equivariantHom.precomp (Y := Y) (CobordismLow.equivariantVertex (G := G) v)) := by
  have : IsModHom G (asIso v).hom := ‹IsModHom G v›
  have : IsModHom G (inv v) := inferInstanceAs (IsModHom G (asIso v).inv)
  refine ⟨equivariantHom.precomp (CobordismLow.equivariantVertex (G := G) (inv v)), ?_, ?_⟩
  · ext n y
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (y.1.app c b)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id v) c) p)
  · ext n y
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (y.1.app c b)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id v) c) p)

end HigherCat

namespace CobordismSingularities.SimpleData

/-- Over empty links forgetting the smoothings is an isomorphism onto the simplices of the space
of frames, in every dimension: each family of frames has exactly one smoothing, the empty one. -/
theorem isIso_forgetSmoothing_emptyDatum (n : ℕ) : IsIso (emptyDatum n).forgetSmoothing := by
  have : ∀ c, IsIso ((emptyDatum n).forgetSmoothing.app c) := fun c => by
    refine (isIso_iff_bijective _).2 ⟨fun p q h => ?_, fun a => ?_⟩
    · exact Subtype.ext (Prod.ext h (((isSmoothing_emptyDatum_iff n _ _ _).1 p.2).trans
        ((isSmoothing_emptyDatum_iff n _ _ _).1 q.2).symm))
    · exact ⟨⟨(a, fun _ => ∅), (isSmoothing_emptyDatum_iff n _ _ _).2 rfl⟩, rfl⟩
  exact NatIso.isIso_of_isIso_app _

end CobordismSingularities.SimpleData
