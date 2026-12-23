import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# Restriction of sections followed by evaluation

## Main results

* `InfinityCat.coCartesianSectionsRestrictTo_comp_eval`: it is evaluation at the image.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat

variable {X B T K K' : SSet.{u}}

/-- Restriction to a named family followed by evaluation is evaluation at the image. -/
theorem coCartesianSectionsRestrictTo_comp_eval (q : X ⟶ B) {g : K ⊗ T ⟶ B} {g₁ : K' ⊗ T ⟶ B}
    (a : K' ⟶ K) (h : a ▷ T ≫ g = g₁) (x : K' _⦋0⦌) :
    coCartesianSectionsRestrictTo q a h ≫ coCartesianSectionsEval q g₁ x =
      coCartesianSectionsEval q g (a.app _ x) := by
  subst h
  exact (congrArg (· ≫ _) ((congrArg (coCartesianSectionsRestrict q g a ≫ ·) (by rfl)).trans
    (Category.comp_id _))).trans (coCartesianSectionsRestrict_comp_eval q g a x)

end InfinityCat

end
