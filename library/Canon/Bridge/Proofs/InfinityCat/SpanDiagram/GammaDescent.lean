import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.StrictDescent
import Canon.Lemmas.InfinityCat.GammaDiagonalTransformation

/-!
# Descended maps out of the diagonal of a `Γ`-object

A map out of the simplices of the diagonal mapping simplex of a `Γ`-object, strictly over the
first vertices, that inverts the operators fixing first vertices descends to the diagonal over
pointed finite sets.  The descended map gives a natural transformation into the `Γ`-object of the
target as soon as the given map is coCartesian on the arrows to the targets of pushes and
invertible on those to the targets of paths.

## Main results

* `InfinityCat.SpanDescent.exists_gammaDescent`: the descended map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open HigherCat (SegalGamma NUpleSimplicialSpace)
open CobordismGeneral.FirstVertex

noncomputable section

namespace InfinityCat.SpanDescent

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The given map is coCartesian on the arrows from pushes to their targets. -/
def SendsPushTargetsToCoCartesian (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (q : C ⟶ NFin.{u}) (Ψ : nerve (gammaDiagonal F).Elements ⟶ C) : Prop :=
  ∀ (c : ComposableArrows FinPtd.{u} 1) (z : ((gammaDiagonalDiagram F).obj (c.obj 0)) _⦋0⦌),
    IsCoCartesianEdge q (Ψ.app _ (ComposableArrows.mk₁ (toTarget (K := gammaDiagonal F)
      (Edge.mk' (show (gammaDiagonal F) _⦋1⦌ from
        ⟨c, ((gammaDiagonalDiagram F).obj (c.obj 0)).σ 0 z⟩)))))

/-- The given map is invertible on the arrows from paths to their targets. -/
def SendsPathTargetsToInvertible (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (Ψ : nerve (gammaDiagonal F).Elements ⟶ C) : Prop :=
  ∀ (a : NFin.{u} _⦋0⦌)
    (y : ((F.obj (FinPtd.toGamma.obj (a.obj 0))).obj (op fun _ => ⦋0⦌)) _⦋1⦌),
    C.IsInvertibleEdge (Ψ.app _ (ComposableArrows.mk₁ (toTarget (K := gammaDiagonal F)
      (Edge.mk' (show (gammaDiagonal F) _⦋1⦌ from
        ⟨NFin.σ 0 a, (diagonalVertical _).app (op ⦋1⦌) y⟩)))))

/-- **Descent to the diagonal of a `Γ`-object.** -/
theorem exists_gammaDescent (hq : IsIsofibration q)
    (Ψ : nerve (gammaDiagonal F).Elements ⟶ C)
    (hπ : Ψ ≫ q = firstVertex _ ≫ gammaDiagonal.base F)
    (hfix : ∀ e, FixesFirst _ e → C.IsInvertibleEdge (Ψ.app _ e))
    (hpush : SendsPushTargetsToCoCartesian F q Ψ) (hpath : SendsPathTargetsToInvertible F Ψ) :
    ∃ (H : gammaDiagonal F ⟶ C) (η : nerve (gammaDiagonal F).Elements ⊗ Δ[1] ⟶ C),
      ι₀ ≫ η = firstVertex _ ≫ H ∧ ι₁ ≫ η = Ψ ∧ H ≫ q = gammaDiagonal.base F ∧
        η ≫ q = fst _ _ ≫ firstVertex _ ≫ gammaDiagonal.base F ∧
        IsInvertibleTransformation η ∧ gammaDiagonal.SendsPushesToCoCartesian F q H ∧
        gammaDiagonal.SendsPathsToInvertible F H := by
  have : Quasicategory C := hq.1
  have : Quasicategory NFin.{u} := hq.2.1
  obtain ⟨H, η, η₀, η₁, hH, hηq, hη⟩ := exists_strict_descent hq Ψ hfix hπ
  exact ⟨H, η, η₀, η₁, hH, hηq, hη,
    fun c z => isCoCartesianEdge_descended hq.2.2.1 η₀ η₁ hη (Edge.mk' _) (hpush c z),
    fun a y => isInvertibleEdge_descended η₀ η₁ hη (Edge.mk' _) (hpath a y)⟩

end InfinityCat.SpanDescent
