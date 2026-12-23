/-
Evaluation of the first power of a symmetric monoidal infinity-category at the identity.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerAtOne
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# Evaluation of the first power at the identity

The members of the powers of a symmetric monoidal infinity-category are indexed by the maps of
pointed finite sets out of `⟨m⟩`.  Evaluation of the first power at the identity of `⟨1⟩` is a
trivial fibration onto the infinity-category with `n` tensor products that comes from the symmetric
monoidal one.

## Main results

* `ComparisonTheorems.TCPresentation.exists_evaluation_deltaPower_one`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ}

/-- The vertex, in the nerve of the pointed finite sets under `⟨m⟩`, of a map from `⟨m⟩`. -/
def gammaVertex {m : SegalGamma} {b : FinPtd.{u}} (f : FinPtd.ofGamma.{u}.obj m ⟶ b) :
    (gammaUnder.{u}.obj (op m)) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk f)

/-- Restriction along a map of `Γ` sends the identity to the map. -/
theorem const_gammaVertex_comp {m m' : SegalGamma} (f : m ⟶ m') (K : SSet.{u}) :
    SSet.const (gammaVertex (𝟙 (FinPtd.ofGamma.{u}.obj m'))) ≫ gammaUnder.{u}.map f.op =
      (SSet.const (gammaVertex (FinPtd.ofGamma.{u}.map f)) : K ⟶ gammaUnder.{u}.obj (op m)) := by
  rw [SSet.const_comp]
  refine congrArg SSet.const (ComposableArrows.ext₀ ?_)
  exact congrArg Under.mk (Category.comp_id _)

/-- Evaluation of the first power at the identity of `⟨1⟩`. -/
theorem exists_evaluation_deltaPower_one (hq : IsCoCartesianFibration q) {C : SSet.{u}} {t : C ⟶ V}
    {p : C ⟶ NDelta.{u} n} (sq : IsPullback t p q (NDelta.cut.{u} n)) :
    ∃ e : (deltaPower q n (1 : ℕ) : SSet.{u}) ⟶ C, e ≫ p = deltaPower.proj q n (1 : ℕ) ∧
      e ≫ t = lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
        MonoidalClosed.uncurry ((deltaPower q n (1 : ℕ)).ι ≫ fst _ _) ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp e :=
  hq.exists_evaluation_trivialFibration (P := Under (FinPtd.ofGamma.{u}.obj (1 : ℕ)))
    (g := gammaBase.{u} n (1 : ℕ)) Under.mkIdInitial (lift_const_comp_gammaBase.{u} n ▸ sq)

end ComparisonTheorems.TCPresentation
