import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarTransfer

/-!
# Scalars of a triangle

A triangle has scalars when, up to its component, its short sides are two 1-morphisms of which
scalars act surjectively on the first and detect the identity on the second.  Two bendings, one
full and one faithful, give such scalars.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.HasScalars`, with `hasScalars_of_bend`.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- The triangle is in the component of a composite of two 1-morphisms of which scalars act
surjectively on the first and detect the identity on the second. -/
def HasScalars (T : levelPoint Y 2) : Prop :=
  ∃ (a b c : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b) (g : b ⟶ c) (M : Type)
    (r : M → (𝟙 b ⟶ 𝟙 b)), SSet.π₀.mk T = SSet.π₀.mk (mapPoint (pinnedι Y) (filler f g)) ∧
      (Function.Surjective fun m => Bicategory.idEndActRight (r m) (𝟙 f)) ∧
      ∀ m, Bicategory.idEndAct (r m) (𝟙 g) = 𝟙 g → r m = 𝟙 _

/-- A full bending on the left and a faithful one on the right give scalars. -/
theorem hasScalars_of_bend {B : Type u} [Bicategory.{0, v} B]
    (T : Pseudofunctor B (MarkedBicat (isMarked_pinned hrows hcols))) {x : B}
    {a c : MarkedBicat (isMarked_pinned hrows hcols)} (f : a ⟶ T.obj x) (g : T.obj x ⟶ c)
    [(Bicategory.bend T f).Full] [(Bicategory.bendOut T g).Faithful] {t : levelPoint Y 2}
    (ht : SSet.π₀.mk t = SSet.π₀.mk (mapPoint (pinnedι Y) (filler f g))) :
    HasScalars hrows hcols t :=
  let ⟨M, r, h₁, h₂⟩ := Bicategory.exists_scalars_of_bend T f g
  ⟨a, T.obj x, c, f, g, M, r, ht, h₁, h₂⟩

end CobordismLow.DimensionTwo.DualPart
