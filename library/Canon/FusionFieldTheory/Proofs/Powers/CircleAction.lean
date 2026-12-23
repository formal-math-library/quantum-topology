/-
Monodromies of a family over loops which multiply as a group.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.Proofs.Powers.CircleLoop

/-!
# Monodromies along loops of parameters

Loops at one parameter whose classes multiply are maps out of the circle, and along them a family
of objects of a Segal space has monodromies at that parameter which multiply alike.

## Main results

* `FusionFieldTheory.exists_monodromy_action`: the circles and their monodromies.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

variable {W : SimplicialObject SSet.{0}} (hW : IsSegalSpace W) {S : SSet.{0}}

/-- **Monodromies multiply.** Loops of parameters with composite classes come from maps out of the
circle, and the monodromies of a family along them compose as the loops. -/
theorem exists_monodromy_action {G : Type*} [Mul G] (l : G → (Δ[1] ⟶ S)) {s : S _⦋0⦌}
    (hl : ∀ g i, intervalVertex i ≫ l g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (l g)) (pathArrow (l h)) (pathArrow (l (g * h))))
    (m : S ⟶ W _⦋0⦌) :
    ∃ (c : G → (circle ⟶ S))
      (a : G → ((⟨m.app (op ⦋0⦌) s⟩ : HoPoint hW) ⟶ ⟨m.app (op ⦋0⦌) s⟩)),
      (∀ g, circleProj ≫ c g = l g) ∧ (∀ g, (c g).app (op ⦋0⦌) circleBase = s) ∧
      (∀ g, HoPoint.arrow (a g) = (pathArrow (circleProj ≫ c g ≫ m)).map (constMap W)) ∧
      ∀ g h, a g ≫ a h = a (g * h) := by
  choose c hc hc₀ using fun g ↦ exists_circle_desc (l g) (hl g)
  have hend : ∀ g i, pathEnd (l g ≫ m) i = m.app (op ⦋0⦌) s := fun g i ↦
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m) (hl g i)).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
  choose a ha using fun g ↦ HoPoint.exists_arrow_eq (hZ := hW)
    ((pathArrow (l g ≫ m)).map (constMap W))
    (p := ⟨m.app (op ⦋0⦌) s⟩) (q := ⟨m.app (op ⦋0⦌) s⟩)
    ((constMap_app_zero_apply _ _).trans (hend g 0))
    ((constMap_app_zero_apply _ _).trans (hend g 1))
  refine ⟨c, a, hc, hc₀, fun g ↦ by rw [ha, ← hc g, Category.assoc], fun g h ↦ ?_⟩
  refine (HoPoint.isComposite_arrow_iff _ _ _).1 ?_
  rw [ha, ha, ha, ← pathArrow_map, ← pathArrow_map, ← pathArrow_map]
  exact ((hmul g h).map _).map _

end FusionFieldTheory
