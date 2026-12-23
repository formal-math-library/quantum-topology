/-
The normal form of a closed drawing restricted to the pieces in a part of space.
-/
import Canon.Bridge.Proofs.CGP.Graph.Recolour
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Lemmas.RibbonGraph.Restrict

/-!
# The normal form of a closed diagram restricted to some of its pieces

A normal form of a closed diagram serves the diagram of the pieces in a part of space: a leg lies
with its coupon, so it is a leg of the diagram at the same place.

## Main definitions

* `RibbonGraphB.Diagram.Realisation.restrict`: the normal form.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Diagram

variable [RightRigidCategory C] {A B : Boundary C} {D : Diagram A B} {K : Set (ℝ × ℝ × ℝ)}

namespace Realisation

/-- A leg of the restricted diagram is a leg of the diagram at the same place. -/
theorem exists_leg_restrict (hK : D.Separates K) (hfree : ∀ b, ¬ D.graph.IsFree b)
    (ℓ : (D.restrict hK hfree).graph.Leg) :
    ∃ ℓ' : D.graph.Leg,
      ℓ'.coupon = (D.graph.keptCoupon (D.couponsOutside K) ℓ.coupon).1 ∧ ℓ'.top = ℓ.top ∧
      portAt ℓ' = portAt ℓ ∧
      D.graph.legEnd ℓ' =
        D.graph.keptBase (D.ribbonsOutside K) ((D.restrict hK hfree).graph.legEnd ℓ) ∧
      D.legX ℓ' = (D.restrict hK hfree).legX ℓ := by
  obtain ⟨c, top, i⟩ := ℓ
  set c₀ := (D.graph.keptCoupon (D.couponsOutside K) c).1
  have hlen : (D.graph.legs c₀ top).length =
      (restrictLegs hK.mem_couponsOutside c top).length := by
    rw [← map_restrictLegs hK.mem_couponsOutside c top, List.length_map]
  have hi : (i : ℕ) < (D.graph.legs c₀ top).length := lt_of_lt_of_eq i.2 hlen.symm
  have hend : D.graph.legEnd ⟨c₀, top, ⟨i, hi⟩⟩ =
      D.graph.keptBase (D.ribbonsOutside K) ((D.restrict hK hfree).graph.legEnd ⟨c, top, i⟩) := by
    show (D.graph.legs c₀ top)[(i : ℕ)] =
      D.graph.keptBase (D.ribbonsOutside K)
        ((restrictLegs hK.mem_couponsOutside c top)[(i : ℕ)]'i.2)
    exact (List.getElem_of_eq (map_restrictLegs hK.mem_couponsOutside c top).symm hi).trans
      (List.getElem_map _)
  refine ⟨⟨c₀, top, ⟨i, hi⟩⟩, rfl, rfl, ?_, hend, ?_⟩
  · unfold portAt
    simp only
    rw [hlen]
    rfl
  · have h1 := D.strand_legEnd ⟨c₀, top, ⟨i, hi⟩⟩
    have h2 := (D.restrict hK hfree).strand_legEnd ⟨c, top, i⟩
    rw [hend] at h1
    have h3 := (D.plaque_injective c₀ c₀ _ _ (D.legBase_mem_unitSquare _)
      ((D.restrict hK hfree).legBase_mem_unitSquare _) (h1.symm.trans h2)).2
    exact congrArg Prod.fst h3

/-- A normal form serves the restricted diagram. -/
def restrict (R : D.Realisation) (hK : D.Separates K) (hfree : ∀ b, ¬ D.graph.IsFree b) :
    (D.restrict hK hfree).Realisation where
  g c := R.g (D.graph.keptCoupon (D.couponsOutside K) c)
  side i := R.side (D.graph.keptRibbon (D.ribbonsOutside K) i)
  isSquareShear :=
    { contDiff := fun _ => R.isSquareShear.contDiff _
      side := fun _ => R.isSquareShear.side _
      pos := fun _ => R.isSquareShear.pos _
      port := fun ℓ => by
        obtain ⟨ℓ', hc, -, hp, -, hx⟩ := exists_leg_restrict hK hfree ℓ
        rw [← hx, ← hp, ← R.isSquareShear.port ℓ', hc]
      slope := fun ℓ => by
        obtain ⟨ℓ', hc, -, hp, he, -⟩ := exists_leg_restrict hK hfree ℓ
        obtain ⟨a, ha⟩ := R.isSquareShear.slope ℓ'
        refine ⟨a, ?_⟩
        rw [he, hc, hp] at ha
        exact ha }
  side_contDiff _ := R.side_contDiff _
  side_periodic _ := R.side_periodic _
  side_pos _ := R.side_pos _
  side_leg ℓ := by
    obtain ⟨ℓ', hc, ht, hp, he, -⟩ := exists_leg_restrict hK hfree ℓ
    obtain ⟨a, ha, hs⟩ := R.side_leg ℓ'
    refine ⟨a, ha, ?_⟩
    rw [baseSide, legSign, he, hc, hp, ht] at hs
    exact hs

end Realisation

end Diagram

end RibbonGraphB

end
