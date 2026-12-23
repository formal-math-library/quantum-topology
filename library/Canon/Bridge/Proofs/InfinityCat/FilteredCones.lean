import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Lift
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.ConeExact
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Filtered quasicategories have cones on their finite simplicial subsets

The inclusion of a finite simplicial subset of a filtered quasicategory has a cocone in the sense
of cocone spaces, and this cocone is homotopic to one on the join with a point
(Lurie, *Higher topos theory*, Proposition 4.2.1.2): every simplex of the subset is the last face
of a simplex one dimension higher, compatibly with the other faces.

## Main results

* `InfinityCat.FilteredHomology.hasFiniteCones_of_isCardinalFiltered`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.FilteredHomology

open Canon.RelativeJoin

/-- The last coface is the inclusion of the left part of a join with a point. -/
theorem leftIncl_zero (n : ℕ) :
    leftIncl 0 ⦋n⦌ = SimplexCategory.δ (Fin.last (n + 1)) :=
  Canon.RelativeJoin.hom_ext fun i ↦
    ((Fin.succAbove_last_apply i).trans (Fin.ext rfl)).symm

/-- A coface other than the last is the join of a coface with a point. -/
theorem joinMap_δ_zero (n : ℕ) (i : Fin (n + 2)) :
    joinMap 0 (SimplexCategory.δ i) = SimplexCategory.δ i.castSucc := by
  refine Canon.RelativeJoin.hom_ext fun k ↦ ?_
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := n) (n := 0) k
  · refine (joinFun_left _ j).trans (Fin.ext ?_)
    show (i.succAbove j).val = (i.castSucc.succAbove j.castSucc).val
    rw [Fin.castSucc_succAbove_castSucc]
    rfl
  · refine (joinFun_right _ j).trans (Fin.ext ?_)
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    show n + 1 + 1 + 0 = (i.castSucc.succAbove (Fin.last (n + 1))).val
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
    rfl

/-- Every finite simplicial subset of a filtered quasicategory is the base of a cone. -/
theorem hasFiniteCones_of_isCardinalFiltered {K : SSet.{u}}
    (hK : IsCardinalFiltered.{w} Cardinal.aleph0 K) : HasFiniteCones K := by
  intro L hL
  have : Quasicategory K := hK.1
  have : _root_.Finite (Σ m : ℕ, (L : SSet.{u}).nonDegenerate m) :=
    Finite.of_surjective (fun t : (L : SSet.{u}).N => ⟨t.dim, t.simplex, t.nonDegenerate⟩)
      fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  obtain ⟨e⟩ := hK.2 L L.ι ((Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite _)).trans_le
    (Cardinal.aleph0_le_lift.2 le_rfl))
  have hempty : ∀ (a : SimplexCategoryᵒᵖ), IsEmpty ((∂Δ[0] : SSet.{u}).obj a) := fun a =>
    ⟨fun z => z.2 fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  let s : (∂Δ[0] : SSet.{u}) ⟶ slimSlice L.ι :=
    { app := fun a => ↾fun z => ((hempty a).false z).elim
      naturality := fun a _ _ => ConcreteCategory.hom_ext _ _ fun z => ((hempty a).false z).elim }
  obtain ⟨x, -, -, -⟩ := slimSlice.exists_lift s (coconeSpaceCylinder (yonedaEquiv.symm e))
    (yonedaEquiv.symm e ≫ Limits.pullback.snd _ _) (ι₀_coconeSpaceCylinder _)
    (ι₁_coconeSpaceCylinder _)
    (SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun z => ((hempty a).false z).elim)
  refine ⟨fun n z => (slimSlice.family x).app (op ⦋n⦌) z, fun n z => ?_, fun n i z => ?_⟩
  · refine Eq.trans ?_ (slimSlice.family_left x (op ⦋n⦌) z)
    exact congrArg (fun f => K.map f.op ((slimSlice.family x).app (op ⦋n⦌) z))
      (leftIncl_zero n).symm
  · refine Eq.trans ?_ (NatTrans.naturality_apply (slimSlice.family x)
      (SimplexCategory.δ i).op z).symm
    exact congrArg (fun f => K.map f.op ((slimSlice.family x).app (op ⦋n + 1⦌) z))
      (joinMap_δ_zero n i).symm

end InfinityCat.FilteredHomology
