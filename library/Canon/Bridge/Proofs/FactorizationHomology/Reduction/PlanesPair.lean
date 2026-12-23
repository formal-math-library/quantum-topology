/-
Two planes without marks as the pair of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Picks
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSites
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedReading

/-!
# Two planes without marks

The family of two planes, seen without marks, is the pair of planes: the morphism between them
carries the projections to the morphisms to the members.

* `planesPairHom`, `planesPairHom_fst`, `planesPairHom_snd`, `planesPairHom_mul`.
-/

universe w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- The components of the morphism from two planes to the pair of planes. -/
def planesPairComponent : ∀ i : Fin 2,
    (unmarkedFamilies.obj (planes.{w + 1} 2)).fam.2 i ⟶
      (markedPair plane.{w + 1} plane).fam.2 i
  | 0 => 𝟙 plane
  | 1 => 𝟙 plane

/-- Two planes without marks as the pair of planes. -/
def planesPairHom : unmarkedFamilies.obj (planes.{w + 1} 2) ⟶ markedPair plane plane :=
  ⟨Fam.Hom.ofIndexed (X := (unmarkedFamilies.obj (planes.{w + 1} 2)).fam)
      (Y := (markedPair plane plane).fam) id planesPairComponent
      (fun _ => injective_markedForget_map _)
      fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst h.ne _ _,
    coversMarks_of_marks_eq_empty _ fun j => by fin_cases j <;> rfl⟩

theorem unmarkedFamilies_map_apply {m n : ℕ} (F : planes.{w + 1} m ⟶ planes n) (i : Fin m) :
    (unmarkedFamilies.map F).1.1 i =
      mapComponent (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        (U' := MarkedPointSurface.forget.{w + 1}) (hC := Surface.continuous_comp.{w + 1} false)
        unmarkedFunctor (F.1 i) :=
  rfl

/-- The projection to the first plane is the morphism to the first member of the pair. -/
theorem planesPairHom_fst :
    planesPairHom.{w} ≫ inertTo (markedPair plane plane) (0 : Fin 2) =
      unmarkedFamilies.map (planeProj (0 : Fin 2)) := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  refine Eq.trans ?_ (unmarkedFamilies_map_apply _ i).symm
  fin_cases i
  · refine (comp_member_self (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedPair plane plane) (i := (0 : Fin 2)) (j := (0 : Fin 2)) (𝟙 plane)).trans ?_
    refine Eq.trans ?_ (congrArg (mapComponent _) (pickComponent_apply
      (Function.injective_of_subsingleton fun _ : Fin 1 => (0 : Fin 2)) 0).symm)
    exact congrArg Sum.inr (congrArg (Sigma.mk _) (unmarkedFunctor.map_id _).symm)
  · refine (comp_member_ne (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedPair plane plane) (i := (1 : Fin 2)) (j := (0 : Fin 2)) (j' := (1 : Fin 2))
      (by decide) (𝟙 plane)).trans ?_
    exact (congrArg (mapComponent _) (pickComponent_eq_inl (σ := fun _ : Fin 1 => (0 : Fin 2))
      (i := (1 : Fin 2)) fun _ => by decide)).symm

/-- The projection to the second plane is the morphism to the second member of the pair. -/
theorem planesPairHom_snd :
    planesPairHom.{w} ≫ inertTo (markedPair plane plane) (1 : Fin 2) =
      unmarkedFamilies.map (planeProj (1 : Fin 2)) := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  refine Eq.trans ?_ (unmarkedFamilies_map_apply _ i).symm
  fin_cases i
  · refine (comp_member_ne (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedPair plane plane) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (j' := (0 : Fin 2))
      (by decide) (𝟙 plane)).trans ?_
    exact (congrArg (mapComponent _) (pickComponent_eq_inl (σ := fun _ : Fin 1 => (1 : Fin 2))
      (i := (0 : Fin 2)) fun _ => by decide)).symm
  · refine (comp_member_self (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedPair plane plane) (i := (1 : Fin 2)) (j := (1 : Fin 2)) (𝟙 plane)).trans ?_
    refine Eq.trans ?_ (congrArg (mapComponent _) (pickComponent_apply
      (Function.injective_of_subsingleton fun _ : Fin 1 => (1 : Fin 2)) 0).symm)
    exact congrArg Sum.inr (congrArg (Sigma.mk _) (unmarkedFunctor.map_id _).symm)

/-- The multiplication of two planes without marks is that of the pair. -/
theorem planesPairHom_mul :
    planesPairHom.{w} ≫ planesMulHom = unmarkedFamilies.map mulMap.toHom := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact comp_pairTo_zero (A := plane.{w + 1}) (B := plane.{w + 1})
      (T := unmarkedFamilies.obj (planes.{w + 1} 2)) (i := (0 : Fin 2)) leftHalf rightHalf
      disjoint_halves (fun _ hq => absurd hq (Finset.notMem_empty _)) (𝟙 plane) (Category.id_comp _)
  · exact comp_pairTo_one (A := plane.{w + 1}) (B := plane.{w + 1})
      (T := unmarkedFamilies.obj (planes.{w + 1} 2)) (i := (1 : Fin 2)) leftHalf rightHalf
      disjoint_halves (fun _ hq => absurd hq (Finset.notMem_empty _)) (𝟙 plane) (Category.id_comp _)

end FactorizationHomology.Bridge

end
