/-
Three planes without marks as the triple of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PlanesPair

/-!
# Three planes without marks

The family of three planes, seen without marks, is the triple of planes, over its first two and
its last member and with the isotopy of associativity of strips.

* `planesTripleHom`, `planesTripleHom_fst`, `planesTripleHom_snd`, `planesTripleHom_assoc`.
-/

universe w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- The components of the morphism from three planes to the triple of planes. -/
def planesTripleComponent : ∀ i : Fin 3,
    (unmarkedFamilies.obj (planes.{w + 1} 3)).fam.2 i ⟶
      (markedTriple plane.{w + 1} plane plane).fam.2 i
  | 0 => 𝟙 plane
  | 1 => 𝟙 plane
  | 2 => 𝟙 plane

/-- Three planes without marks as the triple of planes. -/
def planesTripleHom : unmarkedFamilies.obj (planes.{w + 1} 3) ⟶ markedTriple plane plane plane :=
  ⟨Fam.Hom.ofIndexed (X := (unmarkedFamilies.obj (planes.{w + 1} 3)).fam)
      (Y := (markedTriple plane plane plane).fam) id planesTripleComponent
      (fun _ => injective_markedForget_map _)
      fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst h.ne _ _,
    coversMarks_of_marks_eq_empty _ fun j => by fin_cases j <;> rfl⟩

/-- The first two planes are the first two members of the triple. -/
theorem planesTripleHom_fst :
    planesTripleHom.{w} ≫ keepFirstTwo plane plane plane =
      unmarkedFamilies.map (pick (firstTwo 1)) ≫ planesPairHom := by
  refine markedHom_ext fun i => ?_
  show _ = Fam.compComponent (mapComponent (hC' := MarkedPointSurface.continuous_comp.{w + 1})
    (U' := MarkedPointSurface.forget.{w + 1}) (hC := Surface.continuous_comp.{w + 1} false)
    unmarkedFunctor (pickComponent.{w + 1} (firstTwo 1) i)) planesPairHom.{w}.1.1
  fin_cases i
  · refine Eq.trans ?_ (congrArg (fun c => Fam.compComponent (mapComponent _ c) _)
      (pickComponent_apply (firstTwo_injective 1) 0).symm)
    exact congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 2))
      (congrArg (· ≫ 𝟙 plane) (unmarkedFunctor.map_id _).symm))
  · refine Eq.trans ?_ (congrArg (fun c => Fam.compComponent (mapComponent _ c) _)
      (pickComponent_apply (firstTwo_injective 1) 1).symm)
    exact congrArg Sum.inr (congrArg (Sigma.mk (1 : Fin 2))
      (congrArg (· ≫ 𝟙 plane) (unmarkedFunctor.map_id _).symm))
  · exact (congrArg (fun c => Fam.compComponent (mapComponent _ c) _)
      (pickComponent_eq_inl (σ := firstTwo 1) (i := (2 : Fin 3)) fun j => by
        fin_cases j <;> decide)).symm

/-- The projection to the last plane is the morphism to the last member. -/
theorem planesTripleHom_snd :
    planesTripleHom.{w} ≫ inertTo (markedTriple plane plane plane) (2 : Fin 3) =
      unmarkedFamilies.map (planeProj (2 : Fin 3)) := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  refine Eq.trans ?_ (unmarkedFamilies_map_apply _ i).symm
  fin_cases i
  · refine (comp_member_ne (X := unmarkedFamilies.obj (planes.{w + 1} 3))
      (Y := markedTriple plane plane plane) (i := (0 : Fin 3)) (j := (2 : Fin 3))
      (j' := (0 : Fin 3)) (by decide) (𝟙 plane)).trans ?_
    exact (congrArg (mapComponent _) (pickComponent_eq_inl (σ := fun _ : Fin 1 => (2 : Fin 3))
      (i := (0 : Fin 3)) fun _ => by decide)).symm
  · refine (comp_member_ne (X := unmarkedFamilies.obj (planes.{w + 1} 3))
      (Y := markedTriple plane plane plane) (i := (1 : Fin 3)) (j := (2 : Fin 3))
      (j' := (1 : Fin 3)) (by decide) (𝟙 plane)).trans ?_
    exact (congrArg (mapComponent _) (pickComponent_eq_inl (σ := fun _ : Fin 1 => (2 : Fin 3))
      (i := (1 : Fin 3)) fun _ => by decide)).symm
  · refine (comp_member_self (X := unmarkedFamilies.obj (planes.{w + 1} 3))
      (Y := markedTriple plane plane plane) (i := (2 : Fin 3)) (j := (2 : Fin 3))
      (𝟙 plane)).trans ?_
    refine Eq.trans ?_ (congrArg (mapComponent _) (pickComponent_apply
      (Function.injective_of_subsingleton fun _ : Fin 1 => (2 : Fin 3)) 0).symm)
    exact congrArg Sum.inr (congrArg (Sigma.mk _) (unmarkedFunctor.map_id _).symm)

/-- The isotopy of associativity of three planes is that of the triple. -/
theorem planesTripleHom_assoc (t : unitInterval) :
    planesTripleHom.{w} ≫ planesAssoc t = unmarkedFamilies.map (assocIsotopy t).toHom := by
  refine markedHom_ext fun i => ?_
  fin_cases i <;>
    exact congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1)) (Category.id_comp _))

end FactorizationHomology.Bridge

end
