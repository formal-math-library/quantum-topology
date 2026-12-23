import Canon.CobordismProgram.Retract.Proofs.Double.Homotopy
import Canon.CobordismProgram.Retract.Proofs.Formal.Sides
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.HigherCat.Contractible

/-!
# Collapsing the empty bordisms

The empty bordisms with free boundary are weakly contractible at every index, so collapsing them
is local.  As the positive part of the double is homotopic to the identity, the composite of the
two maps of collapsed diagrams is local.

## Main results

* `CobordismProgram.Retract.isLocal_inl_collapse_emptySub`: collapsing is local.
* `CobordismProgram.Retract.isLocal_doubleCollapse_plusCollapse`: so is the composite.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Bundle HigherCat HigherBord
  CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable {n : ℕ}

/-- The intervals of an empty bordism. -/
def emptyIntervals (d : Index (n + 1)) :
    (emptySub n).toDiagram.obj d ⟶ (IntN (n + 1)).obj d.2 where
  app _ := TypeCat.ofHom fun p => p.1.1.1.1
  naturality _ _ _ := rfl

/-- The empty bordism over given intervals. -/
def intervalsEmpty (d : Index (n + 1)) :
    (IntN (n + 1)).obj d.2 ⟶ (emptySub n).toDiagram.obj d where
  app L := TypeCat.ofHom fun I =>
    ⟨StableStrTuple.toFrBdry (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d.1 I),
      fun _ => Set.image_empty _⟩
  naturality L L' f := by
    ext I
    refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
    funext β
    exact (Set.image_empty _).trans ((congrArg (GraphInf.map f.unop.toOrderHom ⁻¹' ·)
      (Set.image_empty _)).trans Set.preimage_empty).symm

/-- The empty bordisms at an index are weakly contractible. -/
theorem isWeakEquivalence_toUnit_emptySub (d : Index (n + 1)) :
    HigherCat.IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      ((emptySub n).toDiagram.obj d)) := by
  refine isWeakEquivalence_toUnit_of_retract (emptyIntervals d) (intervalsEmpty d) ?_
    (IntN.isWeakEquivalence_toUnit (n + 1) d.2)
  ext L p
  refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
  funext β
  exact (Set.image_empty _).trans (p.2 β).symm

/-- The map of the empty bordisms to the point is local. -/
theorem isLocal_toPoint_emptySub : IsLocal (toPoint (emptySub n).toDiagram) := by
  refine isLocal_of_levelwise fun d => ?_
  have : IsIso (CartesianMonoidalCategory.toUnit ((point (n + 1)).obj d)) :=
    ⟨{ app := fun _ => ↾fun _ => pointHom d, naturality := fun _ _ _ => rfl },
      SSet.hom_ext fun l => by
        ext x
        exact Subsingleton.elim (α := pointIndex (n + 1) ⟶ d) _ _,
      CartesianMonoidalCategory.toUnit_unique _ _⟩
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
    (CartesianMonoidalCategory.toUnit ((point (n + 1)).obj d))) ?_
  rw [show (toPoint (emptySub n).toDiagram).app d ≫
    CartesianMonoidalCategory.toUnit ((point (n + 1)).obj d) =
      CartesianMonoidalCategory.toUnit _ from CartesianMonoidalCategory.toUnit_unique _ _]
  exact isWeakEquivalence_toUnit_emptySub d

/-- **Collapsing the empty bordisms is local.** -/
theorem isLocal_inl_collapse_emptySub :
    IsLocal (pushout.inl (emptySub n).ι (toPoint (emptySub n).toDiagram)) := by
  have sq₀ : IsPushout (𝟙 (emptySub n).toDiagram) (emptySub n).ι (emptySub n).ι (𝟙 _) :=
    IsPushout.of_horiz_isIso ⟨by simp⟩
  refine IsLocal.pushout_map sq₀ (IsPushout.of_hasPushout _ _).flip
    (p := 𝟙 _) (q := toPoint _) (r := 𝟙 _) ?_ ?_ ?_ ?_ (isLocal_of_isIso _)
    isLocal_toPoint_emptySub (isLocal_of_isIso _)
  all_goals simp [pushout.condition]

/-- The positive part of the double is local. -/
theorem isLocal_double_plusPart :
    IsLocal (Functor.uncurry.map (double n (n + 1)) ≫
      Functor.uncurry.map (PBordFrWallGamma.plusPart n (n + 1))) := by
  rw [← Functor.map_comp]
  refine isLocal_of_levelwise fun d => (isWeakEquivalence_id _).of_homotopyClass_eq ?_
  exact (HomotopyClass.mk_eq_of_homotopy
    { h := doublePairing n (n + 1) d.1 d.2
      h₀ := doublePairing_zero d.1 d.2
      h₁ := doublePairing_one d.1 d.2
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }).symm

/-- **The composite of the two maps of collapsed diagrams is local.** -/
theorem isLocal_doubleCollapse_plusCollapse :
    IsLocal (doubleCollapse n ≫ plusCollapse n) := by
  refine (isLocal_inl_collapse_emptySub (n := n)).of_comp_left ?_
  have e : pushout.inl (emptySub n).ι (toPoint (emptySub n).toDiagram) ≫
      doubleCollapse n ≫ plusCollapse n = (Functor.uncurry.map (double n (n + 1)) ≫
        Functor.uncurry.map (PBordFrWallGamma.plusPart n (n + 1))) ≫ pushout.inl _ _ := by
    have h₁ : pushout.inl (emptySub n).ι (toPoint (emptySub n).toDiagram) ≫ doubleCollapse n =
        Functor.uncurry.map (double n (n + 1)) ≫ pushout.inl _ _ := pushout.inl_desc _ _ _
    have h₂ : pushout.inl (minusSub n).ι (toPoint (minusSub n).toDiagram) ≫ plusCollapse n =
        Functor.uncurry.map (PBordFrWallGamma.plusPart n (n + 1)) ≫ pushout.inl _ _ :=
      pushout.inl_desc _ _ _
    rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]
  rw [e]
  exact isLocal_double_plusPart.comp isLocal_inl_collapse_emptySub

end CobordismProgram.Retract
