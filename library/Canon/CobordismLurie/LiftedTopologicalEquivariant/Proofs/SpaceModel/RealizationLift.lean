import Canon.CobordismProgram.Realization.Proofs.Unit
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence

/-!
# Realization in a larger universe

The realization of a lifted simplicial set is the lift of its realization, so the unit
`K ⟶ Sing|K|` is a weak equivalence at a lifted simplicial set.

## Main results

* `CobordismLurie.SpaceModel.isIso_toULiftRealization`: realization commutes with the lift.
* `CobordismLurie.SpaceModel.isWeakEquivalence_unit_ulift`: the unit at a lifted simplicial
  set is a weak equivalence.
-/

universe w

open CategoryTheory Simplicial Opposite SSet Set HigherCat CobordismProgram.Realization

noncomputable section

namespace CobordismLurie.SpaceModel

/-- The singular simplices of a space, as singular simplices of its lift. -/
def singULift (X : TopCat.{0}) : SSet.uliftFunctor.{w, 0}.obj (TopCat.toSSet.obj X) ⟶
    TopCat.toSSet.obj (TopCat.of (ULift.{w} X)) where
  app _ := ↾fun s => (TopCat.toSSetObjEquiv _ _).symm
    ⟨fun z => ULift.up (TopCat.toSSetObjEquiv _ _ s.down z),
      continuous_uliftUp.comp (TopCat.toSSetObjEquiv _ _ s.down).continuous⟩
  naturality _ _ _ := rfl

/-- The singular simplices of a lifted space are the lifted singular simplices. -/
theorem isIso_singULift (X : TopCat.{0}) : IsIso (singULift.{w} X) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
  refine (isIso_iff_bijective _).2 ⟨fun s t h => ULift.ext _ _ ?_, fun σ => ?_⟩
  · refine (TopCat.toSSetObjEquiv X n).injective (ContinuousMap.ext fun z => ?_)
    exact congrArg ULift.down
      (congrArg (fun σ => TopCat.toSSetObjEquiv (TopCat.of (ULift.{w} X)) n σ z) h)
  · exact ⟨⟨(TopCat.toSSetObjEquiv X n).symm
      ⟨fun z => (TopCat.toSSetObjEquiv _ _ σ z).down,
        continuous_uliftDown.comp (TopCat.toSSetObjEquiv _ _ σ).continuous⟩⟩, rfl⟩

variable (K : SSet.{0})

/-- The comparison of the realization of a lift with the lift of the realization. -/
def toULiftRealization : toTop.obj (SSet.uliftFunctor.{w, 0}.obj K) ⟶
    TopCat.of (ULift.{w} |K|) :=
  (sSetTopAdj.homEquiv _ _).symm
    (SSet.uliftFunctor.{w, 0}.map (sSetTopAdj.unit.app K) ≫ singULift |K|)

/-- The comparison of realizations on the singular simplices of the unit. -/
theorem unit_comp_toSSet_map_toULiftRealization :
    sSetTopAdj.unit.app (SSet.uliftFunctor.{w, 0}.obj K) ≫
        TopCat.toSSet.map (toULiftRealization K) =
      SSet.uliftFunctor.{w, 0}.map (sSetTopAdj.unit.app K) ≫ singULift |K| :=
  (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

variable {K}

/-- The comparison of realizations on the points of a simplex. -/
theorem toULiftRealization_toTopSimplexMap {n : SimplexCategory}
    (x : (SSet.uliftFunctor.{w, 0}.obj K).obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    toULiftRealization K (toTopSimplexMap x z) = ULift.up (toTopSimplexMap x.down z) :=
  congrArg (fun φ : SSet.uliftFunctor.{w, 0}.obj K ⟶ _ =>
      TopCat.toSSetObjEquiv _ _ (φ.app (op n) x) z)
    (unit_comp_toSSet_map_toULiftRealization K)

variable (K)

/-- The comparison of realizations is injective. -/
theorem injective_toULiftRealization : Function.Injective (toULiftRealization.{w} K) := by
  have hnd : ∀ {d : ℕ} (x : (SSet.uliftFunctor.{w, 0}.obj K) _⦋d⦌),
      x ∈ (SSet.uliftFunctor.{w, 0}.obj K).nonDegenerate d → x.down ∈ K.nonDegenerate d := by
    intro d x hx hd
    obtain ⟨m, hm, f, hf, y, hy⟩ := (SSet.mem_degenerate_iff (X := K) x.down).1 hd
    exact hx ((SSet.mem_degenerate_iff (X := SSet.uliftFunctor.{w, 0}.obj K) x).2
      ⟨m, hm, f, hf, ⟨y⟩, congrArg ULift.up hy⟩)
  let down (P : Point (SSet.uliftFunctor.{w, 0}.obj K)) : Point K :=
    ⟨P.dim, ⟨P.simplex.1.down, hnd _ P.simplex.2⟩, P.weight, P.pos⟩
  have hdown : ∀ P, toULiftRealization K P.eval = ULift.up (down P).eval := fun P =>
    toULiftRealization_toTopSimplexMap _ _
  have inj : Function.Injective down := by
    rintro ⟨d, ⟨y, hy⟩, v, hv⟩ ⟨d', ⟨y', hy'⟩, v', hv'⟩ e
    simp only [down, Point.mk.injEq] at e
    obtain ⟨rfl, e₁, e₂⟩ := e
    cases y; cases y'
    obtain rfl := congrArg Subtype.val (eq_of_heq e₁)
    obtain rfl := eq_of_heq e₂
    rfl
  intro p q h
  rw [← eval_cell p, ← eval_cell q, hdown, hdown] at h
  have h' := congrArg (cell K) (congrArg ULift.down h)
  rw [cell_eval, cell_eval] at h'
  rw [← eval_cell p, inj h', eval_cell q]

/-- **Realization commutes with the lift to a larger universe.** -/
theorem isIso_toULiftRealization : IsIso (toULiftRealization.{w} K) := by
  refine (TopCat.isIso_iff_isHomeomorph _).2 (isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨(toULiftRealization K).hom.continuous, fun C hC => ?_, injective_toULiftRealization K,
      fun q => ?_⟩)
  · have hD : IsClosed (ULift.up ⁻¹' (toULiftRealization.{w} K '' C) : Set ↑(toTop.obj K)) :=
      isClosed_iff.2 fun n x => by
        have e : (toTopSimplexMap x : _ → |K|) ⁻¹' (ULift.up ⁻¹' (toULiftRealization.{w} K '' C)) =
              (toTopSimplexMap (X := SSet.uliftFunctor.{w, 0}.obj K) (n := n) ⟨x⟩ : _ → _) ⁻¹'
                C := by
          ext z
          simp only [mem_preimage, mem_image]
          refine ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ⟨_, h, toULiftRealization_toTopSimplexMap _ _⟩⟩
          rwa [← injective_toULiftRealization K
            (h.trans (toULiftRealization_toTopSimplexMap ⟨x⟩ z).symm)]
        rw [e]
        exact hC.preimage (toTopSimplexMap _).continuous
    exact hD.preimage continuous_uliftDown
  · obtain ⟨n, x, z, hz⟩ := exists_toTopSimplexMap_eq q.down
    exact ⟨toTopSimplexMap (X := SSet.uliftFunctor.{w, 0}.obj K) (n := n) ⟨x⟩ z,
      (toULiftRealization_toTopSimplexMap _ _).trans (congrArg ULift.up hz)⟩

/-- The unit is a weak equivalence at a lifted simplicial set. -/
theorem isWeakEquivalence_unit_ulift :
    IsWeakEquivalence (sSetTopAdj.unit.app (SSet.uliftFunctor.{w, 0}.obj K)) := by
  have := isIso_toULiftRealization.{w} K
  have := isIso_singULift.{w} |K|
  rw [(IsIso.eq_comp_inv _).2 (unit_comp_toSSet_map_toULiftRealization K)]
  exact ((CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map
    (isWeakEquivalence_unit K)).comp (isWeakEquivalence_of_isIso _)).comp
    (isWeakEquivalence_of_isIso _)

end CobordismLurie.SpaceModel

end
