import Canon.Anyon.MeasurementOnly.Statements
import Canon.Lemmas.Anyon.MeasurementOnly.ThreeProjections
import Canon.Lemmas.Anyon.MeasurementOnly.CurveProjection
import Canon.Lemmas.Anyon.ProtocolProbability
import Canon.Lemmas.Anyon.UnitaryDual

/-!
# Proof that measurements generate braiding with one ancillary pair

Each vacuum projection onto a segment from the place of `ā` is the projection onto the pair created
there, and any two of the three pairs overlap by a nonzero scalar times the identity or a power of
the half twist. So the product of three of them, ending on the ancillary pair, is a scalar times the
half twist or its inverse, with the pair restored.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- An isometry stays one between further factors. -/
theorem whisker_isometry [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {X Y : C}
    {f : X ⟶ Y} (hf : f ≫ dagger f = 𝟙 X) (y z : C) :
    y ◁ (f ▷ z) ≫ dagger (y ◁ (f ▷ z)) = 𝟙 (y ⊗ (X ⊗ z)) := by
  rw [IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerRight,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight, hf,
    MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]

/-- The half twist is unitary. -/
theorem exchange_isometry [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryBraidedFusion C] (a : C) (ε : Bool) :
    exchange a ε ≫ dagger (exchange a ε) = 𝟙 _ := by
  rw [exchange, dagger_braidMor _ _ _ _ (fun _ => rfl)]
  exact braidMor_comp_inv _ _ _ _ _

/-- The places of the measurements are the three places other than that of `ā`, the last one
being that of the ancillary pair. -/
theorem placesFor_spec (ε : Bool) (k : Fin 4) (hk : k ≠ 1) :
    ∃ x y : Fin 4, placesFor ε k = [x, y, k] ∧ x ≠ 1 ∧ y ≠ 1 := by
  revert ε k
  decide

/-- **Measurement-generated braiding with one ancillary pair**: three forced vacuum projections
on segments between four anyons in convex position exchange the two computational anyons.

Route: the steps are those of Bonderson, Freedman and Nayak, whose proof cites the diagram calculus
of anyon models alone.  The vacuum projector of two anyons, a cup and a cap, is the projection onto
the pair created there (`Anyon.segmentProj_eq`).  A teleportation is the overlap of two such pairs
in the row `a, ā, a, a`: a scalar times the identity or an exchange (`Anyon.pairInRow_overlaps`,
from the sliding of a strand across a pair, `TensorCat.Measurement.exists_overlap_first`).  Three of
them give the half twist and, in the other cyclic order, its inverse, with the pair restored
(`Anyon.exists_pairInRow_cycle`).  Departures: all outcomes are the vacuum, so each forced
measurement is a single projection, and this record has positive probability
(`Anyon.AdaptiveProtocol.probability_eq`); the scalar is common to all unitary duals, as any two
differ by an isometry (`Anyon.exists_isometry_unitPair'`). -/
theorem measurement_generated_braiding_proved [BraidedCategory C] [IsFusion ℂ C]
    [DaggerCategory C] [IsUnitaryBraidedFusion C] [IsCStarFusion C] (a : C) [Simple a] :
    Nonempty (UnitaryDual a) ∧
    ∀ ε : Bool, ∃ μ : ℂ, μ ≠ 0 ∧
      ∀ (p : UnitaryDual a) (e : ConvexArrangement), ∃ s : List (Fin 4 × Fin 4),
        (∀ ij ∈ s, ij.1 ≠ ij.2) ∧ s.getLast? = some (2, 3) ∧
        ∀ (y z t : C) [Simple t] (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)),
          let E : Fin 4 × Fin 4 → SimpleClass C → (t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z)) →
              (t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z)) :=
            fun ij c => segmentEffect c (rowCharges p) (e.1 ij.1) (e.1 ij.2)
          (AdaptiveProtocol.ofList s).applyHistory E
              (List.replicate s.length (SimpleClass.unit ℂ C)) (createPair p (e.1 3) ψ) =
            μ • createPair p (e.1 3) (ψ ≫ y ◁ (exchange a ε ▷ z)) ∧
          (IsUnitState ψ →
            0 < (AdaptiveProtocol.ofList s).probability stateInner E
                (List.replicate s.length (SimpleClass.unit ℂ C)) (createPair p (e.1 3) ψ) ∧
            (AdaptiveProtocol.ofList s).finalState stateInner E
                (List.replicate s.length (SimpleClass.unit ℂ C)) (createPair p (e.1 3) ψ) =
              (μ / (‖μ‖ : ℂ)) • createPair p (e.1 3) (ψ ≫ y ◁ (exchange a ε ▷ z))) := by
  refine ⟨nonempty_unitaryDual a, fun ε => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨μ, hμ, hcycle⟩ := exists_pairInRow_cycle a ε
  refine ⟨μ, hμ, fun p e => ?_⟩
  have he : e.1 2 = 1 := e.2
  set k : Fin 4 := e.place 3 with hkdef
  have hk : k ≠ 1 := fun h => by
    have := e.1.injective (h.trans he.symm)
    simp at this
  obtain ⟨x, y', hxy, hx, hy⟩ := placesFor_spec ε k hk
  refine ⟨[(2, e.1.symm x), (2, e.1.symm y'), (2, 3)], ?_, rfl, fun y z t _ ψ => ?_⟩
  · have h2 : ∀ w : Fin 4, w ≠ 1 → (2 : Fin 4) ≠ e.1.symm w := fun w hw hc => by
      rw [Equiv.eq_symm_apply, he] at hc
      exact hw hc.symm
    intro ij hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact h2 x hx
    · exact h2 y' hy
    · simp
  intro E
  simp only [createPair]
  set s : List (Fin 4 × Fin 4) := [(2, e.1.symm x), (2, e.1.symm y'), (2, 3)] with hs
  let P : Fin 4 → Fin 4 → (chargeObj (rowCharges p) ⟶ chargeObj (rowCharges p)) :=
    fun i j => segmentProj (SimpleClass.unit ℂ C) (rowCharges p) (e.1 i) (e.1 j)
  have hprod : pairInRow p k ≫ P 2 (e.1.symm x) ≫ P 2 (e.1.symm y') ≫ P 2 3 =
      μ • (exchange a ε ≫ pairInRow p k) := by
    simp only [P, he, Equiv.apply_symm_apply, ← hkdef, segmentProj_eq p hx, segmentProj_eq p hy,
      segmentProj_eq p hk]
    exact hcycle p k hk x y' hxy
  have hwhisk : (AdaptiveProtocol.ofList s).applyHistory E
      (List.replicate s.length (SimpleClass.unit ℂ C)) (ψ ≫ y ◁ (pairInRow p k ▷ z)) =
      μ • ((ψ ≫ y ◁ (exchange a ε ▷ z)) ≫ y ◁ (pairInRow p k ▷ z)) := by
    simp only [hs, AdaptiveProtocol.applyHistory, AdaptiveProtocol.ofList,
      AdaptiveProtocol.afterFirst, List.length_cons, List.length_nil, List.replicate_succ,
      List.replicate_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some, E,
      segmentEffect, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.comp_whiskerRight]
    rw [hprod, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  refine ⟨hwhisk, fun hψ => ?_⟩
  have hA : pairInRow p k ≫ dagger (pairInRow p k) = 𝟙 _ := pairInRow_isometry p k
  have hin : stateNormSq (ψ ≫ y ◁ (pairInRow p k ▷ z)) = 1 :=
    (stateNormSq_comp_isometry ψ (whisker_isometry hA y z)).trans hψ
  have hout : stateNormSq ((ψ ≫ y ◁ (exchange a ε ▷ z)) ≫ y ◁ (pairInRow p k ▷ z)) = 1 :=
    (stateNormSq_comp_isometry _ (whisker_isometry hA y z)).trans
      ((stateNormSq_comp_isometry ψ (whisker_isometry (exchange_isometry a ε) y z)).trans hψ)
  have hact : ∀ (m : Fin 4 × Fin 4) (o : SimpleClass C) (c : ℂ)
      (v : t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z)),
      E m o (c • v) = c • E m o v :=
    fun m o c v => Linear.smul_comp _ _ _ c v _
  have hproj : ∀ (m : Fin 4 × Fin 4) (o : SimpleClass C)
      (v : t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z)),
      (stateInner v (E m o v)).re = stateNormSq (E m o v) :=
    fun m o v => re_stateInner_comp_projection v
      ⟨by rw [IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerRight]
          exact congrArg (fun f => y ◁ f ▷ z) (dagger_segmentProj o (rowCharges p) _ _),
        by rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight]
           exact congrArg (fun f => y ◁ f ▷ z) (segmentProj_comp_self o (rowCharges p) _ _)⟩
  have hnorm : stateNormSq (μ • ((ψ ≫ y ◁ (exchange a ε ▷ z)) ≫ y ◁ (pairInRow p k ▷ z))) =
      ‖μ‖ ^ 2 := by
    rw [stateNormSq_smul, hout, mul_one]
  have hpos : 0 < ‖μ‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [AdaptiveProtocol.probability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
      stateNormSq_smul hact hproj _ _ _ hin, hwhisk, hnorm]
    exact hpos
  · rw [AdaptiveProtocol.finalState_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
      stateNormSq_smul hact hproj _ _ _ hin (by rw [hwhisk, hnorm]; exact hpos), hwhisk, hnorm,
      smul_smul, Real.sqrt_sq (norm_nonneg μ), Complex.ofReal_inv, inv_mul_eq_div]

end Anyon
