/-
One-dimensional theories with equivalent values at the point.
-/
import Canon.CobordismLow.DimensionOne.Proofs
import Canon.HigherCat.LaxArrow
import Canon.Lemmas.HigherCat.EvaluationArrows

/-!
# One-dimensional theories by their values at the point

By the cobordism hypothesis in dimension one a theory is determined up to a path by its value at
the point, and every dualizable object is such a value.

## Main results

* `FusionFieldTheory.CircleValue.π₀_mk_eq_of_evalPoint`: the value at the point determines a
  theory.
* `FusionFieldTheory.CircleValue.exists_evalPoint_eq`: every dualizable object is a value.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- A one-dimensional theory is determined up to a path by its value at the point. -/
theorem π₀_mk_eq_of_evalPoint (hC : IsSymmetricMonoidalComplete C)
    {Z Z' : (symmMonoidalFun (PBordFrGamma 1 1) C).Obj}
    (h : SSet.π₀.mk ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌) Z')) :
    SSet.π₀.mk Z = SSet.π₀.mk Z' := by
  obtain ⟨-, -, φ, hφ, hw⟩ := cobordism_hypothesis_framed_dimension_one_proved C hC
  refine hw.bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk φ Z).trans (Eq.trans ?_ (SSet.mapπ₀_mk φ Z').symm)
  rw [← hφ] at h
  have hi := DimensionOne.isComponentInclusion_dualizableCore hC
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex 1)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨s, hs⟩ := hi.mem_range e.edge (SimplexCategory.δ 1)
    ⟨φ.app (op ⦋0⦌) Z, e.src_eq.symm⟩
  have h0 : (dualizableCore hC : SSet.{0}).δ 1 s = φ.app (op ⦋0⦌) Z := hi.injective _ (by
    exact (ConcreteCategory.congr_hom
      ((dualizableCore hC).ι.naturality (SimplexCategory.δ 1).op) s).trans
        ((congrArg ((C.obj (1 : ℕ)).core.δ 1) hs).trans e.src_eq))
  have h1 : (dualizableCore hC : SSet.{0}).δ 0 s = φ.app (op ⦋0⦌) Z' := hi.injective _ (by
    exact (ConcreteCategory.congr_hom
      ((dualizableCore hC).ι.naturality (SimplexCategory.δ 0).op) s).trans
        ((congrArg ((C.obj (1 : ℕ)).core.δ 0) hs).trans e.tgt_eq))
  exact SSet.π₀.sound (SSet.Edge.mk s h0 h1)

/-- There is a theory with any dualizable value at the point. -/
theorem exists_evalPoint_eq (hC : IsSymmetricMonoidalComplete C) {x : (C.obj (1 : ℕ)).Obj}
    (hx : IsDualizable hC.1 x) : ∃ Z : (symmMonoidalFun (PBordFrGamma 1 1) C).Obj,
      SSet.π₀.mk ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌) Z) = SSet.π₀.mk x := by
  obtain ⟨-, -, φ, hφ, hw⟩ := cobordism_hypothesis_framed_dimension_one_proved C hC
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex 1)
  let y : (dualizableCore hC : SSet.{0}) _⦋0⦌ := ⟨x, fun v => by
    rw [Subsingleton.elim v (𝟙 _), op_id]
    exact (ConcreteCategory.congr_hom ((C.obj (1 : ℕ)).core.map_id (op ⦋0⦌)) x).symm ▸ hx⟩
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨Z, ?_⟩
  rw [SSet.mapπ₀_mk] at hc
  have := congrArg (SSet.mapπ₀ (dualizableCore hC).ι) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  rw [← hφ]
  exact this

end FusionFieldTheory.CircleValue
