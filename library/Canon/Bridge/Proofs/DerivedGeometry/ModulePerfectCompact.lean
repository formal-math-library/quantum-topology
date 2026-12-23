import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ModuleInputs
import Canon.Lemmas.DerivedGeometry.VectRigid.Proofs.CompactSmall

/-!
# The compact modules are the perfect ones

Over a semifree algebra a semifree module is compact in the infinity-category of modules exactly
when it is a retract up to homotopy of a semifree module on finitely many generators: compact
modules are small, and the compact objects form a triangulated subcategory that is closed under
retracts and holds the unit.

See more: Lurie, *Higher algebra*, Proposition 7.2.4.2.

## Main results

* `DerivedGeometry.isCardinalCompact_moduleObject_iff`: the statement;
* `DerivedGeometry.isCardinalCompact_iff_forall_isRetractOfFinite`: over any vertex.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry

open DGModule (homClass homComp homId)

/-- A retract up to homotopy of a finite module is a retract of one in the homotopy category. -/
theorem exists_retract_of_isRetractOfFinite {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M : SemifreeModule R.1.obj}
    (hM : M.IsRetractOfFinite) : ∃ F : SemifreeModule R.1.obj, Finite F.basis ∧
      Nonempty (Retract (hoObj (moduleObject R M)) (hoObj (moduleObject R F))) := by
  obtain ⟨F, hF, i, hi, r, hr, hd⟩ := hM
  have e : homComp (add_zero 0) (homClass ⟨r, hr⟩) (homClass ⟨i, hi⟩) = homId M.toDGModule := by
    rw [DGModule.homComp_homClass, DGModule.homId, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.mem_addSubgroupOf]
    have h' := neg_mem hd
    rw [neg_sub] at h'
    exact h'
  exact ⟨F, hF, nonempty_retract_of_homClass (R := R) _ _ e⟩

variable {k : Type u} [Field k] [CharZero k]

section Model

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]
  (φ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include φ hdist

/-- **The compact modules are the retracts of finite ones.** -/
theorem isCardinalCompact_moduleObject_iff (M : SemifreeModule R.1.obj) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (moduleObject R M) ↔ M.IsRetractOfFinite := by
  have hcoc : SSet.IsCocomplete.{u} (moduleCategory R) := fun K hK p =>
    moduleCategory_exists_isColimitCocone R K hK p
  refine ⟨fun h => (isSmall_of_isCardinalCompact hcoc h).isRetractOfFinite, fun hM => ?_⟩
  have := quasicategory_moduleCategory R
  obtain ⟨F, hF, ⟨ρ⟩⟩ := exists_retract_of_isRetractOfFinite hM
  let P : ObjectProperty (hoFunctor.obj (moduleCategory R)) :=
    fun X => SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      (show (moduleCategory R) _⦋0⦌ from X.as.as)
  obtain ⟨_, _⟩ := isTriangulated_of_iff_isCardinalCompact φ hdist
    (isStableCategory_moduleCategory R)
    (hasColimitsOfShape_of_isCocomplete hcoc fun _ => inferInstance)
    ⟨_, isCardinalCompact_unitObject R⟩ P fun _ => Iff.rfl
  have : P.IsStableUnderRetracts := ⟨fun r h => isCardinalCompact_of_retract r h⟩
  exact isCardinalCompact_of_retract ρ
    (prop_moduleObject_of_finite φ hdist P (isCardinalCompact_unitObject R) F)

end Model

section Vertex

variable {v : (DGAlgebra k) _⦋0⦌}
  [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  (φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include φ hdist

/-- An object of the modules over a vertex is compact exactly when its module is a retract up to
homotopy of a finite one. -/
theorem isCardinalCompact_iff_forall_isRetractOfFinite
    (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x ↔
      ∀ a, ((tupleOf x.1.1).obj a).IsRetractOfFinite := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  rw [show tupleOf (moduleObject R M).1.1 = _ from tupleOf_moduleCategoryIncl R (moduleObject R M),
    moduleOf_moduleObject]
  exact (isCardinalCompact_moduleObject_iff φ hdist M).trans
    ⟨fun h _ => h, fun h => h (⟨0, Nat.one_pos⟩ : Fin 1)⟩

end Vertex

end DerivedGeometry

end
