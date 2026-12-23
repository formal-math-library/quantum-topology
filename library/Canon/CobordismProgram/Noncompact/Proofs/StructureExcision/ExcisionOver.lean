import Canon.CobordismLow.Structured.Proofs.Opens.Excision
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Excision
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.OverSet

/-!
# Excision over a part of the base

A class of bordisms with fields given at points, cut down to a property of the values which linear
maps keep, is the same class of bordisms with restricted fields.  So excision holds inside it, and
for the bordisms with classes over a subset of the base.

## Main results

* `CobordismProgram.isLocal_union_pointSub_inside`: excision inside a property of values.
* `CobordismProgram.isLocal_classesOverSub_cover_le`: excision over a subset of the base.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Sub IsLocal)
open CobordismLow.Opens (fieldBord fieldBordMap valueSub value restrictType forgetRestriction)

noncomputable section

namespace CobordismProgram

variable {n : ℕ}

section Inside

variable {D : FieldType n} {Q : Tower.PointProperty D} (hQ : Tower.IsPointProperty Q)
  (T : D.Value → Prop) (hT : ∀ A x, T x → T (D.map A x)) {U V : D.Value → Prop}

include hT in
/-- **Excision inside a property of values.** When two open properties cover a property of values,
the members of a class given at points with that property and one of the two include locally in
those with that property. -/
theorem isLocal_union_pointSub_inside (hU : IsOpen {x | U x}) (hV : IsOpen {x | V x})
    (hcov : ∀ x, T x → U x ∨ V x)
    (hle : Sub.union (Sub.inter (Tower.pointSub hQ) (valueSub D fun x ↦ U x ∧ T x))
      (Sub.inter (Tower.pointSub hQ) (valueSub D fun x ↦ V x ∧ T x)) ≤
      Sub.inter (Tower.pointSub hQ) (valueSub D T)) :
    IsLocal (Sub.homOfLE hle) := by
  let E := restrictType D T hT
  let v := forgetRestriction D T hT
  let hv : ∀ W x, E.IsAdmissible W x → D.IsAdmissible W (v x) := fun _ _ h ↦ h.1
  let Q' : Tower.PointProperty E := fun _ _ _ σ p ↦
    Q (Opens.mapValue v σ fun q ↦ hv _ _ ((σ.str : TangentField E _).isAdmissible q)) p
  have hQ' : Tower.IsPointProperty Q' := isPointProperty_comap v hv hQ fun _ _ ↦ Iff.rfl
  let s := Sub.union (Sub.inter (Tower.pointSub hQ') (valueSub E U))
    (Sub.inter (Tower.pointSub hQ') (valueSub E V))
  have hs : s ≤ Tower.pointSub hQ' := fun _ _ _ h ↦ h.elim (·.1) (·.1)
  let t := Sub.union (Sub.inter (Tower.pointSub hQ) (valueSub D fun x ↦ U x ∧ T x))
    (Sub.inter (Tower.pointSub hQ) (valueSub D fun x ↦ V x ∧ T x))
  have hst : ∀ {d : Local.Index n} {l : SimplexCategoryᵒᵖ} (z : (s.toDiagram.obj d).obj l),
      t.Mem (((s.ι ≫ fieldBordMap v hv).app d).app l z) := fun z ↦
    z.2.imp (fun h ↦ ⟨h.1, fun p ↦ ⟨h.2 p, ((z.1.2 : TangentField E _).isAdmissible p).2⟩⟩)
      fun h ↦ ⟨h.1, fun p ↦ ⟨h.2 p, ((z.1.2 : TangentField E _).isAdmissible p).2⟩⟩
  have hall : ∀ {d : Local.Index n} {l : SimplexCategoryᵒᵖ}
      (z : ((Tower.pointSub hQ').toDiagram.obj d).obj l),
      (Sub.inter (Tower.pointSub hQ) (valueSub D T)).Mem
        ((((Tower.pointSub hQ').ι ≫ fieldBordMap v hv).app d).app l z) := fun z ↦
    ⟨z.2, fun p ↦ ((z.1.2 : TangentField E _).isAdmissible p).2⟩
  have hinj : ∀ {d : Local.Index n} {l : SimplexCategoryᵒᵖ},
      Function.Injective (((fieldBordMap v hv).app d).app l) :=
    fun {_ _} ↦ Opens.injective_forgetRestriction D T hT
  have : IsIso (Sub.lift (s.ι ≫ fieldBordMap v hv) t hst) := by
    refine Sub.isIso_lift _ _ hst (fun {d l} z z' he ↦ Subtype.ext (hinj he)) fun z hz ↦ ?_
    have hzT : (valueSub D T).Mem z :=
      hz.elim (fun h p ↦ (h.2 p).2) fun h p ↦ (h.2 p).2
    obtain ⟨y, rfl⟩ := Opens.exists_restriction D T hT z hzT
    exact ⟨⟨y, hz.imp (fun h ↦ ⟨h.1, fun p ↦ (h.2 p).1⟩) fun h ↦ ⟨h.1, fun p ↦ (h.2 p).1⟩⟩, rfl⟩
  have : IsIso (Sub.lift ((Tower.pointSub hQ').ι ≫ fieldBordMap v hv) _ hall) := by
    refine Sub.isIso_lift _ _ hall (fun {d l} z z' he ↦ Subtype.ext (hinj he)) fun z hz ↦ ?_
    obtain ⟨y, rfl⟩ := Opens.exists_restriction D T hT z hz.2
    exact ⟨⟨y, hz.1⟩, rfl⟩
  have h₀ : IsLocal (Sub.homOfLE hs) :=
    isLocal_union_valueSub_pointSub (D := E) hQ' (U := U) (V := V) hU hV
      (fun σ p _ ↦ hcov _ ((σ.str : TangentField E _).isAdmissible p).2) hs
  refine (Local.isLocal_of_isIso (Sub.lift (s.ι ≫ fieldBordMap v hv) t hst)).of_comp_left ?_
  have e : Sub.lift (s.ι ≫ fieldBordMap v hv) t hst ≫ Sub.homOfLE hle =
      Sub.homOfLE hs ≫ Sub.lift ((Tower.pointSub hQ').ι ≫ fieldBordMap v hv) _ hall := by
    ext d l z
    exact Subtype.ext rfl
  rw [e]
  exact h₀.comp (Local.isLocal_of_isIso
    (Sub.lift ((Tower.pointSub hQ').ι ≫ fieldBordMap v hv) _ hall))

end Inside

variable {L P X : Type} [TopologicalSpace L] [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]
  {R : FrameCondition n L} (hC : Tower.IsPointProperty (classProperty (P := P) R))
  {π : C(P, X)} (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)

/-- **Excision over a subset of the base.** The bordisms with classes satisfying the condition
over the traces of two open sets covering `T` include locally in those over `T`. -/
theorem isLocal_classesOverSub_cover_le {U V T : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hT : T ⊆ U ∪ V) :
    IsLocal (Sub.homOfLE (classesOverSub_cover_le hπ hC U V T)) := by
  let f := classBase (labelBase L π) (labelBase_smul hπ)
  exact isLocal_union_pointSub_inside hC (fun x ↦ f x ∈ T)
    (fun A x h ↦ (classBase_map (labelBase L π) (labelBase_smul hπ) A x).symm ▸ h)
    (U := fun x ↦ f x ∈ U) (V := fun x ↦ f x ∈ V) (hU.preimage f.continuous)
    (hV.preimage f.continuous) (fun _ h ↦ hT h) (classesOverSub_cover_le hπ hC U V T)

end CobordismProgram
