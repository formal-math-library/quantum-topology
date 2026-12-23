import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Classes of frames over the orthogonal group

For the frames of a point, which are the orthogonal group itself, a class of a group element and
a tuple of vectors is the same as a tuple of vectors, so fields of such classes are framings.

## Main definitions

* `CobordismLow.frameOfClass`: the tuple of vectors of a class.
* `CobordismLow.ofFramingRegular n`: framed bordisms as bordisms with fields of classes.

## Main results

* `CobordismLow.isIso_ofFramingRegular`: it is an isomorphism.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism

namespace CobordismLow

variable {n : ℕ}

/-- The tuple of vectors of a class of an orthogonal matrix and a tuple: the tuple moved back by
the matrix. -/
noncomputable def frameOfClass :
    Quotient (structureClassSetoid (n := n) (Matrix.orthogonalGroup (Fin n) ℝ)) → Fin n →
        Canon.Bordism.Ambient n :=
  Quotient.lift (fun x ↦ frameSMul x.1⁻¹ x.2) fun x y ⟨g, h₁, h₂⟩ ↦ by
    rw [← h₁, ← h₂, ← frameSMul_mul, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel,
      mul_one]

/-- The class of a tuple at the unit gives the tuple back. -/
theorem frameOfClass_mk_one (v : Fin n → Canon.Bordism.Ambient n) :
    frameOfClass (Quotient.mk (structureClassSetoid (Matrix.orthogonalGroup (Fin n) ℝ)) (1, v)) = v
        := by
  show frameSMul (1⁻¹ : (Matrix.orthogonalGroup (Fin n) ℝ)) v = v
  rw [inv_one, frameSMul_one]

/-- Every class is that of its tuple at the unit. -/
theorem mk_one_frameOfClass (c : Quotient (structureClassSetoid (n := n)
    (Matrix.orthogonalGroup (Fin n) ℝ))) :
    Quotient.mk (structureClassSetoid (Matrix.orthogonalGroup (Fin n) ℝ)) (1, frameOfClass c) = c :=
        by
  induction c using Quotient.inductionOn with
  | _ x => exact (Quotient.sound (s := structureClassSetoid (Matrix.orthogonalGroup (Fin n) ℝ))
      ⟨x.1⁻¹, inv_mul_cancel _, rfl⟩).symm

/-- The tuple depends continuously on the class. -/
theorem continuous_frameOfClass : Continuous (frameOfClass (n := n)) := by
  refine continuous_quot_lift _ (continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦ ?_)
  exact ((continuous_id.matrix_elem j i).comp (continuous_subtype_val.comp
    (continuous_inv.comp continuous_fst))).smul ((continuous_apply i).comp continuous_snd)

variable (n) in
/-- A framed bordism is a bordism with the classes of its framing at the unit. -/
noncomputable def ofFramingRegular :
    PBordFr n ⟶ StructuredFamily.gammaSpace (fieldStructure (structureClassType n
        (Matrix.orthogonalGroup (Fin n) ℝ))) where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ ⟨σ.family, TangentialStructure.toTangentField
        (TangentialStructure.ofFraming (ContinuousMap.const _ 1) σ.str)⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- Framed bordisms are the bordisms with fields of classes over the orthogonal group. -/
theorem isIso_ofFramingRegular : IsIso (ofFramingRegular n) := by
  have : ∀ A, IsIso ((ofFramingRegular n).app A) := fun A ↦ by
    have : ∀ L, IsIso (((ofFramingRegular n).app A).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨σ, φ⟩ := x
        obtain ⟨σ', φ'⟩ := y
        obtain rfl : σ = σ' := congrArg Sigma.fst h
        refine congrArg (Sigma.mk σ) (Framing.ext (funext fun p ↦ ?_))
        exact (frameOfClass_mk_one _).symm.trans ((congrArg frameOfClass
          (StructuredFamily.value_congr h p.2 p.2)).trans (frameOfClass_mk_one _))
      · let τ : StructuredFamily (fieldStructure (structureClassType n
            (Matrix.orthogonalGroup (Fin n) ℝ))) A.1.card
          (fun i ↦ (A.2.unop i).len) L.unop := x
        let φ : TangentField (structureClassType n (Matrix.orthogonalGroup (Fin n) ℝ))
            τ.family.total := τ.str
        have hb := fun p ↦
          φ.isAdmissible p 1 (frameOfClass (φ.value p)) (mk_one_frameOfClass _).symm
        exact ⟨⟨τ.family, ⟨fun p ↦ frameOfClass (φ.value p),
          continuous_frameOfClass.comp φ.continuous_value, fun p ↦ (hb p).1, fun p ↦ (hb p).2⟩⟩,
          StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ mk_one_frameOfClass _⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismLow
