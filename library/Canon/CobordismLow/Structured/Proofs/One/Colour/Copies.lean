import Canon.CobordismLow.Structured.Proofs.One.Colour.Basic

/-!
# Framed bordisms as bordisms of one colour

A colour makes a framing into a tangential structure. When the colours are discrete and `u` is a
section of the orbits, every class of a colour and a vector has exactly one representative with
colour on the section, so a tangential structure is a framing together with a locally constant
index of the section.

## Main definitions

* `CobordismLow.DimensionOne.colourι s`: the copy of the framed bordisms of colour `s`.
* `CobordismLow.DimensionOne.colourIndex hu`, `normalVec hu`: the index and the vectors of a class.
* `CobordismLow.DimensionOne.framedField hu`: the framed family of the normalised vectors.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open Canon (frameSMul frameSMul_one frameSMul_mul)

namespace CobordismLow.DimensionOne

open Local

variable {S S' : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) S] [TopologicalSpace S]
  [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) S]
  [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) S'] [TopologicalSpace S']
  [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) S']

/-- A framed family as a family of one colour. -/
noncomputable def colourField {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} (s : S)
    (σ : StructuredFamily (framingStructure 1) m k a) :
    StructuredFamily (fieldStructure (structureClassType 1 S)) m k a :=
  ⟨σ.family,
    (TangentialStructure.ofFraming (ContinuousMap.const _ s) σ.str).toTangentField⟩

/-- The framed bordisms of one colour. -/
noncomputable def colourMap (s : S) : contBord ⟶ fieldBord (structureClassType 1 S) where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ colourField s σ
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The copy of the framed bordisms without compact pieces of one colour. -/
noncomputable def colourι (s : S) : openBord ⟶ openFieldBord (structureClassType 1 S) :=
  Local.Sub.lift (openBordι ≫ colourMap s) _ fun z ↦ z.2

/-- A change of colours carries the copy of a colour to that of its image. -/
theorem colourι_mapOpenColour (s : S) (c : S →[Matrix.orthogonalGroup (Fin 1) ℝ] S')
    (hc : Continuous c) :
    colourι s ≫ mapOpenColour c hc = colourι (c s) :=
  rfl

/-- Changing the framing and the colour by the same isometry changes nothing. -/
theorem colourField_changeBy {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (g : Matrix.orthogonalGroup (Fin 1) ℝ) (s : S)
    (σ : StructuredFamily (framingStructure 1) m k a) :
    colourField (g • s) ⟨σ.family, Framing.changeBy (ContinuousMap.const _ g) σ.str⟩ =
      colourField s σ :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Eq.symm (Quotient.sound
    (s := structureClassSetoid (n := 1) S) ⟨g, rfl, rfl⟩)

section Normal

variable [DiscreteTopology S] {J : Type} {u : J → S}
  (hu : Function.Bijective fun x : (Matrix.orthogonalGroup (Fin 1) ℝ) × J ↦ x.1 • u x.2)

/-- The isometry and the index of a colour along a section. -/
noncomputable def sectionCoord (s : S) : (Matrix.orthogonalGroup (Fin 1) ℝ) × J :=
  (Equiv.ofBijective _ hu).symm s

omit [TopologicalSpace S] [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) S]
  [DiscreteTopology S] in
/-- A colour is its isometry applied to its point of the section. -/
theorem sectionCoord_spec (s : S) : (sectionCoord hu s).1 • u (sectionCoord hu s).2 = s :=
  (Equiv.ofBijective _ hu).apply_symm_apply s

omit [TopologicalSpace S] [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) S]
  [DiscreteTopology S] in
/-- The coordinates of a translate of a colour. -/
theorem sectionCoord_smul (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) (s : S) :
    sectionCoord hu (g • s) = (g * (sectionCoord hu s).1, (sectionCoord hu s).2) := by
  refine hu.1 ?_
  change _ • u _ = (g * _) • u _
  rw [sectionCoord_spec, mul_smul, sectionCoord_spec]

omit [TopologicalSpace S] [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) S]
  [DiscreteTopology S] in
/-- The coordinates of a point of the section. -/
theorem sectionCoord_section (j : J) : sectionCoord hu (u j) = (1, j) :=
  hu.1 ((sectionCoord_spec hu _).trans (one_smul (Matrix.orthogonalGroup (Fin 1) ℝ) _).symm)

/-- The index of a class of a colour and a vector. -/
noncomputable def colourIndex : (structureClassType 1 S).Value → J :=
  Quotient.lift (fun x : S × (Fin 1 → Canon.Bordism.Ambient 1) ↦ (sectionCoord hu x.1).2)
    fun x y ⟨g, h₁, _⟩ ↦ by simp [← h₁, sectionCoord_smul]

/-- The vector of the representative of a class with colour on the section. -/
noncomputable def normalVec :
    (structureClassType 1 S).Value → Fin 1 → Canon.Bordism.Ambient 1 :=
  Quotient.lift (fun x : S × (Fin 1 → Canon.Bordism.Ambient 1) ↦
      frameSMul ((sectionCoord hu x.1).1)⁻¹ x.2)
    fun x y ⟨g, h₁, h₂⟩ ↦ by
      simp [← h₁, ← h₂, sectionCoord_smul, ← frameSMul_mul]

omit [DiscreteTopology S] in
/-- Every class has its representative on the section. -/
theorem mk_normalVec (v : (structureClassType 1 S).Value) :
    Quotient.mk (structureClassSetoid (n := 1) S) (u (colourIndex hu v), normalVec hu v) = v := by
  induction v using Quotient.inductionOn with | _ x =>
  refine Quotient.sound ⟨(sectionCoord hu x.1).1, sectionCoord_spec hu x.1, ?_⟩
  change frameSMul _ (frameSMul _ x.2) = x.2
  rw [← frameSMul_mul, mul_inv_cancel, frameSMul_one]

omit [DiscreteTopology S] in
/-- The index of a representative on the section. -/
theorem colourIndex_mk (j : J) (v : Fin 1 → Canon.Bordism.Ambient 1) :
    colourIndex hu (Quotient.mk (structureClassSetoid (n := 1) S) (u j, v)) = j :=
  congrArg Prod.snd (sectionCoord_section hu j)

omit [DiscreteTopology S] in
/-- The vector of a representative on the section. -/
theorem normalVec_mk (j : J) (v : Fin 1 → Canon.Bordism.Ambient 1) :
    normalVec hu (Quotient.mk (structureClassSetoid (n := 1) S) (u j, v)) = v := by
  change frameSMul (sectionCoord hu (u j)).1⁻¹ v = v
  rw [sectionCoord_section, inv_one, frameSMul_one]

/-- The index is locally constant. -/
theorem isLocallyConstant_colourIndex : IsLocallyConstant (colourIndex hu) := fun A ↦
  (isOpenQuotientMap_class (n := 1) (P := S)).isQuotientMap.isOpen_preimage.1
    ((isOpen_discrete ((fun s ↦ (sectionCoord hu s).2) ⁻¹' A)).preimage continuous_fst)

/-- The normalised vector is continuous. -/
theorem continuous_normalVec : Continuous (normalVec hu) := by
  refine (isOpenQuotientMap_class (n := 1) (P := S)).continuous_comp_iff.1
    (continuous_prod_of_discrete_left.2 fun s ↦ ?_)
  change Continuous fun v : Fin 1 → Canon.Bordism.Ambient 1 ↦ frameSMul _ v
  refine continuous_pi fun i ↦ ?_
  simp only [frameSMul]
  fun_prop

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- The framing of the normalised vectors of a tangential structure. -/
noncomputable def normalFraming {T : Set (Point 1 a.len)}
    (φ : TangentField (structureClassType 1 S) T) : Framing T where
  vec p := normalVec hu (φ.value p)
  continuous_vec := (continuous_normalVec hu).comp φ.continuous_value
  linearIndependent p := (φ.isAdmissible p _ _ (mk_normalVec hu (φ.value p)).symm).1
  span_eq p := (φ.isAdmissible p _ _ (mk_normalVec hu (φ.value p)).symm).2

/-- The framed family of the normalised vectors. -/
noncomputable def framedField
    (σ : StructuredFamily (fieldStructure (structureClassType 1 S)) m k a) :
    StructuredFamily (framingStructure 1) m k a :=
  ⟨σ.family, normalFraming hu σ.str⟩

/-- The framing of a family of one colour on the section is recovered. -/
theorem framedField_colourField (j : J) (σ : StructuredFamily (framingStructure 1) m k a) :
    framedField hu (colourField (u j) σ) = σ := by
  obtain ⟨F, φ⟩ := σ
  exact congrArg (Sigma.mk F) (Framing.ext (funext fun p ↦ normalVec_mk hu j _))

/-- A tangential structure of one index is the copy of its normalised framing. -/
theorem colourField_framedField
    (σ : StructuredFamily (fieldStructure (structureClassType 1 S)) m k a) (j : J)
    (h : ∀ p, colourIndex hu (TangentField.value (D := structureClassType 1 S) σ.str p) = j) :
    colourField (u j) (framedField hu σ) = σ :=
  StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦
    Eq.trans (congrArg (fun i ↦ Quotient.mk (structureClassSetoid (n := 1) S) (u i, _))
      (h ⟨p, hp⟩).symm) (mk_normalVec hu _)

end Normal

end CobordismLow.DimensionOne
