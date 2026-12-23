import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ClassProperty
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.RotateLabels
import Canon.Lemmas.CobordismLow.Equivariant.StableSubcomplex

/-!
# Labelled bordisms of a class and points modulo the orthogonal group

A class of labelled bordisms cut out by a condition on frames which rotations keep is stable under
the simplices of the orthogonal group.  With a simplex of a space `P` with an action of the group
a member gives a bordism with classes of a point, a label and a frame, unchanged by rotating both,
so there is a map out of the orbits into the bordisms with classes satisfying the condition.

## Main definitions

* `CobordismProgram.classPair u σ`: a labelled family with a family of points, as classes.
* `CobordismProgram.frameSubModObj`: the action on the class of labelled bordisms.
* `CobordismProgram.labelledOrbits`, `labelledFieldMap`: the orbits and their map.
* `CobordismProgram.classWholeMap`: that map into the bordisms satisfying the condition.

## Main results

* `CobordismProgram.classProperty_classPair`: the condition for the pair is that for the family.
* `CobordismProgram.mem_pointSub_labelledFieldMap`: the map lands in the class.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open HigherBord CobordismLow CobordismGeneral
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismProgram

attribute [local instance] labelledModObj labelledIsModHom

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {L P : Type}
  [TopologicalSpace L] [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]

/-- A labelled family with a family of points, as a family with classes. -/
def classPair (u : C(Canon.TopologicalSimplex a.len, P))
    (σ : StructuredFamily (fieldStructure (labelType n L)) m k a) :
    StructuredFamily (fieldStructure (labelledClassType P L)) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ Quotient.mk _ ((u p.1.2, (value σ p).2), (value σ p).1)
    continuous_value := by
      have hv : Continuous fun p : σ.family.total ↦ value σ p :=
        (σ.str : TangentField (labelType n L) σ.family.total).continuous_value
      exact continuous_quotient_mk'.comp ((((u.continuous.comp
        (continuous_snd.comp continuous_subtype_val))).prodMk hv.snd).prodMk hv.fst)
    isAdmissible := fun p u' v' h ↦ by
      obtain ⟨g, -, rfl⟩ := Quotient.exact h
      obtain ⟨hli, hmem⟩ :=
        (σ.str : TangentField (labelType n L) σ.family.total).isAdmissible p
      refine ⟨?_, (span_range_frameSMul _ _).trans ?_⟩
      · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul,
          ← Set.finrank]
        exact linearIndependent_iff_card_eq_finrank_span.1 hli
      · obtain ⟨hrank, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.2 (range_subset_iff.2 hmem)) ?_
        exact (finrank_span_eq_card hli).trans ((Fintype.card_fin n).trans hrank.symm) } :
    TangentField (labelledClassType P L) σ.family.total)⟩

/-- Moving the points and the labelled frames by the same matrices changes nothing. -/
theorem classPair_rotateField
    (g : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (u : C(Canon.TopologicalSimplex a.len, P))
    (σ : StructuredFamily (fieldStructure (labelType n L)) m k a) :
    classPair ⟨fun s ↦ g s • u s, g.continuous.smul u.continuous⟩ (rotateField g σ) =
      classPair u σ :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦
    (Quotient.sound (s := structureClassSetoid (P × L)) ⟨g p.2, rfl, rfl⟩).symm

/-- Families of classes from points are reindexed with the family of points pulled back. -/
theorem classPair_reindex (u : C(Canon.TopologicalSimplex b.len, P))
    (σ : StructuredFamily (fieldStructure (labelType n L)) m k b) (φ : Fin m → Option (Fin m'))
    (r : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (classPair u σ).reindex φ r f =
      classPair (u.comp (Canon.TopologicalSimplex.map f)) (σ.reindex φ r f) :=
  rfl

variable {R : FrameCondition n L} (hR : IsRotationStable R)

include hR in
/-- A stable condition holds for the pair exactly when it holds for the labelled family. -/
theorem classProperty_classPair (u : C(Canon.TopologicalSimplex a.len, P))
    (σ : StructuredFamily (fieldStructure (labelType n L)) m k a) (p : σ.family.total) :
    classProperty R (classPair u σ) p ↔ frameProperty R σ p :=
  classProperty_iff_rep hR (classPair u σ) p ((u p.1.2, (value σ p).2), (value σ p).1) rfl

variable (hF : Tower.IsPointProperty (frameProperty R))

include hR in
/-- The class of labelled bordisms is stable under rotations. -/
theorem isStable_pointSub (d : Local.Index n) :
    IsStable (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) ((Tower.pointSub hF).set d) :=
  fun _ g _ hσ p ↦ hR _ p (stdRestrict g p.1.2) _ _ (hσ p)

/-- The action on the class of labelled bordisms. -/
abbrev frameSubModObj (d : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((Tower.pointSub hF).toDiagram.obj d) :=
  (isStable_pointSub hR hF d).modObj

/-- The maps of the class of labelled bordisms are equivariant. -/
theorem frameSubIsModHom (d d' : Local.Index n) (f : d ⟶ d') :
    letI := frameSubModObj hR hF
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((Tower.pointSub hF).toDiagram.map f) :=
  letI := frameSubModObj hR hF
  (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ _ _).2 fun c g x ↦
    Subtype.ext ((isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ _
      ((fieldBord (labelType n L)).map f)).1 inferInstance c g x.1)

variable (P) in
/-- The orbits of the pairs of a member of the class and a point. -/
def labelledOrbits : Local.Diagram n :=
  letI := frameSubModObj hR hF
  haveI := frameSubIsModHom hR hF
  PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (Tower.pointSub hF).toDiagram
    (extComplex P)

variable (P) in
/-- The pairing of the members of the class with points into bordisms with classes. -/
def labelledPairing (d : Local.Index n) :
    (Tower.pointSub hF).toDiagram.obj d ⊗ extComplex P ⟶
      (fieldBord (labelledClassType P L)).obj d where
  app c := ↾fun z ↦ classPair (a := c.unop) (stdRestrict z.2) z.1.1
  naturality c c' f := by
    ext z
    exact (congrArg (fun w ↦ classPair (a := c'.unop) w
      (((fieldBord (labelType n L)).obj d).map f z.1.1 :
        StructuredFamily (fieldStructure (labelType n L)) _ _ _))
      (stdRestrict_map z.2 f.unop)).trans
        (classPair_reindex (stdRestrict z.2) z.1.1 some (fun _ ↦ OrderHom.id) f.unop).symm

variable (P) in
/-- The pairing is natural in the indices. -/
theorem labelledPairing_natural (d d' : Local.Index n) (f : d ⟶ d') :
    (Tower.pointSub hF).toDiagram.map f ▷ _ ≫ labelledPairing P hF d' =
      labelledPairing P hF d ≫ (fieldBord (labelledClassType P L)).map f := by
  ext c z
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  refine congrArg (Quotient.mk _) (Prod.ext (Prod.ext (congrArg (stdRestrict z.2) ?_) rfl) rfl)
  show p.2 = Canon.TopologicalSimplex.map (𝟙 c.unop) (Canon.TopologicalSimplex.map (𝟙 c.unop) p.2)
  simp

variable (P) in
/-- The pairing does not change when bordisms and points are moved by the same matrices. -/
theorem labelledPairing_invariant (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (g : (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (x : ((Tower.pointSub hF).toDiagram.obj d).obj c) (u : (extComplex P).obj c) :
    letI := frameSubModObj hR hF
    (labelledPairing P hF d).app c
        (smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ g x,
          smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ g u) =
      (labelledPairing P hF d).app c (x, u) :=
  classPair_rotateField (a := c.unop) (stdRestrict g) (stdRestrict u) x.1

variable (P) in
/-- A point turns a member of the class into a bordism with classes: the map out of the orbits. -/
def labelledFieldMap : labelledOrbits P hR hF ⟶ fieldBord (labelledClassType P L) :=
  letI := frameSubModObj hR hF
  haveI := frameSubIsModHom hR hF
  PairOrbit.desc (labelledPairing P hF) (labelledPairing_natural P hF)
    (labelledPairing_invariant P hR hF)

variable (P) in
/-- The map lands in the bordisms with classes satisfying the condition. -/
theorem mem_pointSub_labelledFieldMap (hC : Tower.IsPointProperty (classProperty (P := P) R))
    {d : Local.Index n} {c : SimplexCategoryᵒᵖ} (z : ((labelledOrbits P hR hF).obj d).obj c) :
    (Tower.pointSub hC).Mem (((labelledFieldMap P hR hF).app d).app c z) := by
  induction z using Quot.ind with
  | _ w => exact fun p ↦ (classProperty_classPair hR _ _ p).2 (w.1.2 p)

/-- The map of the orbits into the bordisms with classes satisfying the condition. -/
def classWholeMap (hC : Tower.IsPointProperty (classProperty (P := P) R)) :
    labelledOrbits P hR hF ⟶ (Tower.pointSub hC).toDiagram :=
  Local.Sub.lift (labelledFieldMap P hR hF) (Tower.pointSub hC)
    (mem_pointSub_labelledFieldMap P hR hF hC)

end CobordismProgram
