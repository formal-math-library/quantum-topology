import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismLow.Structured.Proofs.Frames.Restrict
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ClassProperty

/-!
# Maps of points on classes of points, labels and frames

An equivariant map of spaces of points moves classes, keeps admissibility and keeps every
condition stable under rotations, which does not see the point.  An equivariant embedding embeds
the classes, and the bordisms with classes in its image satisfying a condition come from it.

## Main definitions

* `CobordismProgram.classValueMap c hc`: the map of values.

## Main results

* `CobordismProgram.isEmbedding_mapPoint`: classes along an equivariant embedding.
* `CobordismProgram.classProperty_mapValue`: conditions are kept.
* `CobordismProgram.isIso_classLift`: the bordisms in the image.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology CobordismLow
open CobordismLow.Opens (fieldBord fieldBordMap mapValue value valueSub)

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {L P P' : Type} [TopologicalSpace L] [TopologicalSpace P] [TopologicalSpace P']
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P']
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P']

/-- An equivariant embedding of spaces of points embeds their classes. -/
theorem isEmbedding_mapPoint {c : C(P, P')}
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) x, c (g • x) = g • c x) (he : IsEmbedding c) :
    IsEmbedding (mapPoint (n := n) c hc) := by
  have hinj := mapPoint_injective hc he.injective
  refine ⟨⟨le_antisymm (mapPoint c hc).continuous.le_induced fun U hU ↦ ?_⟩, hinj⟩
  obtain ⟨O, hO, hOU⟩ := (he.isInducing.prodMap
    (IsInducing.id (X := Fin n → Canon.Bordism.Ambient n))).isOpen_iff.1
    (hU.preimage continuous_quotient_mk')
  refine ⟨Quotient.mk (structureClassSetoid P') '' O, isOpenQuotientMap_class.isOpenMap O hO, ?_⟩
  ext x
  induction x using Quotient.inductionOn with | _ z =>
  constructor
  · rintro ⟨o, ho, hoz⟩
    obtain ⟨g, h₁, h₂⟩ := Quotient.exact hoz.symm
    have ho' : o = Prod.map c id (g • z.1, frameSMul g z.2) :=
      Prod.ext (h₁.symm.trans (hc g z.1).symm) h₂.symm
    rw [ho'] at ho
    have hU' : Quotient.mk (structureClassSetoid P) (g • z.1, frameSMul g z.2) ∈ U :=
      (Set.ext_iff.1 hOU (g • z.1, frameSMul g z.2)).1 ho
    rwa [← Quotient.sound (s := structureClassSetoid P)
      (show (structureClassSetoid P).r z (g • z.1, frameSMul g z.2) from ⟨g, rfl, rfl⟩)] at hU'
  · intro hz
    exact ⟨_, (Set.ext_iff.1 hOU z).2 hz, rfl⟩

variable [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L] (c : C(P, P'))
  (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) x, c (g • x) = g • c x)

variable (L) in
/-- An equivariant map of points, next to the labels. -/
def labelPointMap : C(P × L, P' × L) :=
  ⟨Prod.map c id, c.continuous.prodMap continuous_id⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P']
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L] in
include hc in
/-- It is equivariant. -/
theorem labelPointMap_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (x : P × L) :
    labelPointMap L c (g • x) = g • labelPointMap L c x :=
  Prod.ext (hc g x.1) rfl

variable (L) in
/-- The map of classes of points, labels and frames. -/
def classValueMap :
    C((labelledClassType (n := n) P L).Value, (labelledClassType (n := n) P' L).Value) :=
  mapPoint (labelPointMap L c) (labelPointMap_smul c hc)

/-- It keeps classes admissible. -/
theorem isAdmissible_classValueMap (W : Submodule ℝ (Canon.Bordism.Ambient n))
    (x : (labelledClassType (n := n) P L).Value)
    (h : (labelledClassType (n := n) P L).IsAdmissible W x) :
    (labelledClassType (n := n) P' L).IsAdmissible W (classValueMap L c hc x) :=
  isAdmissible_mapPoint _ (labelPointMap_smul c hc) W x h

/-- Classes with an admissible image are admissible. -/
theorem isAdmissible_of_classValueMap (W : Submodule ℝ (Canon.Bordism.Ambient n))
    (x : (labelledClassType (n := n) P L).Value)
    (h : (labelledClassType (n := n) P' L).IsAdmissible W (classValueMap L c hc x)) :
    (labelledClassType (n := n) P L).IsAdmissible W x := fun u w e ↦
  h (labelPointMap L c u) w (congrArg (classValueMap L c hc) e)

variable {R : FrameCondition n L} (hR : IsRotationStable R)

include hR in
/-- A stable condition does not see the points. -/
theorem classProperty_mapValue {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (labelledClassType P L)) m k a)
    (h : ∀ p : σ.family.total, (labelledClassType (n := n) P' L).IsAdmissible
      (verticalTangent σ.family.total p.1) (classValueMap L c hc (value σ p)))
    (p : σ.family.total) :
    classProperty R (mapValue (classValueMap L c hc) σ h) p ↔ classProperty R σ p := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep (value σ p)
  rw [classProperty_iff_rep hR σ p z hz.symm]
  exact classProperty_iff_rep hR (mapValue (classValueMap L c hc) σ h) p
    (labelPointMap L c z.1, z.2) (congrArg (classValueMap L c hc) hz.symm)

variable (hC : Tower.IsPointProperty (classProperty (P := P) R))
  (hC' : Tower.IsPointProperty (classProperty (P := P') R))
  (W : (labelledClassType (n := n) P' L).Value → Prop)

include hR in
/-- The bordisms with classes in a set pulled back map to those with classes in it. -/
theorem mem_inter_classValueMap {d : Local.Index n} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.Sub.inter (Tower.pointSub hC)
      (valueSub _ fun x ↦ W (classValueMap L c hc x))).toDiagram.obj d).obj l) :
    (Local.Sub.inter (Tower.pointSub hC') (valueSub _ W)).Mem
      ((((Local.Sub.inter (Tower.pointSub hC)
        (valueSub _ fun x ↦ W (classValueMap L c hc x))).ι ≫
        fieldBordMap (classValueMap L c hc) (isAdmissible_classValueMap c hc)).app d).app l z) :=
  ⟨fun p ↦ (classProperty_mapValue c hc hR _ _ p).2 (z.2.1 p), z.2.2⟩

/-- The map between the bordisms with the condition and classes in a set. -/
def classLift : (Local.Sub.inter (Tower.pointSub hC)
      (valueSub _ fun x ↦ W (classValueMap L c hc x))).toDiagram ⟶
    (Local.Sub.inter (Tower.pointSub hC') (valueSub _ W)).toDiagram :=
  Local.Sub.lift _ _ (mem_inter_classValueMap c hc hR hC hC' W)

/-- **Bordisms in the image.** Along an embedding, the bordisms with the condition and classes in a
set inside the image come uniquely from bordisms with the condition and classes in the preimage. -/
theorem isIso_classLift (he : IsEmbedding c) (hW : ∀ y, W y → y ∈ range (classValueMap L c hc)) :
    IsIso (classLift c hc hR hC hC' W) := by
  have hev : IsEmbedding (classValueMap L c hc) :=
    isEmbedding_mapPoint (c := labelPointMap L c) _ (he.prodMap IsEmbedding.id)
  refine Local.Sub.isIso_lift _ _ (mem_inter_classValueMap c hc hR hC hC' W) (fun {d l} z z' h ↦ ?_)
    fun {d l} w hw ↦ ?_
  · exact Subtype.ext (Opens.fieldBordMap_injective (classValueMap L c hc)
      (isAdmissible_classValueMap c hc) hev.injective h)
  · let σ : StructuredFamily (fieldStructure (labelledClassType P' L)) _ _ _ := w
    let φ : TangentField (labelledClassType P' L) σ.family.total := σ.str
    choose x hx using fun p : σ.family.total ↦ hW _ (hw.2 p)
    let ψ : TangentField (labelledClassType (n := n) P L) σ.family.total :=
      { value := x
        continuous_value := hev.isInducing.continuous_iff.2
          (φ.continuous_value.congr fun p ↦ (hx p).symm)
        isAdmissible := fun p ↦ isAdmissible_of_classValueMap c hc _ _
          (by rw [hx p]; exact φ.isAdmissible p) }
    let τ : StructuredFamily (fieldStructure (labelledClassType (n := n) P L)) _ _ _ :=
      ⟨σ.family, ψ⟩
    have hτ : ∀ p : τ.family.total, (labelledClassType (n := n) P' L).IsAdmissible
        (verticalTangent τ.family.total p.1) (classValueMap L c hc (value τ p)) :=
      fun p ↦ isAdmissible_classValueMap c hc _ _ (ψ.isAdmissible p)
    have e : mapValue (classValueMap L c hc) τ hτ = σ :=
      StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ hx _
    have hall : ∀ q : (mapValue (classValueMap L c hc) τ hτ).family.total,
        classProperty R (mapValue (classValueMap L c hc) τ hτ) q := by
      rw [e]
      exact hw.1
    refine ⟨⟨τ, fun p ↦ ?_, fun p ↦ ?_⟩, e⟩
    · exact (classProperty_mapValue c hc hR τ hτ p).1 (hall p)
    · show W (classValueMap L c hc (x p))
      rw [hx p]
      exact hw.2 p

end CobordismProgram
