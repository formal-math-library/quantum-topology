import Canon.CobordismLow.Structured.Proofs.Frames.MapPointFamily
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ClassMaps
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.DeformSub

/-!
# Equivariant homotopies on classes of points, labels and frames

An equivariant homotopy of a space of points moves the classes and keeps every condition stable
under rotations, so it gives homotopies inside the bordisms with classes satisfying one.

## Main definitions

* `CobordismProgram.classValueFamily H hH`: the family of maps of values.

## Main results

* `CobordismProgram.classProperty_deformValue`: conditions are kept.
* `CobordismProgram.homotopyClass_eq_id_classFamily`: self maps at time one.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord fieldBordMap value valueSub atTime deformValue)
open scoped unitInterval

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {L P : Type} [TopologicalSpace L] [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]
  (H : C(I × P, P)) (hH : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) p, H (t, g • p) = g • H (t, p))

variable (L) in
/-- The homotopy of points, next to the labels. -/
def labelHomotopy : C(I × (P × L), P × L) :=
  ⟨fun q ↦ (H (q.1, q.2.1), q.2.2),
    (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩

variable (L) in
/-- The family of maps of classes of points, labels and frames. -/
def classValueFamily :
    C(I × (labelledClassType (n := n) P L).Value, (labelledClassType (n := n) P L).Value) :=
  mapPointFamily (labelHomotopy L H) fun t g x ↦ Prod.ext (hH t g x.1) rfl

/-- It keeps classes admissible. -/
theorem isAdmissible_classValueFamily (t : I) (W : Submodule ℝ (Canon.Bordism.Ambient n))
    (x : (labelledClassType (n := n) P L).Value)
    (h : (labelledClassType (n := n) P L).IsAdmissible W x) :
    (labelledClassType (n := n) P L).IsAdmissible W (atTime (classValueFamily L H hH) t x) :=
  isAdmissible_mapPoint (familyAt (labelHomotopy L H) t) (fun g x ↦ Prod.ext (hH t g x.1) rfl) W x h

variable {R : FrameCondition n L} (hR : IsRotationStable R)

include hR in
/-- A stable condition does not see the homotopy. -/
theorem classProperty_deformValue {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (u : C(Canon.TopologicalSimplex a.len, I))
    (τ : StructuredFamily (fieldStructure (labelledClassType P L)) m k a) (p : τ.family.total) :
    classProperty R
        (deformValue (classValueFamily L H hH) (isAdmissible_classValueFamily H hH) u τ) p ↔
      classProperty R τ p := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep (value τ p)
  rw [classProperty_iff_rep hR τ p z hz.symm]
  exact classProperty_iff_rep hR
    (deformValue (classValueFamily L H hH) (isAdmissible_classValueFamily H hH) u τ) p
    ((H (u p.1.2, z.1.1), z.1.2), z.2)
    (congrArg (fun y ↦ classValueFamily L H hH (u p.1.2, y)) hz.symm)

include hR in
/-- **Homotopies inside a class.** When the homotopy starts at the identity and keeps a property of
the values, a self map of the bordisms with the condition and the property which is the map at
time one is homotopic to the identity. -/
theorem homotopyClass_eq_id_classFamily (hC : Tower.IsPointProperty (classProperty (P := P) R))
    (hH₀ : ∀ p, H (0, p) = p) (W : (labelledClassType (n := n) P L).Value → Prop)
    (hW : ∀ t x, W x → W (atTime (classValueFamily L H hH) t x)) (d : Local.Index n)
    (r : (Local.Sub.inter (Tower.pointSub hC) (valueSub _ W)).toDiagram.obj d ⟶
      (Local.Sub.inter (Tower.pointSub hC) (valueSub _ W)).toDiagram.obj d)
    (hr : r ≫ (Local.Sub.inter (Tower.pointSub hC) (valueSub _ W)).ι.app d =
      (Local.Sub.inter (Tower.pointSub hC) (valueSub _ W)).ι.app d ≫
        (fieldBordMap (atTime (classValueFamily L H hH) 1)
          (isAdmissible_classValueFamily H hH 1)).app d) :
    HomotopyClass.mk r = HomotopyClass.mk (𝟙 _) :=
  homotopyClass_eq_id_of_deformValue (Local.Sub.inter (Tower.pointSub hC) (valueSub _ W))
    (classValueFamily L H hH)
    (isAdmissible_classValueFamily H hH)
    (fun x ↦ Quotient.inductionOn x fun z ↦
      congrArg (Quotient.mk _) (Prod.ext (Prod.ext (hH₀ z.1.1) rfl) rfl))
    (fun z hz u ↦ ⟨fun p ↦ (classProperty_deformValue H hH hR u z p).2 (hz.1 p),
      fun p ↦ hW _ _ (hz.2 p)⟩)
    d r hr

end CobordismProgram
