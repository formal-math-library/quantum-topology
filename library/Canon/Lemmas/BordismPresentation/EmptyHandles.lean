import Canon.BordismPresentation.Generators

/-!
# Handle attachments without points

Between surfaces without points the mapping cylinders are folded products.

## Main results

* `BordismPresentation.areFoldedHandles_empty`
-/

namespace BordismPresentation

open CategoryTheory Bicategory BordismB

open scoped Manifold ContDiff

noncomputable section

variable {X Y : ClosedOrientedManifold 1}

/-- On surfaces with no points the mapping cylinder is a folded product of either kind. -/
theorem isFold_empty {P : BordismB X Y} {Q : BordismB Y X} [IsEmpty X.carrier] [IsEmpty Y.carrier]
    [IsEmpty P.carrier] [IsEmpty Q.carrier] (R : Q.carrier → P.carrier)
    (f : CollarDiffeo (cylinder X) (glue P Q)) (g : CollarDiffeo (glue P Q) (cylinder X)) :
    IsFoldUnit P Q R (TwoBordism.Class.ofDiffeo f) ∧
      IsFoldCounit P Q R (TwoBordism.Class.ofDiffeo g) := by
  have h₁ : IsEmpty (glue P Q).carrier :=
    ⟨fun p => by rcases glue_cases P Q p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> exact isEmptyElim a⟩
  have h₂ : IsEmpty (cylinder X).carrier :=
    ⟨fun p => isEmptyElim (cylinderDiffeomorph X p).2⟩
  let W := TwoBordism.mappingCylinder f.toDiffeomorph f.preserves f.inCollar f.outCollar
  let V := TwoBordism.mappingCylinder g.toDiffeomorph g.preserves g.inCollar g.outCollar
  have hW : IsEmpty W.carrier := inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × (cylinder X).carrier))
  have hV : IsEmpty V.carrier := inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × (glue P Q).carrier))
  constructor
  · exact ⟨W, fun z => isEmptyElim z.2, rfl, ⟨continuousOn_of_forall_continuousAt
      fun z _ => isEmptyElim z.2, ⟨fun z _ => isEmptyElim z.2, fun z _ => isEmptyElim z.2,
      fun w _ => isEmptyElim w⟩, fun p => isEmptyElim p, fun q => isEmptyElim q,
      fun _ _ y => isEmptyElim y⟩, fun _ x => isEmptyElim x⟩
  · exact ⟨V, fun z => isEmptyElim z.2, rfl, ⟨continuousOn_of_forall_continuousAt
      fun z _ => isEmptyElim z.2, ⟨fun z _ => isEmptyElim z.2, fun z _ => isEmptyElim z.2,
      fun w _ => isEmptyElim w⟩, fun p => isEmptyElim p, fun q => isEmptyElim q,
      fun _ _ y => isEmptyElim y⟩, fun _ x => isEmptyElim x⟩

/-- Two surfaces with no points are each other read backwards, with folded products between. -/
theorem areFoldedHandles_empty {P : BordismB X Y} {Q : BordismB Y X} [IsEmpty X.carrier]
    [IsEmpty Y.carrier] [IsEmpty P.carrier] [IsEmpty Q.carrier]
    (e : CollarDiffeo (cylinder X) (glue P Q)) (e' : CollarDiffeo (glue P Q) (cylinder X))
    (f : CollarDiffeo (glue Q P) (cylinder Y)) (f' : CollarDiffeo (cylinder Y) (glue Q P)) :
    AreFoldedHandles P Q (TwoBordism.Class.ofDiffeo e) (TwoBordism.Class.ofDiffeo f)
      (TwoBordism.Class.ofDiffeo e') (TwoBordism.Class.ofDiffeo f') :=
  ⟨⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun y => isEmptyElim y⟩,
    ⟨fun x => isEmptyElim x, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      1, one_pos, fun p _ => isEmptyElim p.2⟩,
    (isFold_empty _ e e').1, (isFold_empty _ f' f).2, (isFold_empty _ e e').2,
    (isFold_empty _ f' f).1⟩

end

end BordismPresentation
