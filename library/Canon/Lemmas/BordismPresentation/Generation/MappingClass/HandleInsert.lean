/-
The handles of a standard component as pieces, and a circle between two of them.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Joints
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.TwistInterchange

/-!
# The handles as pieces

Each handle of a standard component is a piece of it which keeps orientations, and an isomorphism
of the handle extends over the component by the identity.  A standard component is also shown as
its first handles, a cylinder, and the others: the place where a handle is inserted.

## Main results

* `BordismPresentation.Generation.exists_isRealised_circleSeam`: a circle between the handles.
* `BordismPresentation.Generation.isInteriorPiece_componentHandle`,
  `preservesAt_componentHandle`: the handles are pieces.
* `BordismPresentation.Generation.exists_extends_componentHandle`,
  `exists_extends_firstHandle`: extensions of isomorphisms of a handle.
* `BordismPresentation.Generation.extends_conj`: supports read through an isomorphism.
-/

open Set CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff
open CategoryTheory.Bicategory.RibbonGen₁ (A)
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Generation

section Conj

variable {M N : ClosedOrientedManifold 1} {S T : BordismB M N} {X : Type*}

/-- An isomorphism supported in a piece, read through an isomorphism, is supported in that
piece. -/
theorem extends_conj (e : CollarDiffeo S T) {j : X → S.carrier} {k : X → T.carrier} {q : X → X}
    (hjk : ∀ w, e (j w) = k w) {r : CollarDiffeo T T} (hr : ∀ w, r (k w) = k (q w))
    (hro : ∀ z, z ∉ range k → r z = z) :
    (∀ w, e.trans (r.trans e.symm) (j w) = j (q w)) ∧
      ∀ z, z ∉ range j → e.trans (r.trans e.symm) z = z := by
  refine ⟨fun w => ?_, fun z hz => ?_⟩
  · show e.symm (r (e (j w))) = _
    rw [hjk, hr, ← hjk, e.symm_apply_apply]
  · show e.symm (r (e z)) = z
    rw [hro (e z) fun ⟨w, hw⟩ => hz ⟨w, e.toDiffeomorph.injective ((hjk w).trans hw)⟩,
      e.symm_apply_apply]

end Conj

variable {I : BuildInput}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence RibbonGen₁.{0} a b →
    BinarySentence RibbonGen₁.{0} a b → Type}
  {t : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b},
    G₂ f g → ((BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) f ⟶
      (BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) g)}

/-- **A circle between the handles**: the component with `p + q` handles is `p` handles, a
cylinder, and `q` handles, which keep their places. -/
theorem exists_isRealised_circleSeam (p q g : ℕ) (hg : p + q = g) :
    ∃ e, IsRealised (fun _ => I.data.obj) (dataHom I.data) t (closedComponentSentence g)
        ((afterJoin q).comp ((BinarySentence.id A).comp (beforeSeam p))) e ∧
      ∀ (j : Fin q) w, e (componentHandle I g ⟨p + j, by omega⟩ w) =
        secondPart (fun _ => I.data.obj) (dataHom I.data)
          ((BinarySentence.id A).comp (beforeSeam p)) (afterJoin q)
          (firstPart (fun _ => I.data.obj) (dataHom I.data) (handles q) RibbonGen₁.e
            (handlesPiece I q j w)) := by
  obtain ⟨e, he, hej⟩ := exists_isRealised_split (t := t) p q g hg
  obtain ⟨u, hu⟩ := exists_isRealised_id_comp (o := fun _ => I.data.obj) (m := dataHom I.data)
    (t := t) (beforeSeam p)
  obtain ⟨d, hd, -, hdx⟩ := exists_isRealised_glue_first hu.symm (afterJoin q)
  obtain ⟨f, hf, fa⟩ := exists_isRealised_trans he hd
  exact ⟨f, hf, fun j w => (fa _).trans ((congrArg d (hej j w)).trans (hdx _))⟩

/-- A handle of a tower is a piece of it. -/
theorem isInteriorPiece_handlesPiece : ∀ g i,
    IsInteriorPiece (handleBordism I) (handlesValue I g) (handlesPiece I g i)
  | _ + 1, ⟨0, _⟩ => isInteriorPiece_glueL _ _
  | g + 1, ⟨i + 1, h⟩ => (isInteriorPiece_glueR _ _).comp
      (isInteriorPiece_handlesPiece g ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- A handle of a tower keeps the orientation inside. -/
theorem preservesAt_handlesPiece : ∀ g i w, (𝓡∂ 2).IsInteriorPoint w →
    (handleBordism I).orientation.PreservesAt (handlesValue I g).orientation
      (handlesPiece I g i) w
  | g + 1, ⟨0, _⟩, w, hw => preservesAt_glueL_comp (S := handleBordism I) (handlesValue I g)
      (isInteriorPiece_collarDiffeo (CollarDiffeo.refl (handleBordism I)))
      (fun v _ => Manifold.Orientation.preservesAt_id _ v) w hw
  | g + 1, ⟨i + 1, h⟩, w, hw => preservesAt_glueR_comp (handleBordism I)
      (isInteriorPiece_handlesPiece g ⟨i, Nat.lt_of_succ_lt_succ h⟩)
      (preservesAt_handlesPiece g ⟨i, Nat.lt_of_succ_lt_succ h⟩) w hw

/-- An isomorphism of a handle extends over the tower by the identity. -/
theorem exists_extends_handlesPiece (s : CollarDiffeo (handleBordism I) (handleBordism I)) :
    ∀ g i, ∃ r : CollarDiffeo (handlesValue I g) (handlesValue I g),
      (∀ w, r (handlesPiece I g i w) = handlesPiece I g i (s w)) ∧
        ∀ z, z ∉ range (handlesPiece I g i) → r z = z
  | g + 1, ⟨0, _⟩ => ⟨_, glueDiffeo_refl_extends_left (S := handleBordism I)
      (T := handleBordism I) (handlesValue I g) (j := id) (q := s) (r := s) (fun _ => rfl)
      fun z hz => absurd ⟨z, rfl⟩ hz⟩
  | g + 1, ⟨i + 1, h⟩ =>
    let ⟨_, hr, hro⟩ := exists_extends_handlesPiece s g ⟨i, Nat.lt_of_succ_lt_succ h⟩
    ⟨_, glueDiffeo_refl_extends_right (handleBordism I) hr hro⟩

/-- A handle of a standard component is a piece of it. -/
theorem isInteriorPiece_componentHandle (g : ℕ) (i : Fin g) :
    IsInteriorPiece (handleBordism I) (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence g)) (componentHandle I g i) :=
  (isInteriorPiece_glueR I.unit _).comp
    ((isInteriorPiece_glueL (handlesValue I g) (BordismB.reverse I.unit)).comp
      (isInteriorPiece_handlesPiece g i))

/-- A handle of a standard component keeps the orientation inside. -/
theorem preservesAt_componentHandle (g : ℕ) (i : Fin g) (w : (handleBordism I).carrier)
    (hw : (𝓡∂ 2).IsInteriorPoint w) :
    (handleBordism I).orientation.PreservesAt (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence g)).orientation (componentHandle I g i) w :=
  preservesAt_glueR_comp I.unit
    ((isInteriorPiece_glueL (handlesValue I g) (BordismB.reverse I.unit)).comp
      (isInteriorPiece_handlesPiece g i))
    (preservesAt_glueL_comp (BordismB.reverse I.unit) (isInteriorPiece_handlesPiece g i)
      (preservesAt_handlesPiece g i)) w hw

/-- An isomorphism of a handle extends over the component by the identity. -/
theorem exists_extends_componentHandle (s : CollarDiffeo (handleBordism I) (handleBordism I))
    (g : ℕ) (i : Fin g) :
    ∃ r : CollarDiffeo (valueBordism (fun _ => I.data.obj) (dataHom I.data)
        (closedComponentSentence g))
      (valueBordism (fun _ => I.data.obj) (dataHom I.data) (closedComponentSentence g)),
      (∀ w, r (componentHandle I g i w) = componentHandle I g i (s w)) ∧
        ∀ z, z ∉ range (componentHandle I g i) → r z = z := by
  obtain ⟨r, hr, hro⟩ := exists_extends_handlesPiece s g i
  obtain ⟨hr', hro'⟩ := glueDiffeo_refl_extends_left (BordismB.reverse I.unit) hr hro
  exact ⟨_, glueDiffeo_refl_extends_right I.unit hr' hro'⟩

/-- An isomorphism of a handle extends over the part of a component after a circle, at the first
handle there. -/
theorem exists_extends_firstHandle (s : CollarDiffeo (handleBordism I) (handleBordism I))
    {q : ℕ} (hq : 0 < q) :
    ∃ r : CollarDiffeo (valueBordism (fun _ => I.data.obj) (dataHom I.data) (afterJoin q))
      (valueBordism (fun _ => I.data.obj) (dataHom I.data) (afterJoin q)),
      (∀ w, r (firstPart (fun _ => I.data.obj) (dataHom I.data) (handles q) RibbonGen₁.e
          (handlesPiece I q ⟨0, hq⟩ w)) =
        firstPart (fun _ => I.data.obj) (dataHom I.data) (handles q) RibbonGen₁.e
          (handlesPiece I q ⟨0, hq⟩ (s w))) ∧
        ∀ z, z ∉ range (fun w => firstPart (fun _ => I.data.obj) (dataHom I.data) (handles q)
          RibbonGen₁.e (handlesPiece I q ⟨0, hq⟩ w)) → r z = z := by
  obtain ⟨r, hr, hro⟩ := exists_extends_handlesPiece s q ⟨0, hq⟩
  exact ⟨_, glueDiffeo_refl_extends_left (BordismB.reverse I.unit) hr hro⟩

end BordismPresentation.Generation
