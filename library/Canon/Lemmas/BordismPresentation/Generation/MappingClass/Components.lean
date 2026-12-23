/-
Every isomorphism between standard closed values is realised once those of the components are.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.SplitPieces
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Swap
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard

/-!
# Realisation component by component

The values of the standard closed sentences are disjoint unions of the values of their components.
If the values of the components are connected and every isomorphism between two of them is realised,
every isomorphism between two standard values is realised: swaps move the component which receives
the first one to the front, and the rest follows by induction.

## Main results

* `exists_front`: any point of a standard value can be brought into the first component.
* `isRealised_closedStandard`: the reduction to the components.
-/

universe u

open CategoryTheory Bicategory BordismB Set

noncomputable section

namespace BordismPresentation.Generation

variable {o : PUnit.{u + 1} → (BordismBicat 1).carrier}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}, RibbonGen₁.{u} a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}, BinarySentence RibbonGen₁.{u} a b →
    BinarySentence RibbonGen₁.{u} a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
    G₂ f g → ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}

/-- The value of the empty standard sentence has no points. -/
theorem isEmpty_closedStandard_nil : IsEmpty (valueBordism o m (closedStandard [])).carrier :=
  ⟨fun z => isEmptyElim z.2⟩

/-- Any point of a standard value is carried into the first component of a standard value by a
realised isomorphism. -/
theorem exists_front : ∀ (hs : List ℕ) (z : (valueBordism o m (closedStandard hs)).carrier),
    ∃ h rest v, IsMarkedIso (A := Unit) o m t (closedStandard hs) (closedStandard (h :: rest))
      (fun _ y => y = z)
      (markComp (f := closedComponentSentence h) (f' := closedStandard rest) (fun _ y => y = v)
        (noMark _))
  | [], z => isEmpty_closedStandard_nil.elim z
  | h₀ :: hs, z => by
    rcases glue_cases (valueBordism o m (closedComponentSentence h₀))
      (valueBordism o m (closedStandard hs)) z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine ⟨h₀, hs, w, (IsMarkedIso.refl (closedStandard (h₀ :: hs)) _).congr
        (fun _ _ => Iff.rfl) fun _ y => ⟨?_, fun e => .inl ⟨w, rfl, e⟩⟩⟩
      rintro (⟨_, rfl, e⟩ | ⟨_, hw, -⟩)
      exacts [e, hw.elim]
    · obtain ⟨h, rest, v, hv⟩ := exists_front hs w
      refine ⟨h, h₀ :: rest, v, ?_⟩
      have hmove := (((IsMarkedIso.refl (closedComponentSentence h₀) (noMark _)).glue hv).trans
        (IsMarkedIso.assoc _ _ _ _ _ _).symm).trans
          ((((IsMarkedIso.swap (closedComponentSentence h₀) (closedComponentSentence h) _ _).glue
            (IsMarkedIso.refl (closedStandard rest) (noMark _)))).trans
            (IsMarkedIso.assoc _ _ _ _ _ _))
      refine hmove.congr (fun _ y => ⟨fun e => .inr ⟨w, rfl, e⟩, ?_⟩) fun _ y => ?_
      · rintro (⟨_, hw, -⟩ | ⟨_, rfl, e⟩)
        exacts [hw.elim, e]
      · refine or_congr_right ⟨fun ⟨_, hw, _⟩ => hw.elim, ?_⟩
        rintro ⟨_, ⟨_, hw, -⟩ | ⟨_, hw, -⟩, -⟩ <;> exact hw.elim

/-- An isomorphism of gluings which sends a point of a connected first piece into a connected
first piece carries the one piece into the other and the rest into the rest. -/
theorem mem_range_of_preconnected {n : ℕ} {M N P : ClosedOrientedManifold n} [IsEmpty N.carrier]
    {S T : BordismB M N} {S' T' : BordismB N P} [PreconnectedSpace S.carrier]
    [PreconnectedSpace T.carrier] (p : CollarDiffeo (BordismB.glue S S') (BordismB.glue T T'))
    {w₀ : S.carrier} {v₀ : T.carrier} (h₀ : p (glueL S S' w₀) = glueL T T' v₀) :
    (∀ w, p (glueL S S' w) ∈ range (glueL T T')) ∧
      ∀ w, p (glueR S S' w) ∈ range (glueR T T') := by
  have hl : range (p.toDiffeomorph ∘ glueL S S') ⊆ range (glueL T T') :=
    (isPreconnected_range (p.toDiffeomorph.continuous.comp
      (isLocalDiffeomorph_glueL S S').contMDiff.continuous)).subset_isClopen
        (isClopen_range_glueL T T') ⟨_, ⟨w₀, rfl⟩, v₀, h₀.symm⟩
  refine ⟨fun w => hl ⟨w, rfl⟩, fun w => ?_⟩
  have hl' : range (glueL T T') ⊆ range (p.toDiffeomorph ∘ glueL S S') := by
    have h : range (p.symm.toDiffeomorph ∘ glueL T T') ⊆ range (glueL S S') :=
      (isPreconnected_range (p.symm.toDiffeomorph.continuous.comp
        (isLocalDiffeomorph_glueL T T').contMDiff.continuous)).subset_isClopen
          (isClopen_range_glueL S S') ⟨_, ⟨v₀, rfl⟩, w₀, by
            rw [Function.comp_apply, ← h₀]
            exact (p.symm_apply_apply _).symm⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := h ⟨v, rfl⟩
    exact ⟨u, (congrArg p.toDiffeomorph hu).trans (p.apply_symm_apply _)⟩
  rcases glue_cases T T' (p (glueR S S' w)) with ⟨v, hv⟩ | ⟨v, hv⟩
  · obtain ⟨u, hu⟩ := hl' ⟨v, rfl⟩
    exact absurd (p.toDiffeomorph.injective (hu.trans hv.symm)) (glueL_ne_glueR S S' u w)
  · exact ⟨v, hv.symm⟩

/-- **Realisation component by component.**  If the values of the standard components are
connected and every isomorphism between two of them is realised, every isomorphism between two
standard values is realised. -/
theorem isRealised_closedStandard
    (hconn : ∀ h, ConnectedSpace (valueBordism o m (closedComponentSentence.{u} h)).carrier)
    (hK : ∀ h h' p, IsRealised o m t (closedComponentSentence h) (closedComponentSentence h') p) :
    ∀ (hs hs' : List ℕ) (p : CollarDiffeo (valueBordism o m (closedStandard hs))
      (valueBordism o m (closedStandard hs'))),
      IsRealised o m t (closedStandard hs) (closedStandard hs') p
  | [], [], p => by
    rw [show p = CollarDiffeo.refl _ from
      CollarDiffeo.ext fun x => isEmpty_closedStandard_nil.elim x]
    exact IsRealised.refl _
  | [], h' :: hs', p => by
    have := hconn h'
    obtain ⟨v⟩ := (inferInstance :
      Nonempty (valueBordism o m (closedComponentSentence h')).carrier)
    exact isEmpty_closedStandard_nil.elim (p.symm (glueL (valueBordism o m _) _ v))
  | h :: hs, hs', p => by
    have := hconn h
    obtain ⟨w₀⟩ := (inferInstance :
      Nonempty (valueBordism o m (closedComponentSentence h)).carrier)
    obtain ⟨h', rest, v₀, q, hq, hmark⟩ := exists_front (t := t) hs' (p (glueL _ _ w₀))
    have := hconn h'
    have hv : q (p (glueL _ _ w₀)) = glueL (valueBordism o m (closedComponentSentence h'))
        (valueBordism o m (closedStandard rest)) v₀ := by
      obtain ⟨_, rfl, e⟩ | ⟨_, hw, -⟩ := (hmark () _).1 rfl
      exacts [e, hw.elim]
    obtain ⟨hl, hr⟩ := mem_range_of_preconnected (p.trans q) hv
    obtain ⟨a, b, hab⟩ := exists_eq_glueDiffeo (p.trans q) hl hr
    have hpq : IsRealised o m t (closedStandard (h :: hs)) (closedStandard (h' :: rest))
        (p.trans q) :=
      hab ▸ (hK h h' a).glue (isRealised_closedStandard hconn hK hs rest b)
    rw [show p = (p.trans q).trans q.symm from
      CollarDiffeo.ext fun x => (q.symm_apply_apply (p x)).symm]
    exact hpq.trans hq.symm

end BordismPresentation.Generation
