import Canon.Lemmas.Checks.RibbonDiagram.Rotation
import Canon.Lemmas.RibbonDiagram.AdmissibleCut
import Canon.Lemmas.RibbonDiagram.ClosureTrace
import Canon.RibbonDiagram.Renormalized

/-!
# Closures of ribbon graphs and cuts along a whole row

The closure of a coloured ribbon graph `T` with the same row of ends below and above joins the
ends by arcs on the right of `T`.  Geer, Patureau-Mirand and Virelizier close the graph on either
side, cut closed graphs at ends of both signs, and evaluate a cut at the end `(V, ε)` with the
trace of the object `V^ε`.  The definitions `RibbonDiagramB.closure` and
`RibbonDiagramB.IsRenormalizedValue` use the right closure and the ends `(V, +)` alone.  This file
proves that nothing is lost.

## Main results

* `Checks.RibbonDiagram.isotopic_closureLeft`: the closure on the left of the graph is isotopic to
  the closure on the right.
* `Checks.RibbonDiagram.isotopic_closure_rotate`: a graph and the graph turned upside down have
  isotopic closures.
* `Checks.RibbonDiagram.isRenormalizedValue_closure_row_iff`: the closure of a graph `T` on a row
  with at least one colour in the ideal has exactly one value, the trace of `F(T)` on the object of
  the whole row.
* `Checks.RibbonDiagram.isRenormalizedValue_iff_exists_section`: the values are those of the cuts
  at ends `(V, ε)` of either sign with `V^ε` in the ideal.
* `Checks.RibbonDiagram.isRenormalizedValue_closure_comp_iff_of_eval_eq_zero`: if the functor
  vanishes on `T`, then the renormalised invariant vanishes on every closed graph made of `T` and a
  second graph.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace Checks.RibbonDiagram

/-- In a ribbon category the trace may be closed on the left: the coevaluation and the inverse
braiding create a dual on the left of the object, the inverse twist corrects the framing, and the
evaluation closes the loop. -/
theorem ribbonTrace_eq_left {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} (hθ : TensorCat.IsRibbon θ) (X X' : D)
    [ExactPairing X X'] (f : X ⟶ X) :
    (η_ X X' ≫ (β_ X' X).inv) ≫ X' ◁ (θ.inv.app X ≫ f) ≫ ε_ X X' =
      TensorCat.ribbonTrace θ f := by
  have h1 := @TensorCat.ribbonTrace_eq_of_exactPairing D _ _ _ _ θ X' X
    (BraidedCategory.exactPairing_swap X X') (Pivotal.rightMate X X' X X' f)
  rw [TensorCat.ribbonTrace_rightMate hθ] at h1
  have h2 : Pivotal.monodromy X' X ≫ (θ.hom.app X' ⊗ₘ θ.hom.app X) ≫ ε_ X X' = ε_ X X' := by
    have h := θ.hom.naturality (ε_ X X')
    simp only [Functor.id_obj, Functor.id_map] at h
    rw [hθ.1.app_unit, Category.comp_id, hθ.1 X' X] at h
    simpa [Pivotal.monodromy] using h.symm
  have h3 := Pivotal.whiskerRight_comp_monodromy_comp_evaluation X X' (θ.app X) (θ.hom.app X') h2
  rw [h1]
  change _ = (η_ X X' ≫ (β_ X' X).inv) ≫ (Pivotal.rightMate X X' X X' f ≫ θ.hom.app X') ▷ X ≫
    (β_ X' X).hom ≫ (β_ X X').hom ≫ ε_ X X'
  obtain ⟨e, he⟩ : ∃ e : X ⟶ X, e = θ.inv.app X := ⟨_, rfl⟩
  have h4 : θ.hom.app X' ▷ X ≫ (β_ X' X).hom ≫ (β_ X X').hom ≫ ε_ X X' = X' ◁ e ≫ ε_ X X' := by
    rw [he]
    simpa [Pivotal.monodromy] using h3
  rw [← he, comp_whiskerRight, Category.assoc (Pivotal.rightMate X X' X X' f ▷ X), h4,
    ← whisker_exchange_assoc, Pivotal.rightMate_evaluation, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

section Isotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closure of a graph on its left: nested cups create the row with its dual row on the left,
the graph acts on the row, and nested caps join the two rows.  The cups of this side are the nested
cups, the negative crossing of the row and its dual row, and the opposite full twist of the row. -/
def closureLeft {X : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X X) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  ((nestedCup X).comp (RibbonDiagramB.crossingInv (dualRow X) X)).comp
    (((RibbonDiagramB.id (dualRow X)).tensor ((RibbonDiagramB.twistInv X).comp T)).comp
      (nestedCap X))

attribute [local instance] Row.rightRigid

/-- The left and the right closure of a graph are isotopic. -/
theorem isotopic_closureLeft {X : Row C} (T : RibbonDiagramB C X X) :
    IsotopicB (closureLeft T) (closure T) := by
  apply Row.isotopic
  rw [Row.mk_closure T]
  exact @ribbonTrace_eq_left (Row C) _ _ _ _ _ Row.isRibbon X (Row.dual X) (Row.dualRowPairing X)
    (Row.mk T)

/-- A graph and the graph rotated by a half turn have isotopic closures. -/
theorem isotopic_closure_rotate {X : Row C} (T : RibbonDiagramB C X X) :
    IsotopicB (closure (rotate T)) (closure T) := by
  apply Row.isotopic
  rw [Row.mk_closure T]
  exact (Row.mk_closure (X := dualRow X) (rotate T)).trans
    (TensorCat.ribbonTrace_rightAdjointMate Row.isRibbon (Row.mk (X := X) (Y := X) T))

end Isotopy

section Trace

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- Let `P'` be a right dual of the object `P` of the ideal.  A trace takes the value `t_P (f)` on
the endomorphism of `P ⊗ P'` that closes the strand of `f` on the right and opens it again. -/
theorem trace_comp_cap_cup (ht : ModifiedTrace.IsRightTrace θ I t) {P : C} (hP : I P)
    (P' : C) [ExactPairing P P'] (h : I (P ⊗ P')) (f : P ⟶ P) :
    t ⟨P ⊗ P', h⟩ ((f ≫ θ.hom.app P) ▷ P' ≫ ((β_ P P').hom ≫ ε_ P P') ≫ η_ P P') =
      t ⟨P, hP⟩ f := by
  have h' : I (P ⊗ (Pᘁ : C)) := (ht.2.1.2 _ _ hP).1
  obtain ⟨c, hc⟩ : ∃ c : P' ⟶ (Pᘁ : C), c = Pivotal.rightMate P (Pᘁ : C) P P' (𝟙 P) := ⟨_, rfl⟩
  have hε := Pivotal.rightMate_evaluation P (Pᘁ : C) P P' (𝟙 P)
  have hη := Pivotal.coevaluation_rightMate P (Pᘁ : C) P P' (𝟙 P)
  rw [← hc, whiskerLeft_id, Category.id_comp] at hε
  rw [← hc, id_whiskerRight, Category.comp_id] at hη
  have h2 := ht.2.2.1 ⟨P ⊗ P', h⟩ ⟨P ⊗ (Pᘁ : C), h'⟩ (P ◁ c)
    (f ▷ (Pᘁ : C) ≫ ModifiedTrace.twistedEvaluation θ P ≫ η_ P P')
  have h3 : P ◁ c ≫ f ▷ (Pᘁ : C) ≫ ModifiedTrace.twistedEvaluation θ P ≫ η_ P P' =
      (f ≫ θ.hom.app P) ▷ P' ≫ ((β_ P P').hom ≫ ε_ P P') ≫ η_ P P' := by
    obtain ⟨e, he⟩ : ∃ e : P ⟶ P, e = θ.hom.app P := ⟨_, rfl⟩
    have hev : ModifiedTrace.twistedEvaluation θ P =
        e ▷ (Pᘁ : C) ≫ (β_ P (Pᘁ : C)).hom ≫ ε_ P (Pᘁ : C) := by
      rw [he]
      rfl
    rw [← hε, hev, ← he]
    simp only [comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
  have h4 : (f ▷ (Pᘁ : C) ≫ ModifiedTrace.twistedEvaluation θ P ≫ η_ P P') ≫ P ◁ c =
      f ▷ (Pᘁ : C) ≫ ModifiedTrace.twistedEvaluation θ P ≫ η_ P (Pᘁ : C) := by
    simp only [Category.assoc, hη]
  rw [h3, h4] at h2
  exact h2.trans (trace_whiskerRight_comp_twistedEvaluation ht ⟨P, hP⟩ h' f)

/-- **Cutting along a whole row.**  Let `t` be a trace on the ideal `I`, and let `T` be a graph
from a row `X` to itself, some colour of which belongs to `I`.  The renormalised invariant of the
closure of `T` is the trace `t` of the endomorphism `F(T)` of the object attached to the row. -/
theorem isRenormalizedValue_closure_row_iff (ht : ModifiedTrace.IsRightTrace θ I t)
    {X : FreeMonoidalCategory (C × Bool)} (hX : Adm I X) (T : RibbonDiagramB C X X) (x : k) :
    IsRenormalizedValue θ I t (closure T) x ↔
      x = t ⟨obj X, mem_obj_of_adm ht.2.1 hX⟩ (eval θ T) := by
  have hm : I (obj X ⊗ obj (dualRow X)) := (ht.2.1.2 _ _ (mem_obj_of_adm ht.2.1 hX)).1
  let φ := ((Fac.ofDom (I := I) hm (β_ (obj X) (obj (dualRow X))).hom).postcomp
    (eval θ (nestedCap X))).precomp (eval θ ((T.comp (RibbonDiagramB.twist X)).tensor
      (RibbonDiagramB.id (dualRow X))))
  have hφ : φ.precomp (eval θ (nestedCup X)) ∈ marks θ ht.2.1 (closure T) :=
    Or.inr ⟨φ, Or.inr ⟨_, Or.inl ⟨_, Or.inl ⟨Or.inl hX, hm, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hval : Fac.val t (φ.precomp (eval θ (nestedCup X))) (𝟙 (𝟙_ C)) =
      t ⟨obj X, mem_obj_of_adm ht.2.1 hX⟩ (eval θ T) := by
    let _ := objDualRowPairing ht.1 X
    rw [← trace_comp_cap_cup ht (mem_obj_of_adm ht.2.1 hX) (obj (dualRow X)) hm (eval θ T)]
    have h := ht.2.2.1 ⟨_, hm⟩ ⟨_, hm⟩ ((eval θ T ≫ θ.hom.app (obj X)) ▷ obj (dualRow X))
      (((β_ (obj X) (obj (dualRow X))).hom ≫ ε_ (obj X) (obj (dualRow X))) ≫
        η_ (obj X) (obj (dualRow X)))
    rw [h]
    refine congrArg (t ⟨_, hm⟩) ?_
    change ((β_ (obj X) (obj (dualRow X))).hom ≫ ε_ (obj X) (obj (dualRow X))) ≫ 𝟙 (𝟙_ C) ≫
      η_ (obj X) (obj (dualRow X)) ≫ ((eval θ T ≫ θ.hom.app (obj X)) ⊗ₘ 𝟙 (obj (dualRow X))) ≫
        𝟙 _ = _
    rw [tensorHom_id]
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have key : ∀ {V : C} (hV : I V) (T' : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, true))), IsotopicB (closure T') (closure T) →
      t ⟨V, hV⟩ (eval θ T') = t ⟨obj X, mem_obj_of_adm ht.2.1 hX⟩ (eval θ T) := by
    intro V hV T' hT'
    obtain ⟨ψ, hψ, e⟩ := exists_mem_marks_closure ht ⟨V, hV⟩ T'
    rw [← hval, ← e]
    exact (equiv_of_isotopic ht.1 hT' ψ hψ _ hφ).val_eq ht _
  constructor
  · rintro ⟨-, V, hV, T', hT', rfl⟩
    exact key hV T' hT'
  · rintro rfl
    obtain ⟨V, hV, T', hT'⟩ := exists_closure_isotopic_of_hasAdm (closure T)
      ((marks_nonempty_iff _).1 ⟨_, hφ⟩)
    exact ⟨ht, V, hV, T', hT', key hV T' hT'⟩

omit [BraidedCategory C] [Preadditive C] in
/-- An ideal that contains the dual of an object contains the object. -/
theorem mem_of_rightDual_mem (hI : ModifiedTrace.IsIdeal I) {V : C} (h : I (Vᘁ : C)) : I V := by
  have h' : I (V ⊗ ((Vᘁ : C) ⊗ V)) := (hI.2 _ _ ((hI.2 _ V h).1)).2
  refine hI.1.of_retract (Y := V ⊗ ((Vᘁ : C) ⊗ V)) ?_ h'
  refine ⟨(λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V ≫ (α_ _ _ _).hom, V ◁ ε_ V (Vᘁ : C) ≫ (ρ_ V).hom, ?_⟩
  have := ExactPairing.evaluation_coevaluation V (Vᘁ : C)
  simp only [Category.assoc]
  rw [reassoc_of% this]
  simp

/-- **The definition of the source in full.**  For a trace `t` on the ideal `I`, the values of the
renormalised invariant on the closed graph `L` are the numbers `t (F(T))` of all cutting
presentations `T` of `L` at an end `(V, ε)` of either sign for which the object `V^ε`, that is `V`
or its dual, belongs to `I`. -/
theorem isRenormalizedValue_iff_exists_section (ht : ModifiedTrace.IsRightTrace θ I t)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (x : k) :
    IsRenormalizedValue θ I t L x ↔
      ∃ (a : C × Bool) (ha : I (obj (FreeMonoidalCategory.of a)))
        (T : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)),
        IsotopicB (closure T) L ∧ t ⟨obj (FreeMonoidalCategory.of a), ha⟩ (eval θ T) = x := by
  constructor
  · rintro ⟨-, V, hV, T, hT, hx⟩
    exact ⟨(V, true), hV, T, hT, hx⟩
  · rintro ⟨⟨V, s⟩, ha, T, hT, rfl⟩
    have hadm : Adm I (FreeMonoidalCategory.of (V, s)) := by
      cases s
      · exact mem_of_rightDual_mem ht.2.1 ha
      · exact ha
    obtain ⟨-, W, hW, T', hT', hx⟩ := (isRenormalizedValue_closure_row_iff ht hadm T _).2 rfl
    exact ⟨ht, W, hW, T', hT'.trans hT, hx⟩

/-- One direction of a proposition of Costantino, Geer and Patureau-Mirand on the two invariants:
if the Reshetikhin–Turaev functor vanishes on a graph `T` from the row `X` to the row `Y`, and a
colour of `X` belongs to the ideal, then the renormalised invariant is zero on the closure of `T`
followed by any graph from `Y` to `X`. -/
theorem isRenormalizedValue_closure_comp_iff_of_eval_eq_zero
    (ht : ModifiedTrace.IsRightTrace θ I t) {X Y : FreeMonoidalCategory (C × Bool)}
    (hX : Adm I X) {T : RibbonDiagramB C X Y} (hT : eval θ T = 0) (T' : RibbonDiagramB C Y X)
    (x : k) : IsRenormalizedValue θ I t (closure (T.comp T')) x ↔ x = 0 := by
  rw [isRenormalizedValue_closure_row_iff ht hX, eval_comp, hT, Limits.zero_comp, map_zero]

end Trace

end Checks.RibbonDiagram
