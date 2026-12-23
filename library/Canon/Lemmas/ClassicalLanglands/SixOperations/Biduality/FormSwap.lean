/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.DualityTarget
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameEquiv

/-!
# Transposition of operators from top forms to functions

An operator `Ψ` from top forms to functions has a transpose `Ψ'` of the same kind: for forms `η`
and `ξ` the transpose of `a ↦ Ψ (a η)` takes `ξ` to `Ψ' ξ • η`. In a chart with coordinates, where
forms are functions, this is the transposition of the frame. It exists and is unique, and it
exchanges the two actions of the differential operators.

## Main results

* `ClassicalLanglands.swapFormHom`: the transpose.
* `ClassicalLanglands.swapFormHom_eq`: its characterisation.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry MulOpposite

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] sectionsAlgebra

/-- A statement that holds for every value holds for a given one.  In the proof for every value the
given one, such as the restriction of forms, is not unfolded. -/
theorem of_forall_value {α : Sort*} {motive : α → Prop} (a : α) (h : ∀ c, motive c) : motive a :=
  h a

/-- The value `f` of the transpose of `Ψ` at `ξ`: the transpose of `a ↦ Ψ (a η)` takes `ξ` to
`f η`. -/
def IsSwapValue {U : X.left.Opens} (Ψ : formHomsOn X U) (V : {V : X.left.Opens // V ≤ U})
    (ξ : TopForm X V.1) (f : Γ(X.left, V.1)) : Prop :=
  ∀ (W : {W : X.left.Opens // W ≤ V.1}) (η : TopForm X W.1),
    transposeApply X (formHomsOn.eval Ψ ⟨W.1, W.2.trans V.2⟩ η) W.1 le_rfl
      (TopForm.restrict W.2 ξ) = restrictSections X W.2 f • η

omit [CharZero k] [Smooth X.hom] in
/-- The values of the operator `a ↦ Ψ (a η)` as composites. -/
private theorem eval_coe {U : X.left.Opens} (Ψ : formHomsOn X U) (V : {V : X.left.Opens // V ≤ U})
    (η : TopForm X V.1) (W : {W : X.left.Opens // W ≤ V.1}) :
    (formHomsOn.eval Ψ V η).1 W = (Ψ.1 ⟨W.1, W.2.trans V.2⟩).comp
      ((LinearMap.toSpanSingleton Γ(X.left, W.1) (TopForm X W.1)
        (TopForm.restrict W.2 η)).restrictScalars k) :=
  rfl

section Chart

variable {n : ℕ} {T : X.left.Opens} (hT : IsAffineOpen T)
  (c : CoordinateSystem k Γ(X.left, T) (Fin n)) (hn : T ≤ dimensionLocus X n)
  {U : X.left.Opens} (hTU : T ≤ U) (Ψ : formHomsOn X U)

/-- The operator of `Ψ` in a chart. -/
def chartOperator : differentialOperatorsOn X T :=
  formHomsOn.eval Ψ ⟨T, hTU⟩ ((formCoordEquiv hT c hn le_rfl).symm 1)

/-- The operator of `Ψ` in a chart takes the coordinate of a form to the value of `Ψ`. -/
theorem chartOperator_formCoord (S : {S : X.left.Opens // S ≤ T}) (ξ : TopForm X S.1) :
    (chartOperator hT c hn hTU Ψ).1 S (formCoord hT c hn S.2 ξ) =
      Ψ.1 ⟨S.1, S.2.trans hTU⟩ ξ := by
  have h₁ := eval_coe Ψ ⟨T, hTU⟩ ((formCoordEquiv hT c hn le_rfl).symm 1) S
  have h₂ : formCoord hT c hn S.2 ξ •
      TopForm.restrict S.2 ((formCoordEquiv hT c hn le_rfl).symm 1) = ξ :=
    formCoord_injective hT c hn S.2 <| by
      rw [formCoord_smul, formCoord_restrict hT c hn le_rfl S.2,
        ← formCoordEquiv_apply hT c hn le_rfl ((formCoordEquiv hT c hn le_rfl).symm 1),
        LinearEquiv.apply_symm_apply, map_one, mul_one]
  revert h₁ h₂
  induction @TopForm.restrict _ _ X using of_forall_value with
  | h _ =>
    exact fun h₁ h₂ =>
      (LinearMap.congr_fun h₁ _).trans (congrArg (Ψ.1 ⟨S.1, S.2.trans hTU⟩) h₂)

theorem eval_eq_chartOperator_mul {W : X.left.Opens} (hW : W ≤ T) (η : TopForm X W) :
    formHomsOn.eval Ψ ⟨W, hW.trans hTU⟩ η =
      restrictOperators X hW (chartOperator hT c hn hTU Ψ) *
        mulOn X W (formCoord hT c hn hW η) := by
  refine Subtype.ext (funext fun W' => LinearMap.ext fun a => ?_)
  have h₁ := eval_coe Ψ ⟨W, hW.trans hTU⟩ η W'
  have h₂ := chartOperator_formCoord hT c hn hTU Ψ ⟨W'.1, W'.2.trans hW⟩
    (a • TopForm.restrict W'.2 η)
  have h₃ : formCoord hT c hn (W'.2.trans hW) (a • TopForm.restrict W'.2 η) =
      restrictSections X W'.2 (formCoord hT c hn hW η) * a := by
    rw [formCoord_smul, formCoord_restrict hT c hn hW W'.2, mul_comm]
  have h₄ (P : differentialOperatorsOn X T) (g : Γ(X.left, W)) :
      (restrictOperators X hW P * mulOn X W g).1 W' a =
        P.1 ⟨W'.1, W'.2.trans hW⟩ (restrictSections X W'.2 g * a) := rfl
  refine Eq.trans ?_ (h₄ _ _).symm
  revert h₁ h₂ h₃
  induction @TopForm.restrict _ _ X using of_forall_value with
  | h _ =>
    exact fun h₁ h₂ h₃ => (LinearMap.congr_fun h₁ a).trans
      (h₂.symm.trans (congrArg ((chartOperator hT c hn hTU Ψ).1 ⟨W'.1, W'.2.trans hW⟩) h₃))

theorem formCoord_transpose_eval {W : X.left.Opens} (hW : W ≤ T) (η ξ : TopForm X W) :
    formCoord hT c hn hW (transposeApply X (formHomsOn.eval Ψ ⟨W, hW.trans hTU⟩ η) W le_rfl ξ) =
      ((differentialFrameOn X hT c).transposeEquiv (chartOperator hT c hn hTU Ψ)).unop.1 ⟨W, hW⟩
          (formCoord hT c hn hW ξ) * formCoord hT c hn hW η := by
  let P := chartOperator hT c hn hTU Ψ
  let g := formCoord hT c hn hW η
  have h₂ : transpose X W (restrictOperators X hW P * mulOn X W g) =
      op (restrictFormOperators X hW (transpose X T P).unop) * op (formMulOn X W g) :=
    (map_mul (transpose X W) _ _).trans
      (congrArg₂ (· * ·) (transpose_restrictOperators hW P) (transpose_mulOn g))
  have h₁ : transposeApply X (formHomsOn.eval Ψ ⟨W, hW.trans hTU⟩ η) W le_rfl ξ =
      restrictSections X le_rfl g • (transpose X T P).unop.1 ⟨W, hW⟩ ξ :=
    (congrArg (fun Q => transposeApply X Q W le_rfl ξ)
      (eval_eq_chartOperator_mul hT c hn hTU Ψ hW η)).trans
      (congrArg (fun φ => φ.unop.1 ⟨W, le_rfl⟩ ξ) h₂)
  rw [h₁, formCoord_smul, restrictSections_self, formCoord_transpose hT c hn P ⟨W, hW⟩, mul_comm]

/-- In a chart the transpose is the transposition of the frame. -/
theorem isSwapValue_chart {V : X.left.Opens} (hV : V ≤ T) (ξ : TopForm X V) :
    IsSwapValue Ψ ⟨V, hV.trans hTU⟩ ξ
      (((differentialFrameOn X hT c).transposeEquiv (chartOperator hT c hn hTU Ψ)).unop.1 ⟨V, hV⟩
        (formCoord hT c hn hV ξ)) := fun W η => by
  refine formCoord_injective hT c hn (W.2.trans hV) ?_
  rw [formCoord_transpose_eval hT c hn hTU Ψ (W.2.trans hV), formCoord_smul,
    formCoord_restrict hT c hn hV W.2]
  exact congrArg (· * _)
    (((differentialFrameOn X hT c).transposeEquiv (chartOperator hT c hn hTU Ψ)).unop.2.1
      ⟨V, hV⟩ ⟨W.1, W.2.trans hV⟩ W.2 _).symm

include hT c hn in
theorem eq_of_smul_eq {W : X.left.Opens} (hW : W ≤ T) (a b : Γ(X.left, W))
    (h : ∀ η : TopForm X W, a • η = b • η) : a = b := by
  have := congrArg (formCoord hT c hn hW) (h ((formCoordEquiv hT c hn hW).symm 1))
  rwa [formCoord_smul, formCoord_smul, ← formCoordEquiv_apply hT c hn hW,
    LinearEquiv.apply_symm_apply, mul_one, mul_one] at this

end Chart

variable {U : X.left.Opens} {Ψ Φ : formHomsOn X U} {V : {V : X.left.Opens // V ≤ U}}
  {ξ ξ' : TopForm X V.1} {f f' : Γ(X.left, V.1)}

theorem IsSwapValue.restrict (h : IsSwapValue Ψ V ξ f) {V' : X.left.Opens} (hV : V' ≤ V.1) :
    IsSwapValue Ψ ⟨V', hV.trans V.2⟩ (TopForm.restrict hV ξ) (restrictSections X hV f) :=
  fun W η => by
    have h₁ := h ⟨W.1, W.2.trans hV⟩ η
    have h₂ := TopForm.restrict_restrict hV W.2 ξ
    have h₃ := restrictSections_restrictSections X hV W.2 f
    revert h₁ h₂ h₃
    induction @TopForm.restrict _ _ X using of_forall_value with
    | h _ =>
      exact fun h₁ h₂ h₃ => (congrArg _ h₂).trans (h₁.trans (congrArg (· • η) h₃).symm)

/-- The value of the transpose is unique. -/
theorem IsSwapValue.unique (h : IsSwapValue Ψ V ξ f) (h' : IsSwapValue Ψ V ξ f') : f = f' :=
  sections_ext_nhds X fun x hx => by
    obtain ⟨m, T, hT, hxT, haff, ⟨c⟩⟩ := exists_coordinateChart (U := V.1) (x := x) hx
    refine ⟨T, hT.trans inf_le_left, hxT,
      eq_of_smul_eq haff c (hT.trans inf_le_right) le_rfl _ _ fun η => ?_⟩
    exact (h ⟨T, hT.trans inf_le_left⟩ η).symm.trans (h' ⟨T, hT.trans inf_le_left⟩ η)

/-- The transpose commutes with restriction to a smaller open subset. -/
theorem restrict_transposeApply {U V W : X.left.Opens} (hV : V ≤ U) (h : W ≤ V) (hW : W ≤ U)
    (P : differentialOperatorsOn X U) (ξ : TopForm X V) :
    TopForm.restrict h (transposeApply X P V hV ξ) =
      transposeApply X (restrictOperators X hW P) W le_rfl (TopForm.restrict h ξ) := by
  have h₁ := (transpose X U P).unop.2 ⟨V, hV⟩ ⟨W, hW⟩ h ξ
  have h₂ := fun ξ => congrArg (fun φ : (formOperatorsOn X W)ᵐᵒᵖ => φ.unop.1 ⟨W, le_rfl⟩ ξ)
    (transpose_restrictOperators hW P)
  revert h₁ h₂
  induction @TopForm.restrict _ _ X using of_forall_value with
  | h _ => exact fun h₁ h₂ => h₁.trans (h₂ _).symm

omit [CharZero k] [Smooth X.hom] in
/-- The operator `a ↦ Ψ (a η)` commutes with restriction. -/
theorem eval_restrict (Ψ : formHomsOn X U) {W W' : X.left.Opens} (hW : W ≤ U) (h : W' ≤ W)
    (η : TopForm X W) :
    formHomsOn.eval Ψ ⟨W', h.trans hW⟩ (TopForm.restrict h η) =
      restrictOperators X h (formHomsOn.eval Ψ ⟨W, hW⟩ η) :=
  Subtype.ext <| funext fun W'' => by
    have h₁ := TopForm.restrict_restrict h W''.2 η
    have h₂ := eval_coe Ψ ⟨W', h.trans hW⟩ (TopForm.restrict h η) W''
    have h₃ := eval_coe Ψ ⟨W, hW⟩ η ⟨W''.1, W''.2.trans h⟩
    refine Eq.trans ?_ (restrictOperators_apply X h (formHomsOn.eval Ψ ⟨W, hW⟩ η) W'').symm
    revert h₁ h₂ h₃
    induction @TopForm.restrict _ _ X using of_forall_value with
    | h _ =>
      exact fun h₁ h₂ h₃ =>
        h₂.trans ((congrArg (fun ζ => (Ψ.1 ⟨W''.1, (W''.2.trans h).trans hW⟩).comp
          ((LinearMap.toSpanSingleton _ _ ζ).restrictScalars k)) h₁).trans h₃.symm)

omit [CharZero k] [Smooth X.hom] in
/-- The operator `a ↦ Ψ (a η)` does not change if `Ψ` is restricted. -/
theorem eval_restrictFormHoms {U' W : X.left.Opens} (h : U' ≤ U) (Ψ : formHomsOn X U) (hW : W ≤ U')
    (η : TopForm X W) :
    formHomsOn.eval (restrictFormHoms h Ψ) ⟨W, hW⟩ η = formHomsOn.eval Ψ ⟨W, hW.trans h⟩ η :=
  Subtype.ext <| funext fun W' => by
    have h₁ := eval_coe (restrictFormHoms h Ψ) ⟨W, hW⟩ η W'
    have h₂ := eval_coe Ψ ⟨W, hW.trans h⟩ η W'
    revert h₁ h₂
    induction @TopForm.restrict _ _ X using of_forall_value with
    | h _ => exact fun h₁ h₂ => h₁.trans h₂.symm

/-- The transpose takes a value everywhere. -/
theorem exists_isSwapValue (Ψ : formHomsOn X U) (V : {V : X.left.Opens // V ≤ U})
    (ξ : TopForm X V.1) : ∃ f, IsSwapValue Ψ V ξ f := by
  classical
  choose m T hT hxT haff hc using fun x : V.1 => exists_coordinateChart (X := X) x.2
  have hle : ∀ x, T x ≤ V.1 := fun x => (hT x).trans inf_le_left
  have hloc : ∀ x, ∃ f, IsSwapValue Ψ ⟨T x, (hle x).trans V.2⟩ (TopForm.restrict (hle x) ξ) f :=
    fun x => ⟨_, isSwapValue_chart (haff x) (hc x).some ((hT x).trans inf_le_right)
      ((hle x).trans V.2) Ψ le_rfl _⟩
  choose g hg using hloc
  obtain ⟨f, hf, -⟩ := X.left.sheaf.existsUnique_gluing' T V.1 (fun x => homOfLE (hle x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxT _⟩) g fun x y =>
      IsSwapValue.unique ((hg x).restrict (inf_le_left : T x ⊓ T y ≤ T x))
        (by
          have := (hg y).restrict (inf_le_right : T x ⊓ T y ≤ T y)
          rw [TopForm.restrict_restrict] at this ⊢
          exact this)
  refine ⟨f, fun W η => TopForm.ext_nhds fun x hx =>
    ⟨W.1 ⊓ T ⟨x, W.2 hx⟩, inf_le_left, ⟨hx, hxT _⟩, ?_⟩⟩
  let W' : X.left.Opens := W.1 ⊓ T ⟨x, W.2 hx⟩
  have h₁ := hg ⟨x, W.2 hx⟩ ⟨W', inf_le_right⟩ (TopForm.restrict inf_le_left η)
  have h₂ := restrict_transposeApply (U := W.1) (W := W') le_rfl inf_le_left inf_le_left
    (formHomsOn.eval Ψ ⟨W.1, W.2.trans V.2⟩ η) (TopForm.restrict W.2 ξ)
  have h₃ := TopForm.restrict_restrict (U'' := W') W.2 inf_le_left ξ
  have h₄ := TopForm.restrict_restrict (U'' := W') (hle ⟨x, W.2 hx⟩) inf_le_right ξ
  have h₅ := TopForm.restrict_smul (U' := W') inf_le_left (restrictSections X W.2 f) η
  have h₆ := eval_restrict Ψ (W.2.trans V.2) (W' := W') inf_le_left η
  have h₇ : restrictSections X (inf_le_right : W' ≤ _) (g ⟨x, W.2 hx⟩) =
      restrictSections X (inf_le_left : W' ≤ _) (restrictSections X W.2 f) := by
    rw [← hf]
    exact (restrictSections_restrictSections X (hle _) inf_le_right f).trans
      (restrictSections_restrictSections X W.2 inf_le_left f).symm
  revert h₁ h₂ h₃ h₄ h₅ h₆
  induction @TopForm.restrict _ _ X using of_forall_value with
  | h _ =>
    exact fun h₁ h₂ h₃ h₄ h₅ h₆ => h₂.trans
      ((congrArg₂ (fun P ζ => transposeApply X P W' le_rfl ζ) h₆.symm (h₃.trans h₄.symm)).trans
        (h₁.trans ((congrArg (· • _) h₇).trans h₅.symm)))

theorem IsSwapValue.add_form (h : IsSwapValue Ψ V ξ f) (h' : IsSwapValue Ψ V ξ' f') :
    IsSwapValue Ψ V (ξ + ξ') (f + f') := fun W η => by
  rw [map_add, map_add, map_add, add_smul, h W η, h' W η]

theorem IsSwapValue.smul_form (h : IsSwapValue Ψ V ξ f) (r : k) :
    IsSwapValue Ψ V (r • ξ) (r • f) := fun W η => by
  have e : TopForm.restrict W.2 (r • ξ) = r • TopForm.restrict W.2 ξ := by
    rw [smul_eq_algebraMap_smul, smul_eq_algebraMap_smul, TopForm.restrict_smul,
      AlgHom.commutes]
  have h₁ := h W η
  have h₂ : restrictSections X W.2 (r • f) • η = r • restrictSections X W.2 f • η := by
    rw [map_smul, smul_assoc]
  revert e h₁ h₂
  induction @TopForm.restrict _ _ X using of_forall_value with
  | h _ =>
    exact fun e h₁ h₂ => (congrArg _ e).trans
      ((map_smul _ r _).trans ((congrArg (r • ·) h₁).trans h₂.symm))

/-- The values of the transpose. -/
def swapValue (Ψ : formHomsOn X U) (V : {V : X.left.Opens // V ≤ U}) :
    TopForm X V.1 →ₗ[k] Γ(X.left, V.1) where
  toFun ξ := (exists_isSwapValue Ψ V ξ).choose
  map_add' ξ ξ' := IsSwapValue.unique (exists_isSwapValue Ψ V (ξ + ξ')).choose_spec
    ((exists_isSwapValue Ψ V ξ).choose_spec.add_form (exists_isSwapValue Ψ V ξ').choose_spec)
  map_smul' r ξ := IsSwapValue.unique (exists_isSwapValue Ψ V (r • ξ)).choose_spec
    ((exists_isSwapValue Ψ V ξ).choose_spec.smul_form r)

theorem isSwapValue_swapValue (Ψ : formHomsOn X U) (V : {V : X.left.Opens // V ≤ U})
    (ξ : TopForm X V.1) : IsSwapValue Ψ V ξ (swapValue Ψ V ξ) :=
  (exists_isSwapValue Ψ V ξ).choose_spec

theorem restrictSections_swapValue (Ψ : formHomsOn X U) (V V' : {V : X.left.Opens // V ≤ U})
    (h : V'.1 ≤ V.1) (η : TopForm X V.1) :
    restrictSections X h (swapValue Ψ V η) = swapValue Ψ V' (TopForm.restrict h η) :=
  ((isSwapValue_swapValue Ψ V η).restrict h).unique (isSwapValue_swapValue Ψ V' _)

/-- In a chart the value of the transpose is a differential operator. -/
theorem formHomEval_swapValue_chart {n : ℕ} {T : X.left.Opens} (hT : IsAffineOpen T)
    (c : CoordinateSystem k Γ(X.left, T) (Fin n)) (hn : T ≤ dimensionLocus X n) (hTU : T ≤ U)
    (Ψ : formHomsOn X U) (η : TopForm X V.1) (hTV : T ≤ V.1)
    (S : {S : X.left.Opens // S ≤ V.1}) (hST : S.1 ≤ T) (a : Γ(X.left, S.1)) :
    formHomEval (swapValue Ψ) V η S a =
      (((differentialFrameOn X hT c).transposeEquiv (chartOperator hT c hn hTU Ψ)).unop *
        mulOn X T (formCoord hT c hn le_rfl (TopForm.restrict hTV η))).1 ⟨S.1, hST⟩ a := by
  refine (isSwapValue_swapValue Ψ ⟨S.1, S.2.trans V.2⟩ (a • TopForm.restrict S.2 η)).unique ?_
  refine Eq.mp (congrArg (IsSwapValue Ψ _ _) ?_)
    (isSwapValue_chart hT c hn hTU Ψ hST (a • TopForm.restrict S.2 η))
  refine congrArg (((differentialFrameOn X hT c).transposeEquiv
    (chartOperator hT c hn hTU Ψ)).unop.1 ⟨S.1, hST⟩) ?_
  change _ = restrictSections X hST (formCoord hT c hn le_rfl (TopForm.restrict hTV η)) * a
  rw [formCoord_smul, ← formCoord_restrict hT c hn le_rfl hST, TopForm.restrict_restrict,
    mul_comm]

/-- The values of the transpose form an operator from forms to functions. -/
theorem swapValue_mem (Ψ : formHomsOn X U) : swapValue Ψ ∈ formHomsOn X U := by
  refine ⟨restrictSections_swapValue Ψ, fun V η => ⟨fun W W' h a => ?_, fun x hx => ?_⟩⟩
  · refine (restrictSections_swapValue Ψ ⟨W.1, W.2.trans V.2⟩ ⟨W'.1, W'.2.trans V.2⟩ h _).trans
      (congrArg (swapValue Ψ _) ?_)
    have h₁ := TopForm.restrict_smul h a (TopForm.restrict W.2 η)
    have h₂ := TopForm.restrict_restrict W.2 h η
    revert h₁ h₂
    induction @TopForm.restrict _ _ X using of_forall_value with
    | h _ =>
      exact fun h₁ h₂ => h₁.trans (congrArg (restrictSections X h a • ·) h₂)
  · obtain ⟨m, T, hT, hxT, haff, ⟨c⟩⟩ := exists_coordinateChart (U := V.1) (x := x) hx
    have hTV : T ≤ V.1 := hT.trans inf_le_left
    let P := ((differentialFrameOn X haff c).transposeEquiv
      (chartOperator haff c (hT.trans inf_le_right) (hTV.trans V.2) Ψ)).unop *
        mulOn X T (formCoord haff c (hT.trans inf_le_right) le_rfl (TopForm.restrict hTV η))
    obtain ⟨T', hxT', d, hd⟩ := P.2.2 x hxT
    refine ⟨T' ⊓ T, ⟨hxT', hxT⟩, d, fun S hS => ?_⟩
    have e : formHomEval (swapValue Ψ) V η S = P.1 ⟨S.1, hS.trans inf_le_right⟩ :=
      LinearMap.ext fun a => formHomEval_swapValue_chart haff c _ _ Ψ η hTV S _ a
    rw [e]
    exact hd ⟨S.1, hS.trans inf_le_right⟩ (hS.trans inf_le_left)

/-- The transpose of an operator from forms to functions. -/
def swapFormHom (Ψ : formHomsOn X U) : formHomsOn X U :=
  ⟨swapValue Ψ, swapValue_mem Ψ⟩

theorem isSwapValue_swapFormHom (Ψ : formHomsOn X U) (V : {V : X.left.Opens // V ≤ U})
    (ξ : TopForm X V.1) : IsSwapValue Ψ V ξ ((swapFormHom Ψ).1 V ξ) :=
  isSwapValue_swapValue Ψ V ξ

/-- The transpose is characterised by its values. -/
theorem swapFormHom_eq {Φ : formHomsOn X U} (h : ∀ V ξ, IsSwapValue Ψ V ξ (Φ.1 V ξ)) :
    swapFormHom Ψ = Φ :=
  formHomsOn_ext fun V ξ => (isSwapValue_swapFormHom Ψ V ξ).unique (h V ξ)

end ClassicalLanglands

end
