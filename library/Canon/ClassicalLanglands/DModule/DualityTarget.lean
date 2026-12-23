/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.BiOperators
import Canon.ClassicalLanglands.DModule.Transpose
import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite

/-!
# Differential operators from top forms to functions

For a smooth scheme the differential operators `ω → O` are the sections of `D_X ⊗_O ω⁻¹`.  An
operator acts on them by composition after, and by composition before with its transpose; the two
actions commute.

## Main definitions

* `ClassicalLanglands.formHomsOn`: the differential operators `ω → O` on an open.
* `ClassicalLanglands.dualityTarget`: the sheaf `D_X ⊗_O ω⁻¹` of modules over `D_X ⊗_k D_X`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- A family of `k`-linear maps from top forms to functions on the opens inside `U`. -/
abbrev FormHom (U : X.left.Opens) : Type u :=
  ∀ V : {V : X.left.Opens // V ≤ U}, TopForm X V.1 →ₗ[k] Γ(X.left, V.1)

variable {X}

/-- The endomorphisms `a ↦ Ψ (a • η)` of functions given by a family `Ψ` and a form `η`. -/
def formHomEval {U : X.left.Opens} (Ψ : FormHom X U) (V : {V : X.left.Opens // V ≤ U})
    (η : TopForm X V.1) : SectionwiseEnd X V.1 := fun W =>
  (Ψ ⟨W.1, W.2.trans V.2⟩).comp
    ((LinearMap.toSpanSingleton Γ(X.left, W.1) (TopForm X W.1)
      (TopForm.restrict W.2 η)).restrictScalars k)

theorem formHomEval_apply {U : X.left.Opens} (Ψ : FormHom X U) (V : {V : X.left.Opens // V ≤ U})
    (η : TopForm X V.1) (W : {W : X.left.Opens // W ≤ V.1}) (a : Γ(X.left, W.1)) :
    formHomEval Ψ V η W a = Ψ ⟨W.1, W.2.trans V.2⟩ (a • TopForm.restrict W.2 η) :=
  rfl

variable (X)

/-- The differential operators from top forms to functions on `U`: the compatible families `Ψ`
such that `a ↦ Ψ (a • η)` is a differential operator for every form `η`. -/
def formHomsOn (U : X.left.Opens) : Submodule k (FormHom X U) where
  carrier := {Ψ | (∀ (V V' : {V : X.left.Opens // V ≤ U}) (h : V'.1 ≤ V.1) (η : TopForm X V.1),
      restrictSections X h (Ψ V η) = Ψ V' (TopForm.restrict h η)) ∧
    ∀ V η, formHomEval Ψ V η ∈ differentialOperatorsOn X V.1}
  zero_mem' := ⟨fun V V' h η => map_zero _, fun V η => by
    have e : formHomEval (0 : FormHom X U) V η = 0 := funext fun W => LinearMap.zero_comp _
    rw [e]; exact zero_mem _⟩
  add_mem' {Ψ Φ} hΨ hΦ := ⟨fun V V' h η => by
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, hΨ.1 V V' h, hΦ.1 V V' h],
    fun V η => by
    have e : formHomEval (Ψ + Φ) V η = formHomEval Ψ V η + formHomEval Φ V η :=
      funext fun W => LinearMap.add_comp _ _ _
    rw [e]; exact add_mem (hΨ.2 V η) (hΦ.2 V η)⟩
  smul_mem' c Ψ hΨ := ⟨fun V V' h η => by
    simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, hΨ.1 V V' h],
    fun V η => by
    have e : formHomEval (c • Ψ) V η = c • formHomEval Ψ V η :=
      funext fun W => LinearMap.smul_comp _ _ _
    rw [e]; exact Subalgebra.smul_mem _ (hΨ.2 V η) c⟩

variable {X}

@[ext]
theorem formHomsOn_ext {U : X.left.Opens} {Ψ Φ : formHomsOn X U}
    (h : ∀ V η, Ψ.1 V η = Φ.1 V η) : Ψ = Φ :=
  Subtype.ext (funext fun V => LinearMap.ext (h V))

/-- The differential operator `a ↦ Ψ (a • η)`. -/
def formHomsOn.eval {U : X.left.Opens} (Ψ : formHomsOn X U)
    (V : {V : X.left.Opens // V ≤ U}) (η : TopForm X V.1) : differentialOperatorsOn X V.1 :=
  ⟨formHomEval Ψ.1 V η, Ψ.2.2 V η⟩

/-- Restriction of operators from forms to functions. -/
def restrictFormHoms {U U' : X.left.Opens} (h : U' ≤ U) :
    formHomsOn X U →ₗ[k] formHomsOn X U' where
  toFun Ψ := ⟨fun V => Ψ.1 ⟨V.1, V.2.trans h⟩,
    fun V V' hV η => Ψ.2.1 ⟨V.1, V.2.trans h⟩ ⟨V'.1, V'.2.trans h⟩ hV η,
    fun V η => Ψ.2.2 ⟨V.1, V.2.trans h⟩ η⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An operator after an operator from forms to functions. -/
def formHomPostcomp {U : X.left.Opens} :
    differentialOperatorsOn X U →ₐ[k] Module.End k (formHomsOn X U) :=
  AlgHom.ofLinearMap
    (LinearMap.mk₂ k
      (fun (P : differentialOperatorsOn X U) (Ψ : formHomsOn X U) =>
        (⟨fun V => (P.1 V).comp (Ψ.1 V),
          fun V V' h η => (P.2.1 V V' h _).trans (congrArg (P.1 V') (Ψ.2.1 V V' h η)),
          fun V η => (restrictOperators X V.2 P * formHomsOn.eval Ψ V η).2⟩ : formHomsOn X U))
      (fun _ _ _ => formHomsOn_ext fun _ _ => rfl)
      (fun _ _ _ => formHomsOn_ext fun _ _ => rfl)
      (fun P Ψ Φ => formHomsOn_ext fun V η => map_add (P.1 V) (Ψ.1 V η) (Φ.1 V η))
      (fun c P Ψ => formHomsOn_ext fun V η => map_smul (P.1 V) c (Ψ.1 V η)))
    (LinearMap.ext fun _ => formHomsOn_ext fun _ _ => rfl)
    (fun _ _ => LinearMap.ext fun _ => formHomsOn_ext fun _ _ => rfl)

theorem formHomPostcomp_apply {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (Ψ : formHomsOn X U) (V : {V : X.left.Opens // V ≤ U}) (η : TopForm X V.1) :
    (formHomPostcomp P Ψ).1 V η = P.1 V (Ψ.1 V η) :=
  rfl

variable (X)

/-- The operators on forms with which operators from forms to functions may be precomposed, on
every open inside `U`. -/
def precomposableOperators (U : X.left.Opens) : Subalgebra k (formOperatorsOn X U) where
  carrier := {φ | ∀ (V : {V : X.left.Opens // V ≤ U}) (Ψ : formHomsOn X V.1),
    (fun W => (Ψ.1 W).comp (φ.1 ⟨W.1, W.2.trans V.2⟩) : FormHom X V.1) ∈ formHomsOn X V.1}
  mul_mem' {φ ψ} hφ hψ V Ψ := hψ V ⟨_, hφ V Ψ⟩
  add_mem' {φ ψ} hφ hψ V Ψ := by
    have e : (fun W => (Ψ.1 W).comp ((φ + ψ).1 ⟨W.1, W.2.trans V.2⟩) : FormHom X V.1) =
        (fun W => (Ψ.1 W).comp (φ.1 ⟨W.1, W.2.trans V.2⟩) : FormHom X V.1) +
          fun W => (Ψ.1 W).comp (ψ.1 ⟨W.1, W.2.trans V.2⟩) :=
      funext fun W => LinearMap.comp_add _ _ _
    rw [e]; exact add_mem (hφ V Ψ) (hψ V Ψ)
  algebraMap_mem' c V Ψ := by
    have e : (fun W => (Ψ.1 W).comp ((algebraMap k (formOperatorsOn X U) c).1
        ⟨W.1, W.2.trans V.2⟩) : FormHom X V.1) = (c • Ψ).1 :=
      funext fun W => LinearMap.ext fun η => map_smul (Ψ.1 W) c η
    rw [e]; exact (c • Ψ).2

theorem formMulOn_mem_precomposable (U : X.left.Opens) (b : Γ(X.left, U)) :
    formMulOn X U b ∈ precomposableOperators X U := fun V Ψ => by
  refine ⟨fun W W' h η => ?_, fun W η => ?_⟩
  · exact (Ψ.2.1 W W' h _).trans
      (congrArg (Ψ.1 W') ((formMulOn X U b).2 ⟨W.1, W.2.trans V.2⟩ ⟨W'.1, W'.2.trans V.2⟩ h η))
  · refine Eq.mpr (congrArg (· ∈ differentialOperatorsOn X W.1) (funext fun T =>
      LinearMap.ext fun a => congrArg (Ψ.1 ⟨T.1, T.2.trans W.2⟩) ?_))
      (Ψ.2.2 W (restrictSections X (W.2.trans V.2) b • η))
    change restrictSections X ((T.2.trans W.2).trans V.2) b • a • TopForm.restrict T.2 η =
      a • TopForm.restrict T.2 (restrictSections X (W.2.trans V.2) b • η)
    rw [TopForm.restrict_smul, restrictSections_restrictSections, smul_comm]

theorem neg_formLieOn_mem_precomposable {U : X.left.Opens} (θ : vectorFields X U) :
    -formLieOn X θ ∈ precomposableOperators X U := fun V Ψ => by
  refine ⟨fun W W' h η => ?_, fun W η => ?_⟩
  · exact (Ψ.2.1 W W' h _).trans
      (congrArg (Ψ.1 W') ((-formLieOn X θ).2 ⟨W.1, W.2.trans V.2⟩ ⟨W'.1, W'.2.trans V.2⟩ h η))
  · refine Eq.mpr (congrArg (· ∈ differentialOperatorsOn X W.1) (funext fun T =>
      LinearMap.ext fun a => ?_))
      (-(formHomsOn.eval Ψ W (TopForm.lieDerivative (restrictVectorField (W.2.trans V.2) θ) η) +
        formHomsOn.eval Ψ W η * restrictOperators X (W.2.trans V.2) θ.1)).2
    change Ψ.1 ⟨T.1, T.2.trans W.2⟩
        (-TopForm.lieDerivative (restrictVectorField ((T.2.trans W.2).trans V.2) θ)
          (a • TopForm.restrict T.2 η)) =
      -(Ψ.1 ⟨T.1, T.2.trans W.2⟩ (a • TopForm.restrict T.2
          (TopForm.lieDerivative (restrictVectorField (W.2.trans V.2) θ) η)) +
        Ψ.1 ⟨T.1, T.2.trans W.2⟩
          (vectorFieldApply (restrictVectorField ((T.2.trans W.2).trans V.2) θ) a •
            TopForm.restrict T.2 η))
    rw [map_neg, TopForm.lieDerivative_smul, map_add]
    congr 4

/-- `D_X(U) ⊗_k D_X(U)`-modules of operators from forms to functions restrict. -/
theorem restrictFormHoms_postcomp {U U' : X.left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn X U) (Ψ : formHomsOn X U) :
    restrictFormHoms h (formHomPostcomp P Ψ) =
      formHomPostcomp (restrictOperators X h P) (restrictFormHoms h Ψ) :=
  rfl

end

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- An operator from forms to functions composed with a transpose is again one. -/
theorem transpose_mem_precomposable {U : X.left.Opens} (Q : differentialOperatorsOn X U) :
    (transpose X U Q).unop ∈ precomposableOperators X U := by
  intro V Ψ
  refine ⟨fun W W' h η => (Ψ.2.1 W W' h _).trans (congrArg (Ψ.1 W')
    ((transpose X U Q).unop.2 ⟨W.1, W.2.trans V.2⟩ ⟨W'.1, W'.2.trans V.2⟩ h η)), fun W η => ?_⟩
  refine ⟨fun T T' h a => (Ψ.2.1 ⟨T.1, T.2.trans W.2⟩ ⟨T'.1, T'.2.trans W.2⟩ h _).trans
    (congrArg (Ψ.1 ⟨T'.1, T'.2.trans W.2⟩)
      (((transpose X U Q).unop.2 ⟨T.1, (T.2.trans W.2).trans V.2⟩
        ⟨T'.1, (T'.2.trans W.2).trans V.2⟩ h _).trans (congrArg _ ?_))), fun x hx => ?_⟩
  · exact (TopForm.restrict_smul h a _).trans
      (congrArg (_ • ·) (TopForm.restrict_restrict _ _ _))
  obtain ⟨T, hT, hxT, hp⟩ :=
    (mem_transposeGraph X).1 (prod_transpose_mem X Q) x (V.2 (W.2 hx))
  let p := restrictPair X hT (Q, transpose X U Q)
  have key : transposePairs X T ≤
      (Subalgebra.op (precomposableOperators X T)).comap (AlgHom.snd k _ _) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨θ, rfl⟩)
    · exact formMulOn_mem_precomposable X T a
    · exact neg_formLieOn_mem_precomposable X θ
  have hmem := (key hp) ⟨W.1 ⊓ T, inf_le_right⟩
    (restrictFormHoms (inf_le_left.trans W.2) Ψ)
  obtain ⟨-, hord⟩ := hmem.2 ⟨W.1 ⊓ T, le_rfl⟩ (TopForm.restrict inf_le_left η)
  obtain ⟨T', hxT', n, hn⟩ := hord x ⟨hx, hxT⟩
  refine ⟨T' ⊓ T, ⟨hxT', hxT⟩, n, fun S hS => ?_⟩
  have e := hn ⟨S.1, le_inf S.2 (hS.trans inf_le_right)⟩ (hS.trans inf_le_left)
  convert e using 1
  refine LinearMap.ext fun a => congrArg (Ψ.1 _) (congrArg _ ?_)
  change a • TopForm.restrict S.2 η =
    a • TopForm.restrict (le_inf S.2 (hS.trans inf_le_right))
      (TopForm.restrict (inf_le_left : W.1 ⊓ T ≤ W.1) η)
  rw [TopForm.restrict_restrict]

/-- An operator from forms to functions after a transpose. -/
def formHomPrecomp {U : X.left.Opens} :
    differentialOperatorsOn X U →ₐ[k] Module.End k (formHomsOn X U) :=
  AlgHom.ofLinearMap
    (LinearMap.mk₂ k
      (fun (Q : differentialOperatorsOn X U) (Ψ : formHomsOn X U) =>
        (⟨_, transpose_mem_precomposable X Q ⟨U, le_rfl⟩ Ψ⟩ : formHomsOn X U))
      (fun P Q Ψ => formHomsOn_ext fun V η =>
        (congrArg (fun φ => Ψ.1 V ((MulOpposite.unop φ).1 V η)) (map_add (transpose X U) P Q)).trans
          (map_add (Ψ.1 V) _ _))
      (fun c Q Ψ => formHomsOn_ext fun V η =>
        (congrArg (fun φ => Ψ.1 V ((MulOpposite.unop φ).1 V η)) (map_smul (transpose X U) c Q)).trans
          (map_smul (Ψ.1 V) c _))
      (fun _ _ _ => formHomsOn_ext fun _ _ => rfl)
      (fun _ _ _ => formHomsOn_ext fun _ _ => rfl))
    (LinearMap.ext fun Ψ => formHomsOn_ext fun V η =>
      congrArg (fun φ => Ψ.1 V ((MulOpposite.unop φ).1 V η)) (map_one (transpose X U)))
    (fun P Q => LinearMap.ext fun Ψ => formHomsOn_ext fun V η =>
      congrArg (fun φ => Ψ.1 V ((MulOpposite.unop φ).1 V η)) (map_mul (transpose X U) P Q))

theorem formHomPrecomp_apply {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (Ψ : formHomsOn X U) (V : {V : X.left.Opens // V ≤ U}) (η : TopForm X V.1) :
    (formHomPrecomp X Q Ψ).1 V η = Ψ.1 V (transposeApply X Q V.1 V.2 η) :=
  rfl

/-- `(P ⊗ Q) Ψ = P ∘ Ψ ∘ ᵗQ`. -/
def formHomAction (U : X.left.Opens) :
    BiOperators X U →ₐ[k] Module.End k (formHomsOn X U) :=
  Algebra.TensorProduct.lift formHomPostcomp (formHomPrecomp X) fun _ _ =>
    LinearMap.ext fun _ => formHomsOn_ext fun _ _ => rfl

theorem formHomAction_restrict {U U' : X.left.Opens} (h : U' ≤ U) (a : BiOperators X U)
    (Ψ : formHomsOn X U) :
    restrictFormHoms h (formHomAction X U a Ψ) =
      formHomAction X U' (restrictBiOperators X h a) (restrictFormHoms h Ψ) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul P Q =>
    refine formHomsOn_ext fun V η => ?_
    refine congrArg (fun ζ => P.1 ⟨V.1, V.2.trans h⟩ (Ψ.1 ⟨V.1, V.2.trans h⟩ ζ)) ?_
    exact (congrArg (fun φ => (MulOpposite.unop φ).1 V η)
      (transpose_restrictOperators h Q)).symm

/-- The abelian presheaf of operators from forms to functions. -/
def formHomPresheaf : (Opens X.left)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (formHomsOn X U.unop)
  map i := AddCommGrpCat.ofHom (restrictFormHoms i.unop.le).toAddMonoidHom

instance (U : (Opens X.left)ᵒᵖ) :
    Module ((biOperatorPresheaf X).obj U) ((formHomPresheaf X).obj U) :=
  Module.compHom (formHomsOn X U.unop) (formHomAction X U.unop).toRingHom

/-- The presheaf of modules over `U ↦ D_X(U) ⊗_k D_X(U)` of operators from forms to functions. -/
def formHomObj : PresheafOfModules.{u} (biOperatorPresheaf X) :=
  PresheafOfModules.ofPresheaf (formHomPresheaf X) fun _ _ i a Ψ =>
    formHomAction_restrict X i.unop.le a Ψ

/-- The bimodule `D_X ⊗_{O_X} ω_X^{-1}` of a smooth scheme over a field of characteristic zero,
as a sheaf of modules over `D_X ⊗_k D_X`: its sections are the differential operators from top
forms to functions, on which `P ⊗ Q` acts by `Ψ ↦ P ∘ Ψ ∘ ᵗQ`. It is isomorphic to the tensor
product `D_X ⊗_O ω⁻¹` of the right `O_X`-module `D_X` with the dual of the canonical bundle, on
which `D_X` acts by multiplication from the left and by multiplication from the right turned into a
left action (`ClassicalLanglands.IsSideChange.exists_iso_dualityTarget`).
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Section 3.6,
(3.9) and Proposition 3.58
Convention: an operator `Ψ` is a compatible family of linear maps for which every `a ↦ Ψ (a η)` is a differential operator; tensoring with `ω⁻¹` turns right modules into left ones through the transpose. -/
def dualityTarget : SheafOfModules.{u} (biOperatorSheaf X) :=
  (biModuleSheafify X).obj (formHomObj X)

end ClassicalLanglands

end
