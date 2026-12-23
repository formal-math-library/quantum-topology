import Canon.ClassicalLanglands.DModule.OperatorFamily
import Canon.ClassicalLanglands.DModule.Transpose
import Canon.Lemmas.ClassicalLanglands.TopForm.Gluing

/-!
# Functions and top forms as settings for differential operators along morphisms

For a morphism `f : Y ⟶ Y'` of schemes over `k`, the functions and the top forms of the two
schemes are modules over the functions of `Y'`, on `Y` through `f`. The orders of differential
operators and of their transposes are bounded near every point.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {Y Y' : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- Functions on `V ⊆ Y'` as functions on an open `U ⊆ f⁻¹V`. -/
def pullbackSections (f : Y ⟶ Y') {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) :
    Γ(Y'.left, V) →ₐ[k] Γ(Y.left, U) where
  __ := (f.left.appLE V U h).hom
  commutes' c := by
    have e : Y'.hom.appLE ⊤ V (le_top.trans_eq Y'.hom.preimage_top.symm) ≫ f.left.appLE V U h =
        Y.hom.appLE ⊤ U (le_top.trans_eq Y.hom.preimage_top.symm) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      simp only [Over.w f]
    change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Y'.hom.appLE ⊤ V _) ≫ f.left.appLE V U h).hom c = _
    rw [Category.assoc, e]
    rfl

lemma pullbackSections_restrict (f : Y ⟶ Y') {U : Y.left.Opens} {V V' : Y'.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ V') (hV : V' ≤ V) (a : Γ(Y'.left, V)) :
    pullbackSections f (h.trans ((Opens.map f.left.base).map (homOfLE hV)).le) a =
      pullbackSections f h (restrictSections Y' hV a) :=
  (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE f.left h (homOfLE hV).op) a).symm

lemma restrict_pullbackSections (f : Y ⟶ Y') {U U' : Y.left.Opens} {V : Y'.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ V) (hU : U' ≤ U) (a : Γ(Y'.left, V)) :
    restrictSections Y hU (pullbackSections f h a) = pullbackSections f (hU.trans h) a :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map f.left h (homOfLE hU).op) a

/-- Functions acting on functions. -/
abbrev mulHom (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    Γ(X.left, U) →ₐ[k] Module.End k Γ(X.left, U) :=
  Algebra.lmul k Γ(X.left, U)

/-- Functions acting on top forms. -/
abbrev formMulHom (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    Γ(X.left, U) →ₐ[k] Module.End k (TopForm X U) :=
  Algebra.lsmul k k (TopForm X U)

/-- Restriction of forms, as a linear map. -/
def restrictFormLinear (X : Over (Spec (CommRingCat.of k))) {U U' : X.left.Opens} (h : U' ≤ U) :
    TopForm X U →ₗ[k] TopForm X U' where
  __ := TopForm.restrict h
  map_smul' c η := by
    rw [smul_eq_algebraMap_smul, RingHom.id_apply, smul_eq_algebraMap_smul]
    exact (TopForm.restrict_smul h _ η).trans (congrArg (· • _) (AlgHom.commutes _ c))

/-- Functions to functions along a morphism. -/
def functionSetting (f : Y ⟶ Y') : OperatorSetting f.left.base k where
  A V := Γ(Y'.left, V)
  M V := Γ(Y'.left, V)
  N U := Γ(Y.left, U)
  qM V := mulHom Y' V
  qN h := (mulHom Y _).comp (pullbackSections f h)
  resA h := restrictSections Y' h
  resM h := (restrictSections Y' h).toLinearMap
  resN h := (restrictSections Y h).toLinearMap
  resM_smul h a m := map_mul (restrictSections Y' h) a m
  qN_res h hV a := congrArg (mulHom Y _) (pullbackSections_restrict f h hV a)
  resN_smul h hU a n := (map_mul (restrictSections Y hU) _ n).trans
    (congrArg (· * _) (restrict_pullbackSections f h hU a))
  resA_id a := restrictSections_self Y' _ a
  resA_res h h' a := restrictSections_restrictSections Y' h h' a
  resM_id m := restrictSections_self Y' _ m
  resM_res h h' m := restrictSections_restrictSections Y' h h' m
  resN_id n := restrictSections_self Y _ n
  resN_res h h' n := restrictSections_restrictSections Y h h' n

/-- Top forms to top forms along a morphism. -/
def formSetting (f : Y ⟶ Y') : OperatorSetting f.left.base k where
  A V := Γ(Y'.left, V)
  M V := TopForm Y' V
  N U := TopForm Y U
  qM V := formMulHom Y' V
  qN h := (formMulHom Y _).comp (pullbackSections f h)
  resA h := restrictSections Y' h
  resM h := restrictFormLinear Y' h
  resN h := restrictFormLinear Y h
  resM_smul h a m := TopForm.restrict_smul h a m
  qN_res h hV a := congrArg (formMulHom Y _) (pullbackSections_restrict f h hV a)
  resN_smul h hU a n := (TopForm.restrict_smul hU _ n).trans
    (congrArg (· • _) (restrict_pullbackSections f h hU a))
  resA_id a := restrictSections_self Y' _ a
  resA_res h h' a := restrictSections_restrictSections Y' h h' a
  resM_id _ := rfl
  resM_res _ _ _ := rfl
  resN_id _ := rfl
  resN_res _ _ _ := rfl

/-- Top forms to functions on one scheme. -/
def formFunctionSetting (X : Over (Spec (CommRingCat.of k))) :
    OperatorSetting (𝟙 (X.left.toTopCat)) k where
  A V := Γ(X.left, V)
  M V := TopForm X V
  N U := Γ(X.left, U)
  qM V := formMulHom X V
  qN h := (mulHom X _).comp (restrictSections X h)
  resA h := restrictSections X h
  resM h := restrictFormLinear X h
  resN h := (restrictSections X h).toLinearMap
  resM_smul h a m := TopForm.restrict_smul h a m
  qN_res h hV a := congrArg (mulHom X _) (restrictSections_restrictSections X hV h a).symm
  resN_smul h hU a n := (map_mul (restrictSections X hU) _ n).trans
    (congrArg (· * _) (restrictSections_restrictSections X h hU a))
  resA_id a := restrictSections_self X _ a
  resA_res h h' a := restrictSections_restrictSections X h h' a
  resM_id _ := rfl
  resM_res _ _ _ := rfl
  resN_id n := restrictSections_self X _ n
  resN_res h h' n := restrictSections_restrictSections X h h' n

/-- An operator of bounded order is one for the actions by multiplication. -/
lemma isOrderLE_lsmul {A M N : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module A N]
    [IsScalarTower k A N] {n : ℕ} {P : M →ₗ[k] N} (hP : IsDifferentialOperatorLE A n P) :
    IsOrderLE (Algebra.lsmul k k M (A := A)) (Algebra.lsmul k k N (A := A)) n P := by
  induction n generalizing P with
  | zero => exact isOrderLE_zero_iff.2 hP
  | succ n ih => exact isOrderLE_succ_iff.2 fun a => ih (hP a)

/-- The order of a differential operator is bounded near every point. -/
lemma exists_order_operator {U : Y.left.Opens} (Q : differentialOperatorsOn Y U) :
    ∀ x ∈ U, ∃ W : Y.left.Opens, x ∈ W ∧ ∃ n, ∀ V : {V : Y.left.Opens // V ≤ U}, V.1 ≤ W →
      IsOrderLE (mulHom Y V.1) (mulHom Y V.1) n (Q.1 V) := by
  intro x hx
  obtain ⟨W, hW, n, hn⟩ := Q.2.2 x hx
  exact ⟨W, hW, n, fun V hV =>
    IsOrderLE.change id (fun _ => rfl) (fun _ => rfl) (isOrderLE_lsmul (hn V hV))⟩

/-- An operator on forms from the generating pairs has bounded order. -/
lemma exists_order_of_mem_transposePairs {W : Y.left.Opens}
    {p : differentialOperatorsOn Y W × (formOperatorsOn Y W)ᵐᵒᵖ} (hp : p ∈ transposePairs Y W) :
    ∃ n, ∀ V : {V : Y.left.Opens // V ≤ W},
      IsOrderLE (formMulHom Y V.1) (formMulHom Y V.1) n (p.2.unop.1 V) := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨a, rfl⟩ | ⟨θ, rfl⟩ := hp
    · refine ⟨0, fun V => isOrderLE_zero_iff.2 fun b η => ?_⟩
      change restrictSections Y V.2 a • b • η = b • restrictSections Y V.2 a • η
      exact smul_comm _ _ _
    · refine ⟨1, fun V => isOrderLE_succ_iff.2 fun b => isOrderLE_zero_iff.2 fun c η => ?_⟩
      change -TopForm.lieDerivative (restrictVectorField V.2 θ) (b • c • η) -
          b • -TopForm.lieDerivative (restrictVectorField V.2 θ) (c • η) =
        c • (-TopForm.lieDerivative (restrictVectorField V.2 θ) (b • η) -
          b • -TopForm.lieDerivative (restrictVectorField V.2 θ) η)
      simp only [TopForm.lieDerivative_smul, smul_add, smul_neg, smul_sub, smul_comm b]
      abel
  | algebraMap c =>
    refine ⟨0, fun V => isOrderLE_zero_iff.2 fun b η => ?_⟩
    change c • b • η = b • c • η
    exact smul_comm _ _ _
  | add p q _ _ hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨max n m, fun V => ((hn V).mono (le_max_left n m)).add ((hm V).mono (le_max_right n m))⟩
  | mul p q _ _ hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨m + n, fun V => (hm V).comp (hn V)⟩

section Field

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- The order of a transpose is bounded near every point. -/
lemma exists_order_transpose {U : X.left.Opens} (Q : differentialOperatorsOn X U) :
    ∀ x ∈ U, ∃ W : X.left.Opens, x ∈ W ∧ ∃ n, ∀ V : {V : X.left.Opens // V ≤ U}, V.1 ≤ W →
      IsOrderLE (formMulHom X V.1) (formMulHom X V.1) n ((transpose X U Q).unop.1 V) := by
  intro x hx
  obtain ⟨W, h, hxW, hW⟩ := (mem_transposeGraph X).1 (prod_transpose_mem X Q) x hx
  obtain ⟨n, hn⟩ := exists_order_of_mem_transposePairs hW
  exact ⟨W, hxW, n, fun V hV => hn ⟨V.1, hV⟩⟩

end Field

end ClassicalLanglands
