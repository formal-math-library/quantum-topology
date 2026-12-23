/-
The free cover of a module on a diagram of graded rings, open by open.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The free cover is free on every open

At an open `V` the sum over the weights of the free cover `⨁ A, M A ⊗ Hom(A, -)` of a module on a
diagram of graded rings is the free module of the functions on `V` spanned by the values of the
module at the opens and weights `A` with `V` inside `A`.  So at every open the bar complex of a
module is a resolution of the sum of its weights by free modules, and derived tensor products are
computed open by open over the rings of functions.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.totFreeCoverEquiv`
* `AlgebraicGeometry.GradedRingDiagram.free_tot_freeCover`
-/

open CategoryTheory CategoryTheory.Linear.RightModule DirectSum TensorProduct LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} (M : X.Modules) (V : P)

/-- The free module spanned by the values over the open `V`. -/
abbrev FreeSections : Type :=
  ⨁ A : {A : X.Site // A.pos ≤ V}, X.ring V ⊗[ℂ] M.obj.obj A.1

/-- Restriction to `V` in the same weight. -/
def toOpen {A : X.Site} (h : A.pos ≤ V) : A ⟶ (⟨V, A.wt⟩ : X.Site) :=
  Site.homMk (U := A.pos) (w := A.wt) h (show (1 : X.ring V) ∈ X.piece V (A.wt - A.wt) by
    rw [sub_self]
    exact one_mem_piece V)

theorem toOpen_coe {A : X.Site} (h : A.pos ≤ V) : (toOpen (X := X) V h).1 = 1 :=
  Subtype.coe_mk 1 _

/-- Restricting to `V` first does not change a function on `V`. -/
theorem toOpen_comp_coe {A : X.Site} (h : A.pos ≤ V) {d : ℤ}
    (g : (⟨V, A.wt⟩ : X.Site) ⟶ ⟨V, d⟩) : (toOpen V h ≫ g).1 = g.1 := by
  refine (Site.comp_coe_eq (toOpen V h) g le_rfl).trans ?_
  rw [toOpen_coe, map_one, one_mul]

open scoped Classical in
/-- The map from the free module. -/
def freeSectionsMap : FreeSections M V →ₗ[X.ring V] Tot ((freeCover ℂ X.Site).obj M) V :=
  DirectSum.toModule (X.ring V) _ _ fun A =>
    ((totOf ((freeCover ℂ X.Site).obj M) V A.1.wt ∘ₗ incl (corep ℂ) M A.1 ⟨V, A.1.wt⟩) ∘ₗ
      (TensorProduct.mk ℂ (M.obj.obj A.1) (A.1 ⟶ (⟨V, A.1.wt⟩ : X.Site))).flip
        (toOpen V A.2)).liftBaseChange (X.ring V)

open scoped Classical in
/-- Its inverse on the summand at `A`, in weight `d`. -/
def sectionsBack (A : X.Site) (d : ℤ) :
    M.obj.obj A ⊗[ℂ] (A ⟶ (⟨V, d⟩ : X.Site)) →ₗ[ℂ] FreeSections M V :=
  if h : A.pos ≤ V then
    DirectSum.lof ℂ {A : X.Site // A.pos ≤ V} (fun A => X.ring V ⊗[ℂ] M.obj.obj A.1) ⟨A, h⟩ ∘ₗ
      (TensorProduct.comm ℂ (M.obj.obj A) (X.ring V)).toLinearMap ∘ₗ
        (Site.homSubmodule A (⟨V, d⟩ : X.Site)).subtype.lTensor (M.obj.obj A)
  else 0

open scoped Classical in
/-- The inverse. -/
def freeSectionsBack : Tot ((freeCover ℂ X.Site).obj M) V →ₗ[ℂ] FreeSections M V :=
  DirectSum.toModule ℂ ℤ _ fun d => DirectSum.toModule ℂ X.Site _ fun A => sectionsBack M V A d

open scoped Classical in
theorem freeSectionsMap_tmul (A : {A : X.Site // A.pos ≤ V}) {d : ℤ} (f : A.1 ⟶ (⟨V, d⟩ : X.Site))
    (x : M.obj.obj A.1) :
    freeSectionsMap M V (DirectSum.lof ℂ _ _ A (f.1 ⊗ₜ x)) =
      totOf _ V d (incl (corep ℂ) M A.1 ⟨V, d⟩ (x ⊗ₜ f)) := by
  show freeSectionsMap M V (DirectSum.lof (X.ring V) _ _ A (f.1 ⊗ₜ x)) = _
  unfold freeSectionsMap
  erw [DirectSum.toModule_lof, LinearMap.liftBaseChange_tmul]
  show f.1 • totOf _ V A.1.wt (incl (corep ℂ) M A.1 ⟨V, A.1.wt⟩ (x ⊗ₜ toOpen V A.2)) = _
  rw [smul_totOf (show A.1.wt + (d - A.1.wt) = d by ring) f.2.1]
  refine congrArg (totOf _ V d) ?_
  refine (familySum_map_incl (corep ℂ) M A.1 _ x _).trans ?_
  refine congrArg (fun g => incl (corep ℂ) M A.1 ⟨V, d⟩ (x ⊗ₜ g)) (Subtype.ext ?_)
  exact (toOpen_comp_coe V A.2 (Site.homMk le_rfl _)).trans (Subtype.coe_mk f.1 _)

open scoped Classical in
theorem freeSectionsMap_back (z : Tot ((freeCover ℂ X.Site).obj M) V) :
    freeSectionsMap M V (freeSectionsBack M V z) = z := by
  have key : ((freeSectionsMap M V).restrictScalars ℂ) ∘ₗ freeSectionsBack M V = LinearMap.id := by
    refine DirectSum.linearMap_ext ℂ fun d => DirectSum.linearMap_ext ℂ fun A =>
      TensorProduct.ext' fun x f => ?_
    show freeSectionsMap M V (DirectSum.toModule ℂ ℤ _ _ (totOf _ V d
        (incl (corep ℂ) M A ⟨V, d⟩ (x ⊗ₜ f)))) = totOf _ V d (incl (corep ℂ) M A ⟨V, d⟩ (x ⊗ₜ f))
    erw [DirectSum.toModule_lof]
    unfold incl
    erw [DirectSum.toModule_lof]
    unfold sectionsBack
    by_cases h : A.pos ≤ V
    · rw [dif_pos h]
      exact freeSectionsMap_tmul M V ⟨A, h⟩ f x
    · rw [dif_neg h]
      show freeSectionsMap M V 0 = _
      rw [map_zero, show f = 0 from Subtype.ext (f.2.2 h),
        TensorProduct.tmul_zero]
      erw [map_zero, map_zero]; rfl
  exact LinearMap.congr_fun key z

open scoped Classical in
theorem freeSectionsBack_map (z : FreeSections M V) :
    freeSectionsBack M V (freeSectionsMap M V z) = z := by
  have key : freeSectionsBack M V ∘ₗ (freeSectionsMap M V).restrictScalars ℂ = LinearMap.id := by
    refine DirectSum.linearMap_ext ℂ fun A => TensorProduct.ext' fun g x => ?_
    show freeSectionsBack M V (freeSectionsMap M V (DirectSum.lof ℂ _ _ A (g ⊗ₜ x))) =
      DirectSum.lof ℂ _ _ A (g ⊗ₜ x)
    induction g using piece_induction with
    | hadd a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | hpiece i a ha =>
      let f : A.1 ⟶ (⟨V, A.1.wt + i⟩ : X.Site) :=
        Site.homMk (U := A.1.pos) (w := A.1.wt) A.2 (show a ∈ X.piece V (A.1.wt + i - A.1.wt) by
          rwa [add_sub_cancel_left])
      rw [show a = f.1 from (Subtype.coe_mk a _).symm, freeSectionsMap_tmul]
      unfold freeSectionsBack
      erw [DirectSum.toModule_lof]
      unfold incl
      erw [DirectSum.toModule_lof]
      unfold sectionsBack
      rw [dif_pos A.2]
      rfl
  exact LinearMap.congr_fun key z

/-- The sum of the weights of the free cover at an open is a free module over its functions. -/
def totFreeCoverEquiv : FreeSections M V ≃ₗ[X.ring V] Tot ((freeCover ℂ X.Site).obj M) V :=
  { freeSectionsMap M V with
    invFun := freeSectionsBack M V
    left_inv := freeSectionsBack_map M V
    right_inv := freeSectionsMap_back M V }

/-- The sum of the weights of the free cover at an open is free. -/
theorem free_tot_freeCover : Module.Free (X.ring V) (Tot ((freeCover ℂ X.Site).obj M) V) :=
  have : Module.Free (X.ring V) (FreeSections M V) :=
    Module.Free.of_basis (DFinsupp.basis fun A => Module.Free.chooseBasis (X.ring V)
      (X.ring V ⊗[ℂ] M.obj.obj A.1))
  Module.Free.of_equiv (totFreeCoverEquiv M V)

end AlgebraicGeometry.GradedRingDiagram
