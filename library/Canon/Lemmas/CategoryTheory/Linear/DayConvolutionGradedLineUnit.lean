/-
The unit of the presheaves on the graded lines: its universal element and the unitors of Day
convolution.
-/
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionGradedLine

/-!
# The unit of Day convolution over the graded lines

The unit of the presheaves on the graded lines is the graded module with `k` in degree zero. The
scalar one is a universal element of it at the unit line, and the unitors are those of Day
convolution.
-/

universe w

namespace CategoryTheory.Linear.GradedLine

open Opposite MonoidalCategory Limits GradedObject.Monoidal
open scoped ExternalProduct

variable {k : Type w} [CommRing k] (q : kˣ)

section FromUnit

variable (V : GradedObject ℤ (ModuleCat.{w} k))

/-- The morphism from the unit of the graded modules to a graded module with a given component
in degree zero. -/
noncomputable def fromUnit (v : 𝟙_ (ModuleCat.{w} k) ⟶ V 0) :
    𝟙_ (GradedObject ℤ (ModuleCat.{w} k)) ⟶ V := fun n =>
  if h : n = 0 then
    eqToHom (by subst h; rfl) ≫ (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).hom ≫ v ≫
      eqToHom (by subst h; rfl)
  else (isInitialTensorUnitApply (C := ModuleCat.{w} k) n h).to _

/-- The component in degree zero of the morphism from the unit with the given component. -/
theorem fromUnit_zero (v : 𝟙_ (ModuleCat.{w} k) ⟶ V 0) :
    fromUnit V v 0 = (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).hom ≫ v := by
  simp [fromUnit]

/-- The left unitor of the graded modules on the component of degrees `0` and `i`. -/
theorem ι_leftUnitor_hom (i n : ℤ) (h : 0 + i = n) :
    (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv ▷ V i ≫
        ιTensorObj (𝟙_ (GradedObject ℤ (ModuleCat.{w} k))) V 0 i n h ≫ (λ_ V).hom n =
      (λ_ (V i)).hom ≫ act V 1 i n := by
  obtain rfl : i = n := by omega
  rw [act_self, one_smul, Category.comp_id]
  have e : (λ_ V).inv i = (λ_ (V i)).inv ≫
      (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv ▷ V i ≫
        ιTensorObj (𝟙_ (GradedObject ℤ (ModuleCat.{w} k))) V 0 i i h :=
    leftUnitor_inv_apply V i
  have e' := congrArg (fun f => (λ_ (V i)).hom ≫ f ≫ (λ_ V).hom i) e
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at e'
  rw [← e', Iso.inv_hom_id_eval, Category.comp_id]

/-- The right unitor of the graded modules on the component of degrees `i` and `0`. -/
theorem ι_rightUnitor_hom (i n : ℤ) (h : i + 0 = n) :
    V i ◁ (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv ≫
        ιTensorObj V (𝟙_ (GradedObject ℤ (ModuleCat.{w} k))) i 0 n h ≫ (ρ_ V).hom n =
      (ρ_ (V i)).hom ≫ act V 1 i n := by
  obtain rfl : i = n := by omega
  rw [act_self, one_smul, Category.comp_id]
  have e : (ρ_ V).inv i = (ρ_ (V i)).inv ≫
      V i ◁ (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv ≫
        ιTensorObj V (𝟙_ (GradedObject ℤ (ModuleCat.{w} k))) i 0 i h :=
    rightUnitor_inv_apply V i
  have e' := congrArg (fun f => (ρ_ (V i)).hom ≫ f ≫ (ρ_ V).hom i) e
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at e'
  rw [← e', Iso.inv_hom_id_eval, Category.comp_id]

end FromUnit

/-- The universal element of the unit of Day convolution over the graded lines: the scalar one
in degree zero. -/
noncomputable def dayUnitElement :
    𝟙_ (ModuleCat.{w} k) ⟶
      (𝟙_ (LeftModule k (GradedLine q))).obj.obj (op (𝟙_ (GradedLine q))) :=
  (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv

/-- The scalar one in degree zero is a universal element of the unit of the presheaves on the
graded lines: a morphism from the unit is determined by its value on it, which is arbitrary. -/
theorem existsUnique_dayUnitElement_desc (H : LeftModule k (GradedLine q))
    (v : 𝟙_ (ModuleCat.{w} k) ⟶ H.obj.obj (op (𝟙_ (GradedLine q)))) :
    ∃! β : 𝟙_ (LeftModule k (GradedLine q)) ⟶ H,
      dayUnitElement q ≫ β.hom.app (op (𝟙_ (GradedLine q))) = v := by
  refine ⟨(const q).map (fromUnit ((ev q).obj H) v) ≫ (constEvIso q H).hom, ?_, fun β hβ => ?_⟩
  · have h0 := fromUnit_zero ((ev q).obj H) v
    refine (congrArg (fun f => (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv ≫ f ≫ 𝟙 _)
      h0).trans ?_
    rw [Category.comp_id]
    exact (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv_hom_id_assoc v
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
    obtain ⟨⟨n⟩⟩ := a
    by_cases hn : n = 0
    · subst hn
      have h0 := fromUnit_zero ((ev q).obj H) v
      refine Eq.trans ?_ (congrArg (fun f => f ≫ 𝟙 _) h0).symm
      subst hβ
      rw [Category.comp_id]
      exact ((tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).hom_inv_id_assoc _).symm
    · exact (isInitialTensorUnitApply (C := ModuleCat.{w} k) n hn).hom_ext _ _

/-- The left unitor of the presheaves on the graded lines is that of Day convolution: on the
universal element it is the left unitor of modules followed by the action of the left unitor of
the lines. -/
theorem dayUnit_leftUnitor (F : LeftModule k (GradedLine q)) (X : GradedLine q) :
    dayUnitElement q ▷ F.obj.obj (op X) ≫
        (dayUnit q (𝟙_ (LeftModule k (GradedLine q))) F).app (op (𝟙_ (GradedLine q)), op X) ≫
        (λ_ F).hom.hom.app (op (𝟙_ (GradedLine q) ⊗ X)) =
      (λ_ (F.obj.obj (op X))).hom ≫ F.obj.map (λ_ X).hom.op := by
  obtain ⟨i⟩ := X
  rw [map_eq_act]
  change (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv ▷ (ev q).obj F i ≫
      ιTensorObj (𝟙_ (GradedObject ℤ (ModuleCat.{w} k))) ((ev q).obj F) 0 i (0 + i) rfl ≫
        (λ_ ((ev q).obj F)).hom (0 + i) ≫ 𝟙 _ =
    (λ_ ((ev q).obj F i)).hom ≫ act ((ev q).obj F) (scalar (λ_ (⟨i⟩ : GradedLine q)).hom) i (0 + i)
  rw [Category.comp_id, scalar_leftUnitor_hom]
  exact ι_leftUnitor_hom ((ev q).obj F) i (0 + i) rfl

/-- The right unitor of the presheaves on the graded lines is that of Day convolution: on the
universal element it is the right unitor of modules followed by the action of the right unitor
of the lines. -/
theorem dayUnit_rightUnitor (F : LeftModule k (GradedLine q)) (X : GradedLine q) :
    F.obj.obj (op X) ◁ dayUnitElement q ≫
        (dayUnit q F (𝟙_ (LeftModule k (GradedLine q)))).app (op X, op (𝟙_ (GradedLine q))) ≫
        (ρ_ F).hom.hom.app (op (X ⊗ 𝟙_ (GradedLine q))) =
      (ρ_ (F.obj.obj (op X))).hom ≫ F.obj.map (ρ_ X).hom.op := by
  obtain ⟨i⟩ := X
  rw [map_eq_act]
  change (ev q).obj F i ◁ (tensorUnit₀ (I := ℤ) (C := ModuleCat.{w} k)).inv ≫
      ιTensorObj ((ev q).obj F) (𝟙_ (GradedObject ℤ (ModuleCat.{w} k))) i 0 (i + 0) rfl ≫
        (ρ_ ((ev q).obj F)).hom (i + 0) ≫ 𝟙 _ =
    (ρ_ ((ev q).obj F i)).hom ≫ act ((ev q).obj F) (scalar (ρ_ (⟨i⟩ : GradedLine q)).hom) i (i + 0)
  rw [Category.comp_id, scalar_rightUnitor_hom]
  exact ι_rightUnitor_hom ((ev q).obj F) i (i + 0) rfl

end CategoryTheory.Linear.GradedLine
