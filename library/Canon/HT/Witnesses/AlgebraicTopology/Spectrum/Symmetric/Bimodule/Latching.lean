import Canon.AlgebraicTopology.Spectrum.Symmetric.Bimodule.Latching
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.SingleHomology

open CategoryTheory Limits Pretriangulated

universe v u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Bimodule.Latching

section General

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] (U : D)

/-- `π_k = [U, (-)⟦-k⟧]`. -/
abbrev piFun (k : ℤ) : D ⥤ AddCommGrpCat.{v} :=
  shiftFunctor D (-k) ⋙ preadditiveCoyoneda.obj (Opposite.op U)

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `π_k(f)(w) = w ≫ f⟦-k⟧'`. -/
theorem piFun_map_apply (k : ℤ) {X Y : D} (f : X ⟶ Y) (w : (piFun U k).obj X) :
    (piFun U k).map f w = (w : U ⟶ X⟦-k⟧) ≫ f⟦-k⟧' := rfl

/-- The unit class `ι_k · 1 : U ≅ U⟦k⟧⟦-k⟧`. -/
noncomputable def unitCls (k : ℤ) : U ⟶ (U⟦k⟧)⟦-k⟧ :=
  (shiftFunctorCompIsoId D k (-k) (add_neg_cancel k)).inv.app U

/-- A class `y ∈ π_b(U⟦0⟧)` as a shifted endomorphism of `U`. -/
noncomputable def untw {b : ℤ} (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧) : ShiftedHom U U (-b) :=
  y ≫ ((shiftFunctorZero D ℤ).hom.app U)⟦-b⟧'

/-- The product `w · y = ȳ ∘ w` of shifted morphisms. -/
noncomputable def actFun (X : D) {a b c : ℤ} (h : a + b = c) (w : ShiftedHom U X (-a))
    (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧) : ShiftedHom U X (-c) :=
  (untw U y).comp w (by omega)

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- The unit `U ≅ U⟦k⟧⟦m⟧` at `k = m = 0`, untwisted, is the identity. -/
theorem unit_zero_zero (k m : ℤ) (h : k + m = 0) (hk : k = 0) (hm : m = 0) :
    (shiftFunctorCompIsoId D k m h).inv.app U ≫
        ((shiftFunctorZero' D k hk).hom.app U)⟦m⟧' = ShiftedHom.mk₀ m hm (𝟙 U) := by
  subst hk hm
  simp [shiftFunctorCompIsoId_zero_zero_inv_app, ShiftedHom.mk₀, shiftFunctorZero',
    ← Functor.map_comp]

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `ι₀ · 1`, untwisted, is the identity of `U` in degree `-0`. -/
theorem untw_unitCls_zero :
    untw U (unitCls U 0) = ShiftedHom.mk₀ (-0 : ℤ) neg_zero (𝟙 U) := by
  have := unit_zero_zero U 0 (-0) (add_neg_cancel 0) rfl neg_zero
  simpa [untw, unitCls, shiftFunctorZero'] using this

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `untw` of a product `y · z` in `π_*(U⟦0⟧)` is the product of shifted morphisms. -/
theorem untw_actFun {b c d : ℤ} (h : b + c = d) (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧)
    (z : U ⟶ (U⟦(0 : ℤ)⟧)⟦-c⟧) :
    untw U (actFun U (U⟦(0 : ℤ)⟧) h y z) = (untw U z).comp (untw U y) (by omega) := by
  have e : ∀ {m : ℤ} (x : U ⟶ (U⟦(0 : ℤ)⟧)⟦m⟧), x ≫ ((shiftFunctorZero D ℤ).hom.app U)⟦m⟧' =
      ShiftedHom.comp (X := U) (Y := U⟦(0 : ℤ)⟧) x
        (ShiftedHom.mk₀ (0 : ℤ) rfl ((shiftFunctorZero D ℤ).hom.app U)) (zero_add m) :=
    fun x => (ShiftedHom.comp_mk₀ x (0 : ℤ) rfl _).symm
  simp only [actFun, untw]
  simp only [e]
  rw [ShiftedHom.comp_assoc _ _ _ _ (zero_add _) (by omega)]

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `w · y` is additive in `y`. -/
theorem actFun_add_right (X : D) {a b c : ℤ} (h : a + b = c) (w : ShiftedHom U X (-a))
    (y₁ y₂ : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧) :
    actFun U X h w (y₁ + y₂) = actFun U X h w y₁ + actFun U X h w y₂ := by
  simp [actFun, untw]

/-- `w · y` is additive in `w`. -/
theorem actFun_add_left (X : D) {a b c : ℤ} (h : a + b = c) (w₁ w₂ : ShiftedHom U X (-a))
    (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧) :
    actFun U X h (w₁ + w₂) y = actFun U X h w₁ y + actFun U X h w₂ y := by
  simp [actFun]

/-- The action as a biadditive map. -/
noncomputable def actHom (X : D) {a b c : ℤ} (h : a + b = c) :
    (piFun U a).obj X →+ (piFun U b).obj (U⟦(0 : ℤ)⟧) →+ (piFun U c).obj X :=
  AddMonoidHom.mk' (fun w => AddMonoidHom.mk' (fun y => actFun U X h w y)
      (actFun_add_right U X h w))
    (fun w₁ w₂ => AddMonoidHom.ext fun y => actFun_add_left U X h w₁ w₂ y)

/-- `actHom` evaluates to `actFun`. -/
theorem actHom_apply (X : D) {a b c : ℤ} (h : a + b = c) (w : ShiftedHom U X (-a))
    (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧) : actHom U X h w y = actFun U X h w y := rfl

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- The action is natural in `X`. -/
theorem actFun_naturality {X Y : D} (f : X ⟶ Y) {a b c : ℤ} (h : a + b = c)
    (w : ShiftedHom U X (-a)) (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧) :
    actFun U X h w y ≫ f⟦-c⟧' = actFun U Y h (w ≫ f⟦-a⟧') y := by
  simp only [actFun, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  congr 2
  exact ((shiftFunctorAdd' D (-a) (-b) (-c) (by omega)).inv.naturality f).symm

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- The unit law. -/
theorem actFun_unit (X : D) {a : ℤ} (w : ShiftedHom U X (-a)) :
    actFun U X (add_zero a) w (unitCls U 0) = w := by
  change (untw U (unitCls U 0)).comp w _ = w
  rw [untw_unitCls_zero]
  exact ShiftedHom.mk₀_id_comp _ _ w

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- Associativity. -/
theorem actFun_assoc (X : D) {a b c d e f : ℤ} (h₁ : a + b = e) (h₂ : e + c = f)
    (h₃ : b + c = d) (h₄ : a + d = f) (w : ShiftedHom U X (-a)) (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧)
    (z : U ⟶ (U⟦(0 : ℤ)⟧)⟦-c⟧) :
    actFun U X h₂ (actFun U X h₁ w y) z = actFun U X h₄ w (actFun U _ h₃ y z) := by
  change (untw U z).comp ((untw U y).comp w _) _ =
    (untw U (actFun U (U⟦(0 : ℤ)⟧) h₃ y z)).comp w _
  rw [untw_actFun, ShiftedHom.comp_assoc _ _ _ _ _ (by omega)]

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `ι₀ · 1` is the shifted morphism of degree `-0` given by `U ≅ U⟦0⟧`. -/
theorem unitCls_zero : (unitCls U 0 : ShiftedHom U (U⟦(0 : ℤ)⟧) (-0)) =
    ShiftedHom.mk₀ (-0 : ℤ) neg_zero ((shiftFunctorZero D ℤ).inv.app U) := by
  have h := untw_unitCls_zero U
  unfold untw at h
  have e : unitCls U 0 = ShiftedHom.mk₀ (-0 : ℤ) neg_zero (𝟙 U) ≫
      ((shiftFunctorZero D ℤ).inv.app U)⟦-0⟧' := by
    rw [← h, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [e]
  simp only [ShiftedHom.mk₀, Category.id_comp]
  exact ((shiftFunctorZero' D (-0 : ℤ) neg_zero).inv.naturality _).symm

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- The left unit law `(ι₀ · 1) · y = y`. -/
theorem unit_actFun {b : ℤ} (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧) :
    actFun U (U⟦(0 : ℤ)⟧) (zero_add b) (unitCls U 0) y = y := by
  change (untw U y).comp (unitCls U 0) _ = y
  rw [unitCls_zero, ShiftedHom.comp_mk₀]
  simp [untw, ← Functor.map_comp]

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `ι_k · 1` is an isomorphism. -/
instance unitCls_isIso (k : ℤ) : IsIso (unitCls U k) := by
  unfold unitCls
  infer_instance

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `(ι_k · 1) · −` is bijective (composition with isomorphisms). -/
theorem unitCls_actFun_bijective (k l m : ℤ) (h : k + l = m) :
    Function.Bijective (actFun U (U⟦k⟧) h (unitCls U k)) := by
  let g : (U⟦(0 : ℤ)⟧)⟦-l⟧ ⟶ (U⟦k⟧)⟦-m⟧ := ((shiftFunctorZero D ℤ).hom.app U)⟦-l⟧' ≫
    (unitCls U k)⟦-l⟧' ≫ (shiftFunctorAdd' D (-k) (-l) (-m) (by omega)).inv.app _
  have e : actFun U (U⟦k⟧) h (unitCls U k) = fun y => y ≫ g := by
    funext y
    simp [actFun, untw, ShiftedHom.comp, g]
  have : IsIso g := by
    have : IsIso (unitCls U k) := unitCls_isIso U k
    dsimp only [g]
    infer_instance
  rw [e]
  exact ⟨fun x y hxy => by simpa using congrArg (· ≫ inv g) hxy,
    fun z => ⟨z ≫ inv g, by simp⟩⟩

/-- The identification `X⟦-k⟧ ≅ X⟦1⟧⟦-(1+k)⟧`. -/
noncomputable abbrev suspAdd (k : ℤ) : shiftFunctor D (-k) ≅ shiftFunctor D (1 : ℤ) ⋙
    shiftFunctor D (-(1 + k)) :=
  shiftFunctorAdd' D 1 (-(1 + k)) (-k) (by omega)

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `suspAdd` followed by its inverse. -/
theorem suspAdd_hom_inv (k : ℤ) {X : D} (w : U ⟶ X⟦-k⟧) :
    (w ≫ (suspAdd k).hom.app X) ≫ (suspAdd k).inv.app X = w := by
  simp

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- The inverse of `suspAdd` followed by `suspAdd`. -/
theorem suspAdd_inv_hom (k : ℤ) {X : D} (w : U ⟶ (X⟦(1 : ℤ)⟧)⟦-(1 + k)⟧) :
    (w ≫ (suspAdd k).inv.app X) ≫ (suspAdd k).hom.app X = w := by
  simp

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `suspAdd` is natural. -/
theorem suspAdd_naturality (k : ℤ) {X Y : D} (f : X ⟶ Y) (w : U ⟶ X⟦-k⟧) :
    (w ≫ f⟦-k⟧') ≫ (suspAdd k).hom.app Y =
      (w ≫ (suspAdd k).hom.app X) ≫ (f⟦(1 : ℤ)⟧')⟦-(1 + k)⟧' := by
  rw [Category.assoc, Category.assoc, (suspAdd k).hom.naturality f, Functor.comp_map]

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- `suspAdd` commutes with the action, `Σ(w · y) = Σ(w) · y` (associativity of the
shift isomorphisms; no sign). -/
theorem actFun_suspAdd (X : D) {a b c : ℤ} (h : a + b = c) (h' : 1 + a + b = 1 + c)
    (w : ShiftedHom U X (-a)) (y : U ⟶ (U⟦(0 : ℤ)⟧)⟦-b⟧) :
    actFun U X h w y ≫ (suspAdd c).hom.app X =
      actFun U (X⟦(1 : ℤ)⟧) h' (w ≫ (suspAdd a).hom.app X) y := by
  simp only [actFun, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  congr 2
  rw [← cancel_epi ((shiftFunctorAdd' D (-a) (-b) (-c) (by omega)).hom.app X),
    Iso.hom_inv_id_app_assoc, shiftFunctorAdd'_assoc_hom_app_assoc (1 : ℤ) (-(1 + a)) (-b) (-a)
      (-(1 + c)) (-c) (by omega) (by omega) (by omega)]
  simp

/-- `π_k X ≅ π_{1+k}(X⟦1⟧)` from `X⟦-k⟧ ≅ X⟦1⟧⟦-(1+k)⟧`. -/
noncomputable def suspIso (k : ℤ) : piFun U k ≅ shiftFunctor D (1 : ℤ) ⋙ piFun U (1 + k) :=
  NatIso.ofComponents
    (fun X => AddEquiv.toAddCommGrpIso
      { toFun := fun w => (w : U ⟶ X⟦-k⟧) ≫ (suspAdd k).hom.app X
        invFun := fun w => (w : U ⟶ (X⟦(1 : ℤ)⟧)⟦-(1 + k)⟧) ≫ (suspAdd k).inv.app X
        left_inv := fun w => suspAdd_hom_inv U k w
        right_inv := fun w => suspAdd_inv_hom U k w
        map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ })
    (fun f => by
      ext w
      exact suspAdd_naturality U k f w)

/-- The evaluation data of Construction 2.5 attached to an object `U` of a pretriangulated
category: `S^k ∧ R = U⟦k⟧`, `π_k X = [U, X⟦-k⟧]`, the action by composition. -/
noncomputable def ofObject [HasZeroObject D] [Pretriangulated D] : UnitEvaluation.{v} D where
  unitObj k := U⟦k⟧
  π := piFun U
  additive _ := inferInstance
  unitClass k := unitCls U k
  act X _ _ _ h := actHom U X h
  map_act f a b c h w y := actFun_naturality U f h w y
  act_unitClass X a w := actFun_unit U X w
  unitClass_act y := unit_actFun U y
  act_unitClass_bijective k l m h := unitCls_actFun_bijective U k l m h
  act_assoc X a b c d e f h₁ h₂ h₃ h₄ w y z := actFun_assoc U X h₁ h₂ h₃ h₄ w y z
  susp k := suspIso U k
  susp_act X a b c h h' w y := actFun_suspAdd U X h h' w y
  ev_bijective k X := by
    have e : (fun α : U⟦k⟧ ⟶ X => (piFun U k).map α (unitCls U k)) =
        fun α => unitCls U k ≫ α⟦-k⟧' := rfl
    rw [e]
    change Function.Bijective ((fun g => unitCls U k ≫ g) ∘ (shiftFunctor D (-k)).map)
    refine Function.Bijective.comp ⟨fun x y h => ?_, fun g => ⟨(shiftFunctorCompIsoId D k (-k)
        (add_neg_cancel k)).hom.app U ≫ g, ?_⟩⟩
      ⟨Functor.map_injective _, Functor.map_surjective _⟩
    · have := congrArg
        (fun t => (shiftFunctorCompIsoId D k (-k) (add_neg_cancel k)).hom.app U ≫ t) h
      simpa [unitCls] using this
    · change unitCls U k ≫ _ ≫ g = g
      simp [unitCls]

end General

section KAb

/-- The homotopy category `K(Ab)` of cochain complexes of abelian groups (pretriangulated by
mapping cones). -/
abbrev KAb : Type 1 := HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)

/-- The cochain complex `ℤ` concentrated in degree `0`. -/
noncomputable def zeeC : CochainComplex AddCommGrpCat.{0} ℤ :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj (AddCommGrpCat.of ℤ)

/-- `ℤ` in degree `0`, as an object of `K(Ab)`. -/
noncomputable def zee : KAb := (HomotopyCategory.quotient _ _).obj zeeC

/-- The identity of `ℤ[0]` is not null-homotopic: it induces the identity of `H⁰ = ℤ`. -/
theorem zee_id_ne_zero : 𝟙 zee ≠ 0 := by
  intro h
  change 𝟙 ((HomotopyCategory.quotient _ _).obj zeeC) = 0 at h
  rw [← (HomotopyCategory.quotient _ _).map_id, ← (HomotopyCategory.quotient _ _).map_zero] at h
  have hh := (HomotopyCategory.homotopyOfEq _ _ h).homologyMap_eq 0
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hh
  let e : zeeC.homology 0 ≅ AddCommGrpCat.of ℤ :=
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (0 : ℤ)
    (AddCommGrpCat.of ℤ)
  have h1 : 𝟙 (AddCommGrpCat.of ℤ) = 0 := by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom]
    rw [hh, Limits.zero_comp, Limits.comp_zero]
  have := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f.hom (1 : ℤ)) h1
  simp at this

/-- Toda-bracket evaluation data in `K(Ab)` at the unit `ℤ[0]` (the analogue of `D(R)` for
`R = Hℤ`): `S^k ∧ R = ℤ[k]`, `π_k X = [ℤ, X⟦-k⟧] = H^{-k}(X)`, `π_*ℤ = ℤ` in degree `0`, the
action of `π_*ℤ` by composition. -/
noncomputable def homotopyZ : UnitEvaluation.{0} KAb := ofObject zee

/-- Nondegeneracy: the class `ι₀ · 1 ∈ π₀(ℤ)` of `homotopyZ` is nonzero. -/
theorem homotopyZ_unitClass_ne_zero : homotopyZ.unitClass 0 ≠ 0 := by
  intro h
  apply zee_id_ne_zero
  change unitCls zee 0 = 0 at h
  unfold unitCls at h
  have := (shiftFunctorCompIsoId KAb (0 : ℤ) (-0) (add_neg_cancel 0)).inv_hom_id_app zee
  rw [h, Limits.zero_comp] at this
  exact this.symm

end KAb

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Bimodule.Latching
