import Canon.CategoryTheory.Monoidal.Fusion.Radford
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.CategoryTheory.SingleObj

universe w v u v₁ u₁ v₂ u₂

open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory

open MonoidalCategory MonoidalRightAction CategoryTheory.Bicategory

section ModLinear

variable {k : Type u} [CommRing k]

/-- The structure maps of a `k Mod`-linear functor are isomorphisms `F(m ⊙ᵣ V) ≅ F(m) ⊙ᵣ V`
(fails for a merely lax or oplax module structure).
Catalogue: qt-def-k-mod-linear-functor-between-module-categories. -/
theorem Functor.ModLinear.nonempty_iso {𝓜 : Type u₁} [Category.{v₁} 𝓜] {𝓝 : Type u₂}
    [Category.{v₂} 𝓝] [MonoidalRightAction (ModuleCat.{u} k) 𝓜]
    [MonoidalRightAction (ModuleCat.{u} k) 𝓝] (F : 𝓜 ⥤ 𝓝) [F.ModLinear k] (m : 𝓜)
    (V : ModuleCat.{u} k) : Nonempty (F.obj (m ⊙ᵣ V) ≅ F.obj m ⊙ᵣ V) :=
  ⟨(Functor.RightLinear.μᵣIso F m V).symm⟩

/-- Non-instance: on `k Mod` acting on itself, the constant functor at `k` (`k ≠ 0`) is not
`k Mod`-linear, since `η_0` would identify `k` with `k ⊗_k 0 = 0`.
Catalogue: qt-def-k-mod-linear-functor-between-module-categories. -/
theorem isEmpty_modLinear_const [Nontrivial k] :
    IsEmpty (((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k)).ModLinear k) := by
  refine ⟨fun _ => ?_⟩
  let e := Functor.RightLinear.μᵣIso ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k))
    (ModuleCat.of k k) (ModuleCat.of k PUnit.{u + 1})
  let f : k ≃ₗ[k] PUnit.{u + 1} := e.toLinearEquiv.symm.trans (TensorProduct.lid k PUnit.{u + 1})
  have : Subsingleton k := f.toEquiv.subsingleton
  exact not_subsingleton k this

open scoped ModuleCat.AlgebraTensor in
/-- Test (the source's action of `k Mod` on `R Mod`): `N ⊙ᵣ V` is `N ⊗_k V` as an `R`-module.
Catalogue: qt-def-k-mod-linear-functor-between-module-categories. -/
theorem AlgebraTensor.actionObj_eq {R : Type u₁} [Ring R] [Algebra k R] (N : ModuleCat.{u} R)
    (V : ModuleCat.{u} k) : N ⊙ᵣ V = ModuleCat.of R (TensorProduct k N V) :=
  rfl

open scoped ModuleCat.AlgebraTensor in
/-- The unitor of the action of `k Mod` on `R Mod` is `N ⊗_k k ≅ N`, `n ⊗ c ↦ c • n` with
`k` acting through `algebraMap k R`.
Catalogue: qt-def-k-mod-linear-functor-between-module-categories. -/
theorem AlgebraTensor.actionUnitIso_hom_tmul {R : Type u₁} [Ring R] [Algebra k R]
    (N : ModuleCat.{u} R) (n : N) (c : k) :
    (ρᵣ[ModuleCat.{u} k] N).hom (TensorProduct.tmul k n c) = algebraMap k R c • n :=
  rfl

open scoped ModuleCat.AlgebraTensor in
/-- The source's setting: for a `k`-algebra `R`, the identity functor of `R Mod` is `k Mod`-linear
for the action `N ⊙ᵣ V = N ⊗_k V` (`η_V = id`).
Catalogue: qt-def-k-mod-linear-functor-between-module-categories. -/
theorem nonempty_modLinear_id (R : Type u₁) [Ring R] [Algebra k R] :
    Nonempty ((𝟭 (ModuleCat.{u} R)).ModLinear k) :=
  ⟨{ μᵣ _ _ := 𝟙 _
     δᵣ _ _ := 𝟙 _
     μᵣ_comp_δᵣ _ _ := Category.id_comp _
     δᵣ_comp_μᵣ _ _ := Category.id_comp _ }⟩

end ModLinear

namespace Bicategory.MonoidalBicategory.RadfordData

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B} {X : B}

/-- Degenerate case: when the adjunction `ev^R ⊣ ev` of Lemma 20.1 is itself taken as the chosen
left adjoint `ev^L ⊣ ev`, the canonical identification `ev^R ≅ ev^L` is the identity.
Catalogue: qt-def-radford-isomorphism. -/
theorem ambidexIso_self (D : M.RadfordData X) :
    ({ D with evL := D.evR, adjL := D.ambidex } : M.RadfordData X).ambidexIso =
      Iso.refl D.evR :=
  Iso.ext (by
    simp only [ambidexIso, conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
      conjugateEquiv_symm_id])

/-- The canonical `ev^R → ev^L` is `ev^R → (ev^L ∘ ev) ∘ ev^R → ev^L ∘ (ev ∘ ev^R) → ev^L`, the
unit of `ev^L ⊣ ev` followed by the counit of `ev^R ⊣ ev`.
Catalogue: qt-def-radford-isomorphism. -/
theorem ambidexIso_hom (D : M.RadfordData X) :
    D.ambidexIso.hom = (Bicategory.leftUnitor D.evR).inv ≫ D.adjL.unit ▷ D.evR ≫
      (Bicategory.associator _ _ _).hom ≫ D.evL ◁ D.ambidex.counit ≫
        (Bicategory.rightUnitor D.evL).hom := by
  simp only [ambidexIso, conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
    conjugateEquiv_symm_apply', id_whiskerRight, whiskerLeft_id, Category.id_comp]

variable {h : M.pentagonator.Associahedron}
  (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator h M.tensorUnit M.twoUnitors)

/-- Degenerate case: in the situation of `ambidexIso_self`, the Radford isomorphism
`S_X ≅ S_X⁻¹` is the identity of `S_X`.
Catalogue: qt-def-radford-isomorphism. -/
theorem radfordIso_self (D : M.RadfordData X) :
    ({ D with evL := D.evR, adjL := D.ambidex } : M.RadfordData X).radfordIso Sm =
      Iso.refl (D.serreOf Sm D.evR) := by
  refine Iso.ext ?_
  change _ ◁ ((M.tensorHomIso (Iso.refl (𝟙 X))
    ({ D with evL := D.evR, adjL := D.ambidex } : M.RadfordData X).ambidexIso).hom ▷ _) = 𝟙 _
  rw [ambidexIso_self]
  simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight]
  exact whiskerLeft_id _ _

/-- Change of the chosen left adjoint: replacing `ev^L ⊣ ev` by another left adjoint `e ⊣ ev`
changes `S_X ≅ S_X⁻¹` by the Serre formula applied to the canonical `ev^L ≅ e` (the conjugate of
`𝟙 ev`); so the Radford isomorphism does not depend on the choice up to that identification.
Catalogue: qt-def-radford-isomorphism. -/
theorem radfordIso_comp (D : M.RadfordData X) {e : M.tensorUnit.unit ⟶ M.tensorObj X D.dual}
    (a : e ⊣ D.ev) :
    ({ D with evL := e, adjL := a } : M.RadfordData X).radfordIso Sm =
      D.radfordIso Sm ≪≫ whiskerLeftIso _ (whiskerRightIso (M.tensorHomIso (Iso.refl (𝟙 X))
        ((conjugateIsoEquiv a D.adjL).symm (Iso.refl D.ev))) _) := by
  refine Iso.ext ?_
  change _ ◁ ((M.tensorHomIso (Iso.refl (𝟙 X))
    ({ D with evL := e, adjL := a } : M.RadfordData X).ambidexIso).hom ▷ _) =
    _ ◁ ((M.tensorHomIso (Iso.refl (𝟙 X)) D.ambidexIso).hom ▷ _) ≫
    _ ◁ ((M.tensorHomIso (Iso.refl (𝟙 X))
      ((conjugateIsoEquiv a D.adjL).symm (Iso.refl D.ev))).hom ▷ _)
  have hA : ({ D with evL := e, adjL := a } : M.RadfordData X).ambidexIso =
      D.ambidexIso ≪≫ (conjugateIsoEquiv a D.adjL).symm (Iso.refl D.ev) :=
    Iso.ext (by
      simp only [ambidexIso, Iso.trans_hom, conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
        conjugateEquiv_symm_comp, Category.comp_id])
  have hT : (M.tensorHomIso (Iso.refl (𝟙 X))
      (D.ambidexIso ≪≫ (conjugateIsoEquiv a D.adjL).symm (Iso.refl D.ev))).hom =
      (M.tensorHomIso (Iso.refl (𝟙 X)) D.ambidexIso).hom ≫
        (M.tensorHomIso (Iso.refl (𝟙 X))
          ((conjugateIsoEquiv a D.adjL).symm (Iso.refl D.ev))).hom := by
    simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.trans_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.hom_ext (Category.id_comp _).symm rfl
  rw [hA, hT, comp_whiskerRight]
  exact whiskerLeft_comp _ _ _

/-- Characterisation (the Serre formula of Exercise 19.2): `serreOf e` is
`X → X ⊗ 1 → X ⊗ (X ⊗ X^∨) → (X ⊗ X) ⊗ X^∨ → (X ⊗ X) ⊗ X^∨ → X ⊗ (X ⊗ X^∨) → X ⊗ 1 → X` of
`1 ⊗ e`, the braiding `τ_{X,X} ⊗ 1` and `1 ⊗ ev`, in this order (fails if the braiding is
dropped, so that `S_X` would be the identity up to the zigzag).
Catalogue: qt-def-radford-isomorphism. -/
theorem serreOf_eq (D : M.RadfordData X) (e : M.tensorUnit.unit ⟶ M.tensorObj X D.dual) :
    D.serreOf Sm e = M.tensorUnit.rightUnitor.inv.app X ≫ M.tensorHom (𝟙 X) e ≫
      M.assocInvApp X X D.dual ≫ M.tensorHom (Sm.braiding.bApp X X) (𝟙 D.dual) ≫
      M.assocApp X X D.dual ≫ M.tensorHom (𝟙 X) D.ev ≫ M.tensorUnit.rApp X :=
  rfl

end Bicategory.MonoidalBicategory.RadfordData

namespace RadfordSanity

open Limits

section Graded

variable {β : Type w} {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- The pointwise preadditive structure on graded objects. -/
@[instance_reducible]
def gradedPreadditive : Preadditive (GradedObject β C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := GradedObject.hom_ext _ _ fun i =>
    Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := GradedObject.hom_ext _ _ fun i =>
    Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

attribute [local instance] gradedPreadditive

/-- The pointwise `k`-linear structure on graded objects. -/
@[instance_reducible]
def gradedLinear (k : Type u) [Semiring k] [Linear k C] : Linear k (GradedObject β C) where
  homModule X Y := inferInstanceAs (Module k (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ r f g := GradedObject.hom_ext _ _ fun i => Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul _ _ _ f r g := GradedObject.hom_ext _ _ fun i => Linear.comp_smul _ _ _ (f i) r (g i)

end Graded

attribute [local instance] gradedPreadditive gradedLinear

theorem zmodTwo_add_one_add_one : ∀ i : ZMod 2, i + 1 + 1 = i := by decide

section DegreeFlip

variable (k : Type u) [CommRing k]

/-- `ℤ/2`-graded `k`-modules, with `S` the degree flip `(S V)ᵢ = Vᵢ₊₁` and
`S ∘ S ≅ id` the identification `Vᵢ₊₂ = Vᵢ`, form a mod 2 graded category.
Catalogue: qt-def-2-graded-super-category. -/
theorem exists_modTwoGrading_degreeFlip :
    ∃ G : ModTwoGrading k (GradedObject (ZMod 2) (ModuleCat.{u} k)),
      G.parityFlip = GradedObject.comap (ModuleCat.{u} k) (fun i : ZMod 2 => i + 1) :=
  ⟨{ parityFlip := GradedObject.comap (ModuleCat.{u} k) (fun i : ZMod 2 => i + 1)
     additive := ⟨rfl⟩
     linear := ⟨fun _ _ => rfl⟩
     flipFlip := NatIso.ofComponents (fun X => GradedObject.isoMk _ _ fun i =>
        eqToIso (congrArg X (zmodTwo_add_one_add_one i)))
        (fun f => GradedObject.hom_ext _ _ fun i =>
          eqToHom_naturality (fun j => f j) (zmodTwo_add_one_add_one i))
     flipFlip_hom_app_parityFlip := fun _ => rfl }, rfl⟩

/-- `k` placed in degree `0`. -/
noncomputable def evenLine : GradedObject (ZMod 2) (ModuleCat.{u} k) :=
  fun i => if i = 0 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}

/-- For the degree flip, `k` in degree `0` is of the second kind, `S P ≇ P`.
Catalogue: qt-def-2-graded-super-category. -/
theorem not_isFlipFixed_evenLine [Nontrivial k]
    (G : ModTwoGrading k (GradedObject (ZMod 2) (ModuleCat.{u} k)))
    (hG : G.parityFlip = GradedObject.comap (ModuleCat.{u} k) (fun i : ZMod 2 => i + 1)) :
    ¬ G.IsFlipFixed (evenLine k) := by
  rintro ⟨e⟩
  rw [hG] at e
  have e0 : evenLine k (0 + 1) ≅ evenLine k 0 := (GradedObject.eval 0).mapIso e
  have h1 : evenLine k (0 + 1) = ModuleCat.of k PUnit.{u + 1} := if_neg (by decide)
  have h0 : evenLine k 0 = ModuleCat.of k k := if_pos rfl
  let f := (eqToIso h1.symm ≪≫ e0 ≪≫ eqToIso h0).toLinearEquiv
  have : Subsingleton k := f.symm.toEquiv.subsingleton
  exact not_subsingleton k this

/-- Non-instance: the flip of a mod 2 grading never kills a nonzero object (`S S X ≅ X`); so
neither the zero functor nor any functor with a zero value on `k` is a grading flip of `k Mod`.
Catalogue: qt-def-2-graded-super-category. -/
theorem not_isZero_parityFlip_obj [Nontrivial k] (G : ModTwoGrading k (ModuleCat.{u} k)) :
    ¬ IsZero (G.parityFlip.obj (ModuleCat.of k k)) := by
  intro h
  have := G.additive
  have h3 : IsZero (ModuleCat.of k k) :=
    (G.parityFlip.map_isZero h).of_iso (G.flipFlip.app (ModuleCat.of k k)).symm
  have : Subsingleton k := ModuleCat.isZero_iff_subsingleton.mp h3
  exact not_subsingleton k this

/-- The mod 2 grading of `ℤ/2`-graded `k`-modules: `S` is the degree flip `(S V)ᵢ = Vᵢ₊₁`, and
`S ∘ S ≅ id` is the identification `Vᵢ₊₂ = Vᵢ` (`S` is the parity shift `Π` of super modules). -/
noncomputable def degreeFlipGrading :
    ModTwoGrading k (GradedObject (ZMod 2) (ModuleCat.{u} k)) where
  parityFlip := GradedObject.comap (ModuleCat.{u} k) (fun i : ZMod 2 => i + 1)
  additive := ⟨rfl⟩
  linear := ⟨fun _ _ => rfl⟩
  flipFlip := NatIso.ofComponents (fun X => GradedObject.isoMk _ _ fun i =>
      eqToIso (congrArg X (zmodTwo_add_one_add_one i)))
    (fun f => GradedObject.hom_ext _ _ fun i =>
      eqToHom_naturality (fun j => f j) (zmodTwo_add_one_add_one i))
  flipFlip_hom_app_parityFlip _ := rfl

end DegreeFlip

/-- Moore–Segal's model: complex super vector spaces (`ℤ/2`-graded `ℂ`-modules) with the parity
shift `Π` as the flip; `ℂ` in even degree is of the second kind (`not_isFlipFixed_evenLine`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.4, p. 33.
Catalogue: qt-def-2-graded-super-category. -/
noncomputable def superVectParityShift :
    ModTwoGrading ℂ (GradedObject (ZMod 2) (ModuleCat.{0} ℂ)) :=
  degreeFlipGrading ℂ

section SVect

variable (k : Type u) [Field k]

/-- Finite-dimensional `ℤ/2`-graded `k`-vector spaces. -/
abbrev SVect := Discrete (Fin 2) ⥤ FGModuleCat.{u} k

/-- The degree shift `i ↦ i + 1` of `Discrete (Fin 2)`. -/
def degShift : Discrete (Fin 2) ⥤ Discrete (Fin 2) := Discrete.functor fun i => ⟨i + 1⟩

theorem fin_two_add_one_add_one (i : Fin 2) : i + 1 + 1 = i := by fin_cases i <;> rfl

/-- The parity shift `Π`, precomposition with `degShift`. -/
def parityShift : SVect k ⥤ SVect k :=
  (Functor.whiskeringLeft _ _ (FGModuleCat.{u} k)).obj degShift

/-- `Π ∘ Π ≅ id`, by the identification `Vᵢ₊₂ = Vᵢ`. -/
def parityShiftSq : parityShift k ⋙ parityShift k ≅ 𝟭 (SVect k) :=
  NatIso.ofComponents
    (fun F => Discrete.natIso fun i => F.mapIso (eqToIso (Discrete.ext
      (fin_two_add_one_add_one i.as))))
    (fun {F G} α => by
      ext i
      simp [parityShift, degShift])

instance : (parityShift k).Additive where
  map_add := by intros; ext1; ext1 j; rfl

instance : (parityShift k).Linear k where
  map_smul := by intros; ext1; ext1 j; rfl

/-- The ground field `k` is a simple object of `FGModuleCat k`. -/
instance simple_fgModuleCat_self : Simple (FGModuleCat.of k k) := by
  have : Simple ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj (FGModuleCat.of k k)) :=
    (simple_iff_isSimpleModule' _).2 (inferInstanceAs (IsSimpleModule k k))
  exact Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) _

variable {k}

/-- A morphism of graded spaces from its two components. -/
def pairHom {A B : SVect k} (f₀ : A.obj ⟨0⟩ ⟶ B.obj ⟨0⟩) (f₁ : A.obj ⟨1⟩ ⟶ B.obj ⟨1⟩) :
    A ⟶ B :=
  Discrete.natTrans fun j => match j with
    | ⟨⟨0, _⟩⟩ => f₀
    | ⟨⟨1, _⟩⟩ => f₁

@[simp] theorem pairHom_app_zero {A B : SVect k} (f₀ : A.obj ⟨0⟩ ⟶ B.obj ⟨0⟩)
    (f₁ : A.obj ⟨1⟩ ⟶ B.obj ⟨1⟩) : (pairHom f₀ f₁).app ⟨0⟩ = f₀ := rfl

@[simp] theorem pairHom_app_one {A B : SVect k} (f₀ : A.obj ⟨0⟩ ⟶ B.obj ⟨0⟩)
    (f₁ : A.obj ⟨1⟩ ⟶ B.obj ⟨1⟩) : (pairHom f₀ f₁).app ⟨1⟩ = f₁ := rfl

theorem hom_ext_pair {A B : SVect k} {f g : A ⟶ B} (h₀ : f.app ⟨0⟩ = g.app ⟨0⟩)
    (h₁ : f.app ⟨1⟩ = g.app ⟨1⟩) : f = g := by
  ext1
  funext ⟨j⟩
  fin_cases j
  exacts [h₀, h₁]

variable (k)

open ZeroObject in
/-- `k` in even degree. -/
noncomputable def line₀ : SVect k := Discrete.functor ![FGModuleCat.of k k, 0]

open ZeroObject in
/-- `k` in odd degree. -/
noncomputable def line₁ : SVect k := Discrete.functor ![0, FGModuleCat.of k k]

theorem isZero_line₀_one : IsZero ((line₀ k).obj ⟨1⟩) := isZero_zero _

theorem isZero_line₁_zero : IsZero ((line₁ k).obj ⟨0⟩) := isZero_zero _

theorem isIso_of_isZero {X Y : FGModuleCat.{u} k} (f : X ⟶ Y) (hX : IsZero X) (hY : IsZero Y) :
    IsIso f := by
  rw [hX.eq_of_src f (hX.iso hY).hom]
  infer_instance

theorem isIso_pair {A B : SVect k} (f : A ⟶ B) (h₀ : IsIso (f.app ⟨0⟩))
    (h₁ : IsIso (f.app ⟨1⟩)) : IsIso f := by
  have : ∀ j, IsIso (f.app j) := by
    rintro ⟨j⟩
    fin_cases j
    exacts [h₀, h₁]
  exact NatIso.isIso_of_isIso_app f

/-- `k` in even degree is simple. -/
instance simple_line₀ : Simple (line₀ k) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have h : 𝟙 (line₀ k) = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ _), comp_zero]
      have : Simple ((line₀ k).obj ⟨0⟩) := simple_fgModuleCat_self k
      exact id_nonzero _ (by simpa using congrArg (fun g => NatTrans.app g ⟨0⟩) h)
    · intro hf
      have h0 : f.app ⟨0⟩ ≠ 0 := fun h =>
        hf (hom_ext_pair (by simpa using h) ((isZero_line₀_one k).eq_of_tgt _ _))
      have : Mono (f.app ⟨0⟩) := (NatTrans.mono_iff_mono_app f).1 ‹_› _
      have : Mono (f.app ⟨1⟩) := (NatTrans.mono_iff_mono_app f).1 ‹_› _
      have : Simple ((line₀ k).obj ⟨0⟩) := simple_fgModuleCat_self k
      exact isIso_pair k _ (isIso_of_mono_of_nonzero h0)
        (isIso_of_isZero k _ ((isZero_line₀_one k).of_mono (f.app ⟨1⟩)) (isZero_line₀_one k))

/-- `k` in odd degree is simple. -/
instance simple_line₁ : Simple (line₁ k) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have h : 𝟙 (line₁ k) = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ _), comp_zero]
      have : Simple ((line₁ k).obj ⟨1⟩) := simple_fgModuleCat_self k
      exact id_nonzero _ (by simpa using congrArg (fun g => NatTrans.app g ⟨1⟩) h)
    · intro hf
      have h1 : f.app ⟨1⟩ ≠ 0 := fun h =>
        hf (hom_ext_pair ((isZero_line₁_zero k).eq_of_tgt _ _) (by simpa using h))
      have : Mono (f.app ⟨0⟩) := (NatTrans.mono_iff_mono_app f).1 ‹_› _
      have : Mono (f.app ⟨1⟩) := (NatTrans.mono_iff_mono_app f).1 ‹_› _
      have : Simple ((line₁ k).obj ⟨1⟩) := simple_fgModuleCat_self k
      exact isIso_pair k _
        (isIso_of_isZero k _ ((isZero_line₁_zero k).of_mono (f.app ⟨0⟩)) (isZero_line₁_zero k))
        (isIso_of_mono_of_nonzero h1)

variable {k} (F : SVect k)

/-- The simple summands of `F`, one for each vector of a homogeneous basis. -/
noncomputable def summands :
    Fin (Module.finrank k (F.obj ⟨0⟩).obj) ⊕ Fin (Module.finrank k (F.obj ⟨1⟩).obj) → SVect k :=
  Sum.elim (fun _ => line₀ k) (fun _ => line₁ k)

/-- The projections onto the summands (the coordinate functionals). -/
noncomputable def summandπ : ∀ j, F ⟶ summands F j
  | .inl a => pairHom ⟨ModuleCat.ofHom ((Module.finBasis k (F.obj ⟨0⟩).obj).coord a)⟩ 0
  | .inr a => pairHom 0 ⟨ModuleCat.ofHom ((Module.finBasis k (F.obj ⟨1⟩).obj).coord a)⟩

/-- The inclusions of the summands (the lines spanned by the basis vectors). -/
noncomputable def summandι : ∀ j, summands F j ⟶ F
  | .inl a => pairHom
      ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (Module.finBasis k (F.obj ⟨0⟩).obj a))⟩ 0
  | .inr a => pairHom 0
      ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (Module.finBasis k (F.obj ⟨1⟩).obj a))⟩

theorem summandι_π_inl (a a' : Fin (Module.finrank k (F.obj ⟨0⟩).obj)) :
    summandι F (.inl a) ≫ summandπ F (.inl a') =
      if h : (.inl a : _ ⊕ Fin (Module.finrank k (F.obj ⟨1⟩).obj)) = .inl a' then
        eqToHom (congrArg (summands F) h) else 0 := by
  by_cases h : a = a'
  · subst h
    rw [dif_pos rfl, eqToHom_refl]
    apply hom_ext_pair
    · simp only [summandπ, summandι, NatTrans.comp_app, pairHom_app_zero, NatTrans.id_app]
      ext
      change (Module.finBasis k (F.obj ⟨0⟩).obj).coord a
        ((1 : k) • Module.finBasis k (F.obj ⟨0⟩).obj a) = 1
      simp
    · exact (isZero_line₀_one k).eq_of_src _ _
  · rw [dif_neg fun e => h (Sum.inl_injective e)]
    apply hom_ext_pair
    · simp only [summandπ, summandι, NatTrans.comp_app, pairHom_app_zero, NatTrans.app_zero]
      ext
      change (Module.finBasis k (F.obj ⟨0⟩).obj).coord a'
        ((1 : k) • Module.finBasis k (F.obj ⟨0⟩).obj a) = 0
      simp [h]
    · exact (isZero_line₀_one k).eq_of_src _ _

theorem summandι_π_inr (a a' : Fin (Module.finrank k (F.obj ⟨1⟩).obj)) :
    summandι F (.inr a) ≫ summandπ F (.inr a') =
      if h : (.inr a : Fin (Module.finrank k (F.obj ⟨0⟩).obj) ⊕ _) = .inr a' then
        eqToHom (congrArg (summands F) h) else 0 := by
  by_cases h : a = a'
  · subst h
    rw [dif_pos rfl, eqToHom_refl]
    apply hom_ext_pair
    · exact (isZero_line₁_zero k).eq_of_src _ _
    · simp only [summandπ, summandι, NatTrans.comp_app, pairHom_app_one, NatTrans.id_app]
      ext
      change (Module.finBasis k (F.obj ⟨1⟩).obj).coord a
        ((1 : k) • Module.finBasis k (F.obj ⟨1⟩).obj a) = 1
      simp
  · rw [dif_neg fun e => h (Sum.inr_injective e)]
    apply hom_ext_pair
    · exact (isZero_line₁_zero k).eq_of_src _ _
    · simp only [summandπ, summandι, NatTrans.comp_app, pairHom_app_one, NatTrans.app_zero]
      ext
      change (Module.finBasis k (F.obj ⟨1⟩).obj).coord a'
        ((1 : k) • Module.finBasis k (F.obj ⟨1⟩).obj a) = 0
      simp [h]

/-- The decomposition of `F` along homogeneous bases, as a bicone. -/
noncomputable def summandBicone : Bicone (summands F) where
  pt := F
  π := summandπ F
  ι := summandι F
  ι_π j j' := by
    rcases j with a | a <;> rcases j' with a' | a'
    · convert summandι_π_inl F a a'
    · rw [dif_neg Sum.inl_ne_inr]
      apply hom_ext_pair <;> simp [summandπ, summandι]
    · rw [dif_neg Sum.inr_ne_inl]
      apply hom_ext_pair <;> simp [summandπ, summandι]
    · convert summandι_π_inr F a a'

theorem sum_coord_toSpanSingleton (V : FGModuleCat.{u} k) :
    ∑ a, (⟨ModuleCat.ofHom ((Module.finBasis k V.obj).coord a)⟩ : V ⟶ FGModuleCat.of k k) ≫
      (⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k V.obj (Module.finBasis k V.obj a))⟩ :
        FGModuleCat.of k k ⟶ V) = 𝟙 V := by
  apply (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_injective
  rw [Functor.map_sum, _root_.CategoryTheory.Functor.map_id]
  ext x
  simp
  exact (Module.finBasis k V.obj).sum_repr x

theorem summandBicone_total : ∑ j, (summandBicone F).π j ≫ (summandBicone F).ι j = 𝟙 F := by
  change ∑ j, summandπ F j ≫ summandι F j = 𝟙 F
  apply hom_ext_pair
  · rw [NatTrans.app_sum, Fintype.sum_sum_type]
    simp only [summandπ, summandι, NatTrans.comp_app, pairHom_app_zero, zero_comp,
      Finset.sum_const_zero, add_zero, NatTrans.id_app]
    exact sum_coord_toSpanSingleton (F.obj ⟨0⟩)
  · rw [NatTrans.app_sum, Fintype.sum_sum_type]
    simp only [summandπ, summandι, NatTrans.comp_app, pairHom_app_one, zero_comp,
      Finset.sum_const_zero, zero_add, NatTrans.id_app]
    exact sum_coord_toSpanSingleton (F.obj ⟨1⟩)

/-- Every finite-dimensional super vector space is a finite direct sum of simples. -/
theorem isSemisimpleObject_sVect : IsSemisimpleObject F := by
  let e := (finSumFinEquiv (m := Module.finrank k (F.obj ⟨0⟩).obj)
    (n := Module.finrank k (F.obj ⟨1⟩).obj)).symm
  have hS : ∀ x, Simple (summands F x) := by
    rintro (a | a)
    exacts [simple_line₀ k, simple_line₁ k]
  exact ⟨_, summands F ∘ e, (summandBicone F).whisker e, fun j => hS (e j),
    ⟨((summandBicone F).whiskerIsBilimitIff e).symm
      (isBilimitOfTotal _ (summandBicone_total F))⟩, ⟨Iso.refl _⟩⟩

variable (k)

/-- Finite-dimensional super vector spaces form a semisimple category. -/
instance isSemisimpleCategory_sVect : IsSemisimpleCategory (SVect k) where
  isSemisimpleObject := isSemisimpleObject_sVect
  comp_ne_zero {X Y Z} _ _ _ f g hf hg := by
    have := isIso_of_hom_simple hf
    have := isIso_of_hom_simple hg
    exact (isIso_iff_nonzero (f ≫ g)).1 inferInstance
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance

/-- The mod 2 grading of finite-dimensional super vector spaces by the parity shift. -/
def parityShiftGrading : ModTwoGrading k (SVect k) where
  parityFlip := parityShift k
  flipFlip := parityShiftSq k
  flipFlip_hom_app_parityFlip X := by
    ext i
    simp only [parityShiftSq, parityShift, NatIso.ofComponents_hom_app, Discrete.natIso_hom_app,
      Functor.mapIso_hom, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
      Functor.whiskeringLeft_obj_obj, Functor.comp_map]
    congr 1

/-- Finite-dimensional `ℤ/2`-graded `k`-vector spaces with the parity shift
`(Π V)ᵢ = Vᵢ₊₁`, a semisimple mod 2 graded category. -/
noncomputable def superVectFdGrading : SemisimpleModTwoGrading k (SVect k) where
  toModTwoGrading := parityShiftGrading k
  isSemisimpleCategory := inferInstance

end SVect

/-- Moore–Segal's semisimple mod 2 graded category: finite-dimensional complex super vector
spaces with the parity shift `Π` as the flip; its two simple objects (`ℂ` in even and in odd
degree) are exchanged by the flip, so both are of the second kind.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.4, p. 33.
Catalogue: qt-def-2-graded-super-category. -/
noncomputable def superVectFdComplex : SemisimpleModTwoGrading ℂ (SVect ℂ) :=
  superVectFdGrading ℂ

/-- Finite-dimensional complex super vector spaces (`Discrete (Fin 2) ⥤ FGModuleCat ℂ`)
with the parity shift `(Π V)ᵢ = Vᵢ₊₁` as the flip form a semisimple mod 2 graded category, and
every simple object is of the second kind (`S P ≇ P`). A simple `P` with `S P ≅ P` would have
`P₀ ≅ P₁`, while the projection onto degree `0` is an endomorphism of `P` that is zero or
invertible (Schur).
Catalogue: qt-def-2-graded-super-category. -/
theorem exists_semisimpleModTwoGrading_sVect :
    ∃ G : SemisimpleModTwoGrading ℂ (Discrete (Fin 2) ⥤ FGModuleCat.{0} ℂ),
      G.parityFlip = (Functor.whiskeringLeft _ _ (FGModuleCat.{0} ℂ)).obj
        (Discrete.functor fun i : Fin 2 => ⟨i + 1⟩) ∧
      ∀ P, Simple P → ¬ G.IsFlipFixed P := by
  refine ⟨superVectFdComplex, rfl, fun P _ ⟨e⟩ => ?_⟩
  have e₀ : P.obj ⟨1⟩ ≅ P.obj ⟨0⟩ := e.app ⟨0⟩
  let p : P ⟶ P := pairHom (𝟙 _) 0
  have hP : IsZero (P.obj ⟨0⟩) → IsZero (P.obj ⟨1⟩) → IsZero P := fun h0 h1 =>
    Functor.isZero _ fun ⟨j⟩ => by fin_cases j; exacts [h0, h1]
  by_cases hp : p = 0
  · have h0 : IsZero (P.obj ⟨0⟩) :=
      (IsZero.iff_id_eq_zero _).2 (congrArg (fun g => NatTrans.app g ⟨0⟩) hp)
    exact Simple.not_isZero P (hP h0 (h0.of_iso e₀))
  · have : IsIso p := isIso_of_hom_simple hp
    have : Mono (0 : P.obj ⟨1⟩ ⟶ P.obj ⟨1⟩) := inferInstanceAs (Mono (p.app ⟨1⟩))
    have h1 : IsZero (P.obj ⟨1⟩) := IsZero.of_mono_zero (P.obj ⟨1⟩) (P.obj ⟨1⟩)
    exact Simple.not_isZero P (hP (h1.of_iso e₀.symm) h1)

/-- The empty category. -/
abbrev EmptyCat := Discrete (Fin 0)

local instance : Preadditive EmptyCat where
  homGroup X := X.as.elim0
  add_comp X := X.as.elim0
  comp_add X := X.as.elim0

local instance (k : Type u) [Semiring k] : Linear k EmptyCat where
  homModule X := X.as.elim0
  smul_comp X := X.as.elim0
  comp_smul X := X.as.elim0

/-- Degenerate case: the empty category carries no semisimple mod 2 grading (it has no zero
object, and a semisimple category has all finite biproducts); fails if
`SemisimpleModTwoGrading` drops the semisimplicity of `C`.
Catalogue: qt-def-2-graded-super-category. -/
theorem isEmpty_semisimpleModTwoGrading_empty (k : Type u) [Semiring k] :
    IsEmpty (SemisimpleModTwoGrading k EmptyCat) :=
  ⟨fun G => by
    obtain ⟨b⟩ := ((G.isSemisimpleCategory.toHasFiniteBiproducts.out 0).has_biproduct
      (Fin.elim0 : Fin 0 → EmptyCat)).exists_biproduct
    exact b.bicone.pt.as.elim0⟩

section HasShift

variable {k : Type u} [Semiring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- The shift functors `F 0 = 𝟭 C`, `F 1 = S` of a mod 2 grading. -/
def flipPow (G : ModTwoGrading k C) : ZMod 2 → C ⥤ C
  | ⟨0, _⟩ => 𝟭 C
  | ⟨1, _⟩ => G.parityFlip
  | ⟨_ + 2, h⟩ => absurd h (by change ¬ _ + 2 < 2; omega)

/-- `F (m + n) ≅ F m ⋙ F n`, with `F 1 ⋙ F 1 ≅ F 0` given by `ε⁻¹`. -/
def flipPowAdd (G : ModTwoGrading k C) :
    ∀ m n : ZMod 2, flipPow G (m + n) ≅ flipPow G m ⋙ flipPow G n
  | ⟨0, _⟩, ⟨0, _⟩ => Iso.refl (𝟭 C)
  | ⟨0, _⟩, ⟨1, _⟩ => Iso.refl G.parityFlip
  | ⟨1, _⟩, ⟨0, _⟩ => Iso.refl G.parityFlip
  | ⟨1, _⟩, ⟨1, _⟩ => G.flipFlip.symm
  | ⟨_ + 2, h⟩, _ => absurd h (by change ¬ _ + 2 < 2; omega)
  | _, ⟨_ + 2, h⟩ => absurd h (by change ¬ _ + 2 < 2; omega)

theorem zmodTwo_mk_add_mk (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    @HAdd.hAdd (ZMod 2) (ZMod 2) (ZMod 2) _ ⟨a, ha⟩ ⟨b, hb⟩ =
      ⟨(a + b) % 2, Nat.mod_lt _ (by decide)⟩ :=
  rfl

theorem zmodTwo_zero_eq_mk : @Eq (ZMod 2) 0 ⟨0, by decide⟩ := rfl

/-- The coherence of a mod 2 grading for `ε⁻¹`: `ε⁻¹_{S X} = S(ε⁻¹_X)`. -/
theorem flipFlip_inv_app_parityFlip (G : ModTwoGrading k C) (X : C) :
    G.flipFlip.inv.app (G.parityFlip.obj X) = G.parityFlip.map (G.flipFlip.inv.app X) := by
  rw [← cancel_mono (G.flipFlip.hom.app (G.parityFlip.obj X)), Iso.inv_hom_id_app,
    G.flipFlip_hom_app_parityFlip, ← Functor.map_comp, Iso.inv_hom_id_app]
  exact (G.parityFlip.map_id _).symm

/-- The `ShiftMkCore` of a mod 2 grading: `F 0 = 𝟭 C`, `F 1 = S`, `add 1 1 = ε⁻¹`; the
associativity law at `(1, 1, 1)` is the coherence `ε_{S X} = S(ε_X)`. -/
def flipShiftMkCore (G : ModTwoGrading k C) : ShiftMkCore C (ZMod 2) where
  F := flipPow G
  zero := Iso.refl (𝟭 C)
  add := flipPowAdd G
  assoc_hom_app := by
    rintro ⟨_ | _ | _, h₁⟩ ⟨_ | _ | _, h₂⟩ ⟨_ | _ | _, h₃⟩ X
    all_goals first | (exfalso; change _ + 2 < 2 at *; omega) | skip
    all_goals dsimp only [zmodTwo_mk_add_mk, Nat.reduceAdd, Nat.reduceMod]
    all_goals dsimp only [flipPowAdd, flipPow]
    all_goals simp only [Iso.refl_hom, Iso.symm_hom, NatTrans.id_app, Functor.id_map,
      Functor.map_id, Category.id_comp]
    all_goals first
      | exact (eqToHom_refl _ _).symm
      | exact (Category.comp_id _).trans (Category.id_comp _).symm
      | exact (Category.id_comp _).symm
      | exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      | exact (flipFlip_inv_app_parityFlip G X).symm.trans (Category.id_comp _).symm
  zero_add_hom_app := by
    rintro ⟨_ | _ | _, h⟩ X
    all_goals first | (exfalso; change _ + 2 < 2 at *; omega) | skip
    all_goals dsimp only [zmodTwo_zero_eq_mk, zmodTwo_mk_add_mk, Nat.reduceAdd, Nat.reduceMod]
    all_goals dsimp only [flipPowAdd, flipPow]
    all_goals simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Functor.id_map,
      Functor.map_id]
    all_goals exact (Category.comp_id _).symm
  add_zero_hom_app := by
    rintro ⟨_ | _ | _, h⟩ X
    all_goals first | (exfalso; change _ + 2 < 2 at *; omega) | skip
    all_goals dsimp only [zmodTwo_zero_eq_mk, zmodTwo_mk_add_mk, Nat.reduceAdd, Nat.reduceMod]
    all_goals dsimp only [flipPowAdd, flipPow]
    all_goals simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
    all_goals exact (Category.comp_id _).symm

/-- Agreement with Mathlib (grading to `ℤ/2`-action): every mod 2 grading `(S, ε)` of `C` comes
from a shift `HasShift C (ZMod 2)` whose shift by `1` is `S` (`hasShiftMk` with `F 0 = 𝟭 C`,
`F 1 = S`, `F 1 ⋙ F 1 ≅ F 0` by `ε`).
Catalogue: qt-def-2-graded-super-category. -/
theorem exists_hasShift_zmodTwo (G : ModTwoGrading k C) :
    ∃ _ : HasShift C (ZMod 2), Nonempty (shiftFunctor C (1 : ZMod 2) ≅ G.parityFlip) :=
  ⟨hasShiftMk C (ZMod 2) (flipShiftMkCore G), ⟨Iso.refl _⟩⟩

/-- Agreement with Mathlib (`ℤ/2`-action to grading): a shift `HasShift C (ZMod 2)` whose shift by
`1` is additive and `k`-linear is a mod 2 grading with `S = shiftFunctor C 1` and
`ε : S ∘ S ≅ S_0 ≅ id` from `shiftFunctorAdd' C 1 1 0` and `shiftFunctorZero`.
Catalogue: qt-def-2-graded-super-category. -/
theorem exists_modTwoGrading_shiftFunctor [HasShift C (ZMod 2)]
    [(shiftFunctor C (1 : ZMod 2)).Additive] [(shiftFunctor C (1 : ZMod 2)).Linear k] :
    ∃ G : ModTwoGrading k C, G.parityFlip = shiftFunctor C (1 : ZMod 2) :=
  ⟨{ parityFlip := shiftFunctor C (1 : ZMod 2)
     flipFlip := shiftFunctorCompIsoId C 1 1 (by decide)
     flipFlip_hom_app_parityFlip X :=
      (shift_shiftFunctorCompIsoId_hom_app 1 1 (by decide) X).symm }, rfl⟩

end HasShift

/-- The trivial bicategory (one object, one 1-cell, one 2-cell). -/
abbrev PointBicat := LocallyDiscrete (Discrete PUnit.{1})

instance (x y : PointBicat) : Subsingleton (x ⟶ y) :=
  show Subsingleton (Discrete (x.as ⟶ y.as)) from inferInstance

/-- The unique 1-cell of `PointBicat`. -/
def pointCell₁ (x y : PointBicat) : x ⟶ y := ⟨eqToHom (Subsingleton.elim _ _)⟩

/-- The unique invertible 2-cell of `PointBicat`. -/
def pointCell₂ {x y : PointBicat} (f g : x ⟶ y) : f ≅ g := eqToIso (Subsingleton.elim f g)

/-- The unique pseudofunctor into `PointBicat`. -/
def toPointBicat (X : Type*) [Bicategory X] : X ⥤ᵖ PointBicat where
  obj _ := ⟨⟨PUnit.unit⟩⟩
  map _ := pointCell₁ _ _
  map₂ _ := (pointCell₂ _ _).hom
  mapId _ := pointCell₂ _ _
  mapComp _ _ := pointCell₂ _ _
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- The unique strong transformation between pseudofunctors into `PointBicat`. -/
def transPointBicat {X : Type*} [Bicategory X] (F G : X ⥤ᵖ PointBicat) : F ⟶ G where
  app _ := pointCell₁ _ _
  naturality _ := pointCell₂ _ _
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- Any two pseudofunctors into `PointBicat` are adjoint-equivalent. -/
def equivPointBicat {X : Type*} [Bicategory X] (F G : X ⥤ᵖ PointBicat) : F ≌ G where
  hom := transPointBicat F G
  inv := transPointBicat G F
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => pointCell₂ _ _)
    (by intros; exact Subsingleton.elim _ _)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => pointCell₂ _ _)
    (by intros; exact Subsingleton.elim _ _)
  left_triangle := by ext; exact Subsingleton.elim _ _

/-- The monoidal structure on `PointBicat`. -/
def pointMonoidal : MonoidalBicategory PointBicat where
  toTensorAssociator := ⟨toPointBicat _, equivPointBicat _ _⟩
  pentagonator := ⟨fun _ _ _ _ => pointCell₂ _ _, by intros; exact Subsingleton.elim _ _⟩
  associahedron := by intros _ _ _ _ _; exact Subsingleton.elim _ _
  tensorUnit := ⟨⟨⟨PUnit.unit⟩⟩, equivPointBicat _ _, equivPointBicat _ _⟩
  twoUnitors := ⟨fun _ _ => pointCell₂ _ _, by intros; exact Subsingleton.elim _ _,
    fun _ _ => pointCell₂ _ _, by intros; exact Subsingleton.elim _ _,
    fun _ _ => pointCell₂ _ _, by intros; exact Subsingleton.elim _ _⟩
  unitPrism₂ := by intros _ _ _; exact Subsingleton.elim _ _
  unitPrism₃ := by intros _ _ _; exact Subsingleton.elim _ _

/-- Every pair of 1-cells of `PointBicat` is an adjunction. -/
def pointAdj {x y : PointBicat} (f : x ⟶ y) (g : y ⟶ x) : f ⊣ g :=
  ⟨(pointCell₂ _ _).hom, (pointCell₂ _ _).hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Degenerate case: the Radford datum of the unique object of the trivial monoidal bicategory
(dual itself, every 1-cell the identity, every adjunction trivial).
Catalogue: qt-def-radford-isomorphism. -/
def pointRadfordData : pointMonoidal.RadfordData (⟨⟨PUnit.unit⟩⟩ : PointBicat) where
  dual := ⟨⟨PUnit.unit⟩⟩
  ev := pointCell₁ _ _
  coev := pointCell₁ _ _
  zigzagLeft := pointCell₂ _ _
  zigzagRight := pointCell₂ _ _
  evR := pointCell₁ _ _
  adjR := pointAdj _ _
  evL := pointCell₁ _ _
  adjL := pointAdj _ _
  ambidex := pointAdj _ _

namespace ZTwoGroupPrep

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

open scoped CategoryTheory.Prod

/-- The objects of the monoidal 2-group on `ℤ`: the integers. -/
structure ZTwoGroup where
  /-- The integer. -/
  n : ℤ

/-- The object `1`, the generator. -/
def gen : ZTwoGroup := ⟨1⟩

/-- The object `-1`, the dual of the generator. -/
def genInv : ZTwoGroup := ⟨-1⟩

/-- The object `0`, the tensor unit. -/
def zeroObj : ZTwoGroup := ⟨0⟩

/-- One 1-cell between any two objects; 2-cells `Perm Bool` under multiplication;
identity structure cells. -/
instance bicategory : Bicategory.{0, 0} ZTwoGroup where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(m, n) ↦ m + n` on objects, `(η, θ) ↦ ηθ` on 2-cells. -/
def T₀ : ZTwoGroup × ZTwoGroup ⥤ᵖ ZTwoGroup where
  obj p := ⟨p.1.n + p.2.n⟩
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells. -/
def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ ZTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans`. -/
def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ ZTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := trivTrans F G h₂ hI hC)
    (g := trivTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of the 2-group. -/
def S₀ : TensorAssociator ZTwoGroup :=
  ⟨T₀, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit `0` and unitors of the 2-group. -/
def U₀ : TensorUnit S₀ :=
  ⟨zeroObj, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The monoidal bicategory structure of the 2-group on `ℤ`, identity structure cells. -/
def zMB : MonoidalBicategory ZTwoGroup where
  toTensorAssociator := S₀
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := U₀
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The swap, a non-identity 2-cell. -/
def swCell : Equiv.Perm Bool := Equiv.swap false true

/-- The identity 2-cell, as an element of `Perm Bool`. -/
def idCell : Equiv.Perm Bool := 1

/-- The unique 1-cell `ev : 1 ⊗ (-1) → 0`. -/
def evCell : zMB.tensorObj gen genInv ⟶ zMB.tensorUnit.unit := SingleObj.star _

/-- The unique 1-cell `0 → 1 ⊗ (-1)`, serving as `ev^R` and as `ev^L`. -/
def evAdjCell : zMB.tensorUnit.unit ⟶ zMB.tensorObj gen genInv := SingleObj.star _

/-- The adjunction `ev ⊣ ev^R` with identity unit and counit. -/
def evAdjR : evCell ⊣ evAdjCell where
  unit := idCell
  counit := idCell
  left_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    exact Equiv.ext fun b => by cases b <;> rfl
  right_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    exact Equiv.ext fun b => by cases b <;> rfl

/-- The adjunction `ev^L ⊣ ev` with identity unit and counit. -/
def evAdjL : evAdjCell ⊣ evCell where
  unit := idCell
  counit := idCell
  left_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    exact Equiv.ext fun b => by cases b <;> rfl
  right_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    exact Equiv.ext fun b => by cases b <;> rfl

/-- The adjunction `ev^R ⊣ ev` of Lemma 20.1 with unit and counit the swap. -/
def evAmbidex : evAdjCell ⊣ evCell where
  unit := swCell
  counit := swCell
  left_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    exact Equiv.ext fun b => by cases b <;> rfl
  right_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    exact Equiv.ext fun b => by cases b <;> rfl

end ZTwoGroupPrep

open ZTwoGroupPrep in
/-- The Radford datum of the invertible object `gen = 1` of the monoidal 2-group on `ℤ`
(objects the integers, one 1-cell between any two objects, 2-cells `Perm Bool`): dual `-1`, the
unique 1-cells as `ev`, `coev`, `ev^R`, `ev^L`, the adjunctions `ev ⊣ ev^R` and `ev^L ⊣ ev` with
identity unit and counit, and the adjunction `ev^R ⊣ ev` of Lemma 20.1 with unit and counit the
swap; the canonical `ev^R ≅ ev^L` is then the swap, not the identity
(`ambidexIso_hom_ne_id_prepWitness`).
Catalogue: qt-def-radford-isomorphism. -/
def radInt_prepWitness : zMB.RadfordData gen where
  dual := genInv
  ev := evCell
  coev := SingleObj.star _
  zigzagLeft := Iso.refl _
  zigzagRight := Iso.refl _
  evR := evAdjCell
  adjR := evAdjR
  evL := evAdjCell
  adjL := evAdjL
  ambidex := evAmbidex

/-- The canonical identification `ev^R ≅ ev^L` (Lemma 20.1) of `radInt_prepWitness` is the swap,
not the identity 2-cell (fails for an `ambidexIso` that ignores the adjunction `ev^R ⊣ ev`).
Catalogue: qt-def-radford-isomorphism. -/
theorem ambidexIso_hom_ne_id_prepWitness : radInt_prepWitness.ambidexIso.hom ≠ 𝟙 _ := by
  show @Ne (Equiv.Perm Bool) _ _
  decide

namespace ZTwoGroupPrep

/-- The braiding of the 2-group on `ℤ` with identity components and cells (its
naturality on 2-cells is the commutativity of `Perm Bool`). -/
def braidZ : Braiding zMB.toTensorAssociator :=
  trivEquiv _ _ (fun η => permBool_mul_comm (show Equiv.Perm Bool from η.1) η.2)
    (fun _ => rfl) fun _ _ => rfl

/-- Identity hexagonators for `braidZ`. -/
def hexZ : Hexagonators braidZ where
  hexR _ _ _ := Iso.refl _
  hexR_naturality _ _ _ := rfl
  hexS _ _ _ := Iso.refl _
  hexS_naturality _ _ _ := rfl

/-- The identity syllepsis for `braidZ`. -/
def syllZ : Syllepsis braidZ := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl⟩

set_option maxRecDepth 20000 in
/-- The symmetric monoidal structure on the 2-group on `ℤ` with identity braiding,
hexagonators and syllepsis (every axiom holds as all structure 2-cells are identities). -/
def smZ : SymmetricMonoidalBicategory zMB.toTensorAssociator zMB.pentagonator zMB.associahedron
    zMB.tensorUnit zMB.twoUnitors :=
  ⟨⟨⟨braidZ, hexZ, by delta Hexagonators.ShuffleOneThree; intros; rfl,
    by delta Hexagonators.ShuffleThreeOne; intros; rfl,
    by delta Hexagonators.ShuffleTwoTwo; intros; rfl,
    by delta Hexagonators.BreenPolytope; intros; rfl⟩, syllZ,
    by delta Syllepsis.CompatR; intros; rfl, by delta Syllepsis.CompatS; intros; rfl⟩,
    by delta Syllepsis.Symmetric; intros; rfl⟩

end ZTwoGroupPrep

section RadfordTests

open ZTwoGroupPrep Bicategory.MonoidalBicategory.RadfordData

/-- For the Radford datum `radInt_prepWitness` of the 2-group on `ℤ` with the symmetric
structure `smZ`, the Radford isomorphism `S_X ≅ S_X⁻¹` is the swap 2-cell, not the identity
(rules out the fallback `Iso.refl`).
Catalogue: qt-def-radford-isomorphism. -/
theorem radfordIso_hom_ne_id_prepWitness : (radfordIso smZ radInt_prepWitness).hom ≠ 𝟙 _ := by
  show @Ne (Equiv.Perm Bool) _ _
  decide

/-- For `radInt_prepWitness` with `smZ` and the identity 2-cell as the supplied
`ι : S_X ≫ S_X⁻¹ ≅ 𝟙 X`, the composite `S_X ≫ S_X ≅ 𝟙 X` is the swap 2-cell, not the identity
(rules out the fallback `Iso.refl` and a value that ignores `radfordIso`). -/
theorem sqIsoOfInvCell_hom_ne_id_prepWitness :
    (sqIsoOfInvCell smZ radInt_prepWitness (Iso.refl _)).hom ≠ 𝟙 _ := by
  show @Ne (Equiv.Perm Bool) _ _
  decide

/-- The Serre formula on `radInt_prepWitness` with `smZ` evaluates to the identity 1-cell of
`gen`: the 2-group has a single 1-cell between any two objects, so the true value of `S_X`
coincides with the identity here (no model with several 1-cells `X ⟶ X` is built).
Catalogue: qt-def-radford-isomorphism. -/
theorem serreOf_evR_prepWitness : serreOf smZ radInt_prepWitness radInt_prepWitness.evR = 𝟙 gen :=
  rfl

end RadfordTests

/-- `ℂ` in both degrees, the super vector space `ℂ ⊕ Πℂ`. -/
noncomputable def evenOddLine : GradedObject (ZMod 2) (ModuleCat.{0} ℂ) :=
  fun _ => ModuleCat.of ℂ ℂ

/-- For Moore–Segal's parity shift on complex super vector spaces, `ℂ ⊕ Πℂ` is fixed by
the flip while `ℂ` in even degree is not (rules out both ⸤always True⸥ and ⸤always False⸥).
Catalogue: qt-def-2-graded-super-category. -/
theorem isFlipFixed_evenOddLine :
    superVectParityShift.IsFlipFixed evenOddLine ∧
      ¬ superVectParityShift.IsFlipFixed (evenLine ℂ) :=
  ⟨⟨Iso.refl _⟩, not_isFlipFixed_evenLine ℂ superVectParityShift rfl⟩

end RadfordSanity

end CategoryTheory

namespace VonNeumannAlgebra.RadfordSanity

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The von Neumann algebra `B(H)`. -/
noncomputable def allOps : VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    have h : ∀ x, x ∈ (⊤ : StarSubalgebra ℂ (H →L[ℂ] H)).carrier := fun x => StarSubalgebra.mem_top
    refine Set.eq_of_subset_of_subset (fun x _ => h x) (fun x _ => ?_)
    exact Set.mem_centralizer_iff.mpr fun m hm => (Set.mem_centralizer_iff.mp hm x (h x)).symm

theorem coe_allOps : (allOps H : Set (H →L[ℂ] H)) = Set.univ :=
  Set.eq_univ_of_forall fun _ => StarSubalgebra.mem_top

/-- The von Neumann algebra `ℂ1`, the commutant of `B(H)`. -/
noncomputable abbrev scalars : VonNeumannAlgebra H := (allOps H).commutant

open scoped InnerProductSpace in
omit [CompleteSpace H] in
theorem centralizer_univ :
    Set.centralizer (Set.univ : Set (H →L[ℂ] H)) = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  refine Set.eq_of_subset_of_subset (fun T hT => ?_) ?_
  · have hT' : ∀ S : H →L[ℂ] H, S * T = T * S := fun S =>
      Set.mem_centralizer_iff.mp hT S (Set.mem_univ S)
    rcases subsingleton_or_nontrivial H with hH | hH
    · exact ⟨0, ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
    · obtain ⟨e, he⟩ := exists_ne (0 : H)
      have hee : ⟪e, e⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr he
      refine ⟨⟪e, T e⟫_ℂ / ⟪e, e⟫_ℂ, ContinuousLinearMap.ext fun x => ?_⟩
      have key := congrArg (fun S : H →L[ℂ] H => S e) (hT' ((innerSL ℂ e).smulRight x))
      simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_smul] at key
      rw [Algebra.algebraMap_eq_smul_one, smul_apply,
        one_apply_eq_self, div_eq_inv_mul, mul_smul, key, smul_smul,
        inv_mul_cancel₀ hee, one_smul]
  · rintro _ ⟨c, rfl⟩
    exact Set.mem_centralizer_iff.mpr fun S _ => (Algebra.commutes c S).symm

theorem coe_scalars :
    (scalars H : Set (H →L[ℂ] H)) = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  rw [coe_commutant, coe_allOps, centralizer_univ]

theorem isFactor_scalars [Nontrivial H] : (scalars H).IsFactor where
  inter_commutant := by rw [commutant_commutant, coe_allOps, Set.inter_univ, coe_scalars]

omit [CompleteSpace H] in
theorem algebraMap_injective [Nontrivial H] : Function.Injective (algebraMap ℂ (H →L[ℂ] H)) := by
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  intro c d h
  have h' := congrArg (fun T : H →L[ℂ] H => T e) h
  simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] at h'
  exact smul_left_injective ℂ he h'

/-- `ℂ ≃ ℂ1`, `c ↦ c • 1`, on a nonzero Hilbert space. -/
noncomputable def scalarsEquiv [Nontrivial H] : ℂ ≃⋆ₐ[ℂ] (scalars H).toStarSubalgebra :=
  StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ (scalars H).toStarSubalgebra)
    ⟨fun c d h => algebraMap_injective H (congrArg Subtype.val h), fun x => by
      have hx : (x : H →L[ℂ] H) ∈ (scalars H : Set (H →L[ℂ] H)) := x.2
      rw [coe_scalars] at hx
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, Subtype.ext hc⟩⟩

/-- A one-dimensional (separable) Hilbert space in universe `u`. -/
abbrev E1 : Type u := EuclideanSpace ℂ (ULift.{u} (Fin 1))

instance : Nontrivial E1.{u} :=
  nontrivial_of_ne (EuclideanSpace.single (ULift.up 0) (1 : ℂ)) 0 fun h => by
    simpa using congrArg norm h

/-- Agreement: on a separable Hilbert space every factor has separable predual (the identity
representation).
Catalogue: qt-def-factor-with-separable-predual. -/
theorem isSeparableFactor_of_separableSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsFactor) : M.IsSeparableFactor :=
  ⟨hM, H, inferInstance, inferInstance, inferInstance, inferInstance, M, ⟨StarAlgEquiv.refl ℂ _⟩⟩

/-- The scalars `ℂ1` on every nonzero Hilbert space `H`, separable or not, are a factor with
separable predual (`ℂ1 ≅ B(ℂ)`); separability is a property of the algebra, not of `H`.
Catalogue: qt-def-factor-with-separable-predual. -/
theorem isSeparableFactor_scalars [Nontrivial H] : (scalars H).IsSeparableFactor :=
  ⟨isFactor_scalars H, E1.{u}, inferInstance, inferInstance, inferInstance, inferInstance,
    scalars E1.{u}, ⟨(scalarsEquiv H).symm.trans (scalarsEquiv E1.{u})⟩⟩

end VonNeumannAlgebra.RadfordSanity
