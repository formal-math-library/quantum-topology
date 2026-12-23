import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Free modules extended from opens

For a sheaf of rings `R` on a space and an open `W`, maps out of the extension from `W` of the
free module on a type `S` into extensions from a smaller open `W'` are the families of sections
over `W'` indexed by `S`. So semilinear maps between free modules over the sections of `R` give
maps of these sheaves, with no condition on the opens.

## Main definitions and results

* `ClassicalLanglands.extendHom`, `ClassicalLanglands.extend_hom_ext`: maps between extensions;
* `ClassicalLanglands.freeExtendHom`, `ClassicalLanglands.freeExtend_hom_ext`: maps out of free
  extended modules;
* `ClassicalLanglands.toFreeExtend`: the linear map from the free module of sections.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

variable (R) in
/-- Restriction of the sections of the sheaf of rings. -/
abbrev ringRes {W V : Opens X} (h : V ≤ W) : R.obj.obj (op W) →+* R.obj.obj (op V) :=
  (R.obj.map (homOfLE h).op).hom

/-- Restriction between sections of a module, as a semilinear map. -/
def resSemilinear (M : SheafOfModules.{u} R) {W V : Opens X} (h : V ≤ W) :
    M.val.obj (op W) →ₛₗ[ringRes R h] M.val.obj (op V) where
  toFun := resHom M h
  map_add' := map_add _
  map_smul' := resHom_smul M h

lemma resHom_app {M N : SheafOfModules.{u} R} (φ : M ⟶ N) {W V : Opens X} (h : V ≤ W)
    (x : M.val.obj (op W)) : φ.val.app (op V) (resHom M h x) = resHom N h (φ.val.app (op W) x) :=
  PresheafOfModules.naturality_apply φ.val (homOfLE h).op x

lemma injective_resHom_of_le (M : SheafOfModules.{u} R) {W V : Opens X} (h : V ≤ W) (h' : W ≤ V) :
    Function.Injective (resHom M h) :=
  Function.LeftInverse.injective (g := resHom M h') fun x ↦
    (resHom_resHom M h' h x).trans (resHom_self M _ x)

variable {W W' W'' : Opens X} {M M' N : SheafOfModules.{u} R}

/-- Sections over `W` of the extension from `W` of a module. -/
abbrev ExtendSections (W : Opens X) (M : SheafOfModules.{u} R) : Type u :=
  ((extendFromOpen W R).obj M).val.obj (op W)

/-- The sections over the smaller open of a map between extensions, on a section over the
larger one. -/
def extendValue (h : W' ≤ W) (φ : (extendFromOpen W R).obj N ⟶ (extendFromOpen W' R).obj M) :
    ExtendSections W N →ₛₗ[ringRes R h] ExtendSections W' M :=
  (φ.val.app (op W')).hom.comp (resSemilinear ((extendFromOpen W R).obj N) h)

lemma extendValue_apply (h : W' ≤ W) (φ : (extendFromOpen W R).obj N ⟶ (extendFromOpen W' R).obj M)
    (x : ExtendSections W N) :
    extendValue h φ x = φ.val.app (op W') (resHom ((extendFromOpen W R).obj N) h x) := rfl

lemma extendValue_id (x : ExtendSections W M) :
    extendValue (le_refl W) (𝟙 ((extendFromOpen W R).obj M)) x = x :=
  (ConcreteCategory.congr_hom (congrArg ((extendFromOpen W R).obj M).val.presheaf.map
    (Subsingleton.elim (homOfLE (le_refl W)).op (𝟙 (op W)))) x).trans
      (ConcreteCategory.congr_hom (((extendFromOpen W R).obj M).val.presheaf.map_id _) x)

lemma extendValue_comp (h : W' ≤ W) (h' : W'' ≤ W')
    (φ : (extendFromOpen W R).obj N ⟶ (extendFromOpen W' R).obj M)
    (ψ : (extendFromOpen W' R).obj M ⟶ (extendFromOpen W'' R).obj M') (x : ExtendSections W N) :
    extendValue (h'.trans h) (φ ≫ ψ) x = extendValue h' ψ (extendValue h φ x) := by
  refine congrArg (ψ.val.app (op W'')) (Eq.trans ?_ (resHom_app φ h' _))
  exact congrArg (φ.val.app (op W'')) (resHom_resHom ((extendFromOpen W R).obj N) h' h x).symm

/-- Maps between extensions agree if they agree on the module. -/
theorem extend_hom_ext (h : W' ≤ W)
    {φ ψ : (extendFromOpen W R).obj N ⟶ (extendFromOpen W' R).obj M}
    (e : (extendFromOpenUnit W R).app N ≫ φ = (extendFromOpenUnit W R).app N ≫ ψ) : φ = ψ := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ ?_))
  obtain ⟨V⟩ := V
  let x' : N.val.obj (op (W ⊓ V)) := x
  have h₁ : W' ⊓ V ≤ V := inf_le_right
  refine injective_resHom_of_le M (inf_le_inf_left W' h₁)
    (le_inf inf_le_left le_rfl) ?_
  have key (χ : (extendFromOpen W R).obj N ⟶ (extendFromOpen W' R).obj M) :
      resHom M (inf_le_inf_left W' h₁) (χ.val.app (op V) x) =
        ((extendFromOpenUnit W R).app N ≫ χ).val.app (op (W' ⊓ V))
          (resHom N (inf_le_inf_right V h) x') := by
    change resHom ((extendFromOpen W' R).obj M) h₁ (χ.val.app (op V) x) =
      χ.val.app (op (W' ⊓ V)) _
    refine (resHom_app χ h₁ x).symm.trans (congrArg (χ.val.app (op (W' ⊓ V))) ?_)
    exact (resHom_resHom N (inf_le_right : W ⊓ (W' ⊓ V) ≤ W' ⊓ V) (inf_le_inf_right V h) x').symm
  exact (key φ).trans ((congr(($e).val.app (op (W' ⊓ V)) _)).trans (key ψ).symm)

/-- A map to an extension, on sections, with values in sections of the module. -/
def extendApp (ψ : N ⟶ (extendFromOpen W' R).obj M) (V : Opens X) :
    N.val.obj (op V) →+ M.val.obj (op (W' ⊓ V)) :=
  (ψ.val.app (op V)).hom.toAddMonoidHom

lemma extendApp_resHom (ψ : N ⟶ (extendFromOpen W' R).obj M) {U V : Opens X} (h : V ≤ U)
    (x : N.val.obj (op U)) :
    extendApp ψ V (resHom N h x) = resHom M (inf_le_inf_left W' h) (extendApp ψ U x) :=
  resHom_app ψ h x

lemma extendApp_smul (ψ : N ⟶ (extendFromOpen W' R).obj M) (V : Opens X)
    (r : R.obj.obj (op V)) (x : N.val.obj (op V)) :
    extendApp ψ V (r • x) =
      R.obj.map (homOfLE (inf_le_right : W' ⊓ V ≤ V)).op r • extendApp ψ V x :=
  (ψ.val.app (op V)).hom.map_smul r x

/-- The map between extensions given by a map to the smaller one. -/
def extendHom (h : W' ≤ W) (ψ : N ⟶ (extendFromOpen W' R).obj M) :
    (extendFromOpen W R).obj N ⟶ (extendFromOpen W' R).obj M :=
  homOfApp (M := (extendFromOpen W R).obj N) (N := (extendFromOpen W' R).obj M)
    (fun V ↦ (resHom M (le_inf inf_le_left le_rfl : W' ⊓ V ≤ W' ⊓ (W' ⊓ V))).comp
      ((extendApp ψ (W' ⊓ V)).comp (resHom N (inf_le_inf_right V h))))
    (fun {V V'} h' x ↦ by
      let x' : N.val.obj (op (W ⊓ V)) := x
      change resHom M (le_inf inf_le_left le_rfl : W' ⊓ V' ≤ W' ⊓ (W' ⊓ V'))
          (extendApp ψ (W' ⊓ V') (resHom N (inf_le_inf_right V' h)
            (resHom N (inf_le_inf_left W h') x'))) =
        resHom M (inf_le_inf_left W' h') (resHom M (le_inf inf_le_left le_rfl)
          (extendApp ψ (W' ⊓ V) (resHom N (inf_le_inf_right V h) x')))
      rw [resHom_resHom, ← resHom_resHom N (inf_le_inf_left W' h') (inf_le_inf_right V h),
        extendApp_resHom, resHom_resHom, resHom_resHom])
    fun V r x ↦ by
      let x' : N.val.obj (op (W ⊓ V)) := x
      change resHom M (le_inf inf_le_left le_rfl : W' ⊓ V ≤ W' ⊓ (W' ⊓ V))
          (extendApp ψ (W' ⊓ V) (resHom N (inf_le_inf_right V h)
            (R.obj.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op r • x'))) =
        R.obj.map (homOfLE (inf_le_right : W' ⊓ V ≤ V)).op r •
          resHom M (le_inf inf_le_left le_rfl : W' ⊓ V ≤ W' ⊓ (W' ⊓ V))
            (extendApp ψ (W' ⊓ V) (resHom N (inf_le_inf_right V h) x'))
      rw [resHom_smul, extendApp_smul, resHom_smul]
      congr 1
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl

lemma unit_extendHom (h : W' ≤ W) (ψ : N ⟶ (extendFromOpen W' R).obj M) :
    (extendFromOpenUnit W R).app N ≫ extendHom h ψ = ψ := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ ?_))
  obtain ⟨V⟩ := V
  change resHom M (le_inf inf_le_left le_rfl : W' ⊓ V ≤ W' ⊓ (W' ⊓ V))
      (extendApp ψ (W' ⊓ V) (resHom N (inf_le_inf_right V h)
        (resHom N (inf_le_right : W ⊓ V ≤ V) x))) = extendApp ψ V x
  rw [resHom_resHom, extendApp_resHom, resHom_resHom, resHom_self]

variable (W) in
/-- A section of the free module over an open. -/
def freeGen {S : Type u} (s : S) : (SheafOfModules.free (R := R) S).val.obj (op W) :=
  (SheafOfModules.freeSection s).eval (op W)

variable (W) in
/-- The generators of the extension from `W` of a free module. -/
def extendFreeGen {S : Type u} (s : S) : ExtendSections W (SheafOfModules.free (R := R) S) :=
  ((extendFromOpenUnit W R).app _).val.app (op W) (freeGen W s)

/-- The global section of the extension from an open of a section over it. -/
def extendGlobalSection (v : ExtendSections W M) : ((extendFromOpen W R).obj M).sections :=
  PresheafOfModules.sectionsMk
    (fun V ↦ resHom M (le_inf inf_le_left inf_le_left : W ⊓ V.unop ≤ W ⊓ W)
      (show M.val.obj (op (W ⊓ W)) from v))
    fun U _ i ↦ resHom_resHom M (inf_le_inf_left W i.unop.le)
      (le_inf inf_le_left inf_le_left : W ⊓ U.unop ≤ W ⊓ W) (show M.val.obj (op (W ⊓ W)) from v)

lemma extendGlobalSection_eval (v : ExtendSections W M) :
    (extendGlobalSection v).eval (op W) = v :=
  resHom_self M (le_inf inf_le_left inf_le_left : W ⊓ W ≤ W ⊓ W) (show M.val.obj (op (W ⊓ W)) from v)

/-- Global sections of an extension are determined by their values on the open. -/
lemma extendSections_ext {a b : ((extendFromOpen W R).obj M).sections}
    (e : a.eval (op W) = b.eval (op W)) : a = b := by
  refine PresheafOfModules.sections_ext _ _ fun V ↦ ?_
  obtain ⟨V⟩ := V
  have key (c : ((extendFromOpen W R).obj M).sections) :
      resHom M (inf_le_inf_left W inf_le_right : W ⊓ (W ⊓ V) ≤ W ⊓ V) (c.eval (op V)) =
        resHom M (inf_le_inf_left W inf_le_left : W ⊓ (W ⊓ V) ≤ W ⊓ W) (c.eval (op W)) :=
    (PresheafOfModules.sections_property c (homOfLE (inf_le_right : W ⊓ V ≤ V)).op).trans
      (PresheafOfModules.sections_property c (homOfLE (inf_le_left : W ⊓ V ≤ W)).op).symm
  exact injective_resHom_of_le M _ (le_inf inf_le_left le_rfl)
    ((key a).trans ((congrArg _ e).trans (key b).symm))

/-- The map out of the extension of a free module given by sections. -/
def freeExtendHom (h : W' ≤ W) {S : Type u} (v : S → ExtendSections W' M) :
    (extendFromOpen W R).obj (SheafOfModules.free S) ⟶ (extendFromOpen W' R).obj M :=
  extendHom h ((SheafOfModules.freeHomEquiv _).symm fun s ↦ extendGlobalSection (v s))

/-- The values on the generators are those of the composite with the unit. -/
lemma extendValue_extendFreeGen (h : W' ≤ W) {S : Type u}
    (φ : (extendFromOpen W R).obj (SheafOfModules.free S) ⟶ (extendFromOpen W' R).obj M) (s : S) :
    extendValue h φ (extendFreeGen W s) =
      (SheafOfModules.freeHomEquiv _ ((extendFromOpenUnit W R).app _ ≫ φ) s).eval (op W') := by
  refine congrArg (φ.val.app (op W')) ?_
  refine (resHom_app ((extendFromOpenUnit W R).app _) h _).symm.trans ?_
  exact congrArg _ (PresheafOfModules.sections_property (SheafOfModules.freeSection s)
    (homOfLE h).op)

lemma extendValue_freeExtendHom (h : W' ≤ W) {S : Type u} (v : S → ExtendSections W' M) (s : S) :
    extendValue h (freeExtendHom h v) (extendFreeGen W s) = v s := by
  refine (extendValue_extendFreeGen h _ s).trans ((congrArg (fun g ↦
    (SheafOfModules.freeHomEquiv _ g s).eval (op W'))
      (unit_extendHom h ((SheafOfModules.freeHomEquiv _).symm fun s ↦
        extendGlobalSection (v s)))).trans ?_)
  rw [Equiv.apply_symm_apply, extendGlobalSection_eval]

/-- Maps out of the extension of a free module agree if their values on the generators do. -/
theorem freeExtend_hom_ext (h : W' ≤ W) {S : Type u}
    {φ ψ : (extendFromOpen W R).obj (SheafOfModules.free S) ⟶ (extendFromOpen W' R).obj M}
    (e : ∀ s, extendValue h φ (extendFreeGen W s) = extendValue h ψ (extendFreeGen W s)) :
    φ = ψ :=
  extend_hom_ext h <| (SheafOfModules.freeHomEquiv _).injective <| funext fun s ↦
    extendSections_ext <| (extendValue_extendFreeGen h φ s).symm.trans
      ((e s).trans (extendValue_extendFreeGen h ψ s))

variable (R) (W) in
/-- The free module of sections maps to the sections of the extension of the free module. -/
def toFreeExtend (S : Type u) :
    (S →₀ R.obj.obj (op W)) →ₗ[R.obj.obj (op W)]
      ExtendSections W (SheafOfModules.free (R := R) S) :=
  Finsupp.linearCombination _ (extendFreeGen W)

lemma toFreeExtend_single_one {S : Type u} (s : S) :
    toFreeExtend R W S (Finsupp.single s 1) = extendFreeGen W s := by
  rw [toFreeExtend, Finsupp.linearCombination_single, one_smul]

/-- Maps out of the free module extend to the sheaf. -/
theorem extendValue_toFreeExtend (h : W' ≤ W) {S : Type u}
    (φ : (extendFromOpen W R).obj (SheafOfModules.free S) ⟶ (extendFromOpen W' R).obj M)
    (f : (S →₀ R.obj.obj (op W)) →ₛₗ[ringRes R h] ExtendSections W' M)
    (e : ∀ s, extendValue h φ (extendFreeGen W s) = f (Finsupp.single s 1))
    (x : S →₀ R.obj.obj (op W)) : extendValue h φ (toFreeExtend R W S x) = f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single s r =>
    rw [toFreeExtend, Finsupp.linearCombination_single, map_smulₛₗ, e, ← map_smulₛₗ,
      Finsupp.smul_single, smul_eq_mul, mul_one]

end ClassicalLanglands

end
