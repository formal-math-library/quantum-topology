import Canon.ClassicalLanglands.DModule.RelativeTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# The bimodule of a local functor between sheaves of modules

Let `Θ` be an additive functor from `R`-modules on `Y` to `S`-modules on `X` which is local along
`f : X ⟶ Y`: it takes maps bijective over the opens inside `V` to maps bijective over the opens
inside `f⁻¹V`. A section `m` of `M` over `V` gives a map from `R` to the extension of `M` from `V`,
right multiplication, so it evaluates the sections of `Θ R` inside `f⁻¹V` to those of `Θ M`.  For
`M = R` this makes `Θ R` a relative bimodule, the bimodule of Eilenberg and Watts.

## Main definitions

* `ClassicalLanglands.IsLocalAlong`: locality.
* `ClassicalLanglands.IsLocalAlong.sectionEval`: evaluation at a section.
* `ClassicalLanglands.IsLocalAlong.bimodule`: the bimodule `Θ R`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

section SectionMul

variable {Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {M : SheafOfModules.{u} R} {V : Opens Y}

lemma resHom_rfl {W : Opens Y} (h : W ≤ W) (x : M.val.obj (op W)) : resHom M h x = x := by
  change M.val.presheaf.map (homOfLE h).op x = x
  rw [Subsingleton.elim (homOfLE h).op (𝟙 _), CategoryTheory.Functor.map_id]
  rfl

/-- The extension from `V` does not change the sections over opens inside `V`. -/
theorem bijective_extendFromOpenUnit_app {W : Opens Y} (h : W ≤ V) :
    Function.Bijective (((extendFromOpenUnit V R).app M).val.app (op W)).hom :=
  Function.bijective_iff_has_inverse.2
    ⟨fun y ↦ resHom M (le_inf h le_rfl : W ≤ V ⊓ W) y,
      fun x ↦ (resHom_resHom M (le_inf h le_rfl) inf_le_right x).trans (resHom_rfl _ x),
      fun y ↦ (resHom_resHom M inf_le_right (le_inf h le_rfl) y).trans (resHom_rfl le_rfl y)⟩

/-- Right multiplication by a section over `V`, on the extensions from `V`. -/
def sectionMul (m : M.val.obj (op V)) :
    (extendFromOpen V R).obj (SheafOfModules.unit R) ⟶ (extendFromOpen V R).obj M :=
  homOfApp (M := (extendFromOpen V R).obj (SheafOfModules.unit R))
    (N := (extendFromOpen V R).obj M)
    (fun W ↦ show R.obj.obj (op (V ⊓ W)) →+ M.val.obj (op (V ⊓ W)) from AddMonoidHom.mk'
      (fun s ↦ s • resHom M (inf_le_left : V ⊓ W ≤ V) m)
      fun s s' ↦ add_smul s s' _)
    (fun {W W'} h (s : R.obj.obj (op (V ⊓ W))) ↦ by
      change R.obj.map (homOfLE (inf_le_inf_left V h)).op s •
          resHom M (inf_le_left : V ⊓ W' ≤ V) m =
        resHom M (inf_le_inf_left V h) (s • resHom M (inf_le_left : V ⊓ W ≤ V) m)
      rw [resHom_smul, resHom_resHom])
    fun W r (s : R.obj.obj (op (V ⊓ W))) ↦
      mul_smul (R.obj.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op r) s
      (resHom M (inf_le_left : V ⊓ W ≤ V) m)

theorem sectionMul_app_apply (m : M.val.obj (op V)) (W : Opens Y)
    (s : R.obj.obj (op (V ⊓ W))) :
    (sectionMul m).val.app (op W) s = s • resHom M (inf_le_left : V ⊓ W ≤ V) m :=
  rfl

/-- Two maps out of an extension agree if they agree on sections. -/
theorem extendFromOpen_hom_ext {N : SheafOfModules.{u} R}
    {φ ψ : (extendFromOpen V R).obj M ⟶ N}
    (h : ∀ (W : Opens Y) (s : M.val.obj (op (V ⊓ W))), φ.val.app (op W) s = ψ.val.app (op W) s) :
    φ = ψ :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun s ↦ h W.unop s

theorem sectionMul_add (m m' : M.val.obj (op V)) :
    sectionMul (m + m') = sectionMul m + sectionMul m' :=
  extendFromOpen_hom_ext fun W (s : R.obj.obj (op (V ⊓ W))) ↦ by
    change s • resHom M (inf_le_left : V ⊓ W ≤ V) (m + m') =
      s • resHom M (inf_le_left : V ⊓ W ≤ V) m + s • resHom M (inf_le_left : V ⊓ W ≤ V) m'
    rw [map_add, smul_add]

theorem sectionMul_one : sectionMul (M := SheafOfModules.unit R) (1 : R.obj.obj (op V)) = 𝟙 _ :=
  extendFromOpen_hom_ext fun W (s : R.obj.obj (op (V ⊓ W))) ↦ by
    change s * R.obj.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op (1 : R.obj.obj (op V)) = s
    exact (congrArg (s * ·) (map_one _)).trans (mul_one s)

theorem sectionMul_smul (r : R.obj.obj (op V)) (m : M.val.obj (op V)) :
    sectionMul (M := SheafOfModules.unit R) r ≫ sectionMul m = sectionMul (r • m) :=
  extendFromOpen_hom_ext fun W (s : R.obj.obj (op (V ⊓ W))) ↦ by
    change (s * R.obj.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op r) •
        resHom M (inf_le_left : V ⊓ W ≤ V) m =
      s • resHom M (inf_le_left : V ⊓ W ≤ V) (r • m)
    rw [resHom_smul, mul_smul]

theorem sectionMul_natural {N : SheafOfModules.{u} R} (g : M ⟶ N) (m : M.val.obj (op V)) :
    sectionMul m ≫ (extendFromOpen V R).map g = sectionMul (g.val.app (op V) m) :=
  extendFromOpen_hom_ext fun W (s : R.obj.obj (op (V ⊓ W))) ↦ by
    change g.val.app (op (V ⊓ W)) (s • resHom M (inf_le_left : V ⊓ W ≤ V) m) =
      s • resHom N (inf_le_left : V ⊓ W ≤ V) (g.val.app (op V) m)
    refine ((g.val.app (op (V ⊓ W))).hom.map_smul s _).trans (congrArg (s • ·) ?_)
    exact PresheafOfModules.naturality_apply g.val (homOfLE (inf_le_left : V ⊓ W ≤ V)).op m

theorem sectionMul_restrict {V' : Opens Y} (h : V' ≤ V) (m : M.val.obj (op V)) :
    sectionMul m ≫ (extendFromOpenMap R h).app M =
      (extendFromOpenMap R h).app (SheafOfModules.unit R) ≫ sectionMul (resHom M h m) :=
  extendFromOpen_hom_ext fun W (s : R.obj.obj (op (V ⊓ W))) ↦ by
    change resHom M (inf_le_inf_right W h) (s • resHom M (inf_le_left : V ⊓ W ≤ V) m) =
      R.obj.map (homOfLE (inf_le_inf_right W h)).op s •
        resHom M (inf_le_left : V' ⊓ W ≤ V') (resHom M h m)
    rw [resHom_smul, resHom_resHom, resHom_resHom]

theorem extendFromOpenUnit_comp_map (D D' : Opens Y) (h : D' ≤ D) (M : SheafOfModules.{u} R) :
    (extendFromOpenUnit D R).app M ≫ (extendFromOpenMap R h).app M =
      (extendFromOpenUnit D' R).app M :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ resHom_resHom M (inf_le_inf_right W.unop h) inf_le_right x

end SectionMul

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- A functor of sheaves of modules is local along `f` if it takes maps bijective over the opens
inside `V` to maps bijective over the opens inside `f⁻¹V`. -/
def IsLocalAlong (Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) : Prop :=
  ∀ ⦃M N : SheafOfModules.{u} R⦄ (φ : M ⟶ N) (V : Opens Y),
    (∀ W ≤ V, Function.Bijective (φ.val.app (op W)).hom) →
      ∀ U : Opens X, U ≤ (Opens.map f).obj V →
        Function.Bijective ((Θ.map φ).val.app (op U)).hom

namespace IsLocalAlong

variable {f} {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} (hΘ : IsLocalAlong f Θ)
  {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V)

/-- Sections of `Θ M` inside `f⁻¹V` are those of `Θ` of the extension of `M` from `V`. -/
def unitEquiv (M : SheafOfModules.{u} R) :
    (Θ.obj M).val.obj (op U) ≃ₗ[S.obj.obj (op U)]
      (Θ.obj ((extendFromOpen V R).obj M)).val.obj (op U) :=
  LinearEquiv.ofBijective ((Θ.map ((extendFromOpenUnit V R).app M)).val.app (op U)).hom
    (hΘ _ V (fun _ hW ↦ bijective_extendFromOpenUnit_app hW) U hU)

variable {M : SheafOfModules.{u} R}

/-- Evaluation at a section over `V`. -/
def sectionEval (m : M.val.obj (op V)) :
    (Θ.obj (SheafOfModules.unit R)).val.obj (op U) →ₗ[S.obj.obj (op U)]
      (Θ.obj M).val.obj (op U) :=
  (hΘ.unitEquiv hU M).symm.toLinearMap ∘ₗ
    ((Θ.map (sectionMul m)).val.app (op U)).hom ∘ₗ
      (hΘ.unitEquiv hU (SheafOfModules.unit R)).toLinearMap

theorem unitEquiv_sectionEval (m : M.val.obj (op V))
    (t : (Θ.obj (SheafOfModules.unit R)).val.obj (op U)) :
    hΘ.unitEquiv hU M (hΘ.sectionEval hU m t) =
      ((Θ.map (sectionMul m)).val.app (op U)).hom
        (hΘ.unitEquiv hU (SheafOfModules.unit R) t) :=
  (hΘ.unitEquiv hU M).apply_symm_apply _

theorem sectionEval_add [Θ.Additive] (m m' : M.val.obj (op V)) :
    hΘ.sectionEval hU (m + m') = hΘ.sectionEval hU m + hΘ.sectionEval hU m' := by
  refine LinearMap.ext fun t ↦ (hΘ.unitEquiv hU M).injective ?_
  rw [LinearMap.add_apply, map_add, unitEquiv_sectionEval, unitEquiv_sectionEval,
    unitEquiv_sectionEval, sectionMul_add, Functor.map_add]
  rfl

theorem sectionEval_one :
    hΘ.sectionEval (M := SheafOfModules.unit R) hU (1 : R.obj.obj (op V)) = LinearMap.id := by
  refine LinearMap.ext fun t ↦ (hΘ.unitEquiv hU _).injective ?_
  refine (hΘ.unitEquiv_sectionEval hU (M := SheafOfModules.unit R) _ t).trans ?_
  rw [sectionMul_one, Θ.map_id]
  rfl

/-- Evaluation at `r • m` is evaluation at `r` followed by evaluation at `m`. -/
theorem sectionEval_smul (r : R.obj.obj (op V)) (m : M.val.obj (op V))
    (t : (Θ.obj (SheafOfModules.unit R)).val.obj (op U)) :
    hΘ.sectionEval hU m (hΘ.sectionEval (M := SheafOfModules.unit R) hU r t) =
      hΘ.sectionEval hU (r • m) t := by
  apply (hΘ.unitEquiv hU M).injective
  refine (hΘ.unitEquiv_sectionEval hU m _).trans
    (Eq.trans ?_ (hΘ.unitEquiv_sectionEval hU (r • m) t).symm)
  refine (congrArg _ (hΘ.unitEquiv_sectionEval hU (M := SheafOfModules.unit R) r t)).trans ?_
  rw [← sectionMul_smul r m, Θ.map_comp]
  rfl

/-- Evaluation commutes with restriction on `X`. -/
theorem sectionEval_res {U' : Opens X} (i : U' ⟶ U) (m : M.val.obj (op V))
    (t : (Θ.obj (SheafOfModules.unit R)).val.obj (op U)) :
    (Θ.obj M).val.map i.op (hΘ.sectionEval hU m t) =
      hΘ.sectionEval (i.le.trans hU) m ((Θ.obj (SheafOfModules.unit R)).val.map i.op t) := by
  apply (hΘ.unitEquiv (i.le.trans hU) M).injective
  refine Eq.trans ?_ (hΘ.unitEquiv_sectionEval (i.le.trans hU) m _).symm
  refine (PresheafOfModules.naturality_apply _ i.op _).trans ?_
  refine (congrArg _ (hΘ.unitEquiv_sectionEval hU m t)).trans ?_
  refine (PresheafOfModules.naturality_apply _ i.op _).symm.trans (congrArg _ ?_)
  exact (PresheafOfModules.naturality_apply _ i.op t).symm

/-- Evaluation at the restriction of a section. -/
theorem sectionEval_map {V' : Opens Y} (h : V' ≤ V) (hU' : U ≤ (Opens.map f).obj V')
    (m : M.val.obj (op V)) (t : (Θ.obj (SheafOfModules.unit R)).val.obj (op U)) :
    hΘ.sectionEval hU' (resHom M h m) t =
      hΘ.sectionEval (hU'.trans ((Opens.map f).monotone h)) m t := by
  apply (hΘ.unitEquiv hU' M).injective
  rw [unitEquiv_sectionEval]
  have key : ∀ (N : SheafOfModules.{u} R) (z : (Θ.obj N).val.obj (op U)),
      hΘ.unitEquiv hU' N z =
        ((Θ.map ((extendFromOpenMap R h).app N)).val.app (op U)).hom
          (hΘ.unitEquiv (hU'.trans ((Opens.map f).monotone h)) N z) := fun N z ↦ by
    change ((Θ.map ((extendFromOpenUnit V' R).app N)).val.app (op U)).hom z = _
    rw [← extendFromOpenUnit_comp_map V V' h N, Θ.map_comp]
    rfl
  rw [key, key, hΘ.unitEquiv_sectionEval]
  have e := congrArg (fun φ ↦ ((Θ.map φ).val.app (op U)).hom
    (hΘ.unitEquiv (hU'.trans ((Opens.map f).monotone h)) (SheafOfModules.unit R) t))
    (sectionMul_restrict h m)
  simp only [Θ.map_comp] at e
  exact e.symm

/-- Evaluation is natural. -/
theorem sectionEval_natural {N : SheafOfModules.{u} R} (g : M ⟶ N) (m : M.val.obj (op V))
    (t : (Θ.obj (SheafOfModules.unit R)).val.obj (op U)) :
    ((Θ.map g).val.app (op U)).hom (hΘ.sectionEval hU m t) =
      hΘ.sectionEval hU (g.val.app (op V) m) t := by
  apply (hΘ.unitEquiv hU N).injective
  rw [unitEquiv_sectionEval, ← sectionMul_natural g m]
  have hsq : ∀ z, hΘ.unitEquiv hU N (((Θ.map g).val.app (op U)).hom z) =
      ((Θ.map ((extendFromOpen V R).map g)).val.app (op U)).hom (hΘ.unitEquiv hU M z) :=
    fun z ↦ by
    have e := congrArg (fun φ ↦ ((Θ.map φ).val.app (op U)).hom z)
      ((extendFromOpenUnit V R).naturality g)
    simp only [Functor.id_map, Θ.map_comp] at e
    exact e
  rw [hsq, unitEquiv_sectionEval, Θ.map_comp]
  rfl

/-- The bimodule `Θ R`: a section of `R` over `V` acts inside `f⁻¹V` by evaluation at it. -/
def bimodule [Θ.Additive] : RelativeBimodule f S.obj R.obj where
  carrier := (Θ.obj (SheafOfModules.unit R)).val
  act {_ V} h :=
    { toFun := fun r ↦ hΘ.sectionEval (M := SheafOfModules.unit R) h r.unop
      map_one' := hΘ.sectionEval_one h
      map_mul' := fun r r' ↦ LinearMap.ext fun t ↦
        (hΘ.sectionEval_smul (M := SheafOfModules.unit R) h r'.unop r.unop t).symm
      map_zero' := left_eq_add.1 <|
        (congrArg (fun z : R.obj.obj (op V) ↦ hΘ.sectionEval (M := SheafOfModules.unit R) h z)
          (add_zero (0 : R.obj.obj (op V)))).symm.trans
        (hΘ.sectionEval_add (M := SheafOfModules.unit R) h (0 : R.obj.obj (op V)) 0)
      map_add' := fun r r' ↦ hΘ.sectionEval_add (M := SheafOfModules.unit R) h r.unop r'.unop }
  act_map_left i h r t := hΘ.sectionEval_res (M := SheafOfModules.unit R) h i r t
  act_map_right {_ V V'} j h r t :=
    (congrArg (fun z : R.obj.obj (op V') ↦ hΘ.sectionEval (M := SheafOfModules.unit R) h z t)
      (congrArg (fun k : V' ⟶ V ↦ R.obj.map k.op r) (Subsingleton.elim j (homOfLE j.le)))).trans
      (hΘ.sectionEval_map (M := SheafOfModules.unit R) j.le h r t)

end IsLocalAlong

end ClassicalLanglands

end
