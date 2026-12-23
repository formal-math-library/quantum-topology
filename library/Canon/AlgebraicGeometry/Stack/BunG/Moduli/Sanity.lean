import Canon.AlgebraicGeometry.Stack.BunG.Moduli
import Canon.RT.Witnesses.AlgebraicGeometry.Stack.BunG
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.Free

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open RT.Witnesses.AlgebraicGeometry.Stack.BunG
open scoped MonObj

namespace BunGModuliSanity

/-- The origin `0 ∈ 𝔸¹_ℚ`. -/
abbrev originQ : Spec ringQ ⟶ Spec ringA1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))

/-- `𝔾_m` over `ℚ` is commutative. -/
instance : IsCommMonObj (Over.mk gmQ.hom) := inferInstanceAs (IsCommMonObj gmQ)

/-- `𝔾_m` over `𝔸¹_ℚ` is commutative. -/
instance : IsCommMonObj gmA1 := Over.isCommMonObj_mk_pullbackSnd

/-- The squaring endomorphism `t ↦ t²` of `𝔾_m` over `𝔸¹_ℚ`. -/
def sqGm : gmA1 ⟶ gmA1 := lift (𝟙 _) (𝟙 _) ≫ μ[gmA1]

instance : IsMonHom sqGm := by unfold sqGm; infer_instance

section Res

variable (V : Type*) [Category V] [MonoidalCategory V] {G H : Type*} [Monoid G] [Monoid H]
  (f : G →* H)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Restriction `Action.res V f` is monoidal (all structure maps identities). -/
instance resMonoidal : (Action.res V f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) (fun _ => rfl)
      μIso := fun _ _ => Action.mkIso (Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_left := by
        intros; ext
        simp only [Action.tensorObj_V, Action.res_obj_V, Action.comp_hom, Action.whiskerRight_hom,
          Action.res_map_hom, Action.mkIso_hom_hom, Iso.refl_hom, Category.comp_id,
          Category.id_comp]
      μIso_hom_natural_right := by
        intros; ext
        simp only [Action.tensorObj_V, Action.res_obj_V, Action.comp_hom, Action.whiskerLeft_hom,
          Action.res_map_hom, Action.mkIso_hom_hom, Iso.refl_hom, Category.comp_id,
          Category.id_comp]
      associativity := by
        intros; ext
        simp only [Action.tensorObj_V, Action.res_obj_V, Action.comp_hom, Action.whiskerRight_hom,
          Action.mkIso_hom_hom, Iso.refl_hom, id_whiskerRight, Action.res_map_hom,
          Action.associator_hom_hom, Category.id_comp, Action.whiskerLeft_hom, whiskerLeft_id,
          Category.comp_id]
      left_unitality := by
        intros; ext
        simp only [Action.tensorObj_V, Action.tensorUnit_V, Action.res_obj_V,
          Action.leftUnitor_hom_hom, Action.comp_hom, Action.whiskerRight_hom, Action.mkIso_hom_hom,
          Iso.refl_hom, id_whiskerRight, Action.res_map_hom, Category.id_comp]
      right_unitality := by
        intros; ext
        simp only [Action.tensorObj_V, Action.res_obj_V, Action.tensorUnit_V,
          Action.rightUnitor_hom_hom, Action.comp_hom, Action.whiskerLeft_hom, Action.mkIso_hom_hom,
          Iso.refl_hom, whiskerLeft_id, Action.res_map_hom, Category.id_comp] }

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Restriction `Action.res V f` is braided. -/
instance resBraided [BraidedCategory V] : (Action.res V f).Braided where
  braided X Y := by
    have h : ∀ X Y : Action V H, (Functor.LaxMonoidal.μ (Action.res V f) X Y).hom = 𝟙 _ :=
      fun _ _ => rfl
    ext
    simp only [Action.tensorObj_V, Action.res_obj_V, Action.comp_hom, h, Action.res_map_hom,
      Action.β_hom_hom, Category.id_comp, Category.comp_id]

end Res

/-- The inclusion `ℤ/2 → ℤ/4`, `1 ↦ 2`. -/
def incTwoFour : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) :=
  AddMonoidHom.toMultiplicative (ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩)

/-- `oblv_{ℤ/2} ∘ Res^{ℤ/4}_{ℤ/2} = oblv_{ℤ/4}` (the identity on underlying spaces). -/
def resIso : Action.res (ModuleCat.{0} ℚ) incTwoFour ⋙ Action.forget _ _ ≅
    Action.forget (ModuleCat.{0} ℚ) (Multiplicative (ZMod 4)) :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The identification `resIso` is monoidal. -/
instance : NatTrans.IsMonoidal resIso.hom where
  unit := by
    ext
    rfl
  tensor X Y := by
    have h : (Functor.LaxMonoidal.μ (Action.res (ModuleCat.{0} ℚ) incTwoFour) X Y).hom = 𝟙 _ :=
      rfl
    have hA : ∀ Z, resIso.hom.app Z = 𝟙 _ := fun _ => rfl
    simp only [hA, Functor.LaxMonoidal.comp_μ, h, Action.forget_μ, Action.forget_map]
    erw [id_tensorHom_id]
    rfl

/-- Over an empty `D`, the product `D ⊗ W` in `Over X` is empty. -/
theorem isEmpty_tensor_left {X : Scheme.{u}} {D : Over X} (h : IsEmpty D.left) (W : Over X) :
    IsEmpty (D ⊗ W).left :=
  ⟨fun a => h.false ((fst D W).left.base a)⟩

/-- Over an empty `D`, maps out of `D ⊗ W` in `Over X` are unique. -/
theorem hom_ext_of_isEmpty_left {X : Scheme.{u}} {D W V : Over X} (h : IsEmpty D.left)
    (f g : D ⊗ W ⟶ V) : f = g := by
  have := isEmpty_tensor_left h W
  ext1
  exact isInitialOfIsEmpty.hom_ext _ _

/-- `Spec ℚ` has no endomorphism but the identity. -/
theorem spec_rat_hom_eq_id (f : Spec ringQ ⟶ Spec ringQ) : f = 𝟙 _ := by
  rw [← Spec.map_preimage f, ← Spec.map_id, Spec.map_inj]
  ext x
  exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (Spec.preimage f).hom (RingHom.id ℚ))) x

/-- The point `t = 2` of `𝔾_m(ℚ)` is not the unit `t = 1` (the counit of `ℚ[t, t⁻¹]`). -/
theorem evalTwo_ne_counit :
    evalTwo ≠ CommRingCat.ofHom (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ) : _ →+* ℚ) := by
  intro h
  have h1 := congrArg (fun φ : ringGm ⟶ ringQ => φ.hom (LaurentPolynomial.T 1)) h
  have hε : ∀ x, Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ) x = Coalgebra.counit x :=
    fun x => by rw [← AlgHom.toLinearMap_apply, Bialgebra.toLinearMap_counitAlgHom]
  simp only [evalTwo, CommRingCat.hom_ofHom, LaurentPolynomial.eval₂_T, RingHom.coe_coe, hε] at h1
  rw [LaurentPolynomial.T, AddMonoidAlgebra.counit_single] at h1
  norm_num at h1

/-- The unit of `𝔾_m × 𝔸¹ → 𝔸¹` is the pullback of the unit of `𝔾_m` over `ℚ`. -/
theorem one_gmA1_left_fst :
    (MonObj.one : 𝟙_ _ ⟶ gmA1).left ≫ pullback.fst gmQ.hom affineLine =
      affineLine ≫ (MonObj.one : 𝟙_ _ ⟶ Over.mk gmQ.hom).left := by
  change (Functor.LaxMonoidal.ε (Over.pullback affineLine) ≫
    (Over.pullback affineLine).map (MonObj.one : 𝟙_ _ ⟶ Over.mk gmQ.hom)).left ≫ _ = _
  rw [Over.comp_left, Category.assoc]
  simp only [Over.pullback_map_left]
  erw [pullback.lift_fst]
  rw [← Category.assoc]
  congr 1
  have h : pullback.fst (𝟙_ (Over (Spec ringQ))).hom affineLine =
      pullback.snd (𝟙_ (Over (Spec ringQ))).hom affineLine ≫ affineLine :=
    (Category.comp_id _).symm.trans pullback.condition
  have h2 := Over.w (Functor.LaxMonoidal.ε (Over.pullback affineLine))
  simp only [Over.pullback_obj_hom] at h2
  rw [h, reassoc_of% h2]
  exact Category.id_comp _

/-- On an `𝔸¹_ℚ`-scheme with a `ℚ`-point, the constant section `2` of `𝔾_m` is not the unit. -/
theorem one_ne_constTwo {W : Over (Spec ringA1)} (w : Spec ringQ ⟶ W.left) :
    toUnit W ≫ MonObj.one ≠ constTwo W := by
  intro h
  have h1 := congrArg (fun f : W ⟶ gmA1 => w ≫ f.left ≫ pullback.fst gmQ.hom affineLine) h
  simp only [Over.comp_left, Category.assoc, one_gmA1_left_fst, constTwo, Over.homMk_left,
    pullback.lift_fst] at h1
  have e1 := spec_rat_hom_eq_id ((w ≫ (toUnit W).left) ≫ affineLine)
  have e2 := spec_rat_hom_eq_id ((w ≫ W.hom) ≫ affineLine)
  simp only [← Category.assoc, e1, Category.id_comp] at h1
  have h2 : ((w ≫ W.hom) ≫ affineLine) ≫ Spec.map evalTwo = Spec.map evalTwo := by
    rw [e2]
    exact Category.id_comp _
  have h3 : Spec.map (CommRingCat.ofHom
      (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ) : _ →+* ℚ)) = Spec.map evalTwo :=
    h1.trans ((Category.assoc _ _ _).symm.trans h2)
  exact evalTwo_ne_counit (Spec.map_injective h3).symm

/-- The constant section `2` is natural in the `𝔸¹_ℚ`-scheme. -/
theorem comp_constTwo {W W' : Over (Spec ringA1)} (g : W ⟶ W') : g ≫ constTwo W' = constTwo W := by
  ext1
  simp only [Over.comp_left, constTwo, Over.homMk_left]
  apply pullback.hom_ext
  · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, Over.w g]
  · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Over.w g]

/-- On `D ×_{𝔸¹} 𝔸¹` with a `ℚ`-point, the sections `1` and `2` of the trivial `𝔾_m`-torsor
differ. -/
theorem unitSection_ne_twoSection {D : Over (Spec ringA1)} (w : Spec ringQ ⟶ (D ⊗ curveT).left) :
    (lift (toUnit _ ≫ MonObj.one) (snd D curveT) : D ⊗ curveT ⟶ gmA1 ⊗ curveT) ≠
      lift (constTwo _) (snd D curveT) := by
  intro h
  exact one_ne_constTwo w (by simpa only [lift_fst] using congrArg (· ≫ fst gmA1 curveT) h)

attribute [local instance] BunGSanity.trivialModObj in
/-- Along squaring, the identity of the trivial `𝔾_m`-torsor is not equivariant: `2 · 1 ≠ 4 · 1`. -/
theorem sq_smul_ne :
    ModObj.smul (M := gmA1) (X := gmA1 ⊗ curveT) ≫ 𝟙 _ ≠
      (sqGm ⊗ₘ 𝟙 _) ≫ ModObj.smul (M := gmA1) (X := gmA1 ⊗ curveT) := by
  intro hs
  have h1 := congrArg (fun g => lift (constTwo curveT) (lift (toUnit _ ≫ η[gmA1]) (𝟙 curveT)) ≫
    g ≫ fst gmA1 curveT) hs
  simp only [selfLeftAction_actionObj, BunGSanity.trivial_smul, MonObj.mul_eq_mul,
    Category.comp_id, Category.assoc, whiskerRight_fst, MonObj.comp_mul, associator_inv_fst_fst,
    associator_inv_fst_snd, lift_fst, lift_snd_assoc, sqGm, lift_snd, tensorHom_id,
    whiskerRight_tensor, Iso.hom_inv_id_assoc, whiskerRight_fst_assoc, whiskerRight_snd,
    mul_left_inj, left_eq_mul] at h1
  exact one_ne_constTwo (pullback.lift (originQ ≫ affineLine) originQ
    (by simp only [Over.mk_hom, Category.comp_id])) h1.symm

/-- `Ω_{ℚ[x,y]/ℚ}` is free of rank two. -/
theorem finrank_kaehler_plane :
    Module.finrank (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ] = 2 := by
  rw [Module.finrank_eq_card_basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)),
    Fintype.card_fin]

section Level

variable {X S : Scheme.{u}}

/-- A level structure on `D = X` (the unit of `Over X`) is a section of `P` over all of `X ×_S T`,
i.e. a trivialization of `P`. -/
theorem levelAt_unit_section (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]
    (a : Bun.LevelAt p 𝒢 (𝟙_ (Over X))) :
    ∃ s : (Over.pullback p).obj a.toBun.base ⟶ a.toBun.torsor.tot,
      s ≫ a.toBun.torsor.proj = 𝟙 _ :=
  ⟨(λ_ _).inv ≫ a.triv, by rw [Category.assoc, a.triv_proj, leftUnitor_inv_snd]⟩

/-- Degenerate `D = ∅`: every point of `Bun_𝒢` carries exactly one level-`D` structure, i.e.
`Bun_𝒢^{levelD} → Bun_𝒢` is a bijection on objects. -/
theorem levelAt_toBun_bijective_of_isEmpty (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (D : Over X)
    (h : IsEmpty D.left) :
    Function.Bijective (Bun.LevelAt.toBun : Bun.LevelAt p 𝒢 D → Bun p 𝒢) := by
  refine ⟨fun a b hab => ?_, fun B => ?_⟩
  · obtain ⟨B, t, _⟩ := a
    obtain ⟨B', t', _⟩ := b
    cases hab
    congr
    exact hom_ext_of_isEmpty_left h _ _
  · have := isEmpty_tensor_left h ((Over.pullback p).obj B.base)
    exact ⟨⟨B, Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _),
      hom_ext_of_isEmpty_left h _ _⟩, rfl⟩

/-- Degenerate divisor `0·x = ∅`: every point of `Bun_𝒢` carries exactly one level-`0x`
structure, i.e. `Bun_{𝒢,0x} → Bun_𝒢` is a bijection on objects. -/
theorem levelMultiple_zero_bijective (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (x : S ⟶ X) :
    Function.Bijective (Bun.LevelAt.toBun : Bun.LevelMultiple p 𝒢 x 0 → Bun p 𝒢) := by
  apply levelAt_toBun_bijective_of_isEmpty
  change IsEmpty (x.ker ^ 0).subscheme
  rw [pow_zero, Scheme.IdealSheafData.one_eq_top]
  infer_instance

/-- `x^{(n)} = (n+1)x`: a full level structure at `x` restricts to a level-`(n+1)x` structure on the
same bundle (the projection `Bun_{G,x} → Bun_{G,(n+1)x}` of the limit). -/
theorem exists_levelMultiple_of_levelStructure (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (x : S ⟶ X)
    (a : Bun.LevelStructure p 𝒢 x) (n : ℕ) :
    ∃ b : Bun.LevelMultiple p 𝒢 x (n + 1), b.toBun = a.toBun :=
  ⟨⟨a.toBun, a.triv n, a.triv_proj n⟩, rfl⟩

end Level

/-- The `ℚ`-point `0` of `V(I_0^n) ×_{𝔸¹} 𝔸¹` for `n ≥ 1`. -/
def originPoint (n : ℕ) (hn : n ≠ 0) : Spec ringQ ⟶
    ((Scheme.IdealSheafData.subschemeFunctor _).obj (Opposite.op (originQ.ker ^ n)) ⊗
      curveT).left :=
  (lift (Over.homMk (U := Over.mk originQ) (originQ.toImage ≫ Scheme.IdealSheafData.inclusion
      (Scheme.IdealSheafData.le_def.2 fun U => by
        simpa only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] using
          Ideal.pow_le_self (I := originQ.ker.ideal U) hn)) (by
        change (_ ≫ _) ≫ Scheme.IdealSheafData.subschemeι _ = _
        rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
        exact originQ.toImage_imageι))
    (Over.homMk (U := Over.mk originQ) (V := curveT)
      (pullback.lift (originQ ≫ affineLine) originQ
        (by simp only [Over.mk_left, Over.mk_hom, Category.comp_id]))
      (pullback.lift_snd _ _ _))).left

/-- A point of `Bun_{𝔾_m}^{levelD}` for the curve `𝔸¹_ℚ` and `D = 2·0 = V(I_0^2)` the double point
at the origin: the trivial `𝔾_m`-bundle with its unit section over `D ×_S T` (degenerate: the unit
section exists for every group). -/
def gmLevelAtOrigin : Bun.LevelAt affineLine gmA1
    ((Scheme.IdealSheafData.subschemeFunctor _).obj (Opposite.op (originQ.ker ^ 2))) :=
  ⟨trivialGmBun, lift (toUnit _ ≫ MonObj.one) (snd _ _), lift_snd _ _⟩

/-- MODEL: a point of `Bun_{𝔾_m}^{level 2·0}` on `𝔸¹_ℚ` with a non-unit section: the trivial
`𝔾_m`-bundle with the constant section `2` over the double point `2·0 = V(I_0^2)`, i.e. the
trivialization `P|_{2·0} ≅ 𝔾_m × 2·0` differing from the unit one by `2 ∈ 𝔾_m(2·0)`. -/
def gmLevelTwo : Bun.LevelMultiple affineLine gmA1 originQ 2 :=
  ⟨trivialGmBun, lift (constTwo _) (snd _ _), lift_snd _ _⟩

/-- Stated at `Bun.LevelAt` itself: the point `gmLevelTwo` of `Bun_{𝔾_m}^{levelD}` on
`𝔸¹_ℚ`, `D = 2·0 = V(I_0^2)` the double point at the origin: the trivial `𝔾_m`-bundle with the
constant non-unit section `2` over `D ×_S T`. -/
def gmLevelAtTwo : Bun.LevelAt affineLine gmA1
    ((Scheme.IdealSheafData.subschemeFunctor _).obj (Opposite.op (originQ.ker ^ 2))) :=
  ⟨trivialGmBun, lift (constTwo _) (snd _ _), lift_snd _ _⟩

/-- `gmLevelAtTwo` is the level-`2·0` point `gmLevelTwo`. -/
theorem gmLevelAtTwo_eq : gmLevelAtTwo = gmLevelTwo := rfl

/-- The trivial `𝔾_m`-bundle with the unit section on the point `1·0 = V(I_0)`. -/
def gmLevelAtPoint : Bun.LevelMultiple affineLine gmA1 originQ 1 :=
  ⟨trivialGmBun, lift (toUnit _ ≫ MonObj.one) (snd _ _), lift_snd _ _⟩

/-- `Bun_𝒢^{levelD} → Bun_𝒢` is not injective for `D = 2·0 ≠ ∅`: the MODEL (section `2`) and the
unit section are two level structures on the same point of `Bun_{𝔾_m}`. -/
theorem forget_gmLevelTwo :
    (Bun.LevelAt.forget affineLine gmA1 _).obj gmLevelTwo =
        (Bun.LevelAt.forget affineLine gmA1 _).obj gmLevelAtOrigin ∧
      gmLevelTwo ≠ gmLevelAtOrigin := by
  refine ⟨rfl, fun h => ?_⟩
  have h' : HEq gmLevelTwo.triv gmLevelAtOrigin.triv := by rw [h]
  replace h' := eq_of_heq h'
  exact unitSection_ne_twoSection (originPoint 2 two_ne_zero) h'.symm

/-- A morphism of `Bun_𝒢^{levelD}` over the identity of `Bun_𝒢` preserves the section: no morphism
from the unit level structure to the non-degenerate trivialisation over `D̂_0` lies over `𝟙` of the trivial `𝔾_m`-bundle. -/
theorem forget_map_ne_id (f : gmLevelAtOrigin ⟶ gmLevelTwo) :
    (Bun.LevelAt.forget affineLine gmA1 _).map f ≠ 𝟙 trivialGmBun := by
  obtain ⟨g, hg⟩ := f
  intro h
  change g = 𝟙 _ at h
  subst h
  change gmLevelAtOrigin.triv ≫ 𝟙 _ =
    (_ ◁ (Over.pullback affineLine).map (𝟙 _)) ≫ gmLevelTwo.triv at hg
  rw [Category.comp_id, CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp] at hg
  exact unitSection_ne_twoSection (originPoint 2 two_ne_zero) hg

/-- Restriction along any `i : 1·0 ⟶ 2·0` keeps the section `2`: the image of the MODEL in
`Bun_{𝔾_m,1·0}` is not the unit level structure. -/
theorem restrict_gmLevelTwo_ne (i : (Scheme.IdealSheafData.subschemeFunctor _).obj
      (Opposite.op (originQ.ker ^ 1)) ⟶
    (Scheme.IdealSheafData.subschemeFunctor _).obj (Opposite.op (originQ.ker ^ 2))) :
    (Bun.LevelAt.restrict affineLine gmA1 i).obj gmLevelTwo ≠ gmLevelAtPoint := by
  intro h
  have h' : HEq ((Bun.LevelAt.restrict affineLine gmA1 i).obj gmLevelTwo).triv
      gmLevelAtPoint.triv := by
    rw [h]
  replace h' := eq_of_heq h'
  change (i ▷ _) ≫ lift (constTwo _) (snd _ _) = lift (toUnit _ ≫ MonObj.one) (snd _ _) at h'
  rw [comp_lift, comp_constTwo, whiskerRight_snd] at h'
  exact unitSection_ne_twoSection (originPoint 1 one_ne_zero) h'.symm

/-- `Bun_{𝔾_m,2·0} → Bun_{𝔾_m,1·0}` sends the unit section on `2·0` to the unit section on `1·0`. -/
theorem restrictSucc_gmLevelAtOrigin :
    (Bun.LevelMultiple.restrictSucc affineLine gmA1 originQ 1).obj gmLevelAtOrigin =
      gmLevelAtPoint := by
  change Bun.LevelAt.mk _ _ _ = Bun.LevelAt.mk _ _ _
  congr 1
  change (_ ▷ _) ≫ lift (toUnit _ ≫ MonObj.one) (snd _ _) = lift (toUnit _ ≫ MonObj.one) (snd _ _)
  rw [comp_lift, comp_toUnit_assoc, whiskerRight_snd]

/-- `Bun_{𝔾_m,0·0} = Bun_{𝔾_m}` for the curve `𝔸¹_ℚ` and the origin. -/
theorem levelMultiple_zero_bijective_gm :
    Function.Bijective
      (Bun.LevelAt.toBun : Bun.LevelMultiple affineLine gmA1 originQ 0 → Bun affineLine gmA1) :=
  levelMultiple_zero_bijective _ _ _

section Induced

variable {Z : Scheme.{u}} {𝒢 𝒢' : Over Z} [GrpObj 𝒢] [GrpObj 𝒢'] {Y : Over Z}

/-- Induction along the identity: every torsor is induced from itself by the identity map. -/
theorem nonempty_induced_id (Q : Scheme.Torsor 𝒢 Y) :
    Nonempty (Scheme.Torsor.Induced (𝟙 𝒢) Q) :=
  ⟨⟨Q, 𝟙 _, Category.id_comp _, by
    simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]⟩⟩

variable [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom] [Flat 𝒢'.hom]
  [LocallyOfFinitePresentation 𝒢'.hom]

attribute [local instance] BunGSanity.trivialModObj in
/-- The trivial `𝒢'`-torsor is induced from the trivial `𝒢`-torsor along any `φ`, by the
map `φ ×_Z Y : 𝒢 ×_Z Y → 𝒢' ×_Z Y`. -/
def inducedTrivial (φ : 𝒢 ⟶ 𝒢') [IsMonHom φ] (Y : Over Z) :
    Scheme.Torsor.Induced φ (BunGSanity.trivialTorsor 𝒢 Y) where
  torsor := BunGSanity.trivialTorsor 𝒢' Y
  map := φ ▷ Y
  map_proj := whiskerRight_snd _ _
  map_smul := by
    change ((α_ 𝒢 𝒢 Y).inv ≫ μ[𝒢] ▷ Y) ≫ φ ▷ Y =
      (φ ⊗ₘ φ ▷ Y) ≫ (α_ 𝒢' 𝒢' Y).inv ≫ μ[𝒢'] ▷ Y
    rw [Category.assoc, ← comp_whiskerRight, IsMonHom.mul_hom, comp_whiskerRight,
      ← tensorHom_id, ← tensorHom_id, ← tensorHom_id, ← associator_inv_naturality_assoc]

/-- Induction along any homomorphism `φ` is possible from the trivial torsor. -/
theorem nonempty_induced_trivial (φ : 𝒢 ⟶ 𝒢') [IsMonHom φ] (Y : Over Z) :
    Nonempty (Scheme.Torsor.Induced φ (BunGSanity.trivialTorsor 𝒢 Y)) :=
  ⟨inducedTrivial φ Y⟩

end Induced

/-- The trivial `𝔾_m`-torsor on `𝔸¹_ℚ`, induced from itself along `μ = 𝟙 : 𝔾_m → 𝔾_m` (degenerate:
`μ` and the map are identities). -/
def inducedGm : Scheme.Torsor.Induced (𝟙 gmA1) trivialGmTorsor :=
  ⟨trivialGmTorsor, 𝟙 _, Category.id_comp _, by
    simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]⟩

/-- MODEL: `O(μ)` for the squaring `μ : 𝔾_m → 𝔾_m, t ↦ t²` (the coweight `2` of `T = G = 𝔾_m`) and
`Q` the trivial `𝔾_m`-torsor on `𝔸¹_ℚ`: `μ_* Q` is trivial, with the map `Q → μ_* Q` equal to
`μ ×_Z 𝔸¹`, `(g, x) ↦ (g², x)`. -/
def inducedSq : Scheme.Torsor.Induced sqGm trivialGmTorsor :=
  inducedTrivial sqGm curveT

/-- Along the squaring, `(Q, 𝟙)` is not an induced torsor: the identity `Q → Q` is not
`μ`-equivariant. -/
theorem not_induced_sq_id (E : Scheme.Torsor.Induced sqGm trivialGmTorsor)
    (h : E.torsor = trivialGmTorsor) : ¬ HEq E.map (𝟙 trivialGmTorsor.tot) := by
  obtain ⟨P, m, hp, hs⟩ := E
  dsimp only at h
  subst h
  intro hm
  obtain rfl := eq_of_heq hm
  exact sq_smul_ne hs

/-- `[O(μ)]` for the squaring MODEL is the trivial bundle's point of `Bun_{𝔾_m}(𝔸¹_ℚ)` over
`T = Spec ℚ`. -/
theorem point_inducedSq : inducedSq.point = trivialGmBun :=
  rfl

/-- `𝔸² = Spec ℚ[x, y]` and a one-dimensional `K`: `ω_(K\Y)` is a line (rank one). -/
theorem finrank_quotientDualizing_plane_line :
    Module.finrank (MvPolynomial (Fin 2) ℚ)
      (KaehlerDifferential.quotientDualizing ℚ (MvPolynomial (Fin 2) ℚ) ℚ) = 1 := by
  have : Module.Free (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ] :=
    Module.Free.of_basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
  have : Module.Finite (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ] :=
    Module.Finite.of_basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
  rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, Module.finrank_baseChange,
    exteriorPower.finrank_eq, Nat.choose_self, Nat.choose_self]

/-- `𝔸²` (`Ω` of rank two) and a one-dimensional `K`: `ω_(K\Y)` sits in degree `2 - 1 = 1`. -/
theorem quotientDualizingDegree_plane_line :
    Module.finrank (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ] = 2 ∧
      KaehlerDifferential.quotientDualizingDegree ℚ (MvPolynomial (Fin 2) ℚ) ℚ = 1 := by
  refine ⟨finrank_kaehler_plane, ?_⟩
  rw [KaehlerDifferential.quotientDualizingDegree, finrank_kaehler_plane, Module.finrank_self]
  norm_num

/-- Degenerate `Y = pt` (`A = k`, `Ω_{k/k} = 0`): `ω_(K\pt)` sits in degree `-dim K`. -/
theorem quotientDualizingDegree_point (k 𝔨 : Type*) [Field k] [AddCommGroup 𝔨] [Module k 𝔨] :
    KaehlerDifferential.quotientDualizingDegree k k 𝔨 = -(Module.finrank k 𝔨 : ℤ) := by
  have := KaehlerDifferential.subsingleton_of_surjective (R := k) (S := k) fun x => ⟨x, rfl⟩
  rw [KaehlerDifferential.quotientDualizingDegree, Module.finrank_zero_of_subsingleton]
  simp only [CharP.cast_eq_zero, zero_sub]

/-- The divisor `(2)` of `Spec ℤ`, a single point. -/
def divisorTwo : Ideal.EffectiveDivisor ℤ 1 :=
  Subtype.mk (Ideal.span {2}) ⟨by
    simp only [ne_eq, Submodule.span_eq_bot, Set.mem_singleton_iff, forall_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true], by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime (by simp only [ne_eq, Submodule.span_eq_bot,
          Set.mem_singleton_iff, forall_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
        ((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two)).irreducible]
    exact Multiset.card_singleton _⟩

/-- `O((2)) = (1/2) ℤ ⊂ ℚ`: the line bundle of a point is the inverse of its ideal. -/
theorem lineBundle_divisorTwo :
    divisorTwo.lineBundle ℚ = FractionalIdeal.spanSingleton (nonZeroDivisors ℤ) (2⁻¹ : ℚ) := by
  change ((Ideal.span {(2 : ℤ)} : Ideal ℤ) : FractionalIdeal (nonZeroDivisors ℤ) ℚ)⁻¹ = _
  rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv]
  norm_num

section LineBundle

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- `O(D) ⊗ O(-D) = O`: `O(D) · I = 1`, so `O(D)` is invertible (a line bundle). -/
theorem lineBundle_mul_ideal {r : ℕ} (D : Ideal.EffectiveDivisor A r) :
    D.lineBundle K * (D.1 : FractionalIdeal (nonZeroDivisors A) K) = 1 :=
  inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.2 D.2.1)

/-- Degenerate degree `0`: the only effective divisor of degree zero is the empty one, `I = A`. -/
theorem effectiveDivisor_zero_eq_top (D : Ideal.EffectiveDivisor A 0) : D.1 = ⊤ :=
  Ideal.isUnit_iff.1 ((UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff D.2.1).1
    (Multiset.card_eq_zero.1 D.2.2))

/-- Degenerate degree `0`: `π_0` sends the empty divisor to the trivial line bundle. -/
theorem lineBundle_eq_one_of_degree_zero (D : Ideal.EffectiveDivisor A 0) :
    D.lineBundle K = 1 := by
  rw [Ideal.EffectiveDivisor.lineBundle, effectiveDivisor_zero_eq_top D,
    FractionalIdeal.coeIdeal_top, inv_one]

end LineBundle

/-- `Sym^0(Spec ℤ)` is the single point `I = ℤ`. -/
theorem effectiveDivisor_zero_int (D : Ideal.EffectiveDivisor ℤ 0) : D.1 = ⊤ :=
  effectiveDivisor_zero_eq_top D

section Rigid

variable {C D E : Type*} [Category C] [Category D] [Category E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [SymmetricCategory C] [SymmetricCategory D]
  [SymmetricCategory E]

/-- Rigidification kills automorphisms: for a faithful `u` (as `oblv_H`), there is at most one
morphism between two points of `Maps(Rep(G), H)^rigid(S)`. -/
theorem rigidifiedMaps_subsingleton_hom (u : D ⥤ E) [u.Braided] [u.Faithful] (φ : C ⥤ E)
    [φ.Braided] (a b : Functor.RigidifiedMaps u φ) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by
    have h : Functor.whiskerRight f.1 u = Functor.whiskerRight g.1 u :=
      (cancel_mono b.iso.hom).1 (f.2.2.trans g.2.2.symm)
    exact Subtype.ext (NatTrans.ext (funext fun X => u.map_injective (NatTrans.congr_app h X)))⟩

end Rigid

/-- Degenerate `G = 1`, `H = Vect` (all functors the identity of `Type`): the identity functor with
the unitor as identification. -/
def rigidifiedMapsId : Functor.RigidifiedMaps (𝟭 (Type u)) (𝟭 (Type u)) :=
  ⟨𝟭 _, Functor.rightUnitor _, inferInstance⟩

/-- Degenerate `G = 1`, `H = Vect` (all functors the identity of `Type`): between any two points
there is exactly one morphism, so (with `rigidifiedMapsId`) `Maps(Rep(1), Vect)^rigid = pt`. -/
theorem rigidifiedMaps_id_nonempty_unique_hom :
    ∀ a b : Functor.RigidifiedMaps (𝟭 (Type u)) (𝟭 (Type u)), Nonempty (Unique (a ⟶ b)) := by
  intro a b
  have := a.isMonoidal
  have := b.isMonoidal
  have hτ : NatTrans.IsMonoidal (a.iso.hom ≫ b.iso.inv) := inferInstance
  have := rigidifiedMaps_subsingleton_hom (𝟭 (Type u)) (𝟭 (Type u)) a b
  refine ⟨uniqueOfSubsingleton ⟨a.iso.hom ≫ b.iso.inv, hτ, ?_⟩⟩
  refine NatTrans.ext (funext fun X => ?_)
  change (a.iso.hom.app X ≫ b.iso.inv.app X) ≫ b.iso.hom.app X = a.iso.hom.app X
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- MODEL: `G = ℤ/4`, `H = ℤ/2` over `ℚ`, `S = pt`: the point of `Maps(Rep(G), H)^rigid(pt)` given
by the inclusion `ℤ/2 ⊂ ℤ/4`, i.e. `F = Res : Rep_ℚ(ℤ/4) → Rep_ℚ(ℤ/2)` with `oblv_H ∘ F = oblv_G`
the identity of underlying spaces (`u = oblv_{ℤ/2}`, `φ = oblv_{ℤ/4}`, `QCoh(pt) = Vect_ℚ`). -/
def rigidifiedMapsResZ4 : Functor.RigidifiedMaps
    (Action.forget (ModuleCat.{0} ℚ) (Multiplicative (ZMod 2)))
    (Action.forget (ModuleCat.{0} ℚ) (Multiplicative (ZMod 4))) :=
  ⟨Action.res _ incTwoFour, resIso, inferInstance⟩

/-- The object `0` of `[1,1]~`. -/
def sqObj : SqTilde 1 1 := ⟨0⟩

/-- The 1-morphism `0 → 1` of `[1,1]~` labelled by the source arrow `0` of the 2-cell. -/
def sqStepLow : SqTilde.Hom sqObj ⟨1⟩ := ⟨[0], rfl⟩

/-- The 1-morphism `0 → 1` of `[1,1]~` labelled by the target arrow `1` of the 2-cell. -/
def sqStepHigh : SqTilde.Hom sqObj ⟨1⟩ := ⟨[1], rfl⟩

/-- `[1,1]~` is one 2-cell between two parallel arrows: a 2-morphism from the source arrow to the
target arrow, and none back. -/
theorem sqTilde_one_one : Nonempty (sqStepLow ⟶ sqStepHigh) ∧ IsEmpty (sqStepHigh ⟶ sqStepLow) :=
  ⟨⟨homOfLE (List.Forall₂.cons (by decide) List.Forall₂.nil)⟩, ⟨fun h => by
    have h' : List.Forall₂ (· ≤ ·) [(1 : Fin 2)] [0] := leOfHom h
    cases h' with
    | cons h₁ _ => exact absurd h₁ (by decide)⟩⟩

/-- `[0,n]~ = [n]`: between two objects of `[0,n]~` there is at most one 1-morphism. -/
theorem sqTilde_zero_left_subsingleton {n : ℕ} (a b : SqTilde 0 n) :
    Subsingleton (SqTilde.Hom a b) :=
  ⟨fun f g => SqTilde.Hom.ext (List.ext_getElem
    (by have := f.length_eq; have := g.length_eq; omega)
    fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)⟩

/-- There is a 1-morphism `i → j` of `[m,n]~` exactly when `i ≤ j`. -/
theorem sqTilde_nonempty_hom_iff {m n : ℕ} (a b : SqTilde m n) :
    Nonempty (SqTilde.Hom a b) ↔ a.as ≤ b.as := by
  rw [Fin.le_iff_val_le_val]
  refine ⟨fun ⟨f⟩ => by have := f.length_eq; omega, fun h => ⟨⟨List.replicate (b.as - a.as) 0, ?_⟩⟩⟩
  rw [List.length_replicate]
  omega

/-- `[m,0]~ = *`: one object, whose only 1-morphism is the identity string. -/
theorem sqTilde_zero_right {m : ℕ} :
    Subsingleton (SqTilde m 0) ∧ ∀ a b : SqTilde m 0, Subsingleton (SqTilde.Hom a b) := by
  refine ⟨⟨fun a b => ?_⟩, fun a b => ⟨fun f g => SqTilde.Hom.ext ?_⟩⟩
  · cases a
    cases b
    congr
    exact Subsingleton.elim (α := Fin 1) _ _
  · have hf := f.length_eq
    have hg := g.length_eq
    have ha := a.as.isLt
    have hb := b.as.isLt
    rw [List.eq_nil_of_length_eq_zero (by omega : f.cells.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : g.cells.length = 0)]

end BunGModuliSanity

