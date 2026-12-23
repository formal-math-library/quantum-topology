import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAcyclic
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitTensor

/-!
# Kashiwara's unit for a presented bimodule

Let a bimodule `T` over `X` be presented near every point by commuting sections `a`, with
operators on its stalks that together with the `a` satisfy the relations of the Weyl algebra, the
`a` being locally nilpotent and their common kernel free of rank one over the right ring on the
generator, as for the transfer bimodule of a closed immersion. Then for every sheaf `M` of modules
over the right ring `M → Hom(T, T ⊗ M)` is an isomorphism and `Hom(T, -)` has no higher derived
functors at `T ⊗ M`.

## Main results

* `RelativeBimodule.sheafTensorStalkEquiv`: the stalk of `T ⊗ M`, with the left action.
* `SheafRightQuotient.IsKashiwaraAt`: the local hypothesis; it makes the higher Tor with `T`
  vanish (`SheafRightQuotient.IsKashiwaraAt.isTorAcyclicAt`).
* `SheafRightQuotient.isIso_sheafTensorAdjunction_unit`,
  `SheafRightQuotient.quasiIso_sheafHom_tensor`: Kashiwara's unit.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (ringStalk ringGerm stalkObj moduleGerm moduleStalk)
open SixOperations.SheafRightQuotient SixOperations.RightQuotient

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}
  (T : RelativeBimodule (𝟙 X) R.obj R'.obj) {x : X} (hx : x ∈ U)

/-- A section near `x` acting from the left on the stalk of the bimodule. -/
def leftSMulHom (r : R.obj.obj (op U)) : T.RightStalk x →+ T.RightStalk x :=
  DistribSMul.toAddMonoidHom ↑(TopCat.Presheaf.stalk T.carrier.presheaf x)
    ((TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx).hom r)

theorem leftSMulHom_germ (r : R.obj.obj (op U)) {W : Opens X} (hW : W ≤ U) (hxW : x ∈ W)
    (t : T.carrier.obj (op W)) :
    T.leftSMulHom hx r (T.rightGerm W x hxW t) =
      T.rightGerm W x hxW (resRing R hW r • t) := by
  refine Eq.trans ?_ (PresheafOfModules.germ_ringCat_smul T.carrier x W hxW _ t).symm
  refine congrArg (fun (s : TopCat.Presheaf.stalk (C := RingCat.{u}) R.obj x) => s •
    (show ↑(TopCat.Presheaf.stalk T.carrier.presheaf x) from T.rightGerm W x hxW t)) ?_
  exact (TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) R.obj (homOfLE hW) x hxW r).symm

theorem leftSMulHom_op_smul (r : R.obj.obj (op U))
    (c : (ringStalk R'.obj ((𝟙 X : X ⟶ X) x))ᵐᵒᵖ) (t : T.RightStalk x) :
    T.leftSMulHom hx r (c • t) = c • T.leftSMulHom hx r t := by
  obtain ⟨c, rfl⟩ := MulOpposite.op_surjective c
  obtain ⟨V, hV, c, rfl⟩ := DerivedTensor.exists_ringGerm_eq c
  obtain ⟨W₀, hW₀, t, rfl⟩ := T.exists_rightGerm_eq t
  let W : Opens X := W₀ ⊓ (U ⊓ (Opens.map (𝟙 X)).obj V)
  have hW : W ≤ U := inf_le_right.trans inf_le_left
  have hWV : W ≤ (Opens.map (𝟙 X)).obj V := inf_le_right.trans inf_le_right
  have hxW : x ∈ W := ⟨hW₀, hx, hV⟩
  rw [← T.rightGerm_res (homOfLE (inf_le_left : W ≤ W₀)) hxW t,
    T.op_ringGerm_smul hV c hWV hxW, T.leftSMulHom_germ hx r hW hxW,
    T.leftSMulHom_germ hx r hW hxW, T.op_ringGerm_smul hV c hWV hxW, ← LinearMap.map_smul]

/-- The sections near `x` acting from the left on the stalk of the bimodule. -/
def leftSMul : R.obj.obj (op U) →+*
    Module.End (ringStalk R'.obj ((𝟙 X : X ⟶ X) x))ᵐᵒᵖ (T.RightStalk x) where
  toFun r :=
    { toFun := T.leftSMulHom hx r
      map_add' := map_add _
      map_smul' := T.leftSMulHom_op_smul hx r }
  map_one' := LinearMap.ext fun t => by
    let t' : ↑(TopCat.Presheaf.stalk T.carrier.presheaf x) := t
    change (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx).hom 1 • t' = t'
    rw [map_one, one_smul]
  map_mul' r r' := LinearMap.ext fun t => by
    let t' : ↑(TopCat.Presheaf.stalk T.carrier.presheaf x) := t
    let g := (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx).hom
    change g (r * r') • t' = g r • g r' • t'
    rw [map_mul, mul_smul]
  map_zero' := LinearMap.ext fun t => by
    let t' : ↑(TopCat.Presheaf.stalk T.carrier.presheaf x) := t
    change (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx).hom 0 • t' = 0
    rw [map_zero, zero_smul]
  map_add' r r' := LinearMap.ext fun t => by
    let t' : ↑(TopCat.Presheaf.stalk T.carrier.presheaf x) := t
    let g := (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx).hom
    change g (r + r') • t' = g r • t' + g r' • t'
    rw [map_add, add_smul]

variable (M : PresheafOfModules.{u} R'.obj)

/-- The germ at `x` of the image of a section of `T ⊗ M` in its associated sheaf. -/
def sheafTensorGerm (W : Opens X) (hxW : x ∈ W) :
    T.TensorObj M W →+ (SheafOfModules.stalkAb R x).obj (T.sheafTensor.obj M) :=
  AddMonoidHom.mk' (fun z => SheafOfModules.stalkGerm (T.sheafTensor.obj M) W x hxW
      (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        (T.tensor.obj M)).app (op W) z))
    fun z z' => (congrArg _ (map_add _ z z')).trans (map_add _ _ _)

variable (x) in
/-- The stalk of the sheaf `T ⊗ M`. -/
def sheafTensorStalkEquiv : (SheafOfModules.stalkAb R x).obj (T.sheafTensor.obj M) ≃+
    T.StalkTensorObj x (stalkObj M ((𝟙 X : X ⟶ X) x)) :=
  ((T.sheafTensorStalkIso x).app M).addCommGroupIsoToAddEquiv

theorem sheafTensorStalkEquiv_germ {W : Opens X} (hxW : x ∈ W) (z : T.TensorObj M W) :
    T.sheafTensorStalkEquiv x M (T.sheafTensorGerm M W hxW z) = T.sectionToStalk M W hxW z := by
  let φ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (T.tensor.obj M).presheaf)
  have : IsIso φ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} _
  have hφ : φ (T.tensorGerm M W x hxW z) = T.sheafTensorGerm M W hxW z :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply (F := (T.tensor.obj M).presheaf) W x hxW
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (T.tensor.obj M).presheaf) z
  change T.toStalkTensor x M (inv φ (T.sheafTensorGerm M W hxW z)) = _
  rw [← hφ]
  exact (congrArg (T.toStalkTensor x M) (ConcreteCategory.congr_hom (IsIso.hom_inv_id φ)
    (T.tensorGerm M W x hxW z))).trans
      (DerivedTensor.stalkDesc_germ (P := (T.tensor.obj M).presheaf) (T.sectionToStalk M) _ W hxW z)

include hx in
theorem exists_sheafTensorGerm_eq (t : (SheafOfModules.stalkAb R x).obj (T.sheafTensor.obj M)) :
    ∃ (W : Opens X) (_ : W ≤ U) (hxW : x ∈ W) (z : T.TensorObj M W),
      T.sheafTensorGerm M W hxW z = t := by
  obtain ⟨W, hxW, z, hz⟩ := TopCat.Presheaf.exists_germ_eq (T.tensor.obj M).presheaf
    ((T.stalkTensorEquiv x M).symm (T.sheafTensorStalkEquiv x M t))
  refine ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩, T.restrict (homOfLE inf_le_left) z,
    (T.sheafTensorStalkEquiv x M).injective ?_⟩
  refine (T.sheafTensorStalkEquiv_germ M _ _).trans ?_
  have h := congrArg (T.stalkTensorEquiv x M)
    ((T.tensorGerm_res M (homOfLE (inf_le_left : W ⊓ U ≤ W)) ⟨hxW, hx⟩ z).trans hz)
  rw [AddEquiv.apply_symm_apply] at h
  exact (DerivedTensor.stalkDesc_germ (P := (T.tensor.obj M).presheaf) (T.sectionToStalk M) _
    (W ⊓ U) ⟨hxW, hx⟩ _).symm.trans h

/-- Left multiplication on the stalk of `T ⊗ M` is that of the stalk of `T`. -/
theorem sheafTensorStalkEquiv_stalkSMul {d : ℕ} (a : Fin d → R.obj.obj (op U)) (l : Fin d)
    (t : (SheafOfModules.stalkAb R x).obj (T.sheafTensor.obj M)) :
    T.sheafTensorStalkEquiv x M (stalkSMul R a hx (T.sheafTensor.obj M) l t) =
      BalancedTensorProduct.mapLeft _ (T.leftSMul hx (a l)) (T.sheafTensorStalkEquiv x M t) := by
  obtain ⟨W, hW, hxW, z, rfl⟩ := T.exists_sheafTensorGerm_eq hx M t
  let r : R.obj.obj (op W) := resElts R a hW l
  let u := ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app (T.tensor.obj M)).app
    (op W)
  have h : stalkSMul R a hx (T.sheafTensor.obj M) l (T.sheafTensorGerm M W hxW z) =
      T.sheafTensorGerm M W hxW (r • z) :=
    (stalkSMul_germ R a hx (T.sheafTensor.obj M) l hW hxW (u z)).trans
      (congrArg (SheafOfModules.stalkGerm (T.sheafTensor.obj M) W x hxW) (u.hom.map_smul r z).symm)
  rw [h, sheafTensorStalkEquiv_germ, sheafTensorStalkEquiv_germ]
  refine DFunLike.congr_fun (T.tensor_ext
    (φ := (T.sectionToStalk M W hxW).comp (DistribSMul.toAddMonoidHom (T.TensorObj M W) r))
    (ψ := (BalancedTensorProduct.mapLeft _ (T.leftSMul hx (a l))).comp
      (T.sectionToStalk M W hxW)) fun V s m => ?_) z
  change T.sectionToStalk M W hxW (r • T.tmul V s m) =
    BalancedTensorProduct.mapLeft _ (T.leftSMul hx (a l)) (T.sectionToStalk M W hxW (T.tmul V s m))
  rw [T.smul_tmul, sectionToStalk_tmul, sectionToStalk_tmul]
  exact congrArg (fun q => T.stalkTmul (x := x) (N := stalkObj M ((𝟙 X : X ⟶ X) x)) q
    (moduleGerm M V.1 ((𝟙 X : X ⟶ X) x) (V.2 hxW) m))
    (T.leftSMulHom_germ hx (a l) hW hxW s).symm

/-- The unit, read at the generator on stalks, is `m ↦ e ⊗ m`. -/
theorem sheafTensorStalkEquiv_homEvalGerm_unit (e : T.carrier.obj (op U))
    (M : SheafOfModules.{u} R') (t : (SheafOfModules.stalkAb R' x).obj M) :
    T.sheafTensorStalkEquiv x M.val (homEvalGerm T e hx (T.sheafTensor.obj M.val)
        ((SheafOfModules.stalkAb R' x).map (T.sheafTensorAdjunction.unit.app M) t)) =
      T.stalkTmul (N := stalkObj M.val ((𝟙 X : X ⟶ X) x)) (T.rightGerm U x hx e) t := by
  obtain ⟨W, hxW, m, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
  let V : Nhds (𝟙 X) (W ⊓ U) := ⟨W, (inf_le_left : W ⊓ U ≤ W)⟩
  have h : homEvalGerm T e hx (T.sheafTensor.obj M.val)
      ((SheafOfModules.stalkAb R' x).map (T.sheafTensorAdjunction.unit.app M)
        (SheafOfModules.stalkGerm M W x hxW m)) =
      T.sheafTensorGerm M.val (W ⊓ U) ⟨hxW, hx⟩
        (T.tmul V (T.res (homOfLE inf_le_right) e) m) := by
    refine (congrArg (homEvalGerm T e hx (T.sheafTensor.obj M.val))
      (SheafOfModules.stalkAb_map_stalkGerm
        (T.sheafTensorAdjunction.unit.app M) W x hxW m)).trans ?_
    exact homEvalGerm_germ hx (T.sheafTensor.obj M.val) hxW _
  refine (congrArg (T.sheafTensorStalkEquiv x M.val) h).trans ?_
  refine (T.sheafTensorStalkEquiv_germ M.val _ _).trans ?_
  refine (T.sectionToStalk_tmul M.val (W ⊓ U) ⟨hxW, hx⟩ V _ m).trans ?_
  exact congrArg (fun q => T.stalkTmul (x := x) (N := stalkObj M.val ((𝟙 X : X ⟶ X) x)) q
    (moduleGerm M.val W ((𝟙 X : X ⟶ X) x) hxW m))
    (T.rightGerm_res (homOfLE (inf_le_right : W ⊓ U ≤ U)) ⟨hxW, hx⟩ e)

end ClassicalLanglands.RelativeBimodule

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

/-- An isomorphism `M ≅ F N`, followed by the image under `F` of a resolution of `N` that `F`
keeps. The hypothesis may use any proof that integers can be cancelled. -/
private theorem quasiIso_single_map_comp {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
    [CategoryWithHomology D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {M : D} {N : C}
    (f : M ⟶ F.obj N) (hf : IsIso f) {I : CochainComplex C ℤ}
    (ε : (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj N ⟶ I)
    (hε : ∃ _ : IsRightCancelAdd ℤ, QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (X := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj N) (Y := I) ε)) :
    QuasiIso ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map f ≫
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app N ≫
        (F.mapHomologicalComplex _).map ε) :=
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε) := hε.2
  inferInstance

open DerivedTensor (ringStalk stalkObj)

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}
  {d : ℕ} (T : RelativeBimodule (𝟙 X) R.obj R'.obj) (e : T.carrier.obj (op U))
  (a : Fin d → R.obj.obj (op U)) {x : X} (hx : x ∈ U)

/-- Rational Weyl operators on the stalk of `T` at `x`, commuting with the right action, whose
coordinates are the sections `a`, locally nilpotent with common kernel free of rank one on the
germ of `e`. -/
structure IsKashiwaraAt [Module ℚ (T.RightStalk x)] (W : WeylAction ℚ d (T.RightStalk x)) :
    Prop where
  /-- The coordinates are the sections. -/
  X_eq : ∀ l t, W.X l t = T.leftSMul hx (a l) t
  /-- The derivations commute with the right action. -/
  D_smul : ∀ l (c : (ringStalk R'.obj ((𝟙 X : X ⟶ X) x))ᵐᵒᵖ) t, W.D l (c • t) = c • W.D l t
  /-- The coordinates are locally nilpotent. -/
  torsion : W.IsTorsionX
  /-- The coordinates kill the generator. -/
  killed : ∀ l, W.X l (T.rightGerm U x hx e) = 0
  /-- The generator spans the common kernel. -/
  spans : ∀ t, (∀ l, W.X l t = 0) → ∃ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
    MulOpposite.op c • T.rightGerm U x hx e = t
  /-- The generator is free. -/
  free : ∀ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
    MulOpposite.op c • T.rightGerm U x hx e = 0 → c = 0

namespace IsKashiwaraAt

variable {T e a hx} [Module ℚ (T.RightStalk x)] {W : WeylAction ℚ d (T.RightStalk x)}
  (hW : IsKashiwaraAt T e a hx W)
include hW

theorem X_smul (l : Fin d) (c : (ringStalk R'.obj ((𝟙 X : X ⟶ X) x))ᵐᵒᵖ) (t : T.RightStalk x) :
    W.X l (c • t) = c • W.X l t := by
  rw [hW.X_eq, hW.X_eq, map_smul]

theorem sheafTensorStalkEquiv_stalkSMul (M : PresheafOfModules.{u} R'.obj) (l : Fin d)
    (t : (SheafOfModules.stalkAb R x).obj (T.sheafTensor.obj M)) :
    T.sheafTensorStalkEquiv x M (stalkSMul R a hx (T.sheafTensor.obj M) l t) =
      (W.rTensor (stalkObj M ((𝟙 X : X ⟶ X) x)) hW.X_smul hW.D_smul).X l
        (T.sheafTensorStalkEquiv x M t) :=
  (T.sheafTensorStalkEquiv_stalkSMul hx M a l t).trans
    (DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
      (φ := BalancedTensorProduct.mapLeft _ (T.leftSMul hx (a l)))
      (ψ := ((W.rTensor (stalkObj M ((𝟙 X : X ⟶ X) x)) hW.X_smul hW.D_smul).X l).toAddMonoidHom)
      fun p n => congrArg (fun q => BalancedTensorProduct.tmul _ q n) (hW.X_eq l p).symm) _)

theorem stalkSMul_eq_zero_iff (M : PresheafOfModules.{u} R'.obj) (l : Fin d)
    (t : (SheafOfModules.stalkAb R x).obj (T.sheafTensor.obj M)) :
    stalkSMul R a hx (T.sheafTensor.obj M) l t = 0 ↔
      (W.rTensor (stalkObj M ((𝟙 X : X ⟶ X) x)) hW.X_smul hW.D_smul).X l
        (T.sheafTensorStalkEquiv x M t) = 0 := by
  rw [← hW.sheafTensorStalkEquiv_stalkSMul, AddEquiv.map_eq_zero_iff]

/-- On a tensor product with `T` the sections are surjective on common kernels. -/
theorem isStalkCoregular (M : PresheafOfModules.{u} R'.obj) :
    IsStalkCoregular R a hx (T.sheafTensor.obj M) := fun i t ht => by
  obtain ⟨y, hy, hyt⟩ := W.exists_rTensor_X_eq _ hW.X_smul hW.D_smul hW.torsion
    {l : Fin d | l < i} (lt_irrefl (a := i)) (z := T.sheafTensorStalkEquiv x M t)
    fun l hl => (hW.stalkSMul_eq_zero_iff M l t).1 ((mem_killedStalk R a hx _).1 ht l hl)
  obtain ⟨y, rfl⟩ := (T.sheafTensorStalkEquiv x M).surjective y
  exact ⟨y, (mem_killedStalk R a hx _).2 fun l hl => (hW.stalkSMul_eq_zero_iff M l y).2 (hy l hl),
    (T.sheafTensorStalkEquiv x M).injective ((hW.sheafTensorStalkEquiv_stalkSMul M i y).trans hyt)⟩

/-- **Kashiwara's unit on stalks.** -/
theorem bijective_unit_stalk (hT : IsPresentedBy T e a) (M : SheafOfModules.{u} R') :
    Function.Bijective
      ((SheafOfModules.stalkAb R' x).map (T.sheafTensorAdjunction.unit.app M)) := by
  refine ⟨fun t t' h => ?_, fun s => ?_⟩
  · refine W.injective_tmul (stalkObj M.val ((𝟙 X : X ⟶ X) x)) hW.X_smul hW.D_smul hW.torsion
      hW.killed hW.spans hW.free ?_
    exact (T.sheafTensorStalkEquiv_homEvalGerm_unit hx e M t).symm.trans ((congrArg
      (fun z => T.sheafTensorStalkEquiv x M.val (homEvalGerm T e hx _ z)) h).trans
        (T.sheafTensorStalkEquiv_homEvalGerm_unit hx e M t'))
  · obtain ⟨n, hn⟩ := W.exists_tmul_eq (stalkObj M.val ((𝟙 X : X ⟶ X) x)) hW.X_smul hW.D_smul
      hW.torsion hW.killed hW.spans
      (T.sheafTensorStalkEquiv x M.val (homEvalGerm T e hx _ s))
      fun l => (hW.stalkSMul_eq_zero_iff M.val l _).1
        ((mem_killedStalk R a hx _).1 (hT.homEvalGerm_mem hx _ s) l l.2)
    exact ⟨n, hT.injective_homEvalGerm hx _ ((T.sheafTensorStalkEquiv x M.val).injective
      ((T.sheafTensorStalkEquiv_homEvalGerm_unit hx e M n).trans hn))⟩

/-- No module has higher Tor with the stalk of `T`. -/
theorem isTorAcyclicAt (N : ModuleCat.{u} (ringStalk R'.obj ((𝟙 X : X ⟶ X) x))) :
    T.IsTorAcyclicAt x N :=
  T.isTorAcyclicAt_of_injective (fun {N _} g hg => W.injective_mapRight N hW.X_smul hW.D_smul
    hW.torsion hW.killed hW.spans hW.free g.hom.toAddMonoidHom hg ((T.stalkTensor x).map g).hom
      fun _ _ => rfl) N

end IsKashiwaraAt

variable {T}
  (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧
      IsLocallyRightRegular R a ∧ ∃ (_ : Module ℚ (T.RightStalk x))
        (W : WeylAction ℚ d (T.RightStalk x)), IsKashiwaraAt T e a hx W)
include h

/-- **Kashiwara's unit**: `M ⟶ Hom(T, T ⊗ M)` is an isomorphism. -/
theorem isIso_sheafTensorAdjunction_unit (M : SheafOfModules.{u} R') :
    IsIso (T.sheafTensorAdjunction.unit.app M) :=
  SheafOfModules.isIso_of_stalkAb _ fun x => by
    obtain ⟨U, hx, e, a, hT, -, -, _, W, hW⟩ := h x
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hW.bijective_unit_stalk hT M

variable {I : CochainComplex (SheafOfModules.{u} R) ℤ} (hI : ∀ q, Injective (I.X q))
include hI

/-- **Kashiwara's derived unit**: `Hom(T, -)` turns an injective resolution of `T ⊗ M` into a
resolution of `M`. -/
theorem quasiIso_sheafHom_tensor (M : SheafOfModules.{u} R')
    (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj
      (T.sheafTensor.obj M.val) ⟶ I) [QuasiIso ε] :
    QuasiIso ((HomologicalComplex.single (SheafOfModules.{u} R') (ComplexShape.up ℤ) 0).map
        (T.sheafTensorAdjunction.unit.app M) ≫
      (HomologicalComplex.singleMapHomologicalComplex T.sheafHom (ComplexShape.up ℤ) 0).inv.app
        (T.sheafTensor.obj M.val) ≫ (T.sheafHom.mapHomologicalComplex _).map ε) := by
  have := quasiIso_sheafHom_map I hI ε fun x => by
    obtain ⟨U, hx, e, a, hT, hc, hreg, _, W, hW⟩ := h x
    exact ⟨U, hx, e, a, hT, hc, hreg, hW.isStalkCoregular M.val⟩
  exact quasiIso_single_map_comp (N := T.sheafTensor.obj M.val) T.sheafHom
    (T.sheafTensorAdjunction.unit.app M) (isIso_sheafTensorAdjunction_unit h M) ε ⟨_, this⟩

/-- Exactness off degree `0`. -/
theorem exactAt_sheafHom_tensor (M : SheafOfModules.{u} R')
    (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj
      (T.sheafTensor.obj M.val) ⟶ I) [QuasiIso ε] {q : ℤ} (hq : q ≠ 0) :
    ((T.sheafHom.mapHomologicalComplex _).obj I).ExactAt q :=
  exactAt_sheafHom_of_coregular I hI ε (fun x => by
    obtain ⟨U, hx, e, a, hT, hc, hreg, _, W, hW⟩ := h x
    exact ⟨U, hx, e, a, hT, hc, hreg, hW.isStalkCoregular M.val⟩) hq

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
