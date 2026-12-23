import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalk
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields

/-!
# The tensor product with the transfer bimodule receives a map of D-modules

For a morphism `f : X ⟶ Y` and a D-module `M` on `Y` the sections `1 ⊗ m` of the sheaf
`D_{X→Y} ⊗ f⁻¹M` make it the target of a map of D-modules over `f` out of `M`: functions act
through their pullbacks and vector fields by the chain rule.

## Main results

* `ClassicalLanglands.transferLeftAction_pullbackOperator_eq_sum`: the chain rule in the bimodule.
* `ClassicalLanglands.transferUnitOn`: `m ↦ 1 ⊗ m` on an open lying over an open.
* `ClassicalLanglands.transferUnit`: the map of D-modules over `f`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

section Section

variable (M : SheafOfModules.{u} (differentialOperatorSheaf Y))

/-- The sheaf `D_{X→Y} ⊗ f⁻¹M`, the inverse image in degree zero. -/
abbrev transferPullback : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (transferBimodule f).sheafTensorOnSheaves.obj M

/-- A section of the tensor presheaf as a section of the sheaf `D_{X→Y} ⊗ f⁻¹M`. -/
def transferPullbackSection (W : X.left.Opens) :
    (transferBimodule f).TensorObj M.val W →+ DSections (transferPullback f M) W :=
  AddMonoidHom.mk' (fun z => ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (differentialOperatorSheaf X).obj)).unit.app
        ((transferBimodule f).tensor.obj M.val)).app (op W) z)
    fun _ _ => map_add _ _ _

theorem transferPullbackSection_smul {W : X.left.Opens} (P : differentialOperatorsOn X W)
    (z : (transferBimodule f).TensorObj M.val W) :
    transferPullbackSection f M W
        (HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj (op W)) P z) =
      operatorSMul (transferPullback f M) P (transferPullbackSection f M W z) :=
  (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (differentialOperatorSheaf X).obj)).unit.app
        ((transferBimodule f).tensor.obj M.val)).app (op W)).hom.map_smul P z

theorem restrict_transferPullbackSection {W W' : X.left.Opens} (h : W' ≤ W)
    (z : (transferBimodule f).TensorObj M.val W) :
    restrictDSection (transferPullback f M) h (transferPullbackSection f M W z) =
      transferPullbackSection f M W' ((transferBimodule f).restrict (homOfLE h) z) :=
  (PresheafOfModules.naturality_apply ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (differentialOperatorSheaf X).obj)).unit.app
        ((transferBimodule f).tensor.obj M.val)) (homOfLE h).op z).symm

/-- The sections `t ⊗ m` on an open lying over an open of `m`. -/
def transferTensorSection {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) :
    (functionSetting f).operators W →+ DSections M V →+ DSections (transferPullback f M) W :=
  AddMonoidHom.mk' (fun t => (transferPullbackSection f M W).comp (AddMonoidHom.mk'
      (fun m => (transferBimodule f).tmul (M := M.val) ⟨V, h⟩ t m)
      fun m m' => (transferBimodule f).tmul_add (M := M.val) ⟨V, h⟩ t m m'))
    fun t t' => AddMonoidHom.ext fun m =>
      (congrArg (transferPullbackSection f M W)
        ((transferBimodule f).add_tmul (M := M.val) ⟨V, h⟩ t t' m)).trans (map_add _ _ _)

/-- The section `1 ⊗ m` on an open lying over an open of `m`. -/
def transferUnitOn {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) :
    DSections M V →+ DSections (transferPullback f M) W :=
  transferTensorSection f M h (pullbackOperator f W)

theorem restrict_transferUnitOn {W W' : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (hW : W' ≤ W) (m : DSections M V) :
    restrictDSection (transferPullback f M) hW (transferUnitOn f M h m) =
      transferUnitOn f M (hW.trans h) m := by
  refine (restrict_transferPullbackSection f M hW _).trans ?_
  refine congrArg (transferPullbackSection f M W')
    (((transferBimodule f).restrict_tmul (M := M.val) (homOfLE hW) ⟨V, h⟩
      (pullbackOperator f W) m).trans ?_)
  exact congrArg (fun t => (transferBimodule f).tmul (M := M.val) ⟨V, hW.trans h⟩ t m)
    (OperatorSetting.operators_ext fun _ _ => rfl)

theorem transferUnitOn_restrict {W : X.left.Opens} {V V' : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V') (hV : V' ≤ V) (m : DSections M V) :
    transferUnitOn f M h (restrictDSection M hV m) =
      transferUnitOn f M (h.trans ((Opens.map f.left.base).map (homOfLE hV)).le) m :=
  congrArg (transferPullbackSection f M W) ((transferBimodule f).tmul_map (M := M.val)
    ⟨V, h.trans ((Opens.map f.left.base).map (homOfLE hV)).le⟩ (V' := ⟨V', h⟩) (homOfLE hV)
    (pullbackOperator f W) m)

/-- An operator of `Y` moves to the bimodule. -/
theorem transferUnitOn_operatorSMul {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) (P : differentialOperatorsOn Y V) (m : DSections M V) :
    transferUnitOn f M h (operatorSMul M P m) =
      transferTensorSection f M h (transferPrecompose f h P (pullbackOperator f W)) m :=
  congrArg (transferPullbackSection f M W) ((transferBimodule f).act_tmul (M := M.val)
    ⟨V, h⟩ P (pullbackOperator f W) m).symm

/-- An operator of `X` acts on an elementary section through the bimodule. -/
theorem operatorSMul_transferTensorSection {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) (Q : differentialOperatorsOn X W)
    (t : (functionSetting f).operators W) (m : DSections M V) :
    operatorSMul (transferPullback f M) Q (transferTensorSection f M h t m) =
      transferTensorSection f M h (transferLeftAction f W Q t) m :=
  (transferPullbackSection_smul f M Q _).symm.trans
    (congrArg (transferPullbackSection f M W) ((transferBimodule f).smul_tmul (M := M.val)
      ⟨V, h⟩ Q t m))

/-- Functions act through their pullbacks. -/
theorem transferUnitOn_functionSMul {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) (a : Γ(Y.left, V)) (m : DSections M V) :
    transferUnitOn f M h (functionSMul M a m) =
      functionSMul (transferPullback f M) (pullbackSections f h a) (transferUnitOn f M h m) := by
  refine (transferUnitOn_operatorSMul f M h (mulOn Y V a) m).trans ?_
  rw [transferPrecompose_mulOn_pullbackOperator]
  exact (operatorSMul_transferTensorSection f M h _ _ m).symm

end Section

section ChainRule

variable [CharZero k] {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
  {v : differentialOperatorsOn X W} (hv : IsVectorField v)

include hv in
omit [CharZero k] in
/-- The chain rule for functions. -/
theorem vectorField_pullbackSections (a : Γ(Y.left, V)) :
    v.1 ⟨W, le_rfl⟩ (pullbackSections f h a) =
      ∑ l, v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)) *
        pullbackSections f h (c.deriv l a) := by
  classical
  let := pullAlgebra f h
  have := pullAlgebra_isScalarTower f h
  let d : Derivation k Γ(Y.left, V) Γ(X.left, W) :=
    (Derivation.mk' (v.1 ⟨W, le_rfl⟩) fun a b => hv ⟨W, le_rfl⟩ a b).compAlgebraMap _
  let s : Γ(X.left, W) → Fin n → Derivation k Γ(Y.left, V) Γ(X.left, W) := fun b l =>
    (LinearMap.toSpanSingleton Γ(Y.left, V) Γ(X.left, W) b).compDer (c.deriv l)
  have hd : d = ∑ l, s (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l))) l := by
    refine c.derivation_ext fun j => ?_
    rw [← Derivation.coeFnAddMonoidHom_apply (∑ l, _), map_sum, Finset.sum_apply]
    simp [d, s, Derivation.coeFnAddMonoidHom, RingHom.algebraMap_toAlgebra]
  refine (DFunLike.congr_fun hd a).trans ?_
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

include hv in
/-- **The chain rule in the transfer bimodule.** -/
theorem transferLeftAction_pullbackOperator_eq_sum :
    transferLeftAction f W v (pullbackOperator f W) =
      ∑ l, transferLeftAction f W
        (mulOn X W (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l))))
        (transferPrecompose f h ((differentialFrameOn Y hV c).op l) (pullbackOperator f W)) := by
  refine functionSetting_ext_affine f hV h (LinearMap.ext fun a => ?_)
  refine Eq.trans ?_ (DFunLike.congr_fun (map_sum
    (AddMonoidHom.mk' (fun φ : (functionSetting f).operators W => φ.1 ⟨(V, W), le_rfl, h⟩)
      fun _ _ => rfl) _ _) a).symm
  rw [LinearMap.sum_apply]
  refine (vectorField_pullbackSections f c h hv a).trans (Finset.sum_congr rfl fun l _ => ?_)
  let P := (differentialFrameOn Y hV c).op l
  show _ = restrictSections X le_rfl (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l))) *
    pullbackSections f _ (P.1 ⟨V ⊓ V, inf_le_right⟩ (restrictSections Y inf_le_left a))
  rw [restrictSections_self]
  refine congrArg
    (fun t : Γ(X.left, W) => v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)) * t) ?_
  refine Eq.trans ?_ (congrArg (pullbackSections f _)
    (P.2.1 ⟨V, le_rfl⟩ ⟨V ⊓ V, inf_le_right⟩ inf_le_left a))
  refine (congrArg (pullbackSections f h) (differentialFrameOn_op_apply Y hV c l a).symm).trans ?_
  exact pullbackSections_restrict f _ (inf_le_left : V ⊓ V ≤ V) _

include hv in
/-- A vector field on an elementary section, by the chain rule. -/
theorem operatorSMul_transferUnitOn (M : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (m : DSections M V) :
    operatorSMul (transferPullback f M) v (transferUnitOn f M h m) =
      ∑ l, functionSMul (transferPullback f M)
        (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)))
        (transferUnitOn f M h (operatorSMul M ((differentialFrameOn Y hV c).op l) m)) := by
  refine (operatorSMul_transferTensorSection f M h v _ m).trans ?_
  rw [transferLeftAction_pullbackOperator_eq_sum f hV c h hv, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (operatorSMul_transferTensorSection f M h _ _ m).symm.trans ?_
  exact congrArg (operatorSMul (transferPullback f M) _)
    (transferUnitOn_operatorSMul f M h _ m).symm

end ChainRule

section Functions

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

private theorem functionSMul_functionSMul (a b : Γ(X.left, W)) (m : DSections M W) :
    functionSMul M a (functionSMul M b m) = functionSMul M (a * b) m :=
  (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op W)) _ _ _).symm.trans
    (congrArg (operatorSMul M · m)
      (map_mul ((structureToDifferentialOperatorSheaf X).hom.app (op W)).hom a b).symm)

private theorem sum_functionSMul {ι : Type*} (s : Finset ι) (a : ι → Γ(X.left, W))
    (m : DSections M W) : ∑ i ∈ s, functionSMul M (a i) m = functionSMul M (∑ i ∈ s, a i) m :=
  (Finset.sum_smul (R := (differentialOperatorSheaf X).obj.obj (op W))).symm.trans
    (congrArg (operatorSMul M · m)
      (map_sum ((structureToDifferentialOperatorSheaf X).hom.app (op W)).hom a s).symm)

end Functions

variable [CharZero k] [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf Y))

omit [CharZero k] in
/-- Points have charts inside any of their neighbourhoods. -/
theorem exists_coordinateSystem_le {V : Y.left.Opens} {y : Y.left} (hy : y ∈ V) :
    ∃ (U : Y.left.Opens), y ∈ U ∧ U ≤ V ∧ IsAffineOpen U ∧
      ∃ n : ℕ, Nonempty (CoordinateSystem k Γ(Y.left, U) (Fin n)) := by
  obtain ⟨U, hyU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem Y y
  obtain ⟨g, hgV, hyg⟩ := hU.exists_basicOpen_le ⟨y, hy⟩ hyU
  exact ⟨_, hyg, hgV, hU.basicOpen g, n, ⟨basicOpenCoordinates Y hU g c⟩⟩

/-- **The sections `1 ⊗ m` form a map of D-modules over `f` into `D_{X→Y} ⊗ f⁻¹M`.** -/
def transferUnit : DModuleMap f M (transferPullback f M) where
  app _ := transferUnitOn f M le_rfl
  app_restrict {V V'} h m :=
    (transferUnitOn_restrict f M le_rfl h m).trans (restrict_transferUnitOn f M _ _ m).symm
  app_smul V a m := by
    refine (transferUnitOn_functionSMul f M le_rfl a m).trans ?_
    rw [show pullbackSections f (le_refl (f.left ⁻¹ᵁ V)) a = (f.left.app V).hom a by
      rw [Scheme.Hom.app_eq_appLE]; rfl]
  app_derivative V m r a p hrep U' (hU' : U' ≤ f.left ⁻¹ᵁ V) v hv := by
    refine dSections_ext_nhds fun x hx => ?_
    obtain ⟨U, hxU, hUV, hU, n, ⟨c⟩⟩ := exists_coordinateSystem_le (show f.left x ∈ V from hU' hx)
    let W : X.left.Opens := U' ⊓ f.left ⁻¹ᵁ U
    have hW : W ≤ U' := inf_le_left
    have h : W ≤ f.left ⁻¹ᵁ U := inf_le_right
    have hw : IsVectorField (restrictOperators X hW v) := fun T => hv ⟨T.1, T.2.trans hW⟩
    refine ⟨W, hW, ⟨hx, hxU⟩, ?_⟩
    have hres : ∀ q : DSections M V, restrictDSection (transferPullback f M) hW
        (restrictDSection (transferPullback f M) hU' (transferUnitOn f M le_rfl q)) =
        transferUnitOn f M h (restrictDSection M hUV q) := fun q =>
      ((restrictDSection_restrictDSection _ _ _).trans
        (restrict_transferUnitOn f M le_rfl _ q)).trans (transferUnitOn_restrict f M h hUV q).symm
    have hval : ∀ i, restrictSections X hW (v.1 ⟨U', le_rfl⟩
        (restrictSections X hU' ((f.left.app V).hom (a i)))) =
        ∑ l, (restrictOperators X hW v).1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)) *
          pullbackSections f h (c.deriv l (restrictSections Y hUV (a i))) := fun i => by
      rw [← vectorField_pullbackSections f c h hw]
      refine (v.2.1 ⟨U', le_rfl⟩ ⟨W, hW⟩ hW _).trans (congrArg (v.1 ⟨W, hW⟩) ?_)
      rw [show (f.left.app V).hom (a i) = pullbackSections f (le_refl (f.left ⁻¹ᵁ V)) (a i) by
          rw [Scheme.Hom.app_eq_appLE]; rfl,
        restrict_pullbackSections, restrict_pullbackSections]
      exact pullbackSections_restrict f h hUV (a i)
    refine (restrictDSection_operatorSMul hW v _).trans ?_
    rw [hres, operatorSMul_transferUnitOn f hU c h hw, map_sum]
    refine Eq.trans (b := ∑ l, ∑ i, functionSMul (transferPullback f M)
        ((restrictOperators X hW v).1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)) *
          pullbackSections f h (c.deriv l (restrictSections Y hUV (a i))))
        (transferUnitOn f M h (restrictDSection M hUV (p i))))
      (Finset.sum_congr rfl fun l _ => ?_)
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_))
    · rw [hrep U hUV ((differentialFrameOn Y hU c).op l)
        (fun T => isVectorField_restrictOperators_op hU c (le_refl U) l T), map_sum]
      refine (map_sum (AddMonoidHom.mk' (functionSMul (transferPullback f M) _)
        fun q q' => smul_add (A := DSections (transferPullback f M) W)
          (M := (differentialOperatorSheaf X).obj.obj (op W)) _ q q') _ _).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (congrArg (functionSMul (transferPullback f M) _)
        (transferUnitOn_functionSMul f M h _ _)).trans ?_
      refine (functionSMul_functionSMul _ _ _).trans ?_
      exact congrArg (fun t => functionSMul (transferPullback f M) (_ * pullbackSections f h t) _)
        (differentialFrameOn_op_apply Y hU c l _)
    · refine Eq.trans ?_ (restrictDSection_operatorSMul hW _ _).symm
      rw [hres]
      refine (sum_functionSMul _ _ _).trans (congrArg (operatorSMul (transferPullback f M) · _) ?_)
      exact (congrArg (mulOn X W) (hval i).symm).trans (restrictOperators_mulOn hW _).symm

end ClassicalLanglands
