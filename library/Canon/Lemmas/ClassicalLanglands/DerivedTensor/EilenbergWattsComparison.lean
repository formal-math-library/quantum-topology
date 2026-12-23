import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsBimodule
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Canon.ClassicalLanglands.DModule.Resolution

/-!
# The comparison of Eilenberg and Watts

For a local additive functor `Θ` between sheaves of modules, `t ⊗ m ↦` the evaluation of `t` at `m`
is a natural map from the tensor product with the bimodule `Θ R` to `Θ`. It is an isomorphism at
`R` itself.

## Main definitions

* `ClassicalLanglands.IsLocalAlong.comparison`: the natural map.
* `ClassicalLanglands.IsLocalAlong.isIso_comparison_unit`: it is invertible at `R`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.IsLocalAlong

open RelativeBimodule (Nhds)

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} [Θ.Additive] (hΘ : IsLocalAlong f Θ)

/-- The evaluation on the tensor product over one open. -/
def evalApp (M : SheafOfModules.{u} R) (U : Opens X) :
    hΘ.bimodule.TensorObj M.val U →ₗ[S.obj.obj (op U)] (Θ.obj M).val.obj (op U) :=
  hΘ.bimodule.lift (RingHom.id _)
    (fun V ↦ AddMonoidHom.flip (AddMonoidHom.mk'
      (fun m ↦ (hΘ.sectionEval V.2 m).toAddMonoidHom)
      fun m m' ↦ by rw [hΘ.sectionEval_add]; rfl))
    (fun V s t m ↦ (hΘ.sectionEval V.2 m).map_smul s t)
    (fun V r t m ↦ hΘ.sectionEval_smul V.2 r m t)
    fun V V' j t m ↦ by
      have h := (hΘ.sectionEval_map j.le V'.2 m t).symm
      rw [Subsingleton.elim j (homOfLE j.le)]
      exact h

@[simp]
theorem evalApp_tmul (M : SheafOfModules.{u} R) {U : Opens X} (V : Nhds f U)
    (t : (Θ.obj (SheafOfModules.unit R)).val.obj (op U)) (m : M.val.obj (op V.1)) :
    hΘ.evalApp M U (hΘ.bimodule.tmul V t m) = hΘ.sectionEval V.2 m t :=
  hΘ.bimodule.lift_tmul _ _ _ _ _ V t m

/-- The evaluation as a map of presheaves of modules. -/
def evalHom (M : SheafOfModules.{u} R) : hΘ.bimodule.tensor.obj M.val ⟶ (Θ.obj M).val :=
  PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom (hΘ.evalApp M U.unop).toAddMonoidHom
      naturality := fun _ _ i ↦ AddCommGrpCat.hom_ext (hΘ.bimodule.tensor_ext fun V t m ↦ by
        change hΘ.evalApp M _ (hΘ.bimodule.restrict i.unop (hΘ.bimodule.tmul V t m)) =
          (Θ.obj M).val.map i (hΘ.evalApp M _ (hΘ.bimodule.tmul V t m))
        rw [RelativeBimodule.restrict_tmul]
        exact (hΘ.evalApp_tmul M (RelativeBimodule.nhdsMap i.unop V) _ m).trans
          ((hΘ.sectionEval_res V.2 i.unop m t).symm.trans
            (congrArg ((Θ.obj M).val.map i) (hΘ.evalApp_tmul M V t m).symm))) }
    fun U s x ↦ (hΘ.evalApp M U.unop).map_smul s x

theorem evalHom_natural {M N : SheafOfModules.{u} R} (g : M ⟶ N) :
    hΘ.bimodule.tensor.map g.val ≫ hΘ.evalHom N = hΘ.evalHom M ≫ (Θ.map g).val :=
  (PresheafOfModules.toPresheaf S.obj).map_injective <| NatTrans.ext <| funext fun U ↦
    AddCommGrpCat.hom_ext (hΘ.bimodule.tensor_ext fun V t m ↦ by
      change hΘ.evalApp N _ (hΘ.bimodule.tensorMapApp g.val _ (hΘ.bimodule.tmul V t m)) =
        (Θ.map g).val.app U (hΘ.evalApp M _ (hΘ.bimodule.tmul V t m))
      rw [RelativeBimodule.tensorMapApp_tmul]
      exact (hΘ.evalApp_tmul N V t _).trans ((hΘ.sectionEval_natural V.2 g m t).symm.trans
        (congrArg ((Θ.map g).val.app U) (hΘ.evalApp_tmul M V t m).symm)))

/-- The comparison of `Θ R ⊗ -` with `Θ`. -/
def comparison : SheafOfModules.forget R ⋙ hΘ.bimodule.sheafTensor ⟶ Θ where
  app M := ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).homEquiv _ _).symm
    (hΘ.evalHom M)
  naturality {M N} g := by
    change (PresheafOfModules.sheafification (𝟙 S.obj)).map (hΘ.bimodule.tensor.map g.val) ≫ _ = _
    erw [← Adjunction.homEquiv_naturality_left_symm,
      ← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg _ (hΘ.evalHom_natural g)

/-- Every section of the bimodule is the evaluation of a tensor, uniquely. -/
theorem bijective_evalApp_unit (U : Opens X) :
    Function.Bijective (hΘ.evalApp (SheafOfModules.unit R) U) := by
  let top : Nhds f U := ⟨⊤, fun _ _ ↦ trivial⟩
  let one : (SheafOfModules.unit R).val.obj (op top.1) := (1 : R.obj.obj (op (⊤ : Opens Y)))
  refine Function.bijective_iff_has_inverse.2
    ⟨fun t ↦ hΘ.bimodule.tmul top t one, fun z ↦ ?_, fun t ↦ ?_⟩
  · let inv : (Θ.obj (SheafOfModules.unit R)).val.obj (op U) →+
        hΘ.bimodule.TensorObj (SheafOfModules.unit R).val U :=
      AddMonoidHom.mk' (fun t ↦ hΘ.bimodule.tmul top t one)
        fun t t' ↦ hΘ.bimodule.add_tmul top t t' one
    refine DFunLike.congr_fun (hΘ.bimodule.tensor_ext
      (φ := inv.comp (hΘ.evalApp (SheafOfModules.unit R) U).toAddMonoidHom)
      (ψ := AddMonoidHom.id _) fun V t (r : R.obj.obj (op V.1)) ↦ ?_) z
    refine (congrArg inv (hΘ.evalApp_tmul (SheafOfModules.unit R) V t r)).trans ?_
    change hΘ.bimodule.tmul top (hΘ.bimodule.act V.2 (MulOpposite.op r) t) one =
      hΘ.bimodule.tmul V t r
    refine (hΘ.bimodule.tmul_map top (V' := V) (homOfLE le_top) _ one).symm.trans ?_
    refine (hΘ.bimodule.act_tmul V r t _).trans (congrArg (hΘ.bimodule.tmul V t) ?_)
    exact (congrArg (fun z : R.obj.obj (op V.1) ↦ r * z)
      (map_one (R.obj.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom)).trans (mul_one r)
  · exact (hΘ.evalApp_tmul _ top t one).trans (LinearMap.congr_fun (hΘ.sectionEval_one top.2) t)

/-- The comparison is invertible at `R`. -/
theorem isIso_comparison_unit : IsIso (hΘ.comparison.app (SheafOfModules.unit R)) := by
  have (U : (Opens X)ᵒᵖ) :
      IsIso (((PresheafOfModules.toPresheaf S.obj).map
        (hΘ.evalHom (SheafOfModules.unit R))).app U) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (hΘ.bijective_evalApp_unit U.unop)
  have : IsIso ((PresheafOfModules.toPresheaf S.obj).map (hΘ.evalHom (SheafOfModules.unit R))) :=
    NatIso.isIso_of_isIso_app _
  have : IsIso (hΘ.evalHom (SheafOfModules.unit R)) :=
    isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf S.obj)
  change IsIso (((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).homEquiv _ _).symm _)
  erw [Adjunction.homEquiv_counit]
  have h₁ : IsIso ((PresheafOfModules.sheafification (𝟙 S.obj)).map
      (hΘ.evalHom (SheafOfModules.unit R))) := Functor.map_isIso _ _
  have h₂ : IsIso ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit.app
      (Θ.obj (SheafOfModules.unit R))) := inferInstance
  exact IsIso.comp_isIso' h₁ h₂

end ClassicalLanglands.IsLocalAlong

end
