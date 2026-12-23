import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulMap
import Canon.Lemmas.RingTheory.BaseChangeMapLocalization

/-!
# Base change of Koszul duals

If the operators and the pieces of a graded module with operators are base changes along a map of
scalars, so is the Koszul dual: the exterior algebra commutes with base change.

## Main results

* `DerivedGeometry.SupportConditions.isBaseChange_exterior`,
  `DerivedGeometry.SupportConditions.isBaseChangeMap_exterior`: exterior algebras of base changes.
* `DerivedGeometry.SupportConditions.GradedAction.Hom.isBaseChangeMap_carrierMap`: the Koszul
  duals.
-/

universe u

open CategoryTheory DirectSum TensorProduct

namespace DerivedGeometry.SupportConditions

section Exterior

variable {C C' E E' : Type u} [CommRing C] [CommRing C'] [Algebra C C'] [AddCommGroup E]
  [Module C E] [AddCommGroup E'] [Module C' E'] [Module C E'] [IsScalarTower C C' E']

/-- **The exterior algebra commutes with base change.** -/
theorem isBaseChange_exterior {ε : E →ₗ[C] E'} (hε : IsBaseChange C' ε)
    {g : ExteriorAlgebra C E →ₗ[C] ExteriorAlgebra C' E'} (h₁ : g 1 = 1)
    (hmul : ∀ x a, g (ExteriorAlgebra.ι C x * a) = ExteriorAlgebra.ι C' (ε x) * g a) :
    IsBaseChange C' g := by
  let l : E →ₗ[C] ExteriorAlgebra C' E' := ((ExteriorAlgebra.ι C').restrictScalars C) ∘ₗ ε
  let g₀ : ExteriorAlgebra C E →ₐ[C] ExteriorAlgebra C' E' :=
    ExteriorAlgebra.lift C ⟨l, fun x => ExteriorAlgebra.ι_sq_zero (ε x)⟩
  have hg₀ : ∀ x, g₀ (ExteriorAlgebra.ι C x) = ExteriorAlgebra.ι C' (ε x) :=
    fun x => ExteriorAlgebra.lift_ι_apply C _ _ x
  have hg : ∀ a, g a = g₀ a := fun a => by
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h₁, map_one]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | ι_mul a x ha =>
      change g (ExteriorAlgebra.ι C x * a) = g₀ (ExteriorAlgebra.ι C x * a)
      rw [hmul, map_mul, ha, hg₀]
  let Φ : C' ⊗[C] ExteriorAlgebra C E →ₐ[C'] ExteriorAlgebra C' E' :=
    Algebra.TensorProduct.lift (Algebra.ofId C' _) g₀ fun c a => Algebra.commutes c (g₀ a)
  let β : E' →ₗ[C'] C' ⊗[C] ExteriorAlgebra C E :=
    (LinearMap.baseChange C' (ExteriorAlgebra.ι C (M := E))) ∘ₗ hε.equiv.symm.toLinearMap
  have hsq : ∀ z : C' ⊗[C] E, LinearMap.baseChange C' (ExteriorAlgebra.ι C (M := E)) z *
      LinearMap.baseChange C' (ExteriorAlgebra.ι C (M := E)) z = 0 := by
    have hcross : ∀ y z : C' ⊗[C] E, LinearMap.baseChange C' (ExteriorAlgebra.ι C (M := E)) y *
        LinearMap.baseChange C' (ExteriorAlgebra.ι C (M := E)) z +
          LinearMap.baseChange C' (ExteriorAlgebra.ι C (M := E)) z *
            LinearMap.baseChange C' (ExteriorAlgebra.ι C (M := E)) y = 0 := by
      intro y z
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, add_mul, mul_add]
        rw [add_add_add_comm, ha, hb, add_zero]
      | tmul r x =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, add_mul, mul_add]
          rw [add_add_add_comm, ha, hb, add_zero]
        | tmul s w =>
          simp only [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm s r,
            ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, add_mul, mul_add]
      rw [ha, hb, zero_add, add_zero, add_comm]
      exact hcross a b
    | tmul r x =>
      rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero]
  let Ψ : ExteriorAlgebra C' E' →ₐ[C'] C' ⊗[C] ExteriorAlgebra C E :=
    ExteriorAlgebra.lift C' ⟨β, fun x => hsq _⟩
  have hΨ : ∀ y, Ψ (ExteriorAlgebra.ι C' y) = β y :=
    fun y => ExteriorAlgebra.lift_ι_apply C' _ _ y
  have hΦ : ∀ a, Φ ((1 : C') ⊗ₜ a) = g₀ a := fun a =>
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])
  have hβ : ∀ x, β (ε x) = 1 ⊗ₜ ExteriorAlgebra.ι C x := fun x => by
    change LinearMap.baseChange C' _ (hε.equiv.symm (ε x)) = _
    rw [IsBaseChange.equiv_symm_apply, LinearMap.baseChange_tmul]
  have hΦΨ : Φ.comp Ψ = AlgHom.id C' _ := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun y => ?_)
    change Φ (Ψ (ExteriorAlgebra.ι C' y)) = ExteriorAlgebra.ι C' y
    rw [hΨ]
    induction y using hε.inductionOn with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul s y hy => rw [map_smul, map_smul, hy, map_smul]
    | tmul x =>
      rw [hβ, hΦ, hg₀]
  have hΨΦ : Ψ.comp Φ = AlgHom.id C' _ := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      (ExteriorAlgebra.hom_ext (LinearMap.ext fun x => ?_))
    change Ψ (Φ ((1 : C') ⊗ₜ ExteriorAlgebra.ι C x)) = (1 : C') ⊗ₜ ExteriorAlgebra.ι C x
    rw [hΦ, hg₀, hΨ, hβ]
  refine IsBaseChange.of_equiv (AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ).toLinearEquiv fun a => ?_
  change Φ ((1 : C') ⊗ₜ a) = g a
  rw [hΦ, hg]

end Exterior

/-- **The exterior algebra of a base change map is one.** -/
theorem isBaseChangeMap_exterior {C C' E E' : Type u} [CommRing C] [CommRing C'] [AddCommGroup E]
    [Module C E] [AddCommGroup E'] [Module C' E'] {f : C →+* C'} {e : E →ₛₗ[f] E'}
    (he : f.IsBaseChangeMap e.toAddMonoidHom) :
    f.IsBaseChangeMap (exteriorSemilinearMap f e).toAddMonoidHom where
  map_smul r x := map_smulₛₗ (exteriorSemilinearMap f e) r x
  existsUnique P _ _ v hv := by
    let : Algebra C C' := f.toAlgebra
    let : Module C E' := Module.compHom E' f
    have : IsScalarTower C C' E' := .of_algebraMap_smul fun _ _ => rfl
    let : Module C P := Module.compHom P f
    have : IsScalarTower C C' P := .of_algebraMap_smul fun _ _ => rfl
    let ε : E →ₗ[C] E' := { toFun := e, map_add' := map_add e, map_smul' := map_smulₛₗ e }
    let g : ExteriorAlgebra C E →ₗ[C] ExteriorAlgebra C' E' :=
      { toFun := exteriorSemilinearMap f e
        map_add' := map_add _
        map_smul' := fun c x =>
          (map_smulₛₗ (exteriorSemilinearMap f e) c x).trans
            (algebraMap_smul C' c (exteriorSemilinearMap f e x)) }
    have hg₁ : g 1 = 1 := exteriorSemilinearMap_one f e
    have hg₂ : ∀ x a, g (ExteriorAlgebra.ι C x * a) = ExteriorAlgebra.ι C' (ε x) * g a :=
      fun x a => exteriorSemilinearMap_ι_mul f e x a
    have hb : IsBaseChange C' g :=
      isBaseChange_exterior (he.isBaseChange (φ := f) rfl ε fun _ => rfl) hg₁ hg₂
    let vl : ExteriorAlgebra C E →ₗ[C] P := { toFun := v, map_add' := v.map_add, map_smul' := hv }
    exact ⟨hb.lift vl, fun x => hb.lift_eq vl x,
      fun w hw => hb.algHom_ext _ _ fun x => (hw x).trans (hb.lift_eq vl x).symm⟩

namespace GradedAction.Hom

variable {C C' E E' : Type u} [CommRing C] [CommRing C'] [AddCommGroup E] [Module C E]
  [AddCommGroup E'] [Module C' E'] {F : GradedAction C E} {F' : GradedAction C' E'}
  {f : C →+* C'} {e : E →ₛₗ[f] E'} (φ : Hom F F' f e)

/-- The sums of base change maps are base change maps. -/
theorem isBaseChangeMap_totalMap (hv : ∀ m, f.IsBaseChangeMap (φ.app m).toAddMonoidHom) :
    f.IsBaseChangeMap φ.totalMap.toAddMonoidHom where
  map_smul r x := map_smulₛₗ φ.totalMap r x
  existsUnique P _ _ v hP := by
    choose w hw hwu using fun m => (hv m).existsUnique P (v.comp (F.of m).toAddMonoidHom)
      fun r x => (congrArg v (map_smul (F.of m) r x)).trans (hP r _)
    have hW : ∀ m (x : F'.obj m), DirectSum.toModule C' ℤ P w (F'.of m x) = w m x :=
      fun m x => DirectSum.toModule_lof C' (M := fun m => F'.obj m) m x
    refine ⟨DirectSum.toModule C' ℤ P w, fun x => ?_, fun w' hw' => ?_⟩
    · induction x using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | of m y =>
        exact ((congrArg (DirectSum.toModule C' ℤ P w) (φ.totalMap_of m y)).trans (hW m _)).trans
          (hw m y)
    · refine DirectSum.linearMap_ext C' fun m => ?_
      refine ((hv m).existsUnique P (v.comp (F.of m).toAddMonoidHom)
        fun r x => (congrArg v (map_smul (F.of m) r x)).trans (hP r _)).unique (fun x => ?_)
        (fun x => (hW m _).trans (hw m x))
      exact (congrArg w' (φ.totalMap_of m x).symm).trans (hw' (F.of m x))

/-- **The Koszul dual commutes with base change.** -/
theorem isBaseChangeMap_carrierMap (he : f.IsBaseChangeMap e.toAddMonoidHom)
    (hv : ∀ m, f.IsBaseChangeMap (φ.app m).toAddMonoidHom) :
    f.IsBaseChangeMap φ.carrierMap.toAddMonoidHom :=
  (isBaseChangeMap_exterior he).tensorProduct (φ.isBaseChangeMap_totalMap hv)
    fun a v => φ.carrierMap_tmul a v

end GradedAction.Hom

end DerivedGeometry.SupportConditions
