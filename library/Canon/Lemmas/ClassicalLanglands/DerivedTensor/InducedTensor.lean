import Canon.ClassicalLanglands.DModule.Resolution
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Colimit.Module
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tensor products with bimodules over a field

For a bimodule `B` over the constant presheaf of a field `k`, a section of `B ⊗_k N` over `U` is
represented in a single `B(U) ⊗_k N(V)`, and vanishes only if it does so after shrinking `V`.
Hence `B ⊗_k -` is exact. It also preserves presheaves all whose sections are locally zero.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite TensorProduct

universe u

namespace ClassicalLanglands.DerivedTensor

open RelativeBimodule (Nhds)

variable {X Y : TopCat.{u}}

section LocallyZero

variable {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}

/-- All sections are zero near every point. -/
def IsLocallyZero (M : PresheafOfModules.{u} R) : Prop :=
  ∀ (U : Opens Y) (m : M.obj (op U)), ∀ x ∈ U,
    ∃ (V : Opens Y) (h : V ≤ U), x ∈ V ∧ M.map (homOfLE h).op m = 0

variable {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- Tensoring with a bimodule preserves presheaves all whose sections are locally zero. -/
theorem isLocallyZero_tensor (T : RelativeBimodule f S R) {M : PresheafOfModules.{u} R}
    (hM : IsLocallyZero M) : IsLocallyZero (T.tensor.obj M) := by
  intro U z x hx
  change ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ T.restrict (homOfLE h) z = 0
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨U, le_rfl, hx, map_zero _⟩
  | of V z =>
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨U, le_rfl, hx, by rw [map_zero]; exact map_zero _⟩
    | tmul t m =>
      obtain ⟨V', h, hxV, hm⟩ := hM V.1 m (f x) (V.2 hx)
      refine ⟨U ⊓ (Opens.map f).obj V', inf_le_left, ⟨hx, hxV⟩, ?_⟩
      refine (T.restrict_tmul (homOfLE inf_le_left) V t m).trans ?_
      rw [← T.tmul_map (V' := ⟨V', inf_le_right⟩) _ (homOfLE h), hm]
      exact (AddMonoidHom.mk' (fun m => T.tmul (⟨V', inf_le_right⟩ : Nhds f (U ⊓ _))
        (T.res (homOfLE inf_le_left) t) m) fun _ _ => T.tmul_add _ _ _ _).map_zero
    | add a b ha hb =>
      obtain ⟨V₁, h₁, hx₁, e₁⟩ := ha
      obtain ⟨V₂, h₂, hx₂, e₂⟩ := hb
      refine ⟨V₁ ⊓ V₂, inf_le_left.trans h₁, ⟨hx₁, hx₂⟩, ?_⟩
      rw [map_add, Submodule.Quotient.mk_add, map_add]
      conv_lhs => arg 1; rw [show homOfLE (inf_le_left.trans h₁) = homOfLE inf_le_left ≫ homOfLE h₁
        from rfl, T.restrict_comp, e₁, map_zero]
      conv_lhs => arg 2; rw [show homOfLE (inf_le_left.trans h₁) = homOfLE inf_le_right ≫ homOfLE h₂
        from rfl, T.restrict_comp, e₂, map_zero]
      exact add_zero _
  | add a b ha hb =>
    obtain ⟨V₁, h₁, hx₁, e₁⟩ := ha
    obtain ⟨V₂, h₂, hx₂, e₂⟩ := hb
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans h₁, ⟨hx₁, hx₂⟩, ?_⟩
    rw [Submodule.Quotient.mk_add, map_add]
    conv_lhs => arg 1; rw [show homOfLE (inf_le_left.trans h₁) = homOfLE inf_le_left ≫ homOfLE h₁
      from rfl, T.restrict_comp, e₁, map_zero]
    conv_lhs => arg 2; rw [show homOfLE (inf_le_left.trans h₁) = homOfLE inf_le_right ≫ homOfLE h₂
      from rfl, T.restrict_comp, e₂, map_zero]
    exact add_zero _

/-- A complex of presheaves of modules is exact if and only if it is so on sections. -/
theorem exact_iff_forall_function_exact (C : ShortComplex (PresheafOfModules.{u} R)) :
    C.Exact ↔ ∀ U, Function.Exact (C.f.app U) (C.g.app U) := by
  refine ⟨fun h U => ?_, fun h => ?_⟩
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (h.map (PresheafOfModules.evaluation R U))
  · rw [C.exact_iff_isZero_homology]
    have hz : ∀ U, IsZero ((PresheafOfModules.evaluation R U).obj C.homology) := fun U =>
      ((C.map (PresheafOfModules.evaluation R U)).exact_iff_isZero_homology.1
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (h U))).of_iso
        (C.mapHomologyIso _).symm
    exact (IsZero.iff_id_eq_zero _).2 (PresheafOfModules.hom_ext fun U => (hz U).eq_of_src _ _)

end LocallyZero

section Field

variable {k : Type u} [Field k] {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  (B : RelativeBimodule f S (constRing Y k)) {N N' : PresheafOfModules.{u} (constRing Y k)}
  {U : Opens X}

/-- The right action of `k` on a bimodule over the constant presheaf. -/
abbrev scalarModule (U : Opens X) : Module k (B.carrier.obj (op U)) :=
  Module.compHom _ ((B.act (U := U) (V := ⊤) fun _ _ => trivial).comp
    (RingEquiv.toOpposite k).toRingHom)

attribute [local instance] scalarModule

/-- The action of `k` on the sections of a presheaf of modules over the constant presheaf. -/
local instance constModule (N : PresheafOfModules.{u} (constRing Y k)) (V : Opens Y) :
    Module k (N.obj (op V)) := (N.obj (op V)).isModule

/-- Restriction, as a `k`-linear map. -/
def constRestrict (N : PresheafOfModules.{u} (constRing Y k)) {V V' : Opens Y} (h : V' ≤ V) :
    N.obj (op V) →ₗ[k] N.obj (op V') where
  toFun m := N.map (homOfLE h).op m
  map_add' _ _ := map_add _ _ _
  map_smul' c m := N.map_smul (homOfLE h).op c m

/-- A component of a morphism, as a `k`-linear map. -/
def constApp (φ : N ⟶ N') (V : Opens Y) : N.obj (op V) →ₗ[k] N'.obj (op V) :=
  (φ.app (op V)).hom

variable (N U) in
/-- The direct system `V ↦ B(U) ⊗_k N(V)`. -/
abbrev tensorSystem (i j : (Nhds f U)ᵒᵈ) (h : i ≤ j) :
    B.carrier.obj (op U) ⊗[k] N.obj (op (OrderDual.ofDual i).1) →ₗ[k]
      B.carrier.obj (op U) ⊗[k] N.obj (op (OrderDual.ofDual j).1) :=
  (constRestrict N (OrderDual.ofDual_le_ofDual.2 h)).lTensor _

instance : DirectedSystem
    (fun i : (Nhds f U)ᵒᵈ => B.carrier.obj (op U) ⊗[k] N.obj (op (OrderDual.ofDual i).1))
    (fun i j h => tensorSystem B N U i j h) where
  map_self i x := by
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul t m => exact congrArg (t ⊗ₜ[k] ·) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (N.map_id (op (OrderDual.ofDual i).1))) m)
    | add a b ha hb => rw [map_add, ha, hb]
  map_map l j i hij hjl x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul t m =>
      exact congrArg (fun y : N.obj (op (OrderDual.ofDual l).1) => t ⊗ₜ[k] y)
        (N.map_comp_apply (homOfLE (show (OrderDual.ofDual j).1 ≤ (OrderDual.ofDual i).1 from hij)).op
          (homOfLE (show (OrderDual.ofDual l).1 ≤ (OrderDual.ofDual j).1 from hjl)).op m).symm
    | add a b ha hb => simp only [map_add, ha, hb]

instance : IsDirectedOrder (Nhds f U)ᵒᵈ where
  directed a b := ⟨OrderDual.toDual ⟨(OrderDual.ofDual a).1 ⊓ (OrderDual.ofDual b).1,
    fun _ hx => ⟨(OrderDual.ofDual a).2 hx, (OrderDual.ofDual b).2 hx⟩⟩,
    (inf_le_left : (OrderDual.ofDual a).1 ⊓ (OrderDual.ofDual b).1 ≤ (OrderDual.ofDual a).1),
    (inf_le_right : (OrderDual.ofDual a).1 ⊓ (OrderDual.ofDual b).1 ≤ (OrderDual.ofDual b).1)⟩

attribute [local instance] Classical.decEq

lemma act_scalar (V : Nhds f U) (c : k) (t : B.carrier.obj (op U)) :
    B.act V.2 (MulOpposite.op c) t = c • t :=
  B.act_map_right (homOfLE le_top) V.2 c t

variable (N) in
/-- The map `B(U) ⊗_k N(V) → (B ⊗ N)(U)`. -/
def single (V : Nhds f U) : B.carrier.obj (op U) ⊗[k] N.obj (op V.1) →+ B.TensorObj N U :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun m => B.tmul V t m) (B.tmul_add V t))
      fun t t' => AddMonoidHom.ext fun m => B.add_tmul V t t' m)
    fun c t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [← act_scalar B V]
      exact B.act_tmul V c t m

@[simp]
lemma single_tmul (V : Nhds f U) (t : B.carrier.obj (op U)) (m : N.obj (op V.1)) :
    single B N V (t ⊗ₜ m) = B.tmul V t m := rfl

lemma single_restrict (V V' : Nhds f U) (h : V'.1 ≤ V.1)
    (z : B.carrier.obj (op U) ⊗[k] N.obj (op V.1)) :
    single B N V' ((constRestrict N h).lTensor _ z) = single B N V z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul t m => exact B.tmul_map V (homOfLE h) t m
  | add a b ha hb => simp only [map_add, ha, hb]

lemma tensorMapApp_single (φ : N ⟶ N') (V : Nhds f U)
    (z : B.carrier.obj (op U) ⊗[k] N.obj (op V.1)) :
    B.tensorMapApp φ U (single B N V z) = single B N' V ((constApp φ V.1).lTensor _ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul t m => exact B.tensorMapApp_tmul φ V t m
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Every section of `B ⊗ N` comes from a single `B(U) ⊗_k N(V)`. -/
theorem exists_single (x : B.TensorObj N U) : ∃ V z, single B N V z = x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨⟨⊤, fun _ _ => trivial⟩, 0, map_zero _⟩
  | of V z =>
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨V, 0, by rw [map_zero, map_zero]; rfl⟩
    | tmul t m => exact ⟨V, t ⊗ₜ m, rfl⟩
    | add a b ha hb =>
      obtain ⟨V₁, z₁, e₁⟩ := ha
      obtain ⟨V₂, z₂, e₂⟩ := hb
      refine ⟨⟨V₁.1 ⊓ V₂.1, fun x hx => ⟨V₁.2 hx, V₂.2 hx⟩⟩, (constRestrict N inf_le_left).lTensor _ z₁ +
        (constRestrict N inf_le_right).lTensor _ z₂, ?_⟩
      rw [map_add, single_restrict, single_restrict, e₁, e₂, map_add, Submodule.Quotient.mk_add]
  | add a b ha hb =>
    obtain ⟨V₁, z₁, e₁⟩ := ha
    obtain ⟨V₂, z₂, e₂⟩ := hb
    refine ⟨⟨V₁.1 ⊓ V₂.1, fun x hx => ⟨V₁.2 hx, V₂.2 hx⟩⟩, (constRestrict N inf_le_left).lTensor _ z₁ +
      (constRestrict N inf_le_right).lTensor _ z₂, ?_⟩
    rw [map_add, single_restrict, single_restrict, e₁, e₂, Submodule.Quotient.mk_add]

/-- An element of `B(U) ⊗_k N(V)` vanishing in `(B ⊗ N)(U)` vanishes after shrinking `V`. -/
theorem single_eq_zero (V : Nhds f U) (z : B.carrier.obj (op U) ⊗[k] N.obj (op V.1))
    (hz : single B N V z = 0) :
    ∃ (V' : Nhds f U) (h : V'.1 ≤ V.1), (constRestrict N h).lTensor (B.carrier.obj (op U)) z = 0 := by
  let L := Module.DirectLimit
    (fun i : (Nhds f U)ᵒᵈ => B.carrier.obj (op U) ⊗[k] N.obj (op (OrderDual.ofDual i).1))
    (tensorSystem B N U)
  let e : ∀ V : Nhds f U, B.carrier.obj (op U) ⊗[k] N.obj (op V.1) →+ L := fun V =>
    (Module.DirectLimit.of k _ _ (tensorSystem B N U) (OrderDual.toDual V)).toAddMonoidHom
  let G : B.TensorGen N U →+ L := DirectSum.toAddMonoid fun V => TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun m => e V (t ⊗ₜ m))
        fun m m' => by rw [tmul_add, map_add])
      fun t t' => AddMonoidHom.ext fun m => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, add_tmul, map_add])
    fun c t m => by
      simp only [AddMonoidHom.mk'_apply, ← Int.cast_smul_eq_zsmul k, TensorProduct.smul_tmul]
  have hG : ∀ (V : Nhds f U) t m, G (B.gen N V t m) = e V (t ⊗ₜ m) := fun V t m => by
    change DirectSum.toAddMonoid _ (DirectSum.of _ V _) = _
    rw [DirectSum.toAddMonoid_of]
    rfl
  have hs : ∀ (s : S.obj (op U)) (V : Nhds f U) t m,
      s • B.gen N V t m = B.gen N V (s • t) m := fun s V t m => by
    rw [RelativeBimodule.gen, RelativeBimodule.gen, ← map_smul, smul_tmul']
  have hker : ∀ x ∈ B.tensorRel N U, ∀ s : S.obj (op U), G (s • x) = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro s
      rcases hx with ⟨V, r, t, m, rfl⟩ | ⟨V, V', j, t, m, rfl⟩
      · rw [smul_sub, hs, hs, map_sub, sub_eq_zero, hG, hG, ← map_smul, act_scalar B V]
        exact congrArg (e V) (TensorProduct.smul_tmul _ _ _)
      · refine (congrArg G ((smul_sub s _ _).trans
          (congrArg₂ (· - ·) (hs s V t m) (hs s V' t _)))).trans ?_
        rw [map_sub, sub_eq_zero]
        refine (hG V _ m).trans (Eq.trans ?_ (hG V' _ _).symm)
        exact (Module.DirectLimit.of_f (R := k) (f := tensorSystem B N U)
          (i := OrderDual.toDual V) (j := OrderDual.toDual V')
          (hij := j.le) (x := (s • t) ⊗ₜ m)).symm
    | zero => intro s; rw [smul_zero, map_zero]
    | add x y _ _ hx hy => intro s; rw [smul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro s; rw [smul_smul, hx]
  let Ψ : B.TensorObj N U →+ L := QuotientAddGroup.lift (B.tensorRel N U).toAddSubgroup G
    fun x hx => by simpa using hker x hx 1
  have hΨ : ∀ z, Ψ (single B N V z) = e V z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul t m => exact hG V t m
    | add a b ha hb => simp only [map_add, ha, hb]
  obtain ⟨j, hj, h⟩ := Module.DirectLimit.of.zero_exact
    (show Module.DirectLimit.of k _ _ (tensorSystem B N U) (OrderDual.toDual V) z = 0 from
      (hΨ z).symm.trans ((congrArg Ψ hz).trans (map_zero Ψ)))
  exact ⟨OrderDual.ofDual j, hj, h⟩

/-- Tensoring with a bimodule over a field is exact on sections. -/
theorem exact_tensor (C : ShortComplex (PresheafOfModules.{u} (constRing Y k)))
    (hC : ∀ V, Function.Exact (C.f.app V) (C.g.app V)) (U : Opens X) :
    Function.Exact (B.tensorMapApp C.f U) (B.tensorMapApp C.g U) := by
  intro x
  have hT : ∀ (V : Opens Y), Function.Exact ((constApp C.f V).lTensor (B.carrier.obj (op U)))
      ((constApp C.g V).lTensor (B.carrier.obj (op U))) := fun V =>
    Module.Flat.lTensor_exact _ (hC (op V))
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨V, z, rfl⟩ := exists_single B x
    rw [tensorMapApp_single] at hx
    obtain ⟨V', h, hz⟩ := single_eq_zero B V _ hx
    have : (constApp C.g V'.1).lTensor _ ((constRestrict C.X₂ h).lTensor (B.carrier.obj (op U)) z) =
        0 := by
      refine Eq.trans ?_ hz
      rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
      congr 2
      exact LinearMap.ext fun m => PresheafOfModules.naturality_apply C.g (homOfLE h).op m
    obtain ⟨w, hw⟩ := (hT V'.1 _).1 this
    exact ⟨single B C.X₁ V' w, by rw [tensorMapApp_single, hw, single_restrict]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨V, z, rfl⟩ := exists_single B y
    rw [tensorMapApp_single, tensorMapApp_single, (hT V.1).apply_apply_eq_zero, map_zero]

variable {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (α : constRing Y k ⟶ R)

/-- `M ↦ B ⊗_k M` is exact. -/
theorem preservesHomology_restrictScalars_tensor :
    (PresheafOfModules.restrictScalars α ⋙ B.tensor).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun C hC =>
    (exact_iff_forall_function_exact _).2 fun U => exact_tensor B
      (C.map (PresheafOfModules.restrictScalars α))
      ((exact_iff_forall_function_exact C).1 hC) U.unop

end Field

end ClassicalLanglands.DerivedTensor
