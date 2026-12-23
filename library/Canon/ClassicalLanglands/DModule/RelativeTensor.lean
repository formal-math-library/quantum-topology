import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Category.TopCat.Opens

/-!
# Tensor products with a bimodule relative to a continuous map

For a continuous map `f : X ⟶ Y`, a presheaf `S` of rings on `X` and a presheaf `R` of rings on
`Y`, a relative bimodule `T` is a presheaf of left `S`-modules on which `R(V)` acts from the right
over every open `U ⊆ f⁻¹V`. It is the presheaf form of an `(S, f⁻¹R)`-bimodule, and
`T ⊗_{f⁻¹R} f⁻¹M` is computed here by generators and relations, without forming `f⁻¹R`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite TensorProduct

universe u

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (S : (Opens X)ᵒᵖ ⥤ RingCat.{u})
  (R : (Opens Y)ᵒᵖ ⥤ RingCat.{u})

/-- An `(S, f⁻¹R)`-bimodule given on presheaves: a presheaf of left `S`-modules `T` with, for each
open `U` of `X` and each open `V` of `Y` with `U ⊆ f⁻¹V`, a right action of `R(V)` on `T(U)` by
`S(U)`-linear maps, compatible with restriction in `U` and in `V`.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Remark 6.2; Miličić, Lectures on Algebraic Theory of
D-Modules. -/
structure RelativeBimodule where
  /-- The underlying presheaf of left `S`-modules. -/
  carrier : PresheafOfModules.{u} S
  /-- The right action of `R(V)` on `T(U)` for `U ⊆ f⁻¹V`. -/
  act {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) :
    (R.obj (op V))ᵐᵒᵖ →+* Module.End (S.obj (op U)) (carrier.obj (op U))
  /-- The action commutes with restriction in `X`. -/
  act_map_left {U U' : Opens X} {V : Opens Y} (i : U' ⟶ U) (h : U ≤ (Opens.map f).obj V)
    (r : R.obj (op V)) (t : carrier.obj (op U)) :
    carrier.map i.op (act h (MulOpposite.op r) t) =
      act (i.le.trans h) (MulOpposite.op r) (carrier.map i.op t)
  /-- The action of `R(V)` agrees with that of its restriction to a smaller open. -/
  act_map_right {U : Opens X} {V V' : Opens Y} (j : V' ⟶ V) (h : U ≤ (Opens.map f).obj V')
    (r : R.obj (op V)) (t : carrier.obj (op U)) :
    act h (MulOpposite.op (R.map j.op r)) t =
      act (h.trans ((Opens.map f).map j).le) (MulOpposite.op r) t

namespace RelativeBimodule

variable {f S R} (T : RelativeBimodule f S R) (M M' : PresheafOfModules.{u} R)

/-- The opens of `Y` whose preimage contains `U`. -/
abbrev Nhds (f : X ⟶ Y) (U : Opens X) : Type u := {V : Opens Y // U ≤ (Opens.map f).obj V}

/-- The generators of `T ⊗ M` over `U`: the sum over `V` of `T(U) ⊗_ℤ M(V)`. -/
abbrev TensorGen (U : Opens X) : Type u :=
  DirectSum (Nhds f U) fun V => T.carrier.obj (op U) ⊗[ℤ] M.obj (op V.1)

attribute [local instance] Classical.decEq

/-- The generator `t ⊗ m` for `m` a section over `V` with `U ⊆ f⁻¹V`. -/
def gen {U : Opens X} (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.TensorGen M U :=
  DirectSum.lof (S.obj (op U)) (Nhds f U)
    (fun V => T.carrier.obj (op U) ⊗[ℤ] M.obj (op V.1)) V (t ⊗ₜ m)

/-- The relations `t r ⊗ m = t ⊗ r m` and `t ⊗ m = t ⊗ m|V'`. -/
def tensorRel (U : Opens X) : Submodule (S.obj (op U)) (T.TensorGen M U) :=
  Submodule.span _
    ({x | ∃ (V : Nhds f U) (r : R.obj (op V.1)) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)),
        x = T.gen M V (T.act V.2 (MulOpposite.op r) t) m - T.gen M V t (r • m)} ∪
      {x | ∃ (V V' : Nhds f U) (j : V'.1 ⟶ V.1) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)),
        x = T.gen M V t m - T.gen M V' t (M.map j.op m)})

/-- The sections over `U` of the presheaf `T ⊗_{f⁻¹R} f⁻¹M`. -/
abbrev TensorObj (U : Opens X) : Type u := T.TensorGen M U ⧸ T.tensorRel M U

variable {M M'}

/-- The class of `t ⊗ m`. -/
def tmul {U : Opens X} (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.TensorObj M U :=
  Submodule.Quotient.mk (T.gen M V t m)

variable {U : Opens X} (V : Nhds f U)

lemma tmul_add (t : T.carrier.obj (op U)) (m n : M.obj (op V.1)) :
    T.tmul V t (m + n) = T.tmul V t m + T.tmul V t n := by
  simp only [tmul, gen, TensorProduct.tmul_add, map_add, Submodule.Quotient.mk_add]

lemma add_tmul (t t' : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.tmul V (t + t') m = T.tmul V t m + T.tmul V t' m := by
  simp only [tmul, gen, TensorProduct.add_tmul, map_add, Submodule.Quotient.mk_add]

lemma smul_tmul (s : S.obj (op U)) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    s • T.tmul V t m = T.tmul V (s • t) m := by
  rw [tmul, tmul, gen, gen, ← TensorProduct.smul_tmul', map_smul, Submodule.Quotient.mk_smul]

/-- The balancing relation. -/
lemma act_tmul (r : R.obj (op V.1)) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.tmul V (T.act V.2 (MulOpposite.op r) t) m = T.tmul V t (r • m) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨V, r, t, m, rfl⟩))

/-- A section and its restriction to a smaller open give the same class. -/
lemma tmul_map {V' : Nhds f U} (j : V'.1 ⟶ V.1) (t : T.carrier.obj (op U))
    (m : M.obj (op V.1)) : T.tmul V' t (M.map j.op m) = T.tmul V t m :=
  Eq.symm ((Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Or.inr ⟨V, V', j, t, m, rfl⟩)) : T.tmul V t m = T.tmul V' t (M.map j.op m))

variable {V}

/-- Two additive maps out of `T ⊗ M` agree if they agree on elementary tensors. -/
lemma tensor_ext {N : Type*} [AddCommGroup N] {φ ψ : T.TensorObj M U →+ N}
    (h : ∀ (V : Nhds f U) t (m : M.obj (op V.1)), φ (T.tmul V t m) = ψ (T.tmul V t m)) :
    φ = ψ := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction x using DirectSum.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  | of V z =>
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, Submodule.Quotient.mk_zero, map_zero, map_zero]
    | tmul t m => exact h V t m
    | add a b ha hb => rw [map_add, Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
  | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]

variable {U' : Opens X}

/-- The semilinear map out of `T ⊗ M` given by a balanced family of biadditive maps. -/
def lift {N : Type u} [AddCommGroup N] {A : Type u} [Ring A] [Module A N]
    (σ : S.obj (op U) →+* A)
    (φ : ∀ V : Nhds f U, T.carrier.obj (op U) →+ M.obj (op V.1) →+ N)
    (hS : ∀ V (s : S.obj (op U)) t m, φ V (s • t) m = σ s • φ V t m)
    (hR : ∀ V r t m, φ V (T.act V.2 (MulOpposite.op r) t) m = φ V t (r • m))
    (hV : ∀ (V V' : Nhds f U) (j : V'.1 ⟶ V.1) t m, φ V t m = φ V' t (M.map j.op m)) :
    T.TensorObj M U →ₛₗ[σ] N :=
  let g : ∀ V : Nhds f U, T.carrier.obj (op U) ⊗[ℤ] M.obj (op V.1) →+ N := fun V =>
    TensorProduct.liftAddHom (φ V) fun z t m => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]
  let G : T.TensorGen M U →ₛₗ[σ] N :=
    { toFun := DirectSum.toAddMonoid g
      map_add' := map_add _
      map_smul' := fun s x => by
        induction x using DirectSum.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | of V z =>
          rw [← DirectSum.lof_eq_of (S.obj (op U)), ← map_smul, DirectSum.lof_eq_of,
            DirectSum.toAddMonoid_of, DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]
          induction z using TensorProduct.induction_on with
          | zero => simp only [smul_zero, map_zero]
          | tmul t m => exact hS V s t m
          | add a b ha hb => simp only [smul_add, map_add, ha, hb]
        | add a b ha hb => simp only [smul_add, map_add, ha, hb] }
  have hG : ∀ V t m, G (T.gen M V t m) = φ V t m := fun V t m => by
    change DirectSum.toAddMonoid g (DirectSum.of _ V _) = _
    rw [DirectSum.toAddMonoid_of]
    rfl
  (T.tensorRel M U).liftQ G (Submodule.span_le.2 (by
    rintro x (⟨V, r, t, m, rfl⟩ | ⟨V, V', j, t, m, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hG, hG, hR, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (hG V t m).trans ((hV V V' j t m).trans (hG V' t _).symm)))

@[simp]
lemma lift_tmul {N : Type u} [AddCommGroup N] {A : Type u} [Ring A] [Module A N]
    (σ : S.obj (op U) →+* A)
    (φ : ∀ V : Nhds f U, T.carrier.obj (op U) →+ M.obj (op V.1) →+ N) (hS hR hV)
    (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.lift σ φ hS hR hV (T.tmul V t m) = φ V t m := by
  unfold tmul lift
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  exact (DirectSum.toAddMonoid_of (β := fun V : Nhds f U => T.carrier.obj (op U) ⊗[ℤ] M.obj (op V.1))
    (fun V => TensorProduct.liftAddHom (φ V) fun z t m => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]) V (t ⊗ₜ[ℤ] m)).trans rfl

/-- Restriction of sections of the bimodule, as an additive map. -/
def res (i : U' ⟶ U) : T.carrier.obj (op U) →+ T.carrier.obj (op U') :=
  AddMonoidHom.mk' (fun t => T.carrier.map i.op t) fun _ _ => map_add _ _ _

lemma res_smul (i : U' ⟶ U) (s : S.obj (op U)) (t : T.carrier.obj (op U)) :
    T.res i (s • t) = (S.map i.op).hom s • T.res i t :=
  T.carrier.map_smul i.op s t

lemma res_act {V : Opens Y} (i : U' ⟶ U) (h : U ≤ (Opens.map f).obj V) (r : R.obj (op V))
    (t : T.carrier.obj (op U)) :
    T.res i (T.act h (MulOpposite.op r) t) =
      T.act (i.le.trans h) (MulOpposite.op r) (T.res i t) :=
  T.act_map_left i h r t

lemma res_id (t : T.carrier.obj (op U)) : T.res (𝟙 U) t = t := by
  change T.carrier.presheaf.map (𝟙 (op U)) t = t
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma res_comp {U'' : Opens X} (i : U' ⟶ U) (j : U'' ⟶ U') (t : T.carrier.obj (op U)) :
    T.res (j ≫ i) t = T.res j (T.res i t) :=
  T.carrier.map_comp_apply i.op j.op t

/-- The open `V`, as one whose preimage contains a smaller open `U'`. -/
abbrev nhdsMap (i : U' ⟶ U) (V : Nhds f U) : Nhds f U' := ⟨V.1, i.le.trans V.2⟩

/-- Restriction `T(U) ⊗ M → T(U') ⊗ M`. -/
def restrict (i : U' ⟶ U) :
    T.TensorObj M U →ₛₗ[(S.map i.op).hom] T.TensorObj M U' :=
  T.lift (S.map i.op).hom
    (fun V => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun m => T.tmul (nhdsMap i V) (T.res i t) m)
        fun m n => T.tmul_add (nhdsMap i V) _ m n)
      fun t t' => by
        ext m
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add]
        exact T.add_tmul (nhdsMap i V) _ _ m)
    (fun V s t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [T.res_smul]
      exact (T.smul_tmul (nhdsMap i V) _ _ m).symm)
    (fun V r t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [T.res_act]
      exact T.act_tmul (nhdsMap i V) r _ m)
    (fun V V' j t m => (T.tmul_map (nhdsMap i V) (V' := nhdsMap i V') j _ m).symm)

@[simp]
lemma restrict_tmul (i : U' ⟶ U) (V : Nhds f U) (t : T.carrier.obj (op U))
    (m : M.obj (op V.1)) :
    T.restrict i (T.tmul V t m) = T.tmul (nhdsMap i V) (T.res i t) m :=
  T.lift_tmul _ _ _ _ _ V t m

lemma restrict_id (x : T.TensorObj M U) : T.restrict (𝟙 U) x = x :=
  DFunLike.congr_fun (T.tensor_ext (φ := (T.restrict (𝟙 U)).toAddMonoidHom)
    (ψ := AddMonoidHom.id _) fun V t m => (T.restrict_tmul _ V t m).trans
      (by rw [res_id]; rfl)) x

lemma restrict_comp {U'' : Opens X} (i : U' ⟶ U) (j : U'' ⟶ U') (x : T.TensorObj M U) :
    T.restrict (j ≫ i) x = T.restrict j (T.restrict i x) :=
  DFunLike.congr_fun (T.tensor_ext (φ := (T.restrict (j ≫ i)).toAddMonoidHom)
    (ψ := (T.restrict j).toAddMonoidHom.comp (T.restrict i).toAddMonoidHom) fun V t m => by
      refine (T.restrict_tmul _ V t m).trans ?_
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
        restrict_tmul, restrict_tmul, res_comp]) x

variable (M) in
/-- The abelian presheaf `U ↦ T(U) ⊗ M`. -/
def tensorPresheaf : (Opens X)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (T.TensorObj M U.unop)
  map i := AddCommGrpCat.ofHom (T.restrict i.unop).toAddMonoidHom
  map_id U := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => T.restrict_id x)
  map_comp i j := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => T.restrict_comp i.unop j.unop x)

instance (U : (Opens X)ᵒᵖ) : Module (S.obj U) ((T.tensorPresheaf M).obj U) :=
  inferInstanceAs (Module (S.obj (op U.unop)) (T.TensorObj M U.unop))

variable (M) in
/-- The presheaf of `S`-modules `T ⊗_{f⁻¹R} f⁻¹M`. -/
def tensorObj : PresheafOfModules.{u} S :=
  PresheafOfModules.ofPresheaf (T.tensorPresheaf M)
    fun _ _ i s x => (T.restrict i.unop).map_smulₛₗ s x

/-- The map of `T ⊗ M` induced by a map of modules, on one open. -/
def tensorMapApp (φ : M ⟶ M') (U : Opens X) :
    T.TensorObj M U →ₗ[S.obj (op U)] T.TensorObj M' U :=
  T.lift (RingHom.id _)
    (fun V => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun m => T.tmul V t (φ.app _ m)) fun m n => by rw [map_add]; exact T.tmul_add V t _ _)
      fun t t' => by ext m; exact T.add_tmul V t t' _)
    (fun V s t m => (T.smul_tmul V s t _).symm)
    (fun V r t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [map_smul]
      exact T.act_tmul V r t _)
    (fun V V' j t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [PresheafOfModules.naturality_apply]
      exact (T.tmul_map V j t _).symm)

@[simp]
lemma tensorMapApp_tmul (φ : M ⟶ M') (V : Nhds f U) (t : T.carrier.obj (op U))
    (m : M.obj (op V.1)) : T.tensorMapApp φ U (T.tmul V t m) = T.tmul V t (φ.app _ m) :=
  T.lift_tmul _ _ _ _ _ V t m

/-- The map of presheaves of modules induced by a map of modules. -/
def tensorMap (φ : M ⟶ M') : T.tensorObj M ⟶ T.tensorObj M' :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (T.tensorMapApp φ U.unop).toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
        change T.tensorMapApp φ _ (T.restrict i.unop (T.tmul V t m)) =
          T.restrict i.unop (T.tensorMapApp φ _ (T.tmul V t m))
        rw [restrict_tmul, tensorMapApp_tmul, tensorMapApp_tmul, restrict_tmul]) }
    fun U s x => (T.tensorMapApp φ U.unop).map_smul s x

/-- The functor `M ↦ T ⊗_{f⁻¹R} f⁻¹M` on presheaves of modules: over `U`, the quotient of
`⊕_V T(U) ⊗ M(V)`, summed over the opens `V` with `U ⊆ f⁻¹V`, by `t r ⊗ m = t ⊗ r m` and
`t ⊗ m = t ⊗ m|V'`.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Remark 6.2; Miličić, Lectures on Algebraic Theory of
D-Modules. -/
def tensor : PresheafOfModules.{u} R ⥤ PresheafOfModules.{u} S where
  obj M := T.tensorObj M
  map φ := T.tensorMap φ
  map_id M := (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <| funext fun U =>
    AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => T.tensorMapApp_tmul (𝟙 M) V t m)
  map_comp φ ψ := (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <| funext fun U =>
    AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
      change T.tensorMapApp (φ ≫ ψ) _ (T.tmul V t m) =
        T.tensorMapApp ψ _ (T.tensorMapApp φ _ (T.tmul V t m))
      rw [tensorMapApp_tmul, tensorMapApp_tmul, tensorMapApp_tmul]
      rfl)

instance : T.tensor.Additive where
  map_add {M M' φ ψ} := (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <|
    funext fun U => AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
      change T.tensorMapApp (φ + ψ) _ (T.tmul V t m) =
        T.tensorMapApp φ _ (T.tmul V t m) + T.tensorMapApp ψ _ (T.tmul V t m)
      rw [tensorMapApp_tmul, tensorMapApp_tmul, tensorMapApp_tmul]
      exact T.tmul_add V t _ _)

end RelativeBimodule

end ClassicalLanglands
