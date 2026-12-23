import Canon.ClassicalLanglands.DModule.RelativeTensor
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The right adjoint of the tensor product with a relative bimodule

For a relative bimodule `T` along `f : X ⟶ Y`, the presheaf `Hom_S(T, N)` of a presheaf of
`S`-modules `N` has over `V` the compatible families of `S(U)`-linear maps `T(U) → N(U)`, `U` an
open in `f⁻¹V`; it is a presheaf of `R`-modules through the right action on `T`. It is right
adjoint to `M ↦ T ⊗_{f⁻¹R} f⁻¹M`, so this tensor product preserves all colimits. On sheaves it
is the direct image of the sheaf of homomorphisms out of `T`.

## Main results

* `ClassicalLanglands.RelativeBimodule.tensorAdjunction`: tensor product is left adjoint to
  `Hom`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule f S R)

/-- The opens of `X` mapping into `V`. -/
abbrev Inside (f : X ⟶ Y) (V : Opens Y) : Type u := {U : Opens X // U ≤ (Opens.map f).obj V}

/-- The families of maps `T(U) → N(U)`, `U ⊆ f⁻¹V`. -/
abbrev HomFamily (N : PresheafOfModules.{u} S) (V : Opens Y) : Type u :=
  ∀ U : Inside f V, T.carrier.obj (op U.1) →ₗ[S.obj (op U.1)] N.obj (op U.1)

variable (N N' : PresheafOfModules.{u} S)

/-- The compatible families, the sections of `Hom_S(T, N)` over `V`. -/
def homSections (V : Opens Y) : AddSubgroup (T.HomFamily N V) where
  carrier := {φ | ∀ (U U' : Inside f V) (i : U'.1 ⟶ U.1) (t : T.carrier.obj (op U.1)),
    φ U' (T.res i t) = N.map i.op (φ U t)}
  add_mem' {φ ψ} hφ hψ U U' i t := by
    simp only [Pi.add_apply, LinearMap.add_apply, hφ U U' i t, hψ U U' i t]
    exact (map_add _ _ _).symm
  zero_mem' U U' i t := by
    simp only [Pi.zero_apply, LinearMap.zero_apply]
    exact (map_zero _).symm
  neg_mem' {φ} hφ U U' i t := by
    simp only [Pi.neg_apply, LinearMap.neg_apply, hφ U U' i t]
    exact (map_neg _ _).symm

variable {N N'} {V : Opens Y}

instance : SMul (R.obj (op V)) (T.homSections N V) :=
  ⟨fun r φ => ⟨fun U => (φ.1 U).comp (T.act U.2 (MulOpposite.op r)), fun U U' i t => by
    simp only [LinearMap.comp_apply]
    rw [← φ.2 U U' i, T.res_act]⟩⟩

/-- The value of `r • φ`. -/
lemma smul_apply (r : R.obj (op V)) (φ : T.homSections N V) (U : Inside f V)
    (t : T.carrier.obj (op U.1)) :
    (r • φ).1 U t = φ.1 U (T.act U.2 (MulOpposite.op r) t) := rfl

instance : Module (R.obj (op V)) (T.homSections N V) where
  one_smul φ := Subtype.ext (funext fun U => LinearMap.ext fun t => by
    rw [smul_apply, MulOpposite.op_one, map_one, Module.End.one_apply])
  mul_smul r s φ := Subtype.ext (funext fun U => LinearMap.ext fun t => by
    rw [smul_apply, smul_apply, smul_apply, MulOpposite.op_mul, map_mul, Module.End.mul_apply])
  smul_zero r := Subtype.ext (funext fun U => LinearMap.ext fun t => by rw [smul_apply]; rfl)
  smul_add r φ ψ := Subtype.ext (funext fun U => LinearMap.ext fun t => by rw [smul_apply]; rfl)
  add_smul r s φ := Subtype.ext (funext fun U => LinearMap.ext fun t => by
    rw [smul_apply, MulOpposite.op_add, map_add, LinearMap.add_apply, map_add]
    rfl)
  zero_smul φ := Subtype.ext (funext fun U => LinearMap.ext fun t => by
    rw [smul_apply, MulOpposite.op_zero, map_zero, LinearMap.zero_apply, map_zero]
    rfl)

variable (N)

/-- Restriction of a compatible family to the opens inside a smaller `V'`. -/
def homRestrict {V' : Opens Y} (j : V' ⟶ V) : T.homSections N V →+ T.homSections N V' :=
  AddMonoidHom.mk'
    (fun φ => ⟨fun U => φ.1 ⟨U.1, U.2.trans ((Opens.map f).map j).le⟩,
      fun U U' i t => φ.2 ⟨U.1, _⟩ ⟨U'.1, _⟩ i t⟩)
    fun _ _ => rfl

/-- The presheaf of abelian groups underlying `Hom_S(T, N)`. -/
def homPresheaf : (Opens Y)ᵒᵖ ⥤ Ab.{u} where
  obj V := AddCommGrpCat.of (T.homSections N V.unop)
  map j := AddCommGrpCat.ofHom (T.homRestrict N j.unop)

instance (V : (Opens Y)ᵒᵖ) : Module (R.obj V) ((T.homPresheaf N).obj V) :=
  inferInstanceAs (Module (R.obj (op V.unop)) (T.homSections N V.unop))

/-- `Hom_S(T, N)` as a presheaf of `R`-modules. -/
def homObj : PresheafOfModules.{u} R :=
  PresheafOfModules.ofPresheaf (T.homPresheaf N) fun V V' j r φ =>
    Subtype.ext (funext fun U => LinearMap.ext fun t => by
      change φ.1 ⟨U.1, U.2.trans ((Opens.map f).map j.unop).le⟩
          (T.act (U.2.trans ((Opens.map f).map j.unop).le) (MulOpposite.op r) t) =
        φ.1 ⟨U.1, U.2.trans ((Opens.map f).map j.unop).le⟩
          (T.act U.2 (MulOpposite.op ((R.map j).hom r)) t)
      rw [← T.act_map_right j.unop U.2 r t]
      rfl)

variable {N}

/-- Two sections of `Hom_S(T, N)` agree if they agree on every open. -/
lemma homSections_ext {φ ψ : T.homSections N V}
    (h : ∀ (U : Inside f V) t, φ.1 U t = ψ.1 U t) : φ = ψ :=
  Subtype.ext (funext fun U => LinearMap.ext (h U))

/-- `T ↦ Hom_S(T, -)` on a morphism. -/
def homMap (g : N ⟶ N') : T.homObj N ⟶ T.homObj N' :=
  PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun φ : T.homSections N V.unop => (⟨fun U => (g.app (op U.1)).hom.comp (φ.1 U),
          fun U U' i t => by
            simp only [LinearMap.comp_apply, φ.2 U U' i t]
            exact PresheafOfModules.naturality_apply g i.op _⟩ : T.homSections N' V.unop))
        fun φ ψ => Subtype.ext (funext fun U => LinearMap.comp_add _ _ _))
      naturality := fun _ _ _ => rfl }
    fun _ _ _ => rfl

/-- The functor `N ↦ Hom_S(T, N)`. -/
def hom : PresheafOfModules.{u} S ⥤ PresheafOfModules.{u} R where
  obj N := T.homObj N
  map g := T.homMap g
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M : PresheafOfModules.{u} R}

/-- The section of `Hom_S(T, N)` attached to a map out of `T ⊗ M` and a section of `M`. -/
def curryValue (ψ : T.tensorObj M ⟶ N) (V : Opens Y) (m : M.obj (op V)) : T.homSections N V :=
  ⟨fun U =>
    { toFun := fun t => ψ.app (op U.1) (T.tmul ⟨V, U.2⟩ t m)
      map_add' := fun t t' => by rw [T.add_tmul]; exact map_add _ _ _
      map_smul' := fun s t => by
        rw [← T.smul_tmul]
        exact (ψ.app (op U.1)).hom.map_smul s _ },
    fun U U' i t => by
      change ψ.app (op U'.1) (T.tmul ⟨V, _⟩ (T.res i t) m) = _
      rw [← T.restrict_tmul i ⟨V, U.2⟩ t m]
      exact PresheafOfModules.naturality_apply ψ i.op _⟩

/-- The adjunct of a map out of `T ⊗ M`. -/
def curry (ψ : T.tensorObj M ⟶ N) : M ⟶ T.homObj N :=
  PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun m : M.obj (op V.unop) => T.curryValue ψ V.unop m) fun m m' =>
          T.homSections_ext fun U t => by
            change ψ.app (op U.1) (T.tmul (⟨V.unop, U.2⟩ : Nhds f U.1) t
              (m + m' : M.obj (op V.unop))) = _
            rw [T.tmul_add]
            exact map_add _ _ _)
      naturality := fun V V' j => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
        T.homSections_ext fun U t => by
          change ψ.app (op U.1) (T.tmul (⟨V'.unop, U.2⟩ : Nhds f U.1) t (M.map j m)) =
            ψ.app (op U.1) (T.tmul
              (⟨V.unop, U.2.trans ((Opens.map f).map j.unop).le⟩ : Nhds f U.1) t m)
          exact congrArg _ (T.tmul_map ⟨V.unop, _⟩ (V' := ⟨V'.unop, U.2⟩) j.unop t m)) }
    fun V r m => T.homSections_ext fun U t => by
      change ψ.app (op U.1) (T.tmul (⟨V.unop, U.2⟩ : Nhds f U.1) t (r • m : M.obj (op V.unop))) =
        ψ.app (op U.1) (T.tmul (⟨V.unop, U.2⟩ : Nhds f U.1)
          (T.act U.2 (MulOpposite.op r) t) m)
      exact congrArg _ (T.act_tmul ⟨V.unop, U.2⟩ r t m).symm

/-- The value at `t ⊗ m` of the adjunct of a map into `Hom_S(T, N)`. -/
def uncurryApp (φ : M ⟶ T.homObj N) (U : Opens X) :
    T.TensorObj M U →ₗ[S.obj (op U)] N.obj (op U) :=
  T.lift (RingHom.id _)
    (fun V => AddMonoidHom.mk'
      (fun t => AddMonoidHom.mk'
        (fun m : M.obj (op V.1) => (φ.app (op V.1) m : T.homSections N V.1).1 ⟨U, V.2⟩ t)
        fun m m' => by rw [map_add]; rfl)
      fun t t' => by
        ext m
        exact LinearMap.map_add ((φ.app (op V.1) m : T.homSections N V.1).1 ⟨U, V.2⟩) t t')
    (fun V s t m =>
      LinearMap.map_smul ((φ.app (op V.1) m : T.homSections N V.1).1 ⟨U, V.2⟩) s t)
    (fun V r t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [map_smul]
      rfl)
    (fun V V' j t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [PresheafOfModules.naturality_apply]
      rfl)

@[simp]
lemma uncurryApp_tmul (φ : M ⟶ T.homObj N) {U : Opens X} (V : Nhds f U)
    (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.uncurryApp φ U (T.tmul V t m) = (φ.app (op V.1) m : T.homSections N V.1).1 ⟨U, V.2⟩ t :=
  T.lift_tmul _ _ _ _ _ V t m

/-- The adjunct of a map into `Hom_S(T, N)`. -/
def uncurry (φ : M ⟶ T.homObj N) : T.tensorObj M ⟶ N :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (T.uncurryApp φ U.unop).toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
        change T.uncurryApp φ _ (T.restrict i.unop (T.tmul V t m)) =
          N.map i (T.uncurryApp φ _ (T.tmul V t m))
        rw [restrict_tmul, uncurryApp_tmul, uncurryApp_tmul]
        exact (φ.app (op V.1) m : T.homSections N V.1).2 ⟨_, V.2⟩ ⟨_, _⟩ i.unop t) }
    fun U s x => (T.uncurryApp φ U.unop).map_smul s x

/-- Maps out of `T ⊗ M` are maps into `Hom_S(T, -)`. -/
def tensorHomEquiv (M : PresheafOfModules.{u} R) (N : PresheafOfModules.{u} S) :
    (T.tensorObj M ⟶ N) ≃ (M ⟶ T.homObj N) where
  toFun := T.curry
  invFun := T.uncurry
  left_inv ψ := (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <| funext fun U =>
    AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => T.uncurryApp_tmul (T.curry ψ) V t m)
  right_inv φ := (PresheafOfModules.toPresheaf R).map_injective <| NatTrans.ext <| funext fun V =>
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => T.homSections_ext fun U t =>
      T.uncurryApp_tmul φ ⟨V.unop, U.2⟩ t m)

/-- `T ⊗_{f⁻¹R} f⁻¹(-)` is left adjoint to `Hom_S(T, -)`. -/
def tensorAdjunction : T.tensor ⊣ T.hom :=
  Adjunction.mkOfHomEquiv
    { homEquiv := T.tensorHomEquiv
      homEquiv_naturality_left_symm := fun {M' M N} g (φ : M ⟶ T.homObj N) =>
        (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <| funext fun U =>
          AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
            change T.uncurryApp (g ≫ φ) _ (T.tmul V t m) =
              T.uncurryApp φ _ (T.tensorMapApp g _ (T.tmul V t m))
            rw [tensorMapApp_tmul, uncurryApp_tmul, uncurryApp_tmul]
            rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

instance : T.tensor.IsLeftAdjoint := T.tensorAdjunction.isLeftAdjoint

end ClassicalLanglands.RelativeBimodule
