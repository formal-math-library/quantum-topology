import Canon.AlgebraicGeometry.Perverse.Equivariant
import Canon.Lemmas.ComplementaryLemmas.EquivariantDerived.Principal
import Canon.Lemmas.ComplementaryLemmas.EquivariantDerived.Translations
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Sites.Types
import Canon.Lemmas.ComplementaryLemmas.ScaledLine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Topology.Category.TopCat.Limits.Basic

universe w v u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry.AffineGroupScheme
open scoped TensorProduct

namespace PerverseEquivariantSanity.Mu2

/-- The base field `𝔽₂`. -/
abbrev K₂ : Type := ZMod 2

/-- The character group `ℤ/2` of `μ₂`. -/
abbrev G₂ : Type := Multiplicative (ZMod 2)

/-- `O(μ₂) = 𝔽₂[ℤ/2]`. -/
abbrev A₂ : Type := MonoidAlgebra K₂ G₂

example : HopfAlgebra K₂ A₂ := inferInstance
example : CommRing A₂ := inferInstance

/-- Free `R`-modules `R ⊗ V` (`V` an `𝔽₂`-vector space) with `R`-linear maps, recorded as
`V → R ⊗ W` (the Kleisli presentation, so that base change is strict). -/
structure KCat (R : Type) where
  /-- The underlying vector space `V`. -/
  obj : ModuleCat.{0} K₂

section KCat

variable (R : Type) [CommRing R] [Algebra K₂ R]

/-- The morphisms `V → R ⊗ W` of `KCat R`. -/
abbrev KHom (V W : KCat R) : Type := V.obj →ₗ[K₂] R ⊗[K₂] W.obj

instance : Category.{0} (KCat R) where
  Hom V W := KHom R V W
  id V := TensorProduct.mk K₂ R V.obj 1
  comp f g := ((g : _ →ₗ[K₂] _).liftBaseChange R).restrictScalars K₂ ∘ₗ f
  id_comp f := by ext v; simp
  comp_id f := by
    ext v
    change ((TensorProduct.mk K₂ R _ 1).liftBaseChange R) (f v) = f v
    induction f v using TensorProduct.induction_on with
    | zero => simp
    | tmul r w => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  assoc f g h := by
    ext v
    change ((h : _ →ₗ[K₂] _).liftBaseChange R) (((g : _ →ₗ[K₂] _).liftBaseChange R) (f v)) =
      (((h : _ →ₗ[K₂] _).liftBaseChange R).restrictScalars K₂ ∘ₗ g).liftBaseChange R (f v)
    induction f v using TensorProduct.induction_on with
    | zero => simp
    | tmul r w => simp
    | add x y hx hy => simp only [map_add, hx, hy]

/-- A morphism of `KCat R` as a linear map `V → R ⊗ W`. -/
abbrev toL {V W : KCat R} (f : V ⟶ W) : KHom R V W := f

instance : Preadditive (KCat R) where
  homGroup V W := inferInstanceAs (AddCommGroup (KHom R V W))
  add_comp _ _ _ f f' g := LinearMap.comp_add (toL R f) (toL R f') _
  comp_add _ _ _ f g g' := by
    change ((toL R g + toL R g').liftBaseChange R).restrictScalars K₂ ∘ₗ toL R f =
      ((toL R g).liftBaseChange R).restrictScalars K₂ ∘ₗ toL R f +
        ((toL R g').liftBaseChange R).restrictScalars K₂ ∘ₗ toL R f
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.restrictScalars_apply]
    induction toL R f v using TensorProduct.induction_on with
    | zero => simp
    | tmul r w => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel

theorem kcat_comp_apply {U V W : KCat R} (f : U ⟶ V) (g : V ⟶ W) (x : U.obj) :
    toL R (f ≫ g) x = (toL R g).liftBaseChange R (toL R f x) := rfl

variable {R} {R' : Type} [CommRing R'] [Algebra K₂ R']

/-- Base change `f^*` along `f : R → R'`, `R ⊗ W ↦ R' ⊗ W`. -/
def kMap (f : R →ₐ[K₂] R') : KCat R ⥤ KCat R' where
  obj V := ⟨V.obj⟩
  map {V W} φ := show KHom R' ⟨V.obj⟩ ⟨W.obj⟩ from f.toLinearMap.rTensor _ ∘ₗ (toL R φ)
  map_id V := LinearMap.ext fun v => by
    change f.toLinearMap.rTensor _ ((1 : R) ⊗ₜ v) = (1 : R') ⊗ₜ v
    simp
  map_comp φ ψ := LinearMap.ext fun v => by
    change f.toLinearMap.rTensor _ ((toL R ψ).liftBaseChange R ((toL R φ) v)) =
      (f.toLinearMap.rTensor _ ∘ₗ (toL R ψ)).liftBaseChange R'
        (f.toLinearMap.rTensor _ ((toL R φ) v))
    induction (toL R φ) v using TensorProduct.induction_on with
    | zero => simp
    | tmul r w =>
      simp only [LinearMap.liftBaseChange_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
      induction (toL R ψ) w using TensorProduct.induction_on with
      | zero => simp
      | tmul s u => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]

instance (f : R →ₐ[K₂] R') : (kMap f).Additive where
  map_add {V W} φ ψ := LinearMap.comp_add (toL R φ) (toL R ψ) _

theorem kMap_map_apply (f : R →ₐ[K₂] R') {V W : KCat R} (φ : V ⟶ W) (v : V.obj) :
    toL R' ((kMap f).map φ) v = f.toLinearMap.rTensor _ (toL R φ v) := rfl

end KCat

/-- The strict family `R ↦ KCat R` of free `R`-modules `R ⊗ V` (`QCoh_{Spec R} ⊗ Vect`
on extended modules), `f^*` applying `f` to the `R`-coordinate. -/
def kFamily : CommAlgCat.{0} K₂ ⥤ Cat.{0, 1} where
  obj R := Cat.of (KCat R)
  map f := (kMap f.hom).toCatHom
  map_id R := Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ φ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine LinearMap.ext fun v => ?_
    change (LinearMap.rTensor _ (AlgHom.id K₂ R).toLinearMap) (toL R φ v) = toL R φ v
    simp))
  map_comp f g := Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ φ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine LinearMap.ext fun v => ?_
    change LinearMap.rTensor _ (g.hom.comp f.hom).toLinearMap (toL _ φ v) =
      LinearMap.rTensor _ g.hom.toLinearMap (LinearMap.rTensor _ f.hom.toLinearMap (toL _ φ v))
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    rfl))

instance : Preadditive (kFamily.obj (pt K₂)) := inferInstanceAs (Preadditive (KCat K₂))

/-- `B = O(pt × μ₂ × μ₂)`. -/
abbrev B₂ : Type := (K₂ ⊗[K₂] A₂) ⊗[K₂] A₂

theorem lBC_mk_one {R : Type} [CommRing R] [Algebra K₂ R] (V : Type) [AddCommGroup V]
    [Module K₂ V] (x : R ⊗[K₂] V) : (TensorProduct.mk K₂ R V 1).liftBaseChange R x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r w => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lBC_comp_mk_one {R : Type} [CommRing R] [Algebra K₂ R] {V W : Type} [AddCommGroup V]
    [Module K₂ V] [AddCommGroup W] [Module K₂ W] (P : V →ₗ[K₂] R ⊗[K₂] W) :
    (P.liftBaseChange R).restrictScalars K₂ ∘ₗ TensorProduct.mk K₂ R V 1 = P :=
  LinearMap.ext fun v => by simp

theorem kMap_kMap {R R' R'' : Type} [CommRing R] [Algebra K₂ R] [CommRing R'] [Algebra K₂ R']
    [CommRing R''] [Algebra K₂ R''] (f : R →ₐ[K₂] R') (g : R' →ₐ[K₂] R'') {V W : KCat R}
    (φ : V ⟶ W) : (kMap g).map ((kMap f).map φ) = (kMap (g.comp f)).map φ := by
  refine LinearMap.ext fun v => ?_
  change g.toLinearMap.rTensor _ (f.toLinearMap.rTensor _ (toL R φ v)) =
    (g.comp f).toLinearMap.rTensor _ (toL R φ v)
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl

theorem kFamily_map_map {R R' R'' : CommAlgCat.{0} K₂} (f : R ⟶ R') (g : R' ⟶ R'')
    {V W : kFamily.obj R} (φ : V ⟶ W) :
    (kFamily.map g).toFunctor.map ((kFamily.map f).toFunctor.map φ) =
      (kFamily.map (f ≫ g)).toFunctor.map φ :=
  kMap_kMap f.hom g.hom φ

theorem kFamily_map_congr {R R' : CommAlgCat.{0} K₂} {f g : R ⟶ R'} (h : f = g)
    {V W : kFamily.obj R} (φ : V ⟶ W) :
    (kFamily.map f).toFunctor.map φ = (kFamily.map g).toFunctor.map φ := by
  subst h; rfl

theorem kFamily_map_id' {R R' : CommAlgCat.{0} K₂} (f : R ⟶ R') (V : KCat R) :
    (kFamily.map f).toFunctor.map (𝟙 V) = 𝟙 ((kFamily.map f).toFunctor.obj V) :=
  (kMap f.hom).map_id V

theorem kFamily_map_eq_id {R : CommAlgCat.{0} K₂} {f : R ⟶ R} (h : f = 𝟙 R)
    {V W : kFamily.obj R} (φ : V ⟶ W) : (kFamily.map f).toFunctor.map φ = φ := by
  subst h
  refine LinearMap.ext fun v => ?_
  change LinearMap.rTensor _ (AlgHom.id K₂ R).toLinearMap (toL R φ v) = toL R φ v
  simp

/-- The trivial weak action of `μ₂` on `kFamily`, all constraints identities. -/
noncomputable def trivAct : WeakAction K₂ A₂ kFamily where
  act R := tautological K₂ A₂ kFamily R
  baseChange f :=
    { hom := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map]
            erw [Category.comp_id, Category.id_comp]
            exact kFamily_map_congr (WeakAction.comp_projH K₂ A₂ f) φ)
      inv := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map]
            erw [Category.comp_id, Category.id_comp]
            exact (kFamily_map_congr (WeakAction.comp_projH K₂ A₂ f) φ).symm)
      hom_inv_id := NatTrans.ext (funext fun _ => Category.id_comp _)
      inv_hom_id := NatTrans.ext (funext fun _ => Category.id_comp _) }
  unitIso R :=
    { hom := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map, Functor.id_map]
            erw [Category.comp_id, Category.id_comp]
            exact kFamily_map_eq_id (WeakAction.projH_comp_unitSection K₂ A₂ R) φ)
      inv := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map, Functor.id_map]
            erw [Category.comp_id, Category.id_comp]
            exact (kFamily_map_eq_id (WeakAction.projH_comp_unitSection K₂ A₂ R) φ).symm)
      hom_inv_id := NatTrans.ext (funext fun _ => Category.id_comp _)
      inv_hom_id := NatTrans.ext (funext fun _ => Category.id_comp _) }
  assocIso R :=
    { hom := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map]
            erw [Category.comp_id, Category.id_comp]
            exact kFamily_map_congr (WeakAction.projH_comp_projH K₂ A₂ R) φ)
      inv := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map]
            erw [Category.comp_id, Category.id_comp]
            exact (kFamily_map_congr (WeakAction.projH_comp_projH K₂ A₂ R) φ).symm)
      hom_inv_id := NatTrans.ext (funext fun _ => Category.id_comp _)
      inv_hom_id := NatTrans.ext (funext fun _ => Category.id_comp _) }
  baseChange_id _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  baseChange_comp _ _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  unit_natural _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  assoc_natural _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  unit_right _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  unit_left _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  pentagon _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
abbrev TT : Type := prodH K₂ A₂ (pt K₂)
abbrev BB : Type := prodH K₂ A₂ (prodH K₂ A₂ (pt K₂))
/-- `C^{w,μ₂}`. -/
abbrev Wt : Type 1 := trivAct.WeaklyEquivariant
/-- The coaction. -/
abbrev co (X : Wt) : X.obj.obj →ₗ[K₂] TT ⊗[K₂] X.obj.obj := X.iso.hom
abbrev coi (X : Wt) : X.obj.obj →ₗ[K₂] TT ⊗[K₂] X.obj.obj := X.iso.inv

theorem cocycle_apply (X : Wt) (v : X.obj.obj) :
    (multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ (co X v) =
      ((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ ∘ₗ co X).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ (co X v)) := by
  have h := LinearMap.congr_fun X.cocycle v
  change (((TensorProduct.mk K₂ BB X.obj.obj 1).liftBaseChange BB).restrictScalars K₂ ∘ₗ
      ((multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ co X)).liftBaseChange BB
      ((1 : BB) ⊗ₜ v) =
    ((((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ ∘ₗ
      co X).liftBaseChange BB).restrictScalars K₂ ∘ₗ
        TensorProduct.mk K₂ BB X.obj.obj 1).liftBaseChange BB
      ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ (co X v)) at h
  rw [lBC_comp_mk_one, LinearMap.liftBaseChange_tmul, one_smul] at h
  simpa [lBC_mk_one] using h

theorem hom_inv_apply (X : Wt) (v : X.obj.obj) :
    (coi X).liftBaseChange TT (co X v) = 1 ⊗ₜ v :=
  LinearMap.congr_fun X.iso.hom_inv_id v

theorem inv_hom_apply (X : Wt) (v : X.obj.obj) :
    (co X).liftBaseChange TT (coi X v) = 1 ⊗ₜ v :=
  LinearMap.congr_fun X.iso.inv_hom_id v

theorem hom_comm_apply {X Y : Wt} (f : X ⟶ Y) (v : X.obj.obj) :
    (co Y).liftBaseChange TT ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ (toL _ f.hom v)) =
    ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ toL _ f.hom).liftBaseChange TT (co X v) :=
  LinearMap.congr_fun f.comm v

instance : Fintype G₂ := inferInstanceAs (Fintype (ZMod 2))
instance : DecidableEq G₂ := inferInstanceAs (DecidableEq (ZMod 2))

/-- The basis vector `1 ⊗ [h]` of `O(pt × μ₂)`. -/
abbrev eb (h : G₂) : TT := (1 : K₂) ⊗ₜ MonoidAlgebra.single h (1 : K₂)

/-- The coefficient functional of `O(pt × μ₂)` at `h`. -/
def ev (h : G₂) : TT →ₗ[K₂] K₂ :=
  Finsupp.lapply h ∘ₗ (MonoidAlgebra.coeffLinearEquiv K₂).toLinearMap ∘ₗ
    (TensorProduct.lid K₂ A₂).toLinearMap

theorem ev_tmul (h : G₂) (c : K₂) (a : A₂) : ev h (c ⊗ₜ a) = c * a.coeff h := by
  simp [ev]

theorem ev_eb (h h' : G₂) : ev h (eb h') = if h' = h then 1 else 0 := by
  rw [ev_tmul, one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem a_expand (a : A₂) : a = ∑ h, a.coeff h • MonoidAlgebra.single h (1 : K₂) := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

theorem tt_expand (t : TT) : t = ∑ h, ev h t • eb h := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hs ht
  | tmul c a =>
    simp only [ev_tmul, eb]
    change (c : K₂) ⊗ₜ[K₂] (a : A₂) = ∑ h : G₂, ((c : K₂) * a.coeff h) •
      ((1 : K₂) ⊗ₜ[K₂] MonoidAlgebra.single h (1 : K₂))
    calc (c : K₂) ⊗ₜ[K₂] (a : A₂) = (1 : K₂) ⊗ₜ[K₂] ((c : K₂) • a) := by
          rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      _ = (1 : K₂) ⊗ₜ[K₂] ∑ h : G₂, ((c : K₂) * a.coeff h) • MonoidAlgebra.single h (1 : K₂) := by
          conv_lhs => rw [a_expand a]
          rw [Finset.smul_sum]; simp only [smul_smul]
      _ = _ := by rw [TensorProduct.tmul_sum]; simp only [TensorProduct.tmul_smul]

variable (V : Type) [AddCommGroup V] [Module K₂ V]

/-- The coefficient of `[h]` in `O(pt × μ₂) ⊗ V`. -/
def cf (h : G₂) : TT ⊗[K₂] V →ₗ[K₂] V := TensorProduct.lid K₂ V ∘ₗ (ev h).rTensor V

theorem cf_tmul (h : G₂) (t : TT) (v : V) : cf V h (t ⊗ₜ v) = ev h t • v := by
  simp [cf]

theorem expand (x : TT ⊗[K₂] V) : x = ∑ h, eb h ⊗ₜ cf V h x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | tmul t v =>
    simp only [cf_tmul]
    conv_lhs => rw [tt_expand t]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun h _ => (TensorProduct.smul_tmul _ _ _)

theorem multH_eb (h : G₂) :
    (multH K₂ A₂ (pt K₂)).hom (eb h) = (eb h ⊗ₜ MonoidAlgebra.single h (1 : K₂) : BB) := by
  simp [multH, eb, MonoidAlgebra.comul_single]

theorem projH_eb (h : G₂) :
    (projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom (eb h) = (eb h ⊗ₜ (1 : A₂) : BB) := by
  simp [eb]

theorem prodMapH_eb (h : G₂) :
    (prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom (eb h) =
      ((1 : TT) ⊗ₜ MonoidAlgebra.single h (1 : K₂) : BB) := by
  simp [eb, prodMapH]
  rfl

/-- The coefficient functional of `O(pt × μ₂ × μ₂)` at `(a, b)`. -/
def evB (a b : G₂) : BB →ₗ[K₂] K₂ :=
  TensorProduct.lift ((LinearMap.mul K₂ K₂).compl₁₂ (ev a)
    (Finsupp.lapply b ∘ₗ (MonoidAlgebra.coeffLinearEquiv K₂).toLinearMap))

theorem evB_tmul (a b : G₂) (t : TT) (x : A₂) : evB a b (t ⊗ₜ x : BB) = ev a t * x.coeff b := by
  simp [evB]

/-- The coefficient of `[a] ⊗ [b]` in `O(pt × μ₂ × μ₂) ⊗ V`. -/
def cfB (a b : G₂) : BB ⊗[K₂] V →ₗ[K₂] V := TensorProduct.lid K₂ V ∘ₗ (evB a b).rTensor V

theorem cfB_tmul (a b : G₂) (t : TT) (x : A₂) (w : V) :
    cfB V a b ((t ⊗ₜ x : BB) ⊗ₜ w) = (ev a t * x.coeff b) • w := by
  simp only [cfB, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact congrArg (· • w) (evB_tmul a b t x)

theorem E_mul (h h' : G₂) :
    ((eb h ⊗ₜ (1 : A₂) : BB) * ((1 : TT) ⊗ₜ MonoidAlgebra.single h' (1 : K₂) : BB)) =
      (eb h ⊗ₜ MonoidAlgebra.single h' (1 : K₂) : BB) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem cfB_E (a b h h' : G₂) (w : V) :
    cfB V a b ((eb h ⊗ₜ MonoidAlgebra.single h' (1 : K₂) : BB) ⊗ₜ w) =
      if h = a ∧ h' = b then w else 0 := by
  rw [cfB_tmul, ev_eb, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h1 : h = a <;> by_cases h2 : h' = b <;> simp [h1, h2]

section Gen

variable {V : Type} [AddCommGroup V] [Module K₂ V] (φ : V →ₗ[K₂] TT ⊗[K₂] V)

/-- The weight projectors `P_h = (ev_h ⊗ id) ∘ φ` of a coaction `φ`. -/
def Pφ (h : G₂) : V →ₗ[K₂] V := cf V h ∘ₗ φ

theorem φ_expand (v : V) : φ v = ∑ h, eb h ⊗ₜ Pφ φ h v := expand V (φ v)

theorem Pφ_Pφ (hφ : ∀ v, (multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor V (φ v) =
      ((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V ∘ₗ φ).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V (φ v)))
    (a b : G₂) (v : V) : Pφ φ b (Pφ φ a v) = if a = b then Pφ φ a v else 0 := by
  have h := congrArg (cfB V a b) (hφ v)
  rw [φ_expand φ v] at h
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, multH_eb, projH_eb,
    LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, φ_expand φ (Pφ φ _ v),
    prodMapH_eb, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul] at h
  have h2 : (∑ x, cfB V a b ((eb x ⊗ₜ MonoidAlgebra.single x (1 : K₂) : BB) ⊗ₜ Pφ φ x v)) =
      ∑ x, ∑ x₁, cfB V a b (((eb x ⊗ₜ (1 : A₂) : BB) *
        ((1 : TT) ⊗ₜ MonoidAlgebra.single x₁ (1 : K₂) : BB)) ⊗ₜ Pφ φ x₁ (Pφ φ x v)) := h
  have h3 : ∀ x x₁, cfB V a b (((eb x ⊗ₜ (1 : A₂) : BB) *
      ((1 : TT) ⊗ₜ MonoidAlgebra.single x₁ (1 : K₂) : BB)) ⊗ₜ Pφ φ x₁ (Pφ φ x v)) =
      if x = a ∧ x₁ = b then Pφ φ x₁ (Pφ φ x v) else 0 := fun x x₁ => by rw [E_mul, cfB_E]
  rw [Finset.sum_congr rfl fun x _ => cfB_E V a b x x (Pφ φ x v),
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => h3 x x₁] at h2
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)] at h2
  simp only [if_pos rfl, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact h2.symm

theorem one_TT : (1 : TT) = eb 1 := rfl

theorem Pφ_sum (hφ : ∀ v, (multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor V (φ v) =
      ((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V ∘ₗ φ).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V (φ v)))
    (ψ : V →ₗ[K₂] TT ⊗[K₂] V) (hinv : ∀ v, ψ.liftBaseChange TT (φ v) = 1 ⊗ₜ v) (v : V) :
    ∑ h, Pφ φ h v = v := by
  have hS : φ (∑ h, Pφ φ h v) = φ v := by
    rw [φ_expand φ (∑ h, Pφ φ h v), φ_expand φ v]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    simp only [Pφ_Pφ φ hφ, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h1 := hinv (∑ h, Pφ φ h v)
  rw [hS, hinv v] at h1
  have h2 := congrArg (cf V 1) h1
  rw [cf_tmul, cf_tmul, one_TT, ev_eb, if_pos rfl, one_smul, one_smul] at h2
  exact h2.symm

end Gen

theorem lid_expand {W : Type} [AddCommGroup W] [Module K₂ W] (x : K₂ ⊗[K₂] W) :
    x = (1 : K₂) ⊗ₜ TensorProduct.lid K₂ W x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c w => simp [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
  | add x y hx hy => rw [map_add, TensorProduct.tmul_add, ← hx, ← hy]

theorem Pφ_comm {V W : Type} [AddCommGroup V] [Module K₂ V] [AddCommGroup W] [Module K₂ W]
    (φ : V →ₗ[K₂] TT ⊗[K₂] V) (φ' : W →ₗ[K₂] TT ⊗[K₂] W) (f : V →ₗ[K₂] K₂ ⊗[K₂] W)
    (hf : ∀ v, φ'.liftBaseChange TT ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ (f v)) =
      ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ f).liftBaseChange TT (φ v))
    (b : G₂) (v : V) :
    Pφ φ' b (TensorProduct.lid K₂ W (f v)) = TensorProduct.lid K₂ W (f (Pφ φ b v)) := by
  have hp : ∀ w : W, (projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor W ((1 : K₂) ⊗ₜ w) =
      (1 : TT) ⊗ₜ w := fun w => by
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  have h := hf v
  rw [lid_expand (f v), hp, LinearMap.liftBaseChange_tmul, one_smul, φ_expand φ v, map_sum] at h
  simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply] at h
  have h' : φ' (TensorProduct.lid K₂ W (f v)) =
      ∑ h, eb h ⊗ₜ TensorProduct.lid K₂ W (f (Pφ φ h v)) := by
    rw [h]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [lid_expand (f _), hp, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp
  have h2 := congrArg (cf W b) h'
  rw [map_sum] at h2
  simp only [cf_tmul, ev_eb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h2
  exact h2

/-- The weight projectors of `X ∈ C^{w,μ₂}`. -/
abbrev P (X : Wt) (h : G₂) : X.obj.obj →ₗ[K₂] X.obj.obj := Pφ (co X) h

theorem P_P (X : Wt) (a b : G₂) (v : X.obj.obj) :
    P X b (P X a v) = if a = b then P X a v else 0 :=
  Pφ_Pφ (co X) (cocycle_apply X) a b v

theorem P_sum (X : Wt) (v : X.obj.obj) : ∑ h, P X h v = v :=
  Pφ_sum (co X) (cocycle_apply X) (coi X) (hom_inv_apply X) v

/-- The underlying `𝔽₂`-linear map of a morphism of `C^{w,μ₂}`. -/
def homK {X Y : Wt} (f : X ⟶ Y) : X.obj.obj →ₗ[K₂] Y.obj.obj :=
  (TensorProduct.lid K₂ _).toLinearMap ∘ₗ toL _ f.hom

theorem P_homK {X Y : Wt} (f : X ⟶ Y) (h : G₂) (v : X.obj.obj) :
    P Y h (homK f v) = homK f (P X h v) :=
  Pφ_comm (co X) (co Y) (toL _ f.hom) (hom_comm_apply f) h v

theorem comm_of_apply {X Y : Wt} (f : X.obj ⟶ Y.obj)
    (hf : ∀ v, (co Y).liftBaseChange TT ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _
      (toL _ f v)) = ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ toL _ f).liftBaseChange TT
        (co X v)) :
    (trivAct.act (pt K₂)).map f ≫ Y.iso.hom =
      X.iso.hom ≫ (tautological K₂ A₂ kFamily (pt K₂)).map f :=
  LinearMap.ext hf

/-- The ring `𝔽₂^{ℤ/2}` of functions on the character group. -/
abbrev R₂ : Type := G₂ → K₂

section GenMod

variable {V : Type} [AddCommGroup V] [Module K₂ V] (P : G₂ → V →ₗ[K₂] V)

theorem gm_mul (hPP : ∀ a b v, P b (P a v) = if a = b then P a v else 0) (r s : R₂) (v : V) :
    (∑ h, (r * s) h • P h v) = ∑ h, r h • P h (∑ h', s h' • P h' v) := by
  simp only [map_sum, map_smul, hPP, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.mul_apply, mul_smul]

theorem gm_add (r : R₂) (v w : V) :
    (∑ h, r h • P h (v + w)) = (∑ h, r h • P h v) + ∑ h, r h • P h w := by
  simp [Finset.sum_add_distrib]

end GenMod

/-- The underlying type of `X`, as a module over `𝔽₂^{ℤ/2}`. -/
def Carrier (X : Wt) : Type := X.obj.obj

instance (X : Wt) : AddCommGroup (Carrier X) := inferInstanceAs (AddCommGroup X.obj.obj)

instance (X : Wt) : Module R₂ (Carrier X) where
  smul r v := (∑ h, r h • P X h v : X.obj.obj)
  one_smul v := by
    change (∑ h, (1 : R₂) h • P X h v : X.obj.obj) = v
    simp only [Pi.one_apply, one_smul]
    exact P_sum X v
  mul_smul r s v := by
    change (∑ h, (r * s) h • P X h v : X.obj.obj) =
      ∑ h, r h • P X h (∑ h', s h' • P X h' v : X.obj.obj)
    exact gm_mul (P X) (P_P X) r s v
  smul_zero r := by
    change (∑ h, r h • P X h 0 : X.obj.obj) = 0
    simp
  smul_add r v w := by
    change (∑ h, r h • P X h (v + w : X.obj.obj) : X.obj.obj) =
      (∑ h, r h • P X h v : X.obj.obj) + ∑ h, r h • P X h w
    exact gm_add (P X) r v w
  add_smul r s v := by
    change (∑ h, (r + s) h • P X h v : X.obj.obj) =
      (∑ h, r h • P X h v : X.obj.obj) + ∑ h, s h • P X h v
    simp [add_smul, Finset.sum_add_distrib]
  zero_smul v := by
    change (∑ h, (0 : R₂) h • P X h v : X.obj.obj) = 0
    simp

theorem smul_def (X : Wt) (r : R₂) (v : Carrier X) :
    r • v = (∑ h, r h • P X h v : X.obj.obj) := rfl

theorem const_smul (X : Wt) (c : K₂) (v : X.obj.obj) :
    ((fun _ => c) : R₂) • (show Carrier X from v) = (c • v : X.obj.obj) := by
  rw [smul_def, ← Finset.smul_sum]
  exact congrArg (c • ·) (P_sum X v)

theorem single_smul (X : Wt) (h : G₂) (v : Carrier X) :
    (Pi.single h 1 : R₂) • v = P X h v := by
  rw [smul_def]
  simp [Pi.single_apply]
  rfl

/-- A morphism of `C^{w,μ₂}` as an `𝔽₂^{ℤ/2}`-linear map. -/
def homLin {X Y : Wt} (f : X ⟶ Y) : Carrier X →ₗ[R₂] Carrier Y where
  toFun := homK f
  map_add' := map_add (homK f)
  map_smul' r v := by
    change homK f (∑ h, r h • P X h v) = (∑ h, r h • P Y h (homK f v) : Y.obj.obj)
    rw [map_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [map_smul]; exact congrArg _ (P_homK f h v).symm

theorem homK_id (X : Wt) (v : X.obj.obj) : homK (𝟙 X) v = v := by
  change TensorProduct.lid K₂ _ ((1 : K₂) ⊗ₜ v) = v
  simp

theorem homK_comp {X Y Z : Wt} (f : X ⟶ Y) (g : Y ⟶ Z) (v : X.obj.obj) :
    homK (f ≫ g) v = homK g (homK f v) := by
  change TensorProduct.lid K₂ _ ((toL _ g.hom).liftBaseChange _ (toL _ f.hom v)) = _
  rw [lid_expand (toL _ f.hom v), LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- `C^{w,μ₂} → Mod(𝔽₂^{ℤ/2})`, the weight decomposition. -/
def Φ : Wt ⥤ ModuleCat.{0} R₂ where
  obj X := ModuleCat.of R₂ (Carrier X)
  map f := ModuleCat.ofHom (homLin f)
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun v => homK_id X v)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun v => homK_comp f g v)

theorem toL_eq {X Y : Wt} (f : X ⟶ Y) (v : X.obj.obj) : toL _ f.hom v = (1 : K₂) ⊗ₜ homK f v :=
  lid_expand _

instance : Φ.Faithful where
  map_injective {X Y} f g hfg := by
    refine WeakAction.WeaklyEquivariant.Hom.ext (LinearMap.ext fun v => ?_)
    have := congrArg (fun u => u.hom v) hfg
    change toL _ f.hom v = toL _ g.hom v
    rw [toL_eq, toL_eq]
    exact congrArg _ this

/-- An `𝔽₂^{ℤ/2}`-linear map is `𝔽₂`-linear. -/
def linK {X Y : Wt} (g : Carrier X →ₗ[R₂] Carrier Y) : X.obj.obj →ₗ[K₂] Y.obj.obj where
  toFun := g
  map_add' := g.map_add
  map_smul' c v := by
    change g (c • v : X.obj.obj) = (c • (show Y.obj.obj from g v) : Y.obj.obj)
    rw [← const_smul, ← const_smul, map_smul]

theorem comm_gen {V W : Type} [AddCommGroup V] [Module K₂ V] [AddCommGroup W] [Module K₂ W]
    (φ : V →ₗ[K₂] TT ⊗[K₂] V) (φ' : W →ₗ[K₂] TT ⊗[K₂] W) (F : V →ₗ[K₂] W)
    (hF : ∀ h v, Pφ φ' h (F v) = F (Pφ φ h v)) (v : V) :
    φ'.liftBaseChange TT ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _
      ((TensorProduct.mk K₂ K₂ W 1 ∘ₗ F) v)) =
      ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ
        (TensorProduct.mk K₂ K₂ W 1 ∘ₗ F)).liftBaseChange TT (φ v) := by
  have hp : ∀ w : W, (projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor W ((1 : K₂) ⊗ₜ w) =
      (1 : TT) ⊗ₜ w := fun w => by
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [hp, LinearMap.liftBaseChange_tmul, one_smul, φ_expand φ v, map_sum, φ_expand φ']
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, hp, TensorProduct.smul_tmul', smul_eq_mul, mul_one, hF]

/-- The Kleisli morphism of an `𝔽₂^{ℤ/2}`-linear map. -/
def kleisliOf {X Y : Wt} (g : Carrier X →ₗ[R₂] Carrier Y) : X.obj ⟶ Y.obj :=
  (TensorProduct.mk K₂ K₂ _ 1 ∘ₗ linK g : X.obj.obj →ₗ[K₂] K₂ ⊗[K₂] Y.obj.obj)

theorem P_lin {X Y : Wt} (g : Carrier X →ₗ[R₂] Carrier Y) (h : G₂) (v : X.obj.obj) :
    P Y h (linK g v) = linK g (P X h v) :=
  (single_smul Y h (g v)).symm.trans
    ((map_smul g (Pi.single h 1 : R₂) (show Carrier X from v)).symm.trans
      (congrArg g (single_smul X h v)))

theorem kleisliOf_comm {X Y : Wt} (g : Carrier X →ₗ[R₂] Carrier Y) :
    (trivAct.act (pt K₂)).map (kleisliOf g) ≫ Y.iso.hom =
      X.iso.hom ≫ (tautological K₂ A₂ kFamily (pt K₂)).map (kleisliOf g) :=
  comm_of_apply _ (comm_gen (co X) (co Y) (linK g) (P_lin g))

instance : Φ.Full where
  map_surjective {X Y} g := ⟨⟨kleisliOf g.hom, kleisliOf_comm g.hom⟩,
    ModuleCat.hom_ext (LinearMap.ext fun v => by
      change TensorProduct.lid K₂ _ ((1 : K₂) ⊗ₜ (show Y.obj.obj from g.hom v)) = g.hom v
      exact (TensorProduct.lid_tmul _ _).trans (one_smul _ _))⟩

theorem sq_G₂ : ∀ h : G₂, h * h = 1 := by decide

theorem eb_mul (h h' : G₂) : eb h * eb h' = eb (h * h') := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, MonoidAlgebra.single_mul_single, mul_one]

section GenQ

variable {V : Type} [AddCommGroup V] [Module K₂ V] (Q : G₂ → V →ₗ[K₂] V)

/-- The coaction `v ↦ Σ_h [h] ⊗ Q_h v` of a family of weight projectors. -/
def φQ : V →ₗ[K₂] TT ⊗[K₂] V := ∑ h, TensorProduct.mk K₂ TT V (eb h) ∘ₗ Q h

theorem φQ_apply (v : V) : φQ Q v = ∑ h, eb h ⊗ₜ Q h v := by
  simp [φQ, LinearMap.sum_apply]

variable (hQQ : ∀ a b v, Q b (Q a v) = if a = b then Q a v else 0)
include hQQ

theorem Pφ_φQ (h : G₂) (v : V) : Pφ (φQ Q) h v = Q h v := by
  change cf V h (φQ Q v) = _
  rw [φQ_apply, map_sum]
  simp only [cf_tmul, ev_eb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem φQ_inv (hsum : ∀ v, ∑ h, Q h v = v) (v : V) :
    (φQ Q).liftBaseChange TT (φQ Q v) = 1 ⊗ₜ v := by
  rw [φQ_apply, map_sum]
  simp only [LinearMap.liftBaseChange_tmul, φQ_apply, Finset.smul_sum, TensorProduct.smul_tmul',
    smul_eq_mul, eb_mul, hQQ, TensorProduct.tmul_ite, TensorProduct.tmul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, sq_G₂]
  rw [← TensorProduct.tmul_sum, hsum, one_TT]

theorem φQ_cocycle (v : V) : (multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor V (φQ Q v) =
      ((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V ∘ₗ φQ Q).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V (φQ Q v)) := by
  rw [φQ_apply]
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, multH_eb, projH_eb,
    LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, φQ_apply, prodMapH_eb, Finset.smul_sum,
    TensorProduct.smul_tmul', smul_eq_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single h (fun h' _ hh' => by
    rw [hQQ, if_neg (Ne.symm hh'), TensorProduct.tmul_zero]) (by simp), hQQ, if_pos rfl]
  exact (congrArg (· ⊗ₜ[K₂] Q h v) (E_mul h h)).symm

end GenQ

variable (M : ModuleCat.{0} R₂)

/-- `M` as an `𝔽₂`-vector space. -/
abbrev MK : ModuleCat.{0} K₂ := (ModuleCat.restrictScalars (algebraMap K₂ R₂)).obj M

/-- The weight projectors `m ↦ δ_h m` of an `𝔽₂^{ℤ/2}`-module. -/
def QM (h : G₂) : MK M →ₗ[K₂] MK M where
  toFun m := (show M from (Pi.single h 1 : R₂) • (show M from m))
  map_add' _ _ := smul_add _ _ _
  map_smul' c m := by
    simp only [RingHom.id_apply, ModuleCat.restrictScalars.smul_def]
    change (Pi.single h 1 : R₂) • (algebraMap K₂ R₂ c • (show M from m)) =
      algebraMap K₂ R₂ c • ((Pi.single h 1 : R₂) • (show M from m))
    rw [smul_smul, smul_smul, mul_comm]

theorem QM_QM (a b : G₂) (m : MK M) : QM M b (QM M a m) = if a = b then QM M a m else 0 := by
  change (Pi.single b 1 : R₂) • (Pi.single a 1 : R₂) • (show M from m) = _
  rw [smul_smul]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, ← Pi.single_mul, mul_one]; rfl
  · rw [if_neg hab, ← Pi.single_mul_left, Pi.single_apply, if_neg (Ne.symm hab), mul_zero,
      Pi.single_zero, zero_smul]
    rfl

theorem QM_sum (m : MK M) : ∑ h, QM M h m = m := by
  change ∑ h, (Pi.single h 1 : R₂) • (show M from m) = m
  rw [← Finset.sum_smul, Finset.univ_sum_single (fun _ => (1 : K₂))]
  exact one_smul _ _

/-- The weakly `μ₂`-equivariant object of an `𝔽₂^{ℤ/2}`-module. -/
def objM : Wt where
  obj := ⟨MK M⟩
  iso :=
    { hom := φQ (QM M)
      inv := φQ (QM M)
      hom_inv_id := LinearMap.ext fun m => φQ_inv (QM M) (QM_QM M) (QM_sum M) m
      inv_hom_id := LinearMap.ext fun m => φQ_inv (QM M) (QM_QM M) (QM_sum M) m }
  cocycle := LinearMap.ext fun (v : MK M) => by
    change (((TensorProduct.mk K₂ BB (MK M) 1).liftBaseChange BB).restrictScalars K₂ ∘ₗ
        ((multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ φQ (QM M))).liftBaseChange BB
        ((1 : BB) ⊗ₜ v) =
      ((((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ ∘ₗ
        φQ (QM M)).liftBaseChange BB).restrictScalars K₂ ∘ₗ
          TensorProduct.mk K₂ BB (MK M) 1).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ (φQ (QM M) v))
    rw [lBC_comp_mk_one, LinearMap.liftBaseChange_tmul, one_smul]
    simpa [lBC_mk_one] using φQ_cocycle (QM M) (QM_QM M) v

theorem P_objM (h : G₂) (m : MK M) : P (objM M) h m = QM M h m :=
  Pφ_φQ (QM M) (QM_QM M) h m

/-- `Φ (objM M) ≅ M`. -/
def objMIso : Φ.obj (objM M) ≅ M :=
  LinearEquiv.toModuleIso
    { toFun := fun m => (show M from m)
      invFun := fun m => (show Carrier (objM M) from m)
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => by
        rw [smul_def]
        refine (Finset.sum_congr rfl fun h _ => congrArg (r h • ·) (P_objM M h m)).trans ?_
        change (∑ h, algebraMap K₂ R₂ (r h) • (Pi.single h 1 : R₂) • (show M from m)) = _
        rw [← Finset.sum_congr rfl fun h _ => (smul_smul _ _ _).symm, ← Finset.sum_smul]
        congr 1
        funext x
        simp [Finset.sum_apply, Pi.single_apply]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Φ.EssSurj where
  mem_essImage M := ⟨objM M, ⟨objMIso M⟩⟩

instance : Preadditive (kFamily.obj (prodH K₂ A₂ (pt K₂))) :=
  inferInstanceAs (Preadditive (KCat (prodH K₂ A₂ (pt K₂))))

instance : (trivAct.act (pt K₂)).Additive :=
  inferInstanceAs (kMap (projH K₂ A₂ (pt K₂)).hom).Additive

instance : (tautological K₂ A₂ kFamily (pt K₂)).Additive :=
  inferInstanceAs (kMap (projH K₂ A₂ (pt K₂)).hom).Additive

section Hom

variable {X Y : Wt}

instance : Zero (X ⟶ Y) := ⟨⟨0, by
  rw [Functor.map_zero, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]⟩⟩

instance : Add (X ⟶ Y) := ⟨fun f g => ⟨f.hom + g.hom, by
  rw [Functor.map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, f.comm,
    g.comm]⟩⟩

instance : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.hom, by
  rw [Functor.map_neg, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, f.comm]⟩⟩

instance : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.hom - g.hom, by
  rw [Functor.map_sub, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, f.comm,
    g.comm]⟩⟩

instance : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨n • f.hom, by
  rw [Functor.map_nsmul, Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    f.comm]⟩⟩

instance : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨n • f.hom, by
  rw [Functor.map_zsmul, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    f.comm]⟩⟩

end Hom

instance : Preadditive Wt where
  homGroup X Y := Function.Injective.addCommGroup (fun f : X ⟶ Y => f.hom)
    (fun _ _ h => WeakAction.WeaklyEquivariant.Hom.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ f f' g :=
    WeakAction.WeaklyEquivariant.Hom.ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' :=
    WeakAction.WeaklyEquivariant.Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

instance : Φ.IsEquivalence where

instance : HasFiniteProducts Wt :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence Φ⟩

instance : Abelian Wt := abelianOfEquivalence Φ

instance : trivAct.forget.Additive where
  map_add := rfl

/-- The non-trivial character `g ∈ ℤ/2`. -/
abbrev gen : G₂ := Multiplicative.ofAdd 1

/-- `a♯_X`, the action of the generator of `Lie(μ₂)`: the odd-weight projector `P_g`,
read through `C^{w,μ₂} ≌ Mod(𝔽₂^{ℤ/2})` as multiplication by `δ_g`. -/
def obstr : 𝟭 Wt ⟶ 𝟭 Wt where
  app X := Φ.preimage ((Pi.single gen 1 : R₂) • 𝟙 (Φ.obj X))
  naturality X Y f := Φ.map_injective (by
    simp only [Functor.id_map, Functor.map_comp, Functor.map_preimage, Linear.smul_comp,
      Linear.comp_smul]
    erw [Category.comp_id]
    try rfl)

/-- The Kleisli presentation of `Vect_{𝔽₂}` is equivalent to `Mod(𝔽₂)`: `V ↦ V`,
`f ↦ lid ∘ f`. -/
def Ψ : kFamily.obj (pt K₂) ⥤ ModuleCat.{0} K₂ where
  obj V := (show KCat K₂ from V).obj
  map f := ModuleCat.ofHom ((TensorProduct.lid K₂ _).toLinearMap ∘ₗ toL _ f)
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun v => by
    change TensorProduct.lid K₂ _ ((1 : K₂) ⊗ₜ v) = v
    simp)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun v => by
    change TensorProduct.lid K₂ _ ((toL _ g).liftBaseChange _ (toL _ f v)) = _
    rw [lid_expand (toL _ f v), LinearMap.liftBaseChange_tmul, one_smul]
    rfl)

instance : Ψ.Faithful where
  map_injective {V W} f g hfg := LinearMap.ext fun v => by
    have := congrArg (fun u => u.hom v) hfg
    rw [lid_expand (toL _ f v), lid_expand (toL _ g v)]
    exact congrArg _ this

instance : Ψ.Full where
  map_surjective {V W} g :=
    ⟨(TensorProduct.mk K₂ K₂ _ 1 ∘ₗ g.hom : _ →ₗ[K₂] K₂ ⊗[K₂] _),
      ModuleCat.hom_ext (LinearMap.ext fun v => by
        change TensorProduct.lid K₂ _ ((1 : K₂) ⊗ₜ g.hom v) = g.hom v
        exact (TensorProduct.lid_tmul _ _).trans (one_smul _ _))⟩

instance : Ψ.EssSurj where
  mem_essImage M := ⟨(⟨M⟩ : KCat K₂), ⟨Iso.refl _⟩⟩

instance : Ψ.IsEquivalence where

instance : HasFiniteProducts (kFamily.obj (pt K₂)) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence Ψ⟩

instance : Abelian (kFamily.obj (pt K₂)) := abelianOfEquivalence Ψ

section TrivialStrong

variable (V : Type) [AddCommGroup V] [Module K₂ V]

/-- The weight projectors of the trivial (weight `0`) coaction: `Q_1 = id`, `Q_g = 0`. -/
def Q₀ (h : G₂) : V →ₗ[K₂] V := if h = 1 then LinearMap.id else 0

theorem Q₀_Q₀ (a b : G₂) (v : V) : Q₀ V b (Q₀ V a v) = if a = b then Q₀ V a v else 0 := by
  unfold Q₀
  split_ifs <;> simp_all

theorem Q₀_sum (v : V) : ∑ h, Q₀ V h v = v := by
  rw [Fintype.sum_eq_single 1 (fun h hh => by simp [Q₀, hh])]
  simp [Q₀]

end TrivialStrong

/-- `V` with the trivial coaction `v ↦ [1] ⊗ v`, a weakly `μ₂`-equivariant object. -/
def trivObj (V : kFamily.obj (pt K₂)) : Wt where
  obj := V
  iso :=
    { hom := φQ (Q₀ V.obj)
      inv := φQ (Q₀ V.obj)
      hom_inv_id := LinearMap.ext fun m => φQ_inv (Q₀ V.obj) (Q₀_Q₀ _) (Q₀_sum _) m
      inv_hom_id := LinearMap.ext fun m => φQ_inv (Q₀ V.obj) (Q₀_Q₀ _) (Q₀_sum _) m }
  cocycle := LinearMap.ext fun (v : V.obj) => by
    change (((TensorProduct.mk K₂ BB V.obj 1).liftBaseChange BB).restrictScalars K₂ ∘ₗ
        ((multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ φQ (Q₀ V.obj))).liftBaseChange BB
        ((1 : BB) ⊗ₜ v) =
      ((((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ ∘ₗ
        φQ (Q₀ V.obj)).liftBaseChange BB).restrictScalars K₂ ∘ₗ
          TensorProduct.mk K₂ BB V.obj 1).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ (φQ (Q₀ V.obj) v))
    rw [lBC_comp_mk_one, LinearMap.liftBaseChange_tmul, one_smul]
    simpa [lBC_mk_one] using φQ_cocycle (Q₀ V.obj) (Q₀_Q₀ _) v

/-- Inhabitant: the trivialisation `act*_S = p*_S` of the trivial weak action of
`μ₂ = Spec 𝔽₂[ℤ/2]` on the strict family `S ↦ QCoh_S ⊗ Vect_{𝔽₂}` of free modules (Frenkel–Gaitsgory
§20.9), all constraints identities. -/
def trivDatum : WeakAction.TrivialActionDatum trivAct where
  iso _ := Iso.refl _
  baseChange _ _ := by
    dsimp only [Iso.refl_hom, NatTrans.id_app]
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  unit _ _ := by
    dsimp only [Iso.refl_hom, NatTrans.id_app]
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  assoc _ _ := by
    dsimp only [Iso.refl_hom, NatTrans.id_app]
    repeat erw [kFamily_map_id']
    repeat erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _

/-- `trivDatum` is the identity trivialisation (`act*_S = p*_S`, `iso = 𝟙`).
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
theorem isIdentity_trivDatum : trivDatum.IsIdentity := fun _ => ⟨rfl, rfl⟩

/-- The group-like element `1 ⊗ [g]` of `O(S × μ₂)`, the non-trivial character `g` of
`μ₂`. -/
abbrev uGen (R : CommAlgCat.{0} K₂) : prodH K₂ A₂ R :=
  (1 : R) ⊗ₜ[K₂] MonoidAlgebra.single gen (1 : K₂)

/-- `(1 ⊗ [g])² = 1`. Cited by `twistHom_comp_self`. -/
theorem uGen_mul_self (R : CommAlgCat.{0} K₂) : uGen R * uGen R = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, _root_.mul_one,
    _root_.mul_one, sq_G₂]
  rfl

/-- Composing with `v ↦ c ⊗ v` in the Kleisli presentation is multiplication by `c`.
Cited by `twistHom_comp_self` and `twistIso`. -/
theorem lBC_mk {S : Type} [CommRing S] [Algebra K₂ S] {W : Type} [AddCommGroup W] [Module K₂ W]
    (c : S) (x : S ⊗[K₂] W) : (TensorProduct.mk K₂ S W c).liftBaseChange S x = c • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r w => simp [TensorProduct.smul_tmul', mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- Multiplication by `1 ⊗ [g]` on `act*_S V = p*_S V = O(S × μ₂) ⊗ V`. -/
def twistHom (R : CommAlgCat.{0} K₂) (V : kFamily.obj R) :
    (trivAct.act R).obj V ⟶ (tautological K₂ A₂ kFamily R).obj V :=
  show KHom (prodH K₂ A₂ R) ⟨V.obj⟩ ⟨V.obj⟩ from TensorProduct.mk K₂ _ _ (uGen R)

/-- Multiplication by `1 ⊗ [g]` is an involution. Cited by `twistIso`. -/
theorem twistHom_comp_self (R : CommAlgCat.{0} K₂) (V : kFamily.obj R) :
    twistHom R V ≫ twistHom R V = 𝟙 _ := LinearMap.ext fun v => by
  change (TensorProduct.mk K₂ _ _ (uGen R)).liftBaseChange _ (uGen R ⊗ₜ[K₂] v) =
    (1 : prodH K₂ A₂ R) ⊗ₜ v
  rw [lBC_mk, TensorProduct.smul_tmul', smul_eq_mul, uGen_mul_self]

/-- The `[g]`-twisted identification `act*_S ≅ p*_S`, multiplication by `1 ⊗ [g]`. -/
def twistIso (R : CommAlgCat.{0} K₂) : trivAct.act R ≅ tautological K₂ A₂ kFamily R :=
  NatIso.ofComponents
    (fun V => ⟨twistHom R V, twistHom R V, twistHom_comp_self R V, twistHom_comp_self R V⟩)
    (fun {V W} φ => LinearMap.ext fun v => by
      change (TensorProduct.mk K₂ _ _ (uGen R)).liftBaseChange _
          (toL _ ((trivAct.act R).map φ) v) =
        (toL _ ((tautological K₂ A₂ kFamily R).map φ)).liftBaseChange _ (uGen R ⊗ₜ[K₂] v)
      rw [lBC_mk]
      erw [LinearMap.liftBaseChange_tmul]
      rfl)

/-- The trivialisation of `trivAct` twisted by the character `g` of `μ₂` (Frenkel–Gaitsgory
§20.9's excluded case): `act*_S ≅ p*_S` is multiplication by the group-like `1 ⊗ [g]`, which is
compatible with base change, with the unit (`ε([g]) = 1`) and with the associativity constraint
(`Δ[g] = [g] ⊗ [g]`). -/
def twistDatum : WeakAction.TrivialActionDatum trivAct where
  iso := twistIso
  baseChange {R R'} f X := LinearMap.ext fun (v : X.obj) => by
    change (LinearMap.rTensor _ (prodMapH K₂ A₂ f).hom.toLinearMap ∘ₗ
        TensorProduct.mk K₂ _ X.obj (uGen R)).liftBaseChange _ ((1 : prodH K₂ A₂ R') ⊗ₜ v) =
      (TensorProduct.mk K₂ _ X.obj 1).liftBaseChange _ (uGen R' ⊗ₜ v)
    rw [LinearMap.liftBaseChange_tmul, one_smul, lBC_mk_one, LinearMap.comp_apply,
      TensorProduct.mk_apply, LinearMap.rTensor_tmul]
    congr 1
    change f.hom 1 ⊗ₜ[K₂] MonoidAlgebra.single gen (1 : K₂) = _
    rw [map_one]
  unit R X := LinearMap.ext fun (v : X.obj) => by
    change (1 : R) ⊗ₜ v = (TensorProduct.mk K₂ _ X.obj 1).liftBaseChange _
      (LinearMap.rTensor _ (unitSection K₂ A₂ R).hom.toLinearMap (uGen R ⊗ₜ v))
    rw [LinearMap.rTensor_tmul, lBC_mk_one]
    congr 1
    change (1 : R) = Coalgebra.counit (R := K₂) (MonoidAlgebra.single gen (1 : K₂)) • (1 : R)
    rw [MonoidAlgebra.counit_single]
    simp
  assoc R X := LinearMap.ext fun (v : X.obj) => by
    change (LinearMap.rTensor _ (multH K₂ A₂ R).hom.toLinearMap ∘ₗ
        TensorProduct.mk K₂ _ X.obj (uGen R)).liftBaseChange _
          ((1 : prodH K₂ A₂ (prodH K₂ A₂ R)) ⊗ₜ v) =
      ((((TensorProduct.mk K₂ _ X.obj 1).liftBaseChange
        (prodH K₂ A₂ (prodH K₂ A₂ R))).restrictScalars K₂ ∘ₗ
          TensorProduct.mk K₂ _ X.obj (uGen (prodH K₂ A₂ R))).liftBaseChange _)
        (LinearMap.rTensor _ (projH K₂ A₂ (prodH K₂ A₂ R)).hom.toLinearMap (uGen R ⊗ₜ v))
    rw [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply, lBC_mk_one,
      TensorProduct.smul_tmul', smul_eq_mul]
    congr 1
    change (Algebra.TensorProduct.assoc K₂ K₂ K₂ R A₂ A₂).symm
        ((1 : R) ⊗ₜ Coalgebra.comul (R := K₂) (MonoidAlgebra.single gen (1 : K₂))) =
      (uGen R ⊗ₜ[K₂] (1 : A₂)) * uGen (prodH K₂ A₂ R)
    rw [MonoidAlgebra.comul_single]
    simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The `[g]`-twisted trivialisation is not the identity: `IsIdentity` excludes it (its
`act*V ≅ p*V` at `S = pt` sends `1 ∈ 𝔽₂` to `[g] ⊗ 1`, not `[1] ⊗ 1`).
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
theorem not_isIdentity_twistDatum : ¬ twistDatum.IsIdentity := fun hI => by
  obtain ⟨h, hh⟩ := hI (pt K₂)
  have h1 := congrArg (fun e : trivAct.act (pt K₂) ≅ _ =>
    toL TT (e.hom.app (⟨ModuleCat.of K₂ K₂⟩ : KCat K₂)) (1 : K₂)) hh
  change eb gen ⊗ₜ[K₂] (1 : K₂) = (1 : TT) ⊗ₜ[K₂] (1 : K₂) at h1
  have h2 := congrArg (cf K₂ gen) h1
  rw [cf_tmul, cf_tmul, one_TT, ev_eb, ev_eb, if_pos rfl, if_neg (by decide)] at h2
  exact one_ne_zero ((one_smul K₂ (1 : K₂)).symm.trans (h2.trans (zero_smul K₂ _)))

/-- `IsIdentity` excludes something at `μ₂`: some trivialisation of the trivial `μ₂`-action is
not the identity (the one twisted by the character `g`).
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
theorem exists_not_isIdentity :
    ∃ t : WeakAction.TrivialActionDatum trivAct, ¬ t.IsIdentity :=
  ⟨twistDatum, not_isIdentity_twistDatum⟩

/-- Test for `TrivialActionDatum.IsIdentity`: it holds at the identity trivialisation
`trivDatum` and fails at the `[g]`-twisted one.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
theorem isIdentity_test : trivDatum.IsIdentity ∧ ¬ twistDatum.IsIdentity :=
  ⟨isIdentity_trivDatum, not_isIdentity_twistDatum⟩

theorem φQ_Q₀ (V : Type) [AddCommGroup V] [Module K₂ V] :
    φQ (Q₀ V) = TensorProduct.mk K₂ TT V 1 := by
  refine LinearMap.ext fun v => ?_
  rw [φQ_apply, Fintype.sum_eq_single 1 (fun h hh => by simp [Q₀, hh])]
  simp [Q₀, one_TT]

/-- The trivial equivariant structure of `trivDatum` is the weight-`0` coaction `v ↦ [1] ⊗ v`. -/
theorem trivDatum_functor_obj (V : kFamily.obj (pt K₂)) : trivDatum.functor.obj V = trivObj V := by
  have h : (trivDatum.functor.obj V).iso = (trivObj V).iso :=
    Iso.ext ((φQ_Q₀ V.obj).symm)
  change ({ obj := V, iso := _, cocycle := _ } : Wt) = { obj := V, iso := _, cocycle := _ }
  congr

/-- Two weak actions on `kFamily` with the same `act*_S` and the same constraints are
equal (the coherence fields are propositions). Cited by `trivialActionOn_eq_trivAct`. -/
theorem weakAction_ext {a b : WeakAction K₂ A₂ kFamily} (h1 : a.act = b.act)
    (h2 : HEq (@WeakAction.baseChange _ _ _ _ _ _ a) (@WeakAction.baseChange _ _ _ _ _ _ b))
    (h3 : HEq a.unitIso b.unitIso) (h4 : HEq a.assocIso b.assocIso) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

/-- Test for `trivialActionOn`: at `μ₂` acting on `kFamily`, the module's trivial weak action
is the witness `trivAct` (`act*_S = p*_S`, every constraint an identity). -/
theorem trivialActionOn_eq_trivAct : WeakAction.trivialActionOn A₂ kFamily = trivAct := by
  refine weakAction_ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_)
  · funext R R' f
    exact Iso.ext (NatTrans.ext (funext fun X => by
      simp only [WeakAction.trivialActionOn, eqToIso.hom, eqToHom_app]; rfl))
  · funext R
    exact Iso.ext (NatTrans.ext (funext fun X => by
      simp only [WeakAction.trivialActionOn, eqToIso.hom, eqToHom_app]; rfl))
  · funext R
    exact Iso.ext (NatTrans.ext (funext fun X => by
      simp only [WeakAction.trivialActionOn, eqToIso.hom, eqToHom_app]; rfl))

/-- Test for `TrivialActionDatum.refl`: its trivial equivariant structure on `V ∈ Vect_{𝔽₂}` is
the weight-`0` coaction `v ↦ [1] ⊗ v` (a trivialisation twisted by the character of `μ₂` would
give `v ↦ [gen] ⊗ v`). -/
theorem trivialActionDatum_refl_functor_obj_iso (V : kFamily.obj (pt K₂)) :
    (toL TT ((WeakAction.TrivialActionDatum.refl A₂ kFamily).functor.obj V).iso.hom :
      V.obj →ₗ[K₂] TT ⊗[K₂] V.obj) = TensorProduct.mk K₂ TT V.obj 1 :=
  rfl

end PerverseEquivariantSanity.Mu2

end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

noncomputable section

namespace CategoryTheory.ShriekSheafFormalism

section General

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (F : ShriekSheafFormalism C)

/-- MV's normalised equivariance agrees with `act^*M ≅ pr₂^*M`: any `φ` can be corrected by
`pr₂^*` of an automorphism of `M` so that it restricts to the identity on `{1} × X`.
Catalogue: rt-def-equivariant-perverse-sheaf. -/
theorem isUnitalEquivariant_iff (K X : C) [MonObj K] [ModObj K X] (M : F.D X) :
    F.IsUnitalEquivariant K X M ↔ F.IsEquivariant γ[K, X] M := by
  refine ⟨fun ⟨φ, _⟩ => ⟨φ⟩, fun ⟨φ⟩ => ?_⟩
  let e : X ⟶ K ⊗ X := (λ_ X).inv ≫ η[K] ▷ X
  let Rs := F.pullSection e (snd K X) (by simp [e])
  let Ra := F.pullSection e γ[K, X] (by simp [e])
  let g : M ≅ M := (Rs.app M).symm ≪≫ ((F.pull e).mapIso φ).symm ≪≫ Ra.app M
  have h : (F.pull e).map ((F.pull (snd K X)).map g.hom) ≫ Rs.hom.app M = Rs.hom.app M ≫ g.hom :=
    Rs.hom.naturality g.hom
  refine ⟨φ ≪≫ (F.pull (snd K X)).mapIso g, Iso.ext ?_⟩
  change (F.pull e).map (φ.hom ≫ (F.pull (snd K X)).map g.hom) ≫ Rs.hom.app M = Ra.hom.app M
  rw [Functor.map_comp, Category.assoc, h]
  simp only [g, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_inv,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.map_id,
    Category.id_comp]

/-- For the trivial monoid every object is equivariant, so `P_K(X) = P_S(X)`.
Catalogue: rt-def-equivariant-perverse-sheaf. -/
theorem isUnitalEquivariant_tensorUnit (X : C) (M : F.D X) :
    F.IsUnitalEquivariant (𝟙_ C) X M :=
  (isUnitalEquivariant_iff F _ _ M).2
    ⟨eqToIso (by rw [show γ[𝟙_ C, X] = snd (𝟙_ C) X from leftUnitor_hom X])⟩

end General

/-- `f^*` in the model, `φ ↦ φ ∘ f`, as a monoid map. -/
def equivariantModelPull {X Y : Type} (f : X ⟶ Y) : (Y → ℚ) →* (X → ℚ) :=
  MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x)

/-- The trivial shift of the model. -/
def equivariantModelShift (X : Type) : ShiftMkCore (Discrete (X → ℚ)) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on `Type`. -/
abbrev equivariantModel : ShriekSheafFormalism (Type) where
  D X := Discrete (X → ℚ)
  category X := discreteCategory (X → ℚ)
  monoidal X := Discrete.monoidal (X → ℚ)
  hasShift X := hasShiftMk _ _ (equivariantModelShift X)
  pull f := Discrete.monoidalFunctor (equivariantModelPull f)
  pushShriek f := Discrete.functor fun φ => ⟨fun y => ∑ᶠ x ∈ {x | f x = y}, φ x⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullMonoidal f := Discrete.monoidalFunctorMonoidal (equivariantModelPull f)
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (funext fun y => by simp))

/-- `ℤˣ = {±1}` as a monoid object of `Type`. -/
instance monObjUnitsInt : MonObj (ℤˣ : Type) :=
  ((MonTypeEquivalenceMon.inverse).obj (MonCat.of ℤˣ)).mon

/-- `ℤˣ = {±1}` as a group object of `Type` (inverse `t ↦ t⁻¹`). -/
instance grpObjUnitsInt : GrpObj (ℤˣ : Type) where
  inv := ↾(fun t : ℤˣ => t⁻¹)
  left_inv := by
    ext t
    exact congrArg Units.val (inv_mul_cancel t)
  right_inv := by
    ext t
    exact congrArg Units.val (mul_inv_cancel t)

/-- `ℤˣ` acting on itself by multiplication. -/
instance modObjUnitsInt : ModObj (ℤˣ : Type) (ℤˣ : Type) := ModObj.regular _

/-- Approximations of the Borel construction in the category of sets, where the coverings
are the jointly surjective families. -/
abbrev SetApproximation (T Y : Type) [GrpObj T] [ModObj T Y] : Type 1 :=
  BorelApproximation typesGrothendieckTopology T Y

/-- For sets, a map with a section whose translates run through all of `E`, each point once,
is a principal bundle. -/
theorem isPrincipal_of_bijective {T E B : Type} [GrpObj T] [ModObj T E] {q : E ⟶ B} (s : B ⟶ E)
    (hs : Function.Bijective (T ◁ s ≫ γ[T, E])) (hq : (T ◁ s ≫ γ[T, E]) ≫ q = snd T B) :
    ComplementaryLemmas.EquivariantDerived.IsPrincipal typesGrothendieckTopology T q :=
  haveI := (isIso_iff_bijective _).2 hs
  ComplementaryLemmas.EquivariantDerived.isPrincipal_of_section _ s
    (IsPullback.of_horiz_isIso ⟨by rw [hq, Category.comp_id]⟩)

/-- Every approximation is `n`-acyclic in the function-level model: `D(X)` is discrete, so `End(𝟙)`
and `Hom(𝟙, 𝟙[i])` are subsingletons (the model cannot see cohomology).
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem isAcyclic_equivariantModel {T Y : Type} [GrpObj T] [ModObj T Y]
    (A : SetApproximation T Y) : A.IsAcyclic equivariantModel := fun _ =>
  ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨𝟙 _, Subsingleton.elim _ _⟩⟩,
    fun _ _ _ => inferInstance⟩

/-- The skyscraper at `1 ∈ ℤˣ` is not `ℤˣ`-equivariant (`φ` would force `δ₁(-1) = δ₁(1)`).
Catalogue: rt-def-equivariant-perverse-sheaf. -/
theorem not_isUnitalEquivariant_delta :
    ¬ equivariantModel.IsUnitalEquivariant ℤˣ ℤˣ
      (⟨fun x => if x = 1 then 1 else 0⟩ : Discrete (ℤˣ → ℚ)) := by
  rintro ⟨φ, -⟩
  have h := congrFun (Discrete.eq_of_hom φ.hom) ((-1 : ℤˣ), (1 : ℤˣ))
  change (if (-1 : ℤˣ) * 1 = 1 then (1 : ℚ) else 0) = if (1 : ℤˣ) = 1 then 1 else 0 at h
  simp at h

/-- `γ = pr₂` for the trivial monoid of `Type` (`1 · e = e`). -/
theorem smul_tensorUnit_apply {E : Type} [ModObj (𝟙_ Type) E] (p : 𝟙_ Type ⊗ E) :
    γ[𝟙_ Type, E] p = p.2 :=
  (congrArg (fun h => h p) (ModObj.one_smul (M := 𝟙_ Type) E)).trans rfl

/-- For the trivial monoid the diagonal action `T × E × Y → E × Y` is the projection. -/
theorem diag_tensorUnit (E Y : Type) [ModObj (𝟙_ Type) E] [ModObj (𝟙_ Type) Y] :
    lift (lift (fst _ _) (snd _ _ ≫ fst E Y) ≫ γ[𝟙_ Type, E])
      (lift (fst _ _) (snd _ _ ≫ snd E Y) ≫ γ[𝟙_ Type, Y]) = snd (𝟙_ Type) (E ⊗ Y) := by
  ext p
  · exact smul_tensorUnit_apply _
  · exact smul_tensorUnit_apply _

/-- For the trivial monoid every `π_n` is an isomorphism `ET_n × Y ≅ YT_n`. -/
theorem isIso_quot_tensorUnit {Y : Type} (A : SetApproximation (𝟙_ Type) Y) (n : ℕ) :
    IsIso (A.quot n) :=
  Limits.isIso_colimit_cocone_parallelPair_of_eq (@diag_tensorUnit _ _ (A.mod n) _)
    (A.isQuotient n)

/-- The approximation of `E𝟙 ×_𝟙 Y` for the trivial group: `ET_n = pt`, `YT_n = Y`. -/
def trivialApprox (Y : Type) : SetApproximation (𝟙_ Type) Y where
  E _ := 𝟙_ Type
  BT _ := 𝟙_ Type
  proj _ := 𝟙 _
  isPrincipal _ := isPrincipal_of_bijective (𝟙 _)
    ⟨fun _ _ _ => Prod.ext (Subsingleton.elim (α := PUnit) _ _)
      (Subsingleton.elim (α := PUnit) _ _),
      fun b => ⟨(b, b), Subsingleton.elim (α := PUnit) _ _⟩⟩ rfl
  base := 𝟙 _
  YT _ := Y
  quot _ := snd _ _
  isBalanced _ := by ext; rfl
  isQuotient _ := IsSplitCoequalizer.isCoequalizer
    { rightSection := lift (toUnit Y) (𝟙 Y)
      leftSection := lift (toUnit _) (𝟙 _)
      condition := by ext; rfl
      rightSection_π := by ext; rfl
      leftSection_bottom := by ext; rfl
      leftSection_top := by ext; rfl }
  eIncl _ := 𝟙 _
  eIncl_equivariant _ := rfl
  incl _ := 𝟙 _
  comm _ := rfl

section Trivial

variable {Y : Type} (A : SetApproximation (𝟙_ Type) Y) {hA : A.IsAcyclic equivariantModel}

/-- `MT_n = (π_n⁻¹ ≫ pr₂)^*M`, the equivariant complex of `M` for the trivial group. -/
def trivialComplex (M : equivariantModel.D Y) : equivariantModel.EquivariantComplex A hA :=
  have := isIso_quot_tensorUnit A
  { obj := M
    objT n := ⟨fun x => M.as (snd _ Y (inv (A.quot n) x))⟩
    transIso n := eqToIso (Discrete.ext (funext fun x => by
      obtain ⟨p, rfl⟩ : ∃ p, A.quot n p = x := ⟨inv (A.quot n) x, by simp⟩
      change M.as (snd _ Y (inv (A.quot n) (A.quot n p))) =
        M.as (snd _ Y (inv (A.quot (n + 1)) (A.incl n (A.quot n p))))
      have hc : A.incl n (A.quot n p) = A.quot (n + 1) ((A.eIncl n ▷ Y) p) :=
        congrArg (fun h => h p) (A.comm n)
      rw [hc]
      simp
      rfl))
    quotIso n := eqToIso (Discrete.ext (funext fun p => by
      change M.as (snd _ Y p) = M.as (snd _ Y (inv (A.quot n) (A.quot n p)))
      simp))
    compat _ := Iso.ext (Subsingleton.elim _ _) }

/-- Over the trivial group, `MT_n` is determined by `M`. -/
theorem objT_eq_of_obj_eq {K L : equivariantModel.EquivariantComplex A hA} (h : K.obj = L.obj)
    (n : ℕ) : K.objT n = L.objT n := by
  have := isIso_quot_tensorUnit A
  refine Discrete.ext (funext fun x => ?_)
  obtain ⟨p, rfl⟩ : ∃ p, A.quot n p = x := ⟨inv (A.quot n) x, by simp⟩
  have hK := congrFun (Discrete.eq_of_hom (K.quotIso n).hom) p
  have hL := congrFun (Discrete.eq_of_hom (L.quotIso n).hom) p
  exact hK.symm.trans ((congrArg (fun M : equivariantModel.D Y => M.as (snd _ Y p)) h).trans hL)

/-- For the trivial group and EVERY approximation, `D_T(Y) → D(Y)` is an equivalence
(here with `D(Y)` the function-level model): `D_T(Y) = D(Y)`.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem forget_isEquivalence_tensorUnit :
    (EquivariantComplex.forget equivariantModel A hA).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ _ => EquivariantComplex.Hom.ext (Subsingleton.elim _ _)
    (funext fun _ => Subsingleton.elim _ _)⟩
  full := ⟨fun {_ _} f => ⟨⟨f, fun n => eqToHom (objT_eq_of_obj_eq A
    (Discrete.ext (Discrete.eq_of_hom f)) n),
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, rfl⟩⟩
  essSurj := ⟨fun M => ⟨trivialComplex A M, ⟨Iso.refl _⟩⟩⟩

/-- Exclusion of `ptApprox`-type data: for the trivial group acting on `Bool`, no approximation
has a nonempty `ET_n` and a one-point `YT_n` (`π_n` must be the quotient `ET_n × Bool`).
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem not_subsingleton_yt_tensorUnit (A : SetApproximation (𝟙_ Type) Bool) (n : ℕ)
    (e : A.E n) :
    ¬ Subsingleton (A.YT n) := by
  intro h
  have := isIso_quot_tensorUnit A n
  have h' := congrArg (inv (A.quot n))
    (Subsingleton.elim (A.quot n (e, true)) (A.quot n (e, false)))
  simp only [IsIso.hom_inv_id_apply] at h'
  exact Bool.true_eq_false_eq_False (congrArg (fun q => q.2) h')

end Trivial

/-- The projection `ET × Y → Y` is not balanced for `T = ET = Y = ℤˣ`: it is no quotient
`ET ×_T Y`.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem not_isBalanced_snd : ¬ ModObj.IsBalanced (ℤˣ : Type) (snd (ℤˣ : Type) (ℤˣ : Type)) := by
  intro h
  have h' := congrArg (fun f : (ℤˣ : Type) ⊗ ((ℤˣ : Type) ⊗ (ℤˣ : Type)) ⟶ (ℤˣ : Type) =>
    f (show ℤˣ × (ℤˣ × ℤˣ) from (-1, 1, 1))) h
  change (-1 : ℤˣ) * 1 = 1 at h'
  simp at h'

/-- A `ℤˣ`-action on a type, as a module object of `Type`. -/
abbrev modOfAct (X : Type) (act : ℤˣ → X → X) (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ a b x, act (a * b) x = act a (act b x)) : ModObj (ℤˣ : Type) X where
  smul := ↾fun (p : ℤˣ × X) => act p.1 p.2
  one_smul := by ext p; exact h1 p.2
  mul_smul := by ext p; exact hmul p.1.1 p.1.2 p.2

/-- `ET_n = Fin (n+1) × ℤˣ`, the vertices of the Milnor join `S^n = ℤˣ^{*(n+1)}`, with the
free (antipodal) action on the second factor. -/
instance modObjMilnor (n : ℕ) : ModObj (ℤˣ : Type) (Fin (n + 1) × ℤˣ) :=
  modOfAct _ (fun g p => (p.1, g * p.2)) (fun _ => by simp)
    (fun _ _ _ => Prod.ext rfl (mul_assoc _ _ _))

/-- `ℤˣ = {±1}` acting on `ℤ` by sign. -/
instance modObjSign : ModObj (ℤˣ : Type) ℤ :=
  modOfAct _ (fun g y => g • y) (fun _ => one_smul _ _) (fun _ _ _ => mul_smul _ _ _)

/-- The Bernstein–Lunts approximation of `Eℤˣ ×_{ℤˣ} ℤ` for the sign action: the free
`ℤˣ`-spaces `ET_n = Fin (n+1) × ℤˣ`, the quotients `YT_n = Fin (n+1) × ℤ`,
`π_n((i, g), y) = (i, g⁻¹y)` (split by `(i, z) ↦ ((i, 1), z)`), and the inclusions
`S^n ⊆ S^{n+1}`. -/
def milnorApprox : SetApproximation (ℤˣ : Type) ℤ where
  E n := Fin (n + 1) × ℤˣ
  BT n := Fin (n + 1)
  proj _ := ↾fun (p : Fin _ × ℤˣ) => p.1
  isPrincipal _ := isPrincipal_of_bijective (↾fun i => (i, (1 : ℤˣ)))
    ⟨fun p q h => by
      change (p.2, p.1 * 1) = (q.2, q.1 * 1) at h
      simp only [Prod.mk.injEq, _root_.mul_one] at h
      exact Prod.ext h.2 h.1,
      fun b => ⟨(b.2, b.1), Prod.ext rfl (_root_.mul_one (M := ℤˣ) b.2)⟩⟩ rfl
  base := ↾fun _ => ((0 : Fin 1), (1 : ℤˣ))
  YT n := Fin (n + 1) × ℤ
  quot _ := ↾fun (p : (Fin _ × ℤˣ) × ℤ) => (p.1.1, p.1.2⁻¹ • p.2)
  isBalanced _ := by
    ext ⟨t, ⟨i, g⟩, y⟩
    · rfl
    change ((t * g)⁻¹ • (t • y) : ℤ) = g⁻¹ • y
    rw [smul_smul, mul_inv_rev, inv_mul_cancel_right]
  isQuotient _ := IsSplitCoequalizer.isCoequalizer
    { rightSection := ↾fun (x : Fin _ × ℤ) => ((x.1, (1 : ℤˣ)), x.2)
      leftSection := ↾fun (p : (Fin _ × ℤˣ) × ℤ) => (p.1.2⁻¹, p)
      condition := by
        ext ⟨t, ⟨i, g⟩, y⟩
        · rfl
        change ((t * g)⁻¹ • (t • y) : ℤ) = g⁻¹ • y
        rw [smul_smul, mul_inv_rev, inv_mul_cancel_right]
      rightSection_π := by
        ext ⟨i, z⟩
        · rfl
        change ((1 : ℤˣ)⁻¹ • z : ℤ) = z
        rw [inv_one, one_smul]
      leftSection_bottom := rfl
      leftSection_top := by
        ext ⟨⟨i, g⟩, y⟩
        all_goals first
          | rfl
          | exact congrArg Units.val (inv_mul_cancel g) }
  eIncl _ := ↾fun (p : Fin _ × ℤˣ) => (p.1.castSucc, p.2)
  eIncl_equivariant _ := rfl
  incl _ := ↾fun (p : Fin _ × ℤ) => (p.1.castSucc, p.2)
  comm _ := rfl

/-- Over `milnorApprox` the odd function `y ↦ y` on `ℤ` underlies no `ℤˣ`-equivariant complex
(`ψ_0` forces `M(y) = M(-y)`).
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem not_exists_equivariantComplex_milnor_id :
    ¬ ∃ K : equivariantModel.EquivariantComplex milnorApprox
      (isAcyclic_equivariantModel milnorApprox),
      K.obj = (⟨fun y => (y : ℚ)⟩ : Discrete (ℤ → ℚ)) := by
  rintro ⟨K, hK⟩
  have h := Discrete.eq_of_hom (K.quotIso 0).hom
  have h1 := congrFun h (((0 : Fin 1), (1 : ℤˣ)), (1 : ℤ))
  have h2 := congrFun h (((0 : Fin 1), (-1 : ℤˣ)), (-1 : ℤ))
  rw [hK] at h1 h2
  change ((1 : ℤ) : ℚ) = (K.objT 0).as (0, (1 : ℤˣ)⁻¹ • (1 : ℤ)) at h1
  change ((-1 : ℤ) : ℚ) = (K.objT 0).as (0, (-1 : ℤˣ)⁻¹ • (-1 : ℤ)) at h2
  have e : ((-1 : ℤˣ)⁻¹ • (-1 : ℤ)) = (1 : ℤˣ)⁻¹ • (1 : ℤ) := by decide
  rw [e, ← h1] at h2
  norm_num at h2

/-- Over EVERY approximation of `ℤˣ` acting on `ℤ` by sign, the odd function `y ↦ y` underlies no
`ℤˣ`-equivariant complex: with the base point `e ∈ ET_0`, `π_0(-e, -y) = π_0(e, y)` and `ψ_0` force
`M(-y) = M(y)` (without the base point `ET_n = ∅` is admitted, and over it every `M` is
equivariant).
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem not_exists_equivariantComplex_id (A : SetApproximation (ℤˣ : Type) ℤ)
    {hA : A.IsAcyclic equivariantModel} :
    ¬ ∃ K : equivariantModel.EquivariantComplex A hA,
      K.obj = (⟨fun y => (y : ℚ)⟩ : Discrete (ℤ → ℚ)) := by
  rintro ⟨K, hK⟩
  let e : A.E 0 := A.base PUnit.unit
  have hb := congrArg (fun f => f ((-1 : ℤˣ), (e, (1 : ℤ)))) (A.isBalanced 0)
  change A.quot 0 (γ[(ℤˣ : Type), A.E 0] ((-1 : ℤˣ), e), (-1 : ℤˣ) • (1 : ℤ)) =
    A.quot 0 (e, 1) at hb
  have h := Discrete.eq_of_hom (K.quotIso 0).hom
  have h1 := congrFun h (e, (1 : ℤ))
  have h2 := congrFun h (γ[(ℤˣ : Type), A.E 0] ((-1 : ℤˣ), e), (-1 : ℤˣ) • (1 : ℤ))
  rw [hK] at h1 h2
  change ((1 : ℤ) : ℚ) = (K.objT 0).as (A.quot 0 (e, 1)) at h1
  change (((-1 : ℤˣ) • (1 : ℤ) : ℤ) : ℚ) =
    (K.objT 0).as (A.quot 0 (γ[(ℤˣ : Type), A.E 0] ((-1 : ℤˣ), e), (-1 : ℤˣ) • (1 : ℤ))) at h2
  rw [hb, ← h1] at h2
  norm_num at h2

/-- An object of the rescaling model on `X`, a function `X → ℚ`. -/
structure USheaf (X : Type) where
  /-- The underlying function. -/
  f : X → ℚ

/-- A morphism `φ → ψ` of the rescaling model, a unit-valued `c` with `ψ = c · φ`. -/
@[ext]
structure USheaf.Hom {X : Type} (φ ψ : USheaf X) where
  /-- The rescaling. -/
  c : X → ℚˣ
  h : ∀ x, ψ.f x = c x * φ.f x

instance (X : Type) : Category (USheaf X) where
  Hom := USheaf.Hom
  id _ := ⟨1, fun _ => by simp⟩
  comp f g := ⟨g.c * f.c, fun x => by
    simp only [g.h, f.h, Pi.mul_apply, Units.val_mul]; ring⟩
  id_comp _ := USheaf.Hom.ext (mul_one _)
  comp_id _ := USheaf.Hom.ext (one_mul _)
  assoc _ _ _ := USheaf.Hom.ext (mul_assoc _ _ _).symm

namespace USheaf

variable {X : Type}

@[ext]
theorem hom_ext {φ ψ : USheaf X} {f g : φ ⟶ ψ} (h : f.c = g.c) : f = g := USheaf.Hom.ext h

@[simp] theorem id_c (φ : USheaf X) : (𝟙 φ : φ ⟶ φ).c = 1 := rfl

@[simp] theorem comp_c {φ ψ χ : USheaf X} (f : φ ⟶ ψ) (g : ψ ⟶ χ) : (f ≫ g).c = g.c * f.c := rfl

@[simp] theorem eqToHom_c {φ ψ : USheaf X} (h : φ = ψ) : (eqToHom h).c = 1 := by subst h; rfl

/-- The identity rescaling between equal functions. -/
def isoOfEq {φ ψ : USheaf X} (h : φ.f = ψ.f) : φ ≅ ψ where
  hom := ⟨1, fun x => by simp [h]⟩
  inv := ⟨1, fun x => by simp [h]⟩
  hom_inv_id := USheaf.Hom.ext (mul_one _)
  inv_hom_id := USheaf.Hom.ext (mul_one _)

@[simp] theorem isoOfEq_hom_c {φ ψ : USheaf X} (h : φ.f = ψ.f) : (isoOfEq h).hom.c = 1 := rfl

@[simp] theorem isoOfEq_inv_c {φ ψ : USheaf X} (h : φ.f = ψ.f) : (isoOfEq h).inv.c = 1 := rfl

@[simp] theorem inv_c {φ ψ : USheaf X} (e : φ ≅ ψ) : e.inv.c = (e.hom.c)⁻¹ := by
  have := congrArg USheaf.Hom.c e.hom_inv_id
  exact (eq_inv_of_mul_eq_one_left this).trans rfl

instance : MonoidalCategory (USheaf X) where
  tensorObj φ ψ := ⟨φ.f * ψ.f⟩
  whiskerLeft φ _ _ g := ⟨g.c, fun x => by simp [g.h]; ring⟩
  whiskerRight f ψ := ⟨f.c, fun x => by simp [f.h]; ring⟩
  tensorHom f g := ⟨f.c * g.c, fun x => by simp [f.h, g.h]; ring⟩
  tensorUnit := ⟨1⟩
  associator _ _ _ := isoOfEq (mul_assoc _ _ _)
  leftUnitor _ := isoOfEq (one_mul _)
  rightUnitor _ := isoOfEq (mul_one _)
  tensorHom_def _ _ := USheaf.Hom.ext (mul_comm _ _)
  id_tensorHom_id _ _ := USheaf.Hom.ext (mul_one _)
  tensorHom_comp_tensorHom _ _ _ _ := USheaf.Hom.ext (by
    change (_ * _) * (_ * _) = (_ * _) * (_ * _)
    ac_rfl)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := USheaf.Hom.ext (by
    change 1 * (_ * _ * _) = (_ * (_ * _)) * 1
    rw [_root_.one_mul, _root_.mul_one, _root_.mul_assoc])
  leftUnitor_naturality _ := USheaf.Hom.ext (by
    change 1 * _ = _ * 1
    simp only [_root_.one_mul, _root_.mul_one])
  rightUnitor_naturality _ := USheaf.Hom.ext (by
    change 1 * _ = _ * 1
    simp only [_root_.one_mul, _root_.mul_one])
  pentagon _ _ _ _ := by ext; simp
  triangle _ _ := by ext; simp

@[simp] theorem associator_hom_c (φ ψ χ : USheaf X) : (α_ φ ψ χ).hom.c = 1 := rfl
@[simp] theorem leftUnitor_hom_c (φ : USheaf X) : (λ_ φ).hom.c = 1 := rfl
@[simp] theorem rightUnitor_hom_c (φ : USheaf X) : (ρ_ φ).hom.c = 1 := rfl
@[simp] theorem whiskerLeft_c (φ : USheaf X) {ψ χ : USheaf X} (g : ψ ⟶ χ) : (φ ◁ g).c = g.c := rfl
@[simp] theorem whiskerRight_c {φ ψ : USheaf X} (g : φ ⟶ ψ) (χ : USheaf X) : (g ▷ χ).c = g.c :=
  rfl

/-- The trivial shift of the rescaling model. -/
def shiftCore (X : Type) : ShiftMkCore (USheaf X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := by ext; simp
  zero_add_hom_app _ _ := by ext; simp
  add_zero_hom_app _ _ := by ext; simp

instance (X : Type) : HasShift (USheaf X) ℤ := hasShiftMk _ _ (shiftCore X)

/-- `f^*` in the rescaling model, precomposition. -/
@[simps]
def pull {X Y : Type} (f : X ⟶ Y) : USheaf Y ⥤ USheaf X where
  obj φ := ⟨fun x => φ.f (f x)⟩
  map g := ⟨fun x => g.c (f x), fun x => g.h (f x)⟩

instance {X Y : Type} (f : X ⟶ Y) : (pull f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfEq rfl
      μIso := fun _ _ => isoOfEq rfl
      μIso_hom_natural_left := fun _ _ => USheaf.Hom.ext (mul_comm _ _)
      μIso_hom_natural_right := fun _ _ => USheaf.Hom.ext (mul_comm _ _)
      associativity := fun _ _ _ => by ext; simp [isoOfEq]
      left_unitality := fun _ => by ext; simp [isoOfEq]
      right_unitality := fun _ => by ext; simp [isoOfEq] }

open Classical in
/-- `f_!` in the rescaling model, restriction to the points with exactly one preimage. -/
def pushShriek {X Y : Type} (f : X ⟶ Y) : USheaf X ⥤ USheaf Y where
  obj φ := ⟨fun y => if h : ∃! x, f x = y then φ.f h.exists.choose else 0⟩
  map g := ⟨fun y => if h : ∃! x, f x = y then g.c h.exists.choose else 1, fun y => by
    by_cases h : ∃! x, f x = y <;> simp [h, g.h]⟩
  map_id _ := USheaf.Hom.ext (funext fun y => by
    by_cases h : ∃! x, f x = y <;> simp [h])
  map_comp _ _ := USheaf.Hom.ext (funext fun y => by
    by_cases h : ∃! x, f x = y <;> simp [h])

theorem pushShriek_id_obj (φ : USheaf X) : ((pushShriek (𝟙 X)).obj φ).f = φ.f := by
  classical
  funext y
  have hy : ∃! x, (𝟙 X : X ⟶ X) x = y := ⟨y, rfl, fun _ h => h⟩
  dsimp only [pushShriek]
  rw [dif_pos hy]
  exact congrArg φ.f hy.exists.choose_spec

theorem pushShriek_id_map {φ ψ : USheaf X} (g : φ ⟶ ψ) : ((pushShriek (𝟙 X)).map g).c = g.c := by
  classical
  funext y
  have hy : ∃! x, (𝟙 X : X ⟶ X) x = y := ⟨y, rfl, fun _ h => h⟩
  dsimp only [pushShriek]
  rw [dif_pos hy]
  exact congrArg g.c hy.exists.choose_spec

end USheaf

open USheaf in
/-- The rescaling model of a sheaf formalism on `Type`, a non-discrete one: `D(X)` has the
functions `X → ℚ` as objects and the unit rescalings `ψ = c · φ` as morphisms (so an object
vanishing at `x` has the automorphisms `c(x) ∈ ℚˣ` there), `f^*` precomposes. -/
abbrev unitsModel : ShriekSheafFormalism (Type) where
  D X := USheaf X
  pull f := USheaf.pull f
  pushShriek f := USheaf.pushShriek f
  pullId _ := NatIso.ofComponents (fun _ => isoOfEq rfl) fun _ => USheaf.Hom.ext (mul_comm _ _)
  pullComp _ _ := NatIso.ofComponents (fun _ => isoOfEq rfl) fun _ => USheaf.Hom.ext (mul_comm _ _)
  pushShriekId _ := NatIso.ofComponents (fun φ => isoOfEq (pushShriek_id_obj φ)) fun g =>
    USheaf.Hom.ext (by
      change _ * ((USheaf.pushShriek (𝟙 _)).map g).c = _ * 1
      simp only [pushShriek_id_map, isoOfEq_hom_c, _root_.mul_one, _root_.one_mul]
      rfl)

section UnitsModelLemmas

variable {X Y Z : Type}

@[simp] theorem unitsModel_comp_c {φ ψ χ : unitsModel.D X} (f : φ ⟶ ψ) (g : ψ ⟶ χ) :
    (f ≫ g).c = g.c * f.c := rfl

@[simp] theorem unitsModel_eqToHom_c {φ ψ : unitsModel.D X} (h : φ = ψ) : (eqToHom h).c = 1 := by
  subst h; rfl

@[simp] theorem unitsModel_pull_map_c (f : X ⟶ Y) {φ ψ : unitsModel.D Y} (g : φ ⟶ ψ) :
    ((unitsModel.pull f).map g).c = fun x => g.c (f x) := rfl

@[simp] theorem unitsModel_pullComp_hom_c (f : X ⟶ Y) (g : Y ⟶ Z) (φ : unitsModel.D Z) :
    ((unitsModel.pullComp f g).hom.app φ).c = 1 := rfl

@[simp] theorem unitsModel_pullComp_inv_c (f : X ⟶ Y) (g : Y ⟶ Z) (φ : unitsModel.D Z) :
    ((unitsModel.pullComp f g).inv.app φ).c = 1 := rfl

@[simp] theorem unitsModel_inv_c {φ ψ : unitsModel.D X} (e : φ ≅ ψ) : e.inv.c = e.hom.c⁻¹ :=
  USheaf.inv_c e

@[simp] theorem unitsModel_isoOfEq_hom_c {φ ψ : unitsModel.D X} (h : φ.f = ψ.f) :
    (Iso.hom (C := unitsModel.D X) (USheaf.isoOfEq h)).c = 1 := rfl

end UnitsModelLemmas

/-- In the rescaling model a morphism between objects equal to `1` is the rescaling `1`
(a rescaling of a nowhere-vanishing function is trivial). -/
theorem unitsModel_subsingleton_hom {X : Type} {φ ψ : unitsModel.D X} (hφ : φ.f = 1)
    (hψ : ψ.f = 1) : Subsingleton (φ ⟶ ψ) :=
  ⟨fun a b => USheaf.Hom.ext (funext fun x => Units.ext (by
    have ha := a.h x
    have hb := b.h x
    simp only [hφ, hψ, Pi.one_apply, _root_.mul_one] at ha hb
    exact ha.symm.trans hb))⟩

/-- Every approximation is `n`-acyclic in the rescaling model: `End(𝟙)` and `Hom(𝟙, 𝟙[i])` are
trivial there (the model cannot see cohomology), so `milnorApprox` is admitted.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem isAcyclic_unitsModel {T Y : Type} [GrpObj T] [ModObj T Y] (A : SetApproximation T Y) :
    A.IsAcyclic unitsModel := fun n =>
  haveI := unitsModel_subsingleton_hom (φ := 𝟙_ (unitsModel.D (𝟙_ Type)))
    (ψ := 𝟙_ (unitsModel.D (𝟙_ Type))) rfl rfl
  haveI := unitsModel_subsingleton_hom (φ := 𝟙_ (unitsModel.D (A.E n)))
    (ψ := 𝟙_ (unitsModel.D (A.E n))) rfl rfl
  ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨𝟙 _, Subsingleton.elim _ _⟩⟩,
    fun _ _ _ => unitsModel_subsingleton_hom rfl rfl⟩

/-- In the rescaling model `compat` has content: for every approximation, `ψ_{n+1}` restricted to
`ET_n × Y` is `π_n^*φ_n ∘ ψ_n` pointwise, `ψ_{n+1}(p) = φ_n(π_n p) · ψ_n(p)` (without `compat`,
the rescalings `ψ_n` of an object vanishing somewhere could be chosen independently).
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem quotIso_succ_unitsModel {T Y : Type} [GrpObj T] [ModObj T Y]
    {A : SetApproximation T Y} {hA : A.IsAcyclic unitsModel}
    (K : unitsModel.EquivariantComplex A hA) (n : ℕ) (p : A.E n ⊗ Y) :
    (K.quotIso (n + 1)).hom.c ((A.eIncl n ▷ Y) p) =
      (K.transIso n).hom.c (A.quot n p) * (K.quotIso n).hom.c p := by
  have h := congrArg (fun e => e.hom.c p) (K.compat n)
  dsimp only at h
  repeat erw [unitsModel_comp_c] at h
  simp only [Pi.mul_apply, Pi.one_apply, _root_.mul_one, _root_.one_mul, Functor.mapIso_hom,
    USheaf.pull_map_c, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Iso.app_hom,
    Iso.app_inv, Iso.symm_hom, eqToIso.hom, USheaf.eqToHom_c, USheaf.isoOfEq_hom_c,
    USheaf.isoOfEq_inv_c, unitsModel_eqToHom_c, unitsModel_isoOfEq_hom_c] at h
  change _ * _ * (1 : ℚˣ) = (1 : ℚˣ) * 1 * _ at h
  rw [_root_.mul_one, _root_.one_mul, _root_.one_mul] at h
  exact h.symm

/-- `y ↦ y²` is even. -/
theorem sq_units_smul (g : ℤˣ) (y : ℤ) : (((g • y : ℤ) : ℚ)) ^ 2 = ((y : ℚ)) ^ 2 := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp

/-- The rescaling `-1` at the points `((i, -1), 0)` of `ET_n × ℤ`, and `1` elsewhere. -/
def sqSign {n : ℕ} (p : milnorApprox.E n ⊗ ℤ) : ℚˣ := if p.2 = 0 ∧ p.1.2 = -1 then -1 else 1

theorem sqSign_mul_self {n : ℕ} (p : milnorApprox.E n ⊗ ℤ) : sqSign p * sqSign p = 1 := by
  unfold sqSign; split_ifs <;> simp

theorem sqSign_spec {n : ℕ} (p : milnorApprox.E n ⊗ ℤ) :
    (((p.1.2⁻¹ • p.2 : ℤ) : ℚ)) ^ 2 = (sqSign p : ℚ) * ((p.2 : ℚ)) ^ 2 := by
  unfold sqSign
  split_ifs with h
  · rw [h.1]; simp
  · rw [sq_units_smul]; simp

/-- Inhabitant: the `ℤˣ`-equivariant complex on `ℤ` (sign action) in the rescaling model given by
the even function `y ↦ y²`, `MT_n(i, z) = z²`, with the non-identity `ψ_n` rescaling by `-1` at the
points `((i, -1), 0)` (where `y²` vanishes). -/
def sqUnitsComplex : unitsModel.EquivariantComplex milnorApprox (isAcyclic_unitsModel _) where
  obj := ⟨fun y => (y : ℚ) ^ 2⟩
  objT _ := ⟨fun x => ((x : Fin _ × ℤ).2 : ℚ) ^ 2⟩
  transIso _ := USheaf.isoOfEq rfl
  quotIso _ :=
    { hom := ⟨sqSign, fun p => sqSign_spec p⟩
      inv := ⟨sqSign, fun p => by
        change ((p.2 : ℚ)) ^ 2 = (sqSign p : ℚ) * (((p.1.2⁻¹ • p.2 : ℤ) : ℚ)) ^ 2
        rw [sqSign_spec, ← _root_.mul_assoc, ← Units.val_mul, sqSign_mul_self, Units.val_one,
          _root_.one_mul]⟩
      hom_inv_id := USheaf.Hom.ext (funext fun p => sqSign_mul_self p)
      inv_hom_id := USheaf.Hom.ext (funext fun p => sqSign_mul_self p) }
  compat _ := Iso.ext (USheaf.Hom.ext (funext fun p => by
    dsimp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom]
    repeat erw [unitsModel_comp_c]
    simp only [Pi.mul_apply, Pi.one_apply, _root_.mul_one, _root_.one_mul, Functor.mapIso_hom,
      USheaf.pull_map_c, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Iso.app_hom,
      Iso.app_inv, Iso.symm_hom, eqToIso.hom, USheaf.eqToHom_c, USheaf.isoOfEq_hom_c,
      USheaf.isoOfEq_inv_c, unitsModel_eqToHom_c, unitsModel_isoOfEq_hom_c]
    change (1 : ℚˣ) * sqSign p * 1 = 1 * 1 * sqSign _
    simp only [_root_.mul_one, _root_.one_mul]
    rfl))

@[simp] theorem sqUnitsComplex_transIso_c (n : ℕ) : (sqUnitsComplex.transIso n).hom.c = 1 := rfl

/-- Inhabitant: a non-identity automorphism of `sqUnitsComplex` in `D_{ℤˣ}(ℤ)`, rescaling by `-1`
at the zeros of `y²` on `ℤ` and of `z²` on every `YT_n`. -/
def sqUnitsAut : EquivariantComplex.Hom sqUnitsComplex sqUnitsComplex where
  hom := ⟨fun y => if y = 0 then -1 else 1, fun y => by
    change ((y : ℚ)) ^ 2 = _ * ((y : ℚ)) ^ 2
    split_ifs with h <;> simp [h]⟩
  homT _ := ⟨fun x => if (x : Fin _ × ℤ).2 = 0 then -1 else 1, fun x => by
    change (((x : Fin _ × ℤ).2 : ℚ)) ^ 2 = _ * (((x : Fin _ × ℤ).2 : ℚ)) ^ 2
    split_ifs with h <;> simp [h]⟩
  comm_trans _ := USheaf.Hom.ext (funext fun _ => by
    repeat erw [unitsModel_comp_c]
    simp only [Pi.mul_apply, Pi.one_apply, _root_.mul_one, _root_.one_mul, USheaf.pull_map_c,
      sqUnitsComplex_transIso_c]
    rfl)
  comm_quot _ := USheaf.Hom.ext (funext fun p => by
    change sqSign p * (if p.2 = 0 then -1 else 1) =
      (if p.1.2⁻¹ • p.2 = 0 then -1 else 1) * sqSign p
    rw [mul_comm]
    simp only [smul_eq_zero_iff_eq])

/-- The structure isomorphisms and the automorphism of the non-discrete witness are not identities.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem sqUnits_nontrivial :
    (sqUnitsComplex.quotIso 0).hom.c (((0 : Fin 1), (-1 : ℤˣ)), (0 : ℤ)) ≠ 1 ∧
      (sqUnitsAut : sqUnitsComplex ⟶ sqUnitsComplex) ≠ 𝟙 sqUnitsComplex := by
  refine ⟨by decide, fun h => ?_⟩
  have := congrArg (fun f : sqUnitsComplex ⟶ sqUnitsComplex => (EquivariantComplex.Hom.hom f).c 0) h
  change (if (0 : ℤ) = 0 then (-1 : ℚˣ) else 1) = 1 at this
  simp at this

/-- Value of `forget` on the non-discrete witness: the even function `y ↦ y²` (not a unit or
fallback object).
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem forget_obj_sqUnitsComplex :
    (EquivariantComplex.forget unitsModel milnorApprox (isAcyclic_unitsModel _)).obj
      sqUnitsComplex = (⟨fun y => (y : ℚ) ^ 2⟩ : USheaf ℤ) :=
  rfl

/-- An object of the locally constant model on `X`, a degree. -/
structure LSheaf (X : Type) where
  /-- The degree. -/
  deg : ℤ

/-- A morphism of the locally constant model, a unit-valued function on `X` between
objects of the same degree (so `End(𝟙_X) = X → ℚˣ` and `Hom(𝟙, 𝟙[i]) = ∅` for `i ≠ 0`). -/
@[ext]
structure LSheaf.Hom {X : Type} (φ ψ : LSheaf X) where
  /-- The rescaling. -/
  c : X → ℚˣ
  h : φ.deg = ψ.deg

instance (X : Type) : Category (LSheaf X) where
  Hom := LSheaf.Hom
  id _ := ⟨1, rfl⟩
  comp f g := ⟨g.c * f.c, f.h.trans g.h⟩
  id_comp _ := LSheaf.Hom.ext (mul_one _)
  comp_id _ := LSheaf.Hom.ext (one_mul _)
  assoc _ _ _ := LSheaf.Hom.ext (mul_assoc _ _ _).symm

namespace LSheaf

variable {X : Type}

@[ext]
theorem hom_ext {φ ψ : LSheaf X} {f g : φ ⟶ ψ} (h : f.c = g.c) : f = g := LSheaf.Hom.ext h

@[simp] theorem id_c (φ : LSheaf X) : (𝟙 φ : φ ⟶ φ).c = 1 := rfl

@[simp] theorem comp_c {φ ψ χ : LSheaf X} (f : φ ⟶ ψ) (g : ψ ⟶ χ) : (f ≫ g).c = g.c * f.c := rfl

@[simp] theorem eqToHom_c {φ ψ : LSheaf X} (h : φ = ψ) : (eqToHom h).c = 1 := by subst h; rfl

/-- The identity rescaling between objects of the same degree. -/
def isoOfEq {φ ψ : LSheaf X} (h : φ.deg = ψ.deg) : φ ≅ ψ where
  hom := ⟨1, h⟩
  inv := ⟨1, h.symm⟩
  hom_inv_id := LSheaf.Hom.ext (mul_one _)
  inv_hom_id := LSheaf.Hom.ext (mul_one _)

@[simp] theorem isoOfEq_hom_c {φ ψ : LSheaf X} (h : φ.deg = ψ.deg) : (isoOfEq h).hom.c = 1 := rfl

@[simp] theorem isoOfEq_inv_c {φ ψ : LSheaf X} (h : φ.deg = ψ.deg) : (isoOfEq h).inv.c = 1 := rfl

instance : MonoidalCategory (LSheaf X) where
  tensorObj φ ψ := ⟨φ.deg + ψ.deg⟩
  whiskerLeft φ _ _ g := ⟨g.c, congrArg (φ.deg + ·) g.h⟩
  whiskerRight f ψ := ⟨f.c, congrArg (· + ψ.deg) f.h⟩
  tensorHom f g := ⟨f.c * g.c, congrArg₂ (· + ·) f.h g.h⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoOfEq (add_assoc _ _ _)
  leftUnitor _ := isoOfEq (zero_add _)
  rightUnitor _ := isoOfEq (add_zero _)
  tensorHom_def _ _ := LSheaf.Hom.ext (mul_comm _ _)
  id_tensorHom_id _ _ := LSheaf.Hom.ext (mul_one _)
  tensorHom_comp_tensorHom _ _ _ _ := LSheaf.Hom.ext (by
    change (_ * _) * (_ * _) = (_ * _) * (_ * _)
    ac_rfl)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := LSheaf.Hom.ext (by
    change 1 * (_ * _ * _) = (_ * (_ * _)) * 1
    rw [_root_.one_mul, _root_.mul_one, _root_.mul_assoc])
  leftUnitor_naturality _ := LSheaf.Hom.ext (by
    change 1 * _ = _ * 1
    simp only [_root_.one_mul, _root_.mul_one])
  rightUnitor_naturality _ := LSheaf.Hom.ext (by
    change 1 * _ = _ * 1
    simp only [_root_.one_mul, _root_.mul_one])
  pentagon _ _ _ _ := by ext; simp
  triangle _ _ := by ext; simp

@[simp] theorem associator_hom_c (φ ψ χ : LSheaf X) : (α_ φ ψ χ).hom.c = 1 := rfl
@[simp] theorem leftUnitor_hom_c (φ : LSheaf X) : (λ_ φ).hom.c = 1 := rfl
@[simp] theorem rightUnitor_hom_c (φ : LSheaf X) : (ρ_ φ).hom.c = 1 := rfl
@[simp] theorem whiskerLeft_c (φ : LSheaf X) {ψ χ : LSheaf X} (g : ψ ⟶ χ) : (φ ◁ g).c = g.c := rfl
@[simp] theorem whiskerRight_c {φ ψ : LSheaf X} (g : φ ⟶ ψ) (χ : LSheaf X) : (g ▷ χ).c = g.c :=
  rfl

/-- The degree shift of the locally constant model. -/
def shiftCore (X : Type) : ShiftMkCore (LSheaf X) ℤ where
  F n :=
    { obj := fun φ => ⟨φ.deg + n⟩
      map := fun g => ⟨g.c, congrArg (· + n) g.h⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  zero := NatIso.ofComponents (fun _ => isoOfEq (add_zero _)) fun _ =>
    LSheaf.Hom.ext (mul_comm _ _)
  add _ _ := NatIso.ofComponents (fun _ => isoOfEq (add_assoc _ _ _).symm) fun _ =>
    LSheaf.Hom.ext (mul_comm _ _)
  assoc_hom_app _ _ _ _ := by ext; simp
  zero_add_hom_app _ _ := by ext; simp
  add_zero_hom_app _ _ := by ext; simp

instance (X : Type) : HasShift (LSheaf X) ℤ := hasShiftMk _ _ (shiftCore X)

/-- `f^*` in the locally constant model, precomposition of the rescalings. -/
@[simps]
def pull {X Y : Type} (f : X ⟶ Y) : LSheaf Y ⥤ LSheaf X where
  obj φ := ⟨φ.deg⟩
  map g := ⟨fun x => g.c (f x), g.h⟩

instance {X Y : Type} (f : X ⟶ Y) : (pull f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfEq rfl
      μIso := fun _ _ => isoOfEq rfl
      μIso_hom_natural_left := fun _ _ => LSheaf.Hom.ext (mul_comm _ _)
      μIso_hom_natural_right := fun _ _ => LSheaf.Hom.ext (mul_comm _ _)
      associativity := fun _ _ _ => by ext; simp [isoOfEq]
      left_unitality := fun _ => by ext; simp [isoOfEq]
      right_unitality := fun _ => by ext; simp [isoOfEq] }

open Classical in
/-- `f_!` in the locally constant model, the rescaling at the point of a one-point fibre. -/
def pushShriek {X Y : Type} (f : X ⟶ Y) : LSheaf X ⥤ LSheaf Y where
  obj φ := ⟨φ.deg⟩
  map g := ⟨fun y => if h : ∃! x, f x = y then g.c h.exists.choose else 1, g.h⟩
  map_id _ := LSheaf.Hom.ext (funext fun y => by
    by_cases h : ∃! x, f x = y <;> simp [h])
  map_comp _ _ := LSheaf.Hom.ext (funext fun y => by
    by_cases h : ∃! x, f x = y <;> simp [h])

theorem pushShriek_id_map {φ ψ : LSheaf X} (g : φ ⟶ ψ) : ((pushShriek (𝟙 X)).map g).c = g.c := by
  classical
  funext y
  have hy : ∃! x, (𝟙 X : X ⟶ X) x = y := ⟨y, rfl, fun _ h => h⟩
  dsimp only [pushShriek]
  rw [dif_pos hy]
  exact congrArg g.c hy.exists.choose_spec

end LSheaf

open LSheaf in
/-- The locally constant model of a sheaf formalism on `Type`: `D(X)` has one object in
each degree, with the unit-valued functions on `X` as automorphisms, so `End(𝟙_X) = X → ℚˣ` (the
units of `H^0(X)` of a discrete `X`: it detects `π_0`) and `Hom(𝟙, 𝟙[i]) = ∅` for `i ≠ 0`. -/
abbrev locallyConstantModel : ShriekSheafFormalism (Type) where
  D X := LSheaf X
  pull f := LSheaf.pull f
  pushShriek f := LSheaf.pushShriek f
  pullId _ := NatIso.ofComponents (fun _ => isoOfEq rfl) fun _ => LSheaf.Hom.ext (mul_comm _ _)
  pullComp _ _ := NatIso.ofComponents (fun _ => isoOfEq rfl) fun _ => LSheaf.Hom.ext (mul_comm _ _)
  pushShriekId _ := NatIso.ofComponents (fun _ => isoOfEq rfl) fun g =>
    LSheaf.Hom.ext (by
      change _ * ((LSheaf.pushShriek (𝟙 _)).map g).c = _ * 1
      rw [pushShriek_id_map]
      exact mul_comm _ _)

/-- The regular approximation of `Eℤˣ ×_{ℤˣ} ℤ` for the sign action: `ET_n = ℤˣ` acting
on itself (free, pointed) for every `n`, `YT_n = ℤ`, `π_n(g, y) = g⁻¹y`. A `BorelApproximation`,
but `ET_n = ℤˣ` has two components. -/
def regularApprox : SetApproximation (ℤˣ : Type) ℤ where
  E _ := (ℤˣ : Type)
  BT _ := 𝟙_ Type
  proj _ := toUnit _
  isPrincipal _ := isPrincipal_of_bijective (↾fun _ => (1 : ℤˣ))
    ⟨fun p q h => by
      change p.1 * 1 = q.1 * 1 at h
      exact Prod.ext (mul_right_cancel h) (Subsingleton.elim (α := PUnit) _ _),
      fun b => ⟨(b, PUnit.unit), _root_.mul_one (M := ℤˣ) b⟩⟩ rfl
  base := ↾fun _ => (1 : ℤˣ)
  YT _ := ℤ
  quot _ := ↾fun (p : ℤˣ × ℤ) => p.1⁻¹ • p.2
  isBalanced _ := by
    ext ⟨t, g, y⟩
    change ((t * g)⁻¹ • (t • y) : ℤ) = g⁻¹ • y
    rw [smul_smul, mul_inv_rev, inv_mul_cancel_right]
  isQuotient _ := IsSplitCoequalizer.isCoequalizer
    { rightSection := ↾fun (z : ℤ) => ((1 : ℤˣ), z)
      leftSection := ↾fun (p : ℤˣ × ℤ) => (p.1⁻¹, p)
      condition := by
        ext ⟨t, g, y⟩
        change ((t * g)⁻¹ • (t • y) : ℤ) = g⁻¹ • y
        rw [smul_smul, mul_inv_rev, inv_mul_cancel_right]
      rightSection_π := by
        ext z
        change ((1 : ℤˣ)⁻¹ • z : ℤ) = z
        rw [inv_one, one_smul]
      leftSection_bottom := rfl
      leftSection_top := by
        ext ⟨g, y⟩
        all_goals first
          | rfl
          | exact congrArg Units.val (inv_mul_cancel g) }
  eIncl _ := 𝟙 _
  eIncl_equivariant _ := rfl
  incl _ := 𝟙 _
  comm _ := rfl

/-- The regular approximation `ET_n = T` (`T = ℤˣ`, `YT_n = Y`) is not `n`-acyclic in a model
whose `End(𝟙)` detects `π_0`: `H^0(ℤˣ) = ℚ²` is not `H^0(pt) = ℚ` (the rescaling `±1` on the two
points of `ℤˣ` is not pulled back from `pt`). So over it no `EquivariantComplex` is formed.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem not_isAcyclic_regularApprox : ¬ regularApprox.IsAcyclic locallyConstantModel := by
  intro h
  obtain ⟨f, hf⟩ := (h 0).1.2 (⟨fun x : ℤˣ => if x = 1 then 1 else -1, rfl⟩ :
    𝟙_ (locallyConstantModel.D ℤˣ) ⟶ 𝟙_ (locallyConstantModel.D ℤˣ))
  have h1 := congrArg (fun g => LSheaf.Hom.c g (1 : ℤˣ)) hf
  have h2 := congrArg (fun g => LSheaf.Hom.c g (-1 : ℤˣ)) hf
  have h3 := h1.symm.trans h2
  simp only [if_pos rfl, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)] at h3
  have h4 := congrArg Units.val h3
  norm_num at h4

/-- Test for `BorelApproximation.IsAcyclic`: it holds for the Milnor approximation in the
rescaling model and fails for the regular approximation `ET_n = ℤˣ` in the locally constant model.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem isAcyclic_milnorApprox_not_regularApprox :
    milnorApprox.IsAcyclic unitsModel ∧ ¬ regularApprox.IsAcyclic locallyConstantModel :=
  ⟨isAcyclic_unitsModel _, not_isAcyclic_regularApprox⟩

end CategoryTheory.ShriekSheafFormalism

namespace ComplementaryLemmas.EquivariantDerived

open Limits Topology

attribute [local instance] grpObjTop modObjTop

/-- The group acts freely on every space of an approximation: `(t, e) ↦ (t·e, e)` is a
monomorphism.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem mono_shear {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {J : GrothendieckTopology C} [J.Subcanonical] {T Y : C} [GrpObj T] [ModObj T Y]
    (A : BorelApproximation J T Y) (n : ℕ) : Mono (lift γ[T, A.E n] (snd T (A.E n))) where
  right_cancellation a b h := (A.isPrincipal n).isPullback.hom_ext
    (by simpa using congrArg (· ≫ fst _ _) h) (by simpa using congrArg (· ≫ snd _ _) h)

/-- In an approximation by topological spaces, the element of the group that carries one point of a
fibre of `ET_n → BT_n` to another depends continuously on the two points: `(t, e) ↦ (t·e, e)` is an
embedding.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem isEmbedding_shear_approximation {T Y : TopCat.{0}} [GrpObj T] [ModObj T Y]
    (A : BorelApproximation TopCat.grothendieckTopology T Y) (n : ℕ) :
    IsEmbedding (lift γ[T, A.E n] (snd T (A.E n))) :=
  isEmbedding_shear (A.isPrincipal n).isPullback

/-- The translations of the line by rational numbers act freely, but the line is no principal bundle
for them, over any base.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem not_isPrincipal_discreteRat {B : TopCat.{0}} (q : TopCat.of ℝ ⟶ B) :
    ¬ IsPrincipal TopCat.grothendieckTopology (TopCat.of DiscreteRat) q := fun h =>
  not_isEmbedding_shear (isEmbedding_shear h.isPullback)

/-- When `Y` is a point, `YT_n` is `BT_n`.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem nonempty_yt_iso_bt {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {J : GrothendieckTopology C} [J.Subcanonical] {T : C} [GrpObj T] [ModObj T (𝟙_ C)]
    (A : BorelApproximation J T (𝟙_ C)) (n : ℕ) : Nonempty (A.YT n ≅ A.BT n) := by
  have hp := A.isPrincipal n
  have hepi : Epi (A.quot n) := epi_of_isColimit_cofork (A.isQuotient n)
  have hbal := A.isBalanced n
  unfold ModObj.IsBalanced at hbal
  obtain ⟨b, hb, -⟩ := hp.existsUnique_desc ((ρ_ (A.E n)).inv ≫ A.quot n) (by
    have h1 := congrArg (lift (fst _ _) (snd T (A.E n) ≫ (ρ_ (A.E n)).inv) ≫ ·) hbal
    rw [lift_snd_assoc, ← Category.assoc] at h1
    rw [← Category.assoc (snd T (A.E n)), ← h1, ← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (toUnit_unique _ _)
    have h2 : lift (fst T (A.E n)) (snd T (A.E n)) = 𝟙 _ := lift_fst_snd
    rw [Category.assoc, Category.assoc, rightUnitor_inv_fst, Category.comp_id, lift_fst,
      ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, Category.assoc, rightUnitor_inv_fst,
      Category.comp_id, h2]
    exact (Category.id_comp _).symm)
  have hw : lift (lift (fst _ _) (snd _ _ ≫ fst (A.E n) (𝟙_ C)) ≫ γ[T, A.E n])
      (lift (fst _ _) (snd _ _ ≫ snd (A.E n) (𝟙_ C)) ≫ γ[T, 𝟙_ C]) ≫ fst _ _ ≫ A.proj n =
      snd T (A.E n ⊗ 𝟙_ C) ≫ fst _ _ ≫ A.proj n := by
    rw [lift_fst_assoc, Category.assoc, hp.isPullback.w, lift_snd_assoc, Category.assoc]
  let d : A.YT n ⟶ A.BT n := Cofork.IsColimit.desc (A.isQuotient n) (fst _ _ ≫ A.proj n) hw
  have hd : A.quot n ≫ d = fst _ _ ≫ A.proj n := Cofork.IsColimit.π_desc' (A.isQuotient n) _ hw
  refine ⟨⟨d, b, ?_, ?_⟩⟩
  · rw [← cancel_epi (A.quot n), reassoc_of% hd, hb, ← rightUnitor_hom, Iso.hom_inv_id_assoc,
      Category.comp_id]
  · refine (hp.existsUnique_desc (A.proj n) hp.isPullback.w).unique ?_ (Category.comp_id _)
    rw [reassoc_of% hb, hd]
    simp

section Constant

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] [ContinuousSMul G P]

/-- For topological spaces with the open coverings, the bundles `ET_n → BT_n` are those of
`IsPrincipalBundle`.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem isPrincipal_iff {π : C(P, X)} :
    IsPrincipal TopCat.grothendieckTopology (TopCat.of G) (TopCat.ofHom π) ↔
      IsPrincipalBundle G π :=
  isPrincipal_iff_isPrincipalBundle

/-- The approximation with `ET_n = P` for every `n`, given by a principal bundle `P → X`.
It is the universal bundle when `P` is contractible. -/
def ofPrincipalBundle {π : C(P, X)} (h : IsPrincipalBundle G π) (p₀ : P) (Y : TopCat.{0})
    [ModObj (TopCat.of G) Y] :
    BorelApproximation TopCat.grothendieckTopology (TopCat.of G) Y where
  E _ := TopCat.of P
  BT _ := TopCat.of X
  proj _ := TopCat.ofHom π
  isPrincipal _ := isPrincipal_of_isPrincipalBundle h
  base := TopCat.ofHom ⟨fun _ => p₀, continuous_const⟩
  YT _ := coequalizer _ _
  quot _ := coequalizer.π _ _
  isBalanced _ := coequalizer.condition _ _
  isQuotient _ := coequalizerIsCoequalizer _ _
  eIncl _ := 𝟙 _
  eIncl_equivariant _ := by simp
  incl _ := 𝟙 _
  comm _ := by simp

end Constant

/-- The line is a principal bundle over the circle for the translations by integers. It is trivial
locally, but has no section.
Catalogue: rt-def-equivariant-derived-category-5. -/
theorem isPrincipal_circle : IsPrincipal TopCat.grothendieckTopology
    (TopCat.of (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
    (TopCat.ofHom ⟨((↑) : ℝ → UnitAddCircle), AddCircle.continuous_mk' 1⟩) :=
  isPrincipal_of_isPrincipalBundle isPrincipalBundle_circle

/-- Example: for the group of integers, the line over the circle in every degree. The line is
contractible, so this is an approximation of the universal bundle.
Catalogue: rt-def-equivariant-derived-category-5. -/
def circleApproximation (Y : TopCat.{0})
    [ModObj (TopCat.of (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))) Y] :
    BorelApproximation TopCat.grothendieckTopology
      (TopCat.of (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))) Y :=
  ofPrincipalBundle (π := ⟨((↑) : ℝ → UnitAddCircle), AddCircle.continuous_mk' 1⟩)
    isPrincipalBundle_circle 0 Y

end ComplementaryLemmas.EquivariantDerived

namespace AlgebraicGeometry.AffineGroupScheme.WeakAction

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Cat.{v, w}}

/-- The whole category is invariant under every weak action.
Catalogue: rt-def-invariant-full-subcategory-group-action. -/
theorem isInvariant_top {A : Type u} [CommRing A] [HopfAlgebra k A] (a : WeakAction k A F) :
    a.IsInvariant fun _ => ⊤ :=
  ⟨fun _ _ _ => ObjectProperty.le_isoClosure _ _ trivial,
    fun _ _ _ => ObjectProperty.le_isoClosure _ _ trivial⟩

section Scaling

open ComplementaryLemmas.ScaledLine
open Polynomial

/-- Under the scaling action of `𝔾m` on the points of `𝔸¹`, the family of points `x = 1` is
stable under base change but not invariant: `act*(1) = t ≠ 1` on `𝔾m`.
Catalogue: rt-def-invariant-full-subcategory-group-action. -/
theorem not_isInvariant_gmScaling_one :
    (∀ {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') (x : (ptsF affLine).obj R), x.as.hom X = 1 →
      ObjectProperty.isoClosure (C := (ptsF affLine).obj R') (fun y => y.as.hom X = 1)
        (((ptsF affLine).map f).toFunctor.obj x)) ∧
      ¬ gmScaling.IsInvariant (fun R (x : (ptsF affLine).obj R) => x.as.hom X = 1) := by
  refine ⟨fun f x hx => ObjectProperty.le_isoClosure _ _ (by
    show f.hom (x.as.hom X) = 1
    rw [hx, map_one]), fun h => ?_⟩
  let x₀ : (ptsF affLine).obj (pt ℚ) := ⟨CommAlgCat.ofHom (aeval (1 : ℚ))⟩
  obtain ⟨y, hy, ⟨e⟩⟩ := h.2 (pt ℚ) x₀ (by simp [x₀])
  have hxy := Discrete.eq_of_hom e.hom
  rw [← hxy] at hy
  change (scaleCo ≫ x₀.as ▷ gmRing).hom X = 1 at hy
  have h1 : (scaleCo ≫ x₀.as ▷ gmRing).hom X = (1 : ℚ) ⊗ₜ (LaurentPolynomial.T 1) := by
    simp [scaleCo, x₀]
  rw [h1] at hy
  have h2 := congrArg (Algebra.TensorProduct.lid ℚ (LaurentPolynomial ℚ)) hy
  simp only [Algebra.TensorProduct.lid_tmul, one_smul, map_one] at h2
  rw [← LaurentPolynomial.T_zero] at h2
  unfold LaurentPolynomial.T at h2
  exact absurd (AddMonoidAlgebra.single_left_injective one_ne_zero h2) (by decide : (1 : ℤ) ≠ 0)

end Scaling

/-- For the trivial group `H = Spec k`, a family is invariant iff it is stable under base change:
`act*_S X ≅ p^*(1^*act*_S X) ≅ p^*X`.
Catalogue: rt-def-invariant-full-subcategory-group-action. -/
theorem isInvariant_trivial_iff (a : WeakAction k k F)
    (P : ∀ R : CommAlgCat.{u} k, ObjectProperty (F.obj R)) :
    a.IsInvariant P ↔ ∀ {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (X : F.obj R), P R X →
      (P R').isoClosure ((F.map f).toFunctor.obj X) := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun R X hX => ?_⟩⟩
  have hε : counitH k k = 𝟙 _ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have he : unitSection k k R ≫ projH k k R = 𝟙 _ := by
    refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r c => ?_)
    simp only [unitSection, projH, hε, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    change (c • r) ⊗ₜ[k] (1 : k) = r ⊗ₜ[k] c
    rw [TensorProduct.smul_tmul, smul_eq_mul, _root_.mul_one]
  obtain ⟨Y, hY, ⟨i⟩⟩ := h (projH k k R) X hX
  refine ⟨Y, hY, ⟨eqToIso ?_ ≪≫ (F.map (projH k k R)).toFunctor.mapIso ((a.unitIso R).app X) ≪≫ i⟩⟩
  rw [Functor.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, he, F.map_id]
  rfl

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {a : WeakAction k A F}
  [Abelian (F.obj (pt k))] [Abelian a.WeaklyEquivariant] [a.forget.Additive]

end AlgebraicGeometry.AffineGroupScheme.WeakAction

namespace AlgebraicGeometry.AffineGroupScheme.WeakAction

section Mu2

open PerverseEquivariantSanity.Mu2 CochainComplex.HomComplex Limits
open scoped TensorProduct

/-- A morphism of `C^{w,μ₂}` is determined by its underlying linear map. -/
theorem wt_hom_ext {X Y : Wt} {f g : X ⟶ Y} (h : ∀ v, homK f v = homK g v) : f = g :=
  Φ.map_injective (ModuleCat.hom_ext (LinearMap.ext h))

theorem homK_zero {X Y : Wt} (v : X.obj.obj) : homK (0 : X ⟶ Y) v = 0 := by
  change TensorProduct.lid K₂ Y.obj.obj ((0 : X.obj.obj →ₗ[K₂] K₂ ⊗[K₂] Y.obj.obj) v) = 0
  rw [LinearMap.zero_apply, map_zero]

theorem homK_add {X Y : Wt} (f g : X ⟶ Y) (v : X.obj.obj) :
    homK (f + g) v = homK f v + homK g v := by
  change TensorProduct.lid K₂ Y.obj.obj ((toL _ f.hom + toL _ g.hom) v) = _
  rw [LinearMap.add_apply, map_add]
  rfl

theorem gen_of_ne_one : ∀ h : G₂, h ≠ 1 → h = gen := by decide

theorem gen_ne_one : gen ≠ 1 := by decide

/-- The underlying linear map of a morphism of `Vect_{𝔽₂}` (Kleisli presentation). -/
abbrev kv {V W : kFamily.obj (pt K₂)} (f : V ⟶ W) : V.obj →ₗ[K₂] W.obj := (Ψ.map f).hom

theorem kv_comp {U V W : kFamily.obj (pt K₂)} (f : U ⟶ V) (g : V ⟶ W) (v : U.obj) :
    kv (f ≫ g) v = kv g (kv f v) :=
  congrArg (fun u => u.hom v) (Ψ.map_comp f g)

theorem kv_ext {V W : kFamily.obj (pt K₂)} {f g : V ⟶ W} (h : ∀ v, kv f v = kv g v) : f = g :=
  Ψ.map_injective (ModuleCat.hom_ext (LinearMap.ext h))

/-- The morphism of `Vect_{𝔽₂}` of a linear map. -/
def kMk {V W : kFamily.obj (pt K₂)} (L : V.obj →ₗ[K₂] W.obj) : V ⟶ W :=
  Ψ.preimage (ModuleCat.ofHom L)

theorem kv_kMk {V W : kFamily.obj (pt K₂)} (L : V.obj →ₗ[K₂] W.obj) (v : V.obj) :
    kv (kMk L) v = L v :=
  congrArg (fun u => u.hom v) (Ψ.map_preimage (ModuleCat.ofHom L))

theorem kv_zero {V W : kFamily.obj (pt K₂)} (v : V.obj) : kv (0 : V ⟶ W) v = 0 := by
  change TensorProduct.lid K₂ W.obj ((0 : V.obj →ₗ[K₂] K₂ ⊗[K₂] W.obj) v) = 0
  rw [LinearMap.zero_apply, map_zero]

/-- The trivial structure of `trivDatum` has weight `0`. -/
theorem P_trivDatum (V : kFamily.obj (pt K₂)) (h : G₂) (v : V.obj) :
    P (trivDatum.functor.obj V) h v = if h = 1 then v else 0 := by
  change cf _ h ((1 : TT) ⊗ₜ v) = _
  rw [cf_tmul, one_TT, ev_eb]
  by_cases hh : h = 1
  · subst hh; simp
  · rw [if_neg (Ne.symm hh), if_neg hh, zero_smul]

/-- On a weight-`0` vector `r ∈ 𝔽₂^{ℤ/2}` acts by `r(1)`. -/
theorem smul_of_weight_zero (X : Wt) (w : Carrier X) (hw : P X gen w = 0) (r : R₂) :
    r • w = (r 1 • (show X.obj.obj from w) : X.obj.obj) := by
  have hs := P_sum X w
  rw [Fintype.sum_eq_single 1 (fun h hh => by rw [gen_of_ne_one h hh, hw])] at hs
  rw [smul_def, Fintype.sum_eq_single 1 (fun h hh => by rw [gen_of_ne_one h hh, hw, smul_zero]),
    hs]

variable  {Y : CochainComplex (kFamily.obj (pt K₂)) ℤ}

section Odd

variable (V : Type) [AddCommGroup V] [Module K₂ V]

/-- The weight projectors of the odd (weight `g`) coaction: `Q_1 = 0`, `Q_g = id`. -/
def Q₁ (h : G₂) : V →ₗ[K₂] V := if h = gen then LinearMap.id else 0

theorem Q₁_Q₁ (a b : G₂) (v : V) : Q₁ V b (Q₁ V a v) = if a = b then Q₁ V a v else 0 := by
  unfold Q₁
  split_ifs <;> simp_all

theorem Q₁_sum (v : V) : ∑ h, Q₁ V h v = v := by
  rw [Fintype.sum_eq_single gen (fun h hh => by simp [Q₁, hh])]
  simp [Q₁]

end Odd

/-- The line `𝔽₂`. -/
abbrev oddV : kFamily.obj (pt K₂) := (⟨ModuleCat.of K₂ K₂⟩ : KCat K₂)

/-- The odd line, `𝔽₂` with the coaction `v ↦ [g] ⊗ v` (weight `g`). -/
def oddW : Wt where
  obj := oddV
  iso :=
    { hom := φQ (Q₁ oddV.obj)
      inv := φQ (Q₁ oddV.obj)
      hom_inv_id := LinearMap.ext fun m => φQ_inv (Q₁ oddV.obj) (Q₁_Q₁ _) (Q₁_sum _) m
      inv_hom_id := LinearMap.ext fun m => φQ_inv (Q₁ oddV.obj) (Q₁_Q₁ _) (Q₁_sum _) m }
  cocycle := LinearMap.ext fun (v : oddV.obj) => by
    change (((TensorProduct.mk K₂ BB oddV.obj 1).liftBaseChange BB).restrictScalars K₂ ∘ₗ
        ((multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ φQ (Q₁ oddV.obj))).liftBaseChange BB
        ((1 : BB) ⊗ₜ v) =
      ((((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ ∘ₗ
        φQ (Q₁ oddV.obj)).liftBaseChange BB).restrictScalars K₂ ∘ₗ
          TensorProduct.mk K₂ BB oddV.obj 1).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ (φQ (Q₁ oddV.obj) v))
    rw [lBC_comp_mk_one, LinearMap.liftBaseChange_tmul, one_smul]
    simpa [lBC_mk_one] using φQ_cocycle (Q₁ oddV.obj) (Q₁_Q₁ _) v

theorem P_oddW_gen (v : oddV.obj) : P oddW gen v = v :=
  (Pφ_φQ (Q₁ oddV.obj) (Q₁_Q₁ _) gen v).trans (by simp [Q₁])

/-- The differential of the odd complex, `𝟙` out of even degrees and `0` out of odd ones. -/
def oddDiff (p : ℤ) : oddW ⟶ oddW := if Even p then 𝟙 oddW else 0

/-- `i♯` of the odd complex, `𝟙` out of odd degrees and `0` out of even ones. -/
def oddI (p : ℤ) : oddW ⟶ oddW := if Even p then 0 else 𝟙 oddW

/-- The `2`-periodic complex `⋯ → W → W → ⋯` of odd lines, `d = 𝟙, 0, 𝟙, 0, …`. -/
def oddCx : CochainComplex Wt ℤ :=
  CochainComplex.of (fun _ => oddW) oddDiff fun p => by
    by_cases h : Even p
    · have h' : ¬ Even (p + 1) := by rw [Int.even_add_one]; exact not_not.2 h
      simp only [oddDiff, if_pos h, if_neg h', comp_zero]
    · simp only [oddDiff, if_neg h, zero_comp]

theorem oddK_key (p : ℤ) : oddI p ≫ oddDiff (p - 1) + oddDiff p ≫ oddI (p + 1) = 𝟙 oddW := by
  unfold oddDiff oddI
  by_cases h : Even p
  · simp [h]
  · simp [h]

theorem oddI_comp (p : ℤ) : oddI p ≫ oddI (p - 1) = 0 := by
  unfold oddI
  by_cases h : Even p
  · rw [if_pos h, zero_comp]
  · rw [if_pos (Int.even_sub_one.2 h), comp_zero]

theorem oddCx_d (p q : ℤ) (h : p + 1 = q) : oddCx.d p q = oddDiff p := by
  subst h
  exact CochainComplex.of_d (fun _ => oddW) oddDiff p

instance : trivDatum.functor.Faithful where
  map_injective h := congrArg WeaklyEquivariant.Hom.hom h

instance : trivDatum.functor.Full where
  map_surjective f := ⟨f.hom, WeaklyEquivariant.Hom.ext rfl⟩

end Mu2

end AlgebraicGeometry.AffineGroupScheme.WeakAction
