import Canon.Lemmas.ComplementaryLemmas.SatakeTower.Equalizers
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The tower of Satake categories of the multiplicative group

For the split torus `𝔾_m` over a finite field the Satake category with coefficients `ℤ/n` is the
category of representations of the dual torus `𝔾_m` over `ℤ/n` in representations of the Weil group
of the field, and the fibre functor forgets the action of the dual torus.

* `ComplementaryLemmas.SatakeTower.gmSatakeTower`: the tower of these categories.
-/

noncomputable section

open CategoryTheory HopfAlgebra Limits MonoidalCategory AlgebraicGeometry.Perfectoid.PerfdData
open scoped TensorProduct

namespace ComplementaryLemmas.SatakeTower

variable {p : ℕ}

/-- `Ẑ^p = lim_{p ∤ n} ℤ/n`. -/
abbrev HatZ (p : ℕ) : Type := ZMod.primeToPCompletion p

/-- `Ẑ^p[T, T⁻¹]`, the Hopf algebra of `𝔾_m` over `Ẑ^p`. -/
abbrev LHat (p : ℕ) : Type := LaurentPolynomial (HatZ p)

/-- `ℤ/n ⊗_{Ẑ^p} Ẑ^p[T, T⁻¹]`, the Hopf algebra of `𝔾_{m, ℤ/n}`. -/
abbrev HGm (p : ℕ) (n : ZMod.PrimeToPIndex p) : Type := ZMod n.1 ⊗[HatZ p] LHat p

/-- `W` acts trivially on `𝔾_m` (split torus). -/
abbrev actGm (p : ℕ) (n : ZMod.PrimeToPIndex p) : WeilFq →* (HGm p n ≃ₐ[ZMod n.1] HGm p n) := 1

/-- `Rep(𝔾_{m, ℤ/n})` internal to `Rep_W(ℤ/n)`: by geometric Satake for the torus,
`Sat_{𝔾_m}(ℤ/n)`. -/
abbrev SatGm (p : ℕ) (n : ZMod.PrimeToPIndex p) : Type 1 :=
  ContinuousComodule (ZMod n.1) WeilFq (actGm p n)

/-- `S`-linear maps out of `S ⊗_R M` agree if they agree on `1 ⊗ m`. -/
theorem tensor_linearMap_ext_one {R S M P : Type} [CommRing R] [CommRing S] [A : Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P] {f g : S ⊗[R] M →ₗ[S] P}
    (h : ∀ m, f (1 ⊗ₜ m) = g (1 ⊗ₜ m)) : f = g :=
  tensor_linearMap_ext fun s m => by
    rw [show s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, h]

/-- The projections `Ẑ^p → ℤ/n → ℤ/m` are compatible. -/
theorem hatTower {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) :
    letI := zAlg h
    IsScalarTower (HatZ p) (ZMod n.1) (ZMod m.1) := by
  let := zAlg h
  exact IsScalarTower.of_algebraMap_eq fun x => (x.2 m n h).symm

variable {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)

/-- `ℤ/m ⊗_{ℤ/n} H_n ≅ H_m` for the functions `H_n` on `𝔾_m` over `ℤ/n`. -/
def redEquiv : letI := zAlg h
    ZMod m.1 ⊗[ZMod n.1] HGm p n ≃ₗ[ZMod m.1] HGm p m :=
  letI := zAlg h
  haveI := hatTower h
  TensorProduct.AlgebraTensorModule.cancelBaseChange (HatZ p) (ZMod n.1) (ZMod m.1) (ZMod m.1)
    (LHat p)

/-- The reduction `H_n → H_m` of functions on `𝔾_m`. -/
def redHom : HGm p n →+ HGm p m :=
  letI := zAlg h
  (redEquiv h).toLinearMap.toAddMonoidHom.comp
    (TensorProduct.mk (ZMod n.1) (ZMod m.1) (HGm p n) 1).toAddMonoidHom

/-- The reduction of `r ⊗ a` is `r̄ ⊗ a`. -/
theorem redHom_tmul (r : ZMod n.1) (a : LHat p) :
    redHom h (r ⊗ₜ a) = ZMod.castHom h (ZMod m.1) r ⊗ₜ a := by
  let := zAlg h
  change (r • (1 : ZMod m.1)) ⊗ₜ[HatZ p] a = _
  rw [Algebra.smul_def, mul_one]
  rfl

/-- `ℤ/m ⊗_{ℤ/n} (V ⊗ H_n) → (ℤ/m ⊗_{ℤ/n} V) ⊗ H_m`. -/
def bcTensor (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] : letI := zAlg h
    ZMod m.1 ⊗[ZMod n.1] (V ⊗[ZMod n.1] HGm p n) →ₗ[ZMod m.1]
      (ZMod m.1 ⊗[ZMod n.1] V) ⊗[ZMod m.1] HGm p m :=
  letI := zAlg h
  (redEquiv h).toLinearMap.lTensor _ ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange (ZMod n.1) (ZMod m.1) V
      (HGm p n)).toLinearMap

/-- The reduction `V ⊗ H_n → (ℤ/m ⊗ V) ⊗ H_m`. -/
def redTensor (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] :
    letI := zAlg h
    V ⊗[ZMod n.1] HGm p n →+ (ZMod m.1 ⊗[ZMod n.1] V) ⊗[ZMod m.1] HGm p m :=
  letI := zAlg h
  (bcTensor h V).toAddMonoidHom.comp
    (TensorProduct.mk (ZMod n.1) (ZMod m.1) (V ⊗[ZMod n.1] HGm p n) 1).toAddMonoidHom

/-- The reduction of `v ⊗ c` is `(1 ⊗ v) ⊗ c̄`. -/
theorem redTensor_tmul (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] (v : V) (c : HGm p n) :
    letI := zAlg h
    redTensor h V (v ⊗ₜ c) = ((1 : ZMod m.1) ⊗ₜ[ZMod n.1] v) ⊗ₜ[ZMod m.1] redHom h c :=
  rfl

/-- The reduction `V ⊗ (H_n ⊗ H_n) → (ℤ/m ⊗ V) ⊗ (H_m ⊗ H_m)`. -/
def redTensor₂ (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] :
    letI := zAlg h
    V ⊗[ZMod n.1] (HGm p n ⊗[ZMod n.1] HGm p n) →+
      (ZMod m.1 ⊗[ZMod n.1] V) ⊗[ZMod m.1] (HGm p m ⊗[ZMod m.1] HGm p m) :=
  letI := zAlg h
  (((TensorProduct.map (redEquiv h).toLinearMap (redEquiv h).toLinearMap ∘ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange (ZMod n.1) (ZMod m.1) (HGm p n)
        (HGm p n)).toLinearMap).lTensor _ ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange (ZMod n.1) (ZMod m.1) V
      (HGm p n ⊗[ZMod n.1] HGm p n)).toLinearMap).toAddMonoidHom.comp
    (TensorProduct.mk (ZMod n.1) (ZMod m.1) _ 1).toAddMonoidHom)

/-- The projection `Ẑ^p → ℤ/m` is that to `ℤ/n` followed by the reduction. -/
theorem castHom_algebraMap (x : HatZ p) :
    ZMod.castHom h (ZMod m.1) (algebraMap (HatZ p) (ZMod n.1) x) =
      algebraMap (HatZ p) (ZMod m.1) x :=
  x.2 m n h

/-- The reduction is natural in `V`. -/
theorem redTensor_rTensor {V V₂ : Type} [AddCommGroup V] [Module (ZMod n.1) V] [AddCommGroup V₂]
    [Module (ZMod n.1) V₂] (f : V →ₗ[ZMod n.1] V₂) (b : V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h
    redTensor h V₂ (f.rTensor _ b) = (f.baseChange (ZMod m.1)).rTensor _ (redTensor h V b) := by
  let := zAlg h
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul v c => rfl

set_option synthInstance.maxHeartbeats 100000 in
/-- The reduction of functions is compatible with the comultiplications. -/
theorem redHom_comul (c : HGm p n) :
    letI := zAlg h
    Coalgebra.comul (R := ZMod m.1) (redHom h c) =
      (TensorProduct.map (redEquiv h).toLinearMap (redEquiv h).toLinearMap ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange (ZMod n.1) (ZMod m.1) (HGm p n)
          (HGm p n)).toLinearMap) (1 ⊗ₜ Coalgebra.comul (R := ZMod n.1) c) := by
  let := zAlg h
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul r a =>
    rw [redHom_tmul, TensorProduct.comul_tmul, TensorProduct.comul_tmul, CommSemiring.comul_apply,
      CommSemiring.comul_apply]
    generalize Coalgebra.comul (R := HatZ p) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul a₁ a₂ =>
      simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul]
      show _ = redHom h (1 ⊗ₜ a₁) ⊗ₜ redHom h (r ⊗ₜ a₂)
      rw [redHom_tmul, redHom_tmul, map_one]

/-- The coaction of `ℤ/m ⊗_{ℤ/n} M`. -/
def bcCoact (M : EquivariantComodule (actGm p n)) :
    letI := zAlg h
    ZMod m.1 ⊗[ZMod n.1] M.V →ₗ[ZMod m.1] (ZMod m.1 ⊗[ZMod n.1] M.V) ⊗[ZMod m.1] HGm p m :=
  letI := zAlg h
  bcTensor h M.V ∘ₗ M.comodule.coact.baseChange (ZMod m.1)

/-- The coaction of `ℤ/m ⊗_{ℤ/n} M` at `1 ⊗ v` is the reduction of that of `M` at `v`. -/
theorem bcCoact_one (M : EquivariantComodule (actGm p n)) (v : M.V) :
    letI := zAlg h
    bcCoact h M ((1 : ZMod m.1) ⊗ₜ v) = redTensor h M.V (M.comodule.coact v) :=
  rfl

/-- The reduction is compatible with applying the coaction twice. -/
theorem redTensor_assoc (M : EquivariantComodule (actGm p n)) (b : M.V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h
    TensorProduct.assoc (ZMod m.1) _ _ _ ((bcCoact h M).rTensor _ (redTensor h M.V b)) =
      redTensor₂ h M.V (TensorProduct.assoc (ZMod n.1) _ _ _ (M.comodule.coact.rTensor _ b)) := by
  let := zAlg h
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v c =>
    rw [redTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, bcCoact_one]
    generalize M.comodule.coact v = b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul v' c' => rfl

/-- The reduction is compatible with the comultiplications. -/
theorem redTensor_comul (V : Type) [AddCommGroup V] [Module (ZMod n.1) V]
    (b : V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h
    (Coalgebra.comul (R := ZMod m.1) (A := HGm p m)).lTensor _ (redTensor h V b) =
      redTensor₂ h V ((Coalgebra.comul (R := ZMod n.1) (A := HGm p n)).lTensor _ b) := by
  let := zAlg h
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul v c =>
    rw [redTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, redHom_comul]
    generalize Coalgebra.comul (R := ZMod n.1) c = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul c d => rfl

/-- The reduction is compatible with the counits. -/
theorem redTensor_counit (V : Type) [AddCommGroup V] [Module (ZMod n.1) V]
    (b : V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h
    TensorProduct.rid (ZMod m.1) _ ((Coalgebra.counit (R := ZMod m.1) (A := HGm p m)).lTensor _
        (redTensor h V b)) =
      (1 : ZMod m.1) ⊗ₜ[ZMod n.1] TensorProduct.rid (ZMod n.1) V
        ((Coalgebra.counit (R := ZMod n.1) (A := HGm p n)).lTensor _ b) := by
  let := zAlg h
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
  | tmul v c =>
    rw [redTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_smul, ha, hb, TensorProduct.tmul_add]
    | tmul r a =>
      rw [redHom_tmul, TensorProduct.counit_tmul, TensorProduct.counit_tmul]
      rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
      congr 1
      simp only [smul_eq_mul, mul_one, Algebra.smul_def, CommSemiring.counit_apply]
      change _ = ZMod.castHom h (ZMod m.1) _
      simp only [map_mul, castHom_algebraMap]

/-- `ℤ/m ⊗_{ℤ/n} M`, a comodule over `H_m = ℤ/m ⊗_{ℤ/n} H_n`. -/
def bcComod (M : EquivariantComodule (actGm p n)) : EquivariantComodule (actGm p m) where
  V := (@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).obj M.V
  comodule :=
    { coact := bcCoact h M
      coassoc := by
        let := zAlg h
        refine tensor_linearMap_ext_one fun v => ?_
        change TensorProduct.assoc _ _ _ _ ((bcCoact h M).rTensor _ (bcCoact h M (1 ⊗ₜ v))) =
          (Coalgebra.comul (R := ZMod m.1) (A := HGm p m)).lTensor _ (bcCoact h M (1 ⊗ₜ v))
        rw [bcCoact_one, redTensor_assoc, redTensor_comul]
        exact congrArg (redTensor₂ h M.V) (LinearMap.congr_fun M.comodule.coassoc v)
      coact_counit := by
        let := zAlg h
        refine tensor_linearMap_ext_one fun v => ?_
        change TensorProduct.rid _ _ ((Coalgebra.counit (R := ZMod m.1) (A := HGm p m)).lTensor _
          (bcCoact h M (1 ⊗ₜ v))) = 1 ⊗ₜ v
        rw [bcCoact_one, redTensor_counit]
        exact congrArg _ (LinearMap.congr_fun M.comodule.coact_counit v) }
  equivariant w := by
    let := zAlg h
    refine tensor_linearMap_ext_one fun v => ?_
    change bcCoact h M (1 ⊗ₜ M.V.ρ w v) =
      ((M.V.ρ w).baseChange (ZMod m.1)).rTensor _ (bcCoact h M (1 ⊗ₜ v))
    rw [bcCoact_one, bcCoact_one, ← redTensor_rTensor]
    exact congrArg (redTensor h M.V) (LinearMap.congr_fun (M.equivariant w) v)

/-- `ℤ/m ⊗_{ℤ/n} f` for a comodule map `f`. -/
def bcComodMap {M N : EquivariantComodule (actGm p n)} (f : M ⟶ N) : bcComod h M ⟶ bcComod h N :=
  ⟨(@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).map f.1, by
    let := zAlg h
    refine tensor_linearMap_ext_one fun v => ?_
    change bcCoact h N (1 ⊗ₜ f.1.hom v) =
      (f.1.hom.toLinearMap.baseChange (ZMod m.1)).rTensor _ (bcCoact h M (1 ⊗ₜ v))
    rw [bcCoact_one, bcCoact_one, ← redTensor_rTensor]
    exact congrArg (redTensor h N.V) (LinearMap.congr_fun f.2 v)⟩

/-- `− ⊗ ℤ/m : Sat_{𝔾_m}(ℤ/n) → Sat_{𝔾_m}(ℤ/m)`. -/
def redGm : SatGm p n ⥤ SatGm p m where
  obj A := ⟨bcComod h A.obj, bc_mem h A.obj.V A.property⟩
  map f := ObjectProperty.homMk (bcComodMap h f.hom)
  map_id A := ObjectProperty.hom_ext _ (Subtype.ext
    ((@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).map_id A.obj.V))
  map_comp f g := ObjectProperty.hom_ext _ (Subtype.ext
    ((@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).map_comp f.hom.1 g.hom.1))

/-- The reduction `H_n → H_n` is the identity. -/
theorem redHom_refl (c : HGm p n) : redHom (dvd_refl n.1) c = c := by
  induction c using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb]
  | tmul r a => rw [redHom_tmul, ZMod.castHom_self]; rfl

/-- The reduction `V ⊗ H_n → (ℤ/n ⊗ V) ⊗ H_n` is inverse to `ℤ/n ⊗ V ≅ V`. -/
theorem redTensor_refl (M : EquivariantComodule (actGm p n)) (b : M.V ⊗[ZMod n.1] HGm p n) :
    (((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).hom.app M.V).hom.toLinearMap.rTensor
      (HGm p n)) (redTensor (dvd_refl n.1) M.V b) = b := by
  induction b using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add a b ha hb =>
    refine (congrArg _ (map_add (redTensor (dvd_refl n.1) M.V) a b)).trans ?_
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)
  | tmul v c =>
    refine (congrArg _ (redTensor_tmul (dvd_refl n.1) M.V v c)).trans ?_
    refine (LinearMap.rTensor_tmul _ _ _ _).trans ?_
    exact congrArg₂ (TensorProduct.tmul (ZMod n.1))
      ((bcSelfIso'_hom_tmul _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1) M.V 1 v).trans (one_smul _ v))
      (redHom_refl c)

/-- `− ⊗_{ℤ/n} ℤ/n ≅ 𝟭` on `Sat_{𝔾_m}(ℤ/n)`. -/
def redIdGm (n : ZMod.PrimeToPIndex p) : redGm (dvd_refl n.1) ≅ 𝟭 (SatGm p n) :=
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk _ (comodIsoMk
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).app A.obj.V)
      (tensor_linearMap_ext_one (A := zAlg (dvd_refl n.1)) fun v =>
        (congrArg A.obj.comodule.coact ((bcSelfIso'_hom_tmul _ (zAlg (dvd_refl n.1))
          (zAlg_refl n.1) A.obj.V 1 v).trans (one_smul _ v))).trans
            (redTensor_refl A.obj (A.obj.comodule.coact v)).symm)))
    fun f => ObjectProperty.hom_ext _ (Subtype.ext
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).hom.naturality f.hom.1))

/-- The reduction from `n` to `l` is that from `n` to `m` followed by that from `m` to `l`. -/
theorem redTensor_comp {l : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) (V : Type)
    [AddCommGroup V] [Module (ZMod n.1) V] (b : V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂); haveI := zTower h₁ h₂
    redTensor h₁ (ZMod m.1 ⊗[ZMod n.1] V) (redTensor h₂ V b) =
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange (ZMod n.1) (ZMod m.1) (ZMod l.1)
        (ZMod l.1) V).symm.toLinearMap.rTensor _) (redTensor (h₁.trans h₂) V b) := by
  let := zAlg h₁; let := zAlg h₂; let := zAlg (h₁.trans h₂); have := zTower h₁ h₂
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul v c =>
    rw [redTensor_tmul, redTensor_tmul, redTensor_tmul, LinearMap.rTensor_tmul]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | tmul r a =>
      rw [redHom_tmul, redHom_tmul, redHom_tmul, zAlg_comp]
      rfl

/-- `− ⊗_{ℤ/n} ℤ/l ≅ (− ⊗_{ℤ/n} ℤ/m) ⊗_{ℤ/m} ℤ/l` on `Sat_{𝔾_m}`. -/
def redCompGm {l : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) :
    redGm (h₁.trans h₂) ≅ redGm h₂ ⋙ redGm h₁ :=
  letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂); haveI := zTower h₁ h₂
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk _ (comodIsoMk
      ((bcCompIso (ZMod n.1) (ZMod m.1) (ZMod l.1)).app A.obj.V)
      (tensor_linearMap_ext_one (A := zAlg (h₁.trans h₂)) fun v =>
        redTensor_comp h₁ h₂ A.obj.V (A.obj.comodule.coact v))))
    fun f => ObjectProperty.hom_ext _ (Subtype.ext
      ((bcCompIso (W := WeilFq) (ZMod n.1) (ZMod m.1) (ZMod l.1)).hom.naturality f.hom.1))

section Characters

variable (n)

/-- The characters `T ^ k` of `𝔾_m` are a basis of its functions over `ℤ/n`. -/
def basisGm : Module.Basis ℤ (ZMod n.1) (HGm p n) :=
  (Module.Basis.ofRepr (AddMonoidAlgebra.coeffLinearEquiv (HatZ p))).baseChange (ZMod n.1)

/-- The element of the basis at `k` is `1 ⊗ T ^ k`. -/
theorem basisGm_apply (k : ℤ) : basisGm n k = 1 ⊗ₜ LaurentPolynomial.T k := by
  rw [basisGm, Module.Basis.baseChange_apply]
  rfl

/-- Characters are group-like. -/
theorem isGroupLikeElem_basisGm (k : ℤ) : IsGroupLikeElem (ZMod n.1) (basisGm n k) where
  counit_eq_one := by
    rw [basisGm_apply]
    simp [TensorProduct.counit_tmul, CommSemiring.counit_apply, LaurentPolynomial.counit_T]
  comul_eq_tmul_self := by
    rw [basisGm_apply]
    simp [TensorProduct.comul_tmul, CommSemiring.comul_apply, LaurentPolynomial.comul_T]

end Characters

/-- The tower `(Sat_{𝔾_m}(ℤ/n))_n` for the split torus `G = 𝔾_m` over a finite field: by geometric
Satake for tori, `Sat_{𝔾_m}(ℤ/n) ≃ Rep(𝔾_{m, ℤ/n})` internal to `Rep_W(ℤ/n)`, `W = ℤ`, with base
change `ℤ/m ⊗_{ℤ/n} −` of comodules and the fibre functor the underlying representation. -/
def gmSatakeTower (p : ℕ) : SatakeTower p WeilFq (SatGm p) where
  red h := redGm h
  redId n := redIdGm n
  redComp h₁ h₂ := redCompGm h₁ h₂
  redComp_redId_left {m n} h X := ObjectProperty.hom_ext _ (Subtype.ext (by
    let := zAlg h
    exact bcCompIso_bcSelfIso'_left (zAlg (dvd_refl m.1)) (zAlg_refl m.1) (zTower _ _) X.obj.V))
  redComp_redId_right {m n} h X := ObjectProperty.hom_ext _ (Subtype.ext (by
    let := zAlg h
    exact bcCompIso_bcSelfIso'_right (zAlg (dvd_refl n.1)) (zAlg_refl n.1) (zTower _ _) X.obj.V))
  redComp_assoc h₁ h₂ h₃ X := ObjectProperty.hom_ext _ (Subtype.ext (Rep.hom_ext
    (Representation.IntertwiningMap.ext
      (tensor_linearMap_ext (A := zAlg ((h₁.trans h₂).trans h₃)) fun _ _ => rfl))))
  fibre n := fibreFunctor (ZMod n.1) (HGm p n) WeilFq
  fibre_faithful _ := inferInstance
  fibre_reflectsIsomorphisms _ := inferInstance
  fibre_preservesFiniteLimits n :=
    have := fibreFunctor_preservesLimits (W := WeilFq) (isGroupLikeElem_basisGm n)
    PreservesLimitsOfSize.preservesFiniteLimits _
  fibre_preservesFiniteColimits n :=
    have := fibreFunctor_preservesColimits (W := WeilFq) (isGroupLikeElem_basisGm n)
    PreservesColimitsOfSize.preservesFiniteColimits _
  hasEqualizer n {_ _} f g hfg := hasEqualizer_of_isSplitMono (isGroupLikeElem_basisGm n)
    (equalizer.condition f.hom.1 g.hom.1) (equalizerIsEqualizer _ _)
    (IsSplitMono.id (equalizer.ι f.hom.1 g.hom.1) (hf := hfg))
  hasCoequalizer n {_ _} f g hfg := hasCoequalizer_of_isSplitEpi (isGroupLikeElem_basisGm n)
    (coequalizer.condition f.hom.1 g.hom.1) (coequalizerIsCoequalizer _ _)
    (IsSplitEpi.id (coequalizer.π f.hom.1 g.hom.1) (hf := hfg))
  fibreTensor _ _ _ := Iso.refl _
  fibreTensor_natural _ _ _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  fibreUnit _ := Iso.refl _
  fibreRed _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  fibreRed_refl n A x := (bcSelfIso'_inv_apply _ _ _ A.obj.V x).symm
  fibreRed_trans _ _ _ _ := rfl

end ComplementaryLemmas.SatakeTower
