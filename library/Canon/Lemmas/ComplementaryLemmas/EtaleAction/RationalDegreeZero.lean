import Canon.Lemmas.ComplementaryLemmas.EtaleAction.DegreeZero
import Canon.NumberTheory.GaloisRepresentation.Purity.EtaleAction

/-!
# `ℓ`-adic cohomology in degree zero

For a scheme `X` with finitely many connected components, `H⁰(X, ℚ_ℓ)` is the space of functions
with values in `ℚ_ℓ` on the set of components, and pullbacks are those of functions.

## Main definitions

* `ComplementaryLemmas.EtaleAction.integralEquiv`: `H⁰(X, ℤ_ℓ)` is the module of functions with values in
  `ℤ_ℓ` on the set of components.
* `ComplementaryLemmas.EtaleAction.functionsEquiv`: the same for `ℚ_ℓ`.
* `ComplementaryLemmas.EtaleAction.rationalEquiv`: functions on `X`, if it is finite and discrete.

## Main results

* `ComplementaryLemmas.EtaleAction.functionsEquiv_ellAdicMap`,
  `ComplementaryLemmas.EtaleAction.rationalEquiv_ellAdicMap`: pullbacks are those of functions.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

attribute [local instance] etaleCohomologyZModPowObjModule

section Components

variable (X : Scheme.{u}) [Finite (ConnectedComponents X)] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The reduction `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ`. -/
abbrev reduction (n : ℕ) : AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ (n + 1)))) ⟶
    AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n))) :=
  AddCommGrpCat.ofHom <| (AddEquiv.ulift.symm : ZMod (ℓ ^ n) ≃+ _).toAddMonoidHom.comp <|
    (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom.comp
      AddEquiv.ulift.toAddMonoidHom

/-- The coefficients `ℤ/ℓⁿ`, as members of the inverse system of the reductions. -/
abbrev coefficients (n : ℕ) : AddCommGrpCat.{u} :=
  (Functor.ofOpSequence (X := fun n ↦ AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n))))
    (reduction ℓ)).obj (op n)

/-- The reduction modulo `ℓⁿ` of functions with values in `ℤ_ℓ` on the set of components. -/
def reduceFunctions (n : ℕ) :
    (ConnectedComponents X → ℤ_[ℓ]) →+ LocallyConstant X (coefficients.{u} ℓ n) where
  toFun v := ⟨fun x ↦ ULift.up (PadicInt.toZModPow n (v x)),
    (IsLocallyConstant.of_discrete (fun c ↦ ULift.up (PadicInt.toZModPow n (v c)))).comp_continuous
      ConnectedComponents.continuous_coe⟩
  map_zero' := LocallyConstant.ext fun _ ↦ congrArg ULift.up (map_zero (PadicInt.toZModPow n))
  map_add' v w := LocallyConstant.ext fun x ↦
    congrArg ULift.up (map_add (PadicInt.toZModPow n) (v x) (w x))

theorem reduceFunctions_smul (n : ℕ) (c : ℤ_[ℓ]) (v : ConnectedComponents X → ℤ_[ℓ]) :
    reduceFunctions X ℓ n (c • v) =
      (PadicInt.toZModPow (n + 1) c).val • reduceFunctions X ℓ n v := by
  refine LocallyConstant.ext fun x ↦ ULift.ext _ _ ?_
  change PadicInt.toZModPow n (c * v x) = (PadicInt.toZModPow (n + 1) c).val •
    PadicInt.toZModPow n (v x)
  rw [map_mul, nsmul_eq_mul, ZMod.natCast_val, PadicInt.cast_toZModPow n (n + 1) n.le_succ]

/-- The class in `H⁰(X, ℤ/ℓⁿ)` of a function with values in `ℤ_ℓ`. -/
def levelZero (n : ℕᵒᵖ) :
    (ConnectedComponents X → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (X.etaleCohomologyZModPowModule ℓ 0).obj n where
  toFun v := degreeZeroEquiv X (coefficients ℓ n.unop) (reduceFunctions X ℓ n.unop v)
  map_add' v w := by rw [map_add, map_add]; rfl
  map_smul' c v := by
    rw [reduceFunctions_smul, map_nsmul]
    exact (smul_eq_nsmul ℓ 0 n c _).symm

omit [Finite (ConnectedComponents X)] [Fact ℓ.Prime] in
/-- The transition maps of the system `n ↦ H⁰(X, ℤ/ℓⁿ)`. -/
theorem etaleCohomologyZModPow_map_degreeZeroEquiv (n : ℕ)
    (s : LocallyConstant X (coefficients.{u} ℓ (n + 1))) :
    (X.etaleCohomologyZModPow ℓ 0).map (homOfLE (n.le_add_right 1)).op
        (degreeZeroEquiv X (coefficients ℓ (n + 1)) s) =
      degreeZeroEquiv X (coefficients ℓ n) (s.map fun a ↦
        ULift.up (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) a.down)) :=
  (congrArg (fun g ↦ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    X.etaleCohomology 0).map g (degreeZeroEquiv X (coefficients ℓ (n + 1)) s))
      (Functor.ofOpSequence_map_homOfLE_succ
        (X := fun n ↦ AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n)))) (reduction ℓ) n)).trans
          (map_degreeZeroEquiv (reduction ℓ n) s)

/-- The functions with values in `ℤ_ℓ` as a cone over the system `n ↦ H⁰(X, ℤ/ℓⁿ)`. -/
def functionsCone : Cone (X.etaleCohomologyZModPowModule ℓ 0) where
  pt := ModuleCat.of ℤ_[ℓ] (ConnectedComponents X → ℤ_[ℓ])
  π := NatTrans.ofOpSequence (fun n ↦ ModuleCat.ofHom (levelZero X ℓ (op n))) fun n ↦ by
    ext v
    refine Eq.trans (congrArg (degreeZeroEquiv X (coefficients ℓ n)) ?_)
      (etaleCohomologyZModPow_map_degreeZeroEquiv X ℓ n (reduceFunctions X ℓ (n + 1) v)).symm
    exact LocallyConstant.ext fun x ↦
      congrArg ULift.up (PadicInt.cast_toZModPow n (n + 1) n.le_succ (v x)).symm

/-- The class in `H⁰(X, ℤ_ℓ)` of a function with values in `ℤ_ℓ`. -/
def toLimit : (ConnectedComponents X → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] X.etaleCohomologyEllAdic ℓ 0 :=
  (limit.lift _ (functionsCone X ℓ)).hom

theorem limit_π_toLimit (v : ConnectedComponents X → ℤ_[ℓ]) (n : ℕ) :
    limit.π (X.etaleCohomologyZModPowModule ℓ 0) (op n) (toLimit X ℓ v) =
      degreeZeroEquiv X (coefficients ℓ n) (reduceFunctions X ℓ n v) :=
  ConcreteCategory.congr_hom (limit.lift_π (functionsCone X ℓ) (op n)) v

/-- A compatible family of residues modulo `ℓⁿ` is an `ℓ`-adic integer. -/
theorem exists_toZModPow_eq (a : ∀ n, ZMod (ℓ ^ n))
    (ha : ∀ n, ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) (a (n + 1)) = a n) :
    ∃ z : ℤ_[ℓ], ∀ n, PadicInt.toZModPow n z = a n := by
  have h (n : ℕ) : (ℓ : ℤ) ^ n ∣ ((a (n + 1)).val : ℤ) - (a n).val := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := ha n
    rw [ZMod.castHom_apply, ← ZMod.natCast_val] at this
    push_cast
    rw [this, ZMod.natCast_zmod_val, sub_self]
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
    (fun n ↦ ((a n).val : ℤ)) ℓ h), fun n ↦ ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun n ↦ ((a n).val : ℤ)) ℓ h, Int.cast_natCast,
    ZMod.natCast_zmod_val]

theorem bijective_toLimit : Function.Bijective (toLimit X ℓ) := by
  refine ⟨fun v w h ↦ funext <| ConnectedComponents.surjective_coe.forall.2 fun x ↦
    PadicInt.ext_of_toZModPow.1 fun n ↦ ?_, fun z ↦ ?_⟩
  · have h1 := limit_π_toLimit X ℓ v n
    rw [h, limit_π_toLimit] at h1
    exact congrArg ULift.down (DFunLike.congr_fun ((degreeZeroEquiv X _).injective h1) x).symm
  · let s (n : ℕ) : LocallyConstant X (coefficients.{u} ℓ n) :=
      (degreeZeroEquiv X (coefficients ℓ n)).symm
        (limit.π (X.etaleCohomologyZModPowModule ℓ 0) (op n) z)
    have hπ (n : ℕ) : degreeZeroEquiv X (coefficients ℓ n) (s n) =
        limit.π (X.etaleCohomologyZModPowModule ℓ 0) (op n) z := AddEquiv.apply_symm_apply _ _
    have hs (n : ℕ) : (s (n + 1)).map (fun a ↦
        ULift.up (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) a.down)) = s n := by
      refine (degreeZeroEquiv X (coefficients ℓ n)).injective ?_
      refine (etaleCohomologyZModPow_map_degreeZeroEquiv X ℓ n (s (n + 1))).symm.trans ?_
      refine (congrArg ((X.etaleCohomologyZModPow ℓ 0).map (homOfLE (n.le_add_right 1)).op)
        (hπ (n + 1))).trans (Eq.trans ?_ (hπ n).symm)
      exact ConcreteCategory.congr_hom (limit.w (X.etaleCohomologyZModPowModule ℓ 0)
        (homOfLE (n.le_add_right 1)).op) z
    choose v hv using fun x ↦ exists_toZModPow_eq ℓ (fun n ↦ (s n x).down) fun n ↦
      congrArg ULift.down (DFunLike.congr_fun (hs n) x)
    let r := Function.surjInv (ConnectedComponents.surjective_coe (α := X))
    refine ⟨v ∘ r, Concrete.limit_ext _ _ _ fun ⟨n⟩ ↦ ?_⟩
    refine (limit_π_toLimit X ℓ (v ∘ r) n).trans (Eq.trans (congrArg _ ?_) (hπ n))
    refine LocallyConstant.ext fun x ↦ ULift.ext _ _ ((hv (r x) n).trans (congrArg ULift.down ?_))
    exact (s n).isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 (Function.surjInv_eq _ _)) mem_connectedComponent

/-- `H⁰(X, ℤ_ℓ)` is the module of functions with values in `ℤ_ℓ` on the set of components. -/
def integralEquiv : (ConnectedComponents X → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] X.etaleCohomologyEllAdic ℓ 0 :=
  .ofBijective _ (bijective_toLimit X ℓ)

/-- `H⁰(X, ℚ_ℓ)` is the space of functions with values in `ℚ_ℓ` on the set of components. -/
def functionsEquiv : X.etaleCohomologyEllAdicRat ℓ 0 ≃ₗ[ℚ_[ℓ]] (ConnectedComponents X → ℚ_[ℓ]) :=
  haveI := Fintype.ofFinite (ConnectedComponents X)
  haveI := Classical.decEq (ConnectedComponents X)
  (((integralEquiv X ℓ).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).symm).trans
    (TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] (ConnectedComponents X))

theorem functionsEquiv_tmul (c : ℚ_[ℓ]) (v : ConnectedComponents X → ℤ_[ℓ])
    (x : ConnectedComponents X) : functionsEquiv X ℓ (c ⊗ₜ integralEquiv X ℓ v) x = v x • c := by
  classical
  have := Fintype.ofFinite (ConnectedComponents X)
  have h : ((integralEquiv X ℓ).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).symm (c ⊗ₜ integralEquiv X ℓ v) =
      c ⊗ₜ v := (LinearEquiv.symm_apply_eq _).2 rfl
  refine (congrArg (fun t ↦ TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] _ t x) h).trans ?_
  exact congrFun (TensorProduct.piScalarRightHom_tmul ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] _ c v) x

variable {X} {Y : Scheme.{u}} [Finite (ConnectedComponents Y)] (φ : X ⟶ Y) [IsIso φ]

omit [Finite (ConnectedComponents X)] [Fact ℓ.Prime] [Finite (ConnectedComponents Y)] in
theorem coe_zmodPowMap_app (r n : ℕ) :
    (((zmodPowMap φ r ℓ).app (op n)).hom : (Y.etaleCohomologyZModPow ℓ r).obj (op n) →
      (X.etaleCohomologyZModPow ℓ r).obj (op n)) =
        ((constantMap φ r).app (coefficients ℓ n)).hom := rfl

theorem levelMap_degreeZeroEquiv (v : ConnectedComponents Y → ℤ_[ℓ]) (n : ℕ) :
    (levelMap φ ℓ 0).app (op n) (degreeZeroEquiv Y (coefficients ℓ n) (reduceFunctions Y ℓ n v)) =
      degreeZeroEquiv X (coefficients ℓ n)
        (reduceFunctions X ℓ n (v ∘ φ.continuous.connectedComponentsMap)) :=
  (congrFun (coe_zmodPowMap_app ℓ φ 0 n) _).trans
    (constantMap_degreeZeroEquiv φ (reduceFunctions Y ℓ n v))

theorem limMap_integralEquiv (v : ConnectedComponents Y → ℤ_[ℓ]) :
    limMap (levelMap φ ℓ 0) (integralEquiv Y ℓ v) =
      integralEquiv X ℓ (v ∘ φ.continuous.connectedComponentsMap) := by
  refine Concrete.limit_ext _ _ _ fun ⟨n⟩ ↦ ?_
  refine (ConcreteCategory.congr_hom (limMap_π (levelMap φ ℓ 0) (op n)) (toLimit Y ℓ v)).trans ?_
  refine (congrArg ((levelMap φ ℓ 0).app (op n)) (limit_π_toLimit Y ℓ v n)).trans ?_
  exact (levelMap_degreeZeroEquiv ℓ φ v n).trans (limit_π_toLimit X ℓ _ n).symm

/-- The pullback on `H⁰(-, ℚ_ℓ)` is that of functions on the set of components. -/
theorem functionsEquiv_ellAdicMap (h : Y.etaleCohomologyEllAdicRat ℓ 0)
    (x : ConnectedComponents X) : functionsEquiv X ℓ (ellAdicMap φ ℓ 0 h) x =
      functionsEquiv Y ℓ h (φ.continuous.connectedComponentsMap x) := by
  let f : ℚ_[ℓ] ⊗[ℤ_[ℓ]] Y.etaleCohomologyEllAdic ℓ 0 →+ ℚ_[ℓ] :=
    (Pi.evalAddMonoidHom _ x).comp
      ((functionsEquiv X ℓ).toLinearMap.comp (ellAdicMap φ ℓ 0)).toAddMonoidHom
  let g : ℚ_[ℓ] ⊗[ℤ_[ℓ]] Y.etaleCohomologyEllAdic ℓ 0 →+ ℚ_[ℓ] :=
    (Pi.evalAddMonoidHom _ (φ.continuous.connectedComponentsMap x)).comp
      (functionsEquiv Y ℓ).toLinearMap.toAddMonoidHom
  change f h = g h
  induction h using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add h h' ih ih' => rw [map_add, map_add, ih, ih']
  | tmul c y =>
    obtain ⟨v, rfl⟩ := (integralEquiv Y ℓ).surjective y
    refine Eq.trans ?_ (functionsEquiv_tmul Y ℓ c v _).symm
    refine Eq.trans ?_ (functionsEquiv_tmul X ℓ c (v ∘ φ.continuous.connectedComponentsMap) x)
    exact congrArg (fun y ↦ functionsEquiv X ℓ (c ⊗ₜ y) x) (limMap_integralEquiv ℓ φ v)

end Components

section Discrete

variable (X : Scheme.{u}) [DiscreteTopology X] [Finite X] (ℓ : ℕ) [Fact ℓ.Prime]

instance : Finite (ConnectedComponents X) := .of_surjective _ ConnectedComponents.surjective_coe

/-- The connected components of a discrete scheme are its points. -/
def pointsEquivComponents : X ≃ ConnectedComponents X :=
  .ofBijective .mk ⟨fun x y h ↦ by simpa using ConnectedComponents.coe_eq_coe'.1 h,
    ConnectedComponents.surjective_coe⟩

/-- `H⁰(X, ℚ_ℓ)` is the space of functions from `X` to `ℚ_ℓ`, if `X` is finite and discrete. -/
def rationalEquiv : X.etaleCohomologyEllAdicRat ℓ 0 ≃ₗ[ℚ_[ℓ]] (X → ℚ_[ℓ]) :=
  (functionsEquiv X ℓ).trans (LinearEquiv.funCongrLeft ℚ_[ℓ] ℚ_[ℓ] (pointsEquivComponents X))

variable {X} in
/-- The pullback on `H⁰(-, ℚ_ℓ)` is that of functions. -/
theorem rationalEquiv_ellAdicMap {Y : Scheme.{u}} [DiscreteTopology Y] [Finite Y] (φ : X ⟶ Y)
    [IsIso φ] (h : Y.etaleCohomologyEllAdicRat ℓ 0) (x : X) :
    rationalEquiv X ℓ (ellAdicMap φ ℓ 0 h) x = rationalEquiv Y ℓ h (φ x) :=
  functionsEquiv_ellAdicMap ℓ φ h _

end Discrete

end ComplementaryLemmas.EtaleAction
