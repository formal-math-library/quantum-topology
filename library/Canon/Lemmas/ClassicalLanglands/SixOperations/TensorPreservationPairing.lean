import Canon.Lemmas.ClassicalLanglands.SixOperations.BidifferentialStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitIso

/-!
# Tensoring with multiplication

Let a ring `Z` map to the pairs of operators and to the operators on an open `U` so that an
element before multiplication is the same element after it. Then `p ↦ mul ⊗ p` is linear over `Z`
from the sections of a module over `D_X ⊗_k D_X` to those of its tensor product with the
bidifferential operators, and from its stalks to theirs. On an affine chart it is surjective on
stalks, with kernel the combinations of the `f ⊗ 1 - 1 ⊗ f`.

## Main results

* `ClassicalLanglands.mulPairingTrans`, `ClassicalLanglands.mulPairingStalkTrans`
* `ClassicalLanglands.surjective_mulTensorStalk`,
  `ClassicalLanglands.mem_of_mulTensorStalk_eq_zero`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct

namespace ClassicalLanglands

/-- A tensor with a generator is zero only if the second factor is a combination of the elements
annihilating the generator. -/
theorem mem_of_balancedTmul_eq_zero {A T Q : Type u} [Ring A] [AddCommGroup T] [Module Aᵐᵒᵖ T]
    [AddCommGroup Q] [Module A Q] {m : T} (hgen : ∀ t : T, ∃ r : A, t = MulOpposite.op r • m)
    (D : AddSubgroup Q) (hann : ∀ r : A, MulOpposite.op r • m = 0 → ∀ q : Q, r • q ∈ D) {q : Q}
    (h : BalancedTensorProduct.tmul A m q = 0) : q ∈ D := by
  choose r hr using hgen
  have hwd : ∀ (t : T) (s : A), t = MulOpposite.op s • m → ∀ q : Q,
      QuotientAddGroup.mk' D (r t • q) = QuotientAddGroup.mk' D (s • q) := fun t s hs q => by
    rw [← sub_eq_zero, ← map_sub, ← sub_smul, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    refine hann _ ?_ q
    rw [MulOpposite.op_sub, sub_smul, ← hr, ← hs, sub_self]
  let φ : T →+ Q →+ Q ⧸ D := AddMonoidHom.mk'
    (fun t => (QuotientAddGroup.mk' D).comp (DistribSMul.toAddMonoidHom Q (r t)))
    fun t t' => AddMonoidHom.ext fun q => by
      change QuotientAddGroup.mk' D (r (t + t') • q) =
        QuotientAddGroup.mk' D (r t • q) + QuotientAddGroup.mk' D (r t' • q)
      rw [← map_add, ← add_smul]
      exact hwd _ _ (by rw [MulOpposite.op_add, add_smul, ← hr, ← hr]) q
  let ψ : BalancedTensorProduct A T Q →+ Q ⧸ D := BalancedTensorProduct.lift φ fun t a q => by
    change QuotientAddGroup.mk' D (r (MulOpposite.op a • t) • q) =
      QuotientAddGroup.mk' D (r t • a • q)
    rw [smul_smul]
    exact hwd _ _ (by rw [MulOpposite.op_mul, mul_smul, ← hr]) q
  have e : QuotientAddGroup.mk' D (r m • q) = 0 := (congrArg ψ h).trans (map_zero ψ)
  rw [hwd m 1 (by rw [MulOpposite.op_one, one_smul]) q, one_smul] at e
  exact (QuotientAddGroup.eq_zero_iff q).1 e

attribute [local instance] sectionsAlgebra
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing OneMemClass.one

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- Pairs act on sections of the bimodule by composition before. -/
theorem act_bimoduleSection (E : BiOperators X U) (Φ : Bidifferential X U) :
    (bidifferentialBimodule X).act (U := U) (V := U) le_rfl
        (MulOpposite.op ((toBiOperatorSheaf X).app (op U) E)) (bimoduleSection Φ) =
      bimoduleSection (bidifferentialPrecomp U E Φ) := by
  refine Eq.trans ?_ (((PresheafOfModules.toSheafify (R := biOperatorOppositeSheaf X)
    (toBiOperatorOppositeSheaf X) (M₀ := bidifferentialRightObj X)
      (toBidifferentialSheafRight X)).app (op U)).hom.map_smul
        (show (biOperatorPresheaf X ⋙ RingCat.oppositeRing).obj (op U) from
          MulOpposite.op E) Φ).symm
  refine congrArg (fun e : (biOperatorOppositeSheaf X).obj.obj (op U) =>
    e • (show (bidifferentialRightModule X).val.obj (op U) from bimoduleSection Φ))
      (MulOpposite.unop_injective ?_)
  exact ConcreteCategory.congr_hom ((biOperatorSheaf X).obj.map_id (op U)) _

/-- An operator after multiplication acts on the section as a pair before it. -/
theorem act_mulSection {E : BiOperators X U} {P : differentialOperatorsOn X U}
    (h : mulPrecomp U E = bidifferentialPostcomp P (bidifferentialMul X U)) :
    (bidifferentialBimodule X).act (U := U) (V := U) le_rfl
        (MulOpposite.op ((toBiOperatorSheaf X).app (op U) E))
        (bimoduleSection (bidifferentialMul X U)) =
      (show (differentialOperatorSheaf X).obj.obj (op U) from P) •
        bimoduleSection (bidifferentialMul X U) :=
  (act_bimoduleSection E _).trans
    ((congrArg bimoduleSection h).trans (smul_bimoduleSection P _).symm)

variable (P : PresheafOfModules.{u} (biOperatorSheaf X).obj)

/-- The unit of sheafification on the sections of the tensor product with the bimodule. -/
abbrev toSheafTensor (V : X.left.Opens) : (bidifferentialBimodule X).TensorObj P V →+
    ((bidifferentialBimodule X).sheafTensor.obj P).val.obj (op V) :=
  (((PresheafOfModules.sheafificationAdjunction (R := differentialOperatorSheaf X)
      (𝟙 (differentialOperatorSheaf X).obj)).unit.app
        ((bidifferentialBimodule X).tensor.obj P)).app (op V)).hom.toAddMonoidHom

/-- The map to the sheaf is linear over the operators. -/
theorem toSheafTensor_smul {V : X.left.Opens} (r : (differentialOperatorSheaf X).obj.obj (op V))
    (z : (bidifferentialBimodule X).TensorObj P V) :
    toSheafTensor P V (r • z) = r • toSheafTensor P V z :=
  (((PresheafOfModules.sheafificationAdjunction (R := differentialOperatorSheaf X)
      (𝟙 (differentialOperatorSheaf X).obj)).unit.app
        ((bidifferentialBimodule X).tensor.obj P)).app (op V)).hom.map_smul r z

/-- `p ↦ mul ⊗ p` on the sections over an open inside `U`. -/
def mulTensor {V : X.left.Opens} (h : V ≤ U) :
    P.obj (op V) →+ ((bidifferentialBimodule X).sheafTensor.obj P).val.obj (op V) :=
  (toSheafTensor P V).comp (AddMonoidHom.mk'
    (fun p => (bidifferentialBimodule X).tmul (M := P) (U := V) ⟨V, le_rfl⟩
      ((bidifferentialBimodule X).res (homOfLE h) (bimoduleSection (bidifferentialMul X U))) p)
    fun p q => (bidifferentialBimodule X).tmul_add (M := P) (U := V) ⟨V, le_rfl⟩ _ p q)

variable {P}

/-- The map is semilinear. -/
theorem mulTensor_smul {V : X.left.Opens} (h : V ≤ U) {E : BiOperators X U}
    {Q : differentialOperatorsOn X U}
    (hEQ : mulPrecomp U E = bidifferentialPostcomp Q (bidifferentialMul X U)) (p : P.obj (op V)) :
    mulTensor P h ((biOperatorSheaf X).obj.map (homOfLE h).op
        ((toBiOperatorSheaf X).app (op U) E) • p) =
      (differentialOperatorSheaf X).obj.map (homOfLE h).op
          (show (differentialOperatorSheaf X).obj.obj (op U) from Q) • mulTensor P h p := by
  let T := bidifferentialBimodule X
  let m := bimoduleSection (bidifferentialMul X U)
  refine Eq.trans (congrArg (toSheafTensor P V) ?_) (toSheafTensor_smul P _ _)
  refine (T.act_tmul (⟨V, le_rfl⟩ : RelativeBimodule.Nhds _ V) _ _ p).symm.trans ?_
  refine Eq.trans ?_ (T.smul_tmul (⟨V, le_rfl⟩ : RelativeBimodule.Nhds _ V) _ _ p).symm
  refine congrArg (fun t => T.tmul (⟨V, le_rfl⟩ : RelativeBimodule.Nhds _ V) t p) ?_
  refine (T.act_map_right (U := V) (homOfLE h) le_rfl _ _).trans ?_
  refine (T.res_act (V := U) (homOfLE h) le_rfl _ m).symm.trans ?_
  exact (congrArg (T.res (homOfLE h)) (act_mulSection hEQ)).trans (T.res_smul _ _ m)

/-- The map to the sheaf commutes with maps of modules. -/
theorem toSheafTensor_naturality {P' : PresheafOfModules.{u} (biOperatorSheaf X).obj} (φ : P ⟶ P')
    {V : X.left.Opens} (z : (bidifferentialBimodule X).TensorObj P V) :
    toSheafTensor P' V ((bidifferentialBimodule X).tensorMapApp φ V z) =
      ((bidifferentialBimodule X).sheafTensor.map φ).val.app (op V) (toSheafTensor P V z) :=
  congrArg (fun g => g.app (op V) z) ((PresheafOfModules.sheafificationAdjunction
    (R := differentialOperatorSheaf X) (𝟙 (differentialOperatorSheaf X).obj)).unit.naturality
      ((bidifferentialBimodule X).tensor.map φ))

/-- The map is semilinear on `U` itself. -/
theorem mulTensor_smul_self {E : BiOperators X U} {Q : differentialOperatorsOn X U}
    (hEQ : mulPrecomp U E = bidifferentialPostcomp Q (bidifferentialMul X U)) (p : P.obj (op U)) :
    mulTensor P le_rfl ((toBiOperatorSheaf X).app (op U) E • p) =
      (show (differentialOperatorSheaf X).obj.obj (op U) from Q) • mulTensor P le_rfl p := by
  have h := mulTensor_smul le_rfl hEQ p
  rwa [show (homOfLE (le_refl U)).op = 𝟙 (op U) from rfl, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at h

/-- The map commutes with maps of modules. -/
theorem mulTensor_naturality {V : X.left.Opens} (h : V ≤ U)
    {P' : PresheafOfModules.{u} (biOperatorSheaf X).obj} (φ : P ⟶ P') (p : P.obj (op V)) :
    mulTensor P' h (φ.app (op V) p) =
      ((bidifferentialBimodule X).sheafTensor.map φ).val.app (op V) (mulTensor P h p) :=
  (congrArg (toSheafTensor P' V) ((bidifferentialBimodule X).tensorMapApp_tmul φ
    (⟨V, le_rfl⟩ : RelativeBimodule.Nhds _ V) _ p).symm).trans (toSheafTensor_naturality φ _)

variable {x : X.left} (hx : x ∈ U)

variable (P) in
/-- `q ↦ mul ⊗ q` on the stalks. -/
def mulTensorStalk : DerivedTensor.stalkObj P x →+
    DerivedTensor.stalkObj ((bidifferentialBimodule X).sheafTensor.obj P).val x :=
  ((bidifferentialBimodule X).sheafTensorStalkEquiv x P).symm.toAddMonoidHom.comp
    ((bidifferentialBimodule X).stalkTmul
      (N := DerivedTensor.stalkObj P ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x))
      (mulGerm x U hx))

theorem mulTensorStalk_germ {V : X.left.Opens} (h : V ≤ U) (hxV : x ∈ V) (p : P.obj (op V)) :
    mulTensorStalk P hx (DerivedTensor.moduleGerm P V x hxV p) =
      DerivedTensor.moduleGerm _ V x hxV (mulTensor P h p) := by
  let T := bidifferentialBimodule X
  refine (T.sheafTensorStalkEquiv x P).symm_apply_eq.2 ?_
  refine Eq.trans ?_ (T.sheafTensorStalkEquiv_germ P hxV (T.tmul (U := V) ⟨V, le_rfl⟩
    (T.res (homOfLE h) (bimoduleSection (bidifferentialMul X U))) p)).symm
  refine Eq.trans ?_ (T.sectionToStalk_tmul P V hxV ⟨V, le_rfl⟩ _ p).symm
  exact congrArg (fun t => T.stalkTmul
      (N := DerivedTensor.stalkObj P ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x))
      t (DerivedTensor.moduleGerm P V x hxV p))
    (T.rightGerm_res (homOfLE h) hxV _).symm

theorem exists_moduleGerm_le (q : DerivedTensor.stalkObj P x) (hx : x ∈ U) :
    ∃ (V : X.left.Opens) (_ : V ≤ U) (hxV : x ∈ V) (p : P.obj (op V)),
      DerivedTensor.moduleGerm P V x hxV p = q := by
  obtain ⟨V, hxV, p, rfl⟩ := DerivedTensor.exists_moduleGerm_eq q
  exact ⟨V ⊓ U, inf_le_right, ⟨hxV, hx⟩, _, DerivedTensor.moduleGerm_res inf_le_left ⟨hxV, hx⟩ p⟩

/-- The stalk map is semilinear. -/
theorem mulTensorStalk_smul {E : BiOperators X U} {Q : differentialOperatorsOn X U}
    (hEQ : mulPrecomp U E = bidifferentialPostcomp Q (bidifferentialMul X U))
    (q : DerivedTensor.stalkObj P x) :
    mulTensorStalk P hx (DerivedTensor.ringGerm (biOperatorSheaf X).obj x U hx
        ((toBiOperatorSheaf X).app (op U) E) • q) =
      DerivedTensor.ringGerm (differentialOperatorSheaf X).obj x U hx
          (show (differentialOperatorSheaf X).obj.obj (op U) from Q) • mulTensorStalk P hx q := by
  obtain ⟨V, h, hxV, p, rfl⟩ := exists_moduleGerm_le q hx
  rw [mulTensorStalk_germ hx h hxV, ← DerivedTensor.ringGerm_res h hxV,
    ← DerivedTensor.moduleGerm_smul, mulTensorStalk_germ hx h hxV,
    ← DerivedTensor.ringGerm_res h hxV, ← DerivedTensor.moduleGerm_smul]
  exact congrArg _ (mulTensor_smul h hEQ p)

/-- The stalk map commutes with maps of modules. -/
theorem mulTensorStalk_naturality {P' : PresheafOfModules.{u} (biOperatorSheaf X).obj}
    (φ : P ⟶ P') (q : DerivedTensor.stalkObj P x) :
    mulTensorStalk P' hx ((DerivedTensor.moduleStalk _ x).map φ q) =
      (DerivedTensor.moduleStalk _ x).map ((bidifferentialBimodule X).sheafTensor.map φ).val
        (mulTensorStalk P hx q) := by
  obtain ⟨V, h, hxV, p, rfl⟩ := exists_moduleGerm_le q hx
  rw [DerivedTensor.moduleStalk_map_germ, mulTensorStalk_germ hx h hxV,
    mulTensorStalk_germ hx h hxV, DerivedTensor.moduleStalk_map_germ, mulTensor_naturality]

variable (U) in
/-- The sections on `U` of a module over pairs of operators, over a ring mapping to the pairs. -/
abbrev pairSectionsFunctor {Z : Type u} [Ring Z] (σ : Z →+* BiOperators X U) :
    PresheafOfModules.{u} (biOperatorSheaf X).obj ⥤ ModuleCat.{u} Z :=
  PresheafOfModules.evaluation _ (op U) ⋙
    ModuleCat.restrictScalars ((biOperatorSection X U).comp σ)

/-- The stalk of a module over pairs of operators, over a ring mapping to the pairs. -/
abbrev pairStalkFunctor {Z : Type u} [Ring Z] (σ : Z →+* BiOperators X U) :
    PresheafOfModules.{u} (biOperatorSheaf X).obj ⥤ ModuleCat.{u} Z :=
  DerivedTensor.moduleStalk _ x ⋙ ModuleCat.restrictScalars
    ((DerivedTensor.ringGerm (biOperatorSheaf X).obj x U hx).comp ((biOperatorSection X U).comp σ))

variable (X U) in
/-- Operators as sections of the sheaf of rings. -/
@[reducible]
def operatorSectionRingHom :
    differentialOperatorsOn X U →+* (differentialOperatorSheaf X).obj.obj (@op X.left.Opens U) :=
  RingHom.id (differentialOperatorsOn X U)

/-- The germ of an operator in the stalk of the sheaf of rings. -/
@[reducible]
def operatorGermRingHom : differentialOperatorsOn X U →+*
    DerivedTensor.ringStalk (differentialOperatorSheaf X).obj x :=
  (DerivedTensor.ringGerm (differentialOperatorSheaf X).obj x U hx).comp
    (RingHom.id (differentialOperatorsOn X U))

variable (U) in
/-- The sections on `U` of a sheaf of `D_X`-modules, over a ring mapping to the operators. -/
abbrev operatorSectionsFunctor {Z : Type u} [Ring Z] (τ : Z →+* differentialOperatorsOn X U) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} Z :=
  SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op U) ⋙
    ModuleCat.restrictScalars ((operatorSectionRingHom X U).comp τ)

/-- The stalk of a sheaf of `D_X`-modules, over a ring mapping to the operators. -/
abbrev operatorStalkFunctor {Z : Type u} [Ring Z] (τ : Z →+* differentialOperatorsOn X U) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} Z :=
  SheafOfModules.forget _ ⋙ DerivedTensor.moduleStalk _ x ⋙ ModuleCat.restrictScalars
    ((operatorGermRingHom hx).comp τ)

variable {Z : Type u} [Ring Z] (σ : Z →+* BiOperators X U) (τ : Z →+* differentialOperatorsOn X U)

/-- Germs from the sections to the stalk. -/
def pairGermTrans : pairSectionsFunctor U σ ⟶ pairStalkFunctor hx σ where
  app P := ModuleCat.ofHom (X := (pairSectionsFunctor U σ).obj P)
    (Y := (pairStalkFunctor hx σ).obj P)
    { toFun := fun p : P.obj (op U) => DerivedTensor.moduleGerm P U x hx p
      map_add' := map_add (DerivedTensor.moduleGerm P U x hx)
      map_smul' := fun _ (p : P.obj (op U)) => DerivedTensor.moduleGerm_smul hx _ p }
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun p =>
    (DerivedTensor.moduleStalk_map_germ φ hx p).symm)

/-- Germs from the sections to the stalk, for sheaves of `D_X`-modules. -/
def operatorGermTrans : operatorSectionsFunctor U τ ⟶ operatorStalkFunctor hx τ where
  app N := ModuleCat.ofHom (X := (operatorSectionsFunctor U τ).obj N)
    (Y := (operatorStalkFunctor hx τ).obj N)
    { toFun := fun p : N.val.obj (op U) => DerivedTensor.moduleGerm N.val U x hx p
      map_add' := map_add (DerivedTensor.moduleGerm N.val U x hx)
      map_smul' := fun _ (p : N.val.obj (op U)) => DerivedTensor.moduleGerm_smul hx _ p }
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun p =>
    (DerivedTensor.moduleStalk_map_germ φ.val hx p).symm)

variable (hστ : ∀ z, mulPrecomp U (σ z) = bidifferentialPostcomp (τ z) (bidifferentialMul X U))

/-- `p ↦ mul ⊗ p` over `Z`. -/
def mulPairingTrans : pairSectionsFunctor U σ ⟶
    (bidifferentialBimodule X).sheafTensor ⋙ operatorSectionsFunctor U τ where
  app P := ModuleCat.ofHom (X := (pairSectionsFunctor U σ).obj P)
    (Y := (operatorSectionsFunctor U τ).obj ((bidifferentialBimodule X).sheafTensor.obj P))
    { toFun := fun p : P.obj (op U) => mulTensor P (le_refl U) p
      map_add' := map_add (mulTensor P (le_refl U))
      map_smul' := fun z (p : P.obj (op U)) => mulTensor_smul_self (hστ z) p }
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun p => mulTensor_naturality le_rfl φ p)

/-- `q ↦ mul ⊗ q` on stalks over `Z`. -/
def mulPairingStalkTrans : pairStalkFunctor hx σ ⟶
    (bidifferentialBimodule X).sheafTensor ⋙ operatorStalkFunctor hx τ where
  app P := ModuleCat.ofHom (X := (pairStalkFunctor hx σ).obj P)
    (Y := (operatorStalkFunctor hx τ).obj ((bidifferentialBimodule X).sheafTensor.obj P))
    { toFun := fun q : DerivedTensor.stalkObj P x => mulTensorStalk P hx q
      map_add' := map_add (mulTensorStalk P hx)
      map_smul' := fun z (q : DerivedTensor.stalkObj P x) => mulTensorStalk_smul hx (hστ z) q }
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun q => mulTensorStalk_naturality hx φ q)

/-- Tensoring with multiplication commutes with taking germs. -/
theorem mulPairingTrans_germ : mulPairingTrans σ τ hστ ≫
      Functor.whiskerLeft (bidifferentialBimodule X).sheafTensor (operatorGermTrans hx τ) =
    pairGermTrans hx σ ≫ mulPairingStalkTrans hx σ τ hστ :=
  NatTrans.ext <| funext fun P => ModuleCat.hom_ext <| LinearMap.ext fun p =>
    (mulTensorStalk_germ (P := P) hx le_rfl hx p).symm

end Ring

section Field

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  {x : X.left} (hx : x ∈ U) (P : PresheafOfModules.{u} (biOperatorSheaf X).obj)

include hU c in
/-- **Multiplication generates the stalks of the tensor product.** -/
theorem surjective_mulTensorStalk : Function.Surjective (mulTensorStalk P hx) := by
  intro y
  suffices h : ∀ z, ∃ q, (bidifferentialBimodule X).stalkTmul
      (N := DerivedTensor.stalkObj P ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x))
      (mulGerm x U hx) q = z by
    obtain ⟨q, hq⟩ := h ((bidifferentialBimodule X).sheafTensorStalkEquiv x P y)
    exact ⟨q, (AddEquiv.symm_apply_eq _).2 hq⟩
  intro z
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | tmul t q =>
    obtain ⟨r, rfl⟩ := exists_eq_smul_mulGerm hU c hx t
    exact ⟨r • q, ((bidifferentialBimodule X).stalkTmul_smul (mulGerm x U hx) r q).symm⟩
  | add a b ha hb =>
    obtain ⟨q, hq⟩ := ha
    obtain ⟨q', hq'⟩ := hb
    exact ⟨q + q', (map_add _ _ _).trans ((congrArg₂ (· + ·) hq hq').trans (map_add _ _ _).symm)⟩

include hU c in
/-- **The kernel of tensoring with multiplication on stalks.** -/
theorem mem_of_mulTensorStalk_eq_zero (q : DerivedTensor.stalkObj P x)
    (h : mulTensorStalk P hx q = 0) :
    q ∈ ⨆ f : Γ(X.left, U), (DistribSMul.toAddMonoidHom (DerivedTensor.stalkObj P x)
      (show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from
        biGerm x U hx (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f))).range := by
  refine mem_of_balancedTmul_eq_zero (T := (bidifferentialBimodule X).RightStalk x)
    (A := biStalk X x)
    (Q := DerivedTensor.stalkObj P ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x))
    (m := mulGerm x U hx) (exists_eq_smul_mulGerm hU c hx) _
    (fun r hr q => ?_)
    (((bidifferentialBimodule X).sheafTensorStalkEquiv x P).symm.map_eq_zero_iff.1 h)
  have hr' := mem_of_smul_mulGerm_eq_zero hU c hx r hr
  clear hr h
  induction hr' using AddSubgroup.iSup_induction' with
  | hp f r hr =>
    obtain ⟨s, rfl⟩ := hr
    exact AddSubgroup.mem_iSup_of_mem f
      ⟨(show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from s) •
        (show DerivedTensor.stalkObj P x from q),
        (mul_smul _ _ (show DerivedTensor.stalkObj P x from q)).symm⟩
  | h1 => rw [zero_smul]; exact zero_mem _
  | hadd r r' _ _ h₁ h₂ => rw [add_smul]; exact add_mem h₁ h₂

end Field

end ClassicalLanglands

end
