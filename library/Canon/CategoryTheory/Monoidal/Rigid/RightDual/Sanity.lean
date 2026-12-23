import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Canon.RingTheory.GradedAlgebra.GroupGraded
import Canon.Lemmas.Bicategory.LocallyDiscreteDuals
import Canon.Lemmas.Bicategory.SignLineDual
import Canon.Lemmas.CategoryTheory.GroupGradedObj.Grading
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

universe u

open CategoryTheory MonoidalCategory Limits Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.RightDualSanity

/-- Every finite-dimensional vector space has a right dual (Mathlib's `FGModuleCat`). -/
theorem fgModuleCat_hasRightDual (K : Type u) [Field K] (V : FGModuleCat.{u} K) :
    Nonempty (HasRightDual V) :=
  ⟨inferInstance⟩

/-- Degenerate case: the unit object is its own right dual, with coevaluation
`1 ≅ 1 ⊗ 1` and evaluation `1 ⊗ 1 ≅ 1` the unit isomorphism (Mathlib's `exactPairingUnit`). -/
theorem unit_rightDual_coevaluation_evaluation (C : Type*) [Category C] [MonoidalCategory C] :
    (𝟙_ C)ᘁ = 𝟙_ C ∧ η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv ∧
      ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom :=
  ⟨rfl, rfl, rfl⟩

/-- Test, easiest instance: the multiplication (trace) pairing of the Frobenius algebra `ℚ`
is non-degenerate. -/
theorem mul_nondegenerate : (LinearMap.mul ℚ ℚ).Nondegenerate :=
  ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩

/-- The shift form `b(x, y) = Σ_i x_i y_(i+1)` on `ℕ →₀ ℚ`. -/
noncomputable def shiftForm : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun i => Finsupp.lapply (i + 1)

theorem shiftForm_apply (x y : ℕ →₀ ℚ) : shiftForm x y = x.sum fun i a => a * y (i + 1) := by
  simp [shiftForm, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]

/-- Non-instance (two-sidedness): the shift form on `ℕ →₀ ℚ` is left-separating
(`b(x, e_(j+1)) = x_j`) but not non-degenerate, since `b(x, e_0) = 0` for every `x`. -/
theorem shiftForm_separatingLeft_not_nondegenerate :
    shiftForm.SeparatingLeft ∧ ¬ shiftForm.Nondegenerate := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · ext j
    simpa [shiftForm_apply, Finsupp.single_apply] using hx (Finsupp.single (j + 1) 1)
  · have := h.2 (Finsupp.single 0 1) fun x => by simp [shiftForm_apply]
    simpa using congrArg (· 0) this

section WeakRigidity

variable (G : Type) [Group G]

/-- `g ↦ g⁻¹` on `Discrete G`, as a functor to `(Cᵒᵖ)ᴹᵒᵖ`. -/
def discreteDual : Discrete G ⥤ (Discrete G)ᵒᵖᴹᵒᵖ :=
  Discrete.functor fun g => MonoidalOpposite.mop (op (Discrete.mk g⁻¹))

omit [Group G] in
lemma discreteDual_hom_ext {X Y : (Discrete G)ᵒᵖᴹᵒᵖ} (f g : X ⟶ Y) : f = g :=
  Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The inversion functor is monoidal, `(gh)⁻¹ = h⁻¹ g⁻¹`. -/
instance : (discreteDual G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (congrArg (fun g : G => MonoidalOpposite.mop (op (Discrete.mk g)))
        inv_one.symm)
      μIso := fun X Y => eqToIso (congrArg
        (fun g : G => MonoidalOpposite.mop (op (Discrete.mk g))) (mul_inv_rev X.as Y.as).symm)
      μIso_hom_natural_left := fun _ _ => discreteDual_hom_ext G _ _
      μIso_hom_natural_right := fun _ _ => discreteDual_hom_ext G _ _
      associativity := fun _ _ _ => discreteDual_hom_ext G _ _
      left_unitality := fun _ => discreteDual_hom_ext G _ _
      right_unitality := fun _ => discreteDual_hom_ext G _ _ }

/-- The weakly rigid structure of `Discrete G`, `T* = T⁻¹`. -/
def discreteWeakRigidity : WeakRigidity (Discrete G) where
  dual := discreteDual G
  dualDual := Discrete.natIso fun X => Discrete.eqToIso (inv_inv X.as)
  adjLeft T := Adjunction.mkOfHomEquiv
    { homEquiv := fun S U =>
        { toFun := fun f => Discrete.eqToHom (by
            have h : T.as⁻¹ * S.as = U.as := Discrete.eq_of_hom f
            show S.as = T.as * U.as
            rw [← h, mul_inv_cancel_left])
          invFun := fun f => Discrete.eqToHom (by
            have h : S.as = T.as * U.as := Discrete.eq_of_hom f
            show T.as⁻¹ * S.as = U.as
            rw [h, inv_mul_cancel_left])
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  adjRight U := Adjunction.mkOfHomEquiv
    { homEquiv := fun S T =>
        { toFun := fun f => Discrete.eqToHom (by
            have h : S.as * U.as⁻¹ = T.as := Discrete.eq_of_hom f
            show S.as = T.as * U.as
            rw [← h, inv_mul_cancel_right])
          invFun := fun f => Discrete.eqToHom (by
            have h : S.as = T.as * U.as := Discrete.eq_of_hom f
            show S.as * U.as⁻¹ = T.as
            rw [h, mul_inv_cancel_right])
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  adjLeft_natural _ _ _ _ := Subsingleton.elim _ _
  adjRight_natural _ _ _ _ := Subsingleton.elim _ _

/-- Instance: for every (possibly non-abelian) group `G`, `Discrete G` is weakly rigid with
`T* = T⁻¹`: `S = TU ⟺ T⁻¹S = U ⟺ SU⁻¹ = T`. -/
theorem weakRigidity_discrete_group : Nonempty (WeakRigidity (Discrete G)) :=
  ⟨discreteWeakRigidity G⟩

end WeakRigidity

/-- Non-instance: `Discrete ℕ` (Mathlib's instance is `Discrete.addMonoidal`, `⊗ = +`) is not
weakly rigid: `Hom(0, 1 ⊗ U)` is empty while `Hom(1* ⊗ 0, U)` is not for `U = 1* ⊗ 0`. -/
theorem weakRigidity_discrete_nat_isEmpty : IsEmpty (WeakRigidity (Discrete ℕ)) :=
  ⟨fun W => by
    have h := Discrete.eq_of_hom ((W.adjLeft ⟨1⟩).homEquiv ⟨0⟩ _ (𝟙 _))
    simp at h
    omega⟩

section WeakRigidityLaws

variable {C : Type*} [Category C] [MonoidalCategory C] (W : WeakRigidity C)

/-- Property (the first correspondence at `S = 𝟙`): in a weakly rigid category the morphisms
`𝟙 ⟶ T ⊗ U` correspond to the morphisms `T* ⟶ U`. -/
theorem weakRigidity_unit_hom_equiv_left (T U : C) :
    Nonempty ((𝟙_ C ⟶ T ⊗ U) ≃ ((W.dual.obj T).unmop.unop ⟶ U)) :=
  ⟨((W.adjLeft T).homEquiv (𝟙_ C) U).symm.trans ((ρ_ _).homCongr (Iso.refl U))⟩

/-- Property (the second correspondence at `S = 𝟙`): the morphisms `𝟙 ⟶ T ⊗ U` correspond to
the morphisms `U* ⟶ T` as well, so `Hom(T*, U) ≃ Hom(U*, T)`. -/
theorem weakRigidity_unit_hom_equiv_right (T U : C) :
    Nonempty ((𝟙_ C ⟶ T ⊗ U) ≃ ((W.dual.obj U).unmop.unop ⟶ T)) :=
  ⟨((W.adjRight U).homEquiv (𝟙_ C) T).symm.trans ((λ_ _).homCongr (Iso.refl T))⟩

/-- Property: the duality reverses the order of a tensor product, `(T ⊗ U)* ≅ U* ⊗ T*`. -/
theorem weakRigidity_dual_tensor (T U : C) :
    Nonempty ((W.dual.obj (T ⊗ U)).unmop.unop ≅
      (W.dual.obj U).unmop.unop ⊗ (W.dual.obj T).unmop.unop) :=
  ⟨((unmopFunctor Cᵒᵖ).mapIso (Functor.Monoidal.μIso W.dual T U)).unop⟩

/-- Property: the dual of the unit object is the unit object. -/
theorem weakRigidity_dual_unit : Nonempty ((W.dual.obj (𝟙_ C)).unmop.unop ≅ 𝟙_ C) :=
  ⟨((unmopFunctor Cᵒᵖ).mapIso (Functor.Monoidal.εIso W.dual)).unop⟩

/-- Property: the duality is an involution, `T** ≅ T`. -/
theorem weakRigidity_dual_dual (T : C) :
    Nonempty ((W.dual.obj (W.dual.obj T).unmop.unop).unmop.unop ≅ T) :=
  ⟨W.dualDual.app T⟩

/-- Property (the dual is no free choice): two weakly rigid structures on one category have
isomorphic duals, both `T* ⊗ -` being left adjoint to `T ⊗ -`. -/
theorem weakRigidity_dual_unique (W' : WeakRigidity C) (T : C) :
    Nonempty ((W.dual.obj T).unmop.unop ≅ (W'.dual.obj T).unmop.unop) :=
  ⟨(ρ_ _).symm ≪≫ ((W.adjLeft T).leftAdjointUniq (W'.adjLeft T)).app (𝟙_ C) ≪≫ ρ_ _⟩

/-- Link with Mathlib's duals: an object `T` with a right dual `Tᘁ` (an exact pairing of `T` and
`Tᘁ`) has weak dual `T* ≅ Tᘁ`, because `Tᘁ ⊗ -` is left adjoint to `T ⊗ -` too. -/
theorem weakRigidity_dual_iso_rightDual (T : C) [HasRightDual T] :
    Nonempty ((W.dual.obj T).unmop.unop ≅ Tᘁ) :=
  ⟨(ρ_ _).symm ≪≫
    ((W.adjLeft T).leftAdjointUniq (tensorLeftAdjunction T Tᘁ)).app (𝟙_ C) ≪≫ ρ_ _⟩

/-- Link with Mathlib's duals: an object `T` with a left dual `ᘁT` has weak dual `T* ≅ ᘁT`,
because `- ⊗ ᘁT` is left adjoint to `- ⊗ T` too. -/
theorem weakRigidity_dual_iso_leftDual (T : C) [HasLeftDual T] :
    Nonempty ((W.dual.obj T).unmop.unop ≅ ᘁT) :=
  ⟨(λ_ _).symm ≪≫
    ((W.adjRight T).leftAdjointUniq (tensorRightAdjunction (ᘁT) T)).app (𝟙_ C) ≪≫ λ_ _⟩

include W in
/-- Consequence: in a weakly rigid category the left and the right dual of an object that has
both are isomorphic; the weak dual is a two-sided dual. -/
theorem weakRigidity_leftDual_iso_rightDual (T : C) [HasLeftDual T] [HasRightDual T] :
    Nonempty ((ᘁT) ≅ Tᘁ) :=
  (weakRigidity_dual_iso_leftDual W T).elim fun e =>
    (weakRigidity_dual_iso_rightDual W T).map fun e' => e.symm ≪≫ e'

end WeakRigidityLaws

section ThinModel

open Bicategory MonoidalBicategory

variable (A : Type) [AddCommMonoid A]

/-- Objects of the thin model on a commutative monoid `A`. -/
@[ext] structure ThinObj (A : Type) : Type where
  /-- The element of `A`. -/
  val : A

/-- 1-cells of the thin model, equalities of objects. -/
structure ThinCell {A : Type} (a b : ThinObj A) : Type where
  /-- The equality of source and target. -/
  eq : a = b

/-- One 2-cell between any two 1-cells. -/
instance {A : Type} (a b : ThinObj A) : Category (ThinCell a b) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The invertible 2-cell between any two 1-cells of the thin model. -/
def thinIso {A : Type} {a b : ThinObj A} (f g : ThinCell a b) : f ≅ g :=
  ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The thin bicategory. -/
instance : Bicategory (ThinObj A) where
  Hom := ThinCell
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := thinIso _ _
  leftUnitor _ := thinIso _ _
  rightUnitor _ := thinIso _ _

variable {A}

/-- The tensor of the thin model, adding objects. -/
def thinTensor : ThinObj A × ThinObj A ⥤ᵖ ThinObj A where
  obj a := ⟨a.1.val + a.2.val⟩
  map f := ⟨by rw [f.1.eq, f.2.eq]⟩
  map₂ _ := PUnit.unit
  mapId _ := thinIso _ _
  mapComp _ _ := thinIso _ _

/-- Strong transformations into the thin model. -/
def thinTrans {B : Type*} [Bicategory B] {F G : B ⥤ᵖ ThinObj A} (hc : ∀ a, F.obj a = G.obj a) :
    F ⟶ G where
  app a := ⟨hc a⟩
  naturality _ := thinIso _ _

/-- Equivalences of pseudofunctors into the thin model. -/
def thinEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ ThinObj A) (hc : ∀ a, F.obj a = G.obj a) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := thinTrans hc)
    (g := thinTrans fun a => (hc a).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => thinIso _ _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => thinIso _ _) fun _ => rfl)

variable (A)

/-- Tensor and associator of the thin model. -/
def thinS : TensorAssociator (ThinObj A) :=
  ⟨thinTensor, thinEquiv _ _ fun _ => ThinObj.ext (add_assoc _ _ _)⟩

/-- Unit (`0`) and unitors of the thin model. -/
def thinU : TensorUnit (thinS A) :=
  ⟨⟨0⟩, thinEquiv _ _ fun _ => ThinObj.ext (zero_add _),
    thinEquiv _ _ fun _ => ThinObj.ext (add_zero _)⟩

/-- The monoidal bicategory of the thin model. -/
def thinM : MonoidalBicategory (ThinObj A) where
  toTensorAssociator := thinS A
  pentagonator := ⟨fun _ _ _ _ => thinIso _ _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := thinU A
  twoUnitors := ⟨fun _ _ => thinIso _ _, fun _ _ => rfl, fun _ _ => thinIso _ _,
    fun _ _ => rfl, fun _ _ => thinIso _ _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The symmetric monoidal structure of the thin model (braiding `a + b = b + a`). -/
def thinSm : SymmetricMonoidalBicategory (thinM A).toTensorAssociator (thinM A).pentagonator
    (thinM A).associahedron (thinM A).tensorUnit (thinM A).twoUnitors :=
  ⟨⟨⟨thinEquiv _ _ fun _ => ThinObj.ext (add_comm _ _), ⟨fun _ _ _ => thinIso _ _,
      fun _ _ _ => rfl, fun _ _ _ => thinIso _ _, fun _ _ _ => rfl⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨fun _ _ => thinIso _ _, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl⟩

/-- Instance: the thin symmetric monoidal bicategory on `ℤ` admits duals for objects: `x` is
the left object of the dual pair `⟨x, -x⟩_d`. -/
theorem admitsDualsForObjects_thin_int : (thinM ℤ).AdmitsDualsForObjects (thinSm ℤ) := fun x =>
  ⟨⟨x, ⟨-x.val⟩, ⟨ThinObj.ext (add_neg_cancel x.val)⟩,
    ⟨ThinObj.ext (neg_add_cancel x.val).symm⟩, thinIso _ _, thinIso _ _⟩, rfl⟩

/-- Non-instance: the thin symmetric monoidal bicategory on `ℕ` does not admit duals for
objects: the object `1` is the left object of no dual pair, since an evaluation
`1 ⊗ r ⟶ I` needs `1 + r = 0` (the unit `0` is dualizable, so ⸢some object⸣ is not enough). -/
theorem not_admitsDualsForObjects_thin_nat : ¬ (thinM ℕ).AdmitsDualsForObjects (thinSm ℕ) :=
  fun h => by
    obtain ⟨P, hP⟩ := h ⟨1⟩
    have h0 : (1 : ℕ) + P.right.val = 0 := by
      have := congrArg ThinObj.val P.ev.eq
      rw [hP] at this
      exact this
    omega

end ThinModel

section LocallyDiscreteModel

open Bicategory MonoidalBicategory

universe v₁ u₁

/-- The definition in the words of the source: every object `x` has an object `x*` and 1-cells
`e : x ⊗ x* ⟶ I`, `c : I ⟶ x* ⊗ x` whose two zigzag composites are isomorphic to the
identities of `x` and of `x*`. -/
theorem admitsDualsForObjects_iff_exists_zigzag {B : Type*} [Bicategory B]
    (M : MonoidalBicategory B)
    (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
      M.tensorUnit M.twoUnitors) :
    M.AdmitsDualsForObjects Sm ↔ ∀ x : B, ∃ (y : B) (e : M.tensorObj x y ⟶ M.tensorUnit.unit)
      (c : M.tensorUnit.unit ⟶ M.tensorObj y x),
        Nonempty (M.leftCuspPath e c ≅ 𝟙 x) ∧ Nonempty (M.rightCuspPath e c ≅ 𝟙 y) := by
  constructor
  · intro h x
    obtain ⟨P, rfl⟩ := h x
    exact ⟨P.right, P.ev, P.coev, ⟨P.cuspLeft⟩, ⟨P.cuspRight⟩⟩
  · rintro h x
    obtain ⟨y, e, c, ⟨α⟩, ⟨β⟩⟩ := h x
    exact ⟨⟨x, y, e, c, α, β⟩, rfl⟩

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The case of a symmetric monoidal category `C`, seen as a symmetric monoidal 2-category with
identity 2-cells only: it admits duals for objects exactly when every object of `C` has a dual,
an exact pairing with some object. Here the cusp isomorphisms are the two triangle identities
of the pairing, which an arbitrary evaluation and coevaluation do not satisfy. -/
theorem admitsDualsForObjects_locallyDiscrete_iff :
    (LocallyDiscrete.monoidalBicategory C).AdmitsDualsForObjects
        (LocallyDiscrete.symmetricMonoidalBicategory C) ↔
      ∀ Y : C, ∃ X : C, Nonempty (ExactPairing X Y) :=
  ⟨fun h Y => (LocallyDiscrete.exists_dualPair_left_eq_iff Y).1 (h ⟨Y⟩),
    fun h x => (LocallyDiscrete.exists_dualPair_left_eq_iff x.as).2 (h x.as)⟩

/-- A rigid symmetric monoidal category admits duals for objects as a 2-category. -/
theorem admitsDualsForObjects_locallyDiscrete_of_rightRigid [RightRigidCategory C] :
    (LocallyDiscrete.monoidalBicategory C).AdmitsDualsForObjects
      (LocallyDiscrete.symmetricMonoidalBicategory C) :=
  (admitsDualsForObjects_locallyDiscrete_iff C).2 fun Y =>
    ⟨Yᘁ, ⟨BraidedCategory.exactPairing_swap Y Yᘁ⟩⟩

omit [SymmetricCategory C] in
/-- In the 2-category of a monoidal category the unit object is dualizable: it is the left
object of a dual pair. -/
theorem exists_dualPair_left_eq_unit :
    ∃ P : (LocallyDiscrete.monoidalBicategory C).DualPair, P.left = ⟨𝟙_ C⟩ :=
  (LocallyDiscrete.exists_dualPair_left_eq_iff (𝟙_ C)).2 ⟨𝟙_ C, ⟨inferInstance⟩⟩

/-- In the 2-category of a symmetric monoidal category the dual of a dualizable object is
dualizable: the right object of a dual pair is the left object of another one. -/
theorem exists_dualPair_left_eq_right (P : (LocallyDiscrete.monoidalBicategory C).DualPair) :
    ∃ Q : (LocallyDiscrete.monoidalBicategory C).DualPair, Q.left = P.right :=
  (LocallyDiscrete.exists_dualPair_left_eq_iff P.right.as).2
    ⟨P.left.as, ⟨@BraidedCategory.exactPairing_swap C _ _ _ P.right.as P.left.as
      (LocallyDiscrete.exactPairingOfDualPair P)⟩⟩

/-- Instance with 1-cells that are not determined by their ends: the finite-dimensional rational
vector spaces admit duals for objects. The evaluation and the coevaluation of a space are linear
maps, and the cusp isomorphisms say that they satisfy the triangle identities. -/
theorem admitsDualsForObjects_fgModuleCat_rat :
    (LocallyDiscrete.monoidalBicategory (FGModuleCat ℚ)).AdmitsDualsForObjects
      (LocallyDiscrete.symmetricMonoidalBicategory (FGModuleCat ℚ)) :=
  admitsDualsForObjects_locallyDiscrete_of_rightRigid _

/-- Non-instance with 1-cells that are not determined by their ends: the abelian groups under
the tensor product do not admit duals for objects. For `x = ℤ/2` and every `x*` there are
1-cells `x ⊗ x* ⟶ ℤ` and `ℤ ⟶ x* ⊗ x`, the zero maps, but no choice of them satisfies the
zigzag identity at `x`. -/
theorem not_admitsDualsForObjects_moduleCat_int :
    ¬ (LocallyDiscrete.monoidalBicategory (ModuleCat.{0} ℤ)).AdmitsDualsForObjects
      (LocallyDiscrete.symmetricMonoidalBicategory (ModuleCat.{0} ℤ)) := fun h => by
  obtain ⟨X, ⟨hX⟩⟩ :=
    (admitsDualsForObjects_locallyDiscrete_iff (ModuleCat.{0} ℤ)).1 h (ModuleCat.of ℤ (ZMod 2))
  exact (ModuleCat.isEmpty_exactPairing_zmod_two X).false hX

/-- Instance with signs: the sign lines under the sum, with the Koszul symmetry, admit duals
for objects; the dual of the line `a` is the line `-a`. -/
theorem admitsDualsForObjects_koszulLines :
    SignLine.sumBicat.AdmitsDualsForObjects SignLine.koszulSym := fun x =>
  ⟨SignLine.dualPair x.as 0, rfl⟩

/-- In the sign lines the cusp isomorphisms are a condition on the evaluation and the
coevaluation: in every dual pair the two have the same sign, although 1-cells `a ⊗ (-a) ⟶ 0`
and `0 ⟶ (-a) ⊗ a` of both signs exist. -/
theorem sgn_ev_eq_sgn_coev_of_dualPair (P : SignLine.sumBicat.DualPair) :
    SignLine.sgn P.ev = SignLine.sgn P.coev :=
  SignLine.sgn_ev_eq_sgn_coev P

end LocallyDiscreteModel

/-- Instance: the functor picking `true` in the preorder `false ≤ true` is dominant. -/
theorem isSubobjectDominant_const_true :
    ((Functor.const (Discrete PUnit.{1})).obj true).IsSubobjectDominant := fun Y =>
  ⟨⟨PUnit.unit⟩, homOfLE (Bool.le_true Y), ⟨fun _ _ _ => Subsingleton.elim _ _⟩⟩

/-- Non-instance: the functor picking `false` is not dominant (`true` is not a subobject of
`false`), although every object is a quotient of `false`. -/
theorem not_isSubobjectDominant_const_false :
    ¬ ((Functor.const (Discrete PUnit.{1})).obj false).IsSubobjectDominant := fun h => by
  obtain ⟨_, f, _⟩ := h true
  have hf : true ≤ false := leOfHom f
  exact absurd hf (by decide)

/-- Non-instance: the functor picking the one-point type is not dominant (`Bool` has no
monomorphism to `PUnit`), although every type maps to `PUnit`. -/
theorem not_isSubobjectDominant_const_punit :
    ¬ ((Functor.const (Discrete PUnit.{1})).obj PUnit.{1}).IsSubobjectDominant := fun h => by
  obtain ⟨_, f, hf⟩ := h (ULift.{0} Bool)
  have := (mono_iff_injective f).1 hf (a₁ := ⟨true⟩) (a₂ := ⟨false⟩) rfl
  simp at this

section Grading

variable (C : Type u) [Category.{u} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- Degenerate case: every such category has the trivial grading by the trivial group. -/
theorem groupGrading_trivial : Nonempty (MonoidalCategory.GroupGrading PUnit.{1} C) :=
  ⟨{ component := fun _ _ => True
     isClosedUnderIsomorphisms := fun _ => ⟨fun _ _ => trivial⟩
     containsZero := fun _ =>
       ⟨⟨⨁ fun i : PEmpty.{1} => i.elim,
         (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun j => j.elim), trivial⟩⟩
     hom_eq_zero := fun hgh => absurd (Subsingleton.elim _ _) hgh
     exists_iso_biproduct := fun X => ⟨{PUnit.unit}, fun _ => X, fun _ => trivial,
       ⟨{ hom := biproduct.lift fun _ => 𝟙 X
          inv := biproduct.π _ ⟨PUnit.unit, Finset.mem_singleton_self _⟩
          inv_hom_id := biproduct.hom_ext _ _ fun j => by
            obtain rfl : j = ⟨PUnit.unit, Finset.mem_singleton_self _⟩ := Subsingleton.elim _ _
            simp }⟩⟩
     tensor_mem := fun _ _ => trivial }⟩

variable {C}

/-- Degenerate case: a grading by the trivial group has `C_1 = C` (the zero object lies in
`C_1`, so the decomposition of every object is forced). -/
theorem groupGrading_component_one_eq_top (gr : MonoidalCategory.GroupGrading PUnit.{1} C) :
    gr.component 1 = ⊤ := by
  funext X
  refine propext ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct X
  have := gr.isClosedUnderIsomorphisms 1
  have := gr.containsZero 1
  by_cases h1 : (1 : PUnit.{1}) ∈ s
  · let i : s := ⟨1, h1⟩
    have : Unique s := ⟨⟨i⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    exact (gr.component 1).prop_of_iso (e ≪≫ biproductUniqueIso Y).symm (hY i)
  · have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => h1 (by simpa using hk)
    subst hs
    refine ObjectProperty.prop_of_isZero _ (IsZero.of_iso ?_ e)
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext' _ _ fun j => (Finset.notMem_empty _ j.2).elim

/-- If `Y_h` (`h ≠ 1`) is a homogeneous summand of `𝟙_ C`, then `Y_h ⊗ X = 0` for
every homogeneous `X`: `Y_h ⊗ X` is a retract of `𝟙_ C ⊗ X ≅ X` through maps between
`C_{hg}` and `C_g`. -/
theorem groupGrading_id_summand_tensor_eq_zero {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) {s : Finset G} {Y : s → C}
    (hY : ∀ i : s, gr.component i (Y i)) (e : 𝟙_ C ≅ ⨁ Y) (h : s) (hh : (h : G) ≠ 1)
    {g : G} {X : C} (hX : gr.component g X) : 𝟙 (Y h ⊗ X) = 0 := by
  have hι : (biproduct.ι Y h ≫ e.inv) ≫ (e.hom ≫ biproduct.π Y h) = 𝟙 (Y h) := by simp
  have hz : ((biproduct.ι Y h ≫ e.inv) ▷ X ≫ (λ_ X).hom) = 0 :=
    gr.hom_eq_zero (g := (h : G) * g) (h := g) (by simpa using hh)
      (gr.tensor_mem (hY h) hX) hX _
  calc 𝟙 (Y h ⊗ X) = ((biproduct.ι Y h ≫ e.inv) ▷ X ≫ (λ_ X).hom) ≫
        ((λ_ X).inv ≫ (e.hom ≫ biproduct.π Y h) ▷ X) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hι,
            id_whiskerRight]
    _ = 0 := by rw [hz, zero_comp]

/-- Characterisation: the unit lies in the trivial component, `1 ∈ C_1` (with `⊗` biadditive,
every summand `1_h` of `1 = ⊕_h 1_h` with `h ≠ 1` is zero). -/
theorem groupGrading_unit_mem {G : Type*} [Group G] (gr : MonoidalCategory.GroupGrading G C) :
    gr.component 1 (𝟙_ C) := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct (𝟙_ C)
  have htotY : ∑ j, biproduct.π Y j ≫ biproduct.ι Y j = 𝟙 (⨁ Y) :=
    IsBilimit.total (biproduct.isBilimit Y)
  have := gr.isClosedUnderIsomorphisms 1
  have := gr.containsZero 1
  have hzero : ∀ h : s, (h : G) ≠ 1 → 𝟙 (Y h) = 0 := by
    intro h hh
    have htot : 𝟙 (𝟙_ C) = ∑ k, (e.hom ≫ biproduct.π Y k) ≫ (biproduct.ι Y k ≫ e.inv) := by
      calc 𝟙 (𝟙_ C) = e.hom ≫ 𝟙 (⨁ Y) ≫ e.inv := by simp
        _ = _ := by
          rw [← htotY, Preadditive.sum_comp, Preadditive.comp_sum]
          simp only [Category.assoc]
    have : Y h ◁ 𝟙 (𝟙_ C) = 0 := by
      rw [htot, whiskerLeft_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [whiskerLeft_comp, ← Category.id_comp (Y h ◁ (biproduct.ι Y k ≫ e.inv)),
        groupGrading_id_summand_tensor_eq_zero gr hY e h hh (hY k), zero_comp, comp_zero]
    calc 𝟙 (Y h) = (ρ_ (Y h)).inv ≫ Y h ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (Y h)).hom := by simp
      _ = 0 := by rw [this, zero_comp, comp_zero]
  by_cases h1 : (1 : G) ∈ s
  · let i : s := ⟨1, h1⟩
    refine (gr.component 1).prop_of_iso ?_ (hY i)
    refine ⟨biproduct.ι Y i ≫ e.inv, e.hom ≫ biproduct.π Y i, by simp, ?_⟩
    rw [← cancel_epi e.inv, ← cancel_mono e.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← htotY, Finset.sum_eq_single i]
    · intro k _ hk
      have hk1 : (k : G) ≠ 1 := fun h => hk (Subtype.ext h)
      rw [show biproduct.π Y k ≫ biproduct.ι Y k = biproduct.π Y k ≫ 𝟙 (Y k) ≫
        biproduct.ι Y k by simp, hzero k hk1]
      simp
    · simp
  · refine ObjectProperty.prop_of_isZero _ ?_
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (⨁ Y) = 0 := by
      rw [← htotY]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk1 : (k : G) ≠ 1 := fun h => h1 (h ▸ k.2)
      rw [show biproduct.π Y k ≫ biproduct.ι Y k = biproduct.π Y k ≫ 𝟙 (Y k) ≫
        biproduct.ι Y k by simp, hzero k hk1]
      simp
    calc 𝟙 (𝟙_ C) = e.hom ≫ 𝟙 (⨁ Y) ≫ e.inv := by simp
      _ = 0 := by rw [this, zero_comp, comp_zero]

/-- An object with a decomposition into homogeneous summands, all of which vanish outside
the degree `g`, lies in `C_g`. -/
theorem groupGrading_mem_of_summands_eq_zero {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) (g : G) {X : C} {s : Finset G} {Y : s → C}
    (hY : ∀ i : s, gr.component i (Y i)) (e : X ≅ ⨁ Y)
    (hzero : ∀ h : s, (h : G) ≠ g → 𝟙 (Y h) = 0) : gr.component g X := by
  have htotY : ∑ j, biproduct.π Y j ≫ biproduct.ι Y j = 𝟙 (⨁ Y) :=
    IsBilimit.total (biproduct.isBilimit Y)
  have := gr.isClosedUnderIsomorphisms g
  have := gr.containsZero g
  by_cases h1 : g ∈ s
  · let i : s := ⟨g, h1⟩
    refine (gr.component g).prop_of_iso ?_ (hY i)
    refine ⟨biproduct.ι Y i ≫ e.inv, e.hom ≫ biproduct.π Y i, by simp, ?_⟩
    rw [← cancel_epi e.inv, ← cancel_mono e.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← htotY, Finset.sum_eq_single i]
    · intro k _ hk
      have hk1 : (k : G) ≠ g := fun h => hk (Subtype.ext h)
      rw [show biproduct.π Y k ≫ biproduct.ι Y k = biproduct.π Y k ≫ 𝟙 (Y k) ≫
        biproduct.ι Y k by simp, hzero k hk1]
      simp
    · simp
  · refine ObjectProperty.prop_of_isZero _ ?_
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (⨁ Y) = 0 := by
      rw [← htotY]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk1 : (k : G) ≠ g := fun h => h1 (h ▸ k.2)
      rw [show biproduct.π Y k ≫ biproduct.ι Y k = biproduct.π Y k ≫ 𝟙 (Y k) ≫
        biproduct.ι Y k by simp, hzero k hk1]
      simp
    calc 𝟙 X = e.hom ≫ 𝟙 (⨁ Y) ≫ e.inv := by simp
      _ = 0 := by rw [this, zero_comp, comp_zero]

/-- The components of a grading are closed under subobjects: a subobject of an object of `C_g`
lies in `C_g`. In particular they are closed under kernels. -/
theorem groupGrading_isClosedUnderSubobjects {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) (g : G) :
    (gr.component g).IsClosedUnderSubobjects where
  prop_of_mono {K X} f _ hX := by
    obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct K
    refine groupGrading_mem_of_summands_eq_zero gr g hY e fun h hh => ?_
    have hz : (biproduct.ι Y h ≫ e.inv) ≫ f = 0 := gr.hom_eq_zero hh (hY h) hX _
    have h0 : biproduct.ι Y h ≫ e.inv = 0 := by
      rw [← cancel_mono f, hz, zero_comp]
    have h1 : biproduct.ι Y h = 0 := by
      rw [← cancel_mono e.inv, h0, zero_comp]
    rw [← biproduct.ι_π_self Y h, h1, zero_comp]

/-- The components of a grading are closed under quotients: a quotient of an object of `C_g`
lies in `C_g`. In particular they are closed under cokernels. -/
theorem groupGrading_isClosedUnderQuotients {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) (g : G) :
    (gr.component g).IsClosedUnderQuotients where
  prop_of_epi {X Q} f _ hX := by
    obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct Q
    refine groupGrading_mem_of_summands_eq_zero gr g hY e fun h hh => ?_
    have hz : f ≫ (e.hom ≫ biproduct.π Y h) = 0 := gr.hom_eq_zero (Ne.symm hh) hX (hY h) _
    have h0 : e.hom ≫ biproduct.π Y h = 0 := by
      rw [← cancel_epi f, hz, comp_zero]
    have h1 : biproduct.π Y h = 0 := by
      rw [← cancel_epi e.hom, h0, comp_zero]
    rw [← biproduct.ι_π_self Y h, h1, comp_zero]

/-- The components of a grading are closed under all limits that exist: the vertex of a limit
cone over objects of `C_g` lies in `C_g`. -/
theorem groupGrading_isClosedUnderLimitsOfShape {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) (g : G) (J : Type*) [Category J] :
    (gr.component g).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct X
    refine groupGrading_mem_of_summands_eq_zero gr g hY e fun h hh => ?_
    have h0 : biproduct.ι Y h ≫ e.inv = 0 := by
      refine p.isLimit.hom_ext fun j => ?_
      rw [zero_comp]
      exact gr.hom_eq_zero hh (hY h) (p.prop_diag_obj j) _
    have h1 : biproduct.ι Y h = 0 := by
      rw [← cancel_mono e.inv, h0, zero_comp]
    rw [← biproduct.ι_π_self Y h, h1, zero_comp]

/-- The components of a grading are closed under finite direct sums. -/
theorem groupGrading_isClosedUnderFiniteProducts {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) (g : G) :
    (gr.component g).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := groupGrading_isClosedUnderLimitsOfShape gr g (Discrete J)

/-- The trivial component `C_1` is closed under the tensor product; with
`groupGrading_unit_mem` it is a tensor subcategory. -/
theorem groupGrading_one_tensor_mem {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) {X Y : C} (hX : gr.component 1 X)
    (hY : gr.component 1 Y) : gr.component 1 (X ⊗ Y) := by
  have h := gr.tensor_mem hX hY
  rwa [one_mul] at h

/-- The source's remark: the trivial component `C_1` is a tensor subcategory of `C`: it contains
the unit object and is closed under the tensor product. -/
theorem groupGrading_one_isMonoidal {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) : (gr.component 1).IsMonoidal :=
  { prop_unit := groupGrading_unit_mem gr
    prop_tensor := fun _ _ hX hY => groupGrading_one_tensor_mem gr hX hY }

/-- The right dual of an object of `C_g` lies in `C_{g⁻¹}`. -/
theorem groupGrading_rightDual_mem {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) {g : G} {X : C} [HasRightDual X]
    (hX : gr.component g X) : gr.component g⁻¹ Xᘁ := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct Xᘁ
  refine groupGrading_mem_of_summands_eq_zero gr g⁻¹ hY e fun h hh => ?_
  have hne : (h : G) * g ≠ 1 := fun h1 => hh (eq_inv_of_mul_eq_one_left h1)
  have hz : (biproduct.ι Y h ≫ e.inv) ▷ X ≫ ε_ X Xᘁ = 0 :=
    gr.hom_eq_zero hne (gr.tensor_mem (hY h) hX) (groupGrading_unit_mem gr) _
  have h0 : biproduct.ι Y h ≫ e.inv = 0 := by
    have key := tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X)
      (biproduct.ι Y h ≫ e.inv)
    rw [hz] at key
    have hzero : tensorRightHomEquiv (Y h) X Xᘁ (𝟙_ C) 0 = 0 := by
      simp [tensorRightHomEquiv]
    rw [hzero] at key
    rw [← cancel_mono (λ_ Xᘁ).inv, ← key, zero_comp]
  have h1 : biproduct.ι Y h = 0 := by
    rw [← cancel_mono e.inv, h0, zero_comp]
  rw [← biproduct.ι_π_self Y h, h1, zero_comp]

end Grading

section AbelianGrading

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{u} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The source's notion: in an abelian monoidal category the components of a grading are abelian
subcategories. Each `C_g` contains the zero object and is closed under kernels, cokernels and
finite direct sums, so the full subcategory on `C_g` is abelian. -/
theorem groupGrading_component_abelian {G : Type*} [Group G]
    (gr : MonoidalCategory.GroupGrading G C) (g : G) :
    Nonempty (Abelian (gr.component g).FullSubcategory) := by
  have := gr.containsZero g
  have := groupGrading_isClosedUnderSubobjects gr g
  have := groupGrading_isClosedUnderQuotients gr g
  have := groupGrading_isClosedUnderFiniteProducts gr g
  exact ⟨inferInstance⟩

end AbelianGrading

/-- Non-instance: in `ModuleCat ℚ`, putting every object in both degrees of `ℤ/2` is not a
grading (`𝟙 ℚ` would be a zero morphism between distinct components). -/
theorem not_groupGrading_all_in_every_degree :
    ¬ ∃ gr : MonoidalCategory.GroupGrading (Multiplicative (ZMod 2)) (ModuleCat.{0} ℚ),
      ∀ g X, gr.component g X := by
  rintro ⟨gr, hgr⟩
  have h := gr.hom_eq_zero (g := 1) (h := Multiplicative.ofAdd 1) (by decide)
    (hgr _ (ModuleCat.of ℚ ℚ)) (hgr _ _) (𝟙 _)
  have h1 := congrArg (fun f => f.hom (1 : ℚ)) h
  simp at h1

/-- Non-instance: in `ModuleCat ℚ`, components containing only zero objects are not a grading
(the nonzero `ℚ` is not a biproduct of zero objects). -/
theorem not_groupGrading_only_zero_objects :
    ¬ ∃ gr : MonoidalCategory.GroupGrading (Multiplicative (ZMod 2)) (ModuleCat.{0} ℚ),
      ∀ g X, gr.component g X → IsZero X := by
  rintro ⟨gr, hgr⟩
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct (ModuleCat.of ℚ ℚ)
  have hZ : IsZero (⨁ Y) := IsZero.of_iso (isZero_zero _)
    { hom := 0, inv := 0
      hom_inv_id := biproduct.hom_ext _ _ fun j => (hgr _ _ (hY j)).eq_of_tgt _ _ }
  have := ModuleCat.isZero_iff_subsingleton.1 (hZ.of_iso e)
  exact absurd (Subsingleton.elim (1 : ℚ) 0) one_ne_zero

/-- Non-instance: in `ModuleCat ℚ`, no grading by `ℤ/2` has every object in the nontrivial
degree `1̄`: then `ℚ ⊗ ℚ` would lie in `C_{1̄}` and, as a product of two objects of `C_{1̄}`,
in `C_{1̄ + 1̄} = C_0`, so its identity would vanish. -/
theorem not_groupGrading_all_in_nontrivial_degree :
    ¬ ∃ gr : MonoidalCategory.GroupGrading (Multiplicative (ZMod 2)) (ModuleCat.{0} ℚ),
      ∀ X, gr.component (Multiplicative.ofAdd 1) X := by
  rintro ⟨gr, hgr⟩
  have h0 : gr.component 1 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) :=
    gr.tensor_mem (g := Multiplicative.ofAdd 1) (h := Multiplicative.ofAdd 1) (hgr _) (hgr _)
  have h := gr.hom_eq_zero (g := 1) (h := Multiplicative.ofAdd 1) (by decide) h0 (hgr _) (𝟙 _)
  have hunit : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    calc 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = (λ_ _).inv ≫ 𝟙 (𝟙_ _ ⊗ 𝟙_ _) ≫ (λ_ _).hom := by simp
      _ = 0 := by rw [h, zero_comp, comp_zero]
  have h1 : (1 : ℚ) = 0 := congrArg (fun f => f.hom (1 : ℚ)) hunit
  exact one_ne_zero h1

/-- Instance (a group that is not abelian): the rational vector spaces graded by the symmetric
group `S₃` are graded by `S₃`, the component of `g` being the objects whose projection of
degree `g` is the identity. -/
theorem exists_groupGrading_perm_proj :
    ∃ gr : MonoidalCategory.GroupGrading (Equiv.Perm (Fin 3))
        (GroupGradedObj (Equiv.Perm (Fin 3)) (ModuleCat.{0} ℚ)),
      ∀ (g : Equiv.Perm (Fin 3)) (X : GroupGradedObj (Equiv.Perm (Fin 3)) (ModuleCat.{0} ℚ)),
        gr.component g X ↔ X.proj g = 𝟙 X.obj :=
  ⟨GroupGradedObj.degreeGrading _ _, fun _ _ => Iff.rfl⟩

open GroupGradedObj in
/-- The order of the degrees matters: in every grading of the rational vector spaces graded by
`S₃` whose components are those of the degrees, the tensor product of the unit object placed
in the degrees `(0 1)` and `(1 2)` has the degree `(0 1) (1 2)` and not the degree
`(1 2) (0 1)`. -/
theorem groupGrading_perm_tensor_single
    (gr : MonoidalCategory.GroupGrading (Equiv.Perm (Fin 3))
      (GroupGradedObj (Equiv.Perm (Fin 3)) (ModuleCat.{0} ℚ)))
    (hgr : ∀ (g : Equiv.Perm (Fin 3))
      (X : GroupGradedObj (Equiv.Perm (Fin 3)) (ModuleCat.{0} ℚ)),
      gr.component g X ↔ X.proj g = 𝟙 X.obj) :
    gr.component (Equiv.swap 0 1 * Equiv.swap 1 2)
        (single (Equiv.swap 0 1) (𝟙_ (ModuleCat.{0} ℚ)) ⊗
          single (Equiv.swap 1 2) (𝟙_ (ModuleCat.{0} ℚ))) ∧
      ¬ gr.component (Equiv.swap 1 2 * Equiv.swap 0 1)
        (single (Equiv.swap 0 1) (𝟙_ (ModuleCat.{0} ℚ)) ⊗
          single (Equiv.swap 1 2) (𝟙_ (ModuleCat.{0} ℚ))) := by
  refine ⟨gr.tensor_mem ((hgr _ _).2 (single_proj_self _ _)) ((hgr _ _).2 (single_proj_self _ _)),
    fun hc => ?_⟩
  have h1 := (hgr _ _).1 hc
  have h2 : (single (Equiv.swap 0 1) (𝟙_ (ModuleCat.{0} ℚ)) ⊗
      single (Equiv.swap 1 2) (𝟙_ (ModuleCat.{0} ℚ)) :
      GroupGradedObj (Equiv.Perm (Fin 3)) (ModuleCat.{0} ℚ)).proj
        (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
    show tensorProj (single (Equiv.swap 0 1) (𝟙_ (ModuleCat.{0} ℚ)))
      (single (Equiv.swap 1 2) (𝟙_ (ModuleCat.{0} ℚ))) (Equiv.swap 1 2 * Equiv.swap 0 1) = 0
    rw [tensorProj_of_left (single_proj_self _ _), single_proj, if_neg (by decide),
      MonoidalPreadditive.whiskerLeft_zero]
  rw [h2] at h1
  have h3 : IsZero (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) :=
    (IsZero.iff_id_eq_zero _).2 h1.symm
  have h5 := ModuleCat.isZero_iff_subsingleton.1 (h3.of_iso (λ_ _).symm)
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

/-- For the trivial group, every `ℚ`-algebra `L` is a π-algebra with `L_e = L`. -/
theorem groupGradedAlgebra_trivial (L : Type) [Ring L] [Algebra ℚ L] :
    Nonempty (GroupGradedAlgebra (fun _ : Unit => (⊤ : Submodule ℚ L))) := by
  have hI : DirectSum.IsInternal fun _ : Additive Unit => (⊤ : Submodule ℚ L) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep_subsingleton _, by simp⟩
  exact ⟨{ toDecomposition := hI.chooseDecomposition
           one_mem := trivial
           mul_mem := fun _ _ _ _ _ _ => trivial }⟩

/-- Test (converse): for the trivial group, a π-algebra structure has `L_e = L`. -/
theorem groupGradedAlgebra_trivial_component_eq_top (L : Type) [Ring L] [Algebra ℚ L]
    (𝒜 : Unit → Submodule ℚ L) [GroupGradedAlgebra 𝒜] : 𝒜 () = ⊤ := by
  have h := (DirectSum.Decomposition.isInternal
    (fun a : Additive Unit => 𝒜 a.toMul)).submodule_iSup_eq_top
  simpa using h

/-- Non-instance: `L_0 = L_1 = ℚ` is not a `ℤ/2`-grading of `ℚ` (the sum is not direct). -/
theorem groupGradedAlgebra_const_top_isEmpty :
    IsEmpty (GroupGradedAlgebra (fun _ : Multiplicative (ZMod 2) => (⊤ : Submodule ℚ ℚ))) :=
  ⟨fun hA => by
    have h := (DirectSum.Decomposition.isInternal
      (fun a : Additive (Multiplicative (ZMod 2)) => (⊤ : Submodule ℚ ℚ))).submodule_iSupIndep
    have hd := h.pairwiseDisjoint (show (0 : Additive (Multiplicative (ZMod 2))) ≠
      Additive.ofMul (Multiplicative.ofAdd 1) by decide)
    exact top_ne_bot (disjoint_self.1 hd)⟩

/-- Agreement: a π-algebra in the sense of Turaev §3.1 (`IsGroupGradedAlgebra`, projective pieces
of finite type) is a π-algebra in the sense of the Introduction (`GroupGradedAlgebra`). -/
theorem groupGradedAlgebra_of_isGroupGradedAlgebra {π K L : Type*} [Group π] [DecidableEq π]
    [CommRing K] [Ring L] [Algebra K L] (𝒜 : π → Submodule K L) (h : IsGroupGradedAlgebra 𝒜) :
    Nonempty (GroupGradedAlgebra 𝒜) := by
  have hI : DirectSum.IsInternal fun a : Additive π => 𝒜 a.toMul :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep.comp h.independent Additive.toMul.injective,
        by rw [← h.iSup_eq_top]; exact Additive.toMul.surjective.iSup_comp (𝒜 ·)⟩
  exact ⟨{ toDecomposition := hI.chooseDecomposition
           one_mem := h.one_mem
           mul_mem := fun _ _ _ _ ha hb => h.mul_mem ha hb }⟩

/-- Agreement: in a preadditive category the semiadditive sum is the sum in `Hom(X, Y)`. -/
theorem semiadditiveSum_eq_sum {C : Type u} [Category.{u} C] [Preadditive C]
    [HasFiniteBiproducts C] {S : Type} [Fintype S] {X Y : C} (φ : S → (X ⟶ Y)) :
    semiadditiveSum φ = ∑ s, φ s := by
  simp [semiadditiveSum, biproduct.lift_desc]

/-- Degenerate case: the empty sum is the zero morphism (no preadditivity needed). -/
theorem semiadditiveSum_empty {C : Type u} [Category.{u} C] [HasZeroMorphisms C]
    [HasFiniteBiproducts C] {X Y : C} (φ : PEmpty.{1} → (X ⟶ Y)) : semiadditiveSum φ = 0 := by
  have : biproduct.lift (fun _ : PEmpty.{1} => 𝟙 X) = 0 :=
    biproduct.hom_ext _ _ fun j => j.elim
  simp [semiadditiveSum, this]

/-- The weakly rigid structure of the pointed category `Discrete (ℤ/2)` (`Vec_{ℤ/2}`-pointed, the
discrete monoidal category on the group `ℤ/2`), `T* = T⁻¹`: a rank-2 example in which the dual of
the generator `σ` is `σ` itself, an object different from the unit (`z2WeakRigidity_dual_sg`). -/
def z2WeakRigidity : WeakRigidity (Discrete (Multiplicative (ZMod 2))) :=
  discreteWeakRigidity (Multiplicative (ZMod 2))

/-- In `Discrete (ℤ/2)` the dual of the generator `σ = ofAdd 1` is `σ` (so `σ ≅ σ*`,
`σ ⊗ σ = 𝟙`), and `σ` is not the unit object: the duality is not the identity on a one-object
category. -/
theorem z2WeakRigidity_dual_sg :
    (z2WeakRigidity.dual.obj ⟨Multiplicative.ofAdd 1⟩).unmop.unop = ⟨Multiplicative.ofAdd 1⟩ ∧
      (⟨Multiplicative.ofAdd 1⟩ : Discrete (Multiplicative (ZMod 2))) ≠ 𝟙_ _ :=
  ⟨congrArg Discrete.mk
      (by decide : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1),
    fun h => (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (congrArg Discrete.as h)⟩

noncomputable section RepUnitsGrading

namespace RepUnits

/-- The scalar `u ∈ {±1} ⊆ ℚ`. -/
def sgnQ (u : ℤˣ) : ℚ := ((u : ℤ) : ℚ)

lemma sgnQ_mul (u v : ℤˣ) : sgnQ (u * v) = sgnQ u * sgnQ v := by
  simp [sgnQ]

lemma sgnQ_mul_self (u : ℤˣ) : sgnQ u * sgnQ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [sgnQ]

lemma rho_comm (X : Rep ℚ ℤˣ) (g : ℤˣ) (x : X.V) :
    X.ρ (-1) (X.ρ g x) = X.ρ g (X.ρ (-1) x) := by
  rw [← LinearMap.comp_apply, ← Rep.ρ_mul, mul_comm, Rep.ρ_mul, LinearMap.comp_apply]

/-- The full subcategory of representations on which `-1` acts by the scalar `u`. -/
def signComp (u : ℤˣ) : ObjectProperty (Rep ℚ ℤˣ) :=
  fun X => ∀ x : X.V, X.ρ (-1) x = sgnQ u • x

/-- The `u`-eigenspace of `-1`. -/
def eig (X : Rep ℚ ℤˣ) (u : ℤˣ) : Submodule ℚ X.V where
  carrier := {x | X.ρ (-1) x = sgnQ u • x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, smul_add]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_smul, hx, smul_comm]

lemma eig_le_comap (X : Rep ℚ ℤˣ) (u : ℤˣ) (g : ℤˣ) : eig X u ≤ (eig X u).comap (X.ρ g) :=
  fun x (hx : X.ρ (-1) x = sgnQ u • x) => by
    show X.ρ (-1) (X.ρ g x) = sgnQ u • X.ρ g x
    rw [rho_comm, hx, map_smul]

/-- The `u`-isotypic summand of `X`, as a subrepresentation. -/
abbrev summand (X : Rep ℚ ℤˣ) (u : ℤˣ) : Rep ℚ ℤˣ :=
  X.subrepresentation (eig X u) (eig_le_comap X u)

lemma summand_mem (X : Rep ℚ ℤˣ) (u : ℤˣ) : signComp u (summand X u) :=
  fun y => Subtype.ext y.2

/-- The projection `x ↦ (x + u·(-1)x)/2`, as a linear map. -/
def projLin (X : Rep ℚ ℤˣ) (u : ℤˣ) : X.V →ₗ[ℚ] X.V :=
  (1 / 2 : ℚ) • (LinearMap.id + sgnQ u • X.ρ (-1))

lemma projLin_apply (X : Rep ℚ ℤˣ) (u : ℤˣ) (x : X.V) :
    projLin X u x = (1 / 2 : ℚ) • (x + sgnQ u • X.ρ (-1) x) := rfl

lemma projLin_mem (X : Rep ℚ ℤˣ) (u : ℤˣ) (x : X.V) : projLin X u x ∈ eig X u := by
  show X.ρ (-1) (projLin X u x) = sgnQ u • projLin X u x
  have hsq : X.ρ (-1) (X.ρ (-1) x) = x := by
    rw [← LinearMap.comp_apply, ← Rep.ρ_mul]
    simp
  have key : (sgnQ u * sgnQ u) • X.ρ (-1) x = X.ρ (-1) x := by rw [sgnQ_mul_self, one_smul]
  rw [projLin_apply, map_smul, map_add, map_smul, hsq]
  linear_combination (norm := module) (-(1 / 2 : ℚ)) • key

lemma comp_hom_eq_zero {u v : ℤˣ} (huv : u ≠ v) {X Y : Rep ℚ ℤˣ} (hX : signComp u X)
    (hY : signComp v Y) (f : X ⟶ Y) : f = 0 := by
  have hne : sgnQ u - sgnQ v ≠ 0 := by
    obtain rfl := Int.units_ne_iff_eq_neg.1 huv
    rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num [sgnQ]
  ext x
  have h := Rep.hom_comm_apply f (-1) x
  rw [hX, hY, map_smul] at h
  have h' : (sgnQ u - sgnQ v) • f.hom x = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.1 h').resolve_left hne

/-- `Rep ℚ ℤˣ` is abelian, hence has finite biproducts. -/
instance hasFiniteBiproducts_rep_units : HasFiniteBiproducts (Rep ℚ ℤˣ) :=
  Abelian.hasFiniteBiproducts

end RepUnits

open RepUnits in
/-- The projection of `X` onto its `u`-isotypic summand. -/
def RepUnits.eigProj (X : Rep ℚ ℤˣ) (u : ℤˣ) : X ⟶ summand X u :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict (eig X u) (projLin X u) (projLin_mem X u)
      isIntertwining' := fun g => by
        ext x
        show projLin X u (X.ρ g x) = X.ρ g (projLin X u x)
        rw [projLin_apply, projLin_apply, map_smul, map_add, map_smul, rho_comm] }

open RepUnits in
/-- `X` is the biproduct of its two isotypic summands. -/
def RepUnits.isoBiproduct (X : Rep ℚ ℤˣ) :
    X ≅ ⨁ (fun i : (Finset.univ : Finset ℤˣ) => summand X i) where
  hom := biproduct.lift fun i => eigProj X i
  inv := biproduct.desc fun i => Rep.subtype X (eig X i) (eig_le_comap X i)
  hom_inv_id := by
    rw [biproduct.lift_desc, Finset.sum_coe_sort Finset.univ
        (fun u => eigProj X u ≫ Rep.subtype X (eig X u) (eig_le_comap X u)),
      UnitsInt.univ, Finset.sum_pair (Int.units_ne_iff_eq_neg.2 (neg_neg 1).symm)]
    ext x
    show projLin X 1 x + projLin X (-1) x = x
    simp only [projLin_apply, sgnQ, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    module
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun i => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases h : j = i
    · subst h
      rw [biproduct.ι_π_self]
      ext y
      have hy : X.ρ (-1) (y : X.V) = sgnQ j • (y : X.V) := y.2
      show projLin X j (y : X.V) = y
      rw [projLin_apply, hy, smul_smul, sgnQ_mul_self, one_smul]
      module
    · rw [biproduct.ι_π_ne _ h]
      exact comp_hom_eq_zero (fun h' => h (Subtype.ext h')) (summand_mem X j)
        (summand_mem X i) _

open RepUnits in
/-- Inhabitant: `Rep ℚ ℤˣ`, the rational representations of `{±1}`, graded by the character
group `{±1}` (EGNO §4.14: `Rep(G)` is graded by the characters of the centre `Z(G) = G`): `C_u`
is the full subcategory on which `-1` acts by `u`; every representation is the biproduct of its
two eigenspaces, and `-1` acts on `X ⊗ Y` by `uv` when it acts by `u` on `X` and `v` on `Y`.
The group is nontrivial and the grading is faithful (`repGrading_prepWitness_faithful`).
Catalogue: qt-def-grading-of-a-tensor-category. -/
def repGrading_prepWitness : MonoidalCategory.GroupGrading ℤˣ (Rep ℚ ℤˣ) where
  component := signComp
  isClosedUnderIsomorphisms u := ⟨fun {X Y} e hX y => by
    rw [← Rep.hom_inv_apply (e := e) (x := y), ← Rep.hom_comm_apply, hX, map_smul]⟩
  containsZero _ := ⟨⟨Rep.trivial ℚ ℤˣ PUnit, (Rep.isZero_iff (M := _)).2 inferInstance,
    fun _ => Subsingleton.elim _ _⟩⟩
  hom_eq_zero := comp_hom_eq_zero
  exists_iso_biproduct X :=
    ⟨Finset.univ, fun i => summand X i, fun i => summand_mem X i, ⟨isoBiproduct X⟩⟩
  tensor_mem {g h X Y} hX hY := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      show TensorProduct.map (X.ρ (-1)) (Y.ρ (-1)) (x ⊗ₜ y) = _
      rw [TensorProduct.map_tmul, hX, hY, TensorProduct.smul_tmul_smul, sgnQ_mul]
    | add a b ha hb => rw [map_add, ha, hb, smul_add]

open RepUnits in
/-- The character `g ↦ g^e` of `{±1}` on `ℚ` (`e = 0` trivial, `e = 1` sign). -/
def RepUnits.charRep (e : ℕ) : Representation ℚ ℤˣ ℚ where
  toFun g := (sgnQ g ^ e) • LinearMap.id
  map_one' := by ext; simp [sgnQ]
  map_mul' g h := by ext; simp [sgnQ_mul, mul_pow, mul_comm]

open RepUnits in
/-- Non-degeneracy of `repGrading_prepWitness`: each `C_u` contains a nonzero object
(the trivial representation for `u = 1`, the sign representation for `u = -1`).
Catalogue: qt-def-grading-of-a-tensor-category. -/
theorem repGrading_prepWitness_faithful (u : ℤˣ) :
    ∃ X : Rep ℚ ℤˣ, ¬ IsZero X ∧ repGrading_prepWitness.component u X := by
  refine ⟨Rep.of (charRep (if u = 1 then 0 else 1)), fun h => ?_, fun x => ?_⟩
  · have := (Rep.isZero_iff (M := _)).1 h
    exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
  · show (sgnQ (-1) ^ (if u = 1 then 0 else 1)) • x = sgnQ u • x
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgnQ]

end RepUnitsGrading

open scoped TensorProduct in
/-- Agreement: for a bilinear form `b : V ⊗ V → k`, Mathlib's `LinearMap.Nondegenerate` of the
curried form is the source's two-sided condition: (1) `b(x, y) = 0` for all `x` implies `y = 0`
and (2) `b(x, y) = 0` for all `y` implies `x = 0`.
Catalogue: qt-def-non-degenerate-bilinear-form. -/
theorem nondegenerate_curry_iff {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (b : V ⊗[k] V →ₗ[k] k) :
    LinearMap.Nondegenerate (TensorProduct.curry b) ↔
      (∀ y : V, (∀ x : V, b (x ⊗ₜ y) = 0) → y = 0) ∧
        ∀ x : V, (∀ y : V, b (x ⊗ₜ y) = 0) → x = 0 := by
  simp only [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight,
    TensorProduct.curry_apply]
  exact and_comm

/-- Agreement: Mathlib's `ExactPairing X Y` exists iff there is a duality datum in the source's
sense, morphisms `c : 1 → X ⊗ Y` and `e : Y ⊗ X → 1` whose zigzag composites
`X → X ⊗ Y ⊗ X → X` and `Y → Y ⊗ X ⊗ Y → Y` (unitors and associator made explicit) are the
identities; then `e` and `c` exhibit `Y` as a right dual of `X`.
Catalogue: qt-def-right-dual-object. -/
theorem nonempty_exactPairing_iff_zigzag {C : Type*} [Category C] [MonoidalCategory C]
    (X Y : C) :
    Nonempty (ExactPairing X Y) ↔ ∃ (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C),
      (λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom = 𝟙 X ∧
        (ρ_ Y).inv ≫ Y ◁ c ≫ (α_ Y X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
  constructor
  · rintro ⟨P⟩
    refine ⟨η_ X Y, ε_ X Y, ?_, ?_⟩
    · rw [ExactPairing.evaluation_coevaluation_assoc]
      simp
    · rw [ExactPairing.coevaluation_evaluation_assoc]
      simp
  · rintro ⟨c, e, h₁, h₂⟩
    exact ⟨{ coevaluation' := c
             evaluation' := e
             coevaluation_evaluation' := by
               rw [← cancel_epi (ρ_ Y).inv, ← cancel_mono (λ_ Y).hom]
               simpa using h₂
             evaluation_coevaluation' := by
               rw [← cancel_epi (λ_ X).inv, ← cancel_mono (ρ_ X).hom]
               simpa using h₁ }⟩

/-- Non-instance: in `Type` (`⊗` the cartesian product, `𝟙_` the one-point type) there are
morphisms `c : 1 → Bool ⊗ Bool` and `e : Bool ⊗ Bool → 1`, but `Bool` is not paired exactly with
`Bool`: the zigzag `X → 1 ⊗ X → (X ⊗ Y) ⊗ X → X ⊗ (Y ⊗ X) → X ⊗ 1` sends every `x` to the
first coordinate of `c`, a constant, so it is not the identity of a two-point type.
Catalogue: qt-def-right-dual-object. -/
theorem not_exactPairing_bool_bool :
    Nonempty (𝟙_ Type ⟶ (Bool : Type) ⊗ Bool) ∧ Nonempty ((Bool : Type) ⊗ Bool ⟶ 𝟙_ Type) ∧
      IsEmpty (ExactPairing (Bool : Type) Bool) := by
  refine ⟨⟨TypeCat.ofHom fun _ => (true, true)⟩, ⟨TypeCat.ofHom fun _ => PUnit.unit⟩,
    ⟨fun P => ?_⟩⟩
  have h := P.evaluation_coevaluation'
  have ht := congrArg _root_.Prod.fst (types_congr_hom h (PUnit.unit, true))
  have hf := congrArg _root_.Prod.fst (types_congr_hom h (PUnit.unit, false))
  simp at ht hf
  exact absurd (ht.symm.trans hf) (by decide)

/-- Characterisation: in `Discrete M` for a monoid `M` (`⊗` is multiplication), `⟨b⟩` is a
right dual of `⟨a⟩` exactly when `b` is a two-sided inverse of `a`: the coevaluation
`1 ⟶ a ⊗ b` is `a * b = 1` and the evaluation `b ⊗ a ⟶ 1` is `b * a = 1`; the zigzag
identities hold of themselves, every hom-set being a subsingleton.
Catalogue: qt-def-right-dual-object. -/
theorem nonempty_exactPairing_discrete_iff {M : Type*} [Monoid M] (a b : M) :
    Nonempty (ExactPairing (Discrete.mk a) (Discrete.mk b)) ↔ a * b = 1 ∧ b * a = 1 := by
  constructor
  · rintro ⟨P⟩
    exact ⟨(Discrete.eq_of_hom P.coevaluation').symm, Discrete.eq_of_hom P.evaluation'⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨{ coevaluation' := Discrete.eqToHom h₁.symm
             evaluation' := Discrete.eqToHom h₂
             coevaluation_evaluation' := Subsingleton.elim _ _
             evaluation_coevaluation' := Subsingleton.elim _ _ }⟩

end CategoryTheory.RightDualSanity
