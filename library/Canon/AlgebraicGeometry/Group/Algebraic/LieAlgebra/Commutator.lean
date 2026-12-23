import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra.Linear
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination


universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
open scoped TensorProduct

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

section Ring

variable {A : Type u} [Ring A]

theorem one_add_mul_one_sub (a : A) (ha : a * a = 0) : (1 + a) * (1 - a) = 1 := by
  rw [mul_sub, mul_one, add_mul, one_mul, ha, add_zero, add_sub_cancel_right]

theorem one_sub_mul_one_add (a : A) (ha : a * a = 0) : (1 - a) * (1 + a) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, ha, add_zero, add_sub_cancel_right]

theorem commutator_sq_zero (a b : A) (ha : a * a = 0) (hb : b * b = 0) (hab : a * b * a = 0)
    (hba : b * a * b = 0) :
    (1 + a) * (1 + b) * (1 - a) * (1 - b) = 1 + (a * b - b * a) := by
  rw [show (1 + a) * (1 + b) * (1 - a) * (1 - b) = 1 + (a * b - b * a) - a * a - b * b +
      a * a * b - a * (b * b) + b * a * b - a * b * a + a * b * a * b by noncomm_ring]
  simp only [ha, hb, hab, hba, zero_mul, mul_zero, sub_zero, add_zero]

theorem commutator_units (u v w : Aˣ) (a b : A) (ha : a * a = 0) (hb : b * b = 0)
    (hab : a * b * a = 0) (hba : b * a * b = 0) (hu : (u : A) = 1 + a) (hv : (v : A) = 1 + b)
    (hw : (w : A) = 1 + (a * b - b * a)) : u * v * u⁻¹ * v⁻¹ = w := by
  have hinv : ∀ (t : Aˣ) (c : A), c * c = 0 → (t : A) = 1 + c → ((t⁻¹ : Aˣ) : A) = 1 - c :=
    fun t c hc ht => by
      calc ((t⁻¹ : Aˣ) : A) = ((t⁻¹ : Aˣ) : A) * ((t : A) * (1 - c)) := by
            rw [ht, one_add_mul_one_sub c hc, mul_one]
        _ = 1 - c := by rw [← mul_assoc, Units.inv_mul, one_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hinv u a ha hu, hinv v b hb hv, hu, hv, hw,
    commutator_sq_zero a b ha hb hab hba]

end Ring

variable {R S : Type u} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem baseChangeAlgHom_oneAdd (φ : R →ₐ[K] S) (e : R) (X : Module.End K V) :
    Module.End.baseChangeAlgHom φ (1 + e • X.baseChange R) = 1 + φ e • X.baseChange S := by
  refine TensorProduct.AlgebraTensorModule.ext fun s v => ?_
  simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Function.comp_apply, TensorProduct.mk_apply, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
    smul_add, mul_comm s, one_mul]

theorem smul_mul_smul_baseChange (e f : R) (X Y : Module.End K V) :
    (e • X.baseChange R) * (f • Y.baseChange R) = (e * f) • (X * Y).baseChange R := by
  rw [smul_mul_smul_comm, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.baseChange_comp]

theorem smul_mul_smul_mul_smul_baseChange (e f g : R) (X Y Z : Module.End K V) :
    (e • X.baseChange R) * (f • Y.baseChange R) * (g • Z.baseChange R) =
      (e * f * g) • (X * Y * Z).baseChange R := by
  rw [smul_mul_smul_baseChange, smul_mul_smul_baseChange]

theorem epsTo_eps (e : R) (he : e * e = 0) :
    (epsTo (K := K) e he).hom DualNumber.eps = e := by
  simp [epsTo]

theorem push_val (e : R) (he : e * e = 0)
    (x : lieAlgebra (Module.generalLinearGroupFunctor K V)) :
    Units.val (α := Module.End R (R ⊗[K] V))
        (push (Module.generalLinearGroupFunctor K V) e he x) =
      1 + e • (tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V))
        x.1)).baseChange R := by
  change Module.End.baseChangeAlgHom (epsTo (K := K) e he).hom
    (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) x.1) = _
  conv_lhs => rw [val_eq_one_add x.1 (MonoidHom.mem_ker.mp x.2)]
  rw [baseChangeAlgHom_oneAdd, epsTo_eps]

theorem eps_smul_sq (Z : Module.End K V) :
    ((DualNumber.eps : DualNumber K) • Z.baseChange (DualNumber K)) *
      ((DualNumber.eps : DualNumber K) • Z.baseChange (DualNumber K)) = 0 := by
  rw [smul_mul_smul_baseChange, DualNumber.eps_mul_eps, zero_smul]

def glUnit (Z : Module.End K V) : (Module.End (DualNumber K) (DualNumber K ⊗[K] V))ˣ :=
  ⟨1 + (DualNumber.eps : DualNumber K) • Z.baseChange (DualNumber K),
    1 - (DualNumber.eps : DualNumber K) • Z.baseChange (DualNumber K),
    one_add_mul_one_sub (A := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) _
      (eps_smul_sq Z),
    one_sub_mul_one_add (A := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) _
      (eps_smul_sq Z)⟩

def glMk (Z : Module.End K V) : lieAlgebra (Module.generalLinearGroupFunctor K V) :=
  ⟨glUnit Z, by
    refine MonoidHom.mem_ker.mpr (Units.ext ?_)
    change Module.End.baseChangeAlgHom (TrivSqZeroExt.fstHom K K K)
      (1 + (DualNumber.eps : DualNumber K) • Z.baseChange (DualNumber K)) = 1
    rw [baseChangeAlgHom_oneAdd]
    simp⟩

theorem tangentEnd_glMk (Z : Module.End K V) :
    tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) (glMk Z).1) =
      Z := by
  ext v
  simp [glMk, glUnit, tangentEnd, sndPart, LinearMap.baseChange_tmul, TensorProduct.smul_tmul']

def glBracket (x y : lieAlgebra (Module.generalLinearGroupFunctor K V)) :
    lieAlgebra (Module.generalLinearGroupFunctor K V) :=
  glMk ⁅tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) x.1),
    tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) y.1)⁆

theorem gl_commutator (u v w : (Module.generalLinearGroupFunctor K V).obj (.of K S)) (e₁ e₂ : S)
    (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0) (X Y : Module.End K V)
    (hu : Units.val (α := Module.End S (S ⊗[K] V)) u = 1 + e₁ • X.baseChange S)
    (hv : Units.val (α := Module.End S (S ⊗[K] V)) v = 1 + e₂ • Y.baseChange S)
    (hw : Units.val (α := Module.End S (S ⊗[K] V)) w = 1 + (e₁ * e₂) • ⁅X, Y⁆.baseChange S) :
    u * v * u⁻¹ * v⁻¹ = w := by
  have h₁₂ : e₁ * e₂ * e₁ = 0 := by linear_combination e₂ * h₁
  have h₂₁ : e₂ * e₁ * e₂ = 0 := by linear_combination e₁ * h₂
  have ha : (e₁ • X.baseChange S) * (e₁ • X.baseChange S) = 0 := by
    rw [smul_mul_smul_baseChange, h₁, zero_smul]
  have hb : (e₂ • Y.baseChange S) * (e₂ • Y.baseChange S) = 0 := by
    rw [smul_mul_smul_baseChange, h₂, zero_smul]
  have hab : (e₁ • X.baseChange S) * (e₂ • Y.baseChange S) * (e₁ • X.baseChange S) = 0 := by
    rw [smul_mul_smul_mul_smul_baseChange, h₁₂, zero_smul]
  have hba : (e₂ • Y.baseChange S) * (e₁ • X.baseChange S) * (e₂ • Y.baseChange S) = 0 := by
    rw [smul_mul_smul_mul_smul_baseChange, h₂₁, zero_smul]
  have hinv : ∀ (t : (Module.End S (S ⊗[K] V))ˣ) (c : Module.End S (S ⊗[K] V)), c * c = 0 →
      (t : Module.End S (S ⊗[K] V)) = 1 + c →
        ((t⁻¹ : (Module.End S (S ⊗[K] V))ˣ) : Module.End S (S ⊗[K] V)) = 1 - c :=
    fun t c hc ht => by
      calc ((t⁻¹ : (Module.End S (S ⊗[K] V))ˣ) : Module.End S (S ⊗[K] V)) =
            ((t⁻¹ : (Module.End S (S ⊗[K] V))ˣ) : Module.End S (S ⊗[K] V)) *
              ((t : Module.End S (S ⊗[K] V)) * (1 - c)) := by
            rw [ht, one_add_mul_one_sub c hc, mul_one]
        _ = 1 - c := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have key : ∀ u' v' w' : (Module.End S (S ⊗[K] V))ˣ,
      (u' : Module.End S (S ⊗[K] V)) = 1 + e₁ • X.baseChange S →
      (v' : Module.End S (S ⊗[K] V)) = 1 + e₂ • Y.baseChange S →
      (w' : Module.End S (S ⊗[K] V)) = 1 + (e₁ * e₂) • ⁅X, Y⁆.baseChange S →
        u' * v' * u'⁻¹ * v'⁻¹ = w' := by
    intro u' v' w' hu' hv' hw'
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hinv u' _ ha hu', hinv v' _ hb hv', hu',
      hv', hw']
    refine (commutator_sq_zero (A := Module.End S (S ⊗[K] V)) _ _ ha hb hab hba).trans
      (congrArg (1 + ·) ?_)
    have hs : (e₁ * e₂) • (X * Y).baseChange S - (e₁ * e₂) • (Y * X).baseChange S =
        (e₁ * e₂) • ⁅X, Y⁆.baseChange S := by
      rw [Ring.lie_def, LinearMap.baseChange_sub]
      exact (smul_sub (e₁ * e₂) ((X * Y).baseChange S) ((Y * X).baseChange S)).symm
    refine Eq.trans ?_ hs
    rw [smul_mul_smul_baseChange, smul_mul_smul_baseChange, mul_comm e₂ e₁]
  exact key u v w hu hv hw

theorem isCommutatorBracket_gl :
    IsCommutatorBracket (Module.generalLinearGroupFunctor K V) glBracket := by
  intro x y
  set X := tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) x.1)
  set Y := tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) y.1)
  refine gl_commutator _ _ _ _ _ eps₁_mul_self eps₂_mul_self X Y (push_val _ _ x)
    (push_val _ _ y) ?_
  refine (push_val _ _ _).trans ?_
  rw [glBracket, tangentEnd_glMk]
  rfl

theorem lieAlgebraToEnd_id_glBracket (x y : lieAlgebra (Module.generalLinearGroupFunctor K V)) :
    Representation.lieAlgebraToEnd (𝟙 (Module.generalLinearGroupFunctor K V)) (glBracket x y) =
      ⁅Representation.lieAlgebraToEnd (𝟙 (Module.generalLinearGroupFunctor K V)) x,
        Representation.lieAlgebraToEnd (𝟙 (Module.generalLinearGroupFunctor K V)) y⁆ :=
  tangentEnd_glMk _

end AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
open scoped TensorProduct

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

theorem app_push {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}} (ρ : G ⟶ H) {R : Type u} [CommRing R]
    [Algebra K R] (e : R) (he : e * e = 0) (x : lieAlgebra G) :
    (ρ.app (.of K R)).hom (push G e he x) = push H e he (differential ρ x) := by
  have hn := congrArg (fun t => t.hom x.1) (ρ.naturality (epsTo (K := K) e he))
  simp only [GrpCat.comp_apply] at hn
  exact hn

theorem adHocAgrees : AdHocAgreesStatement (K := K) := by
  intro G _ V _ _ _ _ _ ρ b hρ hb
  refine ⟨hρ, fun x y => ?_⟩
  have h := congrArg (ρ.app (.of K (DualNumber₂ K))).hom (hb x y)
  simp only [map_mul, map_inv, app_push] at h
  have hd : differential ρ (b x y) = glBracket (differential ρ x) (differential ρ y) :=
    push_eps₁₂_injective _ (h.symm.trans (isCommutatorBracket_gl _ _))
  rw [lieAlgebraToEnd_eq, lieAlgebraToEnd_eq, lieAlgebraToEnd_eq]
  exact (congrArg (fun z : lieAlgebra (Module.generalLinearGroupFunctor K V) =>
    tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) z.1)) hd).trans
    (tangentEnd_glMk _)

end AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
open scoped TensorProduct

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

theorem tangentEnd_one_add_smul (a : DualNumber K) (F : Module.End K V) :
    tangentEnd (1 + a • F.baseChange (DualNumber K) :
      Module.End (DualNumber K) (DualNumber K ⊗[K] V)) = a.snd • F := by
  ext v
  simp [tangentEnd, sndPart, LinearMap.baseChange_tmul, TensorProduct.smul_tmul']

theorem tangentEnd_one_add_mul (F G : Module.End K V) :
    tangentEnd ((1 + (DualNumber.eps : DualNumber K) • F.baseChange (DualNumber K)) *
      (1 + (DualNumber.eps : DualNumber K) • G.baseChange (DualNumber K)) :
        Module.End (DualNumber K) (DualNumber K ⊗[K] V)) = F + G := by
  ext v
  simp [tangentEnd, sndPart, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', add_comm]

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}

theorem app_mem_ker (ρ : Representation G V) (z : lieAlgebra G) :
    ((Module.generalLinearGroupFunctor K V).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K))).hom ((ρ.app _).hom z.1) = 1 := by
  have hn := congrArg (fun t => t.hom z.1)
    (ρ.naturality (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K)))
  simp only [GrpCat.comp_apply] at hn
  rw [← hn, MonoidHom.mem_ker.mp z.2, map_one]

theorem lieAlgebraToEnd_mul (ρ : Representation G V) (x y : lieAlgebra G) :
    ρ.lieAlgebraToEnd (x * y) = ρ.lieAlgebraToEnd x + ρ.lieAlgebraToEnd y := by
  rw [lieAlgebraToEnd_eq, lieAlgebraToEnd_eq, lieAlgebraToEnd_eq]
  have h : (ρ.app (.of K (DualNumber K))).hom (x * y).1 =
      (ρ.app (.of K (DualNumber K))).hom x.1 * (ρ.app (.of K (DualNumber K))).hom y.1 :=
    map_mul _ _ _
  rw [h]
  change tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V))
      ((ρ.app _).hom x.1) * Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V))
      ((ρ.app _).hom y.1)) = _
  conv_lhs => rw [val_eq_one_add _ (app_mem_ker ρ x), val_eq_one_add _ (app_mem_ker ρ y)]
  exact tangentEnd_one_add_mul _ _

theorem lieAlgebraToEnd_one (ρ : Representation G V) : ρ.lieAlgebraToEnd 1 = 0 := by
  have h := lieAlgebraToEnd_mul ρ 1 1
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem lieAlgebraToEnd_smul (ρ : Representation G V) (c : K) (x : lieAlgebra G) :
    ρ.lieAlgebraToEnd (c • x) = c • ρ.lieAlgebraToEnd x := by
  rw [lieAlgebraToEnd_eq, lieAlgebraToEnd_eq]
  have hn := congrArg (fun t => t.hom x.1) (ρ.naturality
    (CommAlgCat.ofHom (TrivSqZeroExt.map (c • LinearMap.id (R := K) (M := K)))))
  simp only [GrpCat.comp_apply] at hn
  change tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V))
    ((ρ.app _).hom ((G.map (CommAlgCat.ofHom
      (TrivSqZeroExt.map (c • LinearMap.id (R := K) (M := K))))).hom x.1))) = _
  rw [hn]
  change tangentEnd (Module.End.baseChangeAlgHom
    (TrivSqZeroExt.map (c • LinearMap.id (R := K) (M := K)))
    (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) ((ρ.app _).hom x.1))) = _
  conv_lhs => rw [val_eq_one_add _ (app_mem_ker ρ x)]
  rw [baseChangeAlgHom_oneAdd, tangentEnd_one_add_smul]
  simp

theorem lieLinear : LieLinearStatement (K := K) := by
  intro G _ hlin b hb
  obtain ⟨V, _, _, _, _, _, ρ, hρ⟩ := hlin
  have had := (adHocAgrees G V ρ b hρ hb).2
  have inj := tangentInjective G V ρ hρ
  refine ⟨fun x x' y => inj ?_, fun x y y' => inj ?_, fun c x y => inj ?_, fun c x y => inj ?_,
    fun x => inj ?_, fun x y z => inj ?_⟩
  · rw [had, lieAlgebraToEnd_mul, lieAlgebraToEnd_mul, had, had]
    simp only [Ring.lie_def, add_mul, mul_add]
    abel
  · rw [had, lieAlgebraToEnd_mul, lieAlgebraToEnd_mul, had, had]
    simp only [Ring.lie_def, add_mul, mul_add]
    abel
  · rw [had, lieAlgebraToEnd_smul, lieAlgebraToEnd_smul, had]
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  · rw [had, lieAlgebraToEnd_smul, lieAlgebraToEnd_smul, had]
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  · rw [had, lieAlgebraToEnd_one, Ring.lie_def, sub_self]
  · rw [had, had, lieAlgebraToEnd_mul, had, had, had, had]
    simp only [Ring.lie_def]
    noncomm_ring

end AlgebraicGeometry.AffineGroupScheme.LieBracket
