/-
The spherical action on an extension of coefficients and its specialisation.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.DAHA.RankOne.FreeExtension

/-!
# The spherical action and its value at `t = 1`

If the deformed algebra preserves a module, its spherical part acts on the symmetric part. For an
extension of coefficients with a map `ev` back to the ground ring that sends `t` to `1`, the action
of the deformed threaded elements specialises to that of the threaded curves.

## Main results

* `DAHA.RankOne.exists_linearMap_symmetricPart`
* `DAHA.RankOne.exists_sphericalAction`
* `DAHA.RankOne.exists_specialisation_smul`
-/

open Skein LaurentPolynomial
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

section Symmetrizer

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] (q : Rˣ)

/-- The symmetrizer is idempotent. -/
theorem symmetrizer_mul_symmetrizer :
    symmetrizer q * symmetrizer q = (symmetrizer q : CrossedProduct R q) := by
  rw [symmetrizer, smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, s_mul_s,
    show (1 + s q + (s q + 1) : CrossedProduct R q) = algebraMap ℚ R 2 • (1 + s q) by
      rw [map_ofNat, two_smul]; abel,
    smul_smul, ← map_mul, ← map_mul]
  norm_num

/-- The symmetrizer fixes the spherical subalgebra from the left. -/
theorem symmetrizer_mul_of_mem_sphericalAlgebra {t₁ t₂ : Rˣ} {a : DifferenceAlgebra R q}
    (ha : a ∈ sphericalAlgebra q t₁ t₂) : toDifferenceAlgebra q (symmetrizer q) * a = a := by
  obtain ⟨b, -, rfl⟩ := ha
  rw [← mul_assoc, ← mul_assoc, ← map_mul, symmetrizer_mul_symmetrizer]

/-- The spherical subalgebra lies in the deformed algebra. -/
theorem mem_deformedAlgebra_of_mem_sphericalAlgebra {t₁ t₂ : Rˣ} {a : DifferenceAlgebra R q}
    (ha : a ∈ sphericalAlgebra q t₁ t₂) : a ∈ deformedAlgebra q t₁ t₂ := by
  obtain ⟨b, hb, rfl⟩ := ha
  have he : toDifferenceAlgebra q (symmetrizer q) ∈ deformedAlgebra q t₁ t₂ := by
    rw [symmetrizer, map_smul, map_add, map_one]
    exact Subalgebra.smul_mem _ (add_mem (one_mem _) (Algebra.subset_adjoin (by simp))) _
  exact mul_mem (mul_mem he hb) he

/-- The symmetrizer lies in the spherical subalgebra. -/
theorem toDifferenceAlgebra_symmetrizer_mem (t₁ t₂ : Rˣ) :
    toDifferenceAlgebra q (symmetrizer q) ∈ sphericalAlgebra q t₁ t₂ :=
  ⟨1, one_mem _, by rw [mul_one, ← map_mul, symmetrizer_mul_symmetrizer]⟩

end Symmetrizer

section Action

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {q : Rˣ} {N : Type*}
  [AddCommGroup N] [Module R N] [Module (CrossedProduct R q) N]
  [IsScalarTower R (CrossedProduct R q) N] {P : Type*} [AddCommGroup P] [Module R P]

/-- If the deformed algebra preserves a module, its spherical part acts on the symmetric part. -/
theorem exists_sphericalAction {t₁ t₂ : Rˣ} (hinj : Function.Injective (localizationMap q N))
    (hpres : ∀ a ∈ deformedAlgebra q t₁ t₂, ∀ x : N, ∃ y,
      a • localizationMap q N x = localizationMap q N y)
    (j : P →ₗ[R] N) (π : N →ₗ[R] P) (hπj : ∀ x, π (j x) = x)
    (hjπ : ∀ y, j (π y) = symmetrizer q • y) :
    ∃ act : sphericalAlgebra q t₁ t₂ →ₙₐ[R] Module.End R P,
      (∀ a x, localizationMap q N (j (act a x)) =
        (a : DifferenceAlgebra R q) • localizationMap q N (j x)) ∧
      ∃ he, act ⟨toDifferenceAlgebra q (symmetrizer q), he⟩ = 1 := by
  have hinj' : Function.Injective fun x => localizationMap q N (j x) :=
    hinj.comp (Function.LeftInverse.injective hπj)
  have hex : ∀ (a : sphericalAlgebra q t₁ t₂) (x : P), ∃ z, localizationMap q N (j z) =
      (a : DifferenceAlgebra R q) • localizationMap q N (j x) := fun a x => by
    obtain ⟨y, hy⟩ := hpres _ (mem_deformedAlgebra_of_mem_sphericalAlgebra q a.2) (j x)
    refine ⟨π y, ?_⟩
    rw [hjπ, ← toDifferenceAlgebra_smul_localizationMap, ← hy, smul_smul,
      symmetrizer_mul_of_mem_sphericalAlgebra q a.2]
  choose f hf using hex
  let act (a : sphericalAlgebra q t₁ t₂) : Module.End R P :=
    { toFun := f a
      map_add' := fun x y => hinj' (by simp only [map_add, hf, smul_add])
      map_smul' := fun r x => hinj' (by
        simp only [map_smul, hf, RingHom.id_apply]
        rw [← smul_one_smul (DifferenceAlgebra R q) r (localizationMap q N (j x)), smul_smul,
          mul_smul_comm, mul_one, smul_assoc]) }
  refine ⟨{
      toFun := act
      map_smul' := fun r a => LinearMap.ext fun x => hinj' ?_
      map_zero' := LinearMap.ext fun x => hinj' ?_
      map_add' := fun a b => LinearMap.ext fun x => hinj' ?_
      map_mul' := fun a b => LinearMap.ext fun x => hinj' ?_ }, hf,
    toDifferenceAlgebra_symmetrizer_mem q t₁ t₂, LinearMap.ext fun x => hinj' ?_⟩
  · show localizationMap q N (j (f (r • a) x)) = localizationMap q N (j (r • f a x))
    rw [hf, map_smul, map_smul, hf]
    exact smul_assoc r (a : DifferenceAlgebra R q) _
  · show localizationMap q N (j (f 0 x)) = localizationMap q N (j 0)
    rw [hf, ZeroMemClass.coe_zero, zero_smul, map_zero, map_zero]
  · show localizationMap q N (j (f (a + b) x)) = localizationMap q N (j (f a x + f b x))
    rw [hf, map_add, map_add, hf, hf, ← add_smul]
    rfl
  · show localizationMap q N (j (f (a * b) x)) = localizationMap q N (j (f a (f b x)))
    rw [hf, hf, hf, smul_smul]
    rfl
  · show localizationMap q N (j (f _ x)) = localizationMap q N (j x)
    rw [hf]
    show toDifferenceAlgebra q (symmetrizer q) • _ = _
    rw [toDifferenceAlgebra_smul_localizationMap, ← hjπ, hπj]

end Action

section Extension

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {q : Rˣ} {M : Type*}
  [AddCommGroup M] [Module R M]
  {ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M} {N : Type*}
  [AddCommGroup N] [Module R N] [Module (CrossedProduct R q) N]
  [IsScalarTower R (CrossedProduct R q) N] {η : M →ₗ[R] N}
  (hη : IsNonsymmetricModule ρ η)
include hη

/-- The projection of a nonsymmetric module to its symmetric part. -/
theorem exists_linearMap_retraction :
    ∃ π : N →ₗ[R] M, (∀ m, π (η m) = m) ∧ ∀ x, η (π x) = symmetrizer q • x := by
  let E : N →ₗ[R] LinearMap.range η :=
    LinearMap.codRestrict _ (Algebra.lsmul R R N (symmetrizer q)) fun x =>
      (hη.2.1 _).2 (by
        show symmetrizer q • symmetrizer q • x = symmetrizer q • x
        rw [smul_smul, symmetrizer_mul_symmetrizer])
  let π : N →ₗ[R] M := (LinearEquiv.ofInjective η hη.1).symm.toLinearMap ∘ₗ E
  have hπ : ∀ x, η (π x) = symmetrizer q • x := fun x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective η hη.1).apply_symm_apply (E x))
  exact ⟨π, fun m => hη.1 (by rw [hπ, (hη.2.1 _).1 ⟨m, rfl⟩]), hπ⟩

variable {S : Type*} [CommRing S] [Algebra R S] [Algebra ℚ S] {q' : Sˣ}
  {N' : Type*} [AddCommGroup N'] [Module S N'] [Module R N'] [IsScalarTower R S N']
  [Module (CrossedProduct S q') N'] [IsScalarTower S (CrossedProduct S q') N']
  {ψ : N →ₗ[R] N'} (hψ : IsCoefficientExtension (q := q) q' ψ)
include hψ

/-- The extended symmetric part is a direct summand, cut out by the symmetrizer. -/
theorem exists_linearMap_symmetricPart :
    ∃ π : N' →ₗ[S] S ⊗[R] M, (∀ x, π ((ψ.comp η).liftBaseChange S x) = x) ∧
      ∀ y, (ψ.comp η).liftBaseChange S (π y) = symmetrizer q' • y := by
  obtain ⟨π, hπη, hηπ⟩ := exists_linearMap_retraction hη
  have hhom : algebraMap ℚ S = (algebraMap R S).comp (algebraMap ℚ R) := Subsingleton.elim _ _
  have hsym : ∀ x, ψ (symmetrizer q • x) = symmetrizer q' • ψ x := fun x => by
    rw [symmetrizer, symmetrizer, smul_assoc, smul_assoc, map_smul ψ, add_smul, add_smul, one_smul,
      one_smul, map_add, hψ.2.2.2.1, hhom, RingHom.comp_apply, algebraMap_smul S]
  let π' := hψ.1.lift ((TensorProduct.mk R S M 1).comp π)
  have hπ' : ∀ x, π' (ψ x) = 1 ⊗ₜ[R] π x := fun x => hψ.1.lift_eq _ x
  refine ⟨π', fun x => ?_, fun y => ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r m =>
      rw [LinearMap.liftBaseChange_tmul, map_smul, LinearMap.comp_apply, hπ', hπη,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · induction y using hψ.1.inductionOn with
    | zero => simp
    | tmul x =>
      rw [hπ', LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, hηπ, hsym]
    | smul r y hy => rw [map_smul, map_smul, hy, smul_comm]
    | add y z hy hz => rw [map_add, map_add, hy, hz, smul_add]

end Extension

section Specialisation

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {N : Type*} [AddCommGroup N] [Module R N]
  [Module (CrossedProduct R q) N] [IsScalarTower R (CrossedProduct R q) N]
  {S : Type*} [CommRing S] [IsDomain S] [Algebra R S] {q' : Sˣ}
  {N' : Type*} [AddCommGroup N'] [Module S N'] [Module R N'] [IsScalarTower R S N']
  [Module (CrossedProduct S q') N'] [IsScalarTower S (CrossedProduct S q') N']

omit [IsDomain R] [IsDomain S] in
/-- A specialisation commutes with what commutes with the extension of coefficients. -/
theorem specialisation_smul {ψ : N →ₗ[R] N'} (hψ : IsCoefficientExtension (q := q) q' ψ)
    (ev : S →ₐ[R] R) {sN : N' →ₗ[R] N} (hsN : ∀ x, sN (ψ x) = x)
    (hev : ∀ (r : S) y, sN (r • y) = ev r • sN y) {a : CrossedProduct R q}
    {a' : CrossedProduct S q'} (ha : ∀ x, ψ (a • x) = a' • ψ x) (y : N') :
    sN (a' • y) = a • sN y := by
  induction y using hψ.1.inductionOn with
  | zero => simp
  | tmul x => rw [← ha, hsN, hsN]
  | smul r y hy => rw [smul_comm, hev, hy, hev, smul_comm]
  | add y z hy hz => rw [smul_add, map_add, map_add, smul_add, hy, hz]

variable (sN : N' →ₗ[R] N)

/-- The operator `a'` preserves the extended module and specialises to `a`. -/
def SpecialisesTo (a' : DifferenceAlgebra S q') (a : CrossedProduct R q) : Prop :=
  ∀ x : N', ∃ y, a' • localizationMap q' N' x = localizationMap q' N' y ∧ sN y = a • sN x

variable {sN}

omit [IsDomain R] [IsScalarTower R (CrossedProduct R q) N] [Algebra R S]
  [IsScalarTower R S N'] in
/-- Specialisation of operators respects products. -/
theorem SpecialisesTo.mul {a' b' : DifferenceAlgebra S q'} {a b : CrossedProduct R q}
    (ha : SpecialisesTo sN a' a) (hb : SpecialisesTo sN b' b) :
    SpecialisesTo sN (a' * b') (a * b) := fun x => by
  obtain ⟨z, hz, hz'⟩ := hb x
  obtain ⟨y, hy, hy'⟩ := ha z
  exact ⟨y, by rw [mul_smul, hz, hy], by rw [hy', hz', smul_smul]⟩

omit [IsDomain R] [IsScalarTower R (CrossedProduct R q) N] [Algebra R S]
  [IsScalarTower R S N'] in
/-- Specialisation of operators respects sums. -/
theorem SpecialisesTo.add {a' b' : DifferenceAlgebra S q'} {a b : CrossedProduct R q}
    (ha : SpecialisesTo sN a' a) (hb : SpecialisesTo sN b' b) :
    SpecialisesTo sN (a' + b') (a + b) := fun x => by
  obtain ⟨y, hy, hy'⟩ := ha x
  obtain ⟨z, hz, hz'⟩ := hb x
  exact ⟨y + z, by rw [add_smul, hy, hz, map_add], by rw [map_add, hy', hz', add_smul]⟩

omit [IsDomain R] [IsScalarTower R (CrossedProduct R q) N] [Algebra R S]
  [IsScalarTower R S N'] in
/-- The identity specialises to the identity. -/
theorem specialisesTo_one : SpecialisesTo sN (1 : DifferenceAlgebra S q') (1 : CrossedProduct R
    q) := fun x =>
  ⟨x, one_smul _ _, (one_smul _ _).symm⟩

omit [IsDomain R] [Algebra R S] [IsScalarTower R S N'] in
/-- A multiple of an operator specialises to the multiple by the value of the scalar. -/
theorem SpecialisesTo.smul {a' : DifferenceAlgebra S q'} {a : CrossedProduct R q}
    (ha : SpecialisesTo sN a' a) (r : S) (c : R) (h : ∀ y, sN (r • y) = c • sN y) :
    SpecialisesTo sN (r • a') (c • a) := fun x => by
  obtain ⟨y, hy, hy'⟩ := ha x
  exact ⟨r • y, by rw [smul_assoc, hy, map_smul], by rw [h, hy', smul_assoc]⟩

omit [IsDomain R] [IsScalarTower R (CrossedProduct R q) N] [Algebra R S]
  [IsScalarTower R S N'] in
/-- The powers of a unit specialise with it and its inverse. -/
theorem SpecialisesTo.zpow {u' : (DifferenceAlgebra S q')ˣ} {v : ℤ × ℤ} (hv : detForm v v = 0)
    (hu : SpecialisesTo sN (u' : DifferenceAlgebra S q') (ofTorus q (QuantumTorus.e q detForm v)))
    (hi : SpecialisesTo sN (↑u'⁻¹ : DifferenceAlgebra S q')
      (ofTorus q (QuantumTorus.e q detForm (-v)))) (n : ℤ) :
    SpecialisesTo sN ((u' ^ n : (DifferenceAlgebra S q')ˣ) : DifferenceAlgebra S q')
      (ofTorus q (QuantumTorus.e q detForm (n • v))) := by
  have hmul : ∀ i j : ℤ, ofTorus q (QuantumTorus.e q detForm (i • v)) *
      ofTorus q (QuantumTorus.e q detForm (j • v)) =
        ofTorus q (QuantumTorus.e q detForm ((i + j) • v)) := fun i j => by
    rw [← map_mul, QuantumTorus.e_mul_e, ← add_smul]
    simp only [map_zsmul, AddMonoidHom.smul_apply, hv, smul_zero, zpow_zero, Units.val_one,
      one_smul]
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, zero_smul, QuantumTorus.e_zero, map_one]
    exact specialisesTo_one
  | succ i hi' =>
    rw [zpow_add_one, Units.val_mul, ← hmul, one_smul]
    exact hi'.mul hu
  | pred i hi' =>
    rw [zpow_sub_one, Units.val_mul, sub_eq_add_neg, ← hmul, neg_one_zsmul]
    exact hi'.mul hi

variable {ψ : N →ₗ[R] N'} (hψ : IsCoefficientExtension (q := q) q' ψ) {ev : S →ₐ[R] R}
  (hsN : ∀ x, sN (ψ x) = x) (hev : ∀ (r : S) y, sN (r • y) = ev r • sN y)
include hψ hsN hev

omit [IsDomain R] in
/-- What commutes with the extension of coefficients specialises. -/
theorem specialisesTo_toDifferenceAlgebra {a : CrossedProduct R q} {a' : CrossedProduct S q'}
    (ha : ∀ x, ψ (a • x) = a' • ψ x) :
    SpecialisesTo sN (toDifferenceAlgebra q' a') a := fun x =>
  ⟨_, toDifferenceAlgebra_smul_localizationMap a' x, specialisation_smul hψ ev hsN hev ha x⟩

variable (hq : (q' : S) = algebraMap R S (q : R)) {t : Sˣ}
  (ht : ev (t : S) = 1)
  (hdiv : ∀ x : N, ∃ d : N, x - (s q * Y q) • x = evalX q (1 - C ((q : R) ^ 2) * T 2) • d)
include hq ht hdiv

omit [IsDomain R] in
/-- The operator `T₀` at `t = 1` is `s Y`. -/
theorem specialisesTo_affineHeckeOperator :
    SpecialisesTo sN (affineHeckeOperator q' t 1) (s q * Y q) := fun x => by
  obtain ⟨d, hd⟩ := exists_sub_smul_eq_of_isCoefficientExtension hψ hq hdiv x
  refine ⟨_, affineHeckeOperator_smul_localizationMap t hd, ?_⟩
  have hti : ev ((t⁻¹ : Sˣ) : S) = 1 := by
    have := congrArg ev t.mul_inv
    rwa [map_mul, ht, one_mul, map_one] at this
  rw [map_sub, hev, ht, one_smul,
    specialisation_smul hψ ev hsN hev (a := s q * Y q) (a' := s q' * Y q')
      (fun y => by rw [mul_smul, hψ.2.2.2.1, hψ.2.2.1, mul_smul]),
    map_mul (evalX q'), map_smul (evalX q') _ (T 1), smul_mul_assoc,
    smul_assoc (_ * (_ - _)), hev, map_mul, map_sub, ht,
    hti, sub_self, mul_zero, zero_smul, sub_zero]

variable [Algebra ℚ R] [Algebra ℚ S]

/-- The symmetrised monomials at `t₁ = t`, `t₂ = 1` specialise to the symmetrised threaded
elements of the crossed product. -/
theorem exists_specialisation_smul (v : ℤ × ℤ) :
    SpecialisesTo sN (deformedThreaded q' t 1 v)
      (symmetrizer q * ofTorus q (QuantumTorus.threaded q detForm v : QuantumTorus R q detForm) *
        symmetrizer q) := by
  have hs : SpecialisesTo sN (toDifferenceAlgebra q' (s q')) (s q) :=
    specialisesTo_toDifferenceAlgebra hψ hsN hev hψ.2.2.2.1
  have hT0 := specialisesTo_affineHeckeOperator hψ hsN hev hq ht hdiv
  have hti : ev ((t⁻¹ : Sˣ) : S) = 1 := by
    have := congrArg ev t.mul_inv
    rwa [map_mul, ht, one_mul, map_one] at this
  have hT0i : SpecialisesTo sN
      (↑(affineHeckeUnit q' t 1)⁻¹ : DifferenceAlgebra S q') (s q * Y q) := by
    show SpecialisesTo sN (affineHeckeOperator q' t 1 -
      algebraMap S (DifferenceAlgebra S q') ((t : S) - ↑t⁻¹)) _
    rw [sub_eq_add_neg, ← map_neg, Algebra.algebraMap_eq_smul_one, ← add_zero (s q * Y q),
      ← zero_smul R (1 : CrossedProduct R q)]
    exact hT0.add (specialisesTo_one.smul _ _ fun y => by
      rw [hev, map_neg, map_sub, ht, hti, sub_self, neg_zero])
  have hY : SpecialisesTo sN ((deformedY q' t 1 : (DifferenceAlgebra S q')ˣ) :
      DifferenceAlgebra S q') (ofTorus q (QuantumTorus.e q detForm (0, 1))) := by
    have h := hs.mul hT0
    rw [← mul_assoc, s_mul_s, one_mul] at h
    exact h
  have hYi : SpecialisesTo sN (↑(deformedY q' t 1)⁻¹ : DifferenceAlgebra S q')
      (ofTorus q (QuantumTorus.e q detForm (-(0, 1)))) := by
    have h := hT0i.mul hs
    rw [Y, s_mul_ofTorus, mul_assoc, s_mul_s, mul_one, QuantumTorus.sigma_e] at h
    exact h
  have hX : ∀ n : ℤ, SpecialisesTo sN (toDifferenceAlgebra q' (evalX q' (T n)))
      (ofTorus q (QuantumTorus.e q detForm (n, 0))) := fun n => by
    rw [← evalX_T]
    exact specialisesTo_toDifferenceAlgebra hψ hsN hev (map_evalX_T_smul hψ n)
  have hterm : ∀ m l : ℤ, SpecialisesTo sN (toDifferenceAlgebra q' (evalX q' (T m)) *
      ((deformedY q' t 1 ^ l : (DifferenceAlgebra S q')ˣ) : DifferenceAlgebra S q'))
      (((q ^ (m * l) : Rˣ) : R) • ofTorus q (QuantumTorus.e q detForm (m, l))) := fun m l => by
    have h := (hX m).mul (SpecialisesTo.zpow (v := (0, 1)) (by simp [detForm]) hY hYi l)
    rw [← map_mul, QuantumTorus.e_mul_e, map_smul] at h
    simpa [detForm] using h
  have he : SpecialisesTo sN (toDifferenceAlgebra q' (symmetrizer q')) (symmetrizer q) := by
    refine specialisesTo_toDifferenceAlgebra hψ hsN hev fun x => ?_
    have hhom : algebraMap ℚ S = (algebraMap R S).comp (algebraMap ℚ R) := Subsingleton.elim _ _
    rw [symmetrizer, symmetrizer, smul_assoc, smul_assoc, map_smul ψ, add_smul, add_smul, one_smul,
      one_smul, map_add, hψ.2.2.2.1, hhom, RingHom.comp_apply, algebraMap_smul S]
  have hcq : ∀ n : ℤ, ∀ y, sN (((q' ^ n : Sˣ) : S) • y) = ((q ^ n : Rˣ) : R) • sN y := fun n y => by
    rw [hev, show q' = Units.map (algebraMap R S).toMonoidHom q from Units.ext hq, ← map_zpow]
    exact congrArg (· • sN y) (ev.commutes _)
  have hmid := ((hterm v.1 v.2).add (hterm (-v.1) (-v.2))).smul _ _ (hcq (-(v.1 * v.2)))
  have e : ((q ^ (-(v.1 * v.2)) : Rˣ) : R) •
      (((q ^ (v.1 * v.2) : Rˣ) : R) • ofTorus q (QuantumTorus.e q detForm (v.1, v.2)) +
        ((q ^ (-v.1 * -v.2) : Rˣ) : R) • ofTorus q (QuantumTorus.e q detForm (-v.1, -v.2))) =
      ofTorus q (QuantumTorus.e q detForm v + QuantumTorus.e q detForm (-v)) := by
    rw [smul_add, smul_smul, smul_smul, neg_mul_neg, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_smul, one_smul, ← map_add]
    rfl
  rw [e] at hmid
  rw [QuantumTorus.coe_threaded]
  exact (he.mul hmid).mul he

end Specialisation

end DAHA.RankOne

end
