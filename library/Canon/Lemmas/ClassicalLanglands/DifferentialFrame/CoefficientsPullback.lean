import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicPullback
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Coefficients
import Mathlib.RingTheory.RingHom.Flat

/-!
# Characteristic varieties of inverse images of modules with coefficients

Let an algebra `A` act on a module over the operators.  Along a smooth map the covectors of the
inverse image, over the functions with coefficients in `A`, are the pullbacks of those of the
module.

## Main results

* `IsBaseChange.tensor_left`: base change of modules with coefficients.
* `DifferentialFrame.isCharacteristic_withCoefficients_pullback_iff`: the covectors.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u

section BaseChange

variable {k R B A : Type u} {M N : Type*} [CommRing k] [CommRing R] [CommRing B] [CommRing A]
  [Algebra k R] [Algebra k B] [Algebra k A] [Algebra R B] [IsScalarTower k R B]
  [AddCommGroup M] [AddCommGroup N] [Module (A ⊗[k] R) M] [Module (A ⊗[k] B) N]
  [Module R M] [Module R N] [Module B N] [IsScalarTower R B N]

/-- Base change along `R → B` of a module with an action of `A` is base change along
`A ⊗ R → A ⊗ B`. -/
theorem IsBaseChange.tensor_left [Algebra (A ⊗[k] R) (A ⊗[k] B)] [Module (A ⊗[k] R) N]
    [IsScalarTower (A ⊗[k] R) (A ⊗[k] B) N]
    (h : ∀ x, algebraMap (A ⊗[k] R) (A ⊗[k] B) x =
      Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k R B) x)
    (hM : ∀ (r : R) (x : M), (1 ⊗ₜ r : A ⊗[k] R) • x = r • x)
    (hN : ∀ (b : B) (y : N), (1 ⊗ₜ b : A ⊗[k] B) • y = b • y)
    {ℓ : M →ₗ[R] N} (hℓ : IsBaseChange B ℓ) {ℓ' : M →ₗ[A ⊗[k] R] N} (hℓ' : ∀ x, ℓ' x = ℓ x) :
    IsBaseChange (A ⊗[k] B) ℓ' := by
  refine IsBaseChange.of_lift_unique ℓ' fun Q _ _ _ _ g => ?_
  let i : B →+* A ⊗[k] B := (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom
  let _ : Module B Q := Module.compHom Q i
  let _ : Module R Q := Module.compHom Q (algebraMap R B)
  have : IsScalarTower R B Q := ⟨fun r b y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have h1 (r : R) : algebraMap (A ⊗[k] R) (A ⊗[k] B) (1 ⊗ₜ r) = 1 ⊗ₜ algebraMap R B r := by
    rw [h, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  let g₀ : M →ₗ[R] Q :=
    { g with
      map_smul' := fun r x => by
        change g (r • x) = (1 ⊗ₜ algebraMap R B r : A ⊗[k] B) • g x
        rw [← h1, algebraMap_smul, ← map_smul, hM] }
  let e := hℓ.lift g₀
  have he (x : M) : e (ℓ x) = g x := hℓ.lift_eq g₀ x
  have h2 (b : B) (y : N) : e ((1 ⊗ₜ b : A ⊗[k] B) • y) = (1 ⊗ₜ b : A ⊗[k] B) • e y := by
    rw [hN, map_smul]
    rfl
  have h3 (a : A) (y : N) : e ((a ⊗ₜ 1 : A ⊗[k] B) • y) = (a ⊗ₜ 1 : A ⊗[k] B) • e y := by
    have h4 : (a ⊗ₜ 1 : A ⊗[k] B) = algebraMap (A ⊗[k] R) (A ⊗[k] B) (a ⊗ₜ 1) := by
      rw [h, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    induction y using hℓ.inductionOn with
    | zero => simp
    | tmul x =>
      rw [h4, algebraMap_smul, algebraMap_smul, ← hℓ', ← map_smul, hℓ', he, map_smul, hℓ', he]
    | smul b y hy => rw [← hN, smul_comm, h2, hy, h2, smul_comm]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  refine ⟨{ e with map_smul' := fun x y => ?_ }, LinearMap.ext fun x => ?_, fun e' he' => ?_⟩
  · change e (x • y) = x • e y
    induction x with
    | zero => simp
    | add x x' hx hx' => rw [add_smul, map_add, hx, hx', add_smul]
    | tmul a b =>
      rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, mul_smul, h3, h2,
        mul_smul]
  · exact (congrArg e (hℓ' x)).trans (he x)
  · refine LinearMap.ext fun y => ?_
    change e' y = e y
    induction y using hℓ.inductionOn with
    | zero => simp
    | tmul x => rw [he, ← he', ← hℓ']; rfl
    | smul b y hy => rw [← hN, h2, map_smul, hy]
    | add x y hx hy => rw [map_add, hx, hy, map_add]

end BaseChange

namespace DifferentialFrame

attribute [local instance] TensorProduct.Algebra.module

variable {k R B A : Type u} {D E M N : Type*} [Field k] [CommRing R] [CommRing B] [CommRing A]
  [Ring D] [Ring E] [Algebra k R] [Algebra k B] [Algebra k A] [Algebra k D] [Algebra k E]
  [Algebra R B] [IsScalarTower k R B]
  [AddCommGroup M] [Module k M] [Module A M] [Module D M] [IsScalarTower k A M]
  [IsScalarTower k D M] [SMulCommClass A D M]
  [AddCommGroup N] [Module k N] [Module A N] [Module E N] [IsScalarTower k A N]
  [IsScalarTower k E N] [SMulCommClass A E N] {n m : ℕ}
  {Φ : DifferentialFrame R D n} (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)
  {Ψ : DifferentialFrame B E m} (hΨ : ∀ a, Ψ.coeff (algebraMap k B a) = algebraMap k E a)
  {c : Fin m → Fin n → B}

/-- **The covectors of an inverse image along a smooth map**, for modules with coefficients, are the
pullbacks of those of the module. -/
theorem isCharacteristic_withCoefficients_pullback_iff [IsNoetherianRing (A ⊗[k] B)]
    [Module.Flat R B] [Module R M] [Module R N] [Module B N] [IsScalarTower R B N]
    (hM : ∀ (r : R) (x : M), r • x = Φ.coeff r • x)
    (hN : ∀ (b : B) (y : N), b • y = Ψ.coeff b • y) {ℓ : M →ₗ[R] N} (hℓ : IsBaseChange B ℓ)
    (hA : ∀ (a : A) x, ℓ (a • x) = a • ℓ x)
    (hop : ∀ i x, Ψ.op i • ℓ x = ∑ l, Ψ.coeff (c i l) • ℓ (Φ.op l • x))
    {a : Fin n → Fin m → B} (hac : ∀ l l', ∑ i, a l i * c i l' = if l = l' then 1 else 0)
    {K : Type*} [CommRing K] [IsDomain K] (q : A ⊗[k] B →+* K) (ζ : Fin m → K) :
    (Ψ.withCoefficients hΨ A).IsCharacteristic N q ζ ↔ ∃ η : Fin n → K,
      (∀ i, ζ i = ∑ l, q (1 ⊗ₜ c i l) * η l) ∧
        (Φ.withCoefficients hΦ A).IsCharacteristic M (q.comp (Algebra.TensorProduct.map
          (AlgHom.id k A) (IsScalarTower.toAlgHom k R B)).toRingHom) η := by
  let f := Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k R B)
  let _ : Algebra (A ⊗[k] R) (A ⊗[k] B) := f.toRingHom.toAlgebra
  let _ : Module (A ⊗[k] R) M := Module.compHom M (Φ.withCoefficients hΦ A).coeff
  let _ : Module (A ⊗[k] B) N := Module.compHom N (Ψ.withCoefficients hΨ A).coeff
  let _ : Module (A ⊗[k] R) N := Module.compHom N (algebraMap (A ⊗[k] R) (A ⊗[k] B))
  have : IsScalarTower (A ⊗[k] R) (A ⊗[k] B) N :=
    ⟨fun r b y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hR (a : A) (r : R) (x : M) : (a ⊗ₜ r : A ⊗[k] R) • x = a • r • x := by
    rw [hM]
    exact TensorProduct.Algebra.smul_def (R := k) a (Φ.coeff r) x
  have hB (a : A) (b : B) (y : N) : (a ⊗ₜ b : A ⊗[k] B) • y = a • b • y := by
    rw [hN]
    exact TensorProduct.Algebra.smul_def (R := k) a (Ψ.coeff b) y
  have hf : Module.Flat (A ⊗[k] R) (A ⊗[k] B) := by
    have h : (IsScalarTower.toAlgHom k R B).toRingHom.Flat := RingHom.flat_algebraMap_iff.2 ‹_›
    exact RingHom.Flat.lTensor (S := k) (A := A) h
  let ℓ' : M →ₗ[A ⊗[k] R] N :=
    { ℓ with
      map_smul' := fun r x => by
        change ℓ (r • x) = f r • ℓ x
        induction r with
        | zero => simp
        | add r r' hr hr' => rw [add_smul, map_add, hr, hr', map_add, add_smul]
        | tmul a r =>
          rw [hR, hA, map_smul, Algebra.TensorProduct.map_tmul, hB]
          exact congrArg (a • ·) (algebraMap_smul B r (ℓ x)).symm }
  have hℓ' : IsBaseChange (A ⊗[k] B) ℓ' := IsBaseChange.tensor_left (fun x => rfl)
    (fun r x => by rw [hR, one_smul]) (fun b y => by rw [hB, one_smul]) hℓ fun x => rfl
  refine isCharacteristic_pullback_iff (c := fun i l => 1 ⊗ₜ c i l) (fun _ _ => rfl)
    (fun _ _ => rfl) hℓ' (fun i x => ?_) (a := fun l i => 1 ⊗ₜ a l i) (fun l l' => ?_) q ζ
  · have h (a : A) (e : E) (y : N) : (a ⊗ₜ e : A ⊗[k] E) • y = a • e • y :=
      TensorProduct.Algebra.smul_def a e y
    have h' (a : A) (d : D) (x : M) : (a ⊗ₜ d : A ⊗[k] D) • x = a • d • x :=
      TensorProduct.Algebra.smul_def a d x
    change (1 ⊗ₜ Ψ.op i : A ⊗[k] E) • ℓ x =
      ∑ l, (1 ⊗ₜ Ψ.coeff (c i l) : A ⊗[k] E) • ℓ ((1 ⊗ₜ Φ.op l : A ⊗[k] D) • x)
    simp only [h, h', one_smul, hop]
  · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum, hac]
    split_ifs
    · rfl
    · exact TensorProduct.tmul_zero _ _

end DifferentialFrame

end
