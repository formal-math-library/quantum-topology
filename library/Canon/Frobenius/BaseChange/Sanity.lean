/-
Tests for the base change of commutative Frobenius algebras.
-/
import Canon.Frobenius.BaseChange
import Canon.Frobenius.Twist
import Canon.Khovanov.RankTwoFrobenius
import Canon.Lemmas.Frobenius.QuadraticBaseChange
import Canon.Lemmas.Frobenius.RankTwoExistence
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.EqToHom
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for the base change of commutative Frobenius algebras

The counit and the comultiplication on pure tensors, the ground ring, and the specialisation of
`R[X]/(X² - hX - t)` at the values of a homomorphism, as an isomorphism of Frobenius algebras,
among them Khovanov's steps from `F₃` to `F₁` and to Lee's system at `t = 1` over `ℚ`; base change
along the identity and along a composite, and that every self-duality extends to the base change; also the
twist of `F₂` that is a base change of `F₁`, the step from `F₅` to `F₆`, and extensions of
quadratic fields, split in the separable case.
-/

namespace CommFrobAlgCat

open scoped TensorProduct QuadraticAlgebra

open CategoryTheory (Iso)

open Coalgebra

namespace BaseChangeSanity

universe u u' v

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S]

/-- Property. The counit sends `s ⊗ a` to `s ψ (ε a)`. -/
theorem counit_baseChange (ψ : R →+* S) (F : CommFrobAlgCat.{u, v} R) (s : S) (a : F.carrier) :
    letI := ψ.toAlgebra
    ((counit (R := S) (A := (F.baseChange ψ).carrier)) (s ⊗ₜ[R] a) : S) =
      s * ψ (counit (R := R) (A := F.carrier) a) := by
  let := ψ.toAlgebra
  show (counit (R := R) (A := F.carrier) a : R) • (counit (R := S) (A := S) s : S) = _
  rw [CommSemiring.counit_apply, Algebra.smul_def, mul_comm]
  rfl

/-- Property. If the comultiplication of `F` sends `a` to `∑ x ⊗ z`, that of the base change
sends `s ⊗ a` to `∑ (1 ⊗ x) ⊗ (s ⊗ z)`. -/
theorem comul_baseChange (ψ : R →+* S) (F : CommFrobAlgCat.{u, v} R) (s : S) (a : F.carrier)
    {ι : Type} (I : Finset ι) (x z : ι → F.carrier)
    (h : comul (R := R) (A := F.carrier) a = ∑ i ∈ I, x i ⊗ₜ[R] z i) :
    letI := ψ.toAlgebra
    comul (R := S) (A := (F.baseChange ψ).carrier) (s ⊗ₜ[R] a) =
      ((∑ i ∈ I, ((1 : S) ⊗ₜ[R] x i) ⊗ₜ[S] (s ⊗ₜ[R] z i)) :
        (S ⊗[R] F.carrier) ⊗[S] (S ⊗[R] F.carrier)) := by
  let := ψ.toAlgebra
  show TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R S R S S S F.carrier F.carrier
    (comul (R := S) (A := S) s ⊗ₜ[R] comul (R := R) (A := F.carrier) a) = _
  rw [h, TensorProduct.tmul_sum, map_sum, CommSemiring.comul_apply]
  rfl

/-- Value. The base change of `ℤ` with `ε = id` to `ℚ` has `ε (3 ⊗ 2) = 6`. -/
theorem baseChange_int :
    letI := FrobeniusAlgebra.self ℤ
    letI := (Int.castRingHom ℚ).toAlgebra
    ((counit (R := ℚ) (A := ((CommFrobAlgCat.of ℤ ℤ).baseChange
      (Int.castRingHom ℚ)).carrier)) ((3 : ℚ) ⊗ₜ[ℤ] (2 : ℤ)) : ℚ) = 6 := by
  let := FrobeniusAlgebra.self ℤ
  let := (Int.castRingHom ℚ).toAlgebra
  show (counit (R := ℤ) (A := ℤ) (2 : ℤ) : ℤ) • (counit (R := ℚ) (A := ℚ) (3 : ℚ) : ℚ) = 6
  rw [CommSemiring.counit_apply, CommSemiring.counit_apply, Algebra.smul_def]
  norm_num

/-- Property. In the base change of the rank two system, `X² = ψ h X + ψ t` and `ε X = 1`. -/
theorem baseChange_rankTwo (ψ : R →+* S) (h t : R) :
    letI := ψ.toAlgebra
    ((1 : S) ⊗ₜ[R] (ω : QuadraticAlgebra R t h)) * ((1 : S) ⊗ₜ[R] (ω : QuadraticAlgebra R t h)) =
        ψ h ⊗ₜ[R] (ω : QuadraticAlgebra R t h) + ψ t ⊗ₜ[R] (1 : QuadraticAlgebra R t h) ∧
      ((counit (R := S) (A := ((KhovanovB.rankTwoFrobenius h t).baseChange ψ).carrier))
        ((1 : S) ⊗ₜ[R] (ω : QuadraticAlgebra R t h)) : S) = 1 := by
  let := ψ.toAlgebra
  have hr : ∀ r : R, ψ r = r • (1 : S) := fun r => by rw [Algebra.smul_def, mul_one]; rfl
  constructor
  · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      QuadraticAlgebra.omega_mul_omega_eq_add, hr h, hr t, TensorProduct.tmul_add,
      TensorProduct.smul_tmul, TensorProduct.smul_tmul, add_comm]
  · show (KhovanovB.rankTwoCounit h t ω : R) • (counit (R := S) (A := S) (1 : S) : S) = 1
    rw [KhovanovB.rankTwoCounit_omega, one_smul, CommSemiring.counit_apply]

/-- Example. Khovanov's specialisation `ℤ[t] → ℚ`, `t ↦ 1`, turns `X² = t` into `X² = 1`. -/
theorem baseChange_lee :
    letI := (Polynomial.aeval (1 : ℚ) : Polynomial ℤ →ₐ[ℤ] ℚ).toRingHom.toAlgebra
    ((1 : ℚ) ⊗ₜ[Polynomial ℤ] (ω : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0)) *
        ((1 : ℚ) ⊗ₜ[Polynomial ℤ] (ω : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0)) =
      (1 : ℚ) ⊗ₜ[Polynomial ℤ] (1 : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0) := by
  let ψ := (Polynomial.aeval (1 : ℚ) : Polynomial ℤ →ₐ[ℤ] ℚ).toRingHom
  let := ψ.toAlgebra
  rw [(baseChange_rankTwo ψ (0 : Polynomial ℤ) Polynomial.X).1]
  simp [ψ]

/-- Value. Along `ℤ[t] → ℚ`, `t ↦ 1`, which is not injective, `ε (1 ⊗ X) = 1`. -/
theorem baseChange_F3_value :
    letI := (Polynomial.aeval (1 : ℚ) : Polynomial ℤ →ₐ[ℤ] ℚ).toRingHom.toAlgebra
    ((counit (R := ℚ) (A := ((KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) Polynomial.X).baseChange
      (Polynomial.aeval (1 : ℚ) : Polynomial ℤ →ₐ[ℤ] ℚ).toRingHom).carrier))
        ((1 : ℚ) ⊗ₜ[Polynomial ℤ] (ω : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0)) : ℚ) = 1 :=
  (baseChange_rankTwo (Polynomial.aeval (1 : ℚ) : Polynomial ℤ →ₐ[ℤ] ℚ).toRingHom 0 Polynomial.X).2

/-- An isomorphism of algebras that keeps the counit is an isomorphism of Frobenius algebras. -/
theorem exists_iso_of_algEquiv {F G : CommFrobAlgCat.{u, v} R} (e : F.carrier ≃ₐ[R] G.carrier)
    (h : ∀ a, (counit (R := R) (e a) : R) = counit (R := R) a) :
    ∃ i : F ≅ G, ∀ a, i.hom a = e a := by
  obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e h
  obtain ⟨g, hgf, hfg⟩ := FrobeniusAlgebra.exists_bialgHom_inverse f
  exact ⟨{ hom := f, inv := g, hom_inv_id := hgf, inv_hom_id := hfg }, hf⟩

/-- Property. As a Frobenius algebra, with counit and comultiplication, the base change of the
system of `h` and `t` is the system of `ψ h` and `ψ t`, and `1 ⊗ X` goes to `X`. -/
theorem exists_baseChange_rankTwo_iso {S : Type u} [CommRing S] (ψ : R →+* S) (h t : R) :
    letI := ψ.toAlgebra
    ∃ i : (KhovanovB.rankTwoFrobenius h t).baseChange ψ ≅
        KhovanovB.rankTwoFrobenius (ψ h) (ψ t),
      i.hom ((1 : S) ⊗ₜ[R] (ω : QuadraticAlgebra R t h)) =
        (ω : QuadraticAlgebra S (ψ t) (ψ h)) := by
  let := ψ.toAlgebra
  obtain ⟨b, hb, him⟩ := RankTwoFrobenius.exists_baseChangeEquiv (R := S) t h
  obtain ⟨i, hi⟩ := exists_iso_of_algEquiv
    (F := (KhovanovB.rankTwoFrobenius h t).baseChange ψ)
    (G := KhovanovB.rankTwoFrobenius (ψ h) (ψ t)) b (fun a => by
      let a' : S ⊗[R] QuadraticAlgebra R t h := a
      show (b a').im = _
      rw [him]
      show _ = counit (R := S) (A := ((KhovanovB.rankTwoFrobenius h t).baseChange ψ).carrier) a'
      induction a' using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
      | tmul s z =>
        show (QuadraticAlgebra.imₗ _ _ z : R) • s = _
        rfl
      | add x z hx hz => rw [map_add, map_add, hx, hz]; exact (map_add _ x z).symm)
  refine ⟨i, (hi _).trans ((hb _ _).trans ?_)⟩
  ext <;> simp

/-- Example. The homomorphism `ℤ[t] → ℤ`, `t ↦ 0`, carries `F₃` to `F₁`, the system at
`h = t = 0`, as Frobenius algebras. -/
theorem exists_baseChange_F3_to_F1 :
    Nonempty ((KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) Polynomial.X).baseChange
      (Polynomial.evalRingHom (0 : ℤ)) ≅ KhovanovB.rankTwoFrobenius (0 : ℤ) 0) := by
  obtain ⟨i, -⟩ := exists_baseChange_rankTwo_iso (Polynomial.evalRingHom (0 : ℤ)) 0 Polynomial.X
  exact ⟨i.trans (CategoryTheory.eqToIso (by simp))⟩

/-- Example. The homomorphism `ℤ[t] → ℚ`, `t ↦ 1`, carries `F₃` to Lee's system over `ℚ`, the one
of `X² = 1` with `ε X = 1` and `Δ X = X ⊗ X + 1 ⊗ 1`, as Frobenius algebras. -/
theorem exists_baseChange_F3_to_lee :
    Nonempty ((KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) Polynomial.X).baseChange
      (Polynomial.aeval (1 : ℚ) : Polynomial ℤ →ₐ[ℤ] ℚ).toRingHom ≅
        KhovanovB.rankTwoFrobenius (0 : ℚ) 1) := by
  obtain ⟨i, -⟩ := exists_baseChange_rankTwo_iso
    (Polynomial.aeval (1 : ℚ) : Polynomial ℤ →ₐ[ℤ] ℚ).toRingHom 0 Polynomial.X
  exact ⟨i.trans (CategoryTheory.eqToIso (by simp))⟩

/-- Property. Base change along the identity gives the Frobenius algebra back. -/
theorem nonempty_baseChange_id_iso (F : CommFrobAlgCat.{u, u} R) :
    Nonempty (F.baseChange (RingHom.id R) ≅ F) := by
  let e : (F.baseChange (RingHom.id R)).carrier ≃ₐ[R] F.carrier :=
    Algebra.TensorProduct.lid R F.carrier
  let εF : R ⊗[R] F.carrier →ₗ[R] R :=
    counit (R := R) (A := (F.baseChange (RingHom.id R)).carrier)
  let e' : R ⊗[R] F.carrier ≃ₐ[R] F.carrier := Algebra.TensorProduct.lid R F.carrier
  have key : (counit : F.carrier →ₗ[R] R) ∘ₗ e'.toLinearMap = εF :=
    TensorProduct.ext' fun s x => by
      show (counit (R := R) (s • x) : R) = εF (s ⊗ₜ[R] x)
      rw [map_smul, smul_eq_mul]
      exact (counit_baseChange (RingHom.id R) F s x).symm
  obtain ⟨i, -⟩ := exists_iso_of_algEquiv (F := F.baseChange (RingHom.id R)) (G := F) e
    fun a => LinearMap.congr_fun key a
  exact ⟨i⟩

/-- Property. Base change is transitive: along `ψ` and then along `χ` it is the base change
along `χ ∘ ψ`. -/
theorem nonempty_baseChange_comp_iso {S T : Type u} [CommRing S] [CommRing T] (ψ : R →+* S)
    (χ : S →+* T) (F : CommFrobAlgCat.{u, u} R) :
    Nonempty ((F.baseChange ψ).baseChange χ ≅ F.baseChange (χ.comp ψ)) := by
  let := ψ.toAlgebra
  let := χ.toAlgebra
  let := (χ.comp ψ).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let e : ((F.baseChange ψ).baseChange χ).carrier ≃ₐ[T] (F.baseChange (χ.comp ψ)).carrier :=
    Algebra.TensorProduct.cancelBaseChange R S T T F.carrier
  let e' : T ⊗[S] (S ⊗[R] F.carrier) ≃ₐ[T] T ⊗[R] F.carrier :=
    Algebra.TensorProduct.cancelBaseChange R S T T F.carrier
  let ε₁ : T ⊗[S] (S ⊗[R] F.carrier) →ₗ[T] T :=
    counit (R := T) (A := ((F.baseChange ψ).baseChange χ).carrier)
  let ε₂ : T ⊗[R] F.carrier →ₗ[T] T := counit (R := T) (A := (F.baseChange (χ.comp ψ)).carrier)
  have key : ε₂ ∘ₗ e'.toLinearMap = ε₁ := TensorProduct.AlgebraTensorModule.ext fun r y => by
    show ε₂ (e' (r ⊗ₜ[S] y)) = ε₁ (r ⊗ₜ[S] y)
    refine Eq.trans ?_ (counit_baseChange χ (F.baseChange ψ) r y).symm
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.tmul_zero, map_zero, map_zero]
      exact (mul_eq_zero_of_right r ((congrArg χ (map_zero
        (counit : (F.baseChange ψ).carrier →ₗ[S] S))).trans (map_zero χ))).symm
    | tmul s x =>
      show ε₂ (e' (r ⊗ₜ[S] (s ⊗ₜ[R] x))) = _
      rw [show e' (r ⊗ₜ[S] (s ⊗ₜ[R] x)) = (s • r) ⊗ₜ[R] x from
        Algebra.TensorProduct.cancelBaseChange_tmul R S T T F.carrier r s x]
      refine (counit_baseChange (χ.comp ψ) F (s • r) x).trans ?_
      refine Eq.trans ?_ (congrArg (fun c => r * χ c) (counit_baseChange ψ F s x)).symm
      rw [Algebra.smul_def, map_mul]
      show χ s * r * χ (ψ _) = r * (χ s * χ (ψ _))
      ring
    | add x z hx hz =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hz, ← mul_add, ← map_add χ]
      exact congrArg (fun c => r * χ c) (map_add _ x z).symm
  obtain ⟨i, -⟩ := exists_iso_of_algEquiv (F := (F.baseChange ψ).baseChange χ)
    (G := F.baseChange (χ.comp ψ)) e fun a => LinearMap.congr_fun key a
  exact ⟨i⟩

/-- Property. Self-duality is kept: the pairing `ε (a b)` of the base change is the extension of
the pairing of `F`, and it again identifies the algebra with its dual. -/
theorem baseChange_selfDual (ψ : R →+* S) (F : CommFrobAlgCat.{u, v} R) :
    letI := ψ.toAlgebra
    (Function.Bijective fun a : (F.baseChange ψ).carrier =>
        (counit : (F.baseChange ψ).carrier →ₗ[S] S) ∘ₗ LinearMap.mulLeft S a) ∧
      ∀ (r s : S) (a b : F.carrier),
        (counit (R := S) (A := (F.baseChange ψ).carrier)
          ((r ⊗ₜ[R] a : S ⊗[R] F.carrier) * (s ⊗ₜ[R] b)) : S) =
          r * s * ψ (counit (R := R) (a * b)) := by
  let := ψ.toAlgebra
  refine ⟨FrobeniusAlgebra.bijective_counit_mulLeft, fun r s a b => ?_⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact counit_baseChange ψ F (r * s) (a * b)

/-- A self-duality of `F`, as in the source: a linear bijection `D` of `A` with the dual module
`A*` under which the unit is the counit, the product is the transpose of `Δ`, the counit is
evaluation at `1` and `Δ` is the transpose of the product. So it is an isomorphism of `F` with
its dual system. -/
def IsSelfDuality (F : CommFrobAlgCat.{u, v} R) (D : F.carrier →ₗ[R] F.carrier →ₗ[R] R) : Prop :=
  Function.Bijective D ∧ D 1 = counit ∧ (∀ a, D a 1 = counit (R := R) a) ∧
    (∀ a b x, D (a * b) x =
      LinearMap.mul' R R (TensorProduct.map (D a) (D b) (comul (R := R) x))) ∧
    ∀ a x y, D a (x * y) =
      LinearMap.mul' R R (TensorProduct.map (D.flip x) (D.flip y) (comul (R := R) a))

/-- In a commutative Frobenius algebra the product and the comultiplication are transposes of one
another under the pairing `ε (a b)`. -/
theorem counit_mul_mul_eq (F : CommFrobAlgCat.{u, v} R) :
    let φ : F.carrier → (F.carrier →ₗ[R] R) :=
      fun a => (counit : F.carrier →ₗ[R] R) ∘ₗ LinearMap.mulLeft R a
    Function.Bijective φ ∧ φ 1 = counit ∧ (∀ a, φ a 1 = counit (R := R) a) ∧
      (∀ a b x, φ (a * b) x =
        LinearMap.mul' R R (TensorProduct.map (φ a) (φ b) (comul (R := R) x))) ∧
      ∀ a x y, φ a (x * y) =
        LinearMap.mul' R R (TensorProduct.map (φ x) (φ y) (comul (R := R) a)) := by
  intro φ
  have key : ∀ a b x : F.carrier, LinearMap.mul' R R (TensorProduct.map (φ a) (φ b)
      (comul (R := R) x)) = counit (R := R) (a * b * x) := fun a b x => by
    have hmul : ∀ w : F.carrier ⊗[R] F.carrier, LinearMap.mul' R R (TensorProduct.map (φ a) (φ b) w)
        = LinearMap.mul' R R (TensorProduct.map (counit (R := R)) (counit (R := R))
            ((a ⊗ₜ[R] b) * w)) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [φ]
      | add p q hp hq => rw [mul_add, map_add, map_add, map_add, map_add, hp, hq]
    have hcε : ∀ z : F.carrier, LinearMap.mul' R R (TensorProduct.map (counit (R := R))
        (counit (R := R)) (comul (R := R) z)) = counit (R := R) z := fun z => by
      have h := congrArg ((LinearMap.mul' R R) ∘ₗ (counit : F.carrier →ₗ[R] R).lTensor R)
        (Coalgebra.rTensor_counit_comul (R := R) z)
      have h2 : TensorProduct.map (counit (R := R)) (counit (R := R)) (comul (R := R) z) =
          (counit : F.carrier →ₗ[R] R).lTensor R
            ((counit : F.carrier →ₗ[R] R).rTensor F.carrier (comul (R := R) z)) := by
        rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
      rw [h2]
      simp at h ⊢
    rw [hmul, show a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : F.carrier)) * ((1 : F.carrier) ⊗ₜ[R] b) by simp,
      mul_assoc, mul_comm ((1 : F.carrier) ⊗ₜ[R] b), ← FrobeniusAlgebra.comul_mul_eq_mul_one_tmul,
      ← FrobeniusAlgebra.comul_mul_eq_tmul_one_mul, hcε]
    congr 1
    ring
  refine ⟨FrobeniusAlgebra.bijective_counit_mulLeft, ?_, fun a => ?_, fun a b x => ?_,
    fun a x y => ?_⟩
  · exact LinearMap.ext fun a => by simp [φ]
  · simp [φ]
  · exact ((key a b x).trans rfl).symm
  · refine ((key x y a).trans ?_).symm
    show _ = counit (R := R) (a * (x * y))
    rw [mul_comm a]

/-- Property. Every commutative Frobenius algebra, so in particular every base change, is
self-dual by the pairing `ε (a b)`. -/
theorem isSelfDuality_pairing (F : CommFrobAlgCat.{u, v} R) :
    IsSelfDuality F ((LinearMap.mul R F.carrier).compr₂ (counit : F.carrier →ₗ[R] R)) := by
  obtain ⟨hbij, h1, hev, hmul, hcomul⟩ := counit_mul_mul_eq F
  have hflip : ∀ x, ((LinearMap.mul R F.carrier).compr₂ (counit : F.carrier →ₗ[R] R)).flip x =
      (counit : F.carrier →ₗ[R] R) ∘ₗ LinearMap.mulLeft R x := fun x =>
    LinearMap.ext fun a => by
      show counit (R := R) (a * x) = counit (R := R) (x * a)
      rw [mul_comm]
  refine ⟨hbij, h1, hev, hmul, fun a x y => ?_⟩
  rw [hflip, hflip]
  exact hcomul a x y

/-- Property. Khovanov's remark, for every homomorphism and every self-dual system: if `D` is a
self-duality of `F`, the base change has a self-duality extending `D`, which pairs `r ⊗ a` with
`s ⊗ x` to `r s ψ (D a x)`. -/
theorem exists_baseChange_selfDuality (ψ : R →+* S) (F : CommFrobAlgCat.{u, v} R)
    (D : F.carrier →ₗ[R] F.carrier →ₗ[R] R) (hD : IsSelfDuality F D) :
    letI := ψ.toAlgebra
    ∃ D', IsSelfDuality (F.baseChange ψ) D' ∧ ∀ (r s : S) (a x : F.carrier),
      D' (r ⊗ₜ[R] a : S ⊗[R] F.carrier) (s ⊗ₜ[R] x : S ⊗[R] F.carrier) =
        r * s * ψ (D a x) := by
  let := ψ.toAlgebra
  obtain ⟨hbij, hone, hev, hmulD, -⟩ := hD
  obtain ⟨hφ, hφ1, hφev, hφmul, -⟩ := counit_mul_mul_eq F
  let L : F.carrier →ₗ[R] (F.carrier →ₗ[R] R) :=
    (LinearMap.mul R F.carrier).compr₂ (counit : F.carrier →ₗ[R] R)
  let L' : F.carrier ≃ₗ[R] (F.carrier →ₗ[R] R) := LinearEquiv.ofBijective L hφ
  let f : F.carrier →ₗ[R] F.carrier := L'.symm.toLinearMap ∘ₗ D
  have hf : ∀ a, L (f a) = D a := fun a => L'.apply_symm_apply (D a)
  have hf1 : f 1 = 1 := hφ.1 (show L (f 1) = L 1 from (hf 1).trans (hone.trans hφ1.symm))
  have hfm : ∀ a b, f (a * b) = f a * f b := fun a b =>
    hφ.1 (show L (f (a * b)) = L (f a * f b) from LinearMap.ext fun x => by
      rw [hf, hmulD, ← hf a, ← hf b]
      exact (hφmul (f a) (f b) x).symm)
  let e₀ : F.carrier ≃ₐ[R] F.carrier := AlgEquiv.ofBijective
    (AlgHom.ofLinearMap f hf1 hfm) (L'.symm.bijective.comp hbij)
  have he₀ : ∀ a x, counit (R := R) (e₀ a * x) = D a x := fun a x =>
    LinearMap.congr_fun (hf a) x
  have he₀ε : ∀ a, counit (R := R) (e₀ a) = counit (R := R) a := fun a => by
    rw [← mul_one (e₀ a), he₀, hev]
  let G := F.baseChange ψ
  let e : G.carrier ≃ₐ[S] G.carrier :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e₀
  have heε : ∀ a, counit (R := S) (e a) = counit (R := S) a := fun a => by
    let a' : S ⊗[R] F.carrier := a
    show counit (R := S) (A := G.carrier) (e a') = counit (R := S) (A := G.carrier) a'
    induction a' using TensorProduct.induction_on with
    | zero => exact congrArg _ (map_zero e)
    | tmul r z =>
      refine (counit_baseChange ψ F r (e₀ z)).trans ?_
      rw [he₀ε]
      exact (counit_baseChange ψ F r z).symm
    | add x z hx hz =>
      exact ((congrArg _ (map_add e x z)).trans (map_add _ _ _)).trans
        ((congr (congrArg HAdd.hAdd hx) hz).trans (map_add _ _ _).symm)
  obtain ⟨hbij', h1', hev', hmul', hcomul'⟩ := counit_mul_mul_eq G
  let D' : G.carrier →ₗ[S] (G.carrier →ₗ[S] S) :=
    ((LinearMap.mul S G.carrier).compr₂ (counit : G.carrier →ₗ[S] S)) ∘ₗ e.toLinearMap
  have hD' : ∀ a, D' a = (counit : G.carrier →ₗ[S] S) ∘ₗ LinearMap.mulLeft S (e a) := fun a => rfl
  have hflip : ∀ x, D'.flip x =
      ((counit : G.carrier →ₗ[S] S) ∘ₗ LinearMap.mulLeft S x) ∘ₗ e.toLinearMap := fun x =>
    LinearMap.ext fun a => by
      show counit (R := S) (e a * x) = counit (R := S) (x * e a)
      rw [mul_comm]
  refine ⟨D', ⟨hbij'.comp e.bijective, ?_, fun a => ?_, fun a c x => ?_, fun a x y => ?_⟩,
    fun r s a x => ?_⟩
  · rw [hD', map_one e]
    exact h1'
  · exact (congrArg _ (mul_one (e a))).trans (heε a)
  · rw [hD', hD', hD', map_mul e]
    exact hmul' (e a) (e c) x
  · rw [hflip, hflip, hD', hcomul' (e a) x y, FrobeniusAlgebra.comul_algEquiv e heε]
    simp only [TensorProduct.map_comp, LinearMap.comp_apply]
  · refine (show _ = counit (R := S) (A := G.carrier)
      ((r ⊗ₜ[R] e₀ a : S ⊗[R] F.carrier) * (s ⊗ₜ[R] x)) from rfl).trans ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine (counit_baseChange ψ F (r * s) (e₀ a * x)).trans ?_
    rw [he₀]

/-- Example. Every base change of `F₃`, among them `F₁` and Lee's system, is self-dual by the
dual bases: `1 ⊗ X` is sent to the functional with value `1` at `1 ⊗ 1` and `0` at `1 ⊗ X`. -/
theorem exists_selfDuality_baseChange_F3 (ψ : Polynomial ℤ →+* S) :
    letI := ψ.toAlgebra
    let X : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0 := ω
    ∃ D, IsSelfDuality
        ((KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) Polynomial.X).baseChange ψ) D ∧
      D ((1 : S) ⊗ₜ[Polynomial ℤ] X) ((1 : S) ⊗ₜ[Polynomial ℤ] 1) = 1 ∧
      D ((1 : S) ⊗ₜ[Polynomial ℤ] X) ((1 : S) ⊗ₜ[Polynomial ℤ] X) = 0 := by
  let := ψ.toAlgebra
  intro X
  let F := KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) Polynomial.X
  obtain ⟨D, hD, hval⟩ := exists_baseChange_selfDuality ψ F _ (isSelfDuality_pairing F)
  refine ⟨D, hD, ?_, ?_⟩
  · refine (hval 1 1 X 1).trans ?_
    show (1 : S) * 1 * ψ (KhovanovB.rankTwoCounit 0 Polynomial.X (X * 1)) = 1
    simp [X, KhovanovB.rankTwoCounit]
  · refine (hval 1 1 X X).trans ?_
    show (1 : S) * 1 * ψ (KhovanovB.rankTwoCounit 0 Polynomial.X (X * X)) = 0
    simp [X, KhovanovB.rankTwoCounit]

/-- Property. Twisting by a unit and then by its inverse gives the Frobenius algebra back. -/
theorem nonempty_twist_inv_iso (F : CommFrobAlgCat.{u, v} R) (z : F.carrierˣ) :
    Nonempty ((F.twist z).twist z⁻¹ ≅ F) := by
  let e : ((F.twist z).twist z⁻¹).carrier ≃ₐ[R] F.carrier :=
    (AlgEquiv.refl : F.carrier ≃ₐ[R] F.carrier)
  have key : ∀ a : F.carrier, counit (R := R) (A := F.carrier) a =
      counit (R := R) (A := F.carrier) ((z : F.carrier) * ((↑z⁻¹ : F.carrier) * a)) :=
    fun a => by rw [Units.mul_inv_cancel_left]
  obtain ⟨i, -⟩ := exists_iso_of_algEquiv (F := (F.twist z).twist z⁻¹) (G := F) e key
  exact ⟨i⟩

/-- Example. The twist of `X² = 0` over `S` by `1 - c X`, which for `S = ℤ[c]` is `F₂`, twisted
back by the inverse is the base change of `F₁` along `ℤ → S`, so `F₂' = F₁ ⊗ ℤ[c]`. -/
theorem exists_baseChange_F1_to_F2' {S : Type} [CommRing S] (c : S) :
    ∃ y : (KhovanovB.rankTwoFrobenius (0 : S) 0).carrierˣ,
      (y : (KhovanovB.rankTwoFrobenius (0 : S) 0).carrier) = (⟨1, -c⟩ : QuadraticAlgebra S 0 0) ∧
        Nonempty ((((KhovanovB.rankTwoFrobenius (0 : S) 0).twist y).twist y⁻¹) ≅
          (KhovanovB.rankTwoFrobenius (0 : ℤ) 0).baseChange (Int.castRingHom S)) := by
  let y : (QuadraticAlgebra S (0 : S) 0)ˣ :=
    ⟨⟨1, -c⟩, ⟨1, c⟩, by ext <;> simp, by ext <;> simp⟩
  obtain ⟨i⟩ := nonempty_twist_inv_iso (KhovanovB.rankTwoFrobenius (0 : S) 0) y
  have h : ∀ h' t' : S, h' = 0 → t' = 0 →
      Nonempty (KhovanovB.rankTwoFrobenius (0 : S) 0 ≅ KhovanovB.rankTwoFrobenius h' t') := by
    rintro h' t' rfl rfl
    exact ⟨Iso.refl _⟩
  obtain ⟨k⟩ := h _ _ (map_zero (Int.castRingHom S)) (map_zero (Int.castRingHom S))
  obtain ⟨j, -⟩ := exists_baseChange_rankTwo_iso (Int.castRingHom S) 0 0
  exact ⟨y, rfl, ⟨i.trans (k.trans j.symm)⟩⟩

/-- Property. A twist is forgotten by every base change under which the twisted counit agrees
with the old one. -/
theorem nonempty_baseChange_twist_iso {S : Type u} [CommRing S] (ψ : R →+* S)
    (F : CommFrobAlgCat.{u, u} R) (y : F.carrierˣ)
    (h : ∀ a, ψ (counit (R := R) ((y : F.carrier) * a)) = ψ (counit (R := R) a)) :
    Nonempty ((F.twist y).baseChange ψ ≅ F.baseChange ψ) := by
  let := ψ.toAlgebra
  let e : ((F.twist y).baseChange ψ).carrier ≃ₐ[S] (F.baseChange ψ).carrier :=
    (AlgEquiv.refl : S ⊗[R] F.carrier ≃ₐ[S] S ⊗[R] F.carrier)
  let ε₁ : S ⊗[R] F.carrier →ₗ[S] S := counit (R := S) (A := (F.baseChange ψ).carrier)
  let ε₂ : S ⊗[R] F.carrier →ₗ[S] S := counit (R := S) (A := ((F.twist y).baseChange ψ).carrier)
  have key : ε₁ = ε₂ := TensorProduct.AlgebraTensorModule.ext fun s a =>
    (counit_baseChange ψ F s a).trans
      ((congrArg (s * ·) (h a).symm).trans (counit_baseChange ψ (F.twist y) s a).symm)
  obtain ⟨i, -⟩ := exists_iso_of_algEquiv (F := (F.twist y).baseChange ψ) (G := F.baseChange ψ) e
    fun a => LinearMap.congr_fun key a
  exact ⟨i⟩

/-- Example. The homomorphism `ℤ[c] → ℤ`, `c ↦ 0`, carries `F₂`, the twist of `X² = 0` over
`ℤ[c]` by `1 - c X`, to `F₁`. -/
theorem exists_baseChange_F2_to_F1 :
    ∃ y : (KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) 0).carrierˣ,
      (y : (KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) 0).carrier) =
          (⟨1, -Polynomial.X⟩ : QuadraticAlgebra (Polynomial ℤ) 0 0) ∧
        Nonempty (((KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) 0).twist y).baseChange
          (Polynomial.evalRingHom (0 : ℤ)) ≅ KhovanovB.rankTwoFrobenius (0 : ℤ) 0) := by
  let y : (QuadraticAlgebra (Polynomial ℤ) 0 0)ˣ :=
    ⟨⟨1, -Polynomial.X⟩, ⟨1, Polynomial.X⟩, by ext <;> simp, by ext <;> simp⟩
  obtain ⟨i⟩ := nonempty_baseChange_twist_iso (Polynomial.evalRingHom (0 : ℤ))
    (KhovanovB.rankTwoFrobenius (0 : Polynomial ℤ) 0) y fun a => by
      let a' : QuadraticAlgebra (Polynomial ℤ) 0 0 := a
      show Polynomial.evalRingHom (0 : ℤ) ((y : QuadraticAlgebra (Polynomial ℤ) 0 0) * a').im =
        Polynomial.evalRingHom (0 : ℤ) a'.im
      simp [y]
  obtain ⟨j, -⟩ := exists_baseChange_rankTwo_iso (Polynomial.evalRingHom (0 : ℤ))
    (0 : Polynomial ℤ) 0
  exact ⟨y, rfl, ⟨i.trans (j.trans (CategoryTheory.eqToIso (by simp)))⟩⟩

/-- Example. The homomorphism `ℤ[h, t] → 𝔽₂[H]`, `h ↦ H`, `t ↦ 0`, carries `F₅` to `F₆`. -/
theorem exists_baseChange_F5_to_F6 :
    Nonempty ((KhovanovB.rankTwoFrobenius KhovanovB.universalH KhovanovB.universalT).baseChange
      (MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial (ZMod 2))) ![Polynomial.X, 0]) ≅
        KhovanovB.rankTwoFrobenius (Polynomial.X : Polynomial (ZMod 2)) 0) := by
  obtain ⟨i, -⟩ := exists_baseChange_rankTwo_iso
    (MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial (ZMod 2))) ![Polynomial.X, 0])
    KhovanovB.universalH KhovanovB.universalT
  exact ⟨i.trans (CategoryTheory.eqToIso (by simp))⟩

/-- Property. Once the scalars have a square root `s` of `t`, the system `X² = t` splits as
`S × S` if `2 s` is invertible, with `X ↦ (s, -s)` and `2 s ε (u, v) = u - v`, and has the
nilpotent `X + s` if `2 = 0`. -/
theorem exists_baseChange_split (ψ : R →+* S) (t : R) (s : S) (hs : ψ t = s * s) :
    letI := ψ.toAlgebra
    (IsUnit (2 * s) → ∃ e : ((KhovanovB.rankTwoFrobenius (0 : R) t).baseChange ψ).carrier ≃ₐ[S]
        S × S, e ((1 : S) ⊗ₜ[R] (ω : QuadraticAlgebra R t 0)) = (s, -s) ∧
          ∀ a, 2 * s * counit (R := S) a = (e a).1 - (e a).2) ∧
      ((2 : S) = 0 → ((1 : S) ⊗ₜ[R] (ω : QuadraticAlgebra R t 0) + s ⊗ₜ[R] 1) ^ 2 = 0) := by
  let := ψ.toAlgebra
  refine ⟨fun hu => ?_, fun h2 => ?_⟩
  · obtain ⟨b, hb, him⟩ := RankTwoFrobenius.exists_baseChangeEquiv (R := S) t (0 : R)
    have ht : algebraMap R S t = s * s := hs
    let f : QuadraticAlgebra S (algebraMap R S t) (algebraMap R S 0) →ₐ[S] S × S :=
      QuadraticAlgebra.lift ⟨(s, -s), by ext <;> simp [ht]⟩
    have hf : ∀ z, f z = (z.re + z.im * s, z.re - z.im * s) := fun z => by
      ext <;> simp [f, QuadraticAlgebra.lift, sub_eq_add_neg]
    obtain ⟨u, hu⟩ := hu
    have hbij : Function.Bijective f := by
      constructor
      · intro z w hzw
        rw [hf, hf, Prod.mk.injEq] at hzw
        have him : z.im = w.im := by
          refine u.mul_right_inj.1 ?_
          rw [hu]
          linear_combination hzw.1 - hzw.2
        refine QuadraticAlgebra.ext ?_ him
        have := hzw.1
        rw [him] at this
        exact add_right_cancel this
      · rintro ⟨p, q⟩
        refine ⟨⟨p - ↑u⁻¹ * (p - q) * s, ↑u⁻¹ * (p - q)⟩, ?_⟩
        have hinv : (↑u⁻¹ : S) * (2 * s) = 1 := by rw [← hu, Units.inv_mul]
        rw [hf]
        refine Prod.ext (by ring) ?_
        show p - ↑u⁻¹ * (p - q) * s - ↑u⁻¹ * (p - q) * s = q
        linear_combination (q - p) * hinv
    refine ⟨b.trans (AlgEquiv.ofBijective f hbij), ?_, fun a => ?_⟩
    · show f (b _) = _
      refine (congrArg f (hb (1 : S) (ω : QuadraticAlgebra R t 0))).trans ?_
      rw [hf]
      simp
    · show _ = (f (b a)).1 - (f (b a)).2
      rw [hf]
      have ha : counit (R := S) a = (b a).im := by
        refine Eq.trans ?_ (him a).symm
        let a' : S ⊗[R] QuadraticAlgebra R t 0 := a
        show counit (R := S) (A := ((KhovanovB.rankTwoFrobenius (0 : R) t).baseChange ψ).carrier)
          a' = TensorProduct.AlgebraTensorModule.rid R S S
            ((QuadraticAlgebra.imₗ (R := R) (a := t) (b := (0 : R))).baseChange S a')
        induction a' using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]; exact map_zero _
        | tmul r z => rfl
        | add x z hx hz => rw [map_add, map_add, ← hx, ← hz]; exact map_add _ x z
      rw [ha]
      ring
  · have hX := (baseChange_rankTwo ψ (0 : R) t).1
    rw [map_zero, TensorProduct.zero_tmul, zero_add] at hX
    rw [pow_two, add_mul, mul_add, mul_add, hX, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      one_mul, one_mul, mul_one, hs]
    have : ∀ x : S ⊗[R] QuadraticAlgebra R t 0, x + x = 0 := fun x => by
      rw [← two_smul S x, h2, zero_smul]
    linear_combination this ((s * s) ⊗ₜ[R] (1 : QuadraticAlgebra R t 0)) +
      this (s ⊗ₜ[R] (ω : QuadraticAlgebra R t 0))

/-- Example. The field `ℚ(√2)` with `ε √2 = 1` becomes `ℝ × ℝ` over `ℝ`. -/
theorem exists_baseChange_sqrtTwo :
    Nonempty (((KhovanovB.rankTwoFrobenius (0 : ℚ) 2).baseChange
      (algebraMap ℚ ℝ)).carrier ≃ₐ[ℝ] ℝ × ℝ) := by
  obtain ⟨h, -⟩ := exists_baseChange_split (algebraMap ℚ ℝ) (2 : ℚ) (Real.sqrt 2)
    (by simp)
  exact ⟨(h (IsUnit.mk0 _ (by positivity))).choose⟩

end BaseChangeSanity

end CommFrobAlgCat
