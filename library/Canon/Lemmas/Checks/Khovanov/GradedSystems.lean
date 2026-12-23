/-
Khovanov's graded Frobenius systems of rank two.
-/
import Canon.Frobenius.Twist
import Canon.Khovanov.UniversalSystem
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Tactic.LinearCombination

/-!
# Graded Frobenius systems of rank two

Khovanov's Frobenius systems are graded: the ground ring and the algebra have integral degrees, and
the comultiplication and the counit have the degrees `2` and `-2`.  Here are his examples, in the
sense of `KhovanovB.GradedFrobeniusSystem`.  All of them are twists of systems with `ε 1 = 0` and
`ε X = 1`.

## Main definitions

* `Checks.GradedSystems.twist`: the twist of a graded system by a unit of degree `0`.
* `Checks.GradedSystems.gradedRankTwo`: a rank two system with `ε 1 = 0` and `ε X = 1`.
* `Checks.GradedSystems.gradedTwisted`: the rank two system of six elements `a, c, e, f, h, t`.
* `Checks.GradedSystems.systemTwo`, `Checks.GradedSystems.systemThree`: the systems over `ℤ[c]` and
  `ℤ[t]`.

## Main results

* `Checks.GradedSystems.gradedTwisted_apply`: the structure maps of the system of six elements.
-/

open KhovanovB TensorProduct
open scoped QuadraticAlgebra

noncomputable section

namespace Checks.GradedSystems

universe u v

section Twist

variable {R : Type u} [CommRing R] {d : ℤ}

/-- The twist of a graded Frobenius system by a unit of degree `0`. -/
def twist (F : GradedFrobeniusSystem.{u, v} R d) (y : F.toSystem.carrierˣ)
    (hy : (y : F.toSystem.carrier) ∈ F.grading 0)
    (hy' : (↑y⁻¹ : F.toSystem.carrier) ∈ F.grading 0) : GradedFrobeniusSystem R d where
  toSystem := F.toSystem.twist y
  algebraMap_injective := F.algebraMap_injective
  ringGrading := F.ringGrading
  grading := F.grading
  ringGraded := F.ringGraded
  ringIsInternal := F.ringIsInternal
  graded := F.graded
  isInternal := F.isInternal
  smul_mem := F.smul_mem
  counit_mem n _ ha := F.counit_mem n _ (zero_add n ▸ F.graded.mul_mem hy ha)
  comul_mem n _ ha := F.comul_mem n _ (zero_add n ▸ F.graded.mul_mem hy' ha)

end Twist

variable {R : Type u} [CommRing R] {h t : R} {𝒜 : ℤ → AddSubgroup R}

variable (h t 𝒜) in
/-- The grading of `A = R[X] / (X² - h X - t)` with `X` in degree `2`, for a graded ring `R`. -/
def quadraticGrading (n : ℤ) : AddSubgroup (QuadraticAlgebra R t h) where
  carrier := {a | a.re ∈ 𝒜 n ∧ a.im ∈ 𝒜 (n - 2)}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  neg_mem' ha := ⟨neg_mem ha.1, neg_mem ha.2⟩

/-- The algebra is the direct sum of its parts. -/
theorem isInternal_quadraticGrading (h𝒜 : DirectSum.IsInternal 𝒜) :
    DirectSum.IsInternal (quadraticGrading h t 𝒜) := by
  let e : R × R ≃+ QuadraticAlgebra R t h :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.re, a.im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hp := GradedModule.isInternal_prod h𝒜
    (GradedModule.isInternal_comp_equiv (Equiv.subRight (2 : ℤ)) h𝒜)
  rw [GradedModule.isInternal_addSubgroup_iff] at hp ⊢
  have he : quadraticGrading h t 𝒜 =
      fun n => e.mapAddSubgroup ((𝒜 n).prod (𝒜 (Equiv.subRight (2 : ℤ) n))) := by
    funext n
    ext a
    constructor
    · exact fun ha => ⟨(a.re, a.im), ha, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp
  rw [he]
  exact ⟨(iSupIndep_map_orderIso_iff _).2 hp.1, by rw [← OrderIso.map_iSup, hp.2, OrderIso.map_top]⟩

variable [SetLike.GradedMonoid 𝒜]

/-- Degrees add under products. -/
theorem mul_mem_of_add_eq {i j k : ℤ} {p q : R} (hp : p ∈ 𝒜 i) (hq : q ∈ 𝒜 j) (e : i + j = k) :
    p * q ∈ 𝒜 k :=
  e ▸ SetLike.mul_mem_graded hp hq

/-- The rank two system of two elements `h` and `t` of degrees `2` and `4` of a graded ring. -/
def gradedRankTwo (h𝒜 : DirectSum.IsInternal 𝒜) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) :
    GradedFrobeniusSystem R 2 where
  toSystem := rankTwoFrobenius h t
  algebraMap_injective := QuadraticAlgebra.algebraMap_injective
  ringGrading := 𝒜
  grading := quadraticGrading h t 𝒜
  ringGraded := inferInstance
  ringIsInternal := h𝒜
  graded :=
    { one_mem := ⟨SetLike.one_mem_graded 𝒜, zero_mem _⟩
      mul_mem := fun i j (a b : QuadraticAlgebra R t h) ha hb =>
        ⟨add_mem (mul_mem_of_add_eq ha.1 hb.1 rfl)
            (mul_mem_of_add_eq (mul_mem_of_add_eq ht ha.2 rfl) hb.2 (by ring)),
          add_mem (add_mem (mul_mem_of_add_eq ha.1 hb.2 (by ring))
              (mul_mem_of_add_eq ha.2 hb.1 (by ring)))
            (mul_mem_of_add_eq (mul_mem_of_add_eq hh ha.2 rfl) hb.2 (by ring))⟩ }
  isInternal := isInternal_quadraticGrading h𝒜
  smul_mem i j r a hr ha := ⟨mul_mem_of_add_eq hr ha.1 rfl, mul_mem_of_add_eq hr ha.2 (by ring)⟩
  counit_mem n a ha := ha.2
  comul_mem n (a : QuadraticAlgebra R t h) ha := by
    obtain ⟨hr, hs⟩ := ha
    have h0 : ∀ {i : ℤ} {p : R}, p ∈ 𝒜 i →
        p • (1 : QuadraticAlgebra R t h) ∈ quadraticGrading h t 𝒜 i :=
      fun hp => ⟨by simpa using hp, by simp⟩
    have h2 : ∀ {i : ℤ} {p : R}, p ∈ 𝒜 i →
        p • (ω : QuadraticAlgebra R t h) ∈ quadraticGrading h t 𝒜 (i + 2) :=
      fun hp => ⟨by simp, by simpa using hp⟩
    have hω : (ω : QuadraticAlgebra R t h) ∈ quadraticGrading h t 𝒜 2 :=
      ⟨by simp, by simpa using SetLike.one_mem_graded 𝒜⟩
    have h1 : (1 : QuadraticAlgebra R t h) ∈ quadraticGrading h t 𝒜 0 :=
      ⟨by simpa using SetLike.one_mem_graded 𝒜, by simp⟩
    have key : ∀ {i j : ℤ} {x y : QuadraticAlgebra R t h}, x ∈ quadraticGrading h t 𝒜 i →
        y ∈ quadraticGrading h t 𝒜 j → i + j = n + 2 →
          x ⊗ₜ[R] y ∈ AddSubgroup.closure {z | ∃ i j, i + j = n + 2 ∧
            ∃ x ∈ quadraticGrading h t 𝒜 i, ∃ y ∈ quadraticGrading h t 𝒜 j, z = x ⊗ₜ[R] y} :=
      fun hx hy e => AddSubgroup.subset_closure ⟨_, _, e, _, hx, _, hy, rfl⟩
    change rankTwoComul h t a ∈ _
    simp only [rankTwoComul, LinearMap.add_apply, LinearMap.smulRight_apply,
      QuadraticAlgebra.reₗ_apply, QuadraticAlgebra.imₗ_apply, smul_add, smul_sub,
      TensorProduct.smul_tmul', smul_smul]
    exact add_mem (sub_mem (add_mem (key (h0 hr) hω (by ring)) (key (h2 hr) h1 (by ring)))
      (key (h0 (mul_mem_of_add_eq hr hh rfl)) h1 (by ring)))
      (add_mem (key (h2 hs) hω (by ring))
        (key (h0 (mul_mem_of_add_eq hs ht rfl)) h1 (by ring)))

variable {a c e f : R}

/-- The unit `a + c h - c X`, with the inverse `f + e X`. -/
def twistingUnit (h1 : a * e - c * f = 0) (h2 : a * f + c * h * f - c * e * t = 1) :
    (QuadraticAlgebra R t h)ˣ :=
  Units.mkOfMulEqOne ⟨a + c * h, -c⟩ ⟨f, e⟩ <| by
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      linear_combination h2
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      linear_combination h1

/-- The rank two system of elements `a`, `c`, `e`, `f`, `h`, `t` of degrees `0`, `-2`, `-2`, `0`,
`2`, `4` with `a e = c f` and `a f + c h f - c e t = 1`. -/
def gradedTwisted (h𝒜 : DirectSum.IsInternal 𝒜) (ha : a ∈ 𝒜 0) (hc : c ∈ 𝒜 (-2)) (he : e ∈ 𝒜 (-2))
    (hf : f ∈ 𝒜 0) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (h1 : a * e - c * f = 0)
    (h2 : a * f + c * h * f - c * e * t = 1) : GradedFrobeniusSystem R 2 :=
  twist (gradedRankTwo h𝒜 hh ht) (twistingUnit h1 h2)
    ⟨add_mem ha (mul_mem_of_add_eq hc hh rfl), neg_mem hc⟩ ⟨hf, he⟩

/-- The comultiplication of a rank two system at `f + e X` and at `(f + e X) X`. -/
theorem rankTwoComul_mk_mul (e f : R) :
    letI I : QuadraticAlgebra R t h := 1
    rankTwoComul h t (⟨f, e⟩ * 1) =
        (e * t - h * f) • (I ⊗ₜ[R] I) + e • (ω ⊗ₜ[R] ω) + f • (I ⊗ₜ[R] ω + ω ⊗ₜ[R] I) ∧
      rankTwoComul h t (⟨f, e⟩ * ω) =
        (f * t) • (I ⊗ₜ[R] I) + (e * t) • (I ⊗ₜ[R] ω + ω ⊗ₜ[R] I) +
          (f + e * h) • (ω ⊗ₜ[R] ω) := by
  constructor <;>
  · simp only [rankTwoComul, LinearMap.add_apply, LinearMap.smulRight_apply,
      QuadraticAlgebra.reₗ_apply, QuadraticAlgebra.imₗ_apply, mul_one, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im]
    module

/-- **The structure maps** of the rank two system of six elements: `ε 1 = -c`, `ε X = a`,
`Δ 1 = (e t - h f) 1 ⊗ 1 + e X ⊗ X + f (1 ⊗ X + X ⊗ 1)` and
`Δ X = f t 1 ⊗ 1 + e t (1 ⊗ X + X ⊗ 1) + (f + e h) X ⊗ X`. -/
theorem gradedTwisted_apply (h𝒜 : DirectSum.IsInternal 𝒜) (ha : a ∈ 𝒜 0) (hc : c ∈ 𝒜 (-2))
    (he : e ∈ 𝒜 (-2)) (hf : f ∈ 𝒜 0) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (h1 : a * e - c * f = 0)
    (h2 : a * f + c * h * f - c * e * t = 1) :
    letI S := (gradedTwisted h𝒜 ha hc he hf hh ht h1 h2).toSystem
    letI X : S.carrier := (ω : QuadraticAlgebra R t h)
    (Coalgebra.counit (1 : S.carrier) : R) = -c ∧ (Coalgebra.counit X : R) = a ∧
      Coalgebra.comul (R := R) (1 : S.carrier) =
        (e * t - h * f) • (1 ⊗ₜ 1) + e • (X ⊗ₜ X) + f • (1 ⊗ₜ X + X ⊗ₜ 1) ∧
      Coalgebra.comul (R := R) X =
        (f * t) • (1 ⊗ₜ 1) + (e * t) • (1 ⊗ₜ X + X ⊗ₜ 1) + (f + e * h) • (X ⊗ₜ X) := by
  refine ⟨?_, ?_, (rankTwoComul_mk_mul e f).1, (rankTwoComul_mk_mul e f).2⟩
  · change (⟨a + c * h, -c⟩ * 1 : QuadraticAlgebra R t h).im = -c
    rw [mul_one]
  · change (⟨a + c * h, -c⟩ * ω : QuadraticAlgebra R t h).im = a
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im]
    ring

/-- The ring of integral polynomials in one variable of degree `k`. -/
def variableGrading (k n : ℤ) : AddSubgroup (MvPolynomial (Fin 1) ℤ) :=
  (MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ => k) n).toAddSubgroup

instance (k : ℤ) : SetLike.GradedMonoid (variableGrading k) where
  one_mem := MvPolynomial.isWeightedHomogeneous_one ℤ _
  mul_mem _ _ _ _ := MvPolynomial.IsWeightedHomogeneous.mul

/-- The ring of polynomials is the direct sum of its parts. -/
theorem isInternal_variableGrading (k : ℤ) : DirectSum.IsInternal (variableGrading k) :=
  let _ := MvPolynomial.weightedGradedAlgebra ℤ fun _ : Fin 1 => k
  DirectSum.Decomposition.isInternal
    (MvPolynomial.weightedHomogeneousSubmodule ℤ fun _ : Fin 1 => k)

/-- **The system over `ℤ[c]`**, with `c` in degree `-2`: the ring `ℤ[c][X] / (X²)` with `ε 1 = -c`
and `ε X = 1`. -/
def systemTwo : GradedFrobeniusSystem (MvPolynomial (Fin 1) ℤ) 2 :=
  gradedTwisted (a := 1) (c := .X 0) (e := .X 0) (f := 1) (h := 0) (t := 0)
    (isInternal_variableGrading (-2)) (SetLike.one_mem_graded _)
    (MvPolynomial.isWeightedHomogeneous_X ℤ _ _) (MvPolynomial.isWeightedHomogeneous_X ℤ _ _)
    (SetLike.one_mem_graded _) (zero_mem _) (zero_mem _) (by ring) (by ring)

/-- **The system over `ℤ[t]`**, with `t` in degree `4`: the ring `ℤ[t][X] / (X² - t)` with `ε 1 = 0`
and `ε X = 1`. -/
def systemThree : GradedFrobeniusSystem (MvPolynomial (Fin 1) ℤ) 2 :=
  gradedRankTwo (h := 0) (t := .X 0) (isInternal_variableGrading 4) (zero_mem _)
    (MvPolynomial.isWeightedHomogeneous_X ℤ _ _)

end Checks.GradedSystems
