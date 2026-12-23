import Canon.Homfly.SkeinAlgebra
import Canon.Lemmas.ComparisonTheorems.TangleSkein.MortonTraczyk
import Canon.Lemmas.Homfly.BraidQuot
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Hecke.LimitLift
import Canon.Hecke.BraidHom
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.RepresentationTheory.Hecke.TypeA
import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the HOMFLY skein algebra of braids

The skein relation, at a generator and at a crossing inside a braid; the quadratic relation
that follows from it; the universal property; spanning by braids; the isomorphisms with the
Hecke algebra in its two usual normalisations; the relation in the forms of the two sources
and the idempotents `(q - t s σ_i) / (1 + q)` with their relations; the dimension `k !`;
one-dimensional representations; the cases of at most one strand, of `t = 0` and of `x = 0`.
Over a commutative coefficient ring with `t` a unit: the relation, the universal property, the
isomorphisms with the Hecke algebra and with its presentation in the first source's parameters,
the basis size `k !`, change of the coefficient ring, the isomorphism with the skein algebra of
oriented tangles, and the ring of Laurent polynomials in three variables of the first source as an
example.
-/

namespace Homfly.SkeinAlgebraSanity

open Braid.BraidGroup

section General

variable {K : Type*} [Field K] (t x : K) {k : ℕ}

/-- The relation that defines the skein algebra relates the two sides of the skein relation of
each Artin generator. -/
theorem skeinRel_generator (i : Fin (k - 1)) :
    skeinRel K t x k
      (t • MonoidAlgebra.of K (Braid.BraidGroup k) (σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (σ i)⁻¹)
      (x • MonoidAlgebra.of K (Braid.BraidGroup k) 1) :=
  ⟨i, by rw [Ring.inverse_eq_inv], rfl⟩

/-- The relation that defines the skein algebra relates nothing else. -/
theorem skeinRel_only (u v : MonoidAlgebra K (Braid.BraidGroup k)) (h : skeinRel K t x k u v) :
    ∃ i : Fin (k - 1),
      u = t • MonoidAlgebra.of K (Braid.BraidGroup k) (σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (σ i)⁻¹ ∧
      v = x • MonoidAlgebra.of K (Braid.BraidGroup k) 1 := by
  obtain ⟨i, hu, hv⟩ := h
  exact ⟨i, by rw [hu, Ring.inverse_eq_inv], hv⟩

/-- The skein relation holds for the classes of each Artin generator and its inverse. -/
theorem skein (i : Fin (k - 1)) :
    t • SkeinAlgebra.ofBraid t x (σ i) - t⁻¹ • SkeinAlgebra.ofBraid t x (σ i)⁻¹ =
      x • (1 : SkeinAlgebra K t x k) :=
  braidClass_skein t x (skeinRel K t x k) (skeinRel_generator t x) i

/-- The skein relation holds at every crossing of every braid: the braids `β σ_i γ`,
`β σ_i⁻¹ γ` and `β γ` are related as positive crossing, negative crossing and smoothing. -/
theorem skein_at_crossing (β γ : Braid.BraidGroup k) (i : Fin (k - 1)) :
    t • SkeinAlgebra.ofBraid t x (β * σ i * γ) -
        t⁻¹ • SkeinAlgebra.ofBraid t x (β * (σ i)⁻¹ * γ) =
      x • SkeinAlgebra.ofBraid t x (β * γ) :=
  braidClass_skein_mul t x (skeinRel K t x k) (skeinRel_generator t x) β γ i

/-- For `t ≠ 0` the class of a generator satisfies the quadratic relation
`σ ^ 2 = (x / t) σ + 1 / t ^ 2`. -/
theorem generator_sq (ht : t ≠ 0) (i : Fin (k - 1)) :
    SkeinAlgebra.ofBraid t x (σ i) * SkeinAlgebra.ofBraid t x (σ i) =
      (x * t⁻¹) • SkeinAlgebra.ofBraid t x (σ i) + (t⁻¹ * t⁻¹) • (1 : SkeinAlgebra K t x k) :=
  braidClass_σ_mul_self t x (skeinRel K t x k) (skeinRel_generator t x) ht i

/-- For `t ≠ 0` the class of the inverse of a generator is `t ^ 2 σ - t x`. -/
theorem generator_inv (ht : t ≠ 0) (i : Fin (k - 1)) :
    SkeinAlgebra.ofBraid t x (σ i)⁻¹ =
      (t * t) • SkeinAlgebra.ofBraid t x (σ i) - (t * x) • (1 : SkeinAlgebra K t x k) := by
  have h := congrArg (fun y => t • y) (skein t x i)
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul] at h
  rw [← h]
  abel

/-- The universal property: a homomorphism from the braid group to the multiplicative monoid
of an algebra that satisfies the skein relation on the generators extends in exactly one way to
an algebra map out of the skein algebra. -/
theorem existsUnique_lift {A : Type*} [Ring A] [Algebra K A] (f : Braid.BraidGroup k →* A)
    (hf : ∀ i : Fin (k - 1), t • f (σ i) - t⁻¹ • f (σ i)⁻¹ = x • (1 : A)) :
    ∃! F : SkeinAlgebra K t x k →ₐ[K] A, ∀ β, F (SkeinAlgebra.ofBraid t x β) = f β := by
  refine ⟨skeinLift t x (skeinRel K t x k) (skeinRel_only t x) f hf,
    fun β => skeinLift_braidClass t x (skeinRel K t x k) _ f hf β, fun G hG => ?_⟩
  refine quot_algHom_ext (skeinRel K t x k) fun i => ?_
  exact (hG (σ i)).trans (skeinLift_braidClass t x (skeinRel K t x k) _ f hf (σ i)).symm

/-- An algebra map out of the skein algebra sends the generators to elements that satisfy the
skein relation, so the relation in the universal property is needed. -/
theorem skein_of_algHom {A : Type*} [Ring A] [Algebra K A] (F : SkeinAlgebra K t x k →ₐ[K] A)
    (i : Fin (k - 1)) :
    t • F (SkeinAlgebra.ofBraid t x (σ i)) - t⁻¹ • F (SkeinAlgebra.ofBraid t x (σ i)⁻¹) =
      x • (1 : A) := by
  have h := congrArg F (skein t x i)
  rwa [map_sub, map_smul, map_smul, map_smul, map_one] at h

/-- The classes of braids span the skein algebra. -/
theorem span_braids :
    Submodule.span K (Set.range (SkeinAlgebra.ofBraid t x :
      Braid.BraidGroup k → SkeinAlgebra K t x k)) = ⊤ :=
  span_range_braidClass (skeinRel K t x k)

/-- For `t ≠ 0` the skein algebra is the Hecke algebra with quadratic relation
`T ^ 2 = (x / t) T + 1 / t ^ 2`, the generator `T i` being the class of `σ i`. -/
theorem exists_algEquiv_hecke (ht : t ≠ 0) :
    ∃ e : HeckeAlgebraB K (x * t⁻¹) (t⁻¹ * t⁻¹) k ≃ₐ[K] SkeinAlgebra K t x k,
      ∀ i : Fin (k - 1), e (HeckeAlgebraB.T (x * t⁻¹) (t⁻¹ * t⁻¹) i) =
        SkeinAlgebra.ofBraid t x (σ i) := by
  refine ⟨heckeEquivSkein t x (skeinRel K t x k) (skeinRel_generator t x) (skeinRel_only t x) ht 1
    one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) (by field_simp) (by field_simp), fun i => ?_⟩
  exact (heckeEquivSkein_T t x (skeinRel K t x k) (skeinRel_generator t x) (skeinRel_only t x)
    ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) _ _ i).trans (one_smul _ _)

/-- For `t ≠ 0` and `x = s - 1 / s` the skein algebra is the Hecke algebra with parameter
`q = s ^ 2`, whose generators satisfy `g ^ 2 = (q - 1) g + q`; the generator `g_i` is
`t s` times the class of `σ i`. -/
theorem exists_algEquiv_hecke_q (ht : t ≠ 0) (s : K) (hs : s ≠ 0) (hx : x = s - s⁻¹) :
    ∃ e : HeckeAlgebraB K (s * s - 1) (s * s) k ≃ₐ[K] SkeinAlgebra K t x k,
      ∀ i : Fin (k - 1), e (HeckeAlgebraB.T (s * s - 1) (s * s) i) =
        (t * s) • SkeinAlgebra.ofBraid t x (σ i) := by
  refine ⟨heckeEquivSkein t x (skeinRel K t x k) (skeinRel_generator t x) (skeinRel_only t x) ht
    (t * s) (mul_ne_zero ht hs) (s * s - 1) (s * s) ?_ (by ring), fun i => ?_⟩
  · rw [hx]
    field_simp
  · exact heckeEquivSkein_T t x (skeinRel K t x k) (skeinRel_generator t x) (skeinRel_only t x)
      ht (t * s) (mul_ne_zero ht hs) (s * s - 1) (s * s) _ _ i

/-- For `t ≠ 0` the parameter `t` can be dropped without changing the algebra: dividing the
generators by `t` identifies the skein algebra with the one for `t = 1` and the same `x`, whose
relation is `σ - σ⁻¹ = x`. -/
theorem exists_algEquiv_t_eq_one (ht : t ≠ 0) :
    ∃ e : SkeinAlgebra K t x k ≃ₐ[K] SkeinAlgebra K 1 x k,
      ∀ i : Fin (k - 1), e (SkeinAlgebra.ofBraid t x (σ i)) =
        t⁻¹ • SkeinAlgebra.ofBraid 1 x (σ i) := by
  let e₁ : HeckeAlgebraB K x 1 k ≃ₐ[K] SkeinAlgebra K t x k :=
    heckeEquivSkein t x (skeinRel K t x k) (skeinRel_generator t x) (skeinRel_only t x) ht
      t ht x 1 (mul_comm x t) (one_mul _)
  let e₂ : HeckeAlgebraB K x 1 k ≃ₐ[K] SkeinAlgebra K 1 x k :=
    heckeEquivSkein 1 x (skeinRel K 1 x k) (skeinRel_generator 1 x) (skeinRel_only 1 x)
      one_ne_zero 1 one_ne_zero x 1 (mul_comm x 1) (one_mul _)
  have h₁ : ∀ i : Fin (k - 1), e₁ (HeckeAlgebraB.T x 1 i) = t • SkeinAlgebra.ofBraid t x (σ i) :=
    fun i => heckeEquivSkein_T t x (skeinRel K t x k) (skeinRel_generator t x)
      (skeinRel_only t x) ht t ht x 1 _ _ i
  have h₂ : ∀ i : Fin (k - 1),
      e₂ (HeckeAlgebraB.T x 1 i) = (1 : K) • SkeinAlgebra.ofBraid 1 x (σ i) :=
    fun i => heckeEquivSkein_T 1 x (skeinRel K 1 x k) (skeinRel_generator 1 x)
      (skeinRel_only 1 x) one_ne_zero 1 one_ne_zero x 1 _ _ i
  refine ⟨e₁.symm.trans e₂, fun i => ?_⟩
  have h₃ : e₁.symm (SkeinAlgebra.ofBraid t x (σ i)) = t⁻¹ • HeckeAlgebraB.T x 1 i := by
    rw [AlgEquiv.symm_apply_eq, map_smul, h₁, smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [AlgEquiv.trans_apply, h₃, map_smul, h₂, one_smul]

/-- The relation as the first source writes it: for `t = y⁻¹` it reads
`y⁻¹ σ - y σ⁻¹ = z`. -/
theorem skein_inv_parameter (y z : K) (i : Fin (k - 1)) :
    y⁻¹ • SkeinAlgebra.ofBraid y⁻¹ z (σ i) - y • SkeinAlgebra.ofBraid y⁻¹ z (σ i)⁻¹ =
      z • (1 : SkeinAlgebra K y⁻¹ z k) := by
  have h := skein y⁻¹ z i
  rwa [inv_inv] at h

/-- The relation as the second source writes it: for `t = r` and `x = s - s⁻¹`, where `r` and
`s` stand for the roots `q ^ (1 / 2N)` and `q ^ (1 / 2)`, it reads
`r σ - r⁻¹ σ⁻¹ = s - s⁻¹`. -/
theorem skein_sub_inv_parameter (r s : K) (i : Fin (k - 1)) :
    r • SkeinAlgebra.ofBraid r (s - s⁻¹) (σ i) -
        r⁻¹ • SkeinAlgebra.ofBraid r (s - s⁻¹) (σ i)⁻¹ =
      (s - s⁻¹) • (1 : SkeinAlgebra K r (s - s⁻¹) k) :=
  skein r (s - s⁻¹) i

/-- For `t ≠ 0` and `x = s - 1 / s` the element `g = t s σ_i` satisfies the quadratic relation
`g ^ 2 = (q - 1) g + q` of the Hecke algebra with `q = s ^ 2`. -/
theorem hecke_generator_sq (ht : t ≠ 0) (s : K) (hs : s ≠ 0) (hx : x = s - s⁻¹)
    (i : Fin (k - 1)) :
    (t * s) • SkeinAlgebra.ofBraid t x (σ i) * (t * s) • SkeinAlgebra.ofBraid t x (σ i) =
      (s * s - 1) • (t * s) • SkeinAlgebra.ofBraid t x (σ i) +
        algebraMap K (SkeinAlgebra K t x k) (s * s) := by
  rw [smul_mul_smul_comm, generator_sq t x ht i, Algebra.algebraMap_eq_smul_one, hx]
  match_scalars <;> field_simp

/-- For `t ≠ 0`, `x = s - 1 / s` and `q = s ^ 2 ≠ -1` the elements
`e_i = (q - t s σ_i) / (1 + q)` are idempotents. -/
theorem idempotent_mul_self (ht : t ≠ 0) (s : K) (hs : s ≠ 0) (hx : x = s - s⁻¹)
    (hq : 1 + s * s ≠ 0) (i : Fin (k - 1)) :
    (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ i)) *
        (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ i)) =
      (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
        (t * s) • SkeinAlgebra.ofBraid t x (σ i)) :=
  HeckeAlgebraB.Quadratic.idemOf_mul_self hq (hecke_generator_sq t x ht s hs hx i)

/-- The idempotents `e_i = (q - t s σ_i) / (1 + q)` of distant strands commute. -/
theorem idempotent_comm (s : K) (i j : Fin (k - 1)) (hij : i.val + 2 ≤ j.val) :
    (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ i)) *
        (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ j)) =
      (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ j)) *
        (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ i)) :=
  HeckeAlgebraB.Quadratic.idemOf_comm (by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul, σ_comm hij])

/-- The idempotents `e_i = (q - t s σ_i) / (1 + q)` of neighbouring strands satisfy
`e_i e_j e_i - q / (1 + q) ^ 2 e_i = e_j e_i e_j - q / (1 + q) ^ 2 e_j`. -/
theorem idempotent_braid (ht : t ≠ 0) (s : K) (hs : s ≠ 0) (hx : x = s - s⁻¹)
    (hq : 1 + s * s ≠ 0) (i j : Fin (k - 1)) (hij : i.val + 1 = j.val) :
    (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ i)) *
        (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ j)) *
        (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ i)) -
        (s * s / (1 + s * s) ^ 2) • (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ i)) =
      (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ j)) *
        (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ i)) *
        (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ j)) -
        (s * s / (1 + s * s) ^ 2) • (1 + s * s)⁻¹ • ((s * s) • (1 : SkeinAlgebra K t x k) -
          (t * s) • SkeinAlgebra.ofBraid t x (σ j)) :=
  HeckeAlgebraB.Quadratic.idemOf_braid hq (hecke_generator_sq t x ht s hs hx i)
    (hecke_generator_sq t x ht s hs hx j) (by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        ← map_mul, ← map_mul, ← map_mul, ← map_mul, σ_braid hij])

/-- For `t ≠ 0` the skein algebra on `k` strands has dimension `k !`. -/
theorem finrank_eq_factorial (ht : t ≠ 0) :
    Module.finrank K (SkeinAlgebra K t x k) = k.factorial :=
  finrank_ringQuot_skein t x (skeinRel K t x k) (skeinRel_generator t x) (skeinRel_only t x) ht

/-- A nonzero scalar `r` with `t r - 1 / (t r) = x` gives a one-dimensional representation
of the skein algebra in which every generator acts by `r`. -/
theorem exists_character (r : K) (hr0 : r ≠ 0) (hr : t * r - t⁻¹ * r⁻¹ = x) :
    ∃ χ : SkeinAlgebra K t x k →ₐ[K] K, ∀ i : Fin (k - 1),
      χ (SkeinAlgebra.ofBraid t x (σ i)) = r := by
  let f : Braid.BraidGroup k →* K := (Units.coeHom K).comp
    (Braid.BraidGroup.lift (fun _ => Units.mk0 r hr0) (fun _ _ _ => mul_comm _ _)
      (fun _ _ _ => rfl))
  have hf : ∀ i : Fin (k - 1), t • f (σ i) - t⁻¹ • f (σ i)⁻¹ = x • (1 : K) := by
    intro i
    simp only [f, MonoidHom.comp_apply, map_inv, Braid.BraidGroup.lift_σ, Units.coeHom_apply,
      Units.val_mk0, smul_eq_mul, mul_one]
    exact hr
  refine ⟨skeinLift t x (skeinRel K t x k) (skeinRel_only t x) f hf, fun i => ?_⟩
  have h := skeinLift_braidClass t x (skeinRel K t x k) (skeinRel_only t x) f hf (σ i)
  simp only [f, MonoidHom.comp_apply, Braid.BraidGroup.lift_σ, Units.coeHom_apply,
    Units.val_mk0] at h
  exact h

/-- In a one-dimensional representation a generator acts by a nonzero scalar `r` with
`t r - 1 / (t r) = x`. -/
theorem character_value (χ : SkeinAlgebra K t x k →ₐ[K] K) (i : Fin (k - 1)) :
    t * χ (SkeinAlgebra.ofBraid t x (σ i)) - t⁻¹ * (χ (SkeinAlgebra.ofBraid t x (σ i)))⁻¹ =
      x := by
  have h := skein_of_algHom t x χ i
  have hinv : χ (SkeinAlgebra.ofBraid t x (σ i)⁻¹) = (χ (SkeinAlgebra.ofBraid t x (σ i)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rw [hinv] at h
  simpa using h

/-- On at most one strand the skein algebra is the ground field, for all `t` and `x`. -/
theorem bijective_algebraMap_of_le_one (hk : k ≤ 1) :
    Function.Bijective (algebraMap K (SkeinAlgebra K t x k)) := by
  have hsub : Subsingleton (Braid.BraidGroup k) := subsingleton_of_le_one hk
  let f : Braid.BraidGroup k →* K := 1
  have hf : ∀ i : Fin (k - 1), t • f (σ i) - t⁻¹ • f (σ i)⁻¹ = x • (1 : K) :=
    fun i => absurd i.isLt (by omega)
  let χ : SkeinAlgebra K t x k →ₐ[K] K := skeinLift t x (skeinRel K t x k) (skeinRel_only t x) f hf
  constructor
  · intro a b hab
    have := congrArg χ hab
    simpa using this
  · intro y
    have hy : y ∈ Submodule.span K (Set.range (SkeinAlgebra.ofBraid t x :
        Braid.BraidGroup k → SkeinAlgebra K t x k)) := by
      rw [span_braids]
      exact Submodule.mem_top
    have hrange : Set.range (SkeinAlgebra.ofBraid t x :
        Braid.BraidGroup k → SkeinAlgebra K t x k) = {1} := by
      ext z
      constructor
      · rintro ⟨β, rfl⟩
        rw [Subsingleton.elim β 1, map_one]
        rfl
      · rintro rfl
        exact ⟨1, map_one _⟩
    rw [hrange, Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]⟩

/-- For `t = 0` the inverse `t⁻¹` is `0` and the relation reads `0 = x`: with `x ≠ 0` and at
least two strands the skein algebra is the zero ring. -/
theorem subsingleton_of_t_eq_zero (hx : x ≠ 0) (hk : 2 ≤ k) :
    Subsingleton (SkeinAlgebra K 0 x k) := by
  have h := skein (0 : K) x (⟨0, by omega⟩ : Fin (k - 1))
  rw [zero_smul, inv_zero, zero_smul, sub_zero] at h
  have h1 : (1 : SkeinAlgebra K 0 x k) = 0 := by
    have := congrArg (fun y => x⁻¹ • y) h
    simpa [smul_smul, inv_mul_cancel₀ hx] using this.symm
  exact subsingleton_of_zero_eq_one h1.symm

/-- For `t = 1` and `x = 0` the generators are involutions, as in the group algebra of the
symmetric group. -/
theorem generator_sq_of_x_eq_zero (i : Fin (k - 1)) :
    SkeinAlgebra.ofBraid (1 : K) 0 (σ i) * SkeinAlgebra.ofBraid (1 : K) 0 (σ i) = 1 := by
  rw [generator_sq (1 : K) 0 one_ne_zero i]
  simp

end General

section CoefficientRing

variable {R : Type*} [CommRing R] (t : Rˣ) (x : R) {k : ℕ}

/-- Over a commutative ring with `t` a unit, the classes of each Artin generator and its inverse
satisfy the skein relation with the inverse of the unit. -/
theorem skein_of_unit (i : Fin (k - 1)) :
    (t : R) • SkeinAlgebra.ofBraid (t : R) x (σ i) -
        ((t⁻¹ : Rˣ) : R) • SkeinAlgebra.ofBraid (t : R) x (σ i)⁻¹ =
      x • (1 : SkeinAlgebra R (t : R) x k) := by
  have hr : skeinRel R (t : R) x k
      ((t : R) • MonoidAlgebra.of R (Braid.BraidGroup k) (σ i) -
        ((t⁻¹ : Rˣ) : R) • MonoidAlgebra.of R (Braid.BraidGroup k) (σ i)⁻¹)
      (x • MonoidAlgebra.of R (Braid.BraidGroup k) 1) :=
    ⟨i, by rw [Ring.inverse_unit], rfl⟩
  have h := RingQuot.mkAlgHom_rel R hr
  rw [map_sub, map_smul, map_smul, map_smul, map_one, map_one] at h
  exact h

/-- Over a commutative ring with `t` a unit, a generator satisfies the quadratic relation
`σ ^ 2 = (x / t) σ + 1 / t ^ 2`. -/
theorem generator_sq_of_unit (i : Fin (k - 1)) :
    SkeinAlgebra.ofBraid (t : R) x (σ i) * SkeinAlgebra.ofBraid (t : R) x (σ i) =
      (x * ((t⁻¹ : Rˣ) : R)) • SkeinAlgebra.ofBraid (t : R) x (σ i) +
        (((t⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R)) • (1 : SkeinAlgebra R (t : R) x k) := by
  have h := congrArg
    (fun y => ((t⁻¹ : Rˣ) : R) • (y * SkeinAlgebra.ofBraid (t : R) x (σ i))) (skein_of_unit t x i)
  simp only [sub_mul, smul_mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, smul_sub,
    smul_smul, Units.inv_mul, one_smul] at h
  rw [map_mul, sub_eq_iff_eq_add] at h
  rw [h, mul_comm ((t⁻¹ : Rˣ) : R) x]

/-- Two algebra maps out of the skein algebra over a commutative ring that agree on the generators
are equal. -/
theorem algHom_ext_of_unit {A : Type*} [Semiring A] [Algebra R A]
    {F G : SkeinAlgebra R (t : R) x k →ₐ[R] A}
    (h : ∀ i : Fin (k - 1), F (SkeinAlgebra.ofBraid (t : R) x (σ i)) =
      G (SkeinAlgebra.ofBraid (t : R) x (σ i))) : F = G := by
  apply RingQuot.ringQuot_ext'
  apply (MonoidAlgebra.lift R A (Braid.BraidGroup k)).symm.injective
  exact monoidHom_ext h

/-- The universal property over a commutative ring with `t` a unit. -/
theorem existsUnique_lift_of_unit {A : Type*} [Ring A] [Algebra R A]
    (f : Braid.BraidGroup k →* A)
    (hf : ∀ i : Fin (k - 1),
      (t : R) • f (σ i) - ((t⁻¹ : Rˣ) : R) • f (σ i)⁻¹ = x • (1 : A)) :
    ∃! F : SkeinAlgebra R (t : R) x k →ₐ[R] A,
      ∀ β, F (SkeinAlgebra.ofBraid (t : R) x β) = f β := by
  have hlift : ∀ u v, skeinRel R (t : R) x k u v →
      MonoidAlgebra.lift R A (Braid.BraidGroup k) f u =
        MonoidAlgebra.lift R A (Braid.BraidGroup k) f v := by
    rintro u v ⟨i, rfl, rfl⟩
    rw [Ring.inverse_unit, map_sub, map_smul, map_smul, map_smul, MonoidAlgebra.lift_of,
      MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, map_one]
    exact hf i
  let F : SkeinAlgebra R (t : R) x k →ₐ[R] A :=
    RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R A (Braid.BraidGroup k) f, hlift⟩
  have hF : ∀ β, F (SkeinAlgebra.ofBraid (t : R) x β) = f β := fun β =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (MonoidAlgebra.lift_of f β)
  exact ⟨F, hF, fun G hG => algHom_ext_of_unit t x fun i => (hG _).trans (hF _).symm⟩

/-- Over a commutative ring with `t` a unit, the skein algebra is the Hecke algebra with quadratic
relation `T ^ 2 = (x / t) T + 1 / t ^ 2`, the generator `T i` being the class of `σ i`. -/
theorem exists_algEquiv_hecke_of_unit :
    ∃ e : HeckeAlgebraB R (x * ((t⁻¹ : Rˣ) : R)) (((t⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R)) k ≃ₐ[R]
        SkeinAlgebra R (t : R) x k,
      ∀ i : Fin (k - 1),
        e (HeckeAlgebraB.T (x * ((t⁻¹ : Rˣ) : R)) (((t⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R)) i) =
          SkeinAlgebra.ofBraid (t : R) x (σ i) := by
  set u : R := ((t⁻¹ : Rˣ) : R) with hu
  let : Invertible (u * u) :=
    ⟨(t : R) * t, by rw [mul_mul_mul_comm, hu, Units.mul_inv, one_mul],
      by rw [mul_mul_mul_comm, hu, Units.inv_mul, one_mul]⟩
  have hσ : ∀ i : Fin (k - 1),
      HeckeAlgebraB.braidHom (x * u) (u * u) k (σ i) = HeckeAlgebraB.T (x * u) (u * u) i :=
    fun i => by
      simp only [HeckeAlgebraB.braidHom, HeckeAlgebraB.braidUnitHom, MonoidHom.comp_apply,
        Braid.BraidGroup.lift_σ]
      rfl
  have hσ' : ∀ i : Fin (k - 1), HeckeAlgebraB.braidHom (x * u) (u * u) k (σ i)⁻¹ =
      ((t : R) * t) • (HeckeAlgebraB.T (x * u) (u * u) i -
        (x * u) • (1 : HeckeAlgebraB R (x * u) (u * u) k)) := fun i => by
    simp only [HeckeAlgebraB.braidHom, HeckeAlgebraB.braidUnitHom, MonoidHom.comp_apply, map_inv,
      Braid.BraidGroup.lift_σ]
    rfl
  obtain ⟨F, hF, -⟩ := existsUnique_lift_of_unit t x (HeckeAlgebraB.braidHom (x * u) (u * u) k)
    (fun i => by
      rw [hσ, hσ']
      rw [smul_smul, ← hu]
      have e : u * ((t : R) * t) = t := by rw [← mul_assoc, hu, Units.inv_mul, one_mul]
      have e' : (t : R) * (x * u) = x := by
        rw [mul_left_comm, hu, Units.mul_inv, mul_one]
      rw [e, smul_sub, smul_smul, e', sub_sub_cancel])
  let G : HeckeAlgebraB R (x * u) (u * u) k →ₐ[R] SkeinAlgebra R (t : R) x k :=
    HeckeAlgebraB.lift (x * u) (u * u) (fun i => SkeinAlgebra.ofBraid (t : R) x (σ i))
      (fun i => by rw [generator_sq_of_unit t x i, Algebra.algebraMap_eq_smul_one, ← hu])
      (fun i j h => by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, σ_braid h.symm])
      (fun i j h => by rw [← map_mul, ← map_mul, σ_comm h])
  have hG : ∀ i, G (HeckeAlgebraB.T (x * u) (u * u) i) = SkeinAlgebra.ofBraid (t : R) x (σ i) :=
    fun i => HeckeAlgebraB.lift_T _ _ _ _ _ _ i
  refine ⟨AlgEquiv.ofAlgHom G F (algHom_ext_of_unit t x fun i => ?_)
    (HeckeAlgebraB.algHom_ext _ _ fun i => ?_), hG⟩
  · rw [AlgHom.comp_apply, hF, hσ, hG, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hG, hF, hσ, AlgHom.id_apply]

/-- Over a commutative ring with `t` a unit the skein algebra is a free module. -/
theorem free_of_unit : Module.Free R (SkeinAlgebra R (t : R) x k) := by
  obtain ⟨e, -⟩ := exists_algEquiv_hecke_of_unit t x (k := k)
  have := HeckeAlgebraB.free R (x * ((t⁻¹ : Rˣ) : R))
    (((t⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R)) k
  exact Module.Free.of_equiv e.toLinearEquiv

/-- Over a nontrivial commutative ring with `t` a unit the skein algebra has rank `k !`. -/
theorem finrank_of_unit [Nontrivial R] :
    Module.finrank R (SkeinAlgebra R (t : R) x k) = k.factorial := by
  obtain ⟨e, -⟩ := exists_algEquiv_hecke_of_unit t x (k := k)
  rw [← e.toLinearEquiv.finrank_eq, HeckeAlgebraB.finrank_eq_factorial]

/-- With `t = y⁻¹` and `x = z` the skein algebra is the algebra presented in the first source's
parameters by `y⁻¹ σ - y σ⁻¹ = z`, generator to generator, over any commutative ring. -/
theorem exists_algEquiv_source_presentation (y : Rˣ) (z : R) :
    ∃ e : HeckeAlgebra R y z k ≃ₐ[R] SkeinAlgebra R ((y⁻¹ : Rˣ) : R) z k,
      ∀ i : Fin (k - 1), e (HeckeAlgebra.T i) =
        SkeinAlgebra.ofBraid ((y⁻¹ : Rˣ) : R) z (σ i) := by
  let f : Braid.BraidGroup k →* HeckeAlgebra R y z k :=
    (HeckeAlgebra.ofBraid : BraidGroup k →* HeckeAlgebra R y z k).comp
      (BraidGroup.artinEquiv k).symm.toMonoidHom
  have hf : ∀ i, f (σ i) = HeckeAlgebra.T i := fun i => by
    simp [f, BraidGroup.artinEquiv_symm_σ]
  obtain ⟨F, hF, -⟩ := existsUnique_lift_of_unit y⁻¹ z f (fun i => by
    have h := RingQuot.mkAlgHom_rel R (HeckeAlgebra.Rel.quadratic (Λ := R) (x := y) (z := z)
      (n := k) i)
    rw [map_sub, map_smul, map_smul, AlgHom.commutes] at h
    have hf' : f (σ i)⁻¹ = HeckeAlgebra.ofBraid (BraidGroup.sigma i)⁻¹ := by
      simp [f, BraidGroup.artinEquiv_symm_σ]
    rw [inv_inv, hf, hf', ← Algebra.algebraMap_eq_smul_one]
    exact h)
  let g : BraidGroup k →* SkeinAlgebra R ((y⁻¹ : Rˣ) : R) z k :=
    (SkeinAlgebra.ofBraid ((y⁻¹ : Rˣ) : R) z).comp (BraidGroup.artinEquiv k).toMonoidHom
  have hrel : ∀ u v, HeckeAlgebra.Rel R y z k u v →
      MonoidAlgebra.lift R (SkeinAlgebra R ((y⁻¹ : Rˣ) : R) z k) (BraidGroup k) g u =
        MonoidAlgebra.lift R (SkeinAlgebra R ((y⁻¹ : Rˣ) : R) z k) (BraidGroup k) g v := by
    rintro _ _ ⟨i⟩
    have h := skein_of_unit y⁻¹ z (k := k) i
    rw [inv_inv] at h
    rw [map_sub, map_smul, map_smul, AlgHom.commutes, MonoidAlgebra.lift_of,
      MonoidAlgebra.lift_of, Algebra.algebraMap_eq_smul_one]
    simpa [g, BraidGroup.artinEquiv_sigma] using h
  let G : HeckeAlgebra R y z k →ₐ[R] SkeinAlgebra R ((y⁻¹ : Rˣ) : R) z k :=
    RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ (BraidGroup k) g, hrel⟩
  have hG : ∀ β, G (HeckeAlgebra.ofBraid β) = g β := fun β =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (MonoidAlgebra.lift_of g β)
  refine ⟨AlgEquiv.ofAlgHom G F (algHom_ext_of_unit _ z fun i => ?_) ?_,
    fun i => (hG _).trans (by simp [g, BraidGroup.artinEquiv_sigma])⟩
  · rw [AlgHom.comp_apply, hF, hf, AlgHom.id_apply]
    exact (hG _).trans (by simp [g, BraidGroup.artinEquiv_sigma])
  · refine RingQuot.ringQuot_ext' R _ _ ?_
    refine (MonoidAlgebra.lift R (HeckeAlgebra R y z k) (BraidGroup k)).symm.injective ?_
    refine MonoidHom.ext fun β => ?_
    show F (G (HeckeAlgebra.ofBraid β)) = HeckeAlgebra.ofBraid β
    rw [hG]
    simp [g, f, hF]

/-- A change of the coefficient ring along `φ` carries the skein algebra with parameters `t`, `x`
to the one with parameters `φ t`, `φ x`, braid to braid: this is specialisation of parameters. -/
theorem exists_ringHom_specialise {S : Type*} [CommRing S] (φ : R →+* S) :
    ∃ F : SkeinAlgebra R (t : R) x k →+* SkeinAlgebra S (φ (t : R)) (φ x) k,
      (∀ β, F (SkeinAlgebra.ofBraid (t : R) x β) = SkeinAlgebra.ofBraid (φ (t : R)) (φ x) β) ∧
        ∀ r : R, F (algebraMap R _ r) = algebraMap S _ (φ r) := by
  let alg : Algebra R (SkeinAlgebra S (φ (t : R)) (φ x) k) :=
    RingHom.toAlgebra' ((algebraMap S (SkeinAlgebra S (φ (t : R)) (φ x) k)).comp φ)
      fun c y => Algebra.commutes (φ c) y
  have hsmul : ∀ (c : R) (y : SkeinAlgebra S (φ (t : R)) (φ x) k), c • y = φ c • y :=
    fun c y => ((Algebra.smul_def (φ c) y).trans (@Algebra.smul_def R _ _ _ alg c y).symm).symm
  obtain ⟨F, hF, -⟩ := existsUnique_lift_of_unit (A := SkeinAlgebra S (φ (t : R)) (φ x) k) t x
    (SkeinAlgebra.ofBraid (φ (t : R)) (φ x)) (fun i => by
      rw [hsmul, hsmul, hsmul]
      have h := skein_of_unit (Units.map (φ : R →* S) t) (φ x) (k := k) i
      rw [← map_inv] at h
      exact h)
  exact ⟨F.toRingHom, hF, fun r => F.commutes r⟩

end CoefficientRing

section Laurent

/-- The coefficient ring of the first source: integer Laurent polynomials in three variables,
with exponents listed in the order of the variables. -/
abbrev LaurentCoefficients : Type := AddMonoidAlgebra ℤ (ℤ × ℤ × ℤ)

/-- A monomial of the coefficient ring, as a unit. -/
noncomputable def monomialUnit (g : ℤ × ℤ × ℤ) : LaurentCoefficientsˣ :=
  (AddMonoidAlgebra.of ℤ (ℤ × ℤ × ℤ)).toHomUnits (Multiplicative.ofAdd g)

/-- The skein algebra over the ring of Laurent polynomials in `x`, `v`, `z`, with `t = x⁻¹`,
has the relation `x⁻¹ σ - x σ⁻¹ = z` and is free of rank `n !` over that ring. -/
theorem laurent_skein_free_rank (n : ℕ) :
    (∀ i : Fin (n - 1),
      ((monomialUnit (1, 0, 0))⁻¹ : LaurentCoefficientsˣ).val •
            SkeinAlgebra.ofBraid ((monomialUnit (1, 0, 0))⁻¹ : LaurentCoefficientsˣ).val
              (monomialUnit (0, 0, 1)).val (σ i) -
          (monomialUnit (1, 0, 0)).val •
            SkeinAlgebra.ofBraid ((monomialUnit (1, 0, 0))⁻¹ : LaurentCoefficientsˣ).val
              (monomialUnit (0, 0, 1)).val (σ i)⁻¹ =
        (monomialUnit (0, 0, 1)).val •
          (1 : SkeinAlgebra LaurentCoefficients
            ((monomialUnit (1, 0, 0))⁻¹ : LaurentCoefficientsˣ).val
            (monomialUnit (0, 0, 1)).val n)) ∧
      Module.Free LaurentCoefficients (SkeinAlgebra LaurentCoefficients
        ((monomialUnit (1, 0, 0))⁻¹ : LaurentCoefficientsˣ).val
        (monomialUnit (0, 0, 1)).val n) ∧
      Module.finrank LaurentCoefficients (SkeinAlgebra LaurentCoefficients
        ((monomialUnit (1, 0, 0))⁻¹ : LaurentCoefficientsˣ).val
        (monomialUnit (0, 0, 1)).val n) = n.factorial := by
  refine ⟨fun i => ?_, free_of_unit _ _, finrank_of_unit _ _⟩
  have h := skein_of_unit (monomialUnit (1, 0, 0))⁻¹ (monomialUnit (0, 0, 1)).val (k := n) i
  rwa [inv_inv] at h

/-- The coefficient ring of Laurent polynomials is not a field, so this case is no instance of
a field with numerical parameters. -/
theorem laurent_not_isField : ¬ IsField LaurentCoefficients := by
  intro h
  let ε : LaurentCoefficients →ₐ[ℤ] ℤ := AddMonoidAlgebra.lift ℤ ℤ (ℤ × ℤ × ℤ) 1
  have h2 : ε 2 = 2 := map_ofNat ε 2
  have h0 : (2 : LaurentCoefficients) ≠ 0 := fun h' => by
    rw [h', map_zero] at h2
    omega
  obtain ⟨y, hy⟩ := h.mul_inv_cancel h0
  have h1 := congrArg ε hy
  rw [map_mul, map_one, h2] at h1
  omega

end Laurent

section Tangles

variable {R : Type*} [CommRing R] (y v z : Rˣ)

/-- The theorem of Morton and Traczyk, over a commutative ring with invertible parameters: with
`t = y⁻¹` and `x = z` the skein algebra is the skein algebra of oriented tangles on `n` strands, in
which closed curves may occur, and a braid goes to its class as a tangle. -/
theorem exists_algEquiv_tangles (n : ℕ) :
    ∃ e : SkeinAlgebra R ((y⁻¹ : Rˣ) : R) (z : R) n ≃ₐ[R]
        MixedLemmas.Homfly.TangleAlgebra R y v (z : R) n,
      ∀ β, e (SkeinAlgebra.ofBraid ((y⁻¹ : Rˣ) : R) (z : R) β) =
        MixedLemmas.Homfly.TangleAlgebra.ofBraid y v (z : R) β := by
  obtain ⟨F, hF, -⟩ := existsUnique_lift_of_unit y⁻¹ (z : R)
    (MixedLemmas.Homfly.TangleAlgebra.ofBraid y v (z : R) (n := n))
    (fun i => by rw [inv_inv]; exact ComparisonTheorems.TangleSkein.ofBraid_crossing y v (z : R) i)
  have hs : Function.Surjective F := by
    refine (LinearMap.range_eq_top (f := F.toLinearMap)).1 (top_unique ?_)
    rw [← ComparisonTheorems.TangleSkein.span_ofBraid (x := y) (v := v) z.isUnit n, Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    exact ⟨_, hF β⟩
  suffices hi : Function.Injective F from ⟨.ofBijective F ⟨hi, hs⟩, hF⟩
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (SkeinAlgebra R ((y⁻¹ : Rˣ) : R) (z : R) n)
    exact Function.injective_of_subsingleton _
  obtain ⟨e₁, -⟩ := exists_algEquiv_hecke_of_unit y⁻¹ (z : R) (k := n)
  let e₂ := ComparisonTheorems.TangleSkein.heckeEquiv y v z.isUnit n
  have := HeckeAlgebraB.free R
  have := HeckeAlgebraB.finite R
  let e₃ := e₂.symm.toLinearEquiv.trans ((LinearEquiv.ofFinrankEq _ _ (by
    rw [HeckeAlgebraB.finrank_eq_factorial, HeckeAlgebraB.finrank_eq_factorial])).trans
      e₁.toLinearEquiv)
  have := Module.Finite.equiv e₁.toLinearEquiv
  exact Function.Injective.of_comp (f := e₃)
    (OrzechProperty.injective_of_surjective_endomorphism (e₃.toLinearMap ∘ₗ F.toLinearMap)
      (e₃.surjective.comp hs))

/-- Over the ring of Laurent polynomials in `x`, `v`, `z` the algebra is the skein algebra of
oriented tangles on `n` strands: all three parameters are variables of the coefficient ring. -/
theorem laurent_exists_algEquiv_tangles (n : ℕ) :
    ∃ e : SkeinAlgebra LaurentCoefficients ((monomialUnit (1, 0, 0))⁻¹ : LaurentCoefficientsˣ).val
        (monomialUnit (0, 0, 1)).val n ≃ₐ[LaurentCoefficients]
        MixedLemmas.Homfly.TangleAlgebra LaurentCoefficients (monomialUnit (1, 0, 0))
          (monomialUnit (0, 1, 0)) (monomialUnit (0, 0, 1)).val n,
      ∀ β, e (SkeinAlgebra.ofBraid _ _ β) =
        MixedLemmas.Homfly.TangleAlgebra.ofBraid _ _ _ β :=
  exists_algEquiv_tangles _ _ _ n

end Tangles

section Rational

/-- Over the rationals with `t = 1` and `x = 3 / 2` a generator and its inverse have different
classes: the one-dimensional representation with `σ ↦ 2` tells them apart. -/
theorem generator_ne_inv :
    (SkeinAlgebra.ofBraid (1 : ℚ) (3 / 2) (σ (0 : Fin (2 - 1))) : SkeinAlgebra ℚ 1 (3 / 2) 2) ≠
      SkeinAlgebra.ofBraid (1 : ℚ) (3 / 2) (σ (0 : Fin (2 - 1)))⁻¹ := by
  intro h
  obtain ⟨χ, hχ⟩ := exists_character (k := 2) (1 : ℚ) (3 / 2) 2 (by norm_num) (by norm_num)
  have h1 := congrArg χ h
  have hmul : χ (SkeinAlgebra.ofBraid (1 : ℚ) (3 / 2) (σ (0 : Fin (2 - 1)))⁻¹) *
      χ (SkeinAlgebra.ofBraid (1 : ℚ) (3 / 2) (σ (0 : Fin (2 - 1)))) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rw [← h1, hχ 0] at hmul
  norm_num at hmul

/-- Over the rationals with `t = 1` and `x = 3 / 2` the class of a generator is not a scalar:
its two one-dimensional representations take the values `2` and `-1 / 2` on it. -/
theorem generator_ne_scalar (c : ℚ) :
    (SkeinAlgebra.ofBraid (1 : ℚ) (3 / 2) (σ (0 : Fin (2 - 1))) : SkeinAlgebra ℚ 1 (3 / 2) 2) ≠
      algebraMap ℚ (SkeinAlgebra ℚ 1 (3 / 2) 2) c := by
  intro h
  obtain ⟨χ, hχ⟩ := exists_character (k := 2) (1 : ℚ) (3 / 2) 2 (by norm_num) (by norm_num)
  obtain ⟨χ', hχ'⟩ := exists_character (k := 2) (1 : ℚ) (3 / 2) (-1 / 2) (by norm_num)
    (by norm_num)
  have h1 := congrArg χ h
  have h2 := congrArg χ' h
  rw [hχ 0, AlgHom.commutes] at h1
  rw [hχ' 0, AlgHom.commutes] at h2
  exact absurd (h1.trans h2.symm) (by norm_num)

/-- No one-dimensional representation over the rationals with `t = 1`, `x = 3 / 2` sends a
generator to `1`. -/
theorem not_exists_character_one :
    ¬ ∃ χ : SkeinAlgebra ℚ 1 (3 / 2) 2 →ₐ[ℚ] ℚ,
      χ (SkeinAlgebra.ofBraid (1 : ℚ) (3 / 2) (σ (0 : Fin (2 - 1)))) = 1 := by
  rintro ⟨χ, hχ⟩
  have h := character_value (1 : ℚ) (3 / 2) χ (0 : Fin (2 - 1))
  rw [hχ] at h
  norm_num at h

/-- On two strands, for `t ≠ 0`, the dimension is `2`; on three strands it is `6`. -/
theorem finrank_two_three :
    Module.finrank ℚ (SkeinAlgebra ℚ 1 (3 / 2) 2) = 2 ∧
      Module.finrank ℚ (SkeinAlgebra ℚ 1 (3 / 2) 3) = 6 :=
  ⟨finrank_eq_factorial (1 : ℚ) (3 / 2) one_ne_zero,
    finrank_eq_factorial (1 : ℚ) (3 / 2) one_ne_zero⟩

end Rational

end Homfly.SkeinAlgebraSanity
