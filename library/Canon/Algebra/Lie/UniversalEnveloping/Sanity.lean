import Canon.Algebra.Lie.UniversalEnveloping
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.SetTheory.Cardinal.Basic
import Canon.Aliases.AlgebraE
import Canon.Aliases.ExtraA

section UniversalEnvelopingTests

universe u v w x

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial UniversalEnvelopingAlgebra
open scoped TensorProduct

/-- The commutator Lie algebra `L(B)` of a commutative algebra `B` is abelian.

And, concerning `LieHom.IsUniversalEnveloping`: for every base ring `A` of `B` and every
universal enveloping algebra `ε : L(B) → U` over `A`, the map `ε` is injective (the identity
`L(B) → B` is a Lie homomorphism and factors through `ε`), the images commute
(`ε x * ε y - ε y * ε x = ε ⁅x, y⁆ = 0`), and `ε` does not send the unit of `B` to the unit of
`U` unless `B = 0` (the Lie homomorphism `0 : L(B) → A` factors through `ε` by a unital map):
`U(L(B))` is not `B`. Injectivity and the last clause need the universal property and fail for
the Lie homomorphisms `ε = 0`, resp. `ε = id`, when `B ≠ 0`. -/
theorem isLieAbelian_of_commRing (B : Type u) [CommRing B] :
    IsLieAbelian B ∧
      ∀ (A : Type u) [CommRing A] [Algebra A B] (U : Type u) [Ring U] [Algebra A U]
        (ε : B →ₗ⁅A⁆ U), ε.IsUniversalEnveloping →
          Function.Injective ε ∧ (∀ x y : B, ε x * ε y = ε y * ε x) ∧
            (ε 1 = 1 → Subsingleton B) := by
  refine ⟨⟨fun x y => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]⟩,
    fun A _ _ U _ _ ε h => ⟨fun a b hab => ?_, fun x y => ?_, fun h1 => ?_⟩⟩
  · obtain ⟨ψ, hψ, -⟩ := h B LieHom.id
    have hι : ∀ x, ψ (ε x) = x := fun x => LieHom.congr_fun hψ x
    exact (hι a).symm.trans ((congrArg ψ hab).trans (hι b))
  · have h2 := ε.map_lie x y
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, mul_comm x y,
      sub_self, map_zero] at h2
    exact sub_eq_zero.mp h2.symm
  · obtain ⟨ψ, hψ, -⟩ := h A 0
    have h2 := LieHom.congr_fun hψ 1
    change ψ (ε 1) = 0 at h2
    rw [h1, map_one] at h2
    exact subsingleton_of_zero_eq_one ((map_zero (algebraMap A B)).symm.trans
      ((congrArg (algebraMap A B) h2.symm).trans (map_one (algebraMap A B))))

/-- The commutator Lie algebra `L(B)` of a commutative algebra `B` is abelian; and `L(B)`
forgets the product of `B`: for `B ≠ 0` over `A`, the identity `L(B) → B` is a Lie homomorphism
that is not a universal enveloping algebra of `L(B)` (the Lie homomorphism `0 : L(B) → A` extends
to no unital algebra map `B → A`; the enveloping algebra of an abelian Lie algebra is its
symmetric algebra, not `B`). -/
theorem isLieAbelian_of_commRing_alt (B : Type u) [CommRing B] :
    IsLieAbelian B ∧
      ∀ (A : Type u) [CommRing A] [Algebra A B] [Nontrivial B],
        ¬ (LieHom.id : B →ₗ⁅A⁆ B).IsUniversalEnveloping := by
  refine ⟨⟨fun x y => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]⟩,
    fun A _ _ _ h => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := h A 0
  have h1 := LieHom.congr_fun hψ 1
  change ψ 1 = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero ((map_one (algebraMap A B)).symm.trans
    ((congrArg (algebraMap A B) h1).trans (map_zero (algebraMap A B))))

/-- In `gl₂(ℚ)` with the commutator bracket, `⁅E₁₂, E₂₁⁆ = E₁₁ - E₂₂` (bracket
`AB - BA`, not `BA - AB`).

And the value against `LieHom.IsUniversalEnveloping`: in every universal enveloping algebra
`ε : gl₂(ℚ) → U` the commutator of the images is `ε E₁₁ - ε E₂₂`, but the product is not the
matrix product: `ε E₁₂ * ε E₂₁ ≠ ε E₁₁`, although `E₁₂ E₂₁ = E₁₁` in `gl₂(ℚ)`. The trace
`gl₂(ℚ) → ℚ` is a Lie homomorphism, so it factors through `ε` by an algebra map `ψ`, and
`ψ (ε E₁₂) * ψ (ε E₂₁) = 0 * 0` while `ψ (ε E₁₁) = 1`. The inequality needs the universal
property and fails for the Lie homomorphisms `ε = 0` and `ε = id`. -/
theorem lie_single_gl2 :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ), Matrix.single 1 0 1⁆ =
        (Matrix.single 0 0 1 - Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∀ (U : Type) [Ring U] [Algebra ℚ U] (ε : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ U),
        ε.IsUniversalEnveloping →
          ε (Matrix.single 0 1 1) * ε (Matrix.single 1 0 1) -
              ε (Matrix.single 1 0 1) * ε (Matrix.single 0 1 1) =
              ε (Matrix.single 0 0 1) - ε (Matrix.single 1 1 1) ∧
            ε (Matrix.single 0 1 1) * ε (Matrix.single 1 0 1) ≠ ε (Matrix.single 0 0 1) := by
  have h0 : ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ), Matrix.single 1 0 1⁆ =
      (Matrix.single 0 0 1 - Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [LieRing.of_associative_ring_bracket, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one]
  have hτ : ∃ τ : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ ℚ, ∀ x, τ x = Matrix.trace x :=
    ⟨{ Matrix.traceLinearMap (Fin 2) ℚ ℚ with
        map_lie' := fun {x y} => by
          change Matrix.trace ⁅x, y⁆ = ⁅Matrix.trace x, Matrix.trace y⁆
          rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
            Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, mul_comm, sub_self] },
      fun _ => rfl⟩
  refine ⟨h0, fun U _ _ ε h => ⟨?_, fun hc => ?_⟩⟩
  · exact (LieRing.of_associative_ring_bracket _ _).symm.trans
      ((ε.map_lie _ _).symm.trans ((congrArg ε h0).trans (map_sub ε _ _)))
  · obtain ⟨τ, hτ⟩ := hτ
    obtain ⟨ψ, hψ, -⟩ := h ℚ τ
    have hι : ∀ x, ψ (ε x) = Matrix.trace x := fun x => (LieHom.congr_fun hψ x).trans (hτ x)
    have h2 := congrArg ψ hc
    rw [map_mul, hι, hι, hι] at h2
    simp at h2

/-- In `gl₂(ℚ)` with the commutator bracket, `⁅E₁₂, E₂₁⁆ = E₁₁ - E₂₂` (bracket
`AB - BA`, not `BA - AB`); and this bracket survives in every universal enveloping algebra
`ε : gl₂(ℚ) → U`: `ε E₁₂ * ε E₂₁ - ε E₂₁ * ε E₁₂ ≠ 0`, so no universal enveloping algebra of
`gl₂(ℚ)` is commutative (the identity of `gl₂(ℚ)` into the matrix algebra factors through `ε`,
and `E₁₁ - E₂₂ ≠ 0` there). -/
theorem lie_single_gl2_alt :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ), Matrix.single 1 0 1⁆ =
        (Matrix.single 0 0 1 - Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∀ (U : Type) [Ring U] [Algebra ℚ U] (ε : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ U),
        ε.IsUniversalEnveloping →
          ε (Matrix.single 0 1 1) * ε (Matrix.single 1 0 1) -
            ε (Matrix.single 1 0 1) * ε (Matrix.single 0 1 1) ≠ 0 := by
  refine ⟨by rw [LieRing.of_associative_ring_bracket, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, mul_one], fun U _ _ ε h hc => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := h (Matrix (Fin 2) (Fin 2) ℚ) LieHom.id
  have hι : ∀ x, ψ (ε x) = x := fun x => LieHom.congr_fun hψ x
  have h2 := congrArg ψ hc
  rw [map_sub, map_mul, map_mul, hι, hι, map_zero, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, mul_one] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp at h3

/-- Test Lie homomorphism: `ℚ → ℚ[X]`, `r ↦ r • X`, from the one-dimensional abelian Lie algebra. -/
noncomputable def ratToPolyX : ℚ →ₗ⁅ℚ⁆ ℚ[X] :=
  { LinearMap.toSpanSingleton ℚ ℚ[X] X with
    map_lie' := fun {x y} => by
      change LinearMap.toSpanSingleton ℚ ℚ[X] X ⁅x, y⁆ =
        ⁅LinearMap.toSpanSingleton ℚ ℚ[X] X x, LinearMap.toSpanSingleton ℚ ℚ[X] X y⁆
      rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, mul_comm x y,
        sub_self, map_zero, mul_comm (LinearMap.toSpanSingleton ℚ ℚ[X] X x), sub_self] }

/-- Test (`U` of an abelian Lie algebra is its symmetric algebra), one-dimensional instance:
`r ↦ r • X` exhibits `ℚ[X] = S(ℚ)` as a universal enveloping algebra of the abelian Lie
algebra `ℚ`. -/
theorem ratToPolyX_isUniversalEnveloping : ratToPolyX.IsUniversalEnveloping := by
  intro B _ _ φ
  refine ⟨aeval (φ 1), ?_, fun ψ hψ => ?_⟩
  · refine LieHom.ext fun r => ?_
    change aeval (φ 1) (r • (X : ℚ[X])) = φ r
    rw [map_smul, aeval_X, ← map_smul φ r (1 : ℚ), smul_eq_mul, mul_one]
  · refine Polynomial.algHom_ext ?_
    have := LieHom.congr_fun hψ 1
    simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom] at this
    rw [aeval_X, ← this]
    change ψ (X : ℚ[X]) = ψ ((1 : ℚ) • (X : ℚ[X]))
    rw [one_smul]

/-- Agreement with Mathlib, over the test object `ratToPolyX : L(ℚ) → ℚ[X]`: the
Lie ring `LieRing.ofAssociativeRing` and the Lie algebra `LieAlgebra.ofAssociativeAlgebra` on the
associative `ℚ`-algebra `ℚ`, the domain of `ratToPolyX`, are the sources' commutator Lie algebra
`L(ℚ)`: the bracket is `[h₁, h₂] = h₁ h₂ - h₂ h₁` (`LieRing.of_associative_ring_bracket`), and
the structure lives on the underlying `ℚ`-module of `ℚ`, i.e. its addition and its scalar action
are those of the algebra `ℚ`.

And `L(ℚ)` keeps the module and the commutator of `ℚ` and forgets its product (every
constant explicit): in the universal enveloping algebra `ratToPolyX`, `ε 2 * ε 3 = 6 X²`, and in
every universal enveloping algebra `ε : L(ℚ) → U`, `ε 2 + ε 3 = ε 5` (the addition of `ℚ`),
`ε 2 * ε 3 = ε 3 * ε 2` (the bracket `2 * 3 - 3 * 2 = 0` of `L(ℚ)`), and `ε 2 * ε 3 ≠ ε 6`
(not the product `2 * 3 = 6` of `ℚ`: the images are `6 X²` and `6 X` in `ℚ[X]`). The last
clause needs the universal property (`ratToPolyX` factors through `ε`) and fails for the Lie
homomorphisms `ε = 0` and `ε = id`.

See more: Hazewinkel, *Formal groups and applications*, §14.3, unnumbered, p. 81.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6,
unnumbered, p. 468.
Catalogue: ht-def-commutator-lie-algebra. -/
theorem commutator_lieAlgebra_agreement :
    (∀ h₁ h₂ : ℚ,
        (LieRing.ofAssociativeRing : LieRing ℚ).toBracket.bracket h₁ h₂ = h₁ * h₂ - h₂ * h₁) ∧
      (LieRing.ofAssociativeRing : LieRing ℚ).toAddCommGroup = Ring.toAddCommGroup ∧
      (LieAlgebra.ofAssociativeAlgebra : LieAlgebra ℚ ℚ).toModule = Algebra.toModule ∧
      ratToPolyX 2 * ratToPolyX 3 = C 6 * X ^ 2 ∧
      ∀ (U : Type) [Ring U] [Algebra ℚ U] (ε : ℚ →ₗ⁅ℚ⁆ U), ε.IsUniversalEnveloping →
        ε 2 + ε 3 = ε 5 ∧ ε 2 * ε 3 = ε 3 * ε 2 ∧ ε 2 * ε 3 ≠ ε 6 := by
  have hX : ∀ r : ℚ, ratToPolyX r = r • (X : ℚ[X]) := fun r => rfl
  have h23 : ratToPolyX 2 * ratToPolyX 3 = C 6 * X ^ 2 := by
    rw [hX, hX, smul_mul_smul_comm, ← pow_two, ← C_mul', show (2 : ℚ) * 3 = 6 by norm_num]
  refine ⟨LieRing.of_associative_ring_bracket, rfl, rfl, h23,
    fun U _ _ ε h => ⟨?_, ?_, fun hc => ?_⟩⟩
  · rw [← map_add]
    norm_num
  · have h2 := ε.map_lie 2 3
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      mul_comm (2 : ℚ) 3, sub_self, map_zero] at h2
    exact sub_eq_zero.mp h2.symm
  · obtain ⟨ψ, hψ, -⟩ := h ℚ[X] ratToPolyX
    have hι : ∀ r, ψ (ε r) = ratToPolyX r := fun r => LieHom.congr_fun hψ r
    have h2 := congrArg ψ hc
    rw [map_mul, hι, hι, hι, h23, hX] at h2
    have h3 := congrArg (Polynomial.eval 2) h2
    norm_num at h3

/-- Degenerate case: the zero Lie algebra has universal enveloping algebra the ground ring
(`U(0) = R`), with `ε = 0`. -/
theorem zero_punit_isUniversalEnveloping (R : Type u) [CommRing R] :
    (0 : PUnit.{v + 1} →ₗ⁅R⁆ R).IsUniversalEnveloping := by
  intro B _ _ φ
  refine ⟨Algebra.ofId R B, ?_, fun ψ _ => Subsingleton.elim _ _⟩
  ext x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Non-instance: `0 : 0 → ℚ[X]` is not a universal enveloping algebra of the zero Lie algebra;
every Lie homomorphism out of `0` extends, but not uniquely (`X ↦ 0` and `X ↦ 1`). -/
theorem not_zero_polynomial_isUniversalEnveloping :
    ¬ (0 : PUnit.{1} →ₗ⁅ℚ⁆ ℚ[X]).IsUniversalEnveloping := by
  intro h
  obtain ⟨ψ, -, huniq⟩ := h ℚ 0
  have h0 := huniq (aeval 0) (LieHom.ext fun _ => by
    simp only [LieHom.coe_comp, AlgHom.coe_toLieHom,
      coe_aeval_eq_eval, LieHom.coe_zero, Function.comp_apply, Pi.zero_apply, eval_zero])
  have h1 := huniq (aeval 1) (LieHom.ext fun _ => by
    simp only [LieHom.coe_comp, AlgHom.coe_toLieHom,
      coe_aeval_eq_eval, LieHom.coe_zero, Function.comp_apply, Pi.zero_apply, eval_zero])
  have := congrArg (fun f : ℚ[X] →ₐ[ℚ] ℚ => f X) (h0.trans h1.symm)
  simp only [aeval_X, zero_ne_one] at this

/-- Non-instance at the non-abelian Lie algebra `gl₂(ℚ)`: `x ↦ (ι x, 0)` into `Ug × ℚ`, with `Ug`
Mathlib's model, is not a universal enveloping algebra. Every Lie homomorphism extends through
the first factor, but not uniquely: for `φ = 0` into `ℚ`, the map `(u, r) ↦ e u` with `e` the
counit of `Ug` and the second projection `(u, r) ↦ r` both extend it, and they differ at
`(0, 1)`. The product carries the commutator bracket of its ring structure. -/
theorem not_prod_gl2_isUniversalEnveloping :
    ¬ (letI : LieRing (UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) × ℚ) :=
        LieRing.ofAssociativeRing
      ((AlgHom.prod (AlgHom.id ℚ (UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
        (lift ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ ℚ))).toLieHom.comp
          (ι ℚ)).IsUniversalEnveloping) := by
  intro h
  obtain ⟨ψ, -, huniq⟩ := h ℚ 0
  have h1 := huniq ((lift ℚ 0).comp (AlgHom.fst ℚ _ ℚ)) (LieHom.ext fun x => by simp)
  have h2 := huniq (AlgHom.snd ℚ _ ℚ) (LieHom.ext fun x => by simp)
  have := congrArg (fun f => f (0, 1)) (h1.trans h2.symm)
  simp at this

/-- Agreement: Mathlib's `Tg / I` model with `ι` is a universal enveloping algebra. -/
theorem ι_isUniversalEnveloping (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).IsUniversalEnveloping := by
  intro B _ _ φ
  refine ⟨lift R φ, ?_, fun ψ hψ => ?_⟩
  · exact (lift R).symm_apply_apply φ
  · exact (lift_unique R φ ψ).mp (congrArg DFunLike.coe hψ)

/-- Test object: a field in `Type 1` with an injection from `Cardinal.{0}`, so larger than every
`Type 0`; every `BigField`-algebra in `Type 0` is the zero ring. -/
abbrev BigField : Type 1 := FractionRing (MvPolynomial Cardinal.{0} ℚ)

/-- Non-instance (cross-universe): `0 : 0 → 0` over `BigField` is not a universal enveloping
algebra of the zero Lie algebra (that is `BigField` itself), because `B = BigField` is a test
algebra and there is no algebra map from the zero ring to a field. Test algebras confined to the
universe `Type 0` of `U` are all zero rings here, and would accept it. -/
theorem not_zero_punit_bigField_isUniversalEnveloping :
    ¬ (0 : PUnit.{1} →ₗ⁅BigField⁆ PUnit.{1}).IsUniversalEnveloping := by
  intro h
  obtain ⟨ψ, -, -⟩ := h BigField 0
  exact one_ne_zero (by rw [← map_one ψ, ← map_zero ψ] : (1 : BigField) = 0)

/-- Non-instance (cross-universe) at the one-dimensional abelian Lie algebra `BigField` over
itself: `0` into the zero ring `PUnit : Type 0` is not a universal enveloping algebra of it,
because `B = BigField : Type 1` is a test algebra and there is no algebra map from the zero ring
to a field. Test algebras confined to the universe `Type 0` of `U` are all zero rings here, and
would accept it. -/
theorem not_zero_bigField_isUniversalEnveloping :
    ¬ (0 : BigField →ₗ⁅BigField⁆ PUnit.{1}).IsUniversalEnveloping := by
  intro h
  obtain ⟨ψ, -, -⟩ := h BigField 0
  exact one_ne_zero (by rw [← map_one ψ, ← map_zero ψ] : (1 : BigField) = 0)

section Construction

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The generators `[x, y] - x ⊗ y + y ⊗ x` of `I ⊆ Tg` vanish in
Mathlib's `Ug`. Cited by `universalEnveloping_ringCon_agreement`, hence by
`universalEnveloping_mkAlgHom_agreement` and
`LieHom.IsUniversalEnveloping.surjective_ker_tensorAlgebra_lift`. -/
theorem mkAlgHom_lie_sub_commutator (x y : L) :
    mkAlgHom R L (TensorAlgebra.ι R ⁅x, y⁆ -
      (TensorAlgebra.ι R x * TensorAlgebra.ι R y - TensorAlgebra.ι R y * TensorAlgebra.ι R x)) =
      0 := by
  have := (ι R).map_lie x y
  simp only [ι_apply, LieRing.of_associative_ring_bracket] at this
  simp only [map_sub, this, map_mul, sub_self]

/-- Characterisation: the diagonal `comulAlgHom` makes the image of `L` primitive,
`Δ (ε x) = ε x ⊗ 1 + 1 ⊗ ε x`. -/
theorem comul_ι (x : L) : comulAlgHom R L (ι R x) = ι R x ⊗ₜ 1 + 1 ⊗ₜ ι R x :=
  lift_ι_apply R (primitiveLieHom R L) x

/-- Characterisation: the diagonal `comulAlgHom` is cocommutative, `τ ∘ Δ = Δ` for the swap `τ`. -/
theorem comm_comp_comul :
    (Algebra.TensorProduct.comm R _ _).toAlgHom.comp (comulAlgHom R L) = comulAlgHom R L := by
  refine hom_ext R (LieHom.ext fun x => ?_)
  change Algebra.TensorProduct.comm R _ _ (comulAlgHom R L (ι R x)) = comulAlgHom R L (ι R x)
  rw [comul_ι]
  simp only [ι_apply, add_comm, map_add, Algebra.TensorProduct.comm_tmul]

/-- Characterisation: the counit law `(e ⊗ id) ∘ Δ = id` for `Δ = comulAlgHom` and the counit
`e = counitAlgHom = lift R 0 : Ug → R` (`e (ε x) = 0`). -/
theorem lid_map_counit_comp_comul :
    (Algebra.TensorProduct.lid R _).toAlgHom.comp
        ((Algebra.TensorProduct.map (counitAlgHom R L) (AlgHom.id R _)).comp (comulAlgHom R L)) =
      AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
  refine hom_ext R (LieHom.ext fun x => ?_)
  change Algebra.TensorProduct.lid R _ (Algebra.TensorProduct.map (counitAlgHom R L)
    (AlgHom.id R _) (comulAlgHom R L (ι R x))) = ι R x
  rw [comul_ι]
  simp only [counitAlgHom, ι_apply, map_add, Algebra.TensorProduct.map_tmul, lift_ι_apply',
    LieHom.coe_zero, Pi.zero_apply, AlgHom.coe_id, id_eq, TensorProduct.zero_tmul, map_one,
    zero_add, Algebra.TensorProduct.lid_tmul, one_smul]

end Construction

/-- Test Lie homomorphism: `TensorAlgebra.ι ℚ : ℚ → T(ℚ)` on the one-dimensional abelian Lie
algebra `ℚ`; it preserves brackets because `ι r = r • ι 1`, so the images commute. -/
noncomputable def ratToTensorAlgebra : ℚ →ₗ⁅ℚ⁆ TensorAlgebra ℚ ℚ :=
  { (TensorAlgebra.ι ℚ : ℚ →ₗ[ℚ] TensorAlgebra ℚ ℚ) with
    map_lie' := fun {x y} => by
      have hx : ∀ r : ℚ, TensorAlgebra.ι ℚ r = r • TensorAlgebra.ι ℚ (1 : ℚ) := fun r => by
        rw [← map_smul (TensorAlgebra.ι ℚ) r (1 : ℚ), smul_eq_mul, mul_one]
      change TensorAlgebra.ι ℚ ⁅x, y⁆ = ⁅TensorAlgebra.ι ℚ x, TensorAlgebra.ι ℚ y⁆
      rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, mul_comm x y,
        sub_self, map_zero, hx x, hx y, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm x y,
        sub_self] }

/-- Test (Mathlib's `Tg / I` model), on the non-abelian Lie algebra `gl₂(ℚ)`: `ι` is a universal
enveloping algebra. Catches a property tested against all linear maps `φ : L → B` (the tensor
algebra's property): `2 • id : gl₂(ℚ) → gl₂(ℚ)` is linear but not a Lie homomorphism, so it has no
extension `ψ`. Catalogue: ht-def-universal-enveloping-algebra. -/
theorem ι_gl2_isUniversalEnveloping :
    (ι ℚ : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆
      UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsUniversalEnveloping := by
  intro B _ _ φ
  refine ⟨lift ℚ φ, (lift ℚ).symm_apply_apply φ, fun ψ hψ => ?_⟩
  exact (lift_unique ℚ φ ψ).mp (congrArg DFunLike.coe hψ)

/-- Test (Mathlib's `Tg / I` model), on the non-abelian Lie algebra `gl₂(ℤ)` over `ℤ`: `ι` is a
universal enveloping algebra. The maps `φ : gl₂(ℤ) → B` that must extend are the Lie
homomorphisms; the `ℤ`-linear map `2 • id : gl₂(ℤ) → gl₂(ℤ)` is not one, and it has no extension
`ψ : U(gl₂(ℤ)) → gl₂(ℤ)` (it would give `2 ⁅E₁₂, E₂₁⁆ = 4 ⁅E₁₂, E₂₁⁆`).
Catalogue: ht-def-universal-enveloping-algebra. -/
theorem ι_gl2_int_isUniversalEnveloping :
    (ι ℤ : Matrix (Fin 2) (Fin 2) ℤ →ₗ⁅ℤ⁆
      UniversalEnvelopingAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ)).IsUniversalEnveloping := by
  intro B _ _ φ
  refine ⟨lift ℤ φ, (lift ℤ).symm_apply_apply φ, fun ψ hψ => ?_⟩
  exact (lift_unique ℤ φ ψ).mp (congrArg DFunLike.coe hψ)

/-- Agreement: Mathlib's model `ι R : L → U(L)`, the tensor algebra modulo
the two-sided ideal generated by `[x, y] - x ⊗ y + y ⊗ x`, is a universal enveloping algebra, for
every commutative ring `R` and every Lie algebra `L` over it.
Catalogue: ht-def-universal-enveloping-algebra. -/
theorem UniversalEnvelopingAlgebra.ι_isUniversalEnveloping
    (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (UniversalEnvelopingAlgebra.ι R :
      L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).IsUniversalEnveloping := by
  intro B _ _ φ
  refine ⟨lift R φ, (lift R).symm_apply_apply φ, fun ψ hψ => ?_⟩
  exact (lift_unique R φ ψ).mp (congrArg DFunLike.coe hψ)

/-- The universal property in every universe: if `ε : L → U` is a universal enveloping algebra
(test algebras in `Type (max u v w)`), then every Lie homomorphism `φ : L → B` into an
associative unital `R`-algebra `B : Type x`, for any universe `x`, factors as `φ = ψ ∘ ε` through
a unique algebra map `ψ : U → B`. Catalogue: ht-def-universal-enveloping-algebra. -/
theorem LieHom.IsUniversalEnveloping.existsUnique_algHom
    {R : Type u} {L : Type v} {U : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring U] [Algebra R U]
    {ε : L →ₗ⁅R⁆ U} (h : ε.IsUniversalEnveloping)
    (B : Type x) [Ring B] [Algebra R B] (φ : L →ₗ⁅R⁆ B) :
    ∃! ψ : U →ₐ[R] B, (ψ : U →ₗ⁅R⁆ B).comp ε = φ := by
  obtain ⟨ψ₀, hψ₀, -⟩ := h (ULift.{w} (UniversalEnvelopingAlgebra R L))
    ((ULift.algEquiv (R := R) (A := UniversalEnvelopingAlgebra R L)).symm.toAlgHom.toLieHom.comp
      (ι R))
  let g : U →ₐ[R] UniversalEnvelopingAlgebra R L := ULift.algEquiv.toAlgHom.comp ψ₀
  have hg : ∀ y, g (ε y) = ι R y := fun y => by
    have := LieHom.congr_fun hψ₀ y
    change ψ₀ (ε y) = ULift.up (ι R y) at this
    change (ψ₀ (ε y)).down = ι R y
    rw [this]
  have hright : (lift R ε).comp g = AlgHom.id R U := by
    obtain ⟨χ, -, huniq⟩ := h (ULift.{max u v} U)
      ((ULift.algEquiv (R := R) (A := U)).symm.toAlgHom.toLieHom.comp ε)
    have h1 := huniq (ULift.algEquiv.symm.toAlgHom.comp ((lift R ε).comp g))
      (LieHom.ext fun y => by
        change ULift.up (lift R ε (g (ε y))) = ULift.up (ε y)
        rw [hg, lift_ι_apply])
    have h2 := huniq (ULift.algEquiv.symm.toAlgHom.comp (AlgHom.id R U))
      (LieHom.ext fun y => rfl)
    exact AlgHom.ext fun y =>
      congrArg (fun f : U →ₐ[R] ULift.{max u v} U => (f y).down) (h1.trans h2.symm)
  refine ⟨(lift R φ).comp g, LieHom.ext fun y => ?_, fun ψ hψ => ?_⟩
  · change lift R φ (g (ε y)) = φ y
    rw [hg, lift_ι_apply]
  · have hc : ψ.comp (lift R ε) = lift R φ := by
      refine (lift_unique R φ _).mp (funext fun y => ?_)
      change ψ (lift R ε (ι R y)) = φ y
      rw [lift_ι_apply]
      exact LieHom.congr_fun hψ y
    refine AlgHom.ext fun y => ?_
    change ψ y = lift R φ (g y)
    rw [← hc]
    change ψ y = ψ (((lift R ε).comp g) y)
    rw [hright]
    rfl

/-- Agreement with Mathlib: Mathlib's `LieHom` into the commutator Lie algebra
`L(B)` is the source's Lie homomorphism into an associative algebra: an `A`-module homomorphism
`φ : 𝔫 → B` underlies a `LieHom` `𝔫 →ₗ⁅A⁆ B` if and only if
`φ [x, y] = φ x * φ y - φ y * φ x` for all `x, y`.

And `LieHom` against the universal property of Definition 14.3.1: for every universal enveloping
algebra `ε : 𝔫 → U`, in any universe, the module homomorphism `φ` underlies a `LieHom` if and
only if it extends along `ε` to a unique morphism of unital algebras `U → B`. That a `LieHom`
extends needs the universal property and fails for a Lie homomorphism `ε` that is not universal
(`ε = 0` and `φ ≠ 0`).

See more: Hazewinkel, *Formal groups and applications*, §14.3, unnumbered (before (14.3.1)),
p. 81.
Catalogue: ht-def-lie-algebra-homomorphism. -/
theorem lieHom_commutator_agreement {A : Type u} {N : Type v} {B : Type w} [CommRing A]
    [LieRing N] [LieAlgebra A N] [Ring B] [Algebra A B] (φ : N →ₗ[A] B) :
    ((∃ ψ : LieHom A N B, (ψ : N →ₗ[A] B) = φ) ↔
        ∀ x y : N, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧
      ∀ (U : Type x) [Ring U] [Algebra A U] (ε : N →ₗ⁅A⁆ U), ε.IsUniversalEnveloping →
        ((∃ ψ : LieHom A N B, (ψ : N →ₗ[A] B) = φ) ↔
          ∃! χ : U →ₐ[A] B, ∀ y : N, χ (ε y) = φ y) := by
  have h0 : (∃ ψ : LieHom A N B, (ψ : N →ₗ[A] B) = φ) ↔
      ∀ x y : N, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x := by
    constructor
    · rintro ⟨ψ, rfl⟩ x y
      exact (ψ.map_lie x y).trans (LieRing.of_associative_ring_bracket _ _)
    · intro h
      exact ⟨{ φ with map_lie' := fun {x y} => h x y }, rfl⟩
  refine ⟨h0, fun U _ _ ε hε => ⟨?_, ?_⟩⟩
  · rintro ⟨ψ, rfl⟩
    obtain ⟨χ, hχ, huniq⟩ := hε.existsUnique_algHom B ψ
    exact ⟨χ, fun y => LieHom.congr_fun hχ y,
      fun χ' hχ' => huniq χ' (LieHom.ext fun y => hχ' y)⟩
  · rintro ⟨χ, hχ, -⟩
    refine h0.mpr fun x y => ?_
    rw [← hχ ⁅x, y⁆, ← hχ x, ← hχ y, ε.map_lie, LieRing.of_associative_ring_bracket, map_sub,
      map_mul, map_mul]

/-- Agreement with Mathlib's model: a Lie homomorphism `ε : L → U` is a universal enveloping
algebra if and only if the algebra map `lift R ε : U(L) → U` that it induces on Mathlib's model
is bijective. Catalogue: ht-def-universal-enveloping-algebra. -/
theorem LieHom.isUniversalEnveloping_iff_bijective_lift
    {R : Type u} {L : Type v} {U : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring U] [Algebra R U]
    (ε : L →ₗ⁅R⁆ U) :
    ε.IsUniversalEnveloping ↔
      Function.Bijective (UniversalEnvelopingAlgebra.lift R ε) := by
  constructor
  · intro h
    obtain ⟨g, hg, -⟩ := h.existsUnique_algHom (UniversalEnvelopingAlgebra R L) (ι R)
    have hg' : ∀ y, g (ε y) = ι R y := fun y => LieHom.congr_fun hg y
    have hleft : g.comp (lift R ε) = AlgHom.id R _ :=
      hom_ext R (LieHom.ext fun y => by
        change g (lift R ε (ι R y)) = ι R y
        rw [lift_ι_apply, hg'])
    have hright : (lift R ε).comp g = AlgHom.id R U := by
      obtain ⟨χ, -, huniq⟩ := h.existsUnique_algHom U ε
      have h1 := huniq ((lift R ε).comp g) (LieHom.ext fun y => by
        change lift R ε (g (ε y)) = ε y
        rw [hg', lift_ι_apply])
      have h2 := huniq (AlgHom.id R U) (LieHom.ext fun y => rfl)
      exact h1.trans h2.symm
    refine ⟨fun a b hab => ?_, fun y => ⟨g y, ?_⟩⟩
    · have := congrArg g hab
      change (g.comp (lift R ε)) a = (g.comp (lift R ε)) b at this
      rwa [hleft] at this
    · change ((lift R ε).comp g) y = y
      rw [hright]
      rfl
  · intro hε B _ _ φ
    let e : UniversalEnvelopingAlgebra R L ≃ₐ[R] U := AlgEquiv.ofBijective (lift R ε) hε
    have he : ∀ y, e.symm (ε y) = ι R y := fun y => by
      rw [AlgEquiv.symm_apply_eq]
      exact (lift_ι_apply R ε y).symm
    refine ⟨(lift R φ).comp e.symm.toAlgHom, ?_, fun ψ hψ => ?_⟩
    · refine LieHom.ext fun y => ?_
      change lift R φ (e.symm (ε y)) = φ y
      rw [he, lift_ι_apply]
    · have hc : ψ.comp e.toAlgHom = lift R φ := by
        refine (lift_unique R φ _).mp (funext fun y => ?_)
        change ψ (lift R ε (ι R y)) = φ y
        rw [lift_ι_apply]
        exact LieHom.congr_fun hψ y
      refine AlgHom.ext fun y => ?_
      change ψ y = lift R φ (e.symm y)
      rw [← hc]
      change ψ y = ψ (e (e.symm y))
      rw [AlgEquiv.apply_symm_apply]

/-- Uniqueness: two universal enveloping algebras `ε : L → U` and `ε' : L → U'` of one Lie
algebra are related by an isomorphism of algebras `e : U ≃ U'` with `e ∘ ε = ε'`, and that
isomorphism is the only algebra homomorphism `U → U'` with this property. -/
theorem LieHom.IsUniversalEnveloping.existsUnique_algEquiv
    {R : Type u} {L : Type v} {U : Type w} {U' : Type x}
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring U] [Algebra R U] [Ring U'] [Algebra R U']
    {ε : L →ₗ⁅R⁆ U} {ε' : L →ₗ⁅R⁆ U'} (h : ε.IsUniversalEnveloping)
    (h' : ε'.IsUniversalEnveloping) :
    ∃ e : U ≃ₐ[R] U', (∀ y, e (ε y) = ε' y) ∧
      ∀ f : U →ₐ[R] U', (∀ y, f (ε y) = ε' y) → f = e.toAlgHom := by
  obtain ⟨f, hf, hfu⟩ := h.existsUnique_algHom U' ε'
  obtain ⟨g, hg, -⟩ := h'.existsUnique_algHom U ε
  have hf' : ∀ y, f (ε y) = ε' y := fun y => LieHom.congr_fun hf y
  have hg' : ∀ y, g (ε' y) = ε y := fun y => LieHom.congr_fun hg y
  have hgf : g.comp f = AlgHom.id R U := by
    obtain ⟨χ, -, huniq⟩ := h.existsUnique_algHom U ε
    have h1 := huniq (g.comp f) (LieHom.ext fun y => by
      change g (f (ε y)) = ε y
      rw [hf', hg'])
    have h2 := huniq (AlgHom.id R U) (LieHom.ext fun y => rfl)
    exact h1.trans h2.symm
  have hfg : f.comp g = AlgHom.id R U' := by
    obtain ⟨χ, -, huniq⟩ := h'.existsUnique_algHom U' ε'
    have h1 := huniq (f.comp g) (LieHom.ext fun y => by
      change f (g (ε' y)) = ε' y
      rw [hg', hf'])
    have h2 := huniq (AlgHom.id R U') (LieHom.ext fun y => rfl)
    exact h1.trans h2.symm
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf', fun f₁ hf₁ => ?_⟩
  exact hfu f₁ (LieHom.ext fun y => hf₁ y)

section Agreement

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Agreement with Mathlib (`Tg`): `TensorAlgebra R L` with `TensorAlgebra.ι R` is
the sources' tensor algebra `Tg` of the underlying module of `L`, pinned by (14.3.4)
`Mod_A(g, B) ≅ Ass_A(Tg, B)`: every linear map `f : L → B` into an associative unital
`R`-algebra extends along `ι` to a unique algebra map `Tg → B`.

And `Tg` against the universal property of Definition 14.3.1 (Hazewinkel's argument that
`Tg / I` is a universal enveloping algebra, read for every universal enveloping algebra): if
`ε : L → U` is a universal enveloping algebra, in any universe, then the extension `Tg → B` of
`f` factors through the extension `Tg → U` of `ε`, by a unique algebra map `U → B`, if and only
if `f` is a Lie homomorphism, `f [x, y] = f x * f y - f y * f x`. `Tg` is tested against all
linear maps, `U` against the Lie homomorphisms only. The direction from the bracket condition
fails for a Lie homomorphism `ε` that is not universal (`ε = 0` and `f ≠ 0`).

See more: Hazewinkel, *Formal groups and applications*, §14.3, (14.3.3)–(14.3.4), p. 82.
Catalogue: ht-con-universal-enveloping-algebra-tensor-algebra-construction. -/
theorem tensorAlgebra_universal_agreement (B : Type w) [Ring B] [Algebra R B] (f : L →ₗ[R] B) :
    (∃! F : TensorAlgebra R L →ₐ[R] B, F.toLinearMap ∘ₗ TensorAlgebra.ι R = f) ∧
      ∀ (U : Type x) [Ring U] [Algebra R U] (ε : L →ₗ⁅R⁆ U), ε.IsUniversalEnveloping →
        ((∃! ψ : U →ₐ[R] B,
            ψ.comp (TensorAlgebra.lift R (ε : L →ₗ[R] U)) = TensorAlgebra.lift R f) ↔
          ∀ x y : L, f ⁅x, y⁆ = f x * f y - f y * f x) := by
  refine ⟨⟨TensorAlgebra.lift R f, TensorAlgebra.ι_comp_lift f,
    fun F hF => (TensorAlgebra.lift_unique f F).mp hF⟩, fun U _ _ ε hε => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨ψ, hψ, -⟩ x y
    have hf : ∀ z, ψ (ε z) = f z := fun z => by
      have := AlgHom.congr_fun hψ (TensorAlgebra.ι R z)
      rw [AlgHom.comp_apply, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply] at this
      exact this
    rw [← hf ⁅x, y⁆, ← hf x, ← hf y, ε.map_lie, LieRing.of_associative_ring_bracket, map_sub,
      map_mul, map_mul]
  · let φ : L →ₗ⁅R⁆ B := { f with map_lie' := fun {x y} => h x y }
    obtain ⟨ψ, hψ, huniq⟩ := hε.existsUnique_algHom B φ
    refine ⟨ψ, TensorAlgebra.hom_ext (LinearMap.ext fun z => ?_),
      fun ψ' hψ' => huniq ψ' (LieHom.ext fun z => ?_)⟩
    · change ψ (TensorAlgebra.lift R (ε : L →ₗ[R] U) (TensorAlgebra.ι R z)) =
        TensorAlgebra.lift R f (TensorAlgebra.ι R z)
      rw [TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
      exact LieHom.congr_fun hψ z
    · have := AlgHom.congr_fun hψ' (TensorAlgebra.ι R z)
      rw [AlgHom.comp_apply, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply] at this
      exact this

/-- Agreement with Mathlib (the ideal `I`): the ring congruence
`UniversalEnvelopingAlgebra.ringCon R L`, which Mathlib generates by
`ιₜ ⁅x, y⁆ + ιₜ y * ιₜ x ~ ιₜ x * ιₜ y`, is the congruence modulo the sources' two-sided ideal
`I ⊆ Tg` generated by the elements `[x, y] - x ⊗ y + y ⊗ x`, `x, y ∈ L`.

And the congruence does not depend on the model: for every universal enveloping algebra
`ε : L → U` in the sense of Definition 14.3.1, in any universe, two tensors are congruent if and
only if the algebra map `Tg → U` extending `ε` sends them to the same element of `U`. From
congruence to equality holds for every Lie homomorphism `ε`; the converse fails for one that is
not universal (for `ε = 0` the tensors `ι x` and `0` have the same image, and `ι x` is not in
`I` for `x ≠ 0` in the abelian Lie algebra `ℚ`).

See more: Hazewinkel, *Formal groups and applications*, §14.3, (14.3.3), p. 82.
Catalogue: ht-con-universal-enveloping-algebra-tensor-algebra-construction. -/
theorem universalEnveloping_ringCon_agreement :
    UniversalEnvelopingAlgebra.ringCon R L =
        (TwoSidedIdeal.span {a : TensorAlgebra R L | ∃ x y : L, a =
          TensorAlgebra.ι R ⁅x, y⁆ - TensorAlgebra.ι R x * TensorAlgebra.ι R y +
            TensorAlgebra.ι R y * TensorAlgebra.ι R x}).ringCon ∧
      ∀ (U : Type w) [Ring U] [Algebra R U] (ε : L →ₗ⁅R⁆ U), ε.IsUniversalEnveloping →
        ∀ a b : TensorAlgebra R L, UniversalEnvelopingAlgebra.ringCon R L a b ↔
          TensorAlgebra.lift R (ε : L →ₗ[R] U) a = TensorAlgebra.lift R (ε : L →ₗ[R] U) b := by
  refine ⟨le_antisymm ?_ ?_, fun U _ _ ε hε a b => ?_⟩
  · rw [UniversalEnvelopingAlgebra.ringCon, RingCon.ringConGen_le]
    rintro _ _ ⟨x, y⟩
    rw [TwoSidedIdeal.rel_iff]
    exact TwoSidedIdeal.subset_span ⟨x, y, by abel⟩
  · refine RingCon.ringConGen_le.mpr ?_
    rintro a b ⟨x, y, h⟩
    refine (RingCon.eq _).mp ?_
    change mkAlgHom R L a = mkAlgHom R L b
    rw [← sub_eq_zero, ← map_sub, h]
    refine Eq.trans (congrArg _ ?_) (mkAlgHom_lie_sub_commutator R L x y)
    abel
  · have hb := (LieHom.isUniversalEnveloping_iff_bijective_lift ε).mp hε
    have hfac : (lift R ε).comp (mkAlgHom R L) = TensorAlgebra.lift R (ε : L →ₗ[R] U) := by
      refine TensorAlgebra.hom_ext (LinearMap.ext fun z => ?_)
      change lift R ε (mkAlgHom R L (TensorAlgebra.ι R z)) =
        TensorAlgebra.lift R (ε : L →ₗ[R] U) (TensorAlgebra.ι R z)
      rw [TensorAlgebra.lift_ι_apply, ← ι_apply]
      exact lift_ι_apply R ε z
    have hfac' : ∀ c, TensorAlgebra.lift R (ε : L →ₗ[R] U) c = lift R ε (mkAlgHom R L c) :=
      fun c => (AlgHom.congr_fun hfac c).symm
    rw [hfac' a, hfac' b]
    refine ⟨fun h => ?_, fun h => (RingCon.eq _).mp (hb.1 h)⟩
    have h1 : mkAlgHom R L a = mkAlgHom R L b := (RingCon.eq _).mpr h
    rw [h1]

/-- Agreement with Mathlib (`Ug = Tg / I`): Mathlib's
`UniversalEnvelopingAlgebra R L` with the quotient map `mkAlgHom R L : Tg → Ug` is the sources'
`Tg / I`: `mkAlgHom` is surjective and its kernel is exactly the two-sided ideal `I` generated by
the elements `[x, y] - x ⊗ y + y ⊗ x`, `x, y ∈ L` (May–Ponto's generators `xy - yx - [x, y]`,
ungraded, are their negatives and span the same ideal).

And the quotient against the universal property of Definition 14.3.1: `Tg / I` with `mkAlgHom`
is *the* universal enveloping algebra. For every universal enveloping algebra `ε : L → U`, in
any universe, there is exactly one isomorphism of `R`-algebras `Tg / I ≃ U` carrying the class
of `x ∈ L = T₁g` to `ε x`. Fails for a Lie homomorphism that is not universal (for `ε = 0` on
`L ≠ 0` there is none; for `ι` into `Ug × R` there is none either).

See more: Hazewinkel, *Formal groups and applications*, §14.3, (14.3.3), p. 82.
Catalogue: ht-con-universal-enveloping-algebra-tensor-algebra-construction. -/
theorem universalEnveloping_mkAlgHom_agreement :
    Function.Surjective (mkAlgHom R L) ∧
      TwoSidedIdeal.ker (mkAlgHom R L) =
        TwoSidedIdeal.span {a : TensorAlgebra R L | ∃ x y : L, a =
          TensorAlgebra.ι R ⁅x, y⁆ - TensorAlgebra.ι R x * TensorAlgebra.ι R y +
            TensorAlgebra.ι R y * TensorAlgebra.ι R x} ∧
      ∀ (U : Type w) [Ring U] [Algebra R U] (ε : L →ₗ⁅R⁆ U), ε.IsUniversalEnveloping →
        ∃! e : UniversalEnvelopingAlgebra R L ≃ₐ[R] U,
          ∀ x : L, e (mkAlgHom R L (TensorAlgebra.ι R x)) = ε x := by
  refine ⟨(UniversalEnvelopingAlgebra.ringCon R L).mk'_surjective, SetLike.ext fun a => ?_,
    fun U _ _ ε hε => ?_⟩
  · rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_iff,
      ← (universalEnveloping_ringCon_agreement.{u, v, 0} R L).1]
    exact ⟨fun h => (RingCon.eq _).mp (h.trans (map_zero (mkAlgHom R L)).symm),
      fun h => ((RingCon.eq _).mpr h).trans (map_zero (mkAlgHom R L))⟩
  · have hb := (LieHom.isUniversalEnveloping_iff_bijective_lift ε).mp hε
    refine ⟨AlgEquiv.ofBijective (lift R ε) hb, fun x => ?_, fun e he => ?_⟩
    · change lift R ε (mkAlgHom R L (TensorAlgebra.ι R x)) = ε x
      rw [← ι_apply]
      exact lift_ι_apply R ε x
    · have h1 : (e : UniversalEnvelopingAlgebra R L →ₐ[R] U) = lift R ε :=
        (lift_unique R ε _).mp (funext fun x => by
          change e (ι R x) = ε x
          rw [ι_apply]
          exact he x)
      exact AlgEquiv.ext fun t => AlgHom.congr_fun h1 t

end Agreement

/-- Test (`U` of an abelian Lie algebra is its symmetric algebra), one-dimensional instance in
the tensor-algebra model: for the abelian Lie algebra `ℚ` the ideal `I` is zero, and
`TensorAlgebra.ι ℚ : ℚ → T(ℚ)` itself is a universal enveloping algebra. The factorisation is the
universal property (14.3.4) of `Tg`, `tensorAlgebra_universal_agreement`. -/
theorem ratToTensorAlgebra_isUniversalEnveloping : ratToTensorAlgebra.IsUniversalEnveloping := by
  intro B _ _ φ
  obtain ⟨F, hF, huniq⟩ :=
    (tensorAlgebra_universal_agreement.{0, 0, 0, 0} ℚ ℚ B (φ : ℚ →ₗ[ℚ] B)).1
  refine ⟨F, LieHom.ext fun r => ?_, fun ψ hψ => huniq ψ (LinearMap.ext fun r => ?_)⟩
  · change F (TensorAlgebra.ι ℚ r) = φ r
    exact LinearMap.congr_fun hF r
  · change ψ (TensorAlgebra.ι ℚ r) = φ r
    exact LieHom.congr_fun hψ r

/-- Characterisation (the construction `Ug = Tg / I` against the universal property): if
`ε : L → U` is a universal enveloping algebra, then the algebra map `Tg → U` extending `ε` is
surjective and its kernel is exactly the two-sided ideal `I` generated by the elements
`[x, y] - x ⊗ y + y ⊗ x`, `x, y ∈ L`; so every universal enveloping algebra is `Tg / I`. Fails
for a Lie homomorphism that is not universal (for `ε = 0` the kernel contains `ι x ∉ I`).
Catalogue: ht-con-universal-enveloping-algebra-tensor-algebra-construction. -/
theorem LieHom.IsUniversalEnveloping.surjective_ker_tensorAlgebra_lift
    {R : Type u} {L : Type v} {U : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring U] [Algebra R U]
    {ε : L →ₗ⁅R⁆ U} (h : ε.IsUniversalEnveloping) :
    Function.Surjective (TensorAlgebra.lift R (ε : L →ₗ[R] U)) ∧
      TwoSidedIdeal.ker (TensorAlgebra.lift R (ε : L →ₗ[R] U)) =
        TwoSidedIdeal.span {a : TensorAlgebra R L | ∃ x y : L, a =
          TensorAlgebra.ι R ⁅x, y⁆ - TensorAlgebra.ι R x * TensorAlgebra.ι R y +
            TensorAlgebra.ι R y * TensorAlgebra.ι R x} := by
  have hb := (LieHom.isUniversalEnveloping_iff_bijective_lift ε).mp h
  obtain ⟨hs, hk, -⟩ := universalEnveloping_mkAlgHom_agreement.{u, v, w} R L
  have hfac : (lift R ε).comp (mkAlgHom R L) = TensorAlgebra.lift R (ε : L →ₗ[R] U) := by
    refine TensorAlgebra.hom_ext (LinearMap.ext fun x => ?_)
    change lift R ε (mkAlgHom R L (TensorAlgebra.ι R x)) =
      TensorAlgebra.lift R (ε : L →ₗ[R] U) (TensorAlgebra.ι R x)
    rw [TensorAlgebra.lift_ι_apply, ← ι_apply]
    exact lift_ι_apply R ε x
  have hfac' : ∀ a, TensorAlgebra.lift R (ε : L →ₗ[R] U) a = lift R ε (mkAlgHom R L a) :=
    fun a => (AlgHom.congr_fun hfac a).symm
  refine ⟨fun y => ?_, SetLike.ext fun a => ?_⟩
  · obtain ⟨t, rfl⟩ := hb.2 y
    obtain ⟨a, rfl⟩ := hs t
    exact ⟨a, hfac' a⟩
  · rw [← hk, TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker, hfac' a]
    exact ⟨fun h0 => hb.1 (h0.trans (map_zero (lift R ε)).symm),
      fun h0 => by rw [h0, map_zero]⟩


namespace AliasAgreement.CommutatorLie

/-- The sources' commutator Lie algebra `L(B)` agrees with Mathlib's `LieRing.ofAssociativeRing`
and `LieAlgebra.ofAssociativeAlgebra`: the bracket is `h₁ h₂ - h₂ h₁`, and it is `A`-bilinear on
the underlying `A`-module of `B`. -/
theorem commutator_lieAlgebra {A : Type u} {B : Type v} [CommRing A] [Ring B]
    [Algebra A B] :
    (∀ x y : B, (LieRing.ofAssociativeRing : LieRing B).bracket x y = x * y - y * x) ∧
      letI : LieRing B := LieRing.ofAssociativeRing
      letI : LieAlgebra A B := LieAlgebra.ofAssociativeAlgebra
      ∀ (c : A) (x y : B), ⁅c • x, y⁆ = c • ⁅x, y⁆ ∧ ⁅x, c • y⁆ = c • ⁅x, y⁆ :=
  Aliases.AlgebraE.commutator_lieAlgebra

end AliasAgreement.CommutatorLie

namespace AliasAgreement.CommutatorValue

/-- The commutator bracket of Mathlib's `LieRing.ofAssociativeRing` on `gl₂(ℤ)` takes the
sources' value `[E₁₂, E₂₁] = E₁₂ E₂₁ - E₂₁ E₁₂ = E₁₁ - E₂₂`, not the product `E₁₁`.

And the value against `LieHom.IsUniversalEnveloping` (every constant explicit): in every
universal enveloping algebra `ε : gl₂(ℤ) → U` over `ℤ`, in any universe, the commutator of the
images is the image of that value, `ε E₁₂ * ε E₂₁ - ε E₂₁ * ε E₁₂ = ε (E₁₁ - E₂₂)`, and this
element is neither `ε E₁₁` (the image of the product `E₁₂ E₂₁`) nor `0`. The equation holds for
every Lie homomorphism `ε`; the two inequalities need the universal property (the identity of
`gl₂(ℤ)` into the matrix algebra factors through `ε`) and fail for `ε = 0`. The ring `U` is a
`ℤ`-algebra in its one way (`Ring.toIntAlgebra`), so no algebra structure is a hypothesis.
The sources define the Lie bracket of an associative algebra as the commutator `xy - yx`. -/
theorem commutator_lieAlgebra_value :
    (LieRing.ofAssociativeRing : LieRing (Matrix (Fin 2) (Fin 2) ℤ)).bracket
        !![0, 1; 0, 0] !![0, 0; 1, 0] =
        (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) ∧
      ∀ (U : Type w) [Ring U] (ε : Matrix (Fin 2) (Fin 2) ℤ →ₗ⁅ℤ⁆ U),
        ε.IsUniversalEnveloping →
          ε !![0, 1; 0, 0] * ε !![0, 0; 1, 0] - ε !![0, 0; 1, 0] * ε !![0, 1; 0, 0] =
              ε !![1, 0; 0, -1] ∧
            ε !![1, 0; 0, -1] ≠ ε !![1, 0; 0, 0] ∧ ε !![1, 0; 0, -1] ≠ 0 := by
  have h0 : ⁅(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ), !![0, 0; 1, 0]⁆ =
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) :=
    Aliases.AlgebraE.commutator_lieAlgebra_value
  refine ⟨h0, fun U _ ε h => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := h.existsUnique_algHom (Matrix (Fin 2) (Fin 2) ℤ) LieHom.id
  have hι : ∀ x, ψ (ε x) = x := fun x => LieHom.congr_fun hψ x
  refine ⟨(LieRing.of_associative_ring_bracket _ _).symm.trans
    ((ε.map_lie _ _).symm.trans (congrArg ε h0)), fun hc => ?_, fun hc => ?_⟩
  · have h2 := congrArg ψ hc
    rw [hι, hι] at h2
    have h3 := congrFun (congrFun h2 1) 1
    simp at h3
  · have h2 := congrArg ψ hc
    rw [hι, map_zero] at h2
    have h3 := congrFun (congrFun h2 0) 0
    simp at h3

end AliasAgreement.CommutatorValue

namespace AliasAgreement.LieHomomorphism

/-- The sources' Lie homomorphism into an associative algebra (a module map `φ` with
`φ [x, y] = φ x φ y - φ y φ x`) agrees with Mathlib's `LieHom` into the commutator Lie algebra:
a linear map underlies a `LieHom` if and only if it satisfies that identity. -/
theorem lieHom_iff_commutator {A : Type u} {n : Type v} {B : Type w} [CommRing A] [LieRing n]
    [LieAlgebra A n] [Ring B] [Algebra A B] :
    ∀ f : n →ₗ[A] B,
      (∃ φ : @LieHom A n B _ _ _ LieRing.ofAssociativeRing _, (φ : n →ₗ[A] B) = f) ↔
        ∀ x y, f ⁅x, y⁆ = f x * f y - f y * f x :=
  Aliases.AlgebraE.lieHom_iff_commutator

end AliasAgreement.LieHomomorphism

namespace AliasAgreement.Enveloping

/-- Mathlib's `UniversalEnvelopingAlgebra` agrees with the sources' `Tg / I`: `TensorAlgebra`
represents linear maps, the quotient map `UniversalEnvelopingAlgebra.mkAlgHom` kills
`[x, y] - x ⊗ y + y ⊗ x` and is onto, `ε` is the composite `g → Tg → Ug`, and Lie maps extend
uniquely along `ε`.
The sources construct `Ug` as the quotient of the tensor algebra `Tg` by the ideal `I`
generated by the elements `[x, y] - x ⊗ y + y ⊗ x`. -/
theorem universalEnvelopingAlgebra_agreement (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] (A : Type w) [Ring A] [Algebra R A] :
    (∀ f : L →ₗ[R] A, ∃! F : TensorAlgebra R L →ₐ[R] A, ∀ x, F (TensorAlgebra.ι R x) = f x) ∧
    (∀ x y : L, UniversalEnvelopingAlgebra.mkAlgHom R L
        (TensorAlgebra.ι R ⁅x, y⁆ -
          (TensorAlgebra.ι R x * TensorAlgebra.ι R y - TensorAlgebra.ι R y * TensorAlgebra.ι R x))
          = 0) ∧
    Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom R L) ∧
    (∀ x : L, UniversalEnvelopingAlgebra.ι R x =
        UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) ∧
    (∀ φ : L →ₗ⁅R⁆ A, ∃! F : UniversalEnvelopingAlgebra R L →ₐ[R] A,
        ∀ x, F (UniversalEnvelopingAlgebra.ι R x) = φ x) :=
  Aliases.ExtraA.universalEnvelopingAlgebra_agreement R L A

end AliasAgreement.Enveloping

end UniversalEnvelopingTests
