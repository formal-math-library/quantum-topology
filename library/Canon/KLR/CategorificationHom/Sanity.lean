import Canon.KLR.CategorificationHom
import Canon.Lemmas.KLR.CategorificationHom
import Canon.Lemmas.KLR.Gamma.TwistedBialgebra
import Canon.Lemmas.KLR.K0.PairingDivided
import Canon.Lemmas.KLR.RestrictionExists

/-!
# Tests for the homomorphism `γ` from Lusztig's integral form to `K₀(R)`

* `KLRAlgebra.IsGamma`: it is the property that the statements of Proposition 3.4 and
  Theorem 1.1 spell out; for every graph and every field there is exactly one homomorphism
  with the property, it is bijective, and it converts the comultiplication `r` of `f` into
  `[Res]`; the homomorphism is linear over `ℤ[q, q⁻¹]`, the scalar `a(q)` acting on `K₀(R)` as
  `a(T)`, and it sends `q⁻¹ x` to `q⁻¹ γ(x)`; every product of divided powers lies in `A_f` and
  goes to the class of its sequence; it sends `θ_i^(n)` to `[P_{i^(n)}]`, the generator
  `θ_i` to the class of `R(i)`, the power `θ_i^n` to the class of `R(n i)`, so that
  `[n]! [P_{i^(n)}] = [R(n i)]`, and `θ_i θ_i` both to `(q + q⁻¹) [P_{i^(2)}]` and to the class of
  `R(2i)`; for an edge `i — j` of the graph the images of `θ_i θ_j` and `θ_j θ_i` are different,
  and `θ_i θ_j θ_i` goes to `[P_{i^(2) j}] + [P_{j i^(2)}]`; the multiples `q^a γ(x)` of the
  image of a product of divided powers are pairwise different, and the image is not zero; it
  lies in the summand `K₀(R(ν))` of the content `ν = a₁ i₁ + ⋯ + a_r i_r` of the sequence; a
  ring homomorphism that sends `q x` to `q γ(x)` and `θ_i^(n)` to `[P_{i^(n)}]` for all `i`, `n`
  has the property; it does not send `q` to `1`; for a graph without vertices, where
  `A_f = ℤ[q, q⁻¹]`, the homomorphism is the map `a(q) ↦ a(T) [R(0)]`, whereas the ring
  homomorphism `a(q) ↦ a(T⁻¹) [R(0)]` does not have the property.
-/

namespace KLRAlgebra.CategorificationHomSanity

universe u v

open QuantumGroup KTheory LaurentPolynomial

open scoped DirectSum TensorProduct

section Graph

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

omit [DecidableEq I] in
/-- The divided power `θ_i^(n)` lies in the integral form of the algebra `f` of a graph. -/
theorem dividedPower_mem (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) i) n ∈
      LusztigAlgebraB.integralForm (graphCartanDatum G) :=
  Algebra.subset_adjoin ⟨i, n, by
    rw [show (graphCartanDatum G).d i = 1 from rfl, pow_one]⟩

omit [DecidableEq I] in
/-- A product of divided powers lies in the integral form of the algebra `f` of a graph. -/
theorem prod_dividedPower_mem (w : List (I × ℕ)) :
    (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod ∈
      LusztigAlgebraB.integralForm (graphCartanDatum G) :=
  list_prod_mem fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact dividedPower_mem G p.1 p.2

variable {G k}

/-- Link. The property is the one that the statements of Proposition 3.4 and Theorem 1.1 of
Khovanov and Lauda spell out for their homomorphism: `γ` sends `q x` to `q γ(x)`, and it sends
every product of divided powers to the class of the sequence, written there with the groups
`KTheory.GradedK0` of the gradings of the algebras `R(ν)`. -/
theorem isGamma_iff (γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν)) :
    IsGamma G k γ ↔
      (∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum G),
        (y : LusztigAlgebraB (graphCartanDatum G)) =
          (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB (graphCartanDatum G)) →
        γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
      (∀ (w : List (I × ℕ)) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)),
        (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod →
        γ x = K0.divClass (graphForm G) (graphDatum G) w) :=
  Iff.rfl

/-- Property. The homomorphism `γ` is linear over `ℤ[q, q⁻¹]`: it sends `a x` to `a γ(x)`, where
the Laurent polynomial `a = a(q)` of `ℤ[q, q⁻¹] ⊆ ℚ(q)` acts on `K₀(R)` as `a(T)`. -/
theorem map_smul {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (a : laurentSubalgebra ℤ ℚ) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)) :
    γ (a • x) = RestrictedUq.specializationHom ℤ[T;T⁻¹] (isUnit_T 1).unit a • γ x :=
  LusztigAlgebraB.map_smul_of_map_X_smul (graphCartanDatum G) γ (isUnit_T 1).unit hγ.1 a x

/-- Property. The homomorphism `γ` sends `q⁻¹ x` to `q⁻¹ γ(x)`: the inverse of `q` shifts the
grading down by one. -/
theorem map_X_inv_smul {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (x y : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (y : LusztigAlgebraB (graphCartanDatum G)) =
      (RatFunc.X : RatFunc ℚ)⁻¹ • (x : LusztigAlgebraB (graphCartanDatum G))) :
    γ y = (T (-1) : ℤ[T;T⁻¹]) • γ x := by
  have hx : (x : LusztigAlgebraB (graphCartanDatum G)) =
      (RatFunc.X : RatFunc ℚ) • (y : LusztigAlgebraB (graphCartanDatum G)) := by
    rw [h, smul_smul, mul_inv_cancel₀ RatFunc.X_ne_zero, one_smul]
  rw [hγ.1 y x hx, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]

/-- Uniqueness. There is at most one homomorphism `γ`: two ring homomorphisms with the property
are equal, as the divided powers generate `A_f` over `ℤ[q, q⁻¹]`. -/
theorem unique {γ γ' : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (hγ' : IsGamma G k γ') : γ' = γ := by
  refine LusztigAlgebraB.ringHom_integralForm_ext (graphCartanDatum G) (isUnit_T 1).unit
    hγ'.1 hγ.1 fun i n x hx => ?_
  have hx' : (x : LusztigAlgebraB (graphCartanDatum G)) = ([(i, n)].map fun p => dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod := by
    rw [hx, List.map_singleton, List.prod_singleton,
      show (graphCartanDatum G).d i = 1 from rfl, pow_one]
  rw [hγ'.2 [(i, n)] x hx', hγ.2 [(i, n)] x hx']

variable (G k)

/-- Existence. For every graph and every field the homomorphism `γ` exists: the classes `[P_i]`
of the vertices satisfy the quantum Serre relations in `K₀(R)`, which has no torsion over
`ℤ[q, q⁻¹]`. -/
theorem exists_isGamma :
    ∃ γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν, IsGamma G k γ :=
  KLRAlgebra.exists_isGamma G k

/-- Existence and uniqueness. For every graph and every field there is exactly one
homomorphism `γ`. -/
theorem existsUnique_isGamma :
    ∃! γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν, IsGamma G k γ := by
  obtain ⟨γ, hγ⟩ := KLRAlgebra.exists_isGamma G k
  exact ⟨γ, hγ, fun _ h => unique hγ h⟩

variable {G k}

/-- Property. The homomorphism `γ` is bijective: it identifies Lusztig's integral form `A_f`
with the Grothendieck ring `K₀(R)`. -/
theorem bijective {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) :
    Function.Bijective γ :=
  ⟨hγ.injective G k, hγ.surjective G k⟩

/-- Property. The homomorphism `γ` converts the comultiplication `r` of `f` into the
comultiplication `[Res]` of `K₀(R)`, `[Res] ∘ γ = (γ ⊗ γ) ∘ r`: for `x` in `A_f`, `r(x)` is a sum
of tensors `y ⊗ z` of elements of `A_f`, and for every such expression of `r(x)` the element
`[Res](γ(x))` is the sum of the `γ(y) ⊗ γ(z)`. -/
theorem exists_isComul_map_comul
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) :
    ∃ Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[ℤ[T;T⁻¹]]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[ℤ[T;T⁻¹]]
          (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν),
      K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ ∧
      ∀ x : LusztigAlgebraB.integralForm (graphCartanDatum G),
        (∃ l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
            LusztigAlgebraB.integralForm (graphCartanDatum G)),
          LusztigAlgebraB.comul (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) =
            (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
              (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum) ∧
        ∀ l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
            LusztigAlgebraB.integralForm (graphCartanDatum G)),
          LusztigAlgebraB.comul (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) =
            (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
              (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum →
          Δ (γ x) = (l.map fun p => γ p.1 ⊗ₜ[ℤ[T;T⁻¹]] γ p.2).sum := by
  obtain ⟨Δ, hΔ⟩ := K0.exists_isComul_graph G k
  exact ⟨Δ, hΔ, fun x => hγ.comul_eq hΔ x⟩

/-- Property. Every product `θ_{i₁}^(a₁) ⋯ θ_{i_r}^(a_r)` of divided powers is an element of the
integral form `A_f`, and the homomorphism `γ` sends it to the class of the sequence
`i₁^(a₁) … i_r^(a_r)`: the second clause of the property speaks of all these products. -/
theorem exists_map_prod_dividedPower
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (w : List (I × ℕ)) :
    ∃ x : LusztigAlgebraB.integralForm (graphCartanDatum G),
      (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod ∧
      γ x = K0.divClass (graphForm G) (graphDatum G) w :=
  ⟨⟨_, prod_dividedPower_mem G w⟩, rfl, hγ.2 w _ rfl⟩

/-- Value. The homomorphism `γ` sends the divided power `θ_i^(n)` to the class `[P_{i^(n)}]`. -/
theorem map_dividedPower {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) (i : I) (n : ℕ)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) = dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) i) n) :
    γ x = K0.divClass (graphForm G) (graphDatum G) [(i, n)] :=
  hγ.2 [(i, n)] x (by rw [h, List.map_singleton, List.prod_singleton])

/-- Value. The homomorphism `γ` sends the generator `θ_i` to the class of `R(i)` as a module
over itself, in the summand `K₀(R(i))`. -/
theorem map_theta {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) (i : I)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) =
      LusztigAlgebraB.theta (graphCartanDatum G) i) :
    γ x = DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) {i}
      (GradedK0.of (GradedModuleCatB.regular
        (grading (graphForm G) (graphDatum (k := k) G) ({i} : Multiset I)))
        GradedModuleCatB.isFGProjective_regular) := by
  rw [← K0.divClass_single_eq_of_regular]
  exact map_dividedPower hγ i 1 x (by rw [h, dividedPower_one])

/-- Value. The homomorphism `γ` sends `θ_i θ_i` to `(q + q⁻¹) [P_{i^(2)}]`, in accordance with
`θ_i θ_i = (q + q⁻¹) θ_i^(2)`. -/
theorem map_theta_mul_theta {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) (i : I)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) =
      LusztigAlgebraB.theta (graphCartanDatum G) i *
        LusztigAlgebraB.theta (graphCartanDatum G) i) :
    γ x = (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass (graphForm G) (graphDatum G) [(i, 2)] := by
  rw [← K0.divClass_single_single]
  refine hγ.2 [(i, 1), (i, 1)] x ?_
  rw [h, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
    dividedPower_one]

/-- `[P_i]^n` is the class of the algebra `R(n i)` as a graded module over itself: the module
`P_{i … i}` of the sequence `i … i` of length `n` is `R(n i)`. -/
theorem divClass_single_pow_eq_of_regular {I : Type u} {k : Type v} [CommRing k]
    (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
    [DecidableEq I] [Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)] (i : I) (n : ℕ) :
    K0.divClass c Q [(i, 1)] ^ n = DirectSum.of (K₀ c Q) (n • ({i} : Multiset I))
      (KTheory.GradedK0.of (GradedModuleCatB.regular (grading c Q (n • ({i} : Multiset I))))
        GradedModuleCatB.isFGProjective_regular) := by
  have key : ∀ (ν : Multiset I) (_ : ν = n • ({i} : Multiset I)),
      DirectSum.of (K₀ c Q) ν (KTheory.GradedK0.of (GradedModuleCatB.regular (grading c Q ν))
        GradedModuleCatB.isFGProjective_regular) =
        DirectSum.of (K₀ c Q) (n • ({i} : Multiset I))
          (KTheory.GradedK0.of
            (GradedModuleCatB.regular (grading c Q (n • ({i} : Multiset I))))
            GradedModuleCatB.isFGProjective_regular) := by
    intro ν hν
    subst hν
    rfl
  rw [K0.divClass_single_pow, ← key (divContent [(i, n)]) (by simp [divContent])]
  refine congrArg (DirectSum.of (K₀ c Q) (divContent [(i, n)])) ?_
  rw [KTheory.GradedK0.of_regular_eq_ofMatrix
    (Matrix.ext fun _ _ => by simp [Matrix.mul_apply])
    (fun _ _ => by simpa using SetLike.GradedOne.one_mem), KTheory.GradedK0.ofIdem_eq_ofMatrix]
  exact KTheory.GradedK0.ofMatrix_congr rfl rfl _ _ _ _

/-- Value. The homomorphism `γ` sends the power `θ_i^n` to the class of the algebra `R(n i)` as
a module over itself, in the summand `K₀(R(n i))`. -/
theorem map_theta_pow {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) (i : I) (n : ℕ)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) =
      LusztigAlgebraB.theta (graphCartanDatum G) i ^ n) :
    γ x = DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) (n • {i})
      (GradedK0.of (GradedModuleCatB.regular
        (grading (graphForm G) (graphDatum (k := k) G) (n • ({i} : Multiset I))))
        GradedModuleCatB.isFGProjective_regular) := by
  have hw : K0.divClass (graphForm G) (graphDatum (k := k) G) (List.replicate n (i, 1)) =
      K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] ^ n := by
    rw [K0.divClass_eq_prod, List.map_replicate, List.prod_replicate]
  rw [← divClass_single_pow_eq_of_regular, ← hw]
  refine hγ.2 (List.replicate n (i, 1)) x ?_
  rw [h, List.map_replicate, List.prod_replicate, dividedPower_one]

/-- Value. `[n]! γ(θ_i^(n)) = [R(n i)]`: the quantum factorial `[n]!` at `T` times the image
`[P_{i^(n)}]` of the divided power is the class of `R(n i)` as a module over itself. This fixes
the shift of the grading of `P_{i^(n)}`, as `K₀(R)` has no torsion. -/
theorem qFactorial_smul_map_dividedPower
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) (i : I) (n : ℕ)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) = dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) i) n) :
    (qFactorial (isUnit_T 1).unit n : ℤ[T;T⁻¹]) • γ x =
      DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) (n • {i})
        (GradedK0.of (GradedModuleCatB.regular
          (grading (graphForm G) (graphDatum (k := k) G) (n • ({i} : Multiset I))))
          GradedModuleCatB.isFGProjective_regular) := by
  rw [map_dividedPower hγ i n x h, K0.qFactorial_smul_divClass_graph,
    divClass_single_pow_eq_of_regular]

/-- Value. The homomorphism `γ` sends `θ_i θ_i` to the class of `R(2i)` as a module over itself,
in the summand `K₀(R(2i))`: with `map_theta_mul_theta` this reads
`(q + q⁻¹) [P_{i^(2)}] = [R(2i)]`, the decomposition of `R(2i)` into the two shifts of
`P_{i^(2)}` by `1` and by `-1`. -/
theorem map_theta_mul_theta_eq_regular
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) (i : I)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) =
      LusztigAlgebraB.theta (graphCartanDatum G) i *
        LusztigAlgebraB.theta (graphCartanDatum G) i) :
    γ x = DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) {i, i}
      (GradedK0.of (GradedModuleCatB.regular
        (grading (graphForm G) (graphDatum (k := k) G) ({i, i} : Multiset I)))
        GradedModuleCatB.isFGProjective_regular) := by
  have hx : γ x = K0.divClass (graphForm G) (graphDatum G) [(i, 1), (i, 1)] :=
    hγ.2 [(i, 1), (i, 1)] x (by
      rw [h, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
        dividedPower_one])
  obtain ⟨s, -, e⟩ := K0.exists_divClass_single_eq (graphForm G) (graphDatum (k := k) G) i
  have hμ : divContent [(i, 1)] + divContent [(i, 1)] = ({i, i} : Multiset I) := by
    simp [divContent]
  have hall : ∀ a ∈ divContent [(i, 1)] + divContent [(i, 1)],
      ∀ b ∈ divContent [(i, 1)] + divContent [(i, 1)], a = b := by
    rw [hμ]
    intro a ha b hb
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
      at ha hb
    rw [ha, hb]
  have key : ∀ (ν : Multiset I) (_ : ν = {i, i}),
      DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) ν
          (GradedK0.of (GradedModuleCatB.regular (grading (graphForm G) (graphDatum (k := k) G) ν))
            GradedModuleCatB.isFGProjective_regular) =
        DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) {i, i}
          (GradedK0.of (GradedModuleCatB.regular
            (grading (graphForm G) (graphDatum (k := k) G) ({i, i} : Multiset I)))
            GradedModuleCatB.isFGProjective_regular) := by
    intro ν hν
    subst hν
    rfl
  rw [hx, K0.divClass_cons, e, K0.idem_mul_idem (graphForm G) (graphDatum G) s s 0 0, ← key _ hμ]
  refine congrArg (DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) _) ?_
  rw [GradedK0.of_regular_eq_ofMatrix (Matrix.ext fun _ _ => by simp [Matrix.mul_apply])
    (fun _ _ => by simpa using SetLike.GradedOne.one_mem)]
  exact GradedK0.ofMatrix_congr (funext fun _ => add_zero 0)
    (by rw [idem_eq_one_of_forall_eq (graphDatum (k := k) G) hall]) _ _ _ _

/-- For two vertices `i`, `j` of a graph that are joined by an edge, the classes `[P_i]` and
`[P_j]` do not commute in `K₀(R)`: the modules `P_{ij}` and `P_{ji}` are not isomorphic, the
polynomial `Q_{ij} = u + v` of the edge having no constant term. -/
theorem divClass_single_mul_ne_of_adj {i j : I} (hadj : G.Adj i j) :
    K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)] ≠
      K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)] := by
  have hQ : (graphDatum (k := k) G i j).coeff 0 = 0 := by
    unfold graphDatum
    rw [if_neg hadj.ne, if_pos hadj, MvPolynomial.coeff_add, MvPolynomial.coeff_zero_X,
      MvPolynomial.coeff_zero_X, add_zero]
  obtain ⟨s, hs, e⟩ := K0.exists_divClass_single_eq (graphForm G) (graphDatum (k := k) G) i
  obtain ⟨s', hs', e'⟩ := K0.exists_divClass_single_eq (graphForm G) (graphDatum (k := k) G) j
  rw [e, e', K0.idem_mul_idem (graphForm G) (graphDatum G) s s' 0 0,
    K0.idem_mul_idem (graphForm G) (graphDatum G) s' s 0 0]
  intro h
  have h1 := DirectSum.of_eq_of_gradedMonoid_eq (GradedK0.mk_castHom
    (fun ν : Multiset I => grading (graphForm G) (graphDatum (k := k) G) ν)
    (add_comm (divContent [(j, 1)]) (divContent [(i, 1)]))
    (GradedK0.ofMatrix (fun _ : Unit => (0 : ℤ) + 0)
      (Matrix.of fun _ _ : Unit => idem (graphDatum (k := k) G) (s'.append s))
      (IdemModule.single_mul_single
        (KLRAlgebra.idem_mul_idem (graphDatum (k := k) G) (s'.append s)))
      (IdemModule.IsHomog.single
        (idem_mem_grading (graphForm G) (graphDatum (k := k) G) _ (s'.append s)) (0 + 0))))
  exact K0.castHom_ofMatrix_idem_append_ne (graphForm G) (graphDatum (k := k) G)
    (K0.card_divContent_single i) (K0.card_divContent_single j) s s' hs hs' hadj.ne hQ (0 + 0)
    (0 + 0) (DirectSum.of_injective (β := K₀ (graphForm G) (graphDatum (k := k) G)) _
      (h1.trans h.symm))

/-- Value. For an edge `i — j` of the graph the homomorphism `γ` sends `θ_i θ_j` and `θ_j θ_i` to
different classes, `[P_{ij}]` and `[P_{ji}]`: its values do not commute. -/
theorem map_theta_mul_theta_ne_of_adj
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) {i j : I}
    (hadj : G.Adj i j) (x y : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (hx : (x : LusztigAlgebraB (graphCartanDatum G)) =
      LusztigAlgebraB.theta (graphCartanDatum G) i *
        LusztigAlgebraB.theta (graphCartanDatum G) j)
    (hy : (y : LusztigAlgebraB (graphCartanDatum G)) =
      LusztigAlgebraB.theta (graphCartanDatum G) j *
        LusztigAlgebraB.theta (graphCartanDatum G) i) :
    γ x ≠ γ y := by
  have hx' : γ x = K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
      K0.divClass (graphForm G) (graphDatum G) [(j, 1)] := by
    rw [← K0.divClass_cons]
    exact hγ.2 [(i, 1), (j, 1)] x (by
      rw [hx, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
        dividedPower_one, dividedPower_one])
  have hy' : γ y = K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
      K0.divClass (graphForm G) (graphDatum G) [(i, 1)] := by
    rw [← K0.divClass_cons]
    exact hγ.2 [(j, 1), (i, 1)] y (by
      rw [hy, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
        dividedPower_one, dividedPower_one])
  rw [hx', hy']
  exact divClass_single_mul_ne_of_adj hadj

/-- Value. For vertices `i`, `j` joined by an edge, the homomorphism `γ` sends `θ_i θ_j θ_i` to
`[P_{i^(2) j}] + [P_{j i^(2)}]`, in accordance with the quantum Serre relation
`θ_i θ_j θ_i = θ_i^(2) θ_j + θ_j θ_i^(2)`. -/
theorem map_theta_mul_theta_mul_theta
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) {i j : I}
    (hadj : G.Adj i j) (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) =
      LusztigAlgebraB.theta (graphCartanDatum G) i *
        LusztigAlgebraB.theta (graphCartanDatum G) j *
        LusztigAlgebraB.theta (graphCartanDatum G) i) :
    γ x = K0.divClass (graphForm G) (graphDatum G) [(i, 2), (j, 1)] +
      K0.divClass (graphForm G) (graphDatum G) [(j, 1), (i, 2)] := by
  rw [K0.divClass_cons (graphForm G) (graphDatum G) (i, 2) [(j, 1)],
    K0.divClass_cons (graphForm G) (graphDatum G) (j, 1) [(i, 2)],
    ← K0.divClass_single_mul_single_mul_single_graph G hadj, mul_assoc,
    ← K0.divClass_cons (graphForm G) (graphDatum G) (j, 1) [(i, 1)],
    ← K0.divClass_cons (graphForm G) (graphDatum G) (i, 1) [(j, 1), (i, 1)]]
  refine hγ.2 [(i, 1), (j, 1), (i, 1)] x ?_
  rw [h, List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
    List.prod_singleton, dividedPower_one, dividedPower_one, mul_assoc]

/-- Property. The multiples `q^a γ(x)`, `a ∈ ℤ`, of the image of a product of divided powers
are pairwise different: the homomorphism `γ` does not send `q` to a root of unity on these
classes. -/
theorem T_smul_map_injective {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (w : List (I × ℕ)) (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod) :
    Function.Injective fun a : ℤ => (T a : ℤ[T;T⁻¹]) • γ x := by
  rw [hγ.2 w x h]
  exact K0.T_smul_divClass_injective_graph G k w

/-- Property. The image under `γ` of a product of divided powers is not zero. -/
theorem map_prod_ne_zero {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (w : List (I × ℕ)) (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod) :
    γ x ≠ 0 := by
  intro h0
  have h1 := T_smul_map_injective hγ w x h (a₁ := 0) (a₂ := 1) (by
    change (T 0 : ℤ[T;T⁻¹]) • γ x = (T 1 : ℤ[T;T⁻¹]) • γ x
    rw [h0, smul_zero, smul_zero])
  exact zero_ne_one h1

omit [DecidableEq I] in
/-- Value. The content of a divided power sequence `i₁^(a₁) … i_r^(a_r)` is
`a₁ i₁ + ⋯ + a_r i_r`. -/
theorem divContent_eq_sum (w : List (I × ℕ)) :
    divContent w = (w.map fun p => p.2 • ({p.1} : Multiset I)).sum := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

/-- Property. The image under `γ` of a product `θ_{i₁}^(a₁) ⋯ θ_{i_r}^(a_r)` of divided powers
lies in the summand `K₀(R(ν))` of the content `ν` of the sequence. -/
theorem map_mem_range_of {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (w : List (I × ℕ)) (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod) :
    γ x ∈ Set.range (DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) (divContent w)) :=
  ⟨_, (hγ.2 w x h).symm⟩

/-- Criterion. A ring homomorphism from `A_f` to `K₀(R)` that sends `q x` to `q γ(x)` and every
divided power `θ_i^(n)` to the class `[P_{i^(n)}]` is the homomorphism `γ`: the class of a
sequence is the product of the classes of its divided powers. -/
theorem isGamma_of_map_dividedPower
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν}
    (h₁ : ∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum G),
      (y : LusztigAlgebraB (graphCartanDatum G)) =
        (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB (graphCartanDatum G)) →
      γ y = (T 1 : ℤ[T;T⁻¹]) • γ x)
    (h₂ : ∀ (i : I) (n : ℕ) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)),
      (x : LusztigAlgebraB (graphCartanDatum G)) = dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (LusztigAlgebraB.theta (graphCartanDatum G) i) n →
      γ x = K0.divClass (graphForm G) (graphDatum G) [(i, n)]) :
    IsGamma G k γ := by
  refine ⟨h₁, fun w => ?_⟩
  induction w with
  | nil =>
    intro x hx
    have hx1 : x = 1 := Subtype.ext hx
    rw [hx1, map_one, K0.divClass_nil]
  | cons p w ih =>
    intro x hx
    have hx1 : x = ⟨_, dividedPower_mem G p.1 p.2⟩ * ⟨_, prod_dividedPower_mem G w⟩ :=
      Subtype.ext (by rw [hx, List.map_cons, List.prod_cons]; rfl)
    rw [hx1, map_mul, h₂ p.1 p.2 _ rfl, ih _ rfl, ← K0.divClass_cons]

/-- Property. The homomorphism `γ` does not send `q` to `1`: the image `q [R(0)]` of `q 1` is
not the image `[R(0)]` of `1`. -/
theorem map_X_smul_one_ne {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (y : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (h : (y : LusztigAlgebraB (graphCartanDatum G)) = (RatFunc.X : RatFunc ℚ) • 1) :
    γ y ≠ γ 1 := by
  intro h1
  rw [hγ.1 1 y h, map_one] at h1
  have h2 : (T 1 : ℤ[T;T⁻¹]) • (1 : ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) =
      (T 0 : ℤ[T;T⁻¹]) • (1 : ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) := by
    rw [h1, T_zero, one_smul]
  exact one_ne_zero (K0.T_smul_one_directSum_injective _ _ h2)

end Graph

section Empty

variable {I : Type u} [DecidableEq I] [IsEmpty I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- Example. For a graph without vertices, where `A_f = ℤ[q, q⁻¹]` and `K₀(R) = K₀(R(0))`, the
homomorphism `γ` exists: it is the ring homomorphism `a(q) ↦ a(T) [R(0)]`. -/
theorem isGamma_emptyGamma :
    IsGamma G k (emptyGamma G k (Units.mkOfMulEqOne (T 1) (T (-1))
      (by rw [← T_add, add_neg_cancel, T_zero]))) := by
  refine ⟨fun x y h => emptyGamma_of_coe_eq_X_smul G k _ x y h, fun w x hx => ?_⟩
  rw [divSequence_eq_nil w] at hx ⊢
  have hx1 : x = 1 := Subtype.ext hx
  rw [hx1, map_one, K0.divClass_nil]

/-- Example. For a graph without vertices there is exactly one homomorphism `γ`. -/
theorem existsUnique_isGamma_of_isEmpty :
    ∃! γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν, IsGamma G k γ :=
  ⟨_, isGamma_emptyGamma G k, fun _ hγ => unique (isGamma_emptyGamma G k) hγ⟩

/-- Non-example. For a graph without vertices, the ring homomorphism `a(q) ↦ a(T⁻¹) [R(0)]` from
`A_f = ℤ[q, q⁻¹]` to `K₀(R)`, for which `q` shifts the grading down, is not the homomorphism
`γ`. -/
theorem not_isGamma_emptyGamma_neg :
    ¬ IsGamma G k (emptyGamma G k (Units.mkOfMulEqOne (T (-1)) (T 1)
      (by rw [← T_add, neg_add_cancel, T_zero]))) := by
  intro h
  have hy : ((algebraMap (laurentSubalgebra ℤ ℚ)
      (LusztigAlgebraB.integralForm (graphCartanDatum G))
      ⟨RatFunc.X, X_mem_laurentSubalgebra ℤ⟩ :
        LusztigAlgebraB.integralForm (graphCartanDatum G)) :
      LusztigAlgebraB (graphCartanDatum G)) = (RatFunc.X : RatFunc ℚ) •
        ((1 : LusztigAlgebraB.integralForm (graphCartanDatum G)) :
          LusztigAlgebraB (graphCartanDatum G)) := by
    rw [OneMemClass.coe_one, Algebra.algebraMap_eq_smul_one]
    rfl
  have h1 := h.1 1 _ hy
  rw [emptyGamma_of_coe_eq_X_smul G k _ 1 _ hy, map_one] at h1
  exact absurd (K0.T_smul_one_directSum_injective _ _ h1) (by decide)

end Empty

end KLRAlgebra.CategorificationHomSanity
