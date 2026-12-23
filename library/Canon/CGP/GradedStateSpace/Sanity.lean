/-
Tests for the graded vector spaces of decorated surfaces.
-/
import Canon.CGP.GradedStateSpace
import Canon.CGP.Pants.Sanity
import Canon.CGP.Scalars.Sanity
import Canon.CGP.StateSpace.Sanity
import Canon.Lemmas.CGP.DegreeShiftSlide
import Canon.Lemmas.CGP.DegreeShiftUnion
import Canon.Lemmas.CGP.EmptySumGluing
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.CGP.InShiftUnion
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingExists.Join
import Canon.Lemmas.CGP.Keychain.DegreePairing
import Canon.Lemmas.CGP.MiddleSwapCylinder
import Canon.Lemmas.CGP.Pants.Existence
import Canon.Lemmas.CGP.PantsProductExists
import Canon.Lemmas.CGP.PantsProductNatural
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.CGP.TwoPointSphere
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.UnionCongr
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.CGP.UnionMapExists
import Canon.Lemmas.CGP.UnionUnique
import Canon.Lemmas.CGP.UnitBall.Unique
import Canon.Lemmas.CGP.UnitBall.Witness
import Canon.Lemmas.CGP.UnitValue.Composite
import Canon.Lemmas.CGP.UnitValue.PantsValue
import Canon.Lemmas.CGP.WeightPairing
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.QuantumGroup.UnrolledPairing

/-!
# Tests for the graded vector spaces of decorated surfaces

* **Disjoint union.**  The map is determined on the vectors of decorated cobordisms, which always
  have a disjoint union.  For any two surfaces it exists and is unique; for two spheres `Ŝ_0` at the odd levels it is not zero, and minus it is
  not one.
* **Multidegrees.**  The scalar `q ^ (-2 r' φ(k))` has the values of the source at `r = 2` and
  `r = 3`, depends only on the classes of the `φ_i` modulo `2`, is multiplicative in `k`, tells
  `k` from `-k`, and is inverse to the double braiding of `σ ^ k` with the modules of degree `φ`.
  The vectors of `V_k(S)` are the common eigenvectors of `H⁰(S; ℂ / 2ℤ)`; different parts are
  independent, `V_k(S) = 0` unless `∑ k_i = 0`, and unions add the multidegrees.  A degree
  cylinder can be moved to the other factor of a pairing, and so a functional which is the
  pairing with a vector of another multidegree vanishes on `V_k(S)`.
* **Graded space and its refinement.**  The degree `m` is `V(S ⊔ Ŝ_{-m})`, and the sphere has
  the coordinate `-m`, by which the colour of its middle point braids with the classes.  `𝕍_k(S)` is where the classes vanishing on the sphere act by
  `q ^ (-2 r' φ(k))`.  For the empty surface the only part is all of `𝕍^0(∅)`, which is not zero
  at the odd levels.  A surface with a point coloured by a zero module has zero spaces, and so
  have all surfaces at the levels outside the range of the source.
* **Degrees other than `0`.**  For `m ≠ 0` at the odd levels the degree `m` of the sphere with
  the points `(V_0, +)`, `(σ^{-m}, -)`, `(V_0, -)`, the mirror of `Ŝ_{-m}`, has a vector that is
  not zero.  In `S² × S¹` its pairing follows the classes `(x, y)` as the scalar of `(m, -m)`
  does, so `(m, -m)` is its only possible multidegree.
* **`𝕍(M)`.**  It is given on the vectors of cobordisms by the formula of the source, exists and
  is unique for every cobordism, and composes.  For identity cylinders it exists and is the identity.  Raising the weight by `n`
  gives the scalar `δ ^ n` on `𝕍^0(∅)`; a shift by `φ` gives `q ^ (-2 r' φ(k))` on `𝕍_k(S)`.
* **`P^⊔_{(k,l)}` and `P^⊔`.**  For all surfaces and degrees exactly one of each map exists,
  also where the spaces are not zero, and `P^⊔` is natural in decorated cobordisms, the equation
  (21) of the source.  At the odd
  levels two unit balls glued with the pants and paired with a unit ball read backwards give the
  value `η d(0)`, so `P^⊔` takes `u_0 ⊗ u_0` to a vector which is not zero.
* **Unit.**  The unit map exists, is unique and at the odd levels is not zero: its value at `1`
  pairs with the unit ball read backwards to `η d(0)`.
-/

namespace CGP

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- Two disjoint union maps agree on the vectors of two decorated cobordisms which have a
disjoint union. -/
theorem IsUnionMap.apply_mk_eq {S T : DecoratedSurface r}
    {u u' : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)}
    (hu : IsUnionMap u) (hu' : IsUnionMap u') {E E' : DecoratedSurface r}
    (hE : IsEmpty E.surface.carrier) (hE' : IsEmpty E'.surface.carrier)
    (M : DecoratedCobordism E S) (M' : DecoratedCobordism E' T)
    {X : DecoratedCobordism (E.sum E') (S.sum T)} (hX : M.IsDisjointUnion M' X) :
    u (StateSpace.of M) (StateSpace.of M') = u' (StateSpace.of M) (StateSpace.of M') := by
  rw [hu E E' M M' X hX, hu' E E' M M' X hX]

/-- There is at most one disjoint union map: any two decorated cobordisms have a disjoint
union, and the vectors of decorated cobordisms span the two spaces. -/
theorem IsUnionMap.unique {S T : DecoratedSurface r}
    {u u' : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)}
    (hu : IsUnionMap u) (hu' : IsUnionMap u') : u = u' := by
  refine LinearMap.ext_on (StateSpace.span_of S) ?_
  rintro _ ⟨E, hE, M, rfl⟩
  refine LinearMap.ext_on (StateSpace.span_of T) ?_
  rintro _ ⟨E', hE', M', rfl⟩
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion M M'
  exact hu.apply_mk_eq hu' hE hE' M M' hX

/-- A value: a disjoint union map sends the vectors of the decorated cobordisms without points
of weights `n` and `n'` to the vector of the one of weight `n + n'`. -/
theorem IsUnionMap.apply_mk_ofIsEmpty {S T : DecoratedSurface r}
    {u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)} (hu : IsUnionMap u)
    (E E' : DecoratedSurface r) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    [IsEmpty S.surface.carrier] [IsEmpty T.surface.carrier] (n n' : ℤ) :
    u (StateSpace.of (DecoratedCobordism.ofIsEmpty E S n))
        (StateSpace.of (DecoratedCobordism.ofIsEmpty E' T n')) =
      StateSpace.of (DecoratedCobordism.ofIsEmpty (E.sum E') (S.sum T) (n + n')) :=
  hu E E' _ _ _ (DecoratedCobordism.isDisjointUnion_ofIsEmpty E S E' T n n')

/-- Real example: any two decorated cobordisms `M` and `M'` to `S` and `T` have a disjoint union,
and a disjoint union map sends `[M] ⊗ [M']` to its vector: the condition is empty for no pair of
generators. -/
theorem IsUnionMap.exists_apply_mk {S T : DecoratedSurface r}
    {u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)} (hu : IsUnionMap u)
    {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (M : DecoratedCobordism E S) (M' : DecoratedCobordism E' T) :
    ∃ X : DecoratedCobordism (E.sum E') (S.sum T), M.IsDisjointUnion M' X ∧
      u (StateSpace.of M) (StateSpace.of M') = StateSpace.of X := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion M M'
  exact ⟨X, hX, hu E E' M M' X hX⟩

/-- Something that fails: the zero map is not a disjoint union map on the vector spaces of the
empty surface, for `r ≥ 2` not divisible by `4`: the disjoint union of two empty decorated
cobordisms has a non-zero vector. -/
theorem not_isUnionMap_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ¬ IsUnionMap (0 : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ]
      StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ]
        StateSpace r ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))) := by
  intro h
  have h1 := h.apply_mk_ofIsEmpty (DecoratedSurface.empty r) (DecoratedSurface.empty r) 0 0
  rw [LinearMap.zero_apply, LinearMap.zero_apply] at h1
  exact StateSpace.of_ofIsEmpty_ne_zero hr h4 _ _ _ h1.symm

/-- Real example: any two decorated surfaces, of every genus and with any marked points, have a
disjoint union map, and only one. -/
theorem existsUnique_isUnionMap (S T : DecoratedSurface r) :
    ∃! u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T), IsUnionMap u :=
  let ⟨u, hu⟩ := exists_linearMap_mk_disjointUnion S T
  ⟨u, hu, fun _ h => h.unique hu⟩

/-- Something that fails: minus the disjoint union map is not one, on the vector spaces of the
empty surface for `r ≥ 2` not divisible by `4`. -/
theorem IsUnionMap.not_isUnionMap_neg (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {u : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] StateSpace r (DecoratedSurface.empty r)
      →ₗ[ℂ] StateSpace r ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))}
    (hu : IsUnionMap u) : ¬ IsUnionMap (-u) := fun h => by
  have h2 : (2 : ℂ) • u = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hu.unique h]
    exact neg_add_cancel u
  exact not_isUnionMap_zero hr h4 ((smul_eq_zero.1 h2).resolve_left two_ne_zero ▸ hu)

/-- A real example with a component, and a value: the two spheres `Ŝ_k` and `Ŝ_l` have one
disjoint union map for every `k` and `l`; for `k = l = 0` at the odd levels `r ≥ 2` it takes the
vectors of two unit balls to the vector of their disjoint union, which is not zero. -/
theorem existsUnique_isUnionMap_sphere :
    (∀ k l : ℤ, ∃! u : StateSpace r (sphere r k) →ₗ[ℂ] StateSpace r (sphere r l) →ₗ[ℂ]
      StateSpace r ((sphere r k).sum (sphere r l)), IsUnionMap u) ∧
    (Odd r → 2 ≤ r → ∀ u : StateSpace r (sphere r 0) →ₗ[ℂ] StateSpace r (sphere r 0) →ₗ[ℂ]
      StateSpace r ((sphere r 0).sum (sphere r 0)), IsUnionMap u →
        ∃ B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), B.IsUnitBall ∧
          u (StateSpace.of B) (StateSpace.of B) ≠ 0) := by
  refine ⟨fun k l => existsUnique_isUnionMap _ _, fun hr hr2 u hu => ?_⟩
  obtain ⟨B, N, Z, v, hZ, hv, hv0⟩ := UnitBall.exists_isGluing_isValue_ne_zero hr hr2
  refine ⟨_, PantsSanity.isUnitBall_cobordism B, ?_⟩
  obtain ⟨Y, hY, e⟩ := hu.exists_apply_mk (B.cobordism r 0) (B.cobordism r 0)
  rw [e]
  exact StateSpace.mk_ne_zero_of_isDisjointUnion hZ hZ hv hv hv0 hv0 hY

/-- A value for even `r`, where `r' = r / 2`: for `r = 2`, where `q = i` and `r' = 1`, the scalar
of the multidegree `k = 1` at `φ = 1` is `q ^ (-2) = -1`. -/
theorem multidegreeScalar_two :
    multidegreeScalar 2 (fun _ : Fin 1 => (1 : ℤ)) (fun _ => (1 : ℂ)) = -1 := by
  have h2 : (if Even 2 then 2 / 2 else 2 : ℕ) = 1 := by decide
  have e : -(2 * ((1 : ℕ) : ℂ)) * ∑ _i : Fin 1, (((1 : ℤ) : ℂ)) * (1 : ℂ) = -((2 : ℕ) : ℂ) := by
    simp
  rw [multidegreeScalar, h2, e, qPow_neg, qPow_self two_ne_zero]
  norm_num

/-- A value which fixes the sign of the exponent: for `r = 2` the scalar of the multidegree
`k = 1` at `φ = 1 / 2` is `q⁻¹ = -i`, while that of `k = -1` is `i`. -/
theorem multidegreeScalar_two_half :
    multidegreeScalar 2 (fun _ : Fin 1 => (1 : ℤ)) (fun _ => (1 / 2 : ℂ)) = -Complex.I ∧
      multidegreeScalar 2 (fun _ : Fin 1 => (-1 : ℤ)) (fun _ => (1 / 2 : ℂ)) = Complex.I := by
  have h2 : (if Even 2 then 2 / 2 else 2 : ℕ) = 1 := by decide
  have e : ∀ a : ℤ, -(2 * ((1 : ℕ) : ℂ)) * ∑ _i : Fin 1, (a : ℂ) * (1 / 2 : ℂ) = -(a : ℂ) :=
    fun a => by simp; ring
  constructor
  · rw [multidegreeScalar, h2, e, Int.cast_one, qPow_neg, qPow_two_one, Complex.inv_I]
  · rw [multidegreeScalar, h2, e, Int.cast_neg, Int.cast_one, neg_neg, qPow_two_one]

/-- A value for odd `r`, where `r' = r`: for `r = 3` the scalar of the multidegree `k = 1` at
`φ = 1 / 2` is `q ^ (-3) = -1`. -/
theorem multidegreeScalar_three :
    multidegreeScalar 3 (fun _ : Fin 1 => (1 : ℤ)) (fun _ => (1 / 2 : ℂ)) = -1 := by
  have h3 : (if Even 3 then 3 / 2 else 3 : ℕ) = 3 := by decide
  have e : -(2 * ((3 : ℕ) : ℂ)) * ∑ _i : Fin 1, (((1 : ℤ) : ℂ)) * (1 / 2 : ℂ) =
      -((3 : ℕ) : ℂ) := by
    simp
    ring
  rw [multidegreeScalar, h3, e, qPow_neg, qPow_self three_ne_zero]
  norm_num

omit [NeZero r] in
/-- The scalar is `1` for the multidegree `0`. -/
theorem multidegreeScalar_zero {n : ℕ} (φ : Fin n → ℂ) :
    multidegreeScalar r (0 : Fin n → ℤ) φ = 1 := by
  simp [multidegreeScalar, qPow_zero]

omit [NeZero r] in
/-- The scalar is multiplicative in the multidegree. -/
theorem multidegreeScalar_add {n : ℕ} (k k' : Fin n → ℤ) (φ : Fin n → ℂ) :
    multidegreeScalar r (k + k') φ = multidegreeScalar r k φ * multidegreeScalar r k' φ := by
  rw [multidegreeScalar, multidegreeScalar, multidegreeScalar, ← qPow_add, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply]
  push_cast
  ring

/-- The scalar depends only on the classes of the numbers `φ_i` in `ℂ / 2ℤ`: the choice of the
complex numbers which represent a class of `H⁰(S; ℂ / 2ℤ)` does not matter. -/
theorem multidegreeScalar_congr {n : ℕ} (k : Fin n → ℤ) {φ φ' : Fin n → ℂ}
    (h : ∀ i, (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = φ' i) :
    multidegreeScalar r k φ = multidegreeScalar r k φ' := by
  have hm : ∀ i, ∃ m : ℤ, φ i = φ' i + 2 * m := by
    intro i
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (h i).symm)
    refine ⟨m, ?_⟩
    have hm' : (m : ℂ) * 2 = -φ' i + φ i := by rw [← hm, zsmul_eq_mul]
    linear_combination -hm'
  choose m hm using hm
  obtain ⟨c, hc⟩ : ∃ c : ℤ, 2 * ((if Even r then r / 2 else r : ℕ) : ℂ) * 2 = 2 * r * c := by
    by_cases hr : Even r
    · refine ⟨1, ?_⟩
      rw [if_pos hr]
      have h2 : ((2 * (r / 2) : ℕ) : ℂ) = r := by rw [Nat.two_mul_div_two_of_even hr]
      push_cast at h2 ⊢
      linear_combination 2 * h2
    · refine ⟨2, ?_⟩
      rw [if_neg hr]
      push_cast
      ring
  have hs : ∑ i, (k i : ℂ) * φ i = ∑ i, (k i : ℂ) * φ' i + 2 * ∑ i, (k i : ℂ) * m i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm i]
    ring
  have hx : -(2 * ((if Even r then r / 2 else r : ℕ) : ℂ)) * ∑ i, (k i : ℂ) * φ i =
      -(2 * ((if Even r then r / 2 else r : ℕ) : ℂ)) * ∑ i, (k i : ℂ) * φ' i +
        ((-(c * ∑ i, k i * m i) : ℤ) : ℂ) * (2 * r) := by
    rw [hs]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_sum]
    linear_combination (-(∑ i, (k i : ℂ) * (m i : ℂ))) * hc
  rw [multidegreeScalar, multidegreeScalar, hx, qPow_add,
    (qPow_eq_one_iff (NeZero.ne r) _).2 ⟨_, rfl⟩, mul_one]

/-- The sign and the factor of the exponent, read from the colours: for one component the
inverse of the scalar of the multidegree `k` at `φ` is the double braiding of `σ ^ k`, the colour
of the middle point of `Ŝ_k`, with any module whose degree is the class of `φ`. -/
theorem multidegreeScalar_inv_smul_eq_double_braiding (k : ℤ) (φ : ℂ) {V : WeightModuleB r}
    (hV : WeightModuleB.hasDegree r (φ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) V) :
    (β_ V (sigmaModule r k)).hom ≫ (β_ (sigmaModule r k) V).hom =
      (multidegreeScalar r (fun _ : Fin 1 => k) fun _ => φ)⁻¹ • 𝟙 (V ⊗ sigmaModule r k) := by
  rw [WeightModuleB.braiding_comp_braiding_sigmaModule hV k, WeightModuleB.sigmaPairing_mk,
    multidegreeScalar, neg_mul, qPow_neg, inv_inv, Fin.sum_univ_one]
  congr 2
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    rw [show (t + t) / 2 = t by omega]
    push_cast
    ring
  · push_cast
    ring

/-- The scalar of the multidegree `k` at `φ` undoes, over all the components, the pairing of the
degree `φ_i` with `σ ^ (k_i)`; so it is not that of `-k`. -/
theorem multidegreeScalar_mul_prod_sigmaPairing {n : ℕ} (k : Fin n → ℤ) (φ : Fin n → ℂ) :
    multidegreeScalar r k φ * ∏ i, (WeightModuleB.sigmaPairing r (φ i) (k i) : ℂ) = 1 := by
  induction n with
  | zero => simp [multidegreeScalar, qPow_zero]
  | succ n ih =>
    have h0 : multidegreeScalar r k φ =
        qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * (k 0 * φ 0)) *
          multidegreeScalar r (fun i => k i.succ) fun i => φ i.succ := by
      rw [multidegreeScalar, multidegreeScalar, Fin.sum_univ_succ, mul_add, qPow_add]
    rw [h0, Fin.prod_univ_succ, mul_mul_mul_comm, ih, mul_one, WeightModuleB.sigmaPairing_mk,
      ← qPow_add, ← qPow_zero r]
    congr 1
    split_ifs with h
    · obtain ⟨t, rfl⟩ := h
      rw [show (t + t) / 2 = t by omega]
      push_cast
      ring
    · push_cast
      ring

/-- The map `V(Id_S^φ)` on the generators: the class of the decorated cobordism is changed by
`∂φ`. -/
theorem StateSpace.degreeMap_mk {S E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (W : DecoratedCobordism E S) :
    StateSpace.degreeMap S φ (StateSpace.of W) = StateSpace.of (W.degreeShift φ) :=
  congrArg Submodule.Quotient.mk (Finsupp.mapDomain_single (f := Filling.degreeShift φ)
    (a := (⟨⟨E, inferInstance⟩, W⟩ : Filling S)) (b := (1 : ℂ)))

/-- The direction of the action: `V(Id_S^φ)` sends the vector of `W` to that of a decorated
cobordism `W'` whose class exceeds that of `W` by `φ j - φ i` on every path of the complement of
the graph from the `i`-th to the `j`-th base point of `S`: the value at the end of the path minus
the value at its start, as for a coboundary `∂φ`. -/
theorem StateSpace.degreeMap_evalPath {S E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (W : DecoratedCobordism E S) :
    ∃ c : AlgebraicTopology.relativeCohomology ℤ ↥(W.graph.support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) W.graph.basePoints 1,
      (∀ (i j : Fin S.numComponentsB) (y₀ y₁ : ↥(W.graph.support)ᶜ)
        (h₀ : y₀ ∈ W.graph.basePoints) (h₁ : y₁ ∈ W.graph.basePoints) (γ : Path y₀ y₁),
        W.toBordismB.outEnd (S.base i) = (y₀ : W.toBordismB.carrier) →
        W.toBordismB.outEnd (S.base j) = (y₁ : W.toBordismB.carrier) →
          AlgebraicTopology.relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
              h₀ h₁ γ c =
            AlgebraicTopology.relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
              h₀ h₁ γ W.cohomologyClass + (φ j - φ i)) ∧
      (W.degreeShift φ).cohomologyClass = c ∧
      StateSpace.degreeMap S φ (StateSpace.of W) = StateSpace.of (W.degreeShift φ) := by
  refine ⟨W.cohomologyClass + W.shiftClass φ, fun i j y₀ y₁ h₀ h₁ γ hi hj => ?_, rfl,
    StateSpace.degreeMap_mk φ W⟩
  rw [map_add, DecoratedCobordism.shiftClass,
    AlgebraicTopology.relativeCohomology.evalPath_coboundaryClass, W.outFunction_outEnd φ hi,
    W.outFunction_outEnd φ hj, S.componentIndex_base, S.componentIndex_base]

/-- The class `φ = 0` acts by the identity. -/
theorem StateSpace.degreeMap_zero (S : DecoratedSurface r) :
    StateSpace.degreeMap S 0 = LinearMap.id := by
  refine LinearMap.ext_on (StateSpace.span_of S) ?_
  rintro _ ⟨E, hE, W, rfl⟩
  rw [StateSpace.degreeMap_mk, DecoratedCobordism.degreeShift_zero, LinearMap.id_apply]

/-- The maps of two classes compose to the map of their sum: `H⁰(S; ℂ / 2ℤ)` acts on `V(S)`. -/
theorem StateSpace.degreeMap_comp (S : DecoratedSurface r)
    (φ ψ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (StateSpace.degreeMap S ψ).comp (StateSpace.degreeMap S φ) =
      StateSpace.degreeMap S (φ + ψ) := by
  refine LinearMap.ext_on (StateSpace.span_of S) ?_
  rintro _ ⟨E, hE, W, rfl⟩
  rw [LinearMap.comp_apply, StateSpace.degreeMap_mk, StateSpace.degreeMap_mk,
    StateSpace.degreeMap_mk, DecoratedCobordism.degreeShift_degreeShift]

/-- A constant class acts by the identity, as `∂φ = 0`. -/
theorem StateSpace.degreeMap_const (S : DecoratedSurface r)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    StateSpace.degreeMap S (fun _ => a) = LinearMap.id := by
  refine LinearMap.ext_on (StateSpace.span_of S) ?_
  rintro _ ⟨E, hE, W, rfl⟩
  rw [StateSpace.degreeMap_mk, DecoratedCobordism.degreeShift_const, LinearMap.id_apply]

/-- The vectors of the multidegree `k` are the common eigenvectors of the action of
`H⁰(S; ℂ / 2ℤ)`, with the eigenvalue `q ^ (-2 r' φ(k))` for `φ`. -/
theorem mem_multidegreePart_iff (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
    (v : StateSpace r S) :
    v ∈ multidegreePart S k ↔
      ∀ φ : Fin S.numComponentsB → ℂ,
        StateSpace.degreeMap S (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) v =
          qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * ∑ i, k i * φ i) • v := by
  simp [multidegreePart, Submodule.mem_iInf, multidegreeScalar]

/-- Formula (19) of the source in every component: the vectors of the multidegree `k` are those
on which each class undoes the double braidings of its values `φ_i` with the colours `σ ^ (k_i)`
of the middle points of the spheres `Ŝ_{k_i}`. -/
theorem mem_multidegreePart_iff_sigmaPairing (S : DecoratedSurface r)
    (k : Fin S.numComponentsB → ℤ) (v : StateSpace r S) :
    v ∈ multidegreePart S k ↔ ∀ φ : Fin S.numComponentsB → ℂ,
      (∏ i, (WeightModuleB.sigmaPairing r (φ i) (k i) : ℂ)) •
        StateSpace.degreeMap S (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) v = v := by
  refine (mem_multidegreePart_iff S k v).trans (forall_congr' fun φ => ?_)
  have h := multidegreeScalar_mul_prod_sigmaPairing (r := r) k φ
  change _ = multidegreeScalar r k φ • v ↔ _
  constructor
  · intro h1
    rw [h1, smul_smul, mul_comm, h, one_smul]
  · intro h1
    conv_rhs => rw [← h1, smul_smul, h, one_smul]

/-- Formula (19) of the source with the colours, for one component: on `V_k(S)` the class with
the value `φ` on the `i`-th component and `0` on the others undoes the double braiding of the
modules of degree `φ` with `σ ^ (k_i)`, the colour of the middle point of `Ŝ_{k_i}`.  So `k_i` is
the index of that colour and not its negative. -/
theorem apply_single_class_of_mem_multidegreePart {S : DecoratedSurface r}
    {k : Fin S.numComponentsB → ℤ} {x : StateSpace r S} (hx : x ∈ multidegreePart S k)
    (i : Fin S.numComponentsB) (φ : ℂ) {V : WeightModuleB r}
    (hV : WeightModuleB.hasDegree r (φ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) V) :
    ∃ c : ℂ, (β_ V (sigmaModule r (k i))).hom ≫ (β_ (sigmaModule r (k i)) V).hom = c • 𝟙 _ ∧
      c • StateSpace.degreeMap S (fun j => ((Pi.single i φ : Fin S.numComponentsB → ℂ) j :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x = x := by
  refine ⟨_, multidegreeScalar_inv_smul_eq_double_braiding (k i) φ hV, ?_⟩
  rw [(mem_multidegreePart_iff S k x).1 hx, smul_smul]
  have e : ∑ j, (k j : ℂ) * (Pi.single i φ : Fin S.numComponentsB → ℂ) j = k i * φ := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h),
      Pi.single_eq_same]
  rw [e, multidegreeScalar, Fin.sum_univ_one, inv_mul_cancel₀ (qPow_ne_zero _ _), one_smul]

/-- If a number `x` is not `0`, the scalars `q ^ (-2 r' α x)` are not all `1`: for
`α = -1 / (2 r' x)` it is `q ≠ 1`. -/
theorem exists_qPow_ne_one {x : ℂ} (hx : x ≠ 0) :
    ∃ α : ℂ, qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * (x * α)) ≠ 1 := by
  have hr : r ≠ 0 := NeZero.ne r
  have hr' : ((if Even r then r / 2 else r : ℕ) : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 ?_
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      omega
    · exact hr
  refine ⟨-1 / (2 * ((if Even r then r / 2 else r : ℕ) : ℂ) * x), fun h => ?_⟩
  have e : -(2 * (if Even r then r / 2 else r : ℕ) : ℂ) *
      (x * (-1 / (2 * ((if Even r then r / 2 else r : ℕ) : ℂ) * x))) = 1 := by
    field_simp
  rw [e, qPow_eq_one_iff hr] at h
  obtain ⟨n, hn⟩ := h
  have hn' : (1 : ℤ) = n * (2 * r) := by exact_mod_cast hn
  have h2 : (2 : ℤ) ∣ 1 := ⟨n * r, by rw [hn']; ring⟩
  norm_num at h2

/-- Proposition 4.28 (1) of the source: `V_k(S) = 0` unless `|k| = ∑ k_i` is `0`.  The constant
classes act by the identity and multiply the vectors of the multidegree `k` by
`q ^ (-2 r' α |k|)`. -/
theorem multidegreePart_eq_bot_of_sum_ne_zero {S : DecoratedSurface r}
    {k : Fin S.numComponentsB → ℤ} (hk : ∑ i, k i ≠ 0) : multidegreePart S k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  obtain ⟨α, hα⟩ := exists_qPow_ne_one (r := r) (x := ((∑ i, k i : ℤ) : ℂ)) (Int.cast_ne_zero.2 hk)
  have h := (mem_multidegreePart_iff S k v).1 hv fun _ => α
  rw [StateSpace.degreeMap_const, LinearMap.id_apply, ← Finset.sum_mul, ← Int.cast_sum] at h
  have h' : (1 - qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) *
      (((∑ i, k i : ℤ) : ℂ) * α))) • v = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (Ne.symm hα))

/-- Proposition 4.28 (1) of the source for a connected surface: `V(S) = V_0(S)`. -/
theorem multidegreePart_zero_eq_top {S : DecoratedSurface r} (hS : S.numComponentsB ≤ 1) :
    multidegreePart S 0 = ⊤ := by
  have : Subsingleton (Fin S.numComponentsB) := Fin.subsingleton_iff_le_one.2 hS
  refine eq_top_iff.2 fun v _ => (mem_multidegreePart_iff S 0 v).2 fun φ => ?_
  rcases isEmpty_or_nonempty (Fin S.numComponentsB) with h | ⟨⟨i⟩⟩
  · have e : (fun j => (φ j : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) = 0 := funext isEmptyElim
    simp [e, StateSpace.degreeMap_zero, qPow_zero]
  · have e : (fun j => (φ j : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        fun _ => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
      funext fun j => by rw [Subsingleton.elim j i]
    simp [e, StateSpace.degreeMap_const, qPow_zero]

/-- The subspaces of different multidegrees are independent: their sum is direct, as in
Proposition 4.28 (4) of the source. -/
theorem iSupIndep_multidegreePart (S : DecoratedSurface r) : iSupIndep (multidegreePart S) := by
  let f : (Fin S.numComponentsB → ℂ) → Module.End ℂ (StateSpace r S) :=
    fun φ => StateSpace.degreeMap S fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hc : ∀ φ ψ, Commute (f φ) (f ψ) := by
    intro φ ψ
    show StateSpace.degreeMap S _ * StateSpace.degreeMap S _ =
      StateSpace.degreeMap S _ * StateSpace.degreeMap S _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, StateSpace.degreeMap_comp,
      StateSpace.degreeMap_comp, add_comm]
  have hinj : Function.Injective fun (k : Fin S.numComponentsB → ℤ)
      (φ : Fin S.numComponentsB → ℂ) => multidegreeScalar r k φ := by
    intro k k' h
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    obtain ⟨α, hα⟩ := exists_qPow_ne_one (r := r) (x := ((k i - k' i : ℤ) : ℂ))
      (Int.cast_ne_zero.2 (sub_ne_zero.2 hi))
    refine hα ?_
    have h1 : multidegreeScalar r k (Pi.single i α) = multidegreeScalar r k' (Pi.single i α) :=
      congrFun h _
    simp only [multidegreeScalar] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same] at h1
    rw [show ((k i - k' i : ℤ) : ℂ) * α = k i * α + -(k' i * α) by push_cast; ring, mul_add,
      qPow_add, mul_neg, qPow_neg, h1, mul_inv_cancel₀]
    exact qPow_ne_zero _ _
  refine ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun φ ψ μ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (hc ψ φ) μ).comp hinj).mono fun k => ?_
  exact iInf_mono fun φ => Module.End.eigenspace_le_maxGenEigenspace

/-- Proposition 4.28 (5) of the source, the side of the cobordisms to the empty surface: if `f` is
the linear form of a pairing with `N`, then `f ∘ V(Id_S^ψ)` is the linear form of a pairing with
`N` shifted along its incoming end by `-ψ`. -/
theorem StateSpace.exists_isPairing_comp_degreeMap {S E' : DecoratedSurface r}
    {N : DecoratedCobordism S E'} {z : Filling S → ℂ} (hz : IsPairing N z)
    (f : StateSpace r S →ₗ[ℂ] ℂ)
    (hf : ∀ W : Filling S, letI := W.1.2; f (StateSpace.of W.2) = z W)
    (ψ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ z' : Filling S → ℂ, IsPairing (N.inShift (-ψ)) z' ∧
      ∀ W : Filling S, letI := W.1.2;
        f (StateSpace.degreeMap S ψ (StateSpace.of W.2)) = z' W := by
  refine ⟨fun W => z (W.degreeShift ψ), fun W => ⟨?_, fun M' h => ?_⟩, fun W => ?_⟩
  · rw [← pairingValues_degreeShift ψ N W]
    exact (hz (W.degreeShift ψ)).1
  · exact (hz (W.degreeShift ψ)).2 (M'.degreeShift ψ) (h.degreeShift ψ)
  · have := W.1.2
    rw [StateSpace.degreeMap_mk]
    exact hf (W.degreeShift ψ)

/-- Proposition 4.28 (5) of the source: a linear form of the multidegree `l`, one on which the
transposed maps of the degree cylinders are the scalars `q ^ (2 r' φ(l))`, vanishes on the vectors
of the multidegree `k` unless `l + k = 0`. -/
theorem apply_eq_zero_of_mem_multidegreePart {S : DecoratedSurface r}
    {k l : Fin S.numComponentsB → ℤ} (hkl : k + l ≠ 0) {f : StateSpace r S →ₗ[ℂ] ℂ}
    (hf : ∀ φ : Fin S.numComponentsB → ℂ,
      f.comp (StateSpace.degreeMap S fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        qPow r ((2 * (if Even r then r / 2 else r : ℕ) : ℂ) * ∑ i, l i * φ i) • f)
    {v : StateSpace r S} (hv : v ∈ multidegreePart S k) : f v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hkl
  obtain ⟨α, hα⟩ := exists_qPow_ne_one (r := r) (x := ((k i + l i : ℤ) : ℂ))
    (Int.cast_ne_zero.2 hi)
  let φ : Fin S.numComponentsB → ℂ := Pi.single i α
  have e : ∀ m : Fin S.numComponentsB → ℤ, ∑ j, (m j : ℂ) * φ j = m i * α := fun m => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [φ, hj]) (by simp)]
    simp [φ]
  have h := LinearMap.congr_fun (hf φ) v
  rw [LinearMap.comp_apply, (mem_multidegreePart_iff S k v).1 hv φ, map_smul,
    LinearMap.smul_apply, e, e] at h
  refine (mul_eq_zero.1 (?_ : (qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) *
    (((k i + l i : ℤ) : ℂ) * α)) - 1) * f v = 0)).resolve_left (sub_ne_zero.2 hα)
  have hs : qPow r ((2 * (if Even r then r / 2 else r : ℕ) : ℂ) * ((l i : ℂ) * α)) *
      qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * ((l i : ℂ) * α)) = 1 := by
    rw [← qPow_add, ← qPow_zero r]; ring_nf
  rw [show ((k i + l i : ℤ) : ℂ) * α = (k i : ℂ) * α + l i * α by push_cast; ring, mul_add,
    qPow_add, sub_mul, one_mul, sub_eq_zero, mul_comm (qPow r _) (qPow r _), mul_assoc]
  simp only [smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_comm (qPow r _) (qPow r _), hs, one_mul]

/-- The disjoint union map commutes with the actions: the class `(φ, ψ)` acts on the union of
two vectors as `φ` on the first and `ψ` on the second. -/
theorem IsUnionMap.degreeMap_append {S T : DecoratedSurface r}
    {u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)} (hu : IsUnionMap u)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (ψ : Fin T.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (x : StateSpace r S) (y : StateSpace r T) :
    StateSpace.degreeMap (S.sum T) (Fin.append φ ψ) (u x y) =
      u (StateSpace.degreeMap S φ x) (StateSpace.degreeMap T ψ y) := by
  have key : u.compr₂ (StateSpace.degreeMap (S.sum T) (Fin.append φ ψ)) =
      u.compl₁₂ (StateSpace.degreeMap S φ) (StateSpace.degreeMap T ψ) := by
    refine LinearMap.ext_on (StateSpace.span_of S) ?_
    rintro _ ⟨E, hE, M, rfl⟩
    refine LinearMap.ext_on (StateSpace.span_of T) ?_
    rintro _ ⟨E', hE', M', rfl⟩
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion M M'
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, hu E E' M M' X hX,
      StateSpace.degreeMap_mk, StateSpace.degreeMap_mk,
      hu E E' _ _ _ (hX.degreeShift_append φ ψ)]
    exact StateSpace.degreeMap_mk (S := S.sum T) (E := E.sum E') (Fin.append φ ψ) X
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The additivity of the multidegree (Proposition 4.28(2) of the source): the union of a vector
of the multidegree `k` and one of the multidegree `k'` has the multidegree `(k, k')`. -/
theorem IsUnionMap.apply_mem_multidegreePart {S T : DecoratedSurface r}
    {u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)} (hu : IsUnionMap u)
    {k : Fin S.numComponentsB → ℤ} {k' : Fin T.numComponentsB → ℤ} {x : StateSpace r S}
    {y : StateSpace r T} (hx : x ∈ multidegreePart S k) (hy : y ∈ multidegreePart T k') :
    u x y ∈ multidegreePart (S.sum T) (Fin.append k k') := by
  refine (mem_multidegreePart_iff (S.sum T) (Fin.append k k') (u x y)).2 fun φ => ?_
  let φ₁ : Fin S.numComponentsB → ℂ := fun i => φ (Fin.castAdd T.numComponentsB i)
  let φ₂ : Fin T.numComponentsB → ℂ := fun i => φ (Fin.natAdd S.numComponentsB i)
  have h : (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
      Fin.append (fun i => (φ₁ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun i => φ₂ i) :=
    funext fun i => Fin.addCases (fun j => by simp [φ₁]) (fun j => by simp [φ₂]) i
  rw [h, hu.degreeMap_append, (mem_multidegreePart_iff S k x).1 hx φ₁,
    (mem_multidegreePart_iff T k' y).1 hy φ₂]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← qPow_add]
  congr 2
  show _ = _ * ∑ i : Fin (S.numComponentsB + T.numComponentsB), _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, φ₁, φ₂]
  ring

/-- The part of degree `m` of `𝕍(S)` is the vector space of `S ⊔ Ŝ_{-m}`. -/
theorem gradedStateSpace_apply (S : DecoratedSurface r) (m : ℤ) :
    GradedStateSpace S m = ModuleCat.of (ULift.{1} ℂ) (StateSpace r (S.sum (sphere r (-m)))) :=
  rfl

/-- The part of degree `0` of `𝕍(S)` is `V(S ⊔ Ŝ_0)`, and the part of degree `-1` is
`V(S ⊔ Ŝ_1)`. -/
theorem gradedStateSpace_zero (S : DecoratedSurface r) :
    GradedStateSpace S 0 = ModuleCat.of (ULift.{1} ℂ) (StateSpace r (S.sum (sphere r 0))) ∧
      GradedStateSpace S (-1) =
        ModuleCat.of (ULift.{1} ℂ) (StateSpace r (S.sum (sphere r 1))) := by
  constructor
  · rw [gradedStateSpace_apply, neg_zero]
  · rw [gradedStateSpace_apply, neg_neg]

omit [NeZero r] in
/-- The multidegree `(k, -m)` is `k` on the components of the surface and `-m` on the sphere. -/
theorem sphereMultidegree_apply {n : ℕ} (k : Fin n → ℤ) (m : ℤ) :
    (∀ i : Fin n, sphereMultidegree k m (Fin.castAdd 1 i) = k i) ∧
      sphereMultidegree k m (Fin.natAdd n 0) = -m :=
  ⟨fun i => Fin.append_left k _ i, Fin.append_right k _ 0⟩

omit [NeZero r] in
/-- In the degree `|k|` of a multidegree `k` the entries of the multidegree `(k, -|k|)` add up
to `0`: the sphere carries the opposite of the degree of the surface. -/
theorem sum_sphereMultidegree {n : ℕ} (k : Fin n → ℤ) :
    ∑ i, sphereMultidegree k (∑ i, k i) i = 0 := by
  rw [Fin.sum_univ_add]
  simp [sphereMultidegree, Fin.append_left, Fin.append_right]

/-- The entry of the multidegree on the added sphere is the exponent of the colour of that
sphere: for `m ≠ 0` the sphere which is added in the degree `m` has a positive point whose
colour `σ^{-m}` braids doubly with every module of degree `φ` by the inverse of the scalar of
the multidegree `(0, -m)` at the class `φ` on the sphere. -/
theorem sphereMultidegree_double_braiding {n : ℕ} {m : ℤ} (hm : m ≠ 0) (φ : ℂ)
    {V : WeightModuleB r}
    (hV : WeightModuleB.hasDegree r (φ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) V) :
    ∃ p ∈ (sphere r (sphereIndex m)).marks, p.positive = true ∧
      (β_ V p.colour).hom ≫ (β_ p.colour V).hom =
        (multidegreeScalar r (sphereMultidegree (fun _ : Fin n => 0) m)
          (Fin.append (fun _ : Fin n => 0) fun _ : Fin 1 => φ))⁻¹ • 𝟙 (V ⊗ p.colour) := by
  refine ⟨sphereTopMark r (sphereIndex m), Or.inr ⟨neg_ne_zero.2 hm, rfl⟩, rfl, ?_⟩
  have e : multidegreeScalar r (sphereMultidegree (fun _ : Fin n => 0) m)
      (Fin.append (fun _ : Fin n => 0) fun _ : Fin 1 => φ) =
      multidegreeScalar r (fun _ : Fin 1 => sphereIndex m) fun _ => φ := by
    simp [multidegreeScalar, sphereMultidegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [e]
  exact multidegreeScalar_inv_smul_eq_double_braiding (sphereIndex m) φ hV

/-- The part of the multidegree `k` of `𝕍(S)` in the degree `m`: the common eigenvectors of the
action of the classes of `S ⊔ Ŝ_{-m}`, where the sphere counts with the degree `-m`: the
eigenvalue for the class with the values `φ_i` on the components of `S` and `ψ` on the sphere is
`q ^ (-2 r' (∑ k_i φ_i - m ψ))`. -/
theorem mem_gradedMultidegreePart_iff (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
    (m : ℤ) (hm : ∑ i, k i = m) (v : StateSpace r (S.sum (sphere r (-m)))) :
    v ∈ gradedMultidegreePart S k m hm ↔
      ∀ φ : Fin (S.numComponentsB + 1) → ℂ,
        StateSpace.degreeMap (S.sum (sphere r (-m)))
            (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) v =
          qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) *
            (∑ i, k i * φ (Fin.castAdd 1 i) - m * φ (Fin.natAdd S.numComponentsB 0))) • v := by
  have key : ∀ φ : Fin (S.numComponentsB + 1) → ℂ,
      ∑ i, ((Fin.append k fun _ : Fin 1 => -m) i : ℂ) * φ i =
        ∑ i, (k i : ℂ) * φ (Fin.castAdd 1 i) - m * φ (Fin.natAdd S.numComponentsB 0) := by
    intro φ
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, sub_eq_add_neg]
  refine (mem_multidegreePart_iff (S.sum (sphere r (-m))) _ v).trans (forall_congr' fun φ => ?_)
  rw [sphereMultidegree, ← key φ]
  exact Iff.rfl

/-- The part `𝕍_k(S)` of the multidegree `k` lies in the degree `|k| = ∑ k_i`, and there it is
the part `V_{(k, -|k|)}(S ⊔ Ŝ_{-|k|})` of the vector space of `S ⊔ Ŝ_{-|k|}`. -/
theorem gradedMultidegreePart_sum (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) :
    gradedMultidegreePart S k (∑ i, k i) rfl =
      multidegreePart (S.sum (sphere r (-∑ i, k i)))
        (Fin.append k fun _ : Fin 1 => -∑ i, k i) :=
  rfl

/-- The `ℤⁿ` refinement is read on the surface alone: `𝕍_k(S)` is the subspace of `𝕍^{|k|}(S)` on
which the classes which vanish on the added sphere act by `q ^ (-2 r' φ(k))`; the coordinate of
the sphere is then forced to be `-|k|`, as the constant classes act by the identity. -/
theorem mem_gradedMultidegreePart_iff_surface (S : DecoratedSurface r)
    (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m)
    (v : StateSpace r (S.sum (sphere r (-m)))) :
    v ∈ gradedMultidegreePart S k m hm ↔
      ∀ φ : Fin S.numComponentsB → ℂ,
        StateSpace.degreeMap (S.sum (sphere r (-m)))
            (fun i => ((Fin.append φ fun _ : Fin 1 => (0 : ℂ)) i :
              ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) v =
          qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * ∑ i, k i * φ i) • v := by
  rw [mem_gradedMultidegreePart_iff]
  constructor
  · intro h φ
    rw [h (Fin.append φ fun _ : Fin 1 => (0 : ℂ))]
    simp
  · intro h φ
    let a : ℂ := φ (Fin.natAdd S.numComponentsB 0)
    have e : (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        (fun i => ((Fin.append (fun j => φ (Fin.castAdd 1 j) - a) fun _ : Fin 1 => (0 : ℂ)) i :
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) +
          fun _ => (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp
      · rw [Subsingleton.elim j 0]
        simp [a]
    refine (congrArg (fun ψ => StateSpace.degreeMap (S.sum (sphere r (-m))) ψ v) e).trans ?_
    refine (LinearMap.congr_fun (StateSpace.degreeMap_comp (S.sum (sphere r (-m))) _ _) v).symm.trans ?_
    refine (congrArg (fun f : StateSpace r (S.sum (sphere r (-m))) →ₗ[ℂ] _ => f _)
      (StateSpace.degreeMap_const (S.sum (sphere r (-m))) _)).trans ?_
    refine (h _).trans ?_
    congr 2
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, a]
    rw [← hm]
    push_cast
    ring

/-- A value: for the empty surface the part of the only multidegree is the whole degree `0` of
`𝕍(∅)`, as `∅ ⊔ Ŝ_0` is connected. -/
theorem gradedMultidegreePart_empty_eq_top
    (k : Fin (DecoratedSurface.empty r).numComponentsB → ℤ) :
    gradedMultidegreePart (DecoratedSurface.empty r) k 0
      (Finset.sum_eq_zero fun i _ => i.elim0) = ⊤ := by
  have hk : sphereMultidegree k 0 = 0 := by
    funext i
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
    rw [sphereMultidegree, Fin.append_right, sphereIndex, neg_zero]
    rfl
  rw [gradedMultidegreePart, hk]
  exact multidegreePart_zero_eq_top le_rfl

/-- The sign of the coordinate of the degree sphere, read from its colour: the marked point of the
sphere `Ŝ_{-m}` of `𝕍^m(S)` between the two coloured `V_0` has a colour whose double braiding
with the modules of degree `φ` undoes the scalar of `(k, -|k|)` at the class `φ` on the sphere
and `0` on `S`. -/
theorem sphereMultidegree_scalar_eq_colour_braiding {n : ℕ} (k : Fin n → ℤ) (m : ℤ) (φ : ℂ)
    {V : WeightModuleB r}
    (hV : WeightModuleB.hasDegree r (φ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) V) :
    (β_ V (sphereTopMark r (-m)).colour).hom ≫ (β_ (sphereTopMark r (-m)).colour V).hom =
      (multidegreeScalar r (sphereMultidegree k m)
        (Fin.append (fun _ : Fin n => (0 : ℂ)) fun _ : Fin 1 => φ))⁻¹ •
          𝟙 (V ⊗ (sphereTopMark r (-m)).colour) := by
  have e : multidegreeScalar r (sphereMultidegree k m)
      (Fin.append (fun _ : Fin n => (0 : ℂ)) fun _ : Fin 1 => φ) =
        multidegreeScalar r (fun _ : Fin 1 => -m) fun _ => φ := by
    simp [multidegreeScalar, sphereMultidegree, sphereIndex, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]
  rw [e]
  exact multidegreeScalar_inv_smul_eq_double_braiding (-m) φ hV

/-- Formula (19) of the source: on `𝕍_k(S)` in the degree `m` the class with the value `φ` on
the sphere `Ŝ_{-m}` and `0` on `S` undoes the double braiding of the modules of degree `φ` with
the colour of the middle point of that sphere. -/
theorem apply_sphere_class_of_mem_gradedMultidegreePart (S : DecoratedSurface r)
    (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m) (φ : ℂ) {V : WeightModuleB r}
    (hV : WeightModuleB.hasDegree r (φ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) V)
    {x : StateSpace r (S.sum (sphere r (-m)))} (hx : x ∈ gradedMultidegreePart S k m hm) :
    ∃ c : ℂ, (β_ V (sphereTopMark r (-m)).colour).hom ≫
        (β_ (sphereTopMark r (-m)).colour V).hom = c • 𝟙 _ ∧
      c • StateSpace.degreeMap (S.sum (sphere r (-m))) (fun i => ((Fin.append
        (fun _ : Fin S.numComponentsB => (0 : ℂ)) (fun _ : Fin 1 => φ) i : ℂ) :
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x = x := by
  refine ⟨_, sphereMultidegree_scalar_eq_colour_braiding k m φ hV, ?_⟩
  have h := (mem_multidegreePart_iff (S.sum (sphere r (-m))) (sphereMultidegree k m) x).1 hx
    (Fin.append (fun _ : Fin S.numComponentsB => (0 : ℂ)) fun _ : Fin 1 => φ)
  exact (congrArg ((multidegreeScalar r (sphereMultidegree k m)
      (Fin.append (fun _ : Fin S.numComponentsB => (0 : ℂ)) fun _ : Fin 1 => φ))⁻¹ • ·) h).trans
    ((smul_smul _ _ x).trans
      ((congrArg (· • x) (inv_mul_cancel₀ (qPow_ne_zero _ _))).trans (one_smul ℂ x)))

/-- Something that fails: with any degree other than `0` on the sphere no vector of `∅ ⊔ Ŝ_l` has
that multidegree, as the entries of a multidegree add up to `0`. -/
theorem multidegreePart_empty_eq_bot (l : ℤ) {m : ℤ} (hm : m ≠ 0)
    (k : Fin (DecoratedSurface.empty r).numComponentsB → ℤ) :
    multidegreePart ((DecoratedSurface.empty r).sum (sphere r l)) (sphereMultidegree k m) = ⊥ := by
  refine multidegreePart_eq_bot_of_sum_ne_zero ?_
  show ∑ i : Fin ((DecoratedSurface.empty r).numComponentsB + 1), sphereMultidegree k m i ≠ 0
  rw [Fin.sum_univ_add]
  simp only [sphereMultidegree, Fin.append_left, Fin.append_right, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, one_smul]
  rw [Finset.sum_eq_zero fun i _ => i.elim0, zero_add]
  exact neg_ne_zero.2 hm

omit [NeZero r] in
/-- The exchange of the two middle summands, on the four summands. -/
theorem sumMiddleSwap_apply (S A T B : DecoratedSurface r) (s : S.surface.carrier)
    (a : A.surface.carrier) (t : T.surface.carrier) (b : B.surface.carrier) :
    sumMiddleSwap S A T B (Sum.inl (Sum.inl s)) = Sum.inl (Sum.inl s) ∧
      sumMiddleSwap S A T B (Sum.inl (Sum.inr a)) = Sum.inr (Sum.inl a) ∧
      sumMiddleSwap S A T B (Sum.inr (Sum.inl t)) = Sum.inl (Sum.inr t) ∧
      sumMiddleSwap S A T B (Sum.inr (Sum.inr b)) = Sum.inr (Sum.inr b) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The formula of the source on the generators: in the degree `m` the map `𝕍(M)` sends the
vector `[W]` to the vector of the gluing of `W` and `M ⊔ Id`, where `Id` is the identity
cylinder of the sphere `Ŝ_{-m}`. -/
theorem IsGradedStateMap.apply_mk {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
    {f : GradedStateSpace S ⟶ GradedStateSpace S'} (hf : IsGradedStateMap M f) (m : ℤ)
    {I : DecoratedCobordism (sphere r (-m)) (sphere r (-m))}
    {X : DecoratedCobordism (S.sum (sphere r (-m))) (S'.sum (sphere r (-m)))}
    (hI : I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞))
    (hX : M.IsDisjointUnion I X) {E : DecoratedSurface r} (hE : IsEmpty E.surface.carrier)
    (W : DecoratedCobordism E (S.sum (sphere r (-m))))
    {Y : DecoratedCobordism E (S'.sum (sphere r (-m)))} (hY : W.IsGluing X Y) :
    (f m).hom (StateSpace.of W) = StateSpace.of Y := by
  obtain ⟨g, hg, hfg⟩ := (hf m).2 I X hI hX
  rw [hfg]
  exact hg E W Y hY

/-- A decorated cobordism induces at most one morphism of graded vector spaces: in every degree
its disjoint union with an identity cylinder of the sphere glues with every decorated cobordism
from the empty surface. -/
theorem IsGradedStateMap.unique {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
    {f f' : GradedStateSpace S ⟶ GradedStateSpace S'}
    (hf : IsGradedStateMap M f) (hf' : IsGradedStateMap M f') : f = f' := by
  funext m
  obtain ⟨I, X, hI, hX⟩ := (hf m).1
  obtain ⟨g, hg, hfg⟩ := (hf m).2 I X hI hX
  obtain ⟨g', hg', hfg'⟩ := (hf' m).2 I X hI hX
  have e : g = g' := IsStateMap.unique (fun _ _ W => W.exists_isGluing X) hg hg'
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (hfg x).trans ((LinearMap.congr_fun e x).trans (hfg' x).symm)

/-- The map `𝕍(M)` is, in every degree `m`, a map `V` of a disjoint union `X` of `M` and an
identity cylinder `I` of the sphere `Ŝ_{-m}`, which exist: the condition of
`CGP.IsGradedStateMap` is not empty. -/
theorem IsGradedStateMap.exists_isStateMap {S S' : DecoratedSurface r}
    {M : DecoratedCobordism S S'} {f : GradedStateSpace S ⟶ GradedStateSpace S'}
    (hf : IsGradedStateMap M f) (m : ℤ) :
    ∃ (I : DecoratedCobordism (sphere r (-m)) (sphere r (-m)))
      (X : DecoratedCobordism (S.sum (sphere r (-m))) (S'.sum (sphere r (-m))))
      (g : StateSpace r (S.sum (sphere r (-m))) →ₗ[ℂ] StateSpace r (S'.sum (sphere r (-m)))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞) ∧
        M.IsDisjointUnion I X ∧ IsStateMap X g ∧
          ∀ x : StateSpace r (S.sum (sphere r (-m))), (f m).hom x = g x := by
  obtain ⟨I, X, hI, hX⟩ := (hf m).1
  obtain ⟨g, hg, hfg⟩ := (hf m).2 I X hI hX
  exact ⟨I, X, g, hI, hX, hg, hfg⟩

/-- Real example: the disjoint union which `CGP.IsGradedStateMap` asks for exists for every
decorated cobordism `M`: the identity cylinder `I` of the sphere `Ŝ_{-m}` exists and has a
disjoint union with `M`. -/
theorem exists_isMappingCylinder_isDisjointUnion {S S' : DecoratedSurface r}
    (M : DecoratedCobordism S S') (m : ℤ) :
    ∃ (I : DecoratedCobordism (sphere r (-m)) (sphere r (-m)))
      (X : DecoratedCobordism (S.sum (sphere r (-m))) (S'.sum (sphere r (-m)))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞) ∧
        M.IsDisjointUnion I X := by
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r (-m))
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion M I
  exact ⟨I, X, hI, hX⟩

/-- The decorated cobordism `Y` is a composite `(Id ⊔ P) ∘ R ∘ (M ⊔ M')` of the source's formula
for the map `P^⊔_{(k,l)}`: there are a disjoint union `X` of `M` and `M'`, a reordering cylinder
`R`, a gluing `W` of `X` and `R`, an identity cylinder `I` of `S ⊔ T`, a pants `P` from
`Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, and a disjoint union `Q` of `I` and `P`, such that `Y` is a gluing of `W`
and `Q`. -/
def IsPantsComposite {S T E E' : DecoratedSurface r} (k l j : ℤ) (h : j = k + l)
    (M : DecoratedCobordism E (S.sum (sphere r k)))
    (M' : DecoratedCobordism E' (T.sum (sphere r l)))
    (Y : DecoratedCobordism (E.sum E') ((S.sum T).sum (sphere r j))) : Prop :=
  ∃ (X : DecoratedCobordism (E.sum E') ((S.sum (sphere r k)).sum (T.sum (sphere r l))))
    (R : DecoratedCobordism ((S.sum (sphere r k)).sum (T.sum (sphere r l)))
      ((S.sum T).sum ((sphere r k).sum (sphere r l))))
    (W : DecoratedCobordism (E.sum E') ((S.sum T).sum ((sphere r k).sum (sphere r l))))
    (I : DecoratedCobordism (S.sum T) (S.sum T))
    (P : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j))
    (Q : DecoratedCobordism ((S.sum T).sum ((sphere r k).sum (sphere r l)))
      ((S.sum T).sum (sphere r j))),
    M.IsDisjointUnion M' X ∧
      R.IsMappingCylinder (sumMiddleSwap S (sphere r k) T (sphere r l)) ∧ X.IsGluing R W ∧
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) ∧
      P.IsPants k l j h ∧ I.IsDisjointUnion P Q ∧ W.IsGluing Q Y

/-- The map `𝕍` of an identity cylinder of `S` is, in the degree `m`, the map of the identity
cylinders of `S ⊔ Ŝ_{-m}`: it sends the vector `[W]` to the vector of the gluing of `W` and any
identity cylinder of `S ⊔ Ŝ_{-m}`.  Here `S` is any decorated surface: the identity cylinder of
the sphere and the disjoint union which the map is made of exist, since an identity cylinder of
`S ⊔ Ŝ_{-m}` is a disjoint union of the two identity cylinders. -/
theorem IsGradedStateMap.apply_mk_of_isMappingCylinder {S : DecoratedSurface r}
    {M : DecoratedCobordism S S} {f : GradedStateSpace S ⟶ GradedStateSpace S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (hf : IsGradedStateMap M f) (m : ℤ)
    {X : DecoratedCobordism (S.sum (sphere r (-m))) (S.sum (sphere r (-m)))}
    (hX : X.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (S.sum (sphere r (-m))).surface.carrier ∞))
    {E : DecoratedSurface r} (hE : IsEmpty E.surface.carrier)
    (W : DecoratedCobordism E (S.sum (sphere r (-m))))
    {Y : DecoratedCobordism E (S.sum (sphere r (-m)))} (hY : W.IsGluing X Y) :
    (f m).hom (StateSpace.of W) = StateSpace.of Y := by
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r (-m))
  exact hf.apply_mk m hI (hM.isDisjointUnion_refl hI hX) hE W hY

/-- The map `𝕍` of a mapping cylinder of a diffeomorphism `φ` from `S` to `S'` is, in the
degree `m`, the map of the mapping cylinders of `φ ⊔ id` from `S ⊔ Ŝ_{-m}` to `S' ⊔ Ŝ_{-m}`: a
mapping cylinder of `φ ⊔ id` is a disjoint union of the mapping cylinder of `φ` and the identity
cylinder of the sphere. -/
theorem IsGradedStateMap.apply_mk_of_isMappingCylinder_sumCongr {S S' : DecoratedSurface r}
    {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    {f : GradedStateSpace S ⟶ GradedStateSpace S'} (hM : M.IsMappingCylinder φ)
    (hf : IsGradedStateMap M f) (m : ℤ)
    {X : DecoratedCobordism (S.sum (sphere r (-m))) (S'.sum (sphere r (-m)))}
    (hX : X.IsMappingCylinder (ClosedOrientedManifold.sumCongr φ
      (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞)))
    {E : DecoratedSurface r} (hE : IsEmpty E.surface.carrier)
    (W : DecoratedCobordism E (S.sum (sphere r (-m))))
    {Y : DecoratedCobordism E (S'.sum (sphere r (-m)))} (hY : W.IsGluing X Y) :
    (f m).hom (StateSpace.of W) = StateSpace.of Y := by
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r (-m))
  exact hf.apply_mk m hI (hM.isDisjointUnion hI hX) hE W hY

/-- The formula of the source on the generators: the map `P^⊔_{(k,l)}` sends `[M] ⊗ [M']` to
the vector of every composite `(Id ⊔ P) ∘ R ∘ (M ⊔ M')`, where `R` is the reordering cylinder
and `P` the pants (`CGP.IsPantsComposite`). -/
theorem IsPantsProduct.apply_mk {S T : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p) {E E' : DecoratedSurface r}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (M : DecoratedCobordism E (S.sum (sphere r k)))
    (M' : DecoratedCobordism E' (T.sum (sphere r l)))
    {Y : DecoratedCobordism (E.sum E') ((S.sum T).sum (sphere r j))}
    (hY : IsPantsComposite k l j h M M' Y) :
    p (StateSpace.of M) (StateSpace.of M') = StateSpace.of Y := by
  obtain ⟨X, R, W, I, P, Q, hX, hR, hW, hI, hP, hQ, hY⟩ := hY
  obtain ⟨u, g₁, g₂, hu, -, hg₁, -, hg₂, hpu⟩ := hp
  rw [hpu, hu E E' M M' X hX, hg₁ R hR (E.sum E') X W hW, hg₂ I P Q hI hP hQ (E.sum E') W Y hY]

/-- The map `P^⊔_{(k,l)}` is made with pants: a pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j` and a
reordering cylinder exist. -/
theorem IsPantsProduct.exists_isPants {S T : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p) :
    (∃ P : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j), P.IsPants k l j h) ∧
      ∃ R : DecoratedCobordism ((S.sum (sphere r k)).sum (T.sum (sphere r l)))
        ((S.sum T).sum ((sphere r k).sum (sphere r l))),
        R.IsMappingCylinder (sumMiddleSwap S (sphere r k) T (sphere r l)) := by
  obtain ⟨u, g₁, g₂, -, hR, -, ⟨I, P, X, -, hP, -⟩, -⟩ := hp
  exact ⟨⟨P, hP⟩, hR⟩

/-- The last map of `P^⊔_{(k,l)}` is the map `V` of a disjoint union of an identity cylinder of
`S ⊔ T` and a pants, which exist: the condition of `CGP.IsPantsProduct` on it is not empty. -/
theorem IsPantsProduct.exists_isDisjointUnion {S T : DecoratedSurface r} {k l j : ℤ}
    {h : j = k + l}
    {p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p) :
    ∃ (I : DecoratedCobordism (S.sum T) (S.sum T))
      (P : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j))
      (X : DecoratedCobordism ((S.sum T).sum ((sphere r k).sum (sphere r l)))
        ((S.sum T).sum (sphere r j)))
      (g : StateSpace r ((S.sum T).sum ((sphere r k).sum (sphere r l))) →ₗ[ℂ]
        StateSpace r ((S.sum T).sum (sphere r j))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) ∧
        P.IsPants k l j h ∧ I.IsDisjointUnion P X ∧ IsStateMap X g := by
  obtain ⟨u, g₁, g₂, -, -, -, ⟨I, P, X, hI, hP, hX⟩, hg₂, -⟩ := hp
  exact ⟨I, P, X, g₂, hI, hP, hX, hg₂ I P X hI hP hX⟩

/-- Real example: the disjoint union which `CGP.IsPantsProduct` asks for exists for any two
decorated surfaces as soon as the pants does: every pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j` has a
disjoint union with an identity cylinder of `S ⊔ T`. -/
theorem exists_isDisjointUnion_isPants_iff (S T : DecoratedSurface r) (k l j : ℤ)
    (h : j = k + l) :
    (∃ (I : DecoratedCobordism (S.sum T) (S.sum T))
        (P : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j))
        (X : DecoratedCobordism ((S.sum T).sum ((sphere r k).sum (sphere r l)))
          ((S.sum T).sum (sphere r j))),
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) ∧
          P.IsPants k l j h ∧ I.IsDisjointUnion P X) ↔
      ∃ P : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j),
        P.IsPants k l j h := by
  constructor
  · rintro ⟨I, P, X, -, hP, -⟩
    exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (S.sum T)
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion I P
    exact ⟨I, P, X, hI, hP, hX⟩

/-- There is at most one map `P^⊔_{(k,l)}`: the union map is determined on the generators, and
the other two factors are the maps `V` of a reordering cylinder and of a disjoint union of an
identity cylinder and a pants, which can be glued to every decorated cobordism. -/
theorem IsPantsProduct.unique {S T : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {p p' : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p) (hp' : IsPantsProduct S T k l j h p') : p = p' := by
  obtain ⟨u, g₁, g₂, hu, ⟨R, hR⟩, hg₁, ⟨I, P, X, hI, hP, hX⟩, hg₂, hpe⟩ := hp
  obtain ⟨u', g₁', g₂', hu', -, hg₁', -, hg₂', hpe'⟩ := hp'
  have e : u = u' := IsUnionMap.unique hu hu'
  have e₁ : g₁ = g₁' := IsStateMap.unique
    (fun _ _ W => DecoratedCobordism.exists_isGluing W R) (hg₁ R hR) (hg₁' R hR)
  have e₂ : g₂ = g₂' := IsStateMap.unique
    (fun _ _ W => DecoratedCobordism.exists_isGluing W X) (hg₂ I P X hI hP hX)
    (hg₂' I P X hI hP hX)
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [hpe, hpe', e, e₁, e₂]

/-- On the summand `𝕍^m(S) ⊗ 𝕍^n(T)` the map `P^⊔` is a map `P^⊔_{(-m,-n)}`, with values in
`𝕍^{m+n}(S ⊔ T)`: the degrees add. -/
theorem IsTensorMap.exists_isPantsProduct {S T : DecoratedSurface r}
    {f : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (hf : IsTensorMap S T f) (m n : ℤ) :
    ∃ p : StateSpace r (S.sum (sphere r (-m))) →ₗ[ℂ] StateSpace r (T.sum (sphere r (-n))) →ₗ[ℂ]
        StateSpace r ((S.sum T).sum (sphere r (-(m + n)))),
      IsPantsProduct S T (-m) (-n) (-(m + n)) (neg_add m n) p ∧
      ∀ (x : StateSpace r (S.sum (sphere r (-m)))) (y : StateSpace r (T.sum (sphere r (-n)))),
        (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n (m + n)
          rfl ≫ f (m + n)).hom (x ⊗ₜ[ULift.{1} ℂ] y) = p x y :=
  hf m n (m + n) rfl

/-- The formula of the source on the generators: on `[M] ⊗ [M']`, for `[M]` of degree `m` and
`[M']` of degree `n`, the map `P^⊔` takes the value `[(Id ⊔ P) ∘ R ∘ (M ⊔ M')]` in the degree
`m + n`, where `R` is the reordering cylinder and `P` the pants from `Ŝ_{-m} ⊔ Ŝ_{-n}` to
`Ŝ_{-(m+n)}` (`CGP.IsPantsComposite`). -/
theorem IsTensorMap.apply_mk {S T : DecoratedSurface r}
    {f : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (hf : IsTensorMap S T f) (m n : ℤ) {E E' : DecoratedSurface r}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (M : DecoratedCobordism E (S.sum (sphere r (-m))))
    (M' : DecoratedCobordism E' (T.sum (sphere r (-n))))
    {Y : DecoratedCobordism (E.sum E') ((S.sum T).sum (sphere r (-(m + n))))}
    (hY : IsPantsComposite (-m) (-n) (-(m + n)) (neg_add m n) M M' Y) :
    (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n (m + n)
      rfl ≫ f (m + n)).hom (StateSpace.of M ⊗ₜ[ULift.{1} ℂ] StateSpace.of M') =
        StateSpace.of Y := by
  obtain ⟨p, hp, hfp⟩ := hf.exists_isPantsProduct m n
  rw [hfp]
  exact hp.apply_mk M M' hY

/-- There is at most one map `P^⊔`: there is at most one map `P^⊔_{(k,l)}`, and the summands
`𝕍^m(S) ⊗ 𝕍^n(T)` span the graded tensor product. -/
theorem IsTensorMap.unique {S T : DecoratedSurface r}
    {f f' : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (hf : IsTensorMap S T f) (hf' : IsTensorMap S T f') : f = f' := by
  funext j
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun m n h => ?_
  obtain ⟨p, hp, hfp⟩ := hf m n j h
  obtain ⟨p', hp', hfp'⟩ := hf' m n j h
  have e : p = p' := IsPantsProduct.unique hp hp'
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  exact (hfp x y).trans ((LinearMap.congr_fun (LinearMap.congr_fun e x) y).trans (hfp' x y).symm)

/-- In every degree the map `𝕍(M)` is one linear map, the map `V` of every disjoint union of
`M` and an identity cylinder of the sphere. -/
theorem IsGradedStateMap.exists_forall_isStateMap {S S' : DecoratedSurface r}
    {M : DecoratedCobordism S S'} {f : GradedStateSpace S ⟶ GradedStateSpace S'}
    (hf : IsGradedStateMap M f) (m : ℤ) :
    ∃ F : StateSpace r (S.sum (sphere r (sphereIndex m))) →ₗ[ℂ]
        StateSpace r (S'.sum (sphere r (sphereIndex m))),
      (∀ I X, I.IsMappingCylinder
          (Diffeomorph.refl (𝓡 2) (sphere r (sphereIndex m)).surface.carrier ∞) →
        M.IsDisjointUnion I X → IsStateMap X F) ∧
      ∀ x : StateSpace r (S.sum (sphere r (sphereIndex m))), (f m).hom x = F x := by
  obtain ⟨I, X, hI, hX⟩ := (hf m).1
  obtain ⟨F, -, hfF⟩ := (hf m).2 I X hI hX
  refine ⟨F, fun I' X' hI' hX' => ?_, hfF⟩
  obtain ⟨F', hF', hfF'⟩ := (hf m).2 I' X' hI' hX'
  rwa [show F = F' from LinearMap.ext fun x => (hfF x).symm.trans (hfF' x)]

/-- Equation (21) of the source, for all decorated surfaces: `P^⊔` is natural,
`𝕍(M ⊔ M') ∘ P^⊔ = P^⊔ ∘ (𝕍(M) ⊗ 𝕍(M'))`. -/
theorem IsTensorMap.naturality {S S' T T' : DecoratedSurface r}
    {a : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (ha : IsTensorMap S T a)
    {a' : GradedStateSpace S' ⊗ GradedStateSpace T' ⟶ GradedStateSpace (S'.sum T')}
    (ha' : IsTensorMap S' T' a') {M : DecoratedCobordism S S'} {M' : DecoratedCobordism T T'}
    {MM : DecoratedCobordism (S.sum T) (S'.sum T')} (hMM : M.IsDisjointUnion M' MM)
    {f : GradedStateSpace S ⟶ GradedStateSpace S'} (hf : IsGradedStateMap M f)
    {g : GradedStateSpace T ⟶ GradedStateSpace T'} (hg : IsGradedStateMap M' g)
    {h : GradedStateSpace (S.sum T) ⟶ GradedStateSpace (S'.sum T')}
    (hh : IsGradedStateMap MM h) : a ≫ h = (f ⊗ₘ g) ≫ a' := by
  funext j
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun m n hmn => ?_
  obtain ⟨p, hp, hap⟩ := ha m n j hmn
  obtain ⟨p', hp', hap'⟩ := ha' m n j hmn
  obtain ⟨F, hF, hfF⟩ := hf.exists_forall_isStateMap m
  obtain ⟨G, hG, hgG⟩ := hg.exists_forall_isStateMap n
  obtain ⟨H, hH, hhH⟩ := hh.exists_forall_isStateMap j
  show _ ≫ a j ≫ h j = _ ≫ GradedObject.Monoidal.tensorHom f g j ≫ a' j
  rw [← Category.assoc, ← Category.assoc, GradedObject.Monoidal.ι_tensorHom, Category.assoc]
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  refine (congrArg (h j).hom (hap x y)).trans ((hhH _).trans
    ((hp.naturality hp' hMM hF hG hH x y).trans ?_))
  refine ((hap' _ _).trans ?_).symm
  exact congrArg₂ (fun u v => p' u v) (hfF x) (hgG y)

/-- The unit map is made with the unit ball, which exists, and sends `1` to the vector of the
disjoint union of an identity cylinder of the empty surface and a unit ball. -/
theorem IsUnitMap.apply_one
    {e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r)} (he : IsUnitMap e)
    {I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    {X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (sphere r 0))}
    (hI : I.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞))
    (hB : B.IsUnitBall) (hX : I.IsDisjointUnion B X) :
    ((GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv ≫
      e 0).hom (1 : ULift.{1} ℂ) = StateSpace.of X :=
  he.2 I B X hI hB hX

/-- Real example: the disjoint union in the unit map exists: for a unit map `e` there are an
identity cylinder `I` of the empty surface, a unit ball `B` and a disjoint union `X` of the two,
and `e` sends `1` to the vector of `X`. -/
theorem IsUnitMap.exists_apply_one
    {e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r)} (he : IsUnitMap e) :
    ∃ (I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
      (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((DecoratedSurface.empty r).sum (sphere r 0))),
      I.IsMappingCylinder
          (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞) ∧
        B.IsUnitBall ∧ I.IsDisjointUnion B X ∧
          ((GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv ≫
            e 0).hom (1 : ULift.{1} ℂ) = StateSpace.of X := by
  obtain ⟨B, hB⟩ := he.1
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  have hIe : IsEmpty I.toBordismB.carrier := hI.isEmpty
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion_of_isEmpty I B
  exact ⟨I, B, X, hI, hB, hX, he.2 I B X hI hB hX⟩

/-! ### Identity and degree cylinders -/

/-- The functor law of the identity: the map `𝕍` of an identity cylinder of `S` is the identity
of `𝕍(S)`.  An identity cylinder of `S ⊔ Ŝ_{-m}` is a right unit for gluing, and is a disjoint
union of the identity cylinders of `S` and of the sphere. -/
theorem IsGradedStateMap.eq_id {S : DecoratedSurface r} {M : DecoratedCobordism S S}
    {f : GradedStateSpace S ⟶ GradedStateSpace S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (hf : IsGradedStateMap M f) : f = 𝟙 (GradedStateSpace S) := by
  funext m
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r (-m))
  obtain ⟨X, hX, hglue⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (S.sum (sphere r (-m)))
  obtain ⟨g, hg, hfg⟩ := (hf m).2 I X hI (hM.isDisjointUnion_refl hI hX)
  have e : g = LinearMap.id := by
    refine LinearMap.ext_on (StateSpace.span_of _) ?_
    rintro _ ⟨E, hE, W, rfl⟩
    exact @hg E hE W W (hglue E W)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (hfg x).trans (LinearMap.congr_fun e x)

/-- Real example on every surface: the identity of `𝕍(S)` is the map `𝕍` of every identity
cylinder of `S`.  All the disjoint unions of it and an identity cylinder of the sphere are
identified with an identity cylinder of `S ⊔ Ŝ_{-m}`, and two gluings are diffeomorphic. -/
theorem isGradedStateMap_id {S : DecoratedSurface r} {M : DecoratedCobordism S S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    IsGradedStateMap M (𝟙 (GradedStateSpace S)) := fun m => by
  refine ⟨exists_isMappingCylinder_isDisjointUnion M m,
    fun I X hI hX => ⟨LinearMap.id, fun E _ W Y hY => ?_, fun x => rfl⟩⟩
  obtain ⟨X₀, hX₀, hglue⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (S.sum (sphere r (-m)))
  exact StateSpace.of_eq_of_isDiffeomorphic
    ((hglue E W).isDiffeomorphic (hY.congr_isDisjointUnion hX (hM.isDisjointUnion_refl hI hX₀)))

/-- The map `𝕍` of an identity cylinder is the identity and no other morphism. -/
theorem isGradedStateMap_iff_eq_id {S : DecoratedSurface r} {M : DecoratedCobordism S S}
    {f : GradedStateSpace S ⟶ GradedStateSpace S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    IsGradedStateMap M f ↔ f = 𝟙 (GradedStateSpace S) :=
  ⟨fun hf => hf.eq_id hM, fun hf => hf ▸ isGradedStateMap_id hM⟩

/-- A constructed example on every surface: there is an identity cylinder of `S`, and it carries
one graded map, the identity of `𝕍(S)`. -/
theorem exists_isGradedStateMap_id (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S,
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
        IsGradedStateMap M (𝟙 (GradedStateSpace S)) ∧
          ∀ f, IsGradedStateMap M f → f = 𝟙 (GradedStateSpace S) := by
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  exact ⟨M, hM, isGradedStateMap_id hM, fun f hf => hf.eq_id hM⟩

/-- A real example which is not an identity: every class `φ` of every surface has a decorated
cobordism, an identity cylinder shifted along its incoming end, whose map `V` is that of
`Id_S^φ`; it has a map `𝕍`, in the degree `m` the map of the class `(φ, 0)` of `S ⊔ Ŝ_{-m}`, and
no other, and this map is `q ^ (-2 r' φ(k))` on the part of the multidegree `k`. -/
theorem exists_isGradedStateMap_degreeMap (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ) :
    ∃ (M : DecoratedCobordism S S) (f : GradedStateSpace S ⟶ GradedStateSpace S),
      IsStateMap M (StateSpace.degreeMap S fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
        IsGradedStateMap M f ∧ (∀ g, IsGradedStateMap M g → g = f) ∧
          ∀ (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m),
            ∀ x ∈ gradedMultidegreePart S k m hm, (f m).hom x = multidegreeScalar r k φ • x := by
  set φ' := fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) with hφ'
  obtain ⟨I₀, hI₀, hglue₀⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right S
  choose J hJ hglue using fun m : ℤ =>
    DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (S.sum (sphere r (-m)))
  let ψ : (m : ℤ) → Fin (S.sum (sphere r (-m))).numComponentsB →
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    fun m => Fin.append φ' fun _ : Fin (sphere r (-m)).numComponentsB => 0
  have hu : ∀ m (I : DecoratedCobordism (sphere r (-m)) (sphere r (-m))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞) →
      (I₀.inShift (-φ')).IsDisjointUnion I ((J m).inShift (-ψ m)) := fun m I hI => by
    have h := (hI₀.isDisjointUnion_refl hI (hJ m)).inShift_append (-φ') 0
    rw [DecoratedCobordism.inShift_zero] at h
    have e : -ψ m =
        Fin.append (-φ') (0 : Fin (sphere r (-m)).numComponentsB → _) := funext fun i => by
      show -(Fin.append φ' (fun _ => 0) i) = _
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Fin.append_left, Pi.neg_apply]
      · rw [Fin.append_right, Fin.append_right, Pi.zero_apply, neg_zero]
    exact e ▸ h
  have hg : ∀ m (E : DecoratedSurface r) (W : DecoratedCobordism E (S.sum (sphere r (-m)))),
      W.IsGluing ((J m).inShift (-ψ m)) (W.degreeShift (ψ m)) := fun m E W =>
    ((J m).isGluing_degreeShift_iff (ψ m)).1 (hglue m E (W.degreeShift (ψ m)))
  let f : GradedStateSpace S ⟶ GradedStateSpace S := fun m => ModuleCat.ofHom
    { toFun := fun x => StateSpace.degreeMap _ (ψ m) x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => map_smul (StateSpace.degreeMap _ (ψ m)) c.down x }
  have hf : IsGradedStateMap (I₀.inShift (-φ')) f := fun m => by
    refine ⟨exists_isMappingCylinder_isDisjointUnion _ m, fun I X hI hX =>
      ⟨StateSpace.degreeMap _ (ψ m), fun E _ W Y hY => ?_, fun x => rfl⟩⟩
    rw [StateSpace.degreeMap_mk]
    exact StateSpace.of_eq_of_isDiffeomorphic
      ((hg m E W).isDiffeomorphic (hY.congr_isDisjointUnion hX (hu m I hI)))
  refine ⟨I₀.inShift (-φ'), f, fun E _ W X hX => ?_, hf, fun g h => ?_, fun k m hm x hx => ?_⟩
  · rw [StateSpace.degreeMap_mk]
    exact StateSpace.of_eq_of_isDiffeomorphic
      (((I₀.isGluing_degreeShift_iff φ').1 (hglue₀ E (W.degreeShift φ'))).isDiffeomorphic hX)
  · exact h.unique hf
  · have e : (fun i => ((Fin.append φ (fun _ : Fin (sphere r (-m)).numComponentsB => (0 : ℂ)) i : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) = ψ m := funext fun i => by
      show _ = Fin.append φ' (fun _ => 0) i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]; rfl
    have e' : multidegreeScalar r (sphereMultidegree k m)
        (Fin.append φ fun _ : Fin 1 => (0 : ℂ)) = multidegreeScalar r k φ := by
      simp [multidegreeScalar, sphereMultidegree, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right]
    have h := (mem_multidegreePart_iff (S.sum (sphere r (-m))) (sphereMultidegree k m) x).1 hx
      (Fin.append φ fun _ : Fin (sphere r (-m)).numComponentsB => (0 : ℂ))
    have hc := congrArg (fun z => StateSpace.degreeMap (S.sum (sphere r (-m))) z x) e
    exact (hc.symm.trans h).trans (by rw [← e']; rfl)

/-- Something that fails: the zero morphism is not `𝕍` of an identity cylinder of `S`, as soon as
one of the vector spaces `𝕍^m(S)` is not zero. -/
theorem not_isGradedStateMap_zero {S : DecoratedSurface r} {M : DecoratedCobordism S S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) {m : ℤ}
    (hm : Nontrivial (StateSpace r (S.sum (sphere r (-m))))) :
    ¬ IsGradedStateMap M (fun _ => 0) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : StateSpace r (S.sum (sphere r (-m))))
  exact hx (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun (h.eq_id hM) m)) x).symm

/-- The formula of the source for `V(Id_S^φ)`: every class `φ` has a degree cylinder whose map
`V` is `StateSpace.degreeMap S φ` and no other map, so that the eigenvectors of
`CGP.multidegreePart` are those of the maps `V` of degree cylinders. -/
theorem exists_isDegreeCylinder_forall_eq_degreeMap (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ C : DecoratedCobordism S S, C.IsDegreeCylinder φ ∧
      IsStateMap C (StateSpace.degreeMap S φ) ∧
      ∀ g : StateSpace r S →ₗ[ℂ] StateSpace r S, IsStateMap C g →
        g = StateSpace.degreeMap S φ := by
  obtain ⟨C, hC, hglue⟩ := DecoratedCobordism.exists_isDegreeCylinder_isGluing S φ
  have hmap : IsStateMap C (StateSpace.degreeMap S φ) := fun E _ W X hX =>
    (StateSpace.degreeMap_mk φ W).trans
      (StateSpace.of_eq_of_isDiffeomorphic ((hglue E W).isDiffeomorphic hX))
  exact ⟨C, hC, hmap, fun g hg => IsStateMap.unique (fun E _ W => ⟨_, hglue E W⟩) hg hmap⟩

/-- On the vectors of the multidegree `k` a map `V` of the degree cylinder of `φ` is
multiplication by `q ^ (-2 r' φ(k))`. -/
theorem exists_isDegreeCylinder_apply_eq_smul {S : DecoratedSurface r}
    {k : Fin S.numComponentsB → ℤ} {v : StateSpace r S} (hv : v ∈ multidegreePart S k)
    (φ : Fin S.numComponentsB → ℂ) :
    ∃ C : DecoratedCobordism S S,
      C.IsDegreeCylinder (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      ∀ g : StateSpace r S →ₗ[ℂ] StateSpace r S, IsStateMap C g →
        g v = qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * ∑ i, k i * φ i) • v := by
  obtain ⟨C, hC, -, h⟩ := exists_isDegreeCylinder_forall_eq_degreeMap S
    fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  refine ⟨C, hC, fun g hg => ?_⟩
  rw [h g hg]
  exact (mem_multidegreePart_iff S k v).1 hv φ

/-- Outside the source's range, for `r = 1` and for `4 ∣ r`, the graded vector space is zero. -/
theorem subsingleton_gradedStateSpace (h : r < 2 ∨ 4 ∣ r) (S : DecoratedSurface r) (m : ℤ) :
    Subsingleton (GradedStateSpace S m) :=
  h.elim (fun hr => StateSpace.subsingleton_of_lt_two hr _)
    (fun h4 => StateSpace.subsingleton_of_four_dvd h4 _)

/-- A surface with a marked point coloured by the zero module has the zero graded vector space: the
surface, and not only the added sphere, enters every degree. -/
theorem subsingleton_gradedStateSpace_of_isZero_colour {S : DecoratedSurface r}
    {p : MarkedPoint r S.surface} (hp : p ∈ S.marks) (h0 : Limits.IsZero p.colour) (m : ℤ) :
    Subsingleton (GradedStateSpace S m) :=
  StateSpace.subsingleton_of_isZero_colour (S := S.sum (sphere r (-m))) (p := p.inl)
    (Or.inl ⟨p, hp, rfl⟩) h0

/-- A surface with points and a zero graded vector space: the sphere with two marked points
coloured by the zero module. -/
theorem exists_subsingleton_gradedStateSpace :
    ∃ S : DecoratedSurface r, S.marks.Nonempty ∧ ∀ m : ℤ, Subsingleton (GradedStateSpace S m) := by
  have hZ : QuantumGroup.UnrolledSl2.isWeightModule r
      (Hopf.FDRep.zeroRep ℂ (QuantumGroup.UnrolledSl2 ℂ (rootQ r))) := by
    have : Subsingleton (Hopf.FDRep.zeroRep ℂ (QuantumGroup.UnrolledSl2 ℂ (rootQ r))).V :=
      inferInstanceAs (Subsingleton PUnit)
    refine ⟨Subsingleton.elim _ _, fun μ v _ => Subsingleton.elim (α := PUnit) _ _,
      LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _,
      LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _⟩
  let Z : WeightModuleB r := ⟨_, hZ⟩
  have hd : WeightModuleB.hasDegree r 0 Z := fun μ h => by
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have : Subsingleton Z.obj.V := inferInstanceAs (Subsingleton PUnit)
    exact absurd (Subsingleton.elim v 0) hv.2
  have h0 : Limits.IsZero Z := by
    rw [Limits.IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ (Hopf.FDRep.isZero_zeroRep.eq_of_src (Y := Z.obj) _ _)
  exact ⟨twoPointSphere Z 0 hd, ⟨_, Or.inl rfl⟩, fun m =>
    subsingleton_gradedStateSpace_of_isZero_colour (Or.inl rfl) h0 m⟩

/-! ### The unit map -/

/-- Real example: the data of the unit map exist at every level: an identity cylinder of the
empty surface, a unit ball and a disjoint union of the two. -/
theorem exists_isUnitBall_isDisjointUnion :
    ∃ (I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
      (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((DecoratedSurface.empty r).sum (sphere r 0))),
      I.IsMappingCylinder
          (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞) ∧
        B.IsUnitBall ∧ I.IsDisjointUnion B X := by
  obtain ⟨B, hB⟩ := PantsSanity.exists_isUnitBall (r := r)
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  have hIe : IsEmpty I.toBordismB.carrier := hI.isEmpty
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion_of_isEmpty I B
  exact ⟨I, B, X, hI, hB, hX⟩

/-- There is at most one unit map: it is determined by the value at `1`, and it has nowhere to
go from the other degrees, where the unit is zero. -/
theorem IsUnitMap.unique
    {e e' : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r)} (he : IsUnitMap e) (he' : IsUnitMap e') :
    e = e' := by
  funext n
  by_cases hn : n = 0
  · subst hn
    obtain ⟨I, B, X, hI, hB, hX⟩ := exists_isUnitBall_isDisjointUnion (r := r)
    rw [← cancel_epi (GradedObject.Monoidal.tensorUnit₀ (I := ℤ)
      (C := ModuleCat.{1} (ULift.{1} ℂ))).inv]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact (he.apply_one hI hB hX).trans (he'.apply_one hI hB hX).symm
  · exact (GradedObject.Monoidal.isInitialTensorUnitApply
      (C := ModuleCat.{1} (ULift.{1} ℂ)) n hn).hom_ext _ _

/-- The choices in the value of the unit map do not matter: the disjoint unions of identity
cylinders of the empty surface and unit balls have one vector. -/
theorem mk_eq_mk_of_isUnitBall
    {I I' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {B B' : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    {X X' : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (sphere r 0))}
    (hI : I.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞))
    (hI' : I'.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞))
    (hB : B.IsUnitBall) (hB' : B'.IsUnitBall) (hX : I.IsDisjointUnion B X)
    (hX' : I'.IsDisjointUnion B' X') : StateSpace.of X = StateSpace.of X' := by
  exact StateSpace.of_eq_of_isDiffeomorphic (hX.isDiffeomorphic_of_isDiffeomorphic hX'
    (hI.isDiffeomorphic hI') (hB.isDiffeomorphic hB'))

/-- Real example: the unit map exists at every level. -/
theorem exists_isUnitMap :
    ∃ e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r), IsUnitMap e := by
  obtain ⟨I, B, X, hI, hB, hX⟩ := exists_isUnitBall_isDisjointUnion (r := r)
  have f : ∀ n : ℤ, n ≠ 0 → ((𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)))) n ⟶
      GradedStateSpace (DecoratedSurface.empty r) n) := fun n hn =>
    (GradedObject.Monoidal.isInitialTensorUnitApply
      (C := ModuleCat.{1} (ULift.{1} ℂ)) n hn).to _
  let g : ModuleCat.of (ULift.{1} ℂ) (ULift.{1} ℂ) ⟶
      GradedStateSpace (DecoratedSurface.empty r) 0 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ULift.{1} ℂ) _ (StateSpace.of X))
  let e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r) := fun n =>
    if hn : n = 0 then
      eqToHom (congrArg _ hn) ≫ (GradedObject.Monoidal.tensorUnit₀ (I := ℤ)
        (C := ModuleCat.{1} (ULift.{1} ℂ))).hom ≫ g ≫ eqToHom (congrArg _ hn.symm)
    else f n hn
  refine ⟨e, ⟨B, hB⟩, fun I' B' X' hI' hB' hX' => ?_⟩
  have he : (GradedObject.Monoidal.tensorUnit₀ (I := ℤ)
      (C := ModuleCat.{1} (ULift.{1} ℂ))).inv ≫ e 0 = g := by
    simp [e]
  rw [he, ← mk_eq_mk_of_isUnitBall hI hI' hB hB' hX hX']
  exact one_smul _ _

/-- Something that fails: a morphism which sends `1` to another vector than that of the union
of the identity cylinder and the unit ball is not the unit map. -/
theorem not_isUnitMap_of_ne
    {e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r)}
    (hne : ∀ (B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
      (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((DecoratedSurface.empty r).sum (sphere r 0))), B.IsUnitBall →
      ((GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv ≫
        e 0).hom (1 : ULift.{1} ℂ) ≠ StateSpace.of X) : ¬ IsUnitMap e := fun he => by
  obtain ⟨I, B, X, hI, hB, hX⟩ := exists_isUnitBall_isDisjointUnion (r := r)
  exact hne B X hB (he.apply_one hI hB hX)

/-! ### Vectors which are not zero -/

/-- A real value: at the odd levels `r ≥ 2` the vector of a disjoint union of an identity cylinder
of the empty surface and a unit ball is not zero, as a unit ball glues with the unit ball read
backwards to the 3-sphere with an unknot coloured by `V_0`, whose value is `η d(0) ≠ 0`. -/
theorem mk_ne_zero_of_isUnitBall (hr : Odd r) (hr2 : 2 ≤ r)
    {I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    {X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (sphere r 0))}
    (hI : I.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞))
    (hB : B.IsUnitBall) (hX : I.IsDisjointUnion B X) : StateSpace.of X ≠ 0 := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have h4 : ¬ 4 ∣ r := fun h =>
    Nat.not_even_iff_odd.2 hr (even_iff_two_dvd.2 ((dvd_trans ⟨2, rfl⟩ h)))
  obtain ⟨B', N, Z, v, hZ, hv, hv0⟩ := UnitBall.exists_isGluing_isValue_ne_zero hr hr2
  have hIe : IsEmpty I.toBordismB.carrier := hI.isEmpty
  have hIw : I.weight = 0 := by
    obtain ⟨ψ, -, -, -, hw⟩ := hI
    exact hw
  obtain ⟨Y, hY, hY0⟩ :=
    StateSpace.exists_isDisjointUnion_mk_ne_zero_of_isEmpty hr2 h4 hZ hv hv0 hIw
  rwa [mk_eq_mk_of_isUnitBall hI hI hB (PantsSanity.isUnitBall_cobordism B') hX hY]

/-- A value: at the odd levels `r ≥ 2` the unit map sends `1` to a vector which is not zero. -/
theorem IsUnitMap.apply_one_ne_zero (hr : Odd r) (hr2 : 2 ≤ r)
    {e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r)} (he : IsUnitMap e) :
    ((GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv ≫
      e 0).hom (1 : ULift.{1} ℂ) ≠ (0 : StateSpace r _) := by
  obtain ⟨I, B, X, hI, hB, hX, h⟩ := he.exists_apply_one
  rw [h]
  exact mk_ne_zero_of_isUnitBall hr hr2 hI hB hX

/-- A value: at the odd levels `r ≥ 2` the pairing with the unit ball read backwards beside the
empty surface takes the value `η d(0)` on the vector to which the unit map sends `1`: the two
balls make the 3-sphere with an unknot coloured by `V_0`. -/
theorem IsUnitMap.exists_pairing_apply_one (hr : Odd r) (hr2 : 2 ≤ r)
    {e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r)} (he : IsUnitMap e) :
    ∃ (B : UnitBall.Model)
      (N : DecoratedCobordism ((DecoratedSurface.empty r).sum (sphere r 0))
        ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)))
      (z : Filling ((DecoratedSurface.empty r).sum (sphere r 0)) → ℂ)
      (φ : StateSpace r ((DecoratedSurface.empty r).sum (sphere r 0)) →ₗ[ℂ] ℂ),
      (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty r) (DecoratedSurface.empty r)
        0).IsDisjointUnion (B.coCobordism r hr 0) N ∧
      IsPairing N z ∧
      (∀ (E : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
        (M : DecoratedCobordism E ((DecoratedSurface.empty r).sum (sphere r 0))),
          φ (StateSpace.of M) = z ⟨⟨E, inferInstance⟩, M⟩) ∧
      φ (((GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv ≫
        e 0).hom (1 : ULift.{1} ℂ)) = eta r * modifiedDim r 0 := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have h4 : ¬ 4 ∣ r := fun h =>
    Nat.not_even_iff_odd.2 hr (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h))
  obtain ⟨B, hB⟩ := UnitBall.exists_isGluing_coCobordism hr
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  have hIe : IsEmpty I.toBordismB.carrier := hI.isEmpty
  have hIw : I.weight = 0 := by
    obtain ⟨ψ, -, -, -, hw⟩ := id hI
    exact hw
  obtain ⟨Y, N, Z, hY, hN, hglue, hval⟩ :=
    StateSpace.exists_isDisjointUnion_isGluing_isValue_of_isEmpty hr2 h4 hB
      (UnitBall.isValue_circleCobordism hr hr2) hIw
  obtain ⟨z, hz, hz₀⟩ := StateSpace.exists_isPairing_eq N ⟨⟨_, inferInstance⟩, Y⟩
    ⟨Y, Z, DecoratedCobordism.IsDiffeomorphic.refl Y, hglue, hval⟩
  obtain ⟨φ, hφ⟩ := StateSpace.exists_pairing inferInstance N z hz
  refine ⟨B, N, z, φ, hN, hz, fun E _ M => hφ E inferInstance M, ?_⟩
  exact (congrArg φ (he.apply_one hI (PantsSanity.isUnitBall_cobordism B) hY)).trans
    ((hφ _ inferInstance Y).trans hz₀)

/-- Something that fails: at the odd levels `r ≥ 2` the zero morphism is not the unit map. -/
theorem not_isUnitMap_zero (hr : Odd r) (hr2 : 2 ≤ r) :
    ¬ IsUnitMap (r := r) (fun _ => 0) := fun h => by
  refine h.apply_one_ne_zero hr hr2 ?_
  simp
  rfl

/-- Proposition 4.28 (1) in the degree `m` of `𝕍(S)`: no vector of `V(S ⊔ Ŝ_{-m})` has the
multidegree `(k, -m)` unless `|k| = m`. -/
theorem multidegreePart_sphereMultidegree_eq_bot (S : DecoratedSurface r)
    (k : Fin S.numComponentsB → ℤ) {m : ℤ} (hk : ∑ i, k i ≠ m) :
    multidegreePart (S.sum (sphere r (-m))) (sphereMultidegree k m) = ⊥ := by
  refine multidegreePart_eq_bot_of_sum_ne_zero ?_
  show ∑ i : Fin (S.numComponentsB + 1), sphereMultidegree k m i ≠ 0
  rw [Fin.sum_univ_add]
  simpa [sphereMultidegree, Fin.append_left, Fin.append_right, ← sub_eq_add_neg, sub_eq_zero]
    using hk

/-- The parts of the multidegrees `k` with `|k| = m` of `𝕍(S)` are independent in the degree
`m`: their sum is direct. -/
theorem iSupIndep_gradedMultidegreePart (S : DecoratedSurface r) (m : ℤ) :
    iSupIndep fun k : {k : Fin S.numComponentsB → ℤ // ∑ i, k i = m} =>
      gradedMultidegreePart S k.1 m k.2 :=
  (iSupIndep_multidegreePart (S.sum (sphere r (-m)))).comp (f := fun k :
      {k : Fin S.numComponentsB → ℤ // ∑ i, k i = m} => sphereMultidegree k.1 m) fun k k' h =>
    Subtype.ext <| funext fun i => by
      simpa [sphereMultidegree] using congrFun h (Fin.castAdd 1 i)

/-- A value: for the empty surface the decomposition of the degree `0` holds: the parts of the
multidegrees `k` with `|k| = 0` span it. -/
theorem iSup_gradedMultidegreePart_empty :
    ⨆ k : {k : Fin (DecoratedSurface.empty r).numComponentsB → ℤ // ∑ i, k i = 0},
      gradedMultidegreePart (DecoratedSurface.empty r) k.1 0 k.2 = ⊤ :=
  eq_top_iff.2 <| le_iSup_of_le ⟨fun i => i.elim0, Finset.sum_eq_zero fun i _ => i.elim0⟩
    (gradedMultidegreePart_empty_eq_top _).ge

/-- A real graded vector space: at the odd levels `r ≥ 2` the part `V(∅ ⊔ Ŝ_0)` of degree `0` of
`𝕍(∅)` is not zero. -/
theorem nontrivial_gradedStateSpace_empty (hr : Odd r) (hr2 : 2 ≤ r) :
    Nontrivial (StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-0)))) := by
  obtain ⟨I, B, X, hI, hB, hX⟩ := exists_isUnitBall_isDisjointUnion (r := r)
  rw [neg_zero]
  exact ⟨⟨StateSpace.of X, 0, mk_ne_zero_of_isUnitBall hr hr2 hI hB hX⟩⟩

/-- The part of degree `0` of the graded vector space of the empty surface is not zero at the
odd levels `r ≥ 2`, though the surface has no point. -/
theorem nontrivial_gradedStateSpace_empty_zero (hr : Odd r) (hr2 : 2 ≤ r) :
    Nontrivial (GradedStateSpace (DecoratedSurface.empty r) 0) :=
  nontrivial_gradedStateSpace_empty hr hr2

/-- A value: at the odd levels `r ≥ 2` the part of the only multidegree of `𝕍(∅)` is not zero. -/
theorem gradedMultidegreePart_empty_ne_bot (hr : Odd r) (hr2 : 2 ≤ r)
    (k : Fin (DecoratedSurface.empty r).numComponentsB → ℤ) :
    gradedMultidegreePart (DecoratedSurface.empty r) k 0
      (Finset.sum_eq_zero fun i _ => i.elim0) ≠ ⊥ := by
  have := nontrivial_gradedStateSpace_empty hr hr2
  rw [gradedMultidegreePart_empty_eq_top]
  exact top_ne_bot

/-- A surface with a component: at the odd levels `r ≥ 2` the disjoint union of two unit balls is a
vector of `V(Ŝ_0 ⊔ Ŝ_0)` which is not zero and which every class of `H⁰` fixes. -/
theorem exists_ne_zero_mem_multidegreePart_zero (hr : Odd r) (hr2 : 2 ≤ r) :
    ∃ v : StateSpace r ((sphere r 0).sum (sphere r 0)),
      v ≠ 0 ∧ v ∈ multidegreePart ((sphere r 0).sum (sphere r 0)) 0 := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨B, N, Z, v, hZ, hv, hv0⟩ := UnitBall.exists_isGluing_isValue_ne_zero hr hr2
  obtain ⟨Y, hY⟩ := (B.cobordism r 0).exists_isDisjointUnion (B.cobordism r 0)
  refine ⟨StateSpace.of Y, StateSpace.mk_ne_zero_of_isDisjointUnion hZ hZ hv hv hv0 hv0 hY,
    (mem_multidegreePart_iff _ 0 _).2 fun φ => ?_⟩
  rw [StateSpace.degreeMap_mk, hY.degreeShift_eq_self le_rfl le_rfl]
  simp [qPow_zero]

/-- A real example with points: at the odd levels `r ≥ 2` the part `V(Ŝ_0 ⊔ Ŝ_0)` of degree `0` of
`𝕍(Ŝ_0)` is not zero. -/
theorem nontrivial_gradedStateSpace_sphere_zero (hr : Odd r) (hr2 : 2 ≤ r) :
    Nontrivial (GradedStateSpace (sphere r 0) 0) := by
  obtain ⟨v, hv0, -⟩ := exists_ne_zero_mem_multidegreePart_zero hr hr2
  show Nontrivial (StateSpace r ((sphere r 0).sum (sphere r (-0))))
  rw [neg_zero]
  exact ⟨⟨v, 0, hv0⟩⟩

/-- A value for a surface with a component: at the odd levels `r ≥ 2` the part of the multidegree
`0` of `𝕍(Ŝ_0)`, in the degree `0`, is not zero. -/
theorem gradedMultidegreePart_sphere_ne_bot (hr : Odd r) (hr2 : 2 ≤ r) :
    gradedMultidegreePart (sphere r 0) 0 0 (Finset.sum_eq_zero fun _ _ => rfl) ≠ ⊥ := by
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_mem_multidegreePart_zero hr hr2
  have hk : sphereMultidegree (0 : Fin (sphere r 0).numComponentsB → ℤ) 0 = 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [sphereMultidegree, Fin.append_left]
      rfl
    · rw [sphereMultidegree, Fin.append_right, sphereIndex, neg_zero]
      rfl
  intro h
  rw [gradedMultidegreePart, hk] at h
  exact hv0 ((Submodule.mem_bot ℂ).1 (h ▸ hv))

/-- Something that fails: at the odd levels `r ≥ 2` an identity cylinder of the empty surface
does not induce the zero morphism. -/
theorem not_isGradedStateMap_zero_empty (hr : Odd r) (hr2 : 2 ≤ r)
    {M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    (hM : M.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞)) :
    ¬ IsGradedStateMap M (fun _ => 0) :=
  not_isGradedStateMap_zero hM (nontrivial_gradedStateSpace_empty hr hr2)

/-- Real example: for any two decorated surfaces and all degrees `k`, `l` and `j = k + l`, a
pants and its disjoint union with an identity cylinder, which `CGP.IsPantsProduct` asks for,
exist. -/
theorem exists_isDisjointUnion_isPants (S T : DecoratedSurface r) {k l j : ℤ} (h : j = k + l) :
    ∃ (I : DecoratedCobordism (S.sum T) (S.sum T))
      (P : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j))
      (X : DecoratedCobordism ((S.sum T).sum ((sphere r k).sum (sphere r l)))
        ((S.sum T).sum (sphere r j))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) ∧
        P.IsPants k l j h ∧ I.IsDisjointUnion P X :=
  (exists_isDisjointUnion_isPants_iff S T k l j h).2 (Pants.exists_isPants r k l j h)

/-- Real example: every pair of decorated cobordisms to `S ⊔ Ŝ_k` and `T ⊔ Ŝ_l` has a composite
`(Id ⊔ P) ∘ R ∘ (M ⊔ M')` with values in `S ⊔ T ⊔ Ŝ_{k+l}`. -/
theorem exists_isPantsComposite {S T E E' : DecoratedSurface r} {k l j : ℤ} (h : j = k + l)
    (M : DecoratedCobordism E (S.sum (sphere r k)))
    (M' : DecoratedCobordism E' (T.sum (sphere r l))) :
    ∃ Y : DecoratedCobordism (E.sum E') ((S.sum T).sum (sphere r j)),
      IsPantsComposite k l j h M M' Y := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion M M'
  obtain ⟨R, hR⟩ := exists_isMappingCylinder_sumMiddleSwap S (sphere r k) T (sphere r l)
  obtain ⟨W, hW⟩ := DecoratedCobordism.exists_isGluing X R
  obtain ⟨I, P, Q, hI, hP, hQ⟩ := exists_isDisjointUnion_isPants S T h
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing W Q
  exact ⟨Y, X, R, W, I, P, Q, hX, hR, hW, hI, hP, hQ, hY⟩

/-- The value of `P^⊔` on generators: for every pair of generators of the degrees `m` and `n`
there is a composite `(Id ⊔ P) ∘ R ∘ (M ⊔ M')`, and `P^⊔` takes `[M] ⊗ [M']` to its vector in
the degree `m + n`. -/
theorem IsTensorMap.exists_apply_mk {S T : DecoratedSurface r}
    {f : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (hf : IsTensorMap S T f) (m n : ℤ) {E E' : DecoratedSurface r}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (M : DecoratedCobordism E (S.sum (sphere r (-m))))
    (M' : DecoratedCobordism E' (T.sum (sphere r (-n)))) :
    ∃ Y : DecoratedCobordism (E.sum E') ((S.sum T).sum (sphere r (-(m + n)))),
      IsPantsComposite (-m) (-n) (-(m + n)) (neg_add m n) M M' Y ∧
        (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n (m + n)
          rfl ≫ f (m + n)).hom (StateSpace.of M ⊗ₜ[ULift.{1} ℂ] StateSpace.of M') =
            StateSpace.of Y := by
  obtain ⟨Y, hY⟩ := exists_isPantsComposite (neg_add m n) M M'
  exact ⟨Y, hY, hf.apply_mk m n M M' hY⟩

/-- The values of `P^⊔_{(k,l)}` on all generators: every pair of generators goes to the vector of a
composite, which exists, and all composites of the pair have this vector. -/
theorem IsPantsProduct.exists_apply_mk {S T : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p) {E E' : DecoratedSurface r}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (M : DecoratedCobordism E (S.sum (sphere r k)))
    (M' : DecoratedCobordism E' (T.sum (sphere r l))) :
    ∃ Y, IsPantsComposite k l j h M M' Y ∧
      p (StateSpace.of M) (StateSpace.of M') = StateSpace.of Y ∧
      ∀ Y', IsPantsComposite k l j h M M' Y' → StateSpace.of Y' = StateSpace.of Y := by
  obtain ⟨Y, hY⟩ := exists_isPantsComposite h M M'
  exact ⟨Y, hY, hp.apply_mk M M' hY,
    fun Y' hY' => (hp.apply_mk M M' hY').symm.trans (hp.apply_mk M M' hY)⟩

/-- A constructed example in all degrees: if a marked point of `S` is coloured by the zero module,
the zero map is `P^⊔_{(k,l)}` of `S` and any `T`, for all `k` and `l`; the cylinder, the pants, the
union and the three factors exist. -/
theorem isPantsProduct_zero_of_isZero_colour {S : DecoratedSurface r} (T : DecoratedSurface r)
    {q : MarkedPoint r S.surface} (hq : q ∈ S.marks) (h0 : Limits.IsZero q.colour) {k l j : ℤ}
    (h : j = k + l) : IsPantsProduct S T k l j h 0 := by
  have : Subsingleton (StateSpace r ((S.sum (sphere r k)).sum (T.sum (sphere r l)))) :=
    StateSpace.subsingleton_of_isZero_colour (Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩) h0
  have : Subsingleton (StateSpace r ((S.sum T).sum ((sphere r k).sum (sphere r l)))) :=
    StateSpace.subsingleton_of_isZero_colour (Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩) h0
  have : Subsingleton (StateSpace r ((S.sum T).sum (sphere r j))) :=
    StateSpace.subsingleton_of_isZero_colour (Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩) h0
  exact ⟨0, 0, 0, fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _,
    exists_isMappingCylinder_sumMiddleSwap _ _ _ _,
    fun _ _ => fun _ _ _ _ _ => Subsingleton.elim _ _,
    exists_isDisjointUnion_isPants S T _,
    fun _ _ _ _ _ _ => fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- Where all the spaces vanish, for `r < 2` or `4 ∣ r`, the zero map is `P^⊔_{(k,l)}` for all
surfaces and all degrees. -/
theorem isPantsProduct_zero (hr : r < 2 ∨ 4 ∣ r) (S T : DecoratedSurface r) {k l j : ℤ}
    (h : j = k + l) : IsPantsProduct S T k l j h 0 := by
  have hs : ∀ U : DecoratedSurface r, Subsingleton (StateSpace r U) := fun U =>
    hr.elim (fun h1 => StateSpace.subsingleton_of_lt_two h1 U)
      fun h4 => StateSpace.subsingleton_of_four_dvd h4 U
  exact ⟨0, 0, 0, fun _ _ _ _ _ _ _ _ => (hs _).elim _ _,
    exists_isMappingCylinder_sumMiddleSwap _ _ _ _,
    fun _ _ _ _ _ _ _ => (hs _).elim _ _, exists_isDisjointUnion_isPants S T h,
    fun _ _ _ _ _ _ _ _ _ _ _ => (hs _).elim _ _, fun _ _ => (hs _).elim _ _⟩

/-- Something that fails: a map `P^⊔_{(k,l)}` changed by a non-zero bilinear map is not one. -/
theorem IsPantsProduct.not_add {S T : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {p d : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p) (hd : d ≠ 0) : ¬ IsPantsProduct S T k l j h (p + d) :=
  fun hq => hd (add_eq_left.1 (hq.unique hp))

/-- A constructed example: if a marked point of `S` is coloured by the zero module, the zero
morphism is `P^⊔` of `S` and any `T`, as all the vector spaces to which the three factors of the
maps `P^⊔_{(k,l)}` go are zero. -/
theorem isTensorMap_zero_of_isZero_colour {S : DecoratedSurface r} (T : DecoratedSurface r)
    {q : MarkedPoint r S.surface} (hq : q ∈ S.marks) (h0 : Limits.IsZero q.colour) :
    IsTensorMap S T (fun _ => 0) := by
  intro m n j h
  have : Subsingleton (StateSpace r ((S.sum T).sum (sphere r (-j)))) :=
    StateSpace.subsingleton_of_isZero_colour (Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩) h0
  exact ⟨0, isPantsProduct_zero_of_isZero_colour T hq h0 _,
    fun _ _ => @Subsingleton.elim (StateSpace r ((S.sum T).sum (sphere r (-j)))) _ _ _⟩

/-- A nonzero space: at the odd levels `r ≥ 2` the part `V((∅ ⊔ ∅) ⊔ Ŝ_0)` of degree `0` of
`𝕍(∅ ⊔ ∅)` is not zero. -/
theorem nontrivial_gradedStateSpace_empty_sum (hr : Odd r) (hr2 : 2 ≤ r) :
    Nontrivial (StateSpace r
      (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum (sphere r (-0)))) := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have h4 : ¬ 4 ∣ r := fun h =>
    Nat.not_even_iff_odd.2 hr (even_iff_two_dvd.2 ((dvd_trans ⟨2, rfl⟩ h)))
  obtain ⟨B, N, Z, v, hZ, hv, hv0⟩ := UnitBall.exists_isGluing_isValue_ne_zero hr hr2
  obtain ⟨Y, -, hY⟩ := StateSpace.exists_isDisjointUnion_mk_ne_zero_of_isEmpty hr2 h4 hZ hv hv0
    (I := DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty r)
      ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)) 0) rfl
  rw [neg_zero]
  exact ⟨⟨StateSpace.of Y, 0, hY⟩⟩

/-- A value: at the odd levels `r ≥ 2` the map `P^⊔_{(0,0)}` of two empty surfaces takes the pair
of the vectors of two unit balls, each beside an identity cylinder of the empty surface, to a
vector which is not zero: with the ball read backwards the two balls and the pants make the
3-sphere with an unknot coloured by `V_0` and a coupon coloured by the identity of the unit
object, whose value is `η d(0)`. -/
theorem IsPantsProduct.apply_unitBall_ne_zero (hr : Odd r) (hr2 : 2 ≤ r)
    {p : StateSpace r ((DecoratedSurface.empty r).sum (sphere r 0)) →ₗ[ℂ]
      StateSpace r ((DecoratedSurface.empty r).sum (sphere r 0)) →ₗ[ℂ]
        StateSpace r (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum
          (sphere r 0))}
    (hp : IsPantsProduct (DecoratedSurface.empty r) (DecoratedSurface.empty r) 0 0 0 (by simp) p)
    {I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    {M : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (sphere r 0))}
    (hI : I.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞))
    (hB' : B.IsUnitBall) (hM : I.IsDisjointUnion B M) :
    p (StateSpace.of M) (StateSpace.of M) ≠ 0 := by
  have h4 : ¬ 4 ∣ r := fun h =>
    Nat.not_even_iff_odd.2 hr (even_iff_two_dvd.2 ((dvd_trans ⟨2, rfl⟩ h)))
  obtain ⟨B₀, P, U, X₀, N, C, v, hU, hX₀, hC, hv, hv0⟩ :=
    UnitValue.exists_isGluing_isValue_pants hr hr2
  have hB₀ := PantsSanity.isUnitBall_cobordism (r := r) B₀
  have hP := PantsSanity.isPants_cobordism (r := r) P
  obtain ⟨I₁, I₂, M₁, M₂, X, R, W, J, Q, Y, ⟨hI₁, hM₁⟩, ⟨hI₂, hM₂⟩, hX, hR, hW, hJ, -, hQ, hY,
    hY0⟩ := UnitValue.exists_pantsComposite_mk_ne_zero hr2 h4 hU hP hX₀ hC hv hv0
  rw [show StateSpace.of M = StateSpace.of M₁ from mk_eq_mk_of_isUnitBall hI hI₁ hB' hB₀ hM hM₁]
  nth_rw 2 [show StateSpace.of M₁ = StateSpace.of M₂ from
    mk_eq_mk_of_isUnitBall hI₁ hI₂ hB₀ hB₀ hM₁ hM₂]
  rw [hp.apply_mk M₁ M₂ ⟨X, R, W, J, _, Q, hX, hR, hW, hJ, hP, hQ, hY⟩]
  exact hY0

/-- The normalisation of the pants: at the odd levels `r ≥ 2` the map `P^⊔_{(0,0)}` of two empty
surfaces sends two copies of the vector of the unit map to a vector on which the pairing with the
unit ball read backwards beside the empty surfaces takes the value `η d(0)`, the value of the same
pairing on the unit itself, as `P^0_{0,0} ∘ (u_0 ⊔ Id) = Id` asks. -/
theorem IsPantsProduct.exists_pairing_apply_unitBall (hr : Odd r) (hr2 : 2 ≤ r)
    {p : StateSpace r ((DecoratedSurface.empty r).sum (sphere r 0)) →ₗ[ℂ]
      StateSpace r ((DecoratedSurface.empty r).sum (sphere r 0)) →ₗ[ℂ]
        StateSpace r (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum
          (sphere r 0))}
    (hp : IsPantsProduct (DecoratedSurface.empty r) (DecoratedSurface.empty r) 0 0 0 (by simp) p)
    {I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    {M : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (sphere r 0))}
    (hI : I.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞))
    (hB' : B.IsUnitBall) (hM : I.IsDisjointUnion B M) :
    ∃ (B₀ : UnitBall.Model)
      (N : DecoratedCobordism
        (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum (sphere r 0))
        (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum
          (DecoratedSurface.empty r)))
      (z : Filling (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum
          (sphere r 0)) → ℂ)
      (f : StateSpace r (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum
          (sphere r 0)) →ₗ[ℂ] ℂ),
      (DecoratedCobordism.ofIsEmpty ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)) 0).IsDisjointUnion
          (B₀.coCobordism r hr 0) N ∧
      IsPairing N z ∧
      (∀ (E : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
        (W : DecoratedCobordism E
          (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum (sphere r 0))),
          f (StateSpace.of W) = z ⟨⟨E, inferInstance⟩, W⟩) ∧
      f (p (StateSpace.of M) (StateSpace.of M)) = eta r * modifiedDim r 0 := by
  have h4 : ¬ 4 ∣ r := fun h =>
    Nat.not_even_iff_odd.2 hr (even_iff_two_dvd.2 ((dvd_trans ⟨2, rfl⟩ h)))
  obtain ⟨B₀, P, U, X₀, C, hU, hX₀, hC, hv⟩ := UnitValue.exists_isGluing_isValue_pants_eq hr hr2
  have hB₀ := PantsSanity.isUnitBall_cobordism (r := r) B₀
  have hP := PantsSanity.isPants_cobordism (r := r) P
  obtain ⟨I₁, I₂, M₁, M₂, X, R, W, J, Q, Y, ⟨hI₁, hM₁⟩, ⟨hI₂, hM₂⟩, hX, hR, hW, hJ, -, hQ, hY,
    N, Z, hN, hgl, hval⟩ := UnitValue.exists_pantsComposite_isValue hr2 h4 hU hP hX₀ hC hv
  have : IsEmpty (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum
      (DecoratedSurface.empty r)).surface.carrier :=
    inferInstanceAs (IsEmpty (((DecoratedSurface.empty r).sum
      (DecoratedSurface.empty r)).surface.carrier ⊕ (DecoratedSurface.empty r).surface.carrier))
  have : IsEmpty (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum
      ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))).surface.carrier :=
    inferInstanceAs (IsEmpty (((DecoratedSurface.empty r).sum
      (DecoratedSurface.empty r)).surface.carrier ⊕ ((DecoratedSurface.empty r).sum
        (DecoratedSurface.empty r)).surface.carrier))
  obtain ⟨z, hz, hz₀⟩ := StateSpace.exists_isPairing_eq N ⟨⟨_, inferInstance⟩, Y⟩
    ⟨Y, Z, DecoratedCobordism.IsDiffeomorphic.refl Y, hgl, hval⟩
  obtain ⟨f, hf⟩ := StateSpace.exists_pairing inferInstance N z hz
  refine ⟨B₀, N, z, f, hN, hz, fun E _ W => hf E inferInstance W, ?_⟩
  rw [show StateSpace.of M = StateSpace.of M₁ from mk_eq_mk_of_isUnitBall hI hI₁ hB' hB₀ hM hM₁]
  nth_rw 2 [show StateSpace.of M₁ = StateSpace.of M₂ from
    mk_eq_mk_of_isUnitBall hI₁ hI₂ hB₀ hB₀ hM₁ hM₂]
  rw [hp.apply_mk M₁ M₂ ⟨X, R, W, J, _, Q, hX, hR, hW, hJ, hP, hQ, hY⟩]
  exact (hf _ inferInstance Y).trans hz₀

/-- Something that fails: at the odd levels `r ≥ 2` the zero map is not `P^⊔_{(0,0)}` of two
empty surfaces, whose spaces are not zero. -/
theorem not_isPantsProduct_zero (hr : Odd r) (hr2 : 2 ≤ r) :
    ¬ IsPantsProduct (DecoratedSurface.empty r) (DecoratedSurface.empty r) 0 0 0 (by simp) 0 := by
  obtain ⟨I, B, M, hI, hB', hM⟩ := exists_isUnitBall_isDisjointUnion (r := r)
  exact fun h => h.apply_unitBall_ne_zero hr hr2 hI hB' hM rfl

/-- A value: at the odd levels `r ≥ 2` the map `P^⊔` of two empty surfaces takes `u_0 ⊗ u_0` to
a vector which is not zero. -/
theorem IsTensorMap.apply_unit_ne_zero (hr : Odd r) (hr2 : 2 ≤ r)
    {f : GradedStateSpace (DecoratedSurface.empty r) ⊗
        GradedStateSpace (DecoratedSurface.empty r) ⟶
          GradedStateSpace ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))}
    (hf : IsTensorMap _ _ f)
    {e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r)} (he : IsUnitMap e) :
    let u := ((GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv ≫
      e 0).hom (1 : ULift.{1} ℂ)
    (GradedObject.Monoidal.ιTensorObj (GradedStateSpace (DecoratedSurface.empty r))
      (GradedStateSpace (DecoratedSurface.empty r)) 0 0 0 rfl ≫ f 0).hom (u ⊗ₜ[ULift.{1} ℂ] u) ≠
        (0 : StateSpace r _) := by
  obtain ⟨I, B, M, hI, hB', hM, hu⟩ := he.exists_apply_one
  obtain ⟨p, hp, hfp⟩ := hf 0 0 0 (add_zero 0)
  intro u
  simp only [u, hu]
  rw [hfp]
  exact hp.apply_unitBall_ne_zero hr hr2 hI hB' hM

/-- Something that fails: at the odd levels `r ≥ 2` the zero morphism is not `P^⊔` of two empty
surfaces. -/
theorem not_isTensorMap_zero (hr : Odd r) (hr2 : 2 ≤ r) :
    ¬ IsTensorMap (DecoratedSurface.empty r) (DecoratedSurface.empty r) (fun _ => 0) := by
  intro hf
  obtain ⟨e, he⟩ := exists_isUnitMap (r := r)
  refine hf.apply_unit_ne_zero hr hr2 he ?_
  simp
  rfl

/-- The map `P^⊔` is the sum of the maps `P^⊔_{(-m,-n)}`: it exists exactly when all of these
do. -/
theorem exists_isTensorMap_iff (S T : DecoratedSurface r) :
    (∃ f : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T),
        IsTensorMap S T f) ↔
      ∀ m n : ℤ, ∃ p : StateSpace r (S.sum (sphere r (-m))) →ₗ[ℂ]
          StateSpace r (T.sum (sphere r (-n))) →ₗ[ℂ]
            StateSpace r ((S.sum T).sum (sphere r (-(m + n)))),
        IsPantsProduct S T (-m) (-n) (-(m + n)) (neg_add m n) p := by
  refine ⟨fun ⟨f, hf⟩ m n => (hf.exists_isPantsProduct m n).imp fun _ h => h.1, fun hp => ?_⟩
  choose p hp using hp
  let q : ∀ m n : ℤ, StateSpace r (S.sum (sphere r (-m))) →ₗ[ULift.{1} ℂ]
      StateSpace r (T.sum (sphere r (-n))) →ₗ[ULift.{1} ℂ]
        StateSpace r ((S.sum T).sum (sphere r (-(m + n)))) := fun m n =>
    LinearMap.mk₂ (ULift.{1} ℂ) (fun x y => p m n x y) (fun a b y => (p m n).map_add₂ a b y)
      (fun c a y => (p m n).map_smul₂ c.down a y) (fun a b c => map_add (p m n a) b c)
      (fun c a b => (p m n a).map_smul c.down b)
  refine ⟨fun j => GradedObject.Monoidal.tensorObjDesc fun m n h =>
    ModuleCat.ofHom (TensorProduct.lift (q m n)) ≫ eqToHom (congrArg (GradedStateSpace (S.sum T)) h), fun m n j h => ?_⟩
  subst h
  exact ⟨p m n, hp m n, fun x y => (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (GradedObject.Monoidal.ι_tensorObjDesc _ m n rfl)) _).trans rfl⟩

/-- The degree shifts of the two factors of a composite `(Id ⊔ P) ∘ R ∘ (M ⊔ M')` shift the
composite: the values on the components of `S` and `T` stay, and a common value on the two
spheres goes to the third. -/
theorem IsPantsComposite.degreeShift {S T E E' : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {M : DecoratedCobordism E (S.sum (sphere r k))}
    {M' : DecoratedCobordism E' (T.sum (sphere r l))}
    {Y : DecoratedCobordism (E.sum E') ((S.sum T).sum (sphere r j))}
    (hY : IsPantsComposite k l j h M M' Y)
    (α : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (β : Fin T.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsPantsComposite k l j h (M.degreeShift (Fin.append α fun _ => a))
      (M'.degreeShift (Fin.append β fun _ => a))
      (Y.degreeShift (Fin.append (Fin.append α β) fun _ => a)) := by
  obtain ⟨X, R, W, I, P, Q, hX, hR, hW, hI, hP, hQ, hY⟩ := hY
  refine ⟨X.degreeShift (Fin.append (Fin.append α fun _ => a) (Fin.append β fun _ => a)), R,
    W.degreeShift (Fin.append (Fin.append α β) (Fin.append (fun _ => a) fun _ => a)), I, P, Q,
    hX.degreeShift_append _ _, hR, ?_, hI, hP, hQ, ?_⟩
  · obtain ⟨g, hg, hin, hout⟩ := hR.exists_joinedConstant
      (Fin.append (Fin.append α fun _ => a) (Fin.append β fun _ => a))
    have hl : ∀ (A B : DecoratedSurface r) i,
        (A.sum B).base (Fin.castAdd _ i) = Sum.inl (A.base i) :=
      fun A B i => DecoratedSurface.sumBase_castAdd A B i
    have hr : ∀ (A B : DecoratedSurface r) i,
        (A.sum B).base (Fin.natAdd _ i) = Sum.inr (B.base i) :=
      fun A B i => DecoratedSurface.sumBase_natAdd A B i
    refine hW.degreeShift_slide _ _ hg hin fun i => (hout i).trans ?_
    have key : ∀ i', (sumMiddleSwap S (sphere r k) T (sphere r l)).symm
          (((S.sum T).sum ((sphere r k).sum (sphere r l))).base i) =
        ((S.sum (sphere r k)).sum (T.sum (sphere r l))).base i' →
      ((S.sum (sphere r k)).sum (T.sum (sphere r l))).componentIndex
        ((sumMiddleSwap S (sphere r k) T (sphere r l)).symm
          (((S.sum T).sum ((sphere r k).sum (sphere r l))).base i)) = i' := fun i' h =>
      (congrArg _ h).trans (DecoratedSurface.componentIndex_base _ i')
    revert key
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro key
    · have e := key (Fin.castAdd _ (Fin.castAdd _ i))
        ((congrArg (sumMiddleSwap S (sphere r k) T (sphere r l)).symm
          ((hl _ _ _).trans (congrArg Sum.inl (hl _ _ _)))).trans
            ((hl (S.sum (sphere r k)) (T.sum (sphere r l)) _).trans
              (congrArg Sum.inl (hl S (sphere r k) i))).symm)
      refine (congrArg _ e).trans ?_
      erw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
    · have e := key (Fin.natAdd _ (Fin.castAdd _ i))
        ((congrArg (sumMiddleSwap S (sphere r k) T (sphere r l)).symm
          ((hl _ _ _).trans (congrArg Sum.inl (hr _ _ _)))).trans
            ((hr (S.sum (sphere r k)) (T.sum (sphere r l)) _).trans
              (congrArg Sum.inr (hl T (sphere r l) i))).symm)
      refine (congrArg _ e).trans ?_
      erw [Fin.append_right, Fin.append_left, Fin.append_left, Fin.append_right]
    · have e := key (Fin.castAdd _ (Fin.natAdd _ i))
        ((congrArg (sumMiddleSwap S (sphere r k) T (sphere r l)).symm
          ((hr _ _ _).trans (congrArg Sum.inr (hl _ _ _)))).trans
            ((hl (S.sum (sphere r k)) (T.sum (sphere r l)) _).trans
              (congrArg Sum.inl (hr S (sphere r k) i))).symm)
      refine (congrArg _ e).trans ?_
      erw [Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
    · have e := key (Fin.natAdd _ (Fin.natAdd _ i))
        ((congrArg (sumMiddleSwap S (sphere r k) T (sphere r l)).symm
          ((hr _ _ _).trans (congrArg Sum.inr (hr _ _ _)))).trans
            ((hr (S.sum (sphere r k)) (T.sum (sphere r l)) _).trans
              (congrArg Sum.inr (hr T (sphere r l) i))).symm)
      refine (congrArg _ e).trans ?_
      erw [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
  · obtain ⟨g₁, hg₁, hin₁, hout₁⟩ := hI.exists_joinedConstant (Fin.append α β)
    obtain ⟨g, hg, hin, hout⟩ := hQ.exists_joinedConstant hg₁
      (g₂ := fun _ => a) fun _ _ _ => rfl
    refine hY.degreeShift_slide _ _ hg (fun i => (hin i).trans ?_) fun i => (hout i).trans ?_
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact ((Fin.append_left _ _ i).trans (hin₁ i)).trans (Fin.append_left _ _ i).symm
      · refine (Fin.append_right _ _ i).trans (Eq.trans ?_ (Fin.append_right _ _ i).symm)
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · exact (Fin.append_left (fun _ => a) _ i).symm
        · exact (Fin.append_right _ (fun _ => a) i).symm
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact ((Fin.append_left _ _ i).trans ((hout₁ i).trans
          (congrArg _ ((S.sum T).componentIndex_base i)))).trans (Fin.append_left _ _ i).symm
      · exact (Fin.append_right _ _ i).trans (Fin.append_right _ (fun _ => a) i).symm

/-- The map `P^⊔_{(k,l)}` commutes with the action of `H⁰(S ⊔ T ⊔ Ŝ; ℂ / 2ℤ)`, the value on
the third sphere being put on the two first ones. -/
theorem IsPantsProduct.degreeMap_apply {S T : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p)
    (α : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (β : Fin T.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (x : StateSpace r (S.sum (sphere r k)))
    (y : StateSpace r (T.sum (sphere r l))) :
    StateSpace.degreeMap ((S.sum T).sum (sphere r j)) (Fin.append (Fin.append α β) fun _ => a)
        (p x y) =
      p (StateSpace.degreeMap (S.sum (sphere r k)) (Fin.append α fun _ => a) x)
        (StateSpace.degreeMap (T.sum (sphere r l)) (Fin.append β fun _ => a) y) := by
  let A := StateSpace.degreeMap (S.sum (sphere r k)) (Fin.append α fun _ => a)
  let B := StateSpace.degreeMap (T.sum (sphere r l)) (Fin.append β fun _ => a)
  let C := StateSpace.degreeMap ((S.sum T).sum (sphere r j))
    (Fin.append (Fin.append α β) fun _ => a)
  suffices e : p.compr₂ C = p.compl₁₂ A B from LinearMap.congr_fun (LinearMap.congr_fun e x) y
  refine LinearMap.ext_on (StateSpace.span_of _) ?_
  rintro _ ⟨E, hE, M, rfl⟩
  refine LinearMap.ext_on (StateSpace.span_of _) ?_
  rintro _ ⟨E', hE', M', rfl⟩
  obtain ⟨Y, hY⟩ := exists_isPantsComposite h M M'
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, A, B, C]
  have : IsEmpty (E.sum E').surface.carrier :=
    inferInstanceAs (IsEmpty (E.surface.carrier ⊕ E'.surface.carrier))
  rw [hp.apply_mk M M' hY]
  refine (StateSpace.degreeMap_mk (S := (S.sum T).sum (sphere r j)) _ Y).trans ?_
  refine ((hp.apply_mk _ _ (hY.degreeShift α β a)).symm).trans ?_
  exact congrArg₂ (fun u v => p u v)
    (StateSpace.degreeMap_mk (S := S.sum (sphere r k)) _ M).symm
    (StateSpace.degreeMap_mk (S := T.sum (sphere r l)) _ M').symm

/-- Equation (22) of the source: `P^⊔` is homogeneous for the multidegrees, it takes
`𝕍_k(S) ⊗ 𝕍_{k'}(T)` into `𝕍_{(k,k')}(S ⊔ T)`. -/
theorem IsTensorMap.mem_gradedMultidegreePart {S T : DecoratedSurface r}
    {f : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (hf : IsTensorMap S T f) {k : Fin S.numComponentsB → ℤ} {k' : Fin T.numComponentsB → ℤ}
    {m n j : ℤ} (hm : ∑ i, k i = m) (hn : ∑ i, k' i = n) (h : m + n = j)
    (hj : ∑ i, Fin.append k k' i = j) {x : StateSpace r (S.sum (sphere r (-m)))}
    {y : StateSpace r (T.sum (sphere r (-n)))} (hx : x ∈ gradedMultidegreePart S k m hm)
    (hy : y ∈ gradedMultidegreePart T k' n hn) :
    (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n j h ≫
      f j).hom (x ⊗ₜ[ULift.{1} ℂ] y) ∈
        gradedMultidegreePart (S.sum T) (Fin.append k k') j hj := by
  obtain ⟨p, hp, hfp⟩ := hf m n j h
  rw [hfp]
  refine (mem_gradedMultidegreePart_iff (S.sum T) _ j hj _).2 fun φ => ?_
  let α : Fin S.numComponentsB → ℂ := fun i => φ (Fin.castAdd 1 (Fin.castAdd _ i))
  let β : Fin T.numComponentsB → ℂ := fun i => φ (Fin.castAdd 1 (Fin.natAdd _ i))
  let a : ℂ := φ (Fin.natAdd _ 0)
  have hx' := (mem_gradedMultidegreePart_iff S k m hm x).1 hx (Fin.append α fun _ => a)
  have hy' := (mem_gradedMultidegreePart_iff T k' n hn y).1 hy (Fin.append β fun _ => a)
  have e1 : ∀ {q : ℕ} (u : Fin q → ℂ),
      (fun i => ((Fin.append u (fun _ : Fin 1 => a)) i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        Fin.append (fun i => (u i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) fun _ =>
          (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
    fun u => funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i
  have e2 : (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
      Fin.append (Fin.append (fun i => (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        fun i => (β i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) fun _ =>
          (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Eq.trans ?_ (Fin.append_left _ _ i).symm
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact (Fin.append_left (fun i => (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) _ i).symm
      · exact (Fin.append_right _ (fun i => (β i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) i).symm
    · refine Eq.trans ?_ (Fin.append_right _ (fun _ => (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        i).symm
      rw [Subsingleton.elim i 0]
  replace hx' := (congrArg (fun ψ => StateSpace.degreeMap (S.sum (sphere r (-m))) ψ x)
    (e1 α)).symm.trans hx'
  replace hy' := (congrArg (fun ψ => StateSpace.degreeMap (T.sum (sphere r (-n))) ψ y)
    (e1 β)).symm.trans hy'
  refine (congrArg (fun ψ => StateSpace.degreeMap ((S.sum T).sum (sphere r (-j))) ψ (p x y))
    e2).trans ((hp.degreeMap_apply _ _ _ x y).trans ?_)
  refine (congrArg₂ (fun u v => p u v) hx' hy').trans ?_
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← qPow_add, ← mul_add]
  congr 3
  simp only [Fin.append_left, Fin.append_right]
  erw [Fin.sum_univ_add]
  rw [← h]
  simp only [Fin.append_left, Fin.append_right, α, β, a]
  push_cast
  ring

/-- Real example, beside the composites above: any two decorated surfaces have exactly one map
`P^⊔_{(k,l)}` in all degrees, so the three factors, each asked for every one of its
representatives, agree. -/
theorem existsUnique_isPantsProduct (S T : DecoratedSurface r) {k l j : ℤ} (h : j = k + l) :
    ∃! p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j)), IsPantsProduct S T k l j h p :=
  let ⟨p, hp⟩ := exists_isPantsProduct S T h
  ⟨p, hp, fun _ hq => hq.unique hp⟩

/-- Real example: any two decorated surfaces have exactly one map `P^⊔`. -/
theorem existsUnique_isTensorMap (S T : DecoratedSurface r) :
    ∃! f : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T),
      IsTensorMap S T f :=
  let ⟨f, hf⟩ := (exists_isTensorMap_iff S T).2 fun m n => exists_isPantsProduct S T (neg_add m n)
  ⟨f, hf, fun _ hg => IsTensorMap.unique hg hf⟩

/-- Real example on spaces which are not zero: at the odd levels `r ≥ 2` the empty surfaces have
one map `P^⊔_{(0,0)}`, from `V(∅ ⊔ Ŝ_0) ⊗ V(∅ ⊔ Ŝ_0)` to `V((∅ ⊔ ∅) ⊔ Ŝ_0)`, and one map `P^⊔`,
and the three spaces are not zero. -/
theorem existsUnique_isPantsProduct_empty (hr : Odd r) (hr2 : 2 ≤ r) :
    (∃! p, IsPantsProduct (DecoratedSurface.empty r) (DecoratedSurface.empty r) (-0) (-0) (-0)
      (by simp) p) ∧
    (∃! f, IsTensorMap (DecoratedSurface.empty r) (DecoratedSurface.empty r) f) ∧
    Nontrivial (StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-0)))) ∧
    Nontrivial (StateSpace r
      (((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).sum (sphere r (-0)))) :=
  ⟨existsUnique_isPantsProduct _ _ _, existsUnique_isTensorMap _ _,
    nontrivial_gradedStateSpace_empty hr hr2, nontrivial_gradedStateSpace_empty_sum hr hr2⟩

/-- Real example: every decorated cobordism between two decorated surfaces has exactly one map
`𝕍(M)`: in every degree the map `V` of its union with an identity cylinder. -/
theorem existsUnique_isGradedStateMap {S S' : DecoratedSurface r} (M : DecoratedCobordism S S') :
    ∃! f : GradedStateSpace S ⟶ GradedStateSpace S', IsGradedStateMap M f := by
  choose I X hI hX using fun m : ℤ => exists_isMappingCylinder_isDisjointUnion M m
  choose g hg using fun m : ℤ => exists_isStateMap (X m)
  let f : GradedStateSpace S ⟶ GradedStateSpace S' := fun m => ModuleCat.ofHom
    { toFun := g m
      map_add' := (g m).map_add
      map_smul' := fun c x => (g m).map_smul c.down x }
  have hf : IsGradedStateMap M f := fun m => ⟨⟨I m, X m, hI m, hX m⟩, fun I' X' hI' hX' =>
    ⟨g m, (hg m).of_isDiffeomorphic ((hX m).isDiffeomorphic_of_isDiffeomorphic hX' (.refl M)
      ((hI m).isDiffeomorphic hI')), fun _ => rfl⟩⟩
  exact ⟨f, hf, fun _ h => h.unique hf⟩

/-- The functor law of composition, for all decorated surfaces: the map `𝕍` of a gluing of `M`
and `N` is `𝕍(M)` followed by `𝕍(N)`. -/
theorem IsGradedStateMap.comp {S S' S'' : DecoratedSurface r}
    {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (hX : M.IsGluing N X)
    {f : GradedStateSpace S ⟶ GradedStateSpace S'} {g : GradedStateSpace S' ⟶ GradedStateSpace S''}
    {h : GradedStateSpace S ⟶ GradedStateSpace S''} (hf : IsGradedStateMap M f)
    (hg : IsGradedStateMap N g) (hh : IsGradedStateMap X h) : f ≫ g = h := by
  funext m
  obtain ⟨I, hI, hunit⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (sphere r (-m))
  obtain ⟨P, hP⟩ := DecoratedCobordism.exists_isDisjointUnion M I
  obtain ⟨Q, hQ⟩ := DecoratedCobordism.exists_isDisjointUnion N I
  obtain ⟨R, hR⟩ := DecoratedCobordism.exists_isDisjointUnion X I
  obtain ⟨u, hu, hfu⟩ := (hf m).2 I P hI hP
  obtain ⟨v, hv, hgv⟩ := (hg m).2 I Q hI hQ
  obtain ⟨w, hw, hhw⟩ := (hh m).2 I R hI hR
  have e : v.comp u = w := by
    refine LinearMap.ext_on (StateSpace.span_of _) ?_
    rintro _ ⟨E, hE, W, rfl⟩
    obtain ⟨Y, hY⟩ := W.exists_isGluing P
    obtain ⟨Z, hZ⟩ := Y.exists_isGluing Q
    have hPQ : P.IsGluing Q R := hX.disjointUnion (hunit _ I) hP hQ hR
    rw [LinearMap.comp_apply, @hu E hE W Y hY, @hv E hE Y Z hZ,
      @hw E hE W Z (hY.assoc hPQ hZ)]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact ((hgv _).trans (congrArg v (hfu x))).trans
    ((LinearMap.congr_fun e x).trans (hhw x).symm)

/-- A value which sees the weight: where `M` is an identity cylinder with the weight raised by
`n`, the map `𝕍(M)` sends the vector of `W` to that of `W` with the weight raised by `n`. -/
theorem IsGradedStateMap.apply_mk_reweight {S : DecoratedSurface r} {M : DecoratedCobordism S S}
    {n : ℤ} {f : GradedStateSpace S ⟶ GradedStateSpace S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (hf : IsGradedStateMap { M with weight := M.weight + n } f) (m : ℤ)
    {E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier]
    (W : DecoratedCobordism E (S.sum (sphere r (-m)))) :
    (f m).hom (StateSpace.of W) = StateSpace.of { W with weight := W.weight + n } := by
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r (-m))
  obtain ⟨X, hX, hglue⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (S.sum (sphere r (-m)))
  have hu : DecoratedCobordism.IsDisjointUnion { M with weight := M.weight + n } I
      { X with weight := X.weight + n } := by
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := hM.isDisjointUnion_refl hI hX
    exact ⟨ψ, h1, h2, h3, h4, h5, by simp only [h6]; ring⟩
  exact hf.apply_mk m hI hu hE W
    ((DecoratedCobordism.isGluing_reweight_left_iff W X _ n).1 (hglue E _))

/-- Real example other than the identity: at the odd levels `r ≥ 2` the cylinder of the empty
surface with the weight `1` has one map `𝕍`, it is not the identity, and a linear form on
`𝕍^0(∅)` sees it multiply a vector by `δ = λ Δ₊`, the value of `Z` of the empty cobordism of
weight `1`. -/
theorem exists_isGradedStateMap_ne_id (hr : Odd r) (hr2 : 2 ≤ r) :
    ∃ (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (f : GradedStateSpace (DecoratedSurface.empty r) ⟶
        GradedStateSpace (DecoratedSurface.empty r)),
      IsEmpty M.toBordismB.carrier ∧ M.weight = 1 ∧ IsGradedStateMap M f ∧
      (∀ f', IsGradedStateMap M f' → f' = f) ∧
      f ≠ 𝟙 (GradedStateSpace (DecoratedSurface.empty r)) ∧
      ∃ (x : StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-0))))
        (φ : StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-0))) →ₗ[ℂ] ℂ),
        φ x ≠ 0 ∧ φ ((f 0).hom x) = lambda r * deltaPlus r * φ x := by
  have h4 : ¬ 4 ∣ r := by obtain ⟨k, rfl⟩ := hr; omega
  have := DecoratedCobordism.subsingleton_singularCohomology_surface (DecoratedSurface.empty r)
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  obtain ⟨f, hf, huniq⟩ := existsUnique_isGradedStateMap { M with weight := M.weight + 1 }
  obtain ⟨B, N₀, Z₀, v, hZ₀, hv₀, hv0⟩ := UnitBall.exists_isGluing_isValue_ne_zero hr hr2
  obtain ⟨W, N, Z, -, -, hZ, hv⟩ :=
    StateSpace.exists_isDisjointUnion_isGluing_isValue_of_isEmpty hr2 h4 hZ₀ hv₀
      (I := DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty r) (DecoratedSurface.empty r) 0)
      rfl
  have key : ∀ k : ℤ, k = -0 → ∀ {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
      [IsEmpty E'.surface.carrier]
      (W : DecoratedCobordism E ((DecoratedSurface.empty r).sum (sphere r k)))
      (N : DecoratedCobordism ((DecoratedSurface.empty r).sum (sphere r k)) E')
      (Z : DecoratedCobordism E E'), W.IsGluing N Z → Z.IsValue v →
      f ≠ 𝟙 (GradedStateSpace (DecoratedSurface.empty r)) ∧
      ∃ (x : StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-0))))
        (φ : StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-0))) →ₗ[ℂ] ℂ),
        φ x ≠ 0 ∧ φ ((f 0).hom x) = lambda r * deltaPlus r * φ x := by
    rintro _ rfl E E' _ _ W N Z hZ hv
    obtain ⟨φ, h1, h2⟩ := StateSpace.exists_linearMap_mk_reweight h4 hZ hv one_ne_zero
    rw [zpow_one] at h2
    have e := hf.apply_mk_reweight hM 0 W
    refine ⟨fun hid => ?_, _, φ, h1 ▸ hv0, ?_⟩
    · subst hid
      refine lambda_mul_deltaPlus_ne_one hr hr2 (mul_right_cancel₀ hv0 ?_)
      rw [one_mul, ← h2, ← e]
      exact h1
    · rw [e, h1, h2]
  refine ⟨{ M with weight := M.weight + 1 }, f, hM.isEmpty, ?_, hf, fun f' h => huniq f' h,
    key 0 neg_zero.symm W N Z hZ hv⟩
  show M.weight + 1 = 1
  obtain ⟨ψ, -, -, -, hw⟩ := hM
  rw [hw, zero_add]

/-- The part `V_k(S)` is the common eigenspace of the classes for the scalars of the multidegree
`k`, and such a scalar is inverse to the product of the pairings of the values `φ_i` with
`σ ^ (k_i)`, so that the order, the sign and the factor `r'` of the exponent are those of the
colours of the spheres. -/
theorem multidegreePart_eigenvalue :
    (∀ (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (v : StateSpace r S),
      v ∈ multidegreePart S k ↔ ∀ φ : Fin S.numComponentsB → ℂ,
        StateSpace.degreeMap S (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) v =
          multidegreeScalar r k φ • v) ∧
      ∀ {n : ℕ} (k : Fin n → ℤ) (φ : Fin n → ℂ),
        multidegreeScalar r k φ * ∏ i, (WeightModuleB.sigmaPairing r (φ i) (k i) : ℂ) = 1 :=
  ⟨mem_multidegreePart_iff, fun k φ => multidegreeScalar_mul_prod_sigmaPairing k φ⟩

/-- The part `𝕍_k(S)` in the degree `m` is the part of the multidegree of `S ⊔ Ŝ_{-m}` whose
entries on the components of `S` are those of `k`, in their order, and whose entry on the sphere,
the last component, is `-m`. -/
theorem gradedMultidegreePart_entries :
    (∀ (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m),
      gradedMultidegreePart S k m hm =
        multidegreePart (S.sum (sphere r (-m))) (sphereMultidegree k m)) ∧
      ∀ {n : ℕ} (k : Fin n → ℤ) (m : ℤ),
        (∀ i : Fin n, sphereMultidegree k m (Fin.castAdd 1 i) = k i) ∧
          sphereMultidegree k m (Fin.natAdd n 0) = -m :=
  ⟨fun _ _ _ _ => rfl, fun k m => sphereMultidegree_apply k m⟩

/-! ### A degree other than `0` -/

/-- A value in every degree: at the odd levels `r ≥ 2`, for `m ≠ 0`, the sphere with three marked
points coloured `(V_0, +)`, `(σ^{-m}, -)`, `(V_0, -)`, so of the colour `σ^m` read upwards, has a
part of degree `m` which is not zero. -/
theorem nontrivial_gradedStateSpace_mirrorSphere (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ}
    (hm : m ≠ 0) :
    (∃ p ∈ (Keychain.mirrorSphere hr (-m)).marks,
      p.positive = false ∧ p.colour = sigmaModule r (-m)) ∧
    Nontrivial (GradedStateSpace (Keychain.mirrorSphere hr (-m)) m) :=
  ⟨⟨_, ⟨⟨1, by simp [Keychain.mirrorTerms]⟩, rfl⟩, rfl, rfl⟩,
    Keychain.nontrivial_gradedStateSpace hr hr2 hm⟩

/-- A computed value which fixes the signs and the order of the multidegree: the closed manifold
`S² × S¹` of the two bent cylinders over `Ŝ_{-m}`, with the classes `x`, `y` on the two spheres,
has a value proportional to `q ^ (-2 r m (x - y))`.  So a linear form on
`𝕍^m` of the mirror of `Ŝ_{-m}` follows the degree cylinder of `(x, y)` on the vector of the bent
cylinder as the scalar of the multidegree of `k = m` in that degree, `m` on the surface and `-m`
on the added sphere. -/
theorem exists_linearMap_degreeMap_sphereMultidegree (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ}
    (hm : m ≠ 0) :
    (∀ x y : ℂ,
      multidegreeScalar r (sphereMultidegree (fun _ : Fin 1 => m) m)
          (Fin.append (fun _ : Fin 1 => x) fun _ : Fin 1 => y) =
        qPow r (2 * r * (-m : ℤ) * (x - y))) ∧
    ∃ (w : StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))))
      (f : StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))) →ₗ[ℂ] ℂ) (c : ℂ),
      c ≠ 0 ∧ c = eta r * lambda r * (r : ℂ) ^ 3 ∧
      ∀ x y : ℂ, (∀ n : ℤ, x - y ≠ n) →
        f (StateSpace.degreeMap ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))
            (fun i => ((Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) i : ℂ) :
              ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) w) =
          c * qPow r (2 * r * (-m : ℤ) * (x - y)) := by
  refine ⟨fun x y => ?_, ?_⟩
  · rw [multidegreeScalar, if_neg (Nat.not_even_iff_odd.2 hr), Fin.sum_univ_add]
    simp only [sphereMultidegree, sphereIndex, Fin.append_left, Fin.append_right,
      Fin.sum_univ_one]
    congr 1
    push_cast
    ring
  · obtain ⟨w, f, c, hc, hce, hf⟩ := Keychain.exists_linearMap_degreeShift hr hr2 hm
    refine ⟨w, f, c, hc, hce, fun x y hxy => ?_⟩
    have e : (fun i => ((Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) i : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) = Keychain.twoValues hr (-m) x y := by
      funext i
      change _ = Fin.addCases (motive := fun _ : Fin (1 + 1) => ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (fun _ => (x : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun _ => y) i
      induction i using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right, Fin.addCases_left, Fin.addCases_right]
    exact (congrArg (fun φ => f (StateSpace.degreeMap _ φ w)) e).trans (hf x y hxy)

/-- The multidegree of a vector which is not zero, computed: at the odd levels `r ≥ 2` there is
a vector of `𝕍^m` of the mirror of `Ŝ_{-m}` which is not zero and which lies in no part
`V_l` of the two spheres but that of `l = (m, -m)`, in the order surface, added sphere. -/
theorem exists_ne_zero_forall_eq_sphereMultidegree (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ}
    (hm : m ≠ 0) :
    ∃ w : StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))), w ≠ 0 ∧
      ∀ l : Fin (1 + 1) → ℤ,
        w ∈ multidegreePart ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))) l →
          l = sphereMultidegree (fun _ : Fin 1 => m) m := by
  obtain ⟨-, w, f, c, hc, -, hf⟩ := exists_linearMap_degreeMap_sphereMultidegree hr hr2 hm
  have h12 : ∀ n : ℤ, (1 / 2 : ℂ) - 0 ≠ n := fun n => by
    rw [sub_zero]; exact Keychain.half_ne_intCast n
  have hw : w ≠ 0 := fun h => by
    have h1 := hf _ _ h12
    rw [h, map_zero, map_zero] at h1
    exact mul_ne_zero hc (qPow_ne_zero _ _) h1.symm
  refine ⟨w, hw, fun l hl => ?_⟩
  have hsum : ∑ i, l i = 0 := by
    by_contra h
    rw [multidegreePart_eq_bot_of_sum_ne_zero
      (S := (Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))) h] at hl
    exact hw ((Submodule.mem_bot ℂ).1 hl)
  rw [Fin.sum_univ_two] at hsum
  have hl0 : l 0 = m := by
    by_contra hne
    have hd : (((l 0 - m : ℤ)) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hne)
    let A : ℂ → ℂ := fun x => qPow r (-(2 * r : ℂ) * ((l 0 - m : ℤ) : ℂ) * x)
    have key : ∀ x : ℂ, (∀ n : ℤ, x - 0 ≠ n) → A x * f w = c := fun x hx => by
      have h1 := ((f.map_smul _ w).symm.trans (congrArg f ((mem_multidegreePart_iff
        ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))) l w).1 hl
        (Fin.append (fun _ : Fin 1 => x) fun _ : Fin 1 => 0))).symm).trans (hf x 0 hx)
      rw [smul_eq_mul] at h1
      erw [if_neg (Nat.not_even_iff_odd.2 hr), Fin.sum_univ_add, Fin.sum_univ_one,
        Fin.sum_univ_one, Fin.append_left, Fin.append_right] at h1
      refine mul_right_cancel₀ (qPow_ne_zero r (2 * r * (-m : ℤ) * (x - 0))) ?_
      refine Eq.trans ?_ h1
      rw [mul_assoc, mul_comm (f w), ← mul_assoc, ← qPow_add]
      congr 2
      show _ = -(2 * (r : ℂ)) * (((l 0 : ℤ) : ℂ) * x + _ * 0)
      push_cast
      ring
    let a : ℂ := 1 / (3 * ((l 0 - m : ℤ) : ℂ))
    have hni : ∀ b : ℤ, ¬ 3 ∣ b → ∀ n : ℤ, (b : ℂ) * a - 0 ≠ n := fun b hb n h => by
      refine hb ⟨(l 0 - m) * n, ?_⟩
      have h' : (b : ℂ) = ((3 * ((l 0 - m) * n) : ℤ) : ℂ) := by
        rw [sub_zero, mul_one_div, div_eq_iff (mul_ne_zero three_ne_zero hd)] at h
        push_cast at h ⊢
        linear_combination h
      exact_mod_cast h'
    have h1 := key _ (hni 1 (by norm_num))
    have h2 := key _ (hni 2 (by norm_num))
    have hfw : f w ≠ 0 := fun h0 => hc (by rw [← h1, h0, mul_zero])
    have e : A ((2 : ℤ) * a) = A ((1 : ℤ) * a) * A ((1 : ℤ) * a) := by
      simp only [A, ← qPow_add]
      congr 1
      push_cast
      ring
    have e1 : A ((1 : ℤ) * a) = 1 := by
      have h3 := h2.trans h1.symm
      rw [e] at h3
      exact mul_right_cancel₀ (qPow_ne_zero _ _) ((mul_right_cancel₀ hfw h3).trans (one_mul _).symm)
    obtain ⟨n, hn⟩ := (qPow_eq_one_iff (NeZero.ne r) _).1 e1
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    have h4 : ((3 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
      have e' : ((l 0 - m : ℤ) : ℂ) * a * 3 = 1 := by
        simp only [a]
        field_simp
      push_cast at hn e' ⊢
      refine mul_right_cancel₀ (mul_ne_zero two_ne_zero hr0) ?_
      linear_combination (-3 : ℂ) * hn - 2 * (r : ℂ) * e'
    have : 3 * n = -1 := by exact_mod_cast h4
    omega
  funext i
  fin_cases i
  · exact hl0
  · show l 1 = sphereMultidegree (fun _ : Fin 1 => m) m (Fin.natAdd 1 0)
    rw [sphereMultidegree, Fin.append_right, sphereIndex]
    omega

/-- A vector of a nonzero multidegree, up to vectors that the bent cylinder does not see: at the
odd levels `r ≥ 2`, for `m ≠ 0`, there are a subspace `K` of `𝕍^m` of the mirror of `Ŝ_{-m}`, kept
by the maps of all classes, and a vector `w` outside it on whose image modulo `K` every class `φ`
acts by `q ^ (-2 r m (φ₀ - φ₁))`, the scalar of the multidegree `(m, -m)`.  So the image of `w`
has exactly the multidegree that `𝕍_k` asks in the degree `m` for `k = m`, which is not `0`; a
convention under which a part of nonzero multidegree had another eigenvalue would fail here. -/
theorem exists_eigenvector_modulo_sphereMultidegree (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ}
    (hm : m ≠ 0) :
    ∃ (K : Submodule ℂ (StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))))
      (w : StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))),
      w ∉ K ∧
      (∀ (φ : Fin (1 + 1) → ℂ), ∀ v ∈ K,
        StateSpace.degreeMap ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))
          (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) v ∈ K) ∧
      ∀ φ : Fin (1 + 1) → ℂ,
        StateSpace.degreeMap ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))
            (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) w -
          qPow r (2 * r * (-m : ℤ) * (φ 0 - φ 1)) • w ∈ K := by
  classical
  obtain ⟨w, f, c, hc, -, hf⟩ := Keychain.exists_linearMap_degreeShift hr hr2 hm
  let D := StateSpace.degreeMap (Keychain.surface hr (-m))
  let K : Submodule ℂ (StateSpace r (Keychain.surface hr (-m))) :=
    { carrier := {v | ∃ B : Set ℂ, B.Countable ∧
        ∀ x y : ℂ, x - y ∉ B → f (D (Keychain.twoValues hr (-m) x y) v) = 0}
      zero_mem' := ⟨∅, Set.countable_empty, fun x y _ => by rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro u v ⟨B, hB, hu⟩ ⟨B', hB', hv⟩
        refine ⟨B ∪ B', hB.union hB', fun x y h => ?_⟩
        rw [map_add, map_add, hu x y fun h' => h (Or.inl h'),
          hv x y fun h' => h (Or.inr h'), add_zero]
      smul_mem' := by
        rintro a v ⟨B, hB, hv⟩
        exact ⟨B, hB, fun x y h => by rw [map_smul, map_smul, hv x y h, smul_zero]⟩ }
  have hcomp : ∀ (x y a b : ℂ) (v : StateSpace r (Keychain.surface hr (-m))),
      D (Keychain.twoValues hr (-m) x y) (D (Keychain.twoValues hr (-m) a b) v) =
        D (Keychain.twoValues hr (-m) (a + x) (b + y)) v := fun x y a b v => by
    refine (LinearMap.congr_fun (StateSpace.degreeMap_comp (Keychain.surface hr (-m))
      (Keychain.twoValues hr (-m) a b) (Keychain.twoValues hr (-m) x y)) v).trans ?_
    refine congrArg (fun φ => D φ v) (funext fun i => ?_)
    change Fin (1 + 1) at i
    fin_cases i <;> rfl
  have hval : ∀ φ : Fin (1 + 1) → ℂ,
      (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        Keychain.twoValues hr (-m) (φ 0) (φ 1) := fun φ => by
    funext i
    fin_cases i <;> rfl
  refine ⟨K, w, ?_, fun φ v hv => ?_, fun φ => ?_⟩
  · rintro ⟨B, hB, hw⟩
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z ∉ B ∪ Set.range fun n : ℤ => (n : ℂ) := by
      by_contra h
      push Not at h
      exact not_countable_complex ((hB.union (Set.countable_range _)).mono fun z _ => h z)
    have h1 := hf z 0 fun n hn => hz (Or.inr ⟨n, by simpa using hn.symm⟩)
    rw [hw z 0 (by rw [sub_zero]; exact fun h => hz (Or.inl h))] at h1
    exact mul_ne_zero hc (qPow_ne_zero _ _) h1.symm
  · obtain ⟨B, hB, hv⟩ := hv
    refine ⟨(fun z => z - (φ 0 - φ 1)) '' B, hB.image _, fun x y h => ?_⟩
    refine (congrArg (fun ψ => f (D (Keychain.twoValues hr (-m) x y) (D ψ v))) (hval φ)).trans ?_
    refine (congrArg f (hcomp x y (φ 0) (φ 1) v)).trans (hv _ _ fun h' => h ⟨_, h', ?_⟩)
    ring
  · refine ⟨(Set.range fun n : ℤ => (n : ℂ)) ∪ Set.range fun n : ℤ => (n : ℂ) - (φ 0 - φ 1),
      (Set.countable_range _).union (Set.countable_range _), fun x y h => ?_⟩
    have h1 := hf (φ 0 + x) (φ 1 + y) fun n hn => h (Or.inr ⟨n, by
      show (n : ℂ) - (φ 0 - φ 1) = x - y
      rw [← hn]; ring⟩)
    have h2 := hf x y fun n hn => h (Or.inl ⟨n, hn.symm⟩)
    refine ((congrArg (fun ψ => f (D (Keychain.twoValues hr (-m) x y) (D ψ w -
      qPow r (2 * r * (-m : ℤ) * (φ 0 - φ 1)) • w))) (hval φ))).trans ?_
    rw [map_sub, map_sub, map_smul, map_smul, hcomp, h1, h2, smul_eq_mul, mul_left_comm,
      ← qPow_add, sub_eq_zero]
    congr 2
    ring

/-- In the quotient above the multidegrees whose scalars every class gives on the image of `w`
are exactly `(m, -m)`, in the order surface, added sphere: no other multidegree is possible, and
this one, that of `k = m` in the degree `m`, is. -/
theorem exists_eigenvector_modulo_iff_sphereMultidegree (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ}
    (hm : m ≠ 0) :
    ∃ (K : Submodule ℂ (StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))))
      (w : StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))),
      w ∉ K ∧ ∀ l : Fin (1 + 1) → ℤ, (∀ φ : Fin (1 + 1) → ℂ,
        StateSpace.degreeMap ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))
            (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) w -
          multidegreeScalar r l φ • w ∈ K) ↔
        l = sphereMultidegree (fun _ : Fin 1 => m) m := by
  obtain ⟨K, w, hw, -, h⟩ := exists_eigenvector_modulo_sphereMultidegree hr hr2 hm
  obtain ⟨hs, -⟩ := exists_linearMap_degreeMap_sphereMultidegree (r := r) hr hr2 hm
  have hl : ∀ φ : Fin (1 + 1) → ℂ,
      multidegreeScalar r (sphereMultidegree (fun _ : Fin 1 => m) m) φ =
        qPow r (2 * r * (-m : ℤ) * (φ 0 - φ 1)) := fun φ => by
    rw [← hs (φ 0) (φ 1)]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨K, w, hw, fun l => ⟨fun hl' => ?_, ?_⟩⟩
  · by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    obtain ⟨α, hα⟩ := exists_qPow_ne_one (r := r)
      (x := ((l i - sphereMultidegree (fun _ : Fin 1 => m) m i : ℤ) : ℂ))
      (Int.cast_ne_zero.2 (sub_ne_zero.2 hi))
    refine hα ?_
    have h1 : multidegreeScalar r l (Pi.single i α) =
        multidegreeScalar r (sphereMultidegree (fun _ : Fin 1 => m) m) (Pi.single i α) := by
      by_contra hsc
      refine hw ((K.smul_mem_iff (sub_ne_zero.2 hsc)).1 ?_)
      have h' := K.sub_mem (h (Pi.single i α)) (hl' (Pi.single i α))
      rw [← hl, sub_sub_sub_cancel_left, ← sub_smul] at h'
      exact h'
    simp only [multidegreeScalar] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same] at h1
    rw [show ((l i - sphereMultidegree (fun _ : Fin 1 => m) m i : ℤ) : ℂ) * α =
        l i * α + -(sphereMultidegree (fun _ : Fin 1 => m) m i * α) by push_cast; ring, mul_add,
      qPow_add, mul_neg, qPow_neg, h1, mul_inv_cancel₀]
    exact qPow_ne_zero _ _
  · rintro rfl φ
    rw [hl]
    exact h φ


/-- The part of the multidegree `k = m` in the degree `m ≠ 0`, told from all others: at the odd
levels `r ≥ 2` there are a subspace `K` of the degree `m` of the mirror of `Ŝ_{-m}` and a vector
`w` outside it such that the classes act on `w` modulo `K` by the scalars of `(m, -m)` and every
part of another multidegree, that of `(-m, m)` among them, lies in `K`.  So where the parts span,
as in Proposition 4.28 (4) of the source, the part `𝕍_k` of `k = m` is not zero. -/
theorem gradedMultidegreePart_mirrorSphere (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ} (hm : m ≠ 0) :
    ∃ (K : Submodule ℂ (StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))))
      (w : StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))),
      w ∉ K ∧
      (∀ φ : Fin (1 + 1) → ℂ,
        StateSpace.degreeMap ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))
            (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) w -
          multidegreeScalar r (sphereMultidegree (fun _ : Fin 1 => m) m) φ • w ∈ K) ∧
      (∀ l : Fin (1 + 1) → ℤ, l ≠ sphereMultidegree (fun _ : Fin 1 => m) m →
        multidegreePart ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))) l ≤ K) ∧
      ((⨆ l : Fin (1 + 1) → ℤ,
          multidegreePart ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))) l) = ⊤ →
        gradedMultidegreePart (Keychain.mirrorSphere hr (-m)) (fun _ : Fin 1 => m) m
          (Fin.sum_univ_one _) ≠ ⊥) := by
  classical
  obtain ⟨K, w, hw, hK, hwK⟩ := exists_eigenvector_modulo_sphereMultidegree hr hr2 hm
  obtain ⟨hs, -⟩ := exists_linearMap_degreeMap_sphereMultidegree (r := r) hr hr2 hm
  let S : DecoratedSurface r := (Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))
  let l₀ : Fin (1 + 1) → ℤ := sphereMultidegree (fun _ : Fin 1 => m) m
  have hl₀ : ∀ φ : Fin (1 + 1) → ℂ,
      multidegreeScalar r l₀ φ = qPow r (2 * r * (-m : ℤ) * (φ 0 - φ 1)) := fun φ => by
    rw [← hs (φ 0) (φ 1)]
    congr 1
    funext i
    fin_cases i <;> rfl
  let D : (Fin (1 + 1) → ℂ) → Module.End ℂ (StateSpace r S) :=
    fun φ => StateSpace.degreeMap S fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  let T : (Fin (1 + 1) → ℂ) → Module.End ℂ (StateSpace r S ⧸ K) :=
    fun φ => K.mapQ K (D φ) fun v hv => hK φ v hv
  have hcomm : ∀ φ ψ, Commute (T φ) (T ψ) := fun φ ψ => by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    refine congrArg (Submodule.Quotient.mk (p := K)) ?_
    refine (LinearMap.congr_fun (StateSpace.degreeMap_comp S
      (fun i => (ψ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) v).trans ?_
    rw [add_comm]
    exact (LinearMap.congr_fun (StateSpace.degreeMap_comp S
      (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (fun i => (ψ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) v).symm
  have hinj : Function.Injective fun (k : Fin (1 + 1) → ℤ) (φ : Fin (1 + 1) → ℂ) =>
      multidegreeScalar r k φ := by
    intro k k' h
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    obtain ⟨α, hα⟩ := exists_qPow_ne_one (r := r) (x := ((k i - k' i : ℤ) : ℂ))
      (Int.cast_ne_zero.2 (sub_ne_zero.2 hi))
    refine hα ?_
    have h1 : multidegreeScalar r k (Pi.single i α) = multidegreeScalar r k' (Pi.single i α) :=
      congrFun h _
    simp only [multidegreeScalar] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same] at h1
    rw [show ((k i - k' i : ℤ) : ℂ) * α = k i * α + -(k' i * α) by push_cast; ring, mul_add,
      qPow_add, mul_neg, qPow_neg, h1, mul_inv_cancel₀]
    exact qPow_ne_zero _ _
  have hind : iSupIndep fun k : Fin (1 + 1) → ℤ =>
      ⨅ φ, Module.End.maxGenEigenspace (T φ) (multidegreeScalar r k φ) :=
    (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T fun φ ψ μ =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm ψ φ) μ).comp hinj
  have hpart : ∀ l, (multidegreePart S l).map K.mkQ ≤
      ⨅ φ, Module.End.maxGenEigenspace (T φ) (multidegreeScalar r l φ) := by
    intro l
    rintro _ ⟨v, hv, rfl⟩
    refine Submodule.mem_iInf _ |>.2 fun φ =>
      Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_)
    exact (congrArg K.mkQ ((mem_multidegreePart_iff S l v).1 hv φ)).trans (map_smul _ _ _)
  have hmk : K.mkQ w ∈ ⨅ φ, Module.End.maxGenEigenspace (T φ) (multidegreeScalar r l₀ φ) := by
    refine Submodule.mem_iInf _ |>.2 fun φ =>
      Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_)
    rw [hl₀ φ]
    exact ((Submodule.Quotient.eq K).2 (hwK φ)).trans (map_smul K.mkQ _ _)
  let U := ⨆ (l : Fin (1 + 1) → ℤ) (_ : l ≠ l₀), multidegreePart S l
  have hwU : w ∉ K ⊔ U := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    have hb' : K.mkQ w ∈ U.map K.mkQ := ⟨b, hb, by
      rw [← hab, map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero K).2 ha, zero_add]⟩
    simp only [U, Submodule.map_iSup] at hb'
    exact hw ((Submodule.Quotient.mk_eq_zero K).1 (Submodule.disjoint_def.1 (hind l₀) _ hmk
      (iSup₂_mono (fun l _ => hpart l) hb')))
  refine ⟨K ⊔ U, w, hwU, fun φ => Submodule.mem_sup_left ?_,
    fun l hl => le_sup_of_le_right (le_iSup₂_of_le l hl le_rfl), fun htop hbot => hwU ?_⟩
  · rw [hl₀ φ]
    exact hwK φ
  · have hle : (⊤ : Submodule ℂ (StateSpace r S)) ≤ K ⊔ U := by
      rw [← htop]
      refine iSup_le fun l => ?_
      rcases eq_or_ne l l₀ with rfl | hl
      · exact le_of_eq_of_le hbot bot_le
      · exact le_sup_of_le_right (le_iSup₂_of_le l hl le_rfl)
    exact hle Submodule.mem_top


/-- The direction of the operator of `V_k(S)`: if the vector of `W` has the multidegree `k`, then
the cobordism whose class exceeds that of `W` by `φ j - φ i` on every path from the `i`-th to the
`j`-th base point has `q ^ (-2 r' φ(k))` times its vector. -/
theorem of_degreeShift_eq_smul_of_mem_multidegreePart {S E : DecoratedSurface r}
    [IsEmpty E.surface.carrier] (W : DecoratedCobordism E S) {k : Fin S.numComponentsB → ℤ}
    (hW : StateSpace.of W ∈ multidegreePart S k) (φ : Fin S.numComponentsB → ℂ) :
    (∀ (i j : Fin S.numComponentsB) (y₀ y₁ : ↥(W.graph.support)ᶜ)
      (h₀ : y₀ ∈ W.graph.basePoints) (h₁ : y₁ ∈ W.graph.basePoints) (γ : Path y₀ y₁),
      W.toBordismB.outEnd (S.base i) = (y₀ : W.toBordismB.carrier) →
      W.toBordismB.outEnd (S.base j) = (y₁ : W.toBordismB.carrier) →
        AlgebraicTopology.relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            h₀ h₁ γ (W.degreeShift fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).cohomologyClass =
          AlgebraicTopology.relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            h₀ h₁ γ W.cohomologyClass +
            ((φ j : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) - φ i)) ∧
      StateSpace.of (W.degreeShift fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        multidegreeScalar r k φ • StateSpace.of W := by
  obtain ⟨c, hc, rfl, hW'⟩ :=
    StateSpace.degreeMap_evalPath (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W
  exact ⟨hc, hW'.symm.trans ((mem_multidegreePart_iff S k _).1 hW φ)⟩


/-- Where the degree `m` has finite dimension, as Lemma 4.22 of the source says of it, the part of
the multidegree `k = m` of the mirror of `Ŝ_{-m}` is not zero: at the odd levels `r ≥ 2`, for
`m ≠ 0`, it then has a common eigenvector of all classes with the scalars of `(m, -m)`. -/
theorem gradedMultidegreePart_mirrorSphere_ne_bot (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ} (hm : m ≠ 0)
    [FiniteDimensional ℂ
      (StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))))] :
    gradedMultidegreePart (Keychain.mirrorSphere hr (-m)) (fun _ : Fin 1 => m) m
      (Fin.sum_univ_one _) ≠ ⊥ := by
  classical
  obtain ⟨K, w, hw, hK, hwK⟩ := exists_eigenvector_modulo_sphereMultidegree hr hr2 hm
  obtain ⟨hs, -⟩ := exists_linearMap_degreeMap_sphereMultidegree (r := r) hr hr2 hm
  let S : DecoratedSurface r := (Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))
  let l₀ : Fin (1 + 1) → ℤ := sphereMultidegree (fun _ : Fin 1 => m) m
  let χ₀ : (Fin (1 + 1) → ℂ) → ℂ := fun φ => multidegreeScalar r l₀ φ
  have hχ₀ : ∀ φ : Fin (1 + 1) → ℂ, χ₀ φ = qPow r (2 * r * (-m : ℤ) * (φ 0 - φ 1)) := fun φ => by
    rw [← hs (φ 0) (φ 1)]
    show multidegreeScalar r l₀ φ = _
    congr 1
    funext i
    fin_cases i <;> rfl
  let D : (Fin (1 + 1) → ℂ) → Module.End ℂ (StateSpace r S) :=
    fun φ => StateSpace.degreeMap S fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  let T : (Fin (1 + 1) → ℂ) → Module.End ℂ (StateSpace r S ⧸ K) :=
    fun φ => K.mapQ K (D φ) fun v hv => hK φ v hv
  have hD : ∀ φ ψ, Commute (D φ) (D ψ) := fun φ ψ => by
    show StateSpace.degreeMap S _ * StateSpace.degreeMap S _ =
      StateSpace.degreeMap S _ * StateSpace.degreeMap S _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, StateSpace.degreeMap_comp,
      StateSpace.degreeMap_comp, add_comm]
  have hT : ∀ φ ψ, Commute (T φ) (T ψ) := fun φ ψ =>
    Submodule.linearMap_qext _ (LinearMap.ext fun v =>
      congrArg (Submodule.Quotient.mk (p := K)) (LinearMap.congr_fun (hD φ ψ).eq v))
  have hpow : ∀ (φ : Fin (1 + 1) → ℂ) (μ : ℂ) (n : ℕ) (v : StateSpace r S),
      ((T φ - μ • 1) ^ n : Module.End ℂ (StateSpace r S ⧸ K)) (K.mkQ v) =
        K.mkQ (((D φ - μ • 1) ^ n : Module.End ℂ (StateSpace r S)) v) := by
    intro φ μ n
    induction n with
    | zero => exact fun v => rfl
    | succ n ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      exact congrArg ((T φ - μ • 1) ^ n : Module.End ℂ (StateSpace r S ⧸ K))
        (map_sub K.mkQ (D φ v) (μ • v)).symm
  let G : ((Fin (1 + 1) → ℂ) → ℂ) → Submodule ℂ (StateSpace r S) :=
    fun χ => ⨅ φ, Module.End.maxGenEigenspace (D φ) (χ φ)
  have hG : G χ₀ ≠ ⊥ := by
    intro hbot
    have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
      fun φ ψ μ => Module.End.mapsTo_maxGenEigenspace_of_comm (hT ψ φ) μ
    have htop : ⨆ χ, G χ = ⊤ :=
      Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo D
        (fun φ ψ μ => Module.End.mapsTo_maxGenEigenspace_of_comm (hD ψ φ) μ)
        fun φ => Module.End.iSup_maxGenEigenspace_eq_top (D φ)
    have hmap : ∀ χ, (G χ).map K.mkQ ≤ ⨅ φ, Module.End.maxGenEigenspace (T φ) (χ φ) := by
      intro χ
      rintro _ ⟨v, hv, rfl⟩
      refine (Submodule.mem_iInf _).2 fun φ => ?_
      obtain ⟨n, hn⟩ :=
        (Module.End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 hv φ)
      exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, by rw [hpow, hn, map_zero]⟩
    have hmk : K.mkQ w ∈ ⨅ φ, Module.End.maxGenEigenspace (T φ) (χ₀ φ) := by
      refine (Submodule.mem_iInf _).2 fun φ =>
        Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_)
      rw [hχ₀ φ]
      exact ((Submodule.Quotient.eq K).2 (hwK φ)).trans (map_smul K.mkQ _ _)
    have hle : (⊤ : Submodule ℂ (StateSpace r S)).map K.mkQ ≤
        ⨆ (χ) (_ : χ ≠ χ₀), ⨅ φ, Module.End.maxGenEigenspace (T φ) (χ φ) := by
      rw [← htop, Submodule.map_iSup]
      refine iSup_le fun χ => ?_
      rcases eq_or_ne χ χ₀ with rfl | hne
      · rw [hbot, Submodule.map_bot]; exact bot_le
      · exact (hmap χ).trans
          (le_iSup₂ (f := fun χ (_ : χ ≠ χ₀) =>
            ⨅ φ, Module.End.maxGenEigenspace (T φ) (χ φ)) χ hne)
    exact hw ((Submodule.Quotient.mk_eq_zero K).1 (Submodule.disjoint_def.1 (hind χ₀) _ hmk
      (hle ⟨w, Submodule.mem_top, rfl⟩)))
  obtain ⟨U, ⟨hU₀, hUbot, hUD⟩, hmin⟩ := (wellFounded_lt).has_min
    {U : Submodule ℂ (StateSpace r S) | U ≤ G χ₀ ∧ U ≠ ⊥ ∧ ∀ φ, ∀ v ∈ U, D φ v ∈ U}
    ⟨G χ₀, le_rfl, hG, fun ψ v hv => (Submodule.mem_iInf _).2 fun φ =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (hD φ ψ) (χ₀ φ)
        ((Submodule.mem_iInf _).1 hv φ)⟩
  have hker : ∀ φ, U ≤ LinearMap.ker (D φ - χ₀ φ • 1) := by
    intro φ
    by_contra hne
    refine hmin (U ⊓ LinearMap.ker (D φ - χ₀ φ • 1))
      ⟨inf_le_left.trans hU₀, ?_, fun ψ v hv => ⟨hUD ψ v hv.1, ?_⟩⟩ (inf_lt_left.2 hne)
    · obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).1 hUbot
      obtain ⟨n, hn⟩ :=
        (Module.End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 (hU₀ hu) φ)
      clear hmin hne
      induction n generalizing u with
      | zero => exact absurd hn hu0
      | succ n ih =>
        rw [pow_succ, Module.End.mul_apply] at hn
        by_cases h : (D φ - χ₀ φ • 1) u = 0
        · exact (Submodule.ne_bot_iff _).2 ⟨u, ⟨hu, h⟩, hu0⟩
        · exact ih _ (U.sub_mem (hUD φ u hu) (U.smul_mem _ hu)) h hn
    · have h : D φ v = χ₀ φ • v := sub_eq_zero.1 hv.2
      show D φ (D ψ v) - χ₀ φ • D ψ v = 0
      rw [show D φ (D ψ v) = D ψ (D φ v) from LinearMap.congr_fun (hD φ ψ).eq v, h, map_smul,
        sub_self]
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).1 hUbot
  refine (Submodule.ne_bot_iff _).2 ⟨u, ?_, hu0⟩
  exact (mem_multidegreePart_iff S l₀ u).2 fun φ => sub_eq_zero.1 (hker φ hu)


/-- A vector, not zero and in no quotient, with the multidegree `(m, -m)` for the torsion classes:
for every `n ≥ 1`, at the odd levels `r ≥ 2`, for `m ≠ 0`, some vector of the degree `m` of the
mirror of `Ŝ_{-m}` is not zero and is multiplied by every class whose two values differ by a
multiple of `2 / n` exactly as a vector of the part `𝕍_k` of `k = m` is. -/
theorem exists_ne_zero_eigenvector_torsion_gradedMultidegreePart (hr : Odd r) (hr2 : 2 ≤ r)
    {m : ℤ} (hm : m ≠ 0) (n : ℕ) [NeZero n] :
    ∃ v : StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))), v ≠ 0 ∧
      ∀ φ : Fin (1 + 1) → ℂ, (∃ a : ℤ, φ 0 - φ 1 = 2 * a / n) →
        ∀ x ∈ insert v (gradedMultidegreePart (Keychain.mirrorSphere hr (-m)) (fun _ : Fin 1 => m) m
            (Fin.sum_univ_one _) : Set _),
          StateSpace.degreeMap ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m)))
              (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x =
            qPow r (2 * r * (-m : ℤ) * (φ 0 - φ 1)) • x := by
  classical
  obtain ⟨hs, w, f, c, hc, -, hf⟩ := exists_linearMap_degreeMap_sphereMultidegree hr hr2 hm
  let S : DecoratedSurface r := (Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))
  let q : ℂ → ℂ := fun t => qPow r (2 * r * (-m : ℤ) * t)
  let D : ℂ → Module.End ℂ (StateSpace r S) := fun t =>
    StateSpace.degreeMap S fun i => ((![t, 0] : Fin (1 + 1) → ℂ) i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hadd : ∀ s t v, D s (D t v) = D (t + s) v := fun s t v => by
    refine (LinearMap.congr_fun (StateSpace.degreeMap_comp S _ _) v).trans
      (congrArg (fun φ => StateSpace.degreeMap S φ v) (funext fun i => ?_))
    change Fin (1 + 1) at i
    show (((![t, 0] : Fin (1 + 1) → ℂ) i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) +
      ((![s, 0] : Fin (1 + 1) → ℂ) i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) = _
    fin_cases i <;> simp
  have hper : ∀ t (a : ℤ), D (t + 2 * a) = D t := fun t a => by
    refine congrArg (StateSpace.degreeMap S) (funext fun i => ?_)
    change Fin (1 + 1) at i
    fin_cases i
    · exact (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨a, by simp [mul_comm]⟩)
    · rfl
  have hq : ∀ s t, q (s + t) = q s * q t := fun s t => by
    simp only [q]
    rw [← qPow_add, mul_add]
  have hqper : ∀ a : ℤ, q (2 * a) = 1 := fun a =>
    (qPow_eq_one_iff (NeZero.ne r) _).2 ⟨2 * (-m) * a, by push_cast; ring⟩
  let g : ℂ := Complex.I
  have hg : ∀ (j : ℕ) (k : ℤ), g + 2 * (j : ℂ) / n - 0 ≠ k := fun j k h => by
    simpa [g, Complex.div_im] using congrArg Complex.im h
  let u : ℕ → StateSpace r S := fun j => (q (g + 2 * (j : ℂ) / n))⁻¹ • D (g + 2 * (j : ℂ) / n) w
  have hu : ∀ j, u (j + n) = u j := fun j => by
    have e : g + 2 * ((j + n : ℕ) : ℂ) / n = g + 2 * (j : ℂ) / n + 2 * ((1 : ℤ) : ℂ) := by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
      push_cast
      field_simp
      ring
    simp only [u]
    rw [e, hper, hq, hqper, mul_one]
  let v := ∑ j ∈ Finset.range n, u j
  have hfv : f v = n * c := by
    simp only [v, map_sum, u, map_smul]
    rw [Finset.sum_congr rfl fun (j : ℕ) _ => show (q (g + 2 * (j : ℂ) / n))⁻¹ •
      f (D (g + 2 * (j : ℂ) / n) w) = c by
        refine (congrArg ((q (g + 2 * (j : ℂ) / n))⁻¹ • ·) ((congrArg (fun φ => f (StateSpace.degreeMap S φ w))
          (funext fun i => ?_)).trans (hf _ 0 fun k => hg j k))).trans ?_
        · change Fin (1 + 1) at i
          fin_cases i <;> rfl
        rw [sub_zero, smul_eq_mul, mul_left_comm]
        exact (congrArg (c * ·) (inv_mul_cancel₀ (qPow_ne_zero _ _))).trans (mul_one c),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hv : v ≠ 0 := fun h => by
    rw [h, map_zero] at hfv
    exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)) hc hfv.symm
  have hstep : ∀ j, D (2 / n) (u j) = q (2 / n) • u (j + 1) := fun j => by
    simp only [u]
    rw [map_smul, hadd, smul_smul,
      show g + 2 * ((j + 1 : ℕ) : ℂ) / n = g + 2 * (j : ℂ) / n + 2 / n by push_cast; ring,
      hq (g + 2 * (j : ℂ) / n), mul_inv, mul_left_comm,
      mul_inv_cancel₀ (show q (2 / n) ≠ 0 from qPow_ne_zero _ _), mul_one]
  have hshift : ∀ a : ℕ, D (2 * a / n) v = q (2 * a / n) • v := by
    intro a
    induction a with
    | zero =>
      simp only [q, Nat.cast_zero, mul_zero, zero_div, qPow_zero, one_smul]
      refine (congrArg (fun φ => StateSpace.degreeMap S φ v) (funext fun i => ?_)).trans
        (LinearMap.congr_fun (StateSpace.degreeMap_zero S) v)
      change Fin (1 + 1) at i
      fin_cases i <;> rfl
    | succ a ih =>
      have h1 : D (2 / n) v = q (2 / n) • v := by
        simp only [v, map_sum, hstep, ← Finset.smul_sum]
        congr 1
        have h := (Finset.sum_range_succ' u n).symm.trans (Finset.sum_range_succ u n)
        rw [show u n = u 0 by simpa using hu 0] at h
        exact add_right_cancel h
      rw [show (2 : ℂ) * ((a + 1 : ℕ) : ℂ) / n = 2 * a / n + 2 / n by push_cast; ring, ← hadd, ih,
        map_smul, h1, smul_smul, hq]
  refine ⟨v, hv, fun φ hφ x hx => ?_⟩
  rcases Set.mem_insert_iff.1 hx with rfl | hx
  · obtain ⟨a, ha⟩ := hφ
    obtain ⟨b, k, hbk⟩ : ∃ (b : ℕ) (k : ℤ), a = b + k * n :=
      ⟨(a % n).toNat, a / n, by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg a (Int.natCast_ne_zero.2 (NeZero.ne n))),
          Int.emod_def]; ring⟩
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hab : φ 0 - φ 1 = 2 * (b : ℂ) / n + 2 * (k : ℤ) := by
      rw [ha, hbk]; push_cast; field_simp
    have e : (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        (fun i => ((![φ 0 - φ 1, 0] : Fin (1 + 1) → ℂ) i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) +
          fun _ => ((φ 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
      funext i
      fin_cases i <;> simp
    refine (congrArg (fun ψ => StateSpace.degreeMap S ψ v) e).trans ?_
    refine ((LinearMap.congr_fun (StateSpace.degreeMap_comp S _ _) v).symm.trans ?_)
    refine (LinearMap.congr_fun (StateSpace.degreeMap_const S
      ((φ 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) _).trans ?_
    show D (φ 0 - φ 1) v = q (φ 0 - φ 1) • v
    rw [hab, hper, hq, hqper, mul_one]
    exact hshift b
  · refine ((mem_multidegreePart_iff S _ x).1 hx φ).trans (congrArg (· • x) ?_)
    refine Eq.trans ?_ (hs (φ 0) (φ 1))
    show multidegreeScalar r (sphereMultidegree (fun _ : Fin 1 => m) m) φ = _
    congr 1
    funext i
    fin_cases i <;> rfl

end CGP
