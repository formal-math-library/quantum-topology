/-
The relations of the genus two knot operators on all rational functions.
-/
import Canon.Lemmas.DAHA.GenusTwo.TwistFamily

/-!
# The algebra of genus two knot operators

A q-difference operator in three variables is determined by its values on the symmetric Laurent
polynomials.  So the algebra that the six knot operators generate on all rational functions is
isomorphic to the spherical DAHA, by restriction, and the six operators satisfy there the
commutation relations, the q-Serre relations and the two triple relations of Arthamonov and
Shakirov.  The automorphism `b_{ij}` sends the operator of an `A` loop that crosses `B_{ij}` to a
q-commutator.

## Main results

* `Checks.KnotAlgebra.eq_of_eqOn_symmetric`
* `Checks.KnotAlgebra.exists_algEquiv_sphericalDAHA`
* `Checks.KnotAlgebra.knotOperator_relations`
* `Checks.KnotAlgebra.exists_isBAutomorphism_knotOperator`
-/

noncomputable section

namespace Checks.KnotAlgebra

open GenusTwoDAHA

variable {K : Type*} [Field K] {u w : Kˣ}

/-- Two q-difference operators that agree on the symmetric polynomials are equal. -/
theorem eq_of_eqOn_symmetric {U : K} (h : IsGeneric ((u : K) ^ 2) U)
    {d d' : Module.End K (RatFun K)} (hd : d ∈ qDifferenceOperators K (u ^ 2))
    (hd' : d' ∈ qDifferenceOperators K (u ^ 2)) (he : ∀ v ∈ symmetricPolynomials K, d v = d' v) :
    d = d' := by
  obtain ⟨a, ha⟩ := (underlyingHom_bijective u h).2 ⟨d, hd⟩
  obtain ⟨b, hb⟩ := (underlyingHom_bijective u h).2 ⟨d', hd'⟩
  have ha : underlying u a.1 = d := congrArg Subtype.val ha
  have hb : underlying u b.1 = d' := congrArg Subtype.val hb
  have hab : a.1 = b.1 := eq_of_eqOn_shiftOrbit u h (symAlgebra K) symVar_mem a.2 b.2 fun v hv => by
    rw [← shiftOrbit_underlying u a.2, ← shiftOrbit_underlying u b.2, ha, hb,
      he v (symAlgebra_le hv)]
  rw [← ha, ← hb, hab]

/-- The knot operators are q-difference operators. -/
theorem knotOperator_mem_operators (l : Loop) :
    knotOperator u w l ∈ qDifferenceOperators K (u ^ 2) := by
  cases l with
  | B k => exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
  | A k => exact sum_mem fun a _ => sum_mem fun b _ =>
      mul_mem (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)) (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))

variable (u w) in
/-- The algebra of genus two knot operators on the rational functions. -/
def knotAlgebra : Subalgebra K (Module.End K (RatFun K)) :=
  Algebra.adjoin K (Set.range (knotOperator u w))

/-- The algebra of knot operators consists of q-difference operators. -/
theorem knotAlgebra_le : knotAlgebra u w ≤ qDifferenceOperators K (u ^ 2) :=
  Algebra.adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact knotOperator_mem_operators l)

variable [CharZero K]

/-- An element of the algebra of knot operators preserves the symmetric polynomials. -/
theorem mapsTo_symmetric (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    {d : Module.End K (RatFun K)} (hd : d ∈ knotAlgebra u w) :
    ∀ v ∈ symmetricPolynomials K, d v ∈ symmetricPolynomials K := by
  induction hd using Algebra.adjoin_induction with
  | mem d hd => obtain ⟨l, rfl⟩ := hd; exact fun v hv => knotOperator_mem h l hv
  | algebraMap r => exact fun v hv => Submodule.smul_mem _ r hv
  | add a b _ _ ha hb => exact fun v hv => add_mem (ha v hv) (hb v hv)
  | mul a b _ _ ha hb => exact fun v hv => ha _ (hb v hv)

/-- The restriction of the algebra of knot operators to the symmetric polynomials. -/
def restriction (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    knotAlgebra u w →ₐ[K] Module.End K (symmetricPolynomials K) where
  toFun d := d.1.restrict (mapsTo_symmetric h d.2)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The restriction to the symmetric polynomials is injective. -/
theorem restriction_injective (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    Function.Injective (restriction h) := fun a b hab =>
  Subtype.ext (eq_of_eqOn_symmetric h (knotAlgebra_le a.2) (knotAlgebra_le b.2) fun v hv =>
    congrArg Subtype.val (LinearMap.congr_fun hab ⟨v, hv⟩))

/-- The restrictions of the algebra of knot operators form the spherical DAHA. -/
theorem range_restriction (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    (restriction h).range = sphericalDAHA u w := by
  rw [sphericalDAHA_eq_adjoin h]
  refine le_antisymm ?_ (Algebra.adjoin_le_iff.2 ?_)
  · rintro _ ⟨⟨d, hd⟩, rfl⟩
    induction hd using Algebra.adjoin_induction with
    | mem d hd => obtain ⟨l, rfl⟩ := hd; exact Algebra.subset_adjoin ⟨l, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  · rintro _ ⟨l, rfl⟩
    exact ⟨⟨_, Algebra.subset_adjoin ⟨l, rfl⟩⟩, rfl⟩

/-- The algebra that the six operators generate on all rational functions is isomorphic to the
spherical DAHA, each operator corresponding to its restriction. -/
theorem exists_algEquiv_sphericalDAHA (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    ∃ e : knotAlgebra u w ≃ₐ[K] sphericalDAHA u w,
      ∀ d, IsRestriction (e d : Module.End K (symmetricPolynomials K)) d :=
  ⟨(AlgEquiv.ofInjective _ (restriction_injective h)).trans
    (Subalgebra.equivOfEq _ _ (range_restriction h)), fun _ _ => rfl⟩

omit [CharZero K] in
/-- A double q-commutator that returns the inner element is a q-Serre relation. -/
theorem serre_of_qBracket {R : Type*} [Ring R] [Algebra K R] {r : K} (hr : r ≠ 0)
    (hz : r ^ 2 - r⁻¹ ^ 2 ≠ 0) {x y : R} (hxy : qBracket r x (qBracket r y x) = y) :
    (r ^ 2 - r⁻¹ ^ 2) ^ 2 • y =
      -(x * x * y) + (r ^ 2 + r⁻¹ ^ 2) • (x * y * x) - y * x * x := by
  rw [qBracket_double hr, inv_pow, inv_smul_eq_iff₀ (pow_ne_zero 2 hz)] at hxy
  rw [← hxy, mul_assoc, mul_assoc, mul_assoc]
  abel

omit [CharZero K] in
/-- The two triple relations follow from the equality of two double q-commutators, taken in both
orders of the outer elements. -/
theorem triple_of_qBracket {R : Type*} [Ring R] [Algebra K R] {r : K}
    (hr : r ≠ 0) (hz : r ^ 2 - r⁻¹ ^ 2 ≠ 0) {a a' a'' b b' b'' : R} (ha : Commute a' a'')
    (hb : Commute b' b'')
    (h₁ : qBracket r a' (qBracket r b a'') = qBracket r (qBracket r b' a) b'')
    (h₂ : qBracket r a'' (qBracket r b a') = qBracket r (qBracket r b'' a) b') :
    b' * a * b'' - b'' * a * b' = a' * b * a'' - a'' * b * a' ∧
      a * b'' * b' - (r ^ 2 + r⁻¹ ^ 2) • (b'' * a * b') + b' * b'' * a =
        a'' * a' * b - (r ^ 2 + r⁻¹ ^ 2) • (a'' * b * a') + b * a' * a'' := by
  have e : ∀ x y : R, (r ^ 2 - r⁻¹ ^ 2) • qBracket r x y = r • (x * y) - r⁻¹ • (y * x) :=
    fun x y => smul_inv_smul₀ hz _
  have f : ∀ x y : R, (r ^ 2 - r⁻¹ ^ 2) ^ 2 • qBracket r x y =
      (r ^ 2 - r⁻¹ ^ 2) • (r • (x * y) - r⁻¹ • (y * x)) := fun x y => by
    rw [sq (r ^ 2 - _), mul_smul, e]
  have g : ∀ x y : R, r ^ 2 • (x * y) = r • r • (x * y) ∧ r⁻¹ ^ 2 • (x * y) = r⁻¹ • r⁻¹ • (x * y) :=
    fun x y => by simp only [sq, mul_smul, and_self]
  have e₁ : ∀ x y z : R, (r ^ 2 - r⁻¹ ^ 2) ^ 2 • qBracket r x (qBracket r y z) =
      r ^ 2 • (x * y * z) + r⁻¹ ^ 2 • (z * y * x) - x * z * y - y * z * x := fun x y z => by
    have : (r ^ 2 - r⁻¹ ^ 2) • (r • (x * qBracket r y z) - r⁻¹ • (qBracket r y z * x)) =
        r • (x * (r ^ 2 - r⁻¹ ^ 2) • qBracket r y z) -
          r⁻¹ • ((r ^ 2 - r⁻¹ ^ 2) • qBracket r y z * x) := by
      rw [smul_sub, smul_comm _ r, smul_comm _ r⁻¹, mul_smul_comm, smul_mul_assoc]
    rw [f, this, e]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, ← mul_assoc, g,
      smul_inv_smul₀ hr, inv_smul_smul₀ hr]
    abel
  have e₂ : ∀ x y z : R, (r ^ 2 - r⁻¹ ^ 2) ^ 2 • qBracket r (qBracket r x y) z =
      r ^ 2 • (x * y * z) + r⁻¹ ^ 2 • (z * y * x) - y * x * z - z * x * y := fun x y z => by
    have : (r ^ 2 - r⁻¹ ^ 2) • (r • (qBracket r x y * z) - r⁻¹ • (z * qBracket r x y)) =
        r • ((r ^ 2 - r⁻¹ ^ 2) • qBracket r x y * z) -
          r⁻¹ • (z * (r ^ 2 - r⁻¹ ^ 2) • qBracket r x y) := by
      rw [smul_sub, smul_comm _ r, smul_comm _ r⁻¹, mul_smul_comm, smul_mul_assoc]
    rw [f, this, e]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, ← mul_assoc, g,
      smul_inv_smul₀ hr, inv_smul_smul₀ hr]
    abel
  have k₁ := congrArg ((r ^ 2 - r⁻¹ ^ 2) ^ 2 • ·) h₁
  have k₂ := congrArg ((r ^ 2 - r⁻¹ ^ 2) ^ 2 • ·) h₂
  simp only [e₁, e₂] at k₁ k₂
  have c₁ : a'' * a' * b = a' * a'' * b := by rw [ha.eq]
  have c₂ : b * a' * a'' = b * a'' * a' := by rw [mul_assoc, ha.eq, mul_assoc]
  have c₃ : a * b'' * b' = a * b' * b'' := by rw [mul_assoc, ← hb.eq, mul_assoc]
  have c₄ : b' * b'' * a = b'' * b' * a := by rw [hb.eq]
  rw [c₁, c₂, c₃, c₄] at k₂
  have k : b' * a * b'' - b'' * a * b' = a' * b * a'' - a'' * b * a' := by
    refine smul_right_injective R hz ?_
    show (r ^ 2 - r⁻¹ ^ 2) • _ = (r ^ 2 - r⁻¹ ^ 2) • _
    linear_combination (norm := module) k₂ - k₁
  refine ⟨k, ?_⟩
  rw [c₁, c₂, c₃, c₄]
  linear_combination (norm := module) k₁ + r ^ 2 • k

/-- The operator of a loop, as an element of the algebra of knot operators. -/
def generator (u w : Kˣ) (l : Loop) : knotAlgebra u w :=
  ⟨knotOperator u w l, Algebra.subset_adjoin ⟨l, rfl⟩⟩

/-- The six knot operators on all rational functions satisfy the relations of Arthamonov and
Shakirov: the operators of disjoint loops commute; two loops that cross once satisfy the two
q-Serre relations; and the six operators satisfy two triple relations.  Here `u = q^{1/4}`, and
`B i` is the loop whose pair of indices leaves out `i`. -/
theorem knotOperator_relations (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    (∀ i k, Commute (knotOperator u w (.A i)) (knotOperator u w (.A k)) ∧
      Commute (knotOperator u w (.B i)) (knotOperator u w (.B k)) ∧
      Commute (knotOperator u w (.A k)) (knotOperator u w (.B k))) ∧
    (∀ i k, i ≠ k →
      ((u : K) ^ 2 - (u : K)⁻¹ ^ 2) ^ 2 • knotOperator u w (.B k) =
        -(knotOperator u w (.A i) * knotOperator u w (.A i) * knotOperator u w (.B k)) +
          ((u : K) ^ 2 + (u : K)⁻¹ ^ 2) •
            (knotOperator u w (.A i) * knotOperator u w (.B k) * knotOperator u w (.A i)) -
          knotOperator u w (.B k) * knotOperator u w (.A i) * knotOperator u w (.A i) ∧
      ((u : K) ^ 2 - (u : K)⁻¹ ^ 2) ^ 2 • knotOperator u w (.A i) =
        -(knotOperator u w (.B k) * knotOperator u w (.B k) * knotOperator u w (.A i)) +
          ((u : K) ^ 2 + (u : K)⁻¹ ^ 2) •
            (knotOperator u w (.B k) * knotOperator u w (.A i) * knotOperator u w (.B k)) -
          knotOperator u w (.A i) * knotOperator u w (.B k) * knotOperator u w (.B k)) ∧
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      knotOperator u w (.B j) * knotOperator u w (.A i) * knotOperator u w (.B l) -
          knotOperator u w (.B l) * knotOperator u w (.A i) * knotOperator u w (.B j) =
        knotOperator u w (.A j) * knotOperator u w (.B i) * knotOperator u w (.A l) -
          knotOperator u w (.A l) * knotOperator u w (.B i) * knotOperator u w (.A j) ∧
      knotOperator u w (.A i) * knotOperator u w (.B l) * knotOperator u w (.B j) -
          ((u : K) ^ 2 + (u : K)⁻¹ ^ 2) •
            (knotOperator u w (.B l) * knotOperator u w (.A i) * knotOperator u w (.B j)) +
          knotOperator u w (.B j) * knotOperator u w (.B l) * knotOperator u w (.A i) =
        knotOperator u w (.A l) * knotOperator u w (.A j) * knotOperator u w (.B i) -
          ((u : K) ^ 2 + (u : K)⁻¹ ^ 2) •
            (knotOperator u w (.A l) * knotOperator u w (.B i) * knotOperator u w (.A j)) +
          knotOperator u w (.B i) * knotOperator u w (.A j) * knotOperator u w (.A l) := by
  have lift : ∀ x y : knotAlgebra u w, restriction h x = restriction h y →
      (x : Module.End K (RatFun K)) = y :=
    fun x y hxy => congrArg Subtype.val (restriction_injective h hxy)
  let g := generator u w
  let r : K := (u : K) ^ 2 + (u : K)⁻¹ ^ 2
  let z : K := ((u : K) ^ 2 - (u : K)⁻¹ ^ 2) ^ 2
  refine ⟨fun i k => ⟨lift (g (.A i) * g (.A k)) (g (.A k) * g (.A i)) (commute_restricted_A h i k),
    lift (g (.B i) * g (.B k)) (g (.B k) * g (.B i)) (commute_restricted_B h i k),
    lift (g (.A k) * g (.B k)) (g (.B k) * g (.A k)) (commute_restricted_AB h k)⟩,
    fun i k hik => ⟨?_, ?_⟩, fun i j l hij hil hjl => ⟨?_, ?_⟩⟩
  · exact lift (z • g (.B k)) (-(g (.A i) * g (.A i) * g (.B k)) +
      r • (g (.A i) * g (.B k) * g (.A i)) - g (.B k) * g (.A i) * g (.A i))
      (serre_of_qBracket u.ne_zero h.denom_ne_zero (serre_restricted_A h hik))
  · exact lift (z • g (.A i)) (-(g (.B k) * g (.B k) * g (.A i)) +
      r • (g (.B k) * g (.A i) * g (.B k)) - g (.A i) * g (.B k) * g (.B k))
      (serre_of_qBracket u.ne_zero h.denom_ne_zero (serre_restricted_B h hik))
  · exact lift (g (.B j) * g (.A i) * g (.B l) - g (.B l) * g (.A i) * g (.B j))
      (g (.A j) * g (.B i) * g (.A l) - g (.A l) * g (.B i) * g (.A j))
      (triple_of_qBracket u.ne_zero h.denom_ne_zero (commute_restricted_A h j l)
        (commute_restricted_B h j l) (triple_restricted h hij hil hjl)
        (triple_restricted h hil hij hjl.symm)).1
  · exact lift (g (.A i) * g (.B l) * g (.B j) - r • (g (.B l) * g (.A i) * g (.B j)) +
        g (.B j) * g (.B l) * g (.A i))
      (g (.A l) * g (.A j) * g (.B i) - r • (g (.A l) * g (.B i) * g (.A j)) +
        g (.B i) * g (.A j) * g (.A l))
      (triple_of_qBracket u.ne_zero h.denom_ne_zero (commute_restricted_A h j l)
        (commute_restricted_B h j l) (triple_restricted h hij hil hjl)
        (triple_restricted h hil hij hjl.symm)).2

omit [CharZero K] in
/-- The automorphism `b_{ij}` acts on the six knot operators as Arthamonov and Shakirov compute:
it fixes those of the `B` loops and that of the `A` loop disjoint from `B_{ij}`, and sends that of
an `A` loop which crosses `B_{ij}` to `(q^{1/4} A B - q^{-1/4} B A) / (q^{1/2} - q^{-1/2})`. -/
theorem exists_isBAutomorphism_knotOperator {U : K} (h : IsGeneric ((u : K) ^ 2) U) (k : Fin 3) :
    ∃ β : qDifferenceOperators K (u ^ 2) ≃ₐ[K] qDifferenceOperators K (u ^ 2),
      IsBAutomorphism u k β ∧
      (∀ i, β ⟨knotOperator u w (.B i), knotOperator_mem_operators _⟩ =
        ⟨knotOperator u w (.B i), knotOperator_mem_operators _⟩) ∧
      β ⟨knotOperator u w (.A k), knotOperator_mem_operators _⟩ =
        ⟨knotOperator u w (.A k), knotOperator_mem_operators _⟩ ∧
      ∀ i, i ≠ k →
        (β ⟨knotOperator u w (.A i), knotOperator_mem_operators _⟩ : Module.End K (RatFun K)) =
          ((u : K) ^ 2 - (u : K)⁻¹ ^ 2)⁻¹ •
            ((u : K) • (knotOperator u w (.A i) * knotOperator u w (.B k)) -
              (u : K)⁻¹ • (knotOperator u w (.B k) * knotOperator u w (.A i))) := by
  let d : Loop → shiftAlgebra u := fun l =>
    ⟨liftedOperator u w l, liftedAlgebra_le_shiftAlgebra (lifted_mem l)⟩
  have hd : ∀ l, underlyingHom u (d l) = ⟨knotOperator u w l, knotOperator_mem_operators l⟩ :=
    fun l => Subtype.ext (LinearMap.ext fun v =>
      (congrFun (liftedOperator_shiftOrbit u w l v) 0).trans (shiftOrbit_zero u _))
  have hβ : ∀ (l : Loop) (c : shiftAlgebra u), gaugeConj u k (liftedOperator u w l) = c.1 →
      gaugeAutomorphism u h k ⟨knotOperator u w l, knotOperator_mem_operators l⟩ =
        underlyingHom u c := fun l c hc => by
    rw [← hd, gaugeAutomorphism_underlyingHom]
    exact congrArg _ (Subtype.ext hc)
  refine ⟨gaugeAutomorphism u h k, isBAutomorphism_gaugeAutomorphism h k,
    fun i => (hβ _ (d (.B i)) (gaugeConj_lifted_B u w k i)).trans (hd _),
    (hβ _ (d (.A k)) (gaugeConj_lifted_A_self u w k)).trans (hd _), fun i hik => ?_⟩
  rw [hβ (.A i) (((u : K) ^ 2 - (u : K)⁻¹ ^ 2)⁻¹ •
    ((u : K) • (d (.A i) * d (.B k)) - (u : K)⁻¹ • (d (.B k) * d (.A i))))
    (gaugeConj_lifted_A u w h hik.symm)]
  refine LinearMap.ext fun v => ?_
  show (((u : K) ^ 2 - (u : K)⁻¹ ^ 2)⁻¹ •
    ((u : K) • liftedOperator u w (.A i) (liftedOperator u w (.B k) (shiftOrbit u v)) -
      (u : K)⁻¹ • liftedOperator u w (.B k) (liftedOperator u w (.A i) (shiftOrbit u v)))) 0 = _
  simp only [liftedOperator_shiftOrbit, Pi.smul_apply, Pi.sub_apply, shiftOrbit_zero,
    LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply]

end Checks.KnotAlgebra
