/-
Tests for data of finite Cartan type and their linking parameters.
-/
import Canon.Lemmas.FurtherTheorems.PointedHopf.CartanType
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Lemmas.RootSystem.SmallRank
import Canon.FurtherTheorems.PointedHopf.Datum
import Canon.RootSystem.Witnesses.SmallRank
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Tests for `Canon.FurtherTheorems.PointedHopf.Datum`

Data of finite Cartan type exist for every Cartan matrix of finite type, over finite groups too,
and there is none for the trivial group.  Two vertices without edge can be linked if their
characters are inverse to each other.
-/

noncomputable section

open QuantumGroup

namespace FurtherTheorems.PointedHopf.DatumSanity

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]

/-! ### Data of finite Cartan type -/

/-- **The standard data.** A Cartan matrix of finite type, group elements `g_i` and characters `χ_i`
with `χ_j(g_i) = q ^ (d_i a_ij)` form a datum of finite Cartan type, if no `q ^ (2 d_i)` is one. -/
theorem exists_of_characters (C : CartanDatum (Fin θ)) (hC : C.IsSemisimple) (q : kˣ)
    (hq : ∀ i, q ^ (2 * C.d i) ≠ 1) (g : Fin θ → Γ) (χ : Fin θ → Γ →* kˣ)
    (h : ∀ i j, χ j (g i) = q ^ C.pairing i j) :
    ∃ D : FiniteCartanDatum θ Γ k, D.toCartanDatum = C ∧ D.g = g ∧ D.χ = χ :=
  have hii (i) : χ i (g i) = q ^ (2 * C.d i) := by
    rw [h, CartanDatum.pairing, C.cartan_diag, ← zpow_natCast]
    congr 1
    push_cast
    ring
  ⟨{ toCartanDatum := C
     isSemisimple := hC
     g := g
     χ := χ
     ne_one := fun i => by rw [hii]; exact hq i
     cartan_condition := fun i j => by
      rw [hii, h, h, ← zpow_add, ← zpow_natCast, ← zpow_mul, CartanDatum.pairing,
        CartanDatum.pairing, ← C.symm i j]
      congr 1
      push_cast
      ring }, rfl, rfl, rfl⟩

/-- **Data over finite groups**: at a root of unity `q` of order `l`, which divides no `2 d_i`,
every Cartan matrix of finite type has a datum for the group `(ℤ/l)^θ`. -/
theorem exists_zmod (C : CartanDatum (Fin θ)) (hC : C.IsSemisimple) {l : ℕ} [NeZero l] {q : kˣ}
    (hq : IsPrimitiveRoot q l) (hl : ∀ i, ¬ l ∣ 2 * C.d i) :
    ∃ D : FiniteCartanDatum θ (Multiplicative (Fin θ → ZMod l)) k, D.toCartanDatum = C ∧
      (∀ i, D.g i = .ofAdd (Pi.single i 1)) ∧ ∀ i j, D.χ j (D.g i) = q ^ C.pairing i j := by
  have h1 (i j : Fin θ) : (q ^ C.pairing i j) ^ l = 1 := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hq.pow_eq_one, one_zpow]
  have h2 (i j : Fin θ) : (∏ m, (AddChar.zmodChar l (h1 m j)).toMonoidHom.comp
      (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom _ m)) :
        Multiplicative (Fin θ → ZMod l) →* kˣ) (.ofAdd (Pi.single i 1)) = q ^ C.pairing i j := by
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i]
    · change AddChar.zmodChar l (h1 i j) ((Pi.single i 1 : Fin θ → ZMod l) i) = _
      rw [Pi.single_eq_same]
      simpa using AddChar.zmodChar_apply' (h1 i j) 1
    · intro m _ hm
      change AddChar.zmodChar l (h1 m j) ((Pi.single i 1 : Fin θ → ZMod l) m) = 1
      rw [Pi.single_eq_of_ne hm, AddChar.map_zero_eq_one]
    · simp
  obtain ⟨D, hD, hg, hχ⟩ := exists_of_characters C hC q
    (fun i h => hl i (hq.dvd_of_pow_eq_one _ h)) _ _ h2
  exact ⟨D, hD, congrFun hg, fun i j => by rw [hg, hχ, h2]⟩

/-- **There is no datum for the trivial group**, except for `θ = 0`. -/
theorem isEmpty_of_subsingleton [Subsingleton Γ] : IsEmpty (FiniteCartanDatum (θ + 1) Γ k) :=
  ⟨fun D => D.ne_one 0 (by rw [Subsingleton.elim (D.g 0) 1, map_one])⟩

/-- **The Cartan matrix is of finite type**: two vertices are joined by at most three edges. -/
theorem cartan_mul_cartan_lt_four (D : FiniteCartanDatum θ Γ k) {i j : Fin θ} (h : i ≠ j) :
    D.cartan i j * D.cartan j i < 4 :=
  CartanDatum.IsFiniteType.cartan_mul_cartan_lt_four D.isSemisimple.1 h

/-- **A datum is determined** by the Cartan matrix, the group elements and the characters. -/
theorem eq_of_cartan_eq {D D' : FiniteCartanDatum θ Γ k} (ha : D.cartan = D'.cartan)
    (hg : D.g = D'.g) (hχ : D.χ = D'.χ) : D = D' := by
  have h := FurtherNotions.QuantumGroup.CartanDatum.IsNormalized.eq_of_cartan_eq D'.isSemisimple.2
    D.isSemisimple.2 ha
  cases D
  cases D'
  obtain rfl := h
  obtain rfl := hg
  obtain rfl := hχ
  rfl

/-- **The scalars of two vertices**: `χ_i(g_i) ^ a_ij = χ_j(g_j) ^ a_ji`.  For a double bond one
is the square of the other. -/
theorem zpow_cartan_eq (D : FiniteCartanDatum θ Γ k) (i j : Fin θ) :
    D.χ i (D.g i) ^ D.cartan i j = D.χ j (D.g j) ^ D.cartan j i := by
  rw [← D.cartan_condition, ← D.cartan_condition, mul_comm]

/-! ### Linking parameters -/

open CartanDatum.Witness in
/-- **Quantum `sl₂`**: two vertices without edge, with the same group element and inverse
characters, are linked by any scalar. -/
theorem exists_linking {g : Γ} {χ : Γ →* kˣ} (hχ : χ g ≠ 1) (hg : g * g ≠ 1) (c : k) :
    ∃ (D : FiniteCartanDatum 2 Γ k) (lam : D.LinkingParameters),
      D.cartan 0 1 = 0 ∧ D.g = ![g, g] ∧ D.χ = ![χ, χ⁻¹] ∧ lam.scalar 0 1 = c := by
  have hA (i j : Fin 2) (h : i ≠ j) : typeA1A1.cartan i j = 0 := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  let D : FiniteCartanDatum 2 Γ k :=
    { toCartanDatum := typeA1A1
      isSemisimple := ⟨CartanDatum.isFiniteType_of_fin_two _ (by decide), by decide⟩
      g := ![g, g]
      χ := ![χ, χ⁻¹]
      ne_one := fun i => by fin_cases i <;> simp [hχ]
      cartan_condition := fun i j => by
        fin_cases i <;> fin_cases j <;> simp [typeA1A1, pow_two] }
  refine ⟨D, ⟨Pi.single 0 (Pi.single 1 c), fun i j h => ?_⟩, rfl, rfl, rfl, by simp⟩
  obtain rfl : i = 0 := by_contra fun hi => h (by simp [Pi.single_eq_of_ne hi])
  obtain rfl : j = 1 := by_contra fun hj => h (by simp [Pi.single_eq_of_ne hj])
  refine ⟨by decide, fun h => ?_, hg, mul_inv_cancel χ⟩
  exact absurd (congrArg (Quot.lift id fun i j h => by_contra fun hij => h (hA i j hij)) h)
    (show (0 : Fin 2) ≠ 1 by decide)

variable {D : FiniteCartanDatum θ Γ k} (lam : D.LinkingParameters)

/-- **Linked vertices have inverse scalars**: `χ_i(g_i) χ_j(g_j) = 1` if `λ_ij ≠ 0`. -/
theorem mul_eq_one_of_scalar_ne_zero {i j : Fin θ} (h : lam.scalar i j ≠ 0) :
    D.χ i (D.g i) * D.χ j (D.g j) = 1 := by
  obtain ⟨-, hc, -, hχ⟩ := lam.of_ne_zero i j h
  rw [eq_inv_of_mul_eq_one_left (DFunLike.congr_fun hχ (D.g i)),
    eq_inv_of_mul_eq_one_right (DFunLike.congr_fun hχ (D.g j)), ← mul_inv, D.mul_eq_one hc, inv_one]

/-- **A connected Dynkin diagram has no linking**: all the parameters vanish. -/
theorem scalar_eq_zero_of_connected (h : ∀ i j, D.component i = D.component j) :
    lam.scalar = 0 := by
  ext i j
  by_contra hij
  exact (lam.of_ne_zero i j hij).2.1 (h i j)

/-- **The parameters are determined by the elements `λ_ij (1 - g_i g_j)`** of the group algebra with
`i < j`, the right sides of the linking relations. -/
theorem eq_of_smul_eq {lam lam' : D.LinkingParameters}
    (h : ∀ i j, i < j → lam.scalar i j • (1 - MonoidAlgebra.of k Γ (D.g i * D.g j)) =
      lam'.scalar i j • (1 - MonoidAlgebra.of k Γ (D.g i * D.g j))) : lam = lam' := by
  have key (i j) : lam.scalar i j = lam'.scalar i j := by
    by_contra hne
    obtain ⟨hij, hg⟩ : i < j ∧ D.g i * D.g j ≠ 1 := by
      by_cases h0 : lam.scalar i j = 0
      · have h1 := lam'.of_ne_zero i j fun h1 => hne (h0.trans h1.symm)
        exact ⟨h1.1, h1.2.2.1⟩
      · exact ⟨(lam.of_ne_zero i j h0).1, (lam.of_ne_zero i j h0).2.2.1⟩
    have h1 := h i j hij
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, sub_eq_zero] at h1
    exact h1.elim hne fun h1 => hg (MonoidAlgebra.of_injective (by rw [← h1, map_one]))
  cases lam
  cases lam'
  congr
  exact funext₂ key

/-! ### Orders -/

/-- **Data with constant orders**: at a root of unity `q` of order `l`, prime to all `2 d_i`, every
scalar `χ_i(g_i)` has the order `l`. -/
theorem exists_orderOf_eq (C : CartanDatum (Fin θ)) (hC : C.IsSemisimple) {l : ℕ} [NeZero l]
    (h1 : l ≠ 1) {q : kˣ} (hq : IsPrimitiveRoot q l) (hl : ∀ i, l.Coprime (2 * C.d i)) :
    ∃ D : FiniteCartanDatum θ (Multiplicative (Fin θ → ZMod l)) k, D.toCartanDatum = C ∧
      ∀ i, orderOf (D.χ i (D.g i)) = l := by
  obtain ⟨D, hD, -, h⟩ := exists_zmod C hC hq fun i h => h1 (Nat.Coprime.eq_one_of_dvd (hl i) h)
  refine ⟨D, hD, fun i => ?_⟩
  have e : C.pairing i i = ((2 * C.d i : ℕ) : ℤ) := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  rw [h, e, zpow_natCast, Nat.Coprime.orderOf_pow (by rw [← hq.eq_orderOf]; exact hl i),
    ← hq.eq_orderOf]

/-- **Small quantum groups**: at a root of unity of odd order prime to three, every Cartan matrix of
finite type has a datum with odd orders. -/
theorem exists_hasOddOrders (C : CartanDatum (Fin θ)) (hC : C.IsSemisimple) {l : ℕ} (h1 : l ≠ 1)
    (hodd : Odd l) (h3 : l.Coprime 3) {q : kˣ} (hq : IsPrimitiveRoot q l) :
    ∃ D : FiniteCartanDatum θ (Multiplicative (Fin θ → ZMod l)) k, D.toCartanDatum = C ∧
      D.HasOddOrders := by
  have : NeZero l := ⟨hodd.pos.ne'⟩
  obtain ⟨D, hD, h⟩ := exists_orderOf_eq C hC h1 hq fun i => Nat.Coprime.mul_right
    (Nat.coprime_two_right.2 hodd)
    (hC.coprime_d hodd (fun _ => Nat.prime_three.coprime_iff_not_dvd.1 h3.symm) i)
  exact ⟨D, hD, fun i => by rwa [h], fun i j _ => by rwa [h]⟩

/-- **The orders are constant on the components** of the Dynkin diagram. -/
theorem orderOf_eq_of_component_eq (D : FiniteCartanDatum θ Γ k) [h : D.HasOddOrders] {i j : Fin θ}
    (hij : D.component i = D.component j) :
    orderOf (D.χ i (D.g i)) = orderOf (D.χ j (D.g j)) := by
  have hc : IsOddCartanType D.toCartanDatum fun i => D.χ i (D.g i) :=
    ⟨D.isSemisimple, zpow_cartan_eq D, D.ne_one, h.odd, h.coprime_three⟩
  exact hc.orderOf_eq (component_eq_component_iff.2 hij)

/-- **Even orders are excluded**: no `χ_i(g_i)` is minus one. -/
theorem not_hasOddOrders_of_eq_neg_one {D : FiniteCartanDatum θ Γ k} {i : Fin θ}
    (h : D.χ i (D.g i) = -1) : ¬ D.HasOddOrders := fun hD => by
  have h1 := hD.odd i
  rw [orderOf_eq_prime (p := 2) (by rw [h, neg_one_sq]) (D.ne_one i)] at h1
  exact absurd h1 (by decide)

/-- **Type `G₂` at a root of unity of order nine** is excluded, although all the orders are odd: the
order is nine at the short root and three at the long one. -/
theorem exists_typeG2_not_hasOddOrders {q : kˣ} (hq : IsPrimitiveRoot q 9) :
    ∃ D : FiniteCartanDatum 2 (Multiplicative (Fin 2 → ZMod 9)) k,
      D.toCartanDatum = CartanDatum.typeG2 ∧ (∀ i, Odd (orderOf (D.χ i (D.g i)))) ∧
        ¬ D.HasOddOrders := by
  obtain ⟨D, hD, -, h⟩ := exists_zmod CartanDatum.typeG2
    ⟨CartanDatum.typeG2_isFiniteType_and_isIndecomposable.1, by decide⟩ hq (by decide)
  refine ⟨D, hD, fun i => Odd.of_dvd_nat (n := 9) (by decide) (orderOf_dvd_of_pow_eq_one ?_),
    fun hD' => ?_⟩
  · rw [h, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq.pow_eq_one, one_zpow]
  · have h1 := hD'.coprime_three 0 1 (by rw [hD]; decide)
    rw [h, show CartanDatum.typeG2.pairing 0 0 = (2 : ℕ) by decide, zpow_natCast,
      Nat.Coprime.orderOf_pow (by rw [← hq.eq_orderOf]; decide), ← hq.eq_orderOf] at h1
    exact absurd h1 (by decide)

/-- **The order three is allowed without triple bonds**: at a root of unity of order three the
Cartan matrix of type `B₃` has a datum with odd orders, and all its orders are three. -/
theorem exists_typeB3_hasOddOrders {q : kˣ} (hq : IsPrimitiveRoot q 3) :
    ∃ D : FiniteCartanDatum 3 (Multiplicative (Fin 3 → ZMod 3)) k,
      D.toCartanDatum = CartanDatum.FiniteTypes.typeB 3 ∧ (∀ i, orderOf (D.χ i (D.g i)) = 3) ∧
        D.HasOddOrders := by
  obtain ⟨D, hD, h⟩ := exists_orderOf_eq (CartanDatum.FiniteTypes.typeB 3)
    ⟨CartanDatum.FiniteTypes.isFiniteType_typeB 3, by decide⟩ (by decide) hq (by decide)
  have h1 : ∀ i j : Fin 3, (CartanDatum.FiniteTypes.typeB 3).cartan i j *
      (CartanDatum.FiniteTypes.typeB 3).cartan j i ≠ 3 := by decide
  rw [← hD] at h1
  exact ⟨D, hD, h, fun i => by rw [h]; decide, fun i j hij => (h1 i j hij).elim⟩

end FurtherTheorems.PointedHopf.DatumSanity

end
