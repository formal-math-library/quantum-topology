import Canon.GroupRing.Filtration
import Canon.Lemmas.GroupRing.Filtration
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Tests for the filtration `(ℤ[H])_k`

* the term of index `0` is the image of the group ring, the filtration is increasing and
  multiplicative, and it has the recursive description `q ∈ (ℤ[H])_{k+1} ↔ ∀ h, q (h - 1) ∈
  (ℤ[H])_k`;
* for the infinite cyclic group the filtration is strictly increasing: the inverse of `t - 1`
  lies in `(ℤ[H])_1` and not in `(ℤ[H])_0`;
* for groups of rank at least two (for instance `ℤ × ℤ`) the filtration is constant;
* for the trivial group the term of index `1` is everything;
* for `H = ℤ × ℤ/2` with generators `t` and `s`, the inverse of `t - 1` is not in `(ℤ[H])_1`,
  but its product with `1 + s` (the sum of the torsion elements) is;
* a ring homomorphism from `ℤ[H]` to a field which is non-trivial on `H` extends uniquely to
  the union of the filtration.
-/

namespace GroupRing.FiltrationSanity

open GroupRing

/-- `(ℤ[H])_0` is the image of `ℤ[H]` in `Q(H)`. -/
theorem fractionFiltration_zero (H : Type*) [CommGroup H] :
    fractionFiltration H 0 =
      LinearMap.range
        (Algebra.linearMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))) := by
  ext q
  rw [mem_fractionFiltration_zero_iff]
  rfl

/-- For a finitely generated group (the setting of the source), membership in `(ℤ[H])_k` says
that `q * (h₁ - 1) * ⋯ * (h_k - 1)` is the image of an element of `ℤ[H]` for all
`h₁, …, h_k ∈ H`. -/
theorem mem_iff_of_fg (H : Type*) [CommGroup H] [Group.FG H] (k : ℕ)
    (q : FractionRing (MonoidAlgebra ℤ H)) :
    q ∈ fractionFiltration H k ↔ ∀ h : Fin k → H, ∃ x : MonoidAlgebra ℤ H,
      q * ∏ i, algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))
        (MonoidAlgebra.of ℤ H (h i) - 1) =
      algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H)) x := by
  rw [mem_fractionFiltration_iff]
  exact forall_congr' fun h => ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

/-- The filtration is increasing. -/
theorem fractionFiltration_monotone (H : Type*) [CommGroup H] :
    Monotone (fractionFiltration H) :=
  fractionFiltration_mono

/-- Recursive description: `q ∈ (ℤ[H])_{k+1}` iff `q * (h - 1) ∈ (ℤ[H])_k` for all `h`. -/
theorem mem_succ_iff (H : Type*) [CommGroup H] (k : ℕ) (q : FractionRing (MonoidAlgebra ℤ H)) :
    q ∈ fractionFiltration H (k + 1) ↔ ∀ h : H,
      q * algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))
        (MonoidAlgebra.of ℤ H h - 1) ∈ fractionFiltration H k :=
  mem_fractionFiltration_succ_iff

/-- The filtration is multiplicative: `(ℤ[H])_j * (ℤ[H])_k ⊆ (ℤ[H])_{j+k}`. -/
theorem mul_mem_add (H : Type*) [CommGroup H] (j k : ℕ)
    (p q : FractionRing (MonoidAlgebra ℤ H)) (hp : p ∈ fractionFiltration H j)
    (hq : q ∈ fractionFiltration H k) : p * q ∈ fractionFiltration H (j + k) :=
  mul_mem_fractionFiltration_add hp hq

/-- For `h` of infinite order, `h - 1` is invertible in the ring of fractions, and its inverse
does not lie in `(ℤ[H])_0`. -/
theorem exists_inv_sub_one_not_mem_zero (H : Type*) [CommGroup H] (h : H)
    (hh : ¬ IsOfFinOrder h) :
    ∃ u : FractionRing (MonoidAlgebra ℤ H),
      u * algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))
        (MonoidAlgebra.of ℤ H h - 1) = 1 ∧ u ∉ fractionFiltration H 0 := by
  obtain ⟨v, hv⟩ := isUnit_algebraMap_of_sub_one (R := ℤ) hh
  have hu : (↑v⁻¹ : FractionRing (MonoidAlgebra ℤ H)) *
      algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))
        (MonoidAlgebra.of ℤ H h - 1) = 1 := by
    rw [← hv, Units.inv_mul]
  exact ⟨↑v⁻¹, hu, not_mem_fractionFiltration_zero_of_mul_eq_one hu⟩

/-- In the group ring of the infinite cyclic group, `t - 1` has an inverse in the ring of
fractions which lies in `(ℤ[H])_1` but not in `(ℤ[H])_0 = ℤ[H]`. -/
theorem inv_sub_one_mem_one_not_mem_zero :
    ∃ u : FractionRing (MonoidAlgebra ℤ (Multiplicative ℤ)),
      u * algebraMap (MonoidAlgebra ℤ (Multiplicative ℤ))
        (FractionRing (MonoidAlgebra ℤ (Multiplicative ℤ)))
        (MonoidAlgebra.of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1) - 1) = 1 ∧
      u ∈ fractionFiltration (Multiplicative ℤ) 1 ∧
      u ∉ fractionFiltration (Multiplicative ℤ) 0 := by
  have ht : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [isOfFinOrder_ofAdd_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, h⟩
    simp at h
    omega
  obtain ⟨v, hv⟩ := isUnit_algebraMap_of_sub_one (R := ℤ) ht
  refine ⟨↑v⁻¹, ?_, ?_, ?_⟩
  · rw [← hv, Units.inv_mul]
  · apply mem_fractionFiltration_one_of_mul_eq_one (t := Multiplicative.ofAdd (1 : ℤ))
    · intro h
      rw [Subgroup.mem_zpowers_iff]
      exact ⟨Multiplicative.toAdd h, by rw [← ofAdd_zsmul]; simp⟩
    · rw [← hv, Units.inv_mul]
  · apply not_mem_fractionFiltration_zero_of_mul_eq_one (t := Multiplicative.ofAdd (1 : ℤ))
    rw [← hv, Units.inv_mul]

/-- For the infinite cyclic group the filtration is strictly increasing. -/
theorem strictMono_int : StrictMono (fractionFiltration (Multiplicative ℤ)) := by
  obtain ⟨u, hu, hu1, hu0⟩ := inv_sub_one_mem_one_not_mem_zero
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hmem : ∀ k : ℕ, u ^ k ∈ fractionFiltration (Multiplicative ℤ) k := by
    intro k
    induction k with
    | zero =>
      simpa using algebraMap_mem_fractionFiltration (1 : MonoidAlgebra ℤ (Multiplicative ℤ)) 0
    | succ k ih => rw [pow_succ]; exact mul_mem_fractionFiltration_add ih hu1
  have hnot : ∀ k : ℕ, u ^ (k + 1) ∉ fractionFiltration (Multiplicative ℤ) k := by
    intro k
    induction k with
    | zero => simpa using hu0
    | succ k ih =>
      intro h
      have := mem_fractionFiltration_succ_iff.mp h (Multiplicative.ofAdd 1)
      rw [pow_succ, mul_assoc, hu, mul_one] at this
      exact ih this
  exact lt_of_le_of_ne (fractionFiltration_mono (Nat.le_succ k))
    fun h => hnot k (h ▸ hmem (k + 1))

/-- For the infinite cyclic group with generator `t`, the term `(ℤ[H])_k` consists of the
fractions `q` with `q * (t - 1) ^ k ∈ ℤ[H]`. -/
theorem mem_int_iff (k : ℕ) (q : FractionRing (MonoidAlgebra ℤ (Multiplicative ℤ))) :
    q ∈ fractionFiltration (Multiplicative ℤ) k ↔
      ∃ x : MonoidAlgebra ℤ (Multiplicative ℤ),
        q * algebraMap (MonoidAlgebra ℤ (Multiplicative ℤ))
          (FractionRing (MonoidAlgebra ℤ (Multiplicative ℤ)))
          (MonoidAlgebra.of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1) - 1) ^ k =
        algebraMap (MonoidAlgebra ℤ (Multiplicative ℤ))
          (FractionRing (MonoidAlgebra ℤ (Multiplicative ℤ))) x := by
  have ht : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [isOfFinOrder_ofAdd_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, h⟩
    simp at h
    omega
  have hgen : ∀ h : Multiplicative ℤ, h ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) := by
    intro h
    rw [Subgroup.mem_zpowers_iff]
    exact ⟨Multiplicative.toAdd h, by rw [← ofAdd_zsmul]; simp⟩
  rw [mem_fractionFiltration_iff_of_zpowers hgen ht]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

/-- If `H` contains two multiplicatively independent elements, the filtration is constant. -/
theorem eq_zero_of_independent (H : Type*) [CommGroup H] (t₁ t₂ : H)
    (hind : ∀ m n : ℤ, t₁ ^ m * t₂ ^ n = 1 → m = 0 ∧ n = 0) (k : ℕ) :
    fractionFiltration H k = fractionFiltration H 0 :=
  fractionFiltration_eq_zero_of_independent hind k

/-- For the free abelian group of rank two the filtration is constant. -/
theorem eq_zero_int_prod_int (k : ℕ) :
    fractionFiltration (Multiplicative (ℤ × ℤ)) k =
      fractionFiltration (Multiplicative (ℤ × ℤ)) 0 := by
  apply fractionFiltration_eq_zero_of_independent (t₁ := Multiplicative.ofAdd (1, 0))
    (t₂ := Multiplicative.ofAdd (0, 1))
  intro m n h
  rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, ofAdd_eq_one] at h
  simpa using h

/-- For the trivial group, `h - 1 = 0` for the only `h`, and `(ℤ[H])_1` is all of `Q(H)`. -/
theorem one_eq_top_of_subsingleton (H : Type*) [CommGroup H] [Subsingleton H] :
    fractionFiltration H 1 = ⊤ := by
  rw [eq_top_iff]
  intro q _
  rw [mem_fractionFiltration_succ_iff]
  intro h
  rw [Subsingleton.elim h 1, map_one, sub_self, map_zero, mul_zero]
  exact zero_mem _

/-- In `H = ℤ × ℤ/2`, with `t = (1, 0)` of infinite order and `s = (0, 1)` of order two, an
inverse `u` of `t - 1` does not lie in `(ℤ[H])_1`, because `u * (s - 1)` is not in `ℤ[H]`;
but `(1 + s) * u` lies in `(ℤ[H])_1`, and not in `(ℤ[H])_0`. -/
theorem int_prod_zmod_two (u : FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2))))
    (hu : u * algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)))
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2))))
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ZMod 2)) (Multiplicative.ofAdd (1, 0)) - 1) = 1) :
    u ∉ fractionFiltration (Multiplicative (ℤ × ZMod 2)) 1 ∧
    algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)))
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2))))
        (1 + MonoidAlgebra.of ℤ (Multiplicative (ℤ × ZMod 2)) (Multiplicative.ofAdd (0, 1))) * u ∈
      fractionFiltration (Multiplicative (ℤ × ZMod 2)) 1 ∧
    algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)))
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2))))
        (1 + MonoidAlgebra.of ℤ (Multiplicative (ℤ × ZMod 2)) (Multiplicative.ofAdd (0, 1))) * u ∉
      fractionFiltration (Multiplicative (ℤ × ZMod 2)) 0 := by
  have hinj := IsFractionRing.injective (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)))
    (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2))))
  -- the ring homomorphism `ℤ[H] → ℤ[ℤ/2]` forgetting `t`
  let p : Multiplicative (ℤ × ZMod 2) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ (ZMod 2))
  let ψ := MonoidAlgebra.mapDomainRingHom ℤ p
  have hψ : ∀ h, ψ (MonoidAlgebra.of ℤ _ h) = MonoidAlgebra.of ℤ _ (p h) := by
    intro h
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single]
  have hψt : ψ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (1, 0)) - 1) = 0 := by
    rw [RingHom.map_sub, hψ, RingHom.map_one]
    have : p (Multiplicative.ofAdd (1, 0)) = 1 := rfl
    rw [this, map_one, sub_self]
  -- any `x` with `algebraMap x = algebraMap y * u` has `ψ y = 0`
  have hkey : ∀ x y : MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)),
      algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)))
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)))) y * u =
      algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)))
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ZMod 2)))) x → ψ y = 0 := by
    intro x y hxy
    have h1 : y = x * (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (1, 0)) - 1) := by
      apply hinj
      rw [map_mul, ← hxy, mul_assoc, hu, mul_one]
    rw [h1, RingHom.map_mul, hψt, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    rw [mem_fractionFiltration_succ_iff] at h1
    obtain ⟨x, hx⟩ := mem_fractionFiltration_zero_iff.mp (h1 (Multiplicative.ofAdd (0, 1)))
    have := hkey x (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (0, 1)) - 1) (by rw [hx, mul_comm])
    rw [RingHom.map_sub, hψ, RingHom.map_one, sub_eq_zero] at this
    have h2 := MonoidAlgebra.of_injective this
    revert h2
    decide
  · apply algebraMap_mul_mem_fractionFiltration_one _ hu
    intro h
    refine ⟨(Multiplicative.toAdd h).1, ?_⟩
    have hs : (Multiplicative.ofAdd ((0, 1) : ℤ × ZMod 2)) * Multiplicative.ofAdd (0, 1) = 1 := by
      decide
    have hh : h = Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2) ^ (Multiplicative.toAdd h).1 ∨
        h = Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2) ^ (Multiplicative.toAdd h).1 *
          Multiplicative.ofAdd (0, 1) := by
      obtain ⟨⟨a, b⟩, rfl⟩ : ∃ ab, h = Multiplicative.ofAdd ab := ⟨Multiplicative.toAdd h, rfl⟩
      rw [← ofAdd_zsmul, ← ofAdd_add]
      fin_cases b
      · left
        simp
        rfl
      · right
        simp
        rfl
    rcases hh with hh | hh
    · rw [← hh]
    · have hS : MonoidAlgebra.of ℤ (Multiplicative (ℤ × ZMod 2)) (Multiplicative.ofAdd (0, 1)) *
          MonoidAlgebra.of ℤ (Multiplicative (ℤ × ZMod 2)) (Multiplicative.ofAdd (0, 1)) = 1 := by
        rw [← map_mul, hs, map_one]
      conv_lhs => rw [hh]
      rw [map_mul]
      linear_combination MonoidAlgebra.of ℤ (Multiplicative (ℤ × ZMod 2))
        (Multiplicative.ofAdd (1, 0) ^ (Multiplicative.toAdd h).1) * hS
  · intro h0
    obtain ⟨x, hx⟩ := mem_fractionFiltration_zero_iff.mp h0
    have := hkey x (1 + MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (0, 1))) hx.symm
    rw [RingHom.map_add, hψ, RingHom.map_one] at this
    have h2 := congrArg (fun y => y.coeff 1) this
    have hp : p (Multiplicative.ofAdd (0, 1)) ≠ 1 := by decide
    simp [MonoidAlgebra.of_apply, hp] at h2

/-- The union of the terms of the filtration is (the underlying set of) a subalgebra of the
ring of fractions. -/
theorem exists_subalgebra_eq_iUnion (H : Type*) [CommGroup H] :
    ∃ S : Subalgebra (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H)),
      (S : Set (FractionRing (MonoidAlgebra ℤ H))) =
        ⋃ k, (fractionFiltration H k : Set (FractionRing (MonoidAlgebra ℤ H))) :=
  ⟨fractionFiltrationUnion H, coe_fractionFiltrationUnion⟩

/-- A ring homomorphism `φ` from `ℤ[H]` to a field which is not trivial on `H` extends
uniquely to a ring homomorphism on the union `S` of the filtration. -/
theorem existsUnique_extension (H : Type*) [CommGroup H] (F : Type*) [Field F]
    (φ : MonoidAlgebra ℤ H →+* F) (h₀ : H) (hφ : φ (MonoidAlgebra.of ℤ H h₀) ≠ 1)
    (S : Subalgebra (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H)))
    (hS : (S : Set (FractionRing (MonoidAlgebra ℤ H))) =
      ⋃ k, (fractionFiltration H k : Set (FractionRing (MonoidAlgebra ℤ H)))) :
    ∃! ψ : S →+* F, ∀ x : MonoidAlgebra ℤ H,
      ψ (algebraMap (MonoidAlgebra ℤ H) S x) = φ x := by
  refine existsUnique_extension_of_forall_mem_fractionFiltration S (fun q hq => ?_) φ h₀ hφ
  have : q ∈ (S : Set (FractionRing (MonoidAlgebra ℤ H))) := hq
  rw [hS] at this
  simpa using this

end GroupRing.FiltrationSanity
