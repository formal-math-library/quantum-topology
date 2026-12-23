/-
The value of a knot invariant on the closures of braids, extended to the group rings of the
braid groups.
-/
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Knot.ConnectedSum
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# An invariant of knots on the group rings of the braid groups

Let `v` be a map from the knots in `ℝ³` to an abelian group.  Its value on a braid
(`Braid.knotValue`) is the value of `v` on a knot that closes the braid, and `0` if no knot
closes it; the linear extension to the group ring of the braid group on `N` strands is
`Braid.closureSum v N`.  This is the functional `Φ` of the closure model of the Goussarov
groups.

The functional is a trace (`Braid.closureSum_mul_comm`): it does not see conjugations, since
conjugate braids have the same closures.  It does not change when a second block of strands
carrying the cycle braid is added and joined to the first block by one crossing
(`Braid.closureSum_double`): the new braid is obtained from the old one by stabilisations and
conjugations.  And for an additive invariant it is additive on two blocks joined by one
crossing (`Braid.closureSum_block_of`), because the closure of such a braid is a connected sum
of the closures of the blocks.

## Main definitions and statements

* `Braid.knotValue`, `Braid.closureSum`: the functional.
* `Braid.closureSum_of`: its value on a braid that a knot closes.
* `Braid.closureSum_mul_comm`, `Braid.closureSum_conj`, `Braid.closureSum_rotate`: the trace
  property, and the rotation of a factor through a braid.
* `Braid.closureSum_of_mul_of_forall`: a pure braid that does not change the value of the
  closures may be cancelled.
* `Braid.isClosure_block_cycleBraid_iff`, `Braid.closureSum_double`: doubling.
* `Braid.closureSum_block_of`: additivity on two blocks joined by a crossing.
-/

open scoped Manifold

namespace Braid

variable {A : Type*} [AddCommGroup A] {N : ℕ}
  (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)

/-! ### The functional -/

/-- The value of a map `v` on the knots at a braid: the value of `v` on a knot that closes the
braid, and `0` if no knot closes it.  For an invariant `v` it does not depend on the knot
(`Braid.knotValue_eq`). -/
noncomputable def knotValue (β : BraidGroup N) : A :=
  open Classical in
  if h : ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    IsClosure β K then v h.choose else 0

/-- The functional `Φ` of the closure model: the linear extension of `Braid.knotValue` to
the group ring of the braid group on `N` strands. -/
noncomputable def closureSum (N : ℕ) : MonoidAlgebra ℤ (BraidGroup N) →+ A :=
  (Finsupp.liftAddHom fun β => zmultiplesHom A (knotValue v β)).comp
    (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := BraidGroup N)).toAddMonoidHom

/-- The functional on a multiple of a braid. -/
theorem closureSum_single (β : BraidGroup N) (c : ℤ) :
    closureSum v N (MonoidAlgebra.single β c) = c • knotValue v β := by
  simp [closureSum]

/-- The functional on a braid. -/
theorem closureSum_of_eq (β : BraidGroup N) :
    closureSum v N (MonoidAlgebra.of ℤ (BraidGroup N) β) = knotValue v β := by
  rw [MonoidAlgebra.of_apply, closureSum_single, one_smul]

variable {v} in
/-- The value of an invariant at a braid is its value on every knot that closes the braid. -/
theorem knotValue_eq
    (hv : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → v K = v K')
    {β : BraidGroup N} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure β K) : knotValue v β = v K := by
  have hex : ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure β K := ⟨K, h⟩
  rw [knotValue, dif_pos hex]
  exact hv _ _ (Knot.Link.equivalent_iff_isotopic.1 (hex.choose_spec.equivalent h))

/-- The value at a braid that no knot closes is `0`. -/
theorem knotValue_of_not {β : BraidGroup N}
    (h : ¬ ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure β K) : knotValue v β = 0 := by
  rw [knotValue, dif_neg h]

/-- Two braids with the same closures among the knots have the same value. -/
theorem knotValue_congr {N' : ℕ} {β : BraidGroup N} {β' : BraidGroup N'}
    (h : ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure β K ↔ IsClosure β' K) : knotValue v β = knotValue v β' := by
  have key : ∀ P Q : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Prop,
      P = Q →
      (open Classical in if h : ∃ K, P K then v h.choose else 0) =
        (open Classical in if h : ∃ K, Q K then v h.choose else 0) := by
    rintro P _ rfl
    rfl
  exact key _ _ (funext fun K => propext (h K))

/-- **The functional on a braid that a knot closes** is the value of the invariant on the
knot. -/
theorem closureSum_of
    (hv : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → v K = v K')
    {β : BraidGroup N} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure β K) :
    closureSum v N (MonoidAlgebra.of ℤ (BraidGroup N) β) = v K := by
  rw [closureSum_of_eq, knotValue_eq hv h]

/-! ### The trace property -/

/-- Conjugate braids have the same value. -/
theorem knotValue_conj (a β : BraidGroup N) :
    knotValue v (a * β * a⁻¹) = knotValue v β :=
  knotValue_congr v fun _ => isClosure_conj_iff a

/-- The value at a product of two braids does not depend on the order of the factors. -/
theorem knotValue_mul_comm (a b : BraidGroup N) :
    knotValue v (a * b) = knotValue v (b * a) := by
  rw [← knotValue_conj v b (a * b)]
  congr 1
  group

/-- **The functional is a trace**: its value on a product does not depend on the order of the
factors. -/
theorem closureSum_mul_comm (ξ η : MonoidAlgebra ℤ (BraidGroup N)) :
    closureSum v N (ξ * η) = closureSum v N (η * ξ) := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy]
  | single a c =>
    induction η using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy]
    | single b d =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, closureSum_single,
        closureSum_single, knotValue_mul_comm, mul_comm]

/-- **The functional is invariant under conjugation.** -/
theorem closureSum_conj (a : BraidGroup N) (ξ : MonoidAlgebra ℤ (BraidGroup N)) :
    closureSum v N (MonoidAlgebra.of ℤ _ a * ξ * MonoidAlgebra.of ℤ _ a⁻¹) =
      closureSum v N ξ := by
  rw [closureSum_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- **Rotation.**  A factor `h - 1` at the front of a product that ends with a braid `Y` may be
moved to the place before `Y`, where it becomes the factor of the conjugate of `h` by `Y`. -/
theorem closureSum_rotate (h Y : BraidGroup N) (m : MonoidAlgebra ℤ (BraidGroup N)) :
    closureSum v N ((MonoidAlgebra.of ℤ _ h - 1) * m * MonoidAlgebra.of ℤ _ Y) =
      closureSum v N (m * (MonoidAlgebra.of ℤ _ (Y * h * Y⁻¹) - 1) * MonoidAlgebra.of ℤ _ Y) := by
  have e1 : (MonoidAlgebra.of ℤ _ h - 1) * m * MonoidAlgebra.of ℤ _ Y =
      MonoidAlgebra.of ℤ _ h * (m * MonoidAlgebra.of ℤ _ Y) - m * MonoidAlgebra.of ℤ _ Y := by
    noncomm_ring
  have e2 : m * (MonoidAlgebra.of ℤ _ (Y * h * Y⁻¹) - 1) * MonoidAlgebra.of ℤ _ Y =
      m * MonoidAlgebra.of ℤ _ Y * MonoidAlgebra.of ℤ _ h - m * MonoidAlgebra.of ℤ _ Y := by
    have e3 : MonoidAlgebra.of ℤ (BraidGroup N) (Y * h * Y⁻¹) * MonoidAlgebra.of ℤ _ Y =
        MonoidAlgebra.of ℤ _ Y * MonoidAlgebra.of ℤ _ h := by
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    rw [mul_sub, mul_one, sub_mul, mul_assoc, e3, ← mul_assoc]
  rw [e1, e2, map_sub, map_sub, closureSum_mul_comm]

/-! ### Pure braids that do not change the value -/

variable {v} in
/-- **A pure braid that does not change the value of the closures may be cancelled**: if the
invariant takes the same value on every knot that closes a braid `g` and on every knot that
closes `p * g`, the functional does not see the factor `p`. -/
theorem closureSum_of_mul_of_forall {p : BraidGroup N} (hp : p ∈ PureBraidGroup N)
    (h : ∀ (g : BraidGroup N)
      (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosure g K → IsClosure (p * g) K' → v K = v K')
    (ξ : MonoidAlgebra ℤ (BraidGroup N)) :
    closureSum v N (MonoidAlgebra.of ℤ _ p * ξ) = closureSum v N ξ := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | single g c =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, closureSum_single,
      closureSum_single]
    congr 1
    by_cases hg : ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure g K
    · have hg' := (exists_isClosure_mul_iff hp g).2 hg
      rw [knotValue, knotValue, dif_pos hg, dif_pos hg']
      exact (h g _ _ hg.choose_spec hg'.choose_spec).symm
    · rw [knotValue_of_not v hg,
        knotValue_of_not v fun hg' => hg ((exists_isClosure_mul_iff hp g).1 hg')]

variable {v} in
/-- The functional vanishes on a product that begins with the factor `p - 1` of a pure braid
`p` that does not change the value of the closures. -/
theorem closureSum_of_sub_one_mul_of_forall {p : BraidGroup N} (hp : p ∈ PureBraidGroup N)
    (h : ∀ (g : BraidGroup N)
      (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosure g K → IsClosure (p * g) K' → v K = v K')
    (ξ : MonoidAlgebra ℤ (BraidGroup N)) :
    closureSum v N ((MonoidAlgebra.of ℤ _ p - 1) * ξ) = 0 := by
  rw [sub_mul, one_mul, map_sub, closureSum_of_mul_of_forall hp h, sub_self]

/-! ### Doubling -/

/-- The cycle braid on one more strand is the cycle braid followed by the last generator. -/
private theorem cycleBraid_succ' {k : ℕ} (hk : 1 ≤ k) :
    cycleBraid (k + 1) =
      BraidGroup.inclSucc k (cycleBraid k) * BraidGroup.σNat (k + 1) (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [BraidGroup.σNat_of_lt (show j + 1 - 1 < j + 1 + 1 - 1 by omega)]
  exact cycleBraid_add_two j

/-- One step of the doubling: a block that carries the cycle braid on `k + 1` strands, joined
to a braid by one crossing, has the same closures as the block with the cycle braid on `k`
strands.  The braid with the larger block is, up to conjugation, a stabilisation of the braid
with the smaller block. -/
private theorem isClosure_block_cycleBraid_succ_iff (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (β : BraidGroup N) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure (BraidGroup.shiftHom 0 (n := N) (N := N + k + 1) (by omega) β *
        (BraidGroup.shiftHom N (n := k + 1) (N := N + k + 1) (by omega) (cycleBraid (k + 1)) *
          BraidGroup.σNat (N + k + 1) (N - 1))) L ↔
      IsClosure (BraidGroup.shiftHom 0 (n := N) (N := N + k) (by omega) β *
        (BraidGroup.shiftHom N (n := k) (N := N + k) (by omega) (cycleBraid k) *
          BraidGroup.σNat (N + k) (N - 1))) L := by
  set P₀ : BraidGroup (N + k) := BraidGroup.shiftHom 0 (n := N) (N := N + k) (by omega) β
  set C : BraidGroup (N + k) :=
    BraidGroup.shiftHom N (n := k) (N := N + k) (by omega) (cycleBraid k)
  set s : BraidGroup (N + k) := BraidGroup.σNat (N + k) (N - 1)
  have hi : N + k - 1 < N + k + 1 - 1 := by omega
  have e0 : BraidGroup.shiftHom 0 (n := N) (N := N + k + 1) (by omega) β =
      BraidGroup.inclSucc (N + k) P₀ := (BraidGroup.inclSucc_shiftHom (s := 0) _ β).symm
  have eC : BraidGroup.shiftHom N (n := k + 1) (N := N + k + 1) (by omega) (cycleBraid (k + 1)) =
      BraidGroup.inclSucc (N + k) C * BraidGroup.σ ⟨N + k - 1, hi⟩ := by
    rw [cycleBraid_succ' hk, map_mul, BraidGroup.shiftHom_inclSucc,
      BraidGroup.shiftHom_σNat N _ (show k - 1 < k + 1 - 1 by omega),
      ← BraidGroup.inclSucc_shiftHom (s := N) (show N + k ≤ N + k by omega),
      BraidGroup.σNat_of_lt (show N + (k - 1) < N + k + 1 - 1 by omega)]
    congr 2
    exact Fin.ext (by simp; omega)
  have es : BraidGroup.σNat (N + k + 1) (N - 1) = BraidGroup.inclSucc (N + k) s :=
    (inclSucc_σNat (by omega)).symm
  rw [e0, eC, es]
  have conj1 : BraidGroup.inclSucc (N + k) s * (BraidGroup.inclSucc (N + k) P₀ *
      (BraidGroup.inclSucc (N + k) C * BraidGroup.σ ⟨N + k - 1, hi⟩ *
        BraidGroup.inclSucc (N + k) s)) * (BraidGroup.inclSucc (N + k) s)⁻¹ =
      BraidGroup.inclSucc (N + k) (s * P₀ * C) * BraidGroup.σ ⟨N + k - 1, hi⟩ := by
    simp only [map_mul]
    group
  have conj2 : s⁻¹ * (s * P₀ * C) * s⁻¹⁻¹ = P₀ * (C * s) := by group
  rw [← isClosure_conj_iff (BraidGroup.inclSucc (N + k) s), conj1,
    ← isClosure_conj_iff (β := P₀ * (C * s)) s⁻¹, ← conj2]
  have hi' : (⟨N + k - 1, hi⟩ : Fin (N + k + 1 - 1)).val + 1 = N + k := by simp; omega
  rw [isClosure_conj_iff, isClosure_conj_iff (β := s * P₀ * C)]
  exact ⟨fun h => IsClosure.destabilise _ hi' true h, fun h => h.stabilise _ hi' true⟩

/-- **Doubling, for the closures.**  Add to a braid on `N` strands a block of `k` strands
carrying the cycle braid, and join the two blocks by the crossing of the last strand of the
first with the first strand of the second: the new braid has the same closures as the old
one. -/
theorem isClosure_block_cycleBraid_iff (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) (β : BraidGroup N)
    {m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure (BraidGroup.shiftHom 0 (n := N) (N := N + k) (by omega) β *
        (BraidGroup.shiftHom N (n := k) (N := N + k) (by omega) (cycleBraid k) *
          BraidGroup.σNat (N + k) (N - 1))) L ↔ IsClosure β L := by
  induction k, hk using Nat.le_induction with
  | base =>
    have e1 : cycleBraid 1 = 1 := by simp [cycleBraid]
    have hi : N - 1 < N + 1 - 1 := by omega
    have hi' : (⟨N - 1, hi⟩ : Fin (N + 1 - 1)).val + 1 = N := by simp; omega
    rw [e1, map_one, one_mul, shiftHom_zero_succ N β, BraidGroup.σNat_of_lt hi]
    exact ⟨fun h => IsClosure.destabilise _ hi' true h, fun h => h.stabilise _ hi' true⟩
  | succ k hk ih => exact (isClosure_block_cycleBraid_succ_iff hN hk β).trans ih

/-- The functional does not change when a block of `k` strands carrying the cycle braid is
added and joined to the first block by one crossing. -/
theorem closureSum_block_cycleBraid (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (ξ : MonoidAlgebra ℤ (BraidGroup N)) :
    closureSum v (N + k) (MonoidAlgebra.mapDomainRingHom ℤ
        (BraidGroup.shiftHom 0 (n := N) (N := N + k) (by omega)) ξ *
      MonoidAlgebra.of ℤ _ (BraidGroup.shiftHom N (n := k) (by omega) (cycleBraid k) *
        BraidGroup.σNat (N + k) (N - 1))) = closureSum v N ξ := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, map_add, map_add, hx, hy]
  | single β c =>
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one, closureSum_single,
      closureSum_single]
    congr 1
    exact knotValue_congr v fun K => isClosure_block_cycleBraid_iff hN hk β

/-- **Doubling**: `Φ_N(ξ) = Φ_{2N}((ξ ⊗ 1) (1 ⊗ c_N) σ_{N-1})`, where `c_N` is the cycle
braid. -/
theorem closureSum_double (hN : 1 ≤ N) (ξ : MonoidAlgebra ℤ (BraidGroup N)) :
    closureSum v (N + N) (MonoidAlgebra.mapDomainRingHom ℤ
        (BraidGroup.shiftHom 0 (n := N) (N := N + N) (by omega)) ξ *
      MonoidAlgebra.of ℤ _ (BraidGroup.shiftHom N (n := N) (by omega) (cycleBraid N) *
        BraidGroup.σNat (N + N) (N - 1))) = closureSum v N ξ :=
  closureSum_block_cycleBraid v hN hN ξ

/-! ### Additivity on two blocks -/

/-- **Additivity on two blocks joined by a crossing**, for an additive invariant, given that
the closure of two blocks joined by a crossing is a connected sum of the closures of the
blocks (the hypothesis `hsum`, stated for the braids of words). -/
theorem closureSum_block_of
    (hv : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → v K = v K')
    (hadd : ∀ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K₁ K₂ K → v K = v K₁ + v K₂)
    (hsum : ∀ (k : ℕ) (w₁ w₂ : List (Fin (k + 1 - 1) × Bool))
      {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1},
      IsClosure (BraidGroup.mk (k + 1) (FreeGroup.mk w₁)) K₁ →
      IsClosure (BraidGroup.mk (k + 1) (FreeGroup.mk w₂)) K₂ →
      IsClosure (BraidGroup.mk (k + 1 + (k + 1)) (FreeGroup.mk
        (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
          [((⟨k, by omega⟩ : Fin (k + 1 + (k + 1) - 1)), true)]))) K →
      Knot.IsConnectedSum K₁ K₂ K)
    (hN : 1 ≤ N) (β₁ β₂ : BraidGroup N)
    (h₁ : ∀ i j : Fin N, (BraidGroup.toPerm N β₁).SameCycle i j)
    (h₂ : ∀ i j : Fin N, (BraidGroup.toPerm N β₂).SameCycle i j) :
    closureSum v (N + N) (MonoidAlgebra.of ℤ _
      (BraidGroup.shiftHom 0 (n := N) (by omega) β₁ *
        BraidGroup.shiftHom N (n := N) (by omega) β₂ * BraidGroup.σNat (N + N) (N - 1))) =
      closureSum v N (MonoidAlgebra.of ℤ _ β₁) + closureSum v N (MonoidAlgebra.of ℤ _ β₂) := by
  obtain ⟨K₁, hK₁⟩ := exists_isClosure_of_sameCycle hN h₁
  obtain ⟨K₂, hK₂⟩ := exists_isClosure_of_sameCycle hN h₂
  obtain ⟨K, hK⟩ := exists_isClosure_of_sameCycle (show 1 ≤ N + N by omega)
    (sameCycle_toPerm_block hN hN h₁ h₂)
  rw [closureSum_of v hv hK, closureSum_of v hv hK₁, closureSum_of v hv hK₂]
  refine hadd K₁ K₂ K ?_
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  obtain ⟨x₁, rfl⟩ := BraidGroup.mk_surjective (k + 1) β₁
  obtain ⟨w₁, rfl⟩ : ∃ w, FreeGroup.mk w = x₁ := Quot.exists_rep x₁
  obtain ⟨x₂, rfl⟩ := BraidGroup.mk_surjective (k + 1) β₂
  obtain ⟨w₂, rfl⟩ : ∃ w, FreeGroup.mk w = x₂ := Quot.exists_rep x₂
  refine hsum k w₁ w₂ hK₁ hK₂ ?_
  have hk : k + 1 - 1 < k + 1 + (k + 1) - 1 := by omega
  have e : BraidGroup.mk (k + 1 + (k + 1)) (FreeGroup.mk
      (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
        [((⟨k, by omega⟩ : Fin (k + 1 + (k + 1) - 1)), true)])) =
      BraidGroup.shiftHom 0 (n := k + 1) (by omega) (BraidGroup.mk (k + 1) (FreeGroup.mk w₁)) *
        BraidGroup.shiftHom (k + 1) (n := k + 1) (by omega)
          (BraidGroup.mk (k + 1) (FreeGroup.mk w₂)) *
        BraidGroup.σNat (k + 1 + (k + 1)) (k + 1 - 1) := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, mk_map_shiftLetter,
      mk_map_shiftLetter, BraidGroup.σNat_of_lt hk]
    congr 1
  rw [e]
  exact hK

end Braid
