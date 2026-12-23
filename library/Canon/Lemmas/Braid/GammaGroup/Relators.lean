/-
The relators of the group rings of the braid groups: the closure functional of an additive
invariant of knots that is constant on the classes of `R_n` vanishes on them.
-/
import Canon.Lemmas.Braid.GammaGroup.ClosureSumBlock
import Canon.Lemmas.Braid.GammaGroup.Inverse
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# The relators vanish

Let `v` be a map on the knots in `ℝ³` with values in an abelian group that is additive under
connected sums and takes one value on knots related by `Braid.ClosureGammaRel n`, and let
`Φ = Braid.closureSum v` be its closure functional on the group rings of the braid groups.
Then `Φ` vanishes on the relators
`(x₁ - 1) ⋯ (x_s - 1) Y`, `s ≥ 1`, `x_i ∈ γ_{d_i}(P_N)`, `d₁ + ⋯ + d_s ≥ n`,
where `γ_d(P_N)` is the `d`-th term of the lower central series of the pure braid group (numbered
from `1`; Mathlib numbers from `0`, so a factor in Mathlib's term `d` counts `d + 1`) and `Y` is
a braid whose permutation is one cycle (`Braid.closureSum_relator`).

## The proof

By induction on the number `s` of factors, and for a fixed `s` by downward induction on the
total degree.

* A factor in `γ_n` kills the relator, since `Φ` is a trace and multiplication by an element of
  `γ_n` does not change the class of the closure (`Braid.closureSum_relatorProd_mul_of_mem`).
  This is the case `s = 1`, and for each `s` the case of large total degree.
* Two neighbouring factors commute up to a relator with one factor less, in which they are
  replaced by their commutator, of the sum of their degrees
  (`GroupAlgebra.sub_one_mul_sub_one`).  So, by the induction on `s`, the factors may be
  permuted, and together with the trace property the first factor `x₁` may be replaced by its
  conjugates by the powers of `Y` (`Braid.RelatorsVanish.closureSum_conj_pow`).
* For the step, conjugate `Y` to `q c_N` with `q` pure and `c_N` the cycle braid, and double the
  number of strands: `Φ_N(ξ Y) = Φ_{2N}((ξ ⊗ 1) Ŷ)` with `Ŷ = (q ⊗ 1) (c_N ⊗ c_N) σ_{N-1}`.
  The conjugate of `x₁ ⊗ 1` by `Ŷ ^ N` is `κ (1 ⊗ x₁')` with `κ ∈ γ_{d₁ + 1}`
  (`Braid.exists_blockSwap_mul`).  The term of `κ - 1` is a relator of larger total degree.  In
  the term of `1 ⊗ x₁' - 1` the other factors lie in the first block, and it vanishes because
  `Φ_{2N}((β₁ ⊗ β₂) σ_{N-1}) = Φ_N(β₁) + Φ_N(β₂)`
  (`Braid.closureSum_block`, `Braid.IsBlockAdditive.closureSum_sub_one_mul_relatorProd`).

## Main results

* `GroupAlgebra.relatorProd`: the product `(x₁ - 1) ⋯ (x_s - 1)` in the integral group ring.
* `Braid.RelatorsVanish.step`: the step of the induction.
* `Braid.closureSum_relator`: the relators vanish.
-/

open MonoidAlgebra

open scoped Manifold

namespace GroupAlgebra

variable {G : Type*} [Group G]

/-- The relator `(x₁ - 1) ⋯ (x_s - 1)` of the integral group ring of a group, for a list of
group elements with degrees. -/
noncomputable def relatorProd (x : List (G × ℕ)) : MonoidAlgebra ℤ G :=
  (x.map fun p => of ℤ G p.1 - 1).prod

/-- The relator of the empty list is `1`. -/
@[simp]
theorem relatorProd_nil : relatorProd ([] : List (G × ℕ)) = 1 :=
  rfl

/-- The relator of a list is `x₁ - 1` times the relator of the rest of the list. -/
@[simp]
theorem relatorProd_cons (p : G × ℕ) (x : List (G × ℕ)) :
    relatorProd (p :: x) = (of ℤ G p.1 - 1) * relatorProd x := by
  rw [relatorProd, List.map_cons, List.prod_cons, relatorProd]

/-- The relator of a concatenation of two lists is the product of their relators. -/
theorem relatorProd_append (x y : List (G × ℕ)) :
    relatorProd (x ++ y) = relatorProd x * relatorProd y := by
  rw [relatorProd, List.map_append, List.prod_append, relatorProd, relatorProd]

/-- A group element moves through a relator by conjugating its factors. -/
theorem of_mul_relatorProd (u : G) (x : List (G × ℕ)) :
    of ℤ G u * relatorProd x =
      relatorProd (x.map (Prod.map (fun g => u * g * u⁻¹) id)) * of ℤ G u := by
  induction x with
  | nil => rw [List.map_nil, relatorProd_nil, mul_one, one_mul]
  | cons p x ih =>
    have e : of ℤ G u * (of ℤ G p.1 - 1) = (of ℤ G (u * p.1 * u⁻¹) - 1) * of ℤ G u := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
    rw [List.map_cons, relatorProd_cons, relatorProd_cons, ← mul_assoc, e,
      mul_assoc _ _ (relatorProd x), ih, ← mul_assoc]
    rfl

/-- The image of a relator under a homomorphism of groups. -/
theorem mapDomainRingHom_relatorProd {H : Type*} [Group H] (f : G →* H) (x : List (G × ℕ)) :
    mapDomainRingHom ℤ f (relatorProd x) = relatorProd (x.map (Prod.map f id)) := by
  induction x with
  | nil => rw [List.map_nil, relatorProd_nil, relatorProd_nil, map_one]
  | cons p x ih =>
    rw [List.map_cons, relatorProd_cons, relatorProd_cons, map_mul, ih, map_sub, map_one]
    simp

/-- Two factors of a relator commute up to a factor of the commutator. -/
theorem sub_one_mul_sub_one (a b : G) :
    (of ℤ G b - 1) * (of ℤ G a - 1) =
      (of ℤ G a - 1) * (of ℤ G b - 1) + (of ℤ G (b * a * b⁻¹ * a⁻¹) - 1) * of ℤ G (a * b) := by
  have h : of ℤ G (b * a * b⁻¹ * a⁻¹) * of ℤ G (a * b) = of ℤ G b * of ℤ G a := by
    rw [← map_mul, ← map_mul]
    congr 1
    group
  rw [sub_mul _ 1 (of ℤ G (a * b)), h, map_mul]
  noncomm_ring

/-- If an additive map on the group ring takes one value on the elements `u ζ`, for `u` in a
subgroup, then it vanishes on the elements `u (x₁ - 1) ⋯ (x_s - 1) ζ` with `s ≥ 1` and
`x₁, …, x_s` in the subgroup. -/
theorem map_of_mul_relatorProd_mul {A : Type*} [AddCommGroup A] (F : MonoidAlgebra ℤ G →+ A)
    (P : Subgroup G) (ζ : MonoidAlgebra ℤ G) (c : A) (h : ∀ u ∈ P, F (of ℤ G u * ζ) = c)
    (x : List (G × ℕ)) (hx : ∀ p ∈ x, p.1 ∈ P) (hne : x ≠ []) (u : G) (hu : u ∈ P) :
    F (of ℤ G u * relatorProd x * ζ) = 0 := by
  induction x generalizing u with
  | nil => exact absurd rfl hne
  | cons p x ih =>
    have e : of ℤ G u * relatorProd (p :: x) * ζ =
        of ℤ G (u * p.1) * relatorProd x * ζ - of ℤ G u * relatorProd x * ζ := by
      rw [relatorProd_cons, map_mul]
      noncomm_ring
    have hp : u * p.1 ∈ P := mul_mem hu (hx p List.mem_cons_self)
    rw [e, map_sub]
    rcases eq_or_ne x [] with rfl | hx'
    · rw [relatorProd_nil, mul_one, mul_one, h _ hp, h u hu, sub_self]
    · have hx'' : ∀ q ∈ x, q.1 ∈ P := fun q hq => hx q (List.mem_cons_of_mem _ hq)
      rw [ih hx'' hx' _ hp, ih hx'' hx' u hu, sub_self]

end GroupAlgebra

namespace Braid

open GroupAlgebra

/-- The braids on the first block of `N` strands among `N + N` strands. -/
private abbrev ι₀ (N : ℕ) : BraidGroup N →* BraidGroup (N + N) :=
  BraidGroup.shiftHom 0 (le_trans (le_of_eq (zero_add N)) (Nat.le_add_left N N))

/-- The braids on the second block of `N` strands among `N + N` strands. -/
private abbrev ι₁ (N : ℕ) : BraidGroup N →* BraidGroup (N + N) :=
  BraidGroup.shiftHom N le_rfl

variable {A : Type*} [AddCommGroup A]
  {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}

/-- `RelatorsVanish v s w`: the functional `Φ` of `v` vanishes on the relators
`(x₁ - 1) ⋯ (x_s - 1) Y` with `s` factors, `x_i` in Mathlib's term `d_i` of the lower central
series of the pure braid group (numbered from `0`), of total degree `∑ (d_i + 1)` at least `w`,
and `Y` a braid whose permutation is one cycle. -/
def RelatorsVanish
    (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (s w : ℕ) : Prop :=
  ∀ (N : ℕ) (x : List (BraidGroup N × ℕ)), x.length = s →
    (∀ p ∈ x, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2) →
    w ≤ (x.map fun p => p.2 + 1).sum → ∀ Y : BraidGroup N,
    (∀ i j : Fin N, (BraidGroup.toPerm N Y).SameCycle i j) →
      closureSum v N (relatorProd x * of ℤ (BraidGroup N) Y) = 0

/-- `IsBlockAdditive v`: the functional `Φ` of `v` is additive on block sums,
`Φ_{2N}((β₁ ⊗ β₂) σ_{N-1}) = Φ_N(β₁) + Φ_N(β₂)` for braids `β₁`, `β₂` on `N ≥ 1` strands whose
permutations are one cycle. -/
def IsBlockAdditive
    (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ β₁ β₂ : BraidGroup N,
    (∀ i j : Fin N, (BraidGroup.toPerm N β₁).SameCycle i j) →
    (∀ i j : Fin N, (BraidGroup.toPerm N β₂).SameCycle i j) →
      closureSum v (N + N) (of ℤ _
        (BraidGroup.shiftHom 0 (n := N) (by omega) β₁ *
          BraidGroup.shiftHom N (n := N) (by omega) β₂ * BraidGroup.σNat (N + N) (N - 1))) =
        closureSum v N (of ℤ _ β₁) + closureSum v N (of ℤ _ β₂)

/-- A relator with a factor in `γ_n` is killed: the functional `Φ` of a map `v` that takes one
value on knots related by `R_n` vanishes on it. -/
theorem closureSum_relatorProd_mul_of_mem {n : ℕ}
    (hv : ∀ K K', ClosureGammaRel n K K' → v K = v K') {N : ℕ}
    (x : List (BraidGroup N × ℕ)) {p : BraidGroup N × ℕ} (hp : p ∈ x)
    (hp' : p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2) (hn : n - 1 ≤ p.2)
    (ξ : MonoidAlgebra ℤ (BraidGroup N)) : closureSum v N (relatorProd x * ξ) = 0 := by
  obtain ⟨x₁, x₂, rfl⟩ := List.append_of_mem hp
  have hmem : p.1 ∈ (PureBraidGroup N).lowerCentralSeries (n - 1) :=
    (PureBraidGroup N).lowerCentralSeries_antitone hn hp'
  have hpure : p.1 ∈ PureBraidGroup N :=
    (PureBraidGroup N).lowerCentralSeries_antitone (Nat.zero_le _) hmem
  rw [relatorProd_append, relatorProd_cons, mul_assoc, closureSum_mul_comm, mul_assoc, mul_assoc]
  exact closureSum_of_sub_one_mul_of_forall hpure
    (fun g K K' h h' => hv K K' ⟨N, g, p.1, hmem, h, h'⟩) _

/-- A pure braid among the factors of a relator does not change the vanishing. -/
theorem RelatorsVanish.closureSum_mul_of_mul {s w : ℕ} (h : RelatorsVanish v s w) {N : ℕ}
    (L₁ L₂ : List (BraidGroup N × ℕ)) (hlen : L₁.length + L₂.length = s)
    (h₁ : ∀ p ∈ L₁, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2)
    (h₂ : ∀ p ∈ L₂, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2)
    (hw : w ≤ (L₁.map fun p => p.2 + 1).sum + (L₂.map fun p => p.2 + 1).sum)
    {g : BraidGroup N} (hg : g ∈ PureBraidGroup N) (Y : BraidGroup N)
    (hY : ∀ i j : Fin N, (BraidGroup.toPerm N Y).SameCycle i j) :
    closureSum v N (relatorProd L₁ * of ℤ _ g * relatorProd L₂ * of ℤ _ Y) = 0 := by
  have e : relatorProd L₁ * of ℤ _ g * relatorProd L₂ * of ℤ _ Y =
      relatorProd (L₁ ++ L₂.map (Prod.map (fun a => g * a * g⁻¹) id)) * of ℤ _ (g * Y) := by
    rw [relatorProd_append, map_mul, mul_assoc (relatorProd L₁), of_mul_relatorProd]
    simp only [mul_assoc]
  rw [e]
  refine h N _ ?_ ?_ ?_ _ (by rwa [toPerm_mul_of_mem_pureBraidGroup hg])
  · rw [List.length_append, List.length_map, hlen]
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h₁ p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (lowerCentralSeries_pureBraidGroup_normal N q.2).conj_mem _ (h₂ q hq) g
  · rw [List.map_append, List.sum_append, List.map_map]
    exact hw

/-- Moving a factor of a relator to the left through other factors does not change the value of
`Φ`, if `Φ` vanishes on the relators with one factor less. -/
theorem RelatorsVanish.closureSum_mul_sub_one_comm {s n : ℕ} (h : RelatorsVanish v s n)
    {N : ℕ} (L₀ L : List (BraidGroup N × ℕ)) (hlen : L₀.length + L.length = s)
    (h₀ : ∀ p ∈ L₀, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2)
    (hL : ∀ p ∈ L, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2) {a : BraidGroup N} {e : ℕ}
    (ha : a ∈ (PureBraidGroup N).lowerCentralSeries e)
    (hw : n ≤ (L₀.map fun p => p.2 + 1).sum + (L.map fun p => p.2 + 1).sum + (e + 1))
    (Y : BraidGroup N) (hY : ∀ i j : Fin N, (BraidGroup.toPerm N Y).SameCycle i j) :
    closureSum v N (relatorProd L₀ * relatorProd L * (of ℤ _ a - 1) * of ℤ _ Y) =
      closureSum v N (relatorProd L₀ * (of ℤ _ a - 1) * relatorProd L * of ℤ _ Y) := by
  induction L generalizing L₀ with
  | nil => rw [relatorProd_nil, mul_one, mul_one]
  | cons b L ih =>
    have hb := hL b List.mem_cons_self
    have hL' : ∀ p ∈ L, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2 := fun p hp =>
      hL p (List.mem_cons_of_mem _ hp)
    have hpure : ∀ {d : ℕ} {g : BraidGroup N},
        g ∈ (PureBraidGroup N).lowerCentralSeries d → g ∈ PureBraidGroup N := fun hg =>
      (PureBraidGroup N).lowerCentralSeries_antitone (Nat.zero_le _) hg
    rw [List.length_cons] at hlen
    rw [List.map_cons, List.sum_cons] at hw
    have h1 := ih (L₀ ++ [b]) (by rw [List.length_append, List.length_singleton]; omega)
      (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact h₀ p hp
        · rw [List.mem_singleton.1 hp]
          exact hb) hL'
      (by rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega)
    have hc : b.1 * a * b.1⁻¹ * a⁻¹ ∈ (PureBraidGroup N).lowerCentralSeries (b.2 + e + 1) :=
      commutatorElement_mem_lowerCentralSeries_add _ hb ha
    have h2 := h.closureSum_mul_of_mul (L₀ ++ [(b.1 * a * b.1⁻¹ * a⁻¹, b.2 + e + 1)]) L
      (by rw [List.length_append, List.length_singleton]; omega)
      (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact h₀ p hp
        · rw [List.mem_singleton.1 hp]
          exact hc) hL'
      (by rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega)
      (mul_mem (hpure ha) (hpure hb)) Y hY
    have e1 : relatorProd L₀ * relatorProd (b :: L) * (of ℤ _ a - 1) * of ℤ _ Y =
        relatorProd (L₀ ++ [b]) * relatorProd L * (of ℤ _ a - 1) * of ℤ _ Y := by
      rw [relatorProd_append, relatorProd_cons, relatorProd_cons, relatorProd_nil, mul_one]
      simp only [mul_assoc]
    have e2 : relatorProd (L₀ ++ [b]) * (of ℤ _ a - 1) * relatorProd L * of ℤ _ Y =
        relatorProd L₀ * (of ℤ _ a - 1) * relatorProd (b :: L) * of ℤ _ Y +
          relatorProd (L₀ ++ [(b.1 * a * b.1⁻¹ * a⁻¹, b.2 + e + 1)]) * of ℤ _ (a * b.1) *
            relatorProd L * of ℤ _ Y := by
      rw [relatorProd_append, relatorProd_append, relatorProd_cons, relatorProd_cons,
        relatorProd_cons, relatorProd_nil, mul_one, mul_one,
        mul_assoc (relatorProd L₀) (of ℤ _ b.1 - 1), sub_one_mul_sub_one]
      simp only [mul_add, add_mul, mul_assoc]
    rw [e1, h1, e2, map_add, h2, add_zero]

/-- Conjugating the first factor of a relator by a power of `Y` does not change the value of
`Φ`, if `Φ` vanishes on the relators with one factor less. -/
theorem RelatorsVanish.closureSum_conj_pow {s n : ℕ} (h : RelatorsVanish v s n) {N : ℕ}
    (L : List (BraidGroup N × ℕ)) (hlen : L.length = s)
    (hL : ∀ p ∈ L, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2) {a : BraidGroup N} {e : ℕ}
    (ha : a ∈ (PureBraidGroup N).lowerCentralSeries e)
    (hw : n ≤ (L.map fun p => p.2 + 1).sum + (e + 1)) (Y : BraidGroup N)
    (hY : ∀ i j : Fin N, (BraidGroup.toPerm N Y).SameCycle i j) (j : ℕ) :
    closureSum v N ((of ℤ _ (Y ^ j * a * (Y ^ j)⁻¹) - 1) * relatorProd L * of ℤ _ Y) =
      closureSum v N ((of ℤ _ a - 1) * relatorProd L * of ℤ _ Y) := by
  induction j with
  | zero => rw [pow_zero, one_mul, inv_one, mul_one]
  | succ j ih =>
    have ha' : Y ^ j * a * (Y ^ j)⁻¹ ∈ (PureBraidGroup N).lowerCentralSeries e :=
      (lowerCentralSeries_pureBraidGroup_normal N e).conj_mem _ ha _
    have h1 := closureSum_rotate v (Y ^ j * a * (Y ^ j)⁻¹) Y (relatorProd L)
    have h2 := h.closureSum_mul_sub_one_comm [] L (by rw [List.length_nil, zero_add, hlen])
      (fun p hp => absurd hp List.not_mem_nil) hL
      ((lowerCentralSeries_pureBraidGroup_normal N e).conj_mem _ ha' Y)
      (by rw [List.map_nil, List.sum_nil, zero_add]; exact hw) Y hY
    rw [relatorProd_nil, one_mul, one_mul] at h2
    have e1 : Y ^ (j + 1) * a * (Y ^ (j + 1))⁻¹ = Y * (Y ^ j * a * (Y ^ j)⁻¹) * Y⁻¹ := by
      rw [pow_succ']
      group
    rw [e1, ← h2, ← h1, ih]

/-- The block swap for the braid `(q ⊗ 1) Ĉ` with `q` pure: its `N`-th power carries the first
block to the second, up to a conjugation in the block and one more step of the lower central
series. -/
theorem exists_blockSwap_mul {N : ℕ} (hN : 1 ≤ N) {q : BraidGroup N}
    (hq : q ∈ PureBraidGroup N) :
    ∃ t : BraidGroup N, ∀ (d : ℕ) (x : BraidGroup N),
      x ∈ (PureBraidGroup N).lowerCentralSeries d →
        (BraidGroup.shiftHom 0 (N := N + N) (by omega) q * doubleCycle N) ^ N *
              BraidGroup.shiftHom 0 (N := N + N) (by omega) x *
            ((BraidGroup.shiftHom 0 (N := N + N) (by omega) q * doubleCycle N) ^ N)⁻¹ *
          (BraidGroup.shiftHom N (N := N + N) (by omega) (t * x * t⁻¹))⁻¹ ∈
            (PureBraidGroup (N + N)).lowerCentralSeries (d + 1) := by
  obtain ⟨t, ht⟩ := exists_blockSwap N hN
  refine ⟨t, fun d x hx => ?_⟩
  have hQ : (ι₀ N q * doubleCycle N) ^ N * (doubleCycle N ^ N)⁻¹ ∈ PureBraidGroup (N + N) := by
    rw [PureBraidGroup.mem_iff, map_mul, map_inv, map_pow, map_pow, map_mul,
      PureBraidGroup.mem_iff.1 (shiftHom_mem_pureBraidGroup 0 _ hq), one_mul,
      mul_inv_cancel]
  have hh : ι₁ N (t * x * t⁻¹) ∈ (PureBraidGroup (N + N)).lowerCentralSeries d :=
    shiftHom_mem_lowerCentralSeries N _
      ((lowerCentralSeries_pureBraidGroup_normal N d).conj_mem x hx t)
  have hc := commutatorElement_mem_lowerCentralSeries_add (PureBraidGroup (N + N)) (i := 0) hQ hh
  rw [zero_add] at hc
  have hk := (lowerCentralSeries_pureBraidGroup_normal (N + N) (d + 1)).conj_mem _ (ht d x hx)
    ((ι₀ N q * doubleCycle N) ^ N * (doubleCycle N ^ N)⁻¹)
  convert mul_mem hk hc using 1
  generalize (ι₀ N q * doubleCycle N) ^ N = Y
  generalize doubleCycle N ^ N = C
  group

/-- A functional `Φ` that is additive on block sums vanishes on a relator with at least two
factors, one of them in the second block and the others in the first block, times a block sum
`(Y₀ ⊗ c_N) σ_{N-1}`: the value of `Φ` on `(u ⊗ x' c_N) σ_{N-1}` depends on `u` only through a
summand that does not depend on `x'`. -/
theorem IsBlockAdditive.closureSum_sub_one_mul_relatorProd (hblock : IsBlockAdditive v)
    {N : ℕ} (hN : 1 ≤ N) (L : List (BraidGroup N × ℕ))
    (hL : ∀ p ∈ L, p.1 ∈ PureBraidGroup N) (hne : L ≠ []) {x' : BraidGroup N}
    (hx' : x' ∈ PureBraidGroup N) (Y₀ : BraidGroup N)
    (hY₀ : ∀ i j : Fin N, (BraidGroup.toPerm N Y₀).SameCycle i j) :
    closureSum v (N + N)
      ((of ℤ _ (BraidGroup.shiftHom N (N := N + N) (by omega) x') - 1) *
          relatorProd
            (L.map (Prod.map (BraidGroup.shiftHom 0 (n := N) (N := N + N) (by omega)) id)) *
        of ℤ _ (BraidGroup.shiftHom 0 (N := N + N) (by omega) Y₀ *
          (BraidGroup.shiftHom N (N := N + N) (by omega) (cycleBraid N) *
            BraidGroup.σNat (N + N) (N - 1)))) = 0 := by
  have hcomm : ∀ g : BraidGroup N, Commute (of ℤ _ (ι₁ N x') - 1) (of ℤ _ (ι₀ N g)) := fun g =>
    (((commute_shiftHom _ _ (zero_add N).le g x').symm.map (of ℤ _)).sub_left
      (Commute.one_left _))
  have hcommR : Commute (of ℤ _ (ι₁ N x') - 1) (relatorProd (L.map (Prod.map (ι₀ N) id))) := by
    refine Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp
    exact (hcomm r.1).sub_right (Commute.one_right _)
  have e : (of ℤ _ (ι₁ N x') - 1) * relatorProd (L.map (Prod.map (ι₀ N) id)) *
      of ℤ _ (ι₀ N Y₀ * (ι₁ N (cycleBraid N) * BraidGroup.σNat (N + N) (N - 1))) =
      of ℤ _ 1 * relatorProd (L.map (Prod.map (ι₀ N) id)) * (of ℤ _ (ι₀ N Y₀) *
        ((of ℤ _ (ι₁ N x') - 1) *
          of ℤ _ (ι₁ N (cycleBraid N) * BraidGroup.σNat (N + N) (N - 1)))) := by
    rw [hcommR.eq, map_one, one_mul, map_mul, mul_assoc, ← mul_assoc (of ℤ _ (ι₁ N x') - 1),
      (hcomm Y₀).eq]
    simp only [mul_assoc]
  rw [e]
  refine map_of_mul_relatorProd_mul (closureSum v (N + N)) ((PureBraidGroup N).map (ι₀ N)) _
    (closureSum v N (of ℤ _ (x' * cycleBraid N)) - closureSum v N (of ℤ _ (cycleBraid N))) ?_ _
    ?_ ?_ 1 (one_mem _)
  · rintro _ ⟨u, hu, rfl⟩
    have e1 : of ℤ _ (ι₀ N u) * (of ℤ _ (ι₀ N Y₀) * ((of ℤ _ (ι₁ N x') - 1) *
        of ℤ _ (ι₁ N (cycleBraid N) * BraidGroup.σNat (N + N) (N - 1)))) =
        of ℤ _ (ι₀ N (u * Y₀) * ι₁ N (x' * cycleBraid N) * BraidGroup.σNat (N + N) (N - 1)) -
          of ℤ _ (ι₀ N (u * Y₀) * ι₁ N (cycleBraid N) * BraidGroup.σNat (N + N) (N - 1)) := by
      simp only [map_mul, mul_sub, sub_mul, one_mul, mul_assoc]
    have hu' : ∀ i j : Fin N, (BraidGroup.toPerm N (u * Y₀)).SameCycle i j := by
      rwa [toPerm_mul_of_mem_pureBraidGroup hu]
    have hx'c : ∀ i j : Fin N, (BraidGroup.toPerm N (x' * cycleBraid N)).SameCycle i j := by
      rw [toPerm_mul_of_mem_pureBraidGroup hx']
      exact sameCycle_toPerm_cycleBraid N
    rw [e1, map_sub, hblock N hN _ _ hu' hx'c, hblock N hN _ _ hu' (sameCycle_toPerm_cycleBraid N),
      add_sub_add_left_eq_sub]
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact Subgroup.mem_map_of_mem _ (hL r hr)
  · rwa [Ne, List.map_eq_nil_iff]

/-- The step of the induction for `Y = q c_N` with `q` pure: double, carry the first factor to
the second block by conjugating with `Ŷ ^ N`, and split off the correction in `γ_{d₁ + 1}`. -/
theorem RelatorsVanish.closureSum_cons_mul_cycleBraid (hblock : IsBlockAdditive v)
    {s n w : ℕ} (hs : RelatorsVanish v (s + 1) n)
    (hup : RelatorsVanish v (s + 2) (w + 1)) (hw : n ≤ w) {N : ℕ} (hN : 1 ≤ N)
    {x₁ : BraidGroup N} {d₁ : ℕ} (hx₁ : x₁ ∈ (PureBraidGroup N).lowerCentralSeries d₁)
    (L : List (BraidGroup N × ℕ))
    (hlen : L.length = s + 1) (hL : ∀ p ∈ L, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2)
    (hwL : w ≤ d₁ + 1 + (L.map fun p => p.2 + 1).sum) {q : BraidGroup N}
    (hq : q ∈ PureBraidGroup N) :
    closureSum v N (relatorProd ((x₁, d₁) :: L) * of ℤ _ (q * cycleBraid N)) = 0 := by
  obtain ⟨t, ht⟩ := exists_blockSwap_mul hN hq
  have hpure : ∀ {M d : ℕ} {g : BraidGroup M},
      g ∈ (PureBraidGroup M).lowerCentralSeries d → g ∈ PureBraidGroup M := fun hg =>
    (PureBraidGroup _).lowerCentralSeries_antitone (Nat.zero_le _) hg
  have hqc : ∀ i j : Fin N, (BraidGroup.toPerm N (q * cycleBraid N)).SameCycle i j := by
    rw [toPerm_mul_of_mem_pureBraidGroup hq]
    exact sameCycle_toPerm_cycleBraid N
  obtain ⟨Y, hY⟩ : ∃ Y : BraidGroup (N + N), Y = ι₀ N (q * cycleBraid N) *
      (ι₁ N (cycleBraid N) * BraidGroup.σNat (N + N) (N - 1)) := ⟨_, rfl⟩
  have hY' : Y = ι₀ N q * doubleCycle N := by
    rw [hY, doubleCycle, map_mul]
    simp only [mul_assoc]
  have hYc : ∀ i j : Fin (N + N), (BraidGroup.toPerm (N + N) Y).SameCycle i j := by
    rw [hY, ← mul_assoc]
    exact sameCycle_toPerm_block hN hN hqc (sameCycle_toPerm_cycleBraid N)
  have hLlen : (L.map (Prod.map (ι₀ N) id)).length = s + 1 := by rw [List.length_map, hlen]
  have hLg : ∀ p ∈ L.map (Prod.map (ι₀ N) id),
      p.1 ∈ (PureBraidGroup (N + N)).lowerCentralSeries p.2 := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact shiftHom_mem_lowerCentralSeries 0 _ (hL r hr)
  have hLw : ((L.map (Prod.map (ι₀ N) id)).map fun p => p.2 + 1).sum =
      (L.map fun p => p.2 + 1).sum := by
    rw [List.map_map]
    rfl
  have hh : ι₀ N x₁ ∈ (PureBraidGroup (N + N)).lowerCentralSeries d₁ :=
    shiftHom_mem_lowerCentralSeries 0 _ hx₁
  have hh' : ι₁ N (t * x₁ * t⁻¹) ∈ (PureBraidGroup (N + N)).lowerCentralSeries d₁ :=
    shiftHom_mem_lowerCentralSeries N _
      ((lowerCentralSeries_pureBraidGroup_normal N d₁).conj_mem x₁ hx₁ t)
  have hκ := ht d₁ x₁ hx₁
  rw [← hY'] at hκ
  have e1 : mapDomainRingHom ℤ (ι₀ N) (relatorProd ((x₁, d₁) :: L) * of ℤ _ (q * cycleBraid N)) *
      of ℤ _ (ι₁ N (cycleBraid N) * BraidGroup.σNat (N + N) (N - 1)) =
      (of ℤ _ (ι₀ N x₁) - 1) * relatorProd (L.map (Prod.map (ι₀ N) id)) * of ℤ _ Y := by
    rw [map_mul, mapDomainRingHom_relatorProd, List.map_cons, relatorProd_cons, hY,
      map_mul (of ℤ _), mul_assoc]
    simp
  have e2 : (of ℤ _ (Y ^ N * ι₀ N x₁ * (Y ^ N)⁻¹) - 1) *
      relatorProd (L.map (Prod.map (ι₀ N) id)) * of ℤ _ Y =
      relatorProd [(Y ^ N * ι₀ N x₁ * (Y ^ N)⁻¹ * (ι₁ N (t * x₁ * t⁻¹))⁻¹, d₁ + 1)] *
          of ℤ _ (ι₁ N (t * x₁ * t⁻¹)) * relatorProd (L.map (Prod.map (ι₀ N) id)) * of ℤ _ Y +
        (of ℤ _ (ι₁ N (t * x₁ * t⁻¹)) - 1) * relatorProd (L.map (Prod.map (ι₀ N) id)) *
          of ℤ _ Y := by
    rw [relatorProd_cons, relatorProd_nil, mul_one, sub_mul _ 1 (of ℤ _ (ι₁ N (t * x₁ * t⁻¹))),
      ← map_mul, inv_mul_cancel_right, one_mul, ← add_mul, ← add_mul, sub_add_sub_cancel]
  have t1 := hup.closureSum_mul_of_mul
    [(Y ^ N * ι₀ N x₁ * (Y ^ N)⁻¹ * (ι₁ N (t * x₁ * t⁻¹))⁻¹, d₁ + 1)]
    (L.map (Prod.map (ι₀ N) id)) (by rw [List.length_singleton, hLlen]; omega)
    (fun p hp => by
      rw [List.mem_singleton.1 hp]
      exact hκ) hLg
    (by rw [List.map_singleton, List.sum_singleton, hLw]; omega) (hpure hh') Y hYc
  have t2 := hblock.closureSum_sub_one_mul_relatorProd hN L (fun p hp => hpure (hL p hp))
    (List.ne_nil_of_length_pos (by omega))
    (hpure ((lowerCentralSeries_pureBraidGroup_normal N d₁).conj_mem x₁ hx₁ t))
    (q * cycleBraid N) hqc
  rw [← hY] at t2
  rw [← closureSum_double v hN, e1,
    ← hs.closureSum_conj_pow _ hLlen hLg hh (by rw [hLw]; omega) Y hYc N, e2, map_add, t1, t2,
    add_zero]

/-- The step of the induction: `Φ` vanishes on the relators with `s + 2` factors of total degree
at least `w`, if it does on those with `s + 1` factors of total degree at least `n` and on those
with `s + 2` factors of total degree at least `w + 1`. -/
theorem RelatorsVanish.step (hblock : IsBlockAdditive v) {s n w : ℕ}
    (hs : RelatorsVanish v (s + 1) n) (hup : RelatorsVanish v (s + 2) (w + 1)) (hw : n ≤ w) :
    RelatorsVanish v (s + 2) w := by
  intro N x hlen hx hwx Y hY
  obtain _ | ⟨⟨x₁, d₁⟩, L⟩ := x
  · exact absurd hlen (by simp)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [relatorProd_cons, Subsingleton.elim x₁ 1, map_one, sub_self, zero_mul, zero_mul, map_zero]
  obtain ⟨K, hK⟩ := exists_isClosure_of_sameCycle hN hY
  obtain ⟨a, q, hq, haq⟩ := exists_conj_eq_pure_mul hK (sameCycle_toPerm_cycleBraid N)
  have e : of ℤ _ a * (relatorProd ((x₁, d₁) :: L) * of ℤ _ Y) * of ℤ _ a⁻¹ =
      relatorProd ((a * x₁ * a⁻¹, d₁) :: L.map (Prod.map (fun g => a * g * a⁻¹) id)) *
        of ℤ _ (q * cycleBraid N) := by
    rw [← mul_assoc, of_mul_relatorProd, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc,
      haq]
    rfl
  rw [List.length_cons] at hlen
  rw [List.map_cons, List.sum_cons] at hwx
  rw [← closureSum_conj v a, e]
  refine hs.closureSum_cons_mul_cycleBraid hblock hup hw hN
    ((lowerCentralSeries_pureBraidGroup_normal N d₁).conj_mem _ (hx _ List.mem_cons_self) a) _
    (by rw [List.length_map]; omega) ?_ ?_ hq
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact (lowerCentralSeries_pureBraidGroup_normal N r.2).conj_mem _
      (hx r (List.mem_cons_of_mem _ hr)) a
  · rw [List.map_map]
    exact hwx

/-- `Φ` vanishes on the relators with `s + 1` factors of total degree at least `n`. -/
theorem relatorsVanish {n : ℕ} (hv : ∀ K K', ClosureGammaRel n K K' → v K = v K')
    (hblock : IsBlockAdditive v) (s : ℕ) : RelatorsVanish v (s + 1) n := by
  -- relators of large total degree have a factor in `γ_n`
  have kill : ∀ {N : ℕ} (x : List (BraidGroup N × ℕ)),
      (∀ p ∈ x, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2) →
      x.length * (n - 1) < (x.map fun p => p.2 + 1).sum →
        ∀ ξ, closureSum v N (relatorProd x * ξ) = 0 := by
    intro N x hx hlt ξ
    by_cases hex : ∃ p ∈ x, n - 1 ≤ p.2
    · obtain ⟨p, hp, hn⟩ := hex
      exact closureSum_relatorProd_mul_of_mem hv x hp (hx p hp) hn ξ
    · exfalso
      have hle : (x.map fun p => p.2 + 1).sum ≤ (x.map fun p => p.2 + 1).length • (n - 1) :=
        List.sum_le_card_nsmul _ _ fun y hy => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
          have : ¬n - 1 ≤ p.2 := fun h => hex ⟨p, hp, h⟩
          show p.2 + 1 ≤ n - 1
          omega
      rw [List.length_map, smul_eq_mul] at hle
      omega
  induction s with
  | zero =>
    intro N x hlen hx hwx Y _
    refine kill x hx ?_ _
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
    rw [List.map_singleton, List.sum_singleton] at hwx ⊢
    rw [List.length_singleton]
    omega
  | succ s ih =>
    have key : ∀ μ : ℕ, RelatorsVanish v (s + 2) (n + μ) → RelatorsVanish v (s + 2) n := by
      intro μ
      induction μ with
      | zero => exact id
      | succ μ ihμ => exact fun h => ihμ (ih.step hblock h (Nat.le_add_right n μ))
    refine key ((s + 2) * n + 1) fun N x hlen hx hwx Y _ => kill x hx ?_ _
    have := Nat.mul_le_mul_left (s + 2) (Nat.sub_le n 1)
    rw [hlen]
    omega

/-- **The relators vanish.**  Let `v` be a map on the knots that is additive under connected
sums and takes one value on knots related by `R_n`.  Its closure functional vanishes on
`(x₁ - 1) ⋯ (x_s - 1) Y`, where `s ≥ 1`, the `x_i` lie in terms of the lower central series of
the pure braid group of total degree at least `n`, and the permutation of `Y` is one cycle.  The
list `x` holds the factors with their degrees in Mathlib's numbering of the lower central series,
from `0`, so a factor of degree `d` counts `d + 1`. -/
theorem closureSum_relator (n : ℕ)
    (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (hv : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ClosureGammaRel n K K' → v K = v K')
    (hadd : ∀ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K₁ K₂ K → v K = v K₁ + v K₂)
    {N : ℕ} (x : List (BraidGroup N × ℕ))
    (hx : ∀ p ∈ x, p.1 ∈ (PureBraidGroup N).lowerCentralSeries p.2)
    (hd : n ≤ (x.map fun p => p.2 + 1).sum) (hne : x ≠ []) (Y : BraidGroup N)
    (hY : ∀ i j : Fin N, (BraidGroup.toPerm N Y).SameCycle i j) :
    closureSum v N ((x.map fun p => MonoidAlgebra.of ℤ (BraidGroup N) p.1 - 1).prod *
      MonoidAlgebra.of ℤ (BraidGroup N) Y) = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, x.length = s + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hne (List.length_eq_zero_iff.1 h)
  exact relatorsVanish hv (fun N hN β₁ β₂ h₁ h₂ => closureSum_block v
    (fun K K' h => hv K K' (ClosureGammaRel.of_isotopic n h)) hadd hN β₁ β₂ h₁ h₂)
    s N x hs hx hd Y hY

end Braid
