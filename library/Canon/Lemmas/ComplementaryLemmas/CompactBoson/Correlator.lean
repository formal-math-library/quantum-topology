import Canon.Algebra.Vertex.FreeBoson.Basic
import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Wick
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Correlators of the free boson on a circle

The correlators on the plane of the vertex operators of the free boson compactified on a circle of
radius `R`, and of the product of its two currents.
-/

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.CompactBoson

/-- The product over the pairs of entries of a list. -/
def pairProd {α M : Type*} [Monoid M] (e : α → α → M) : List α → M
  | [] => 1
  | a :: l => (l.map (e a)).prod * pairProd e l

theorem pairProd_perm {α M : Type*} [CommMonoid M] {e : α → α → M} (he : ∀ a b, e a b = e b a)
    {l l' : List α} (h : l.Perm l') : pairProd e l = pairProd e l' := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [pairProd, pairProd, ih, (h.map _).prod_eq]
  | swap a b l =>
    simp only [pairProd, List.map_cons, List.prod_cons]
    rw [he b a]
    ac_rfl
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The labels of the fields: `none` is the product `J J̄` of the currents, `some (n, m)` the vertex
operator with momentum number `n` and winding number `m`. -/
abbrev Label : Type := Option (ℤ × ℤ)

/-- The momentum and winding numbers of a field. -/
def charge (f : Label) : ℤ × ℤ := f.getD 0

/-- The left and right momentum of a field. -/
def momenta (R : ℝ) (f : Label) : ℝ × ℝ := FreeBoson.momentumWinding R (charge f)

/-- The factor of a pair of vertex operators, with the sign that makes it symmetric. -/
def pairFactor (R : ℝ) (q r : Label × ℂ) : ℂ :=
  ((‖q.2 - r.2‖ ^ ((momenta R q.1).1 * (momenta R r.1).1 + (momenta R q.1).2 * (momenta R r.1).2) :
      ℝ) : ℂ) *
    (((q.2 - r.2) / ‖q.2 - r.2‖) ^
        ((charge q.1).1 * (charge r.1).2 + (charge q.1).2 * (charge r.1).1) *
      (-1) ^ ((charge q.1).1 * (charge r.1).2))

theorem pairFactor_comm (R : ℝ) (q r : Label × ℂ) : pairFactor R q r = pairFactor R r q := by
  have h1 : (r.2 - q.2) / ‖r.2 - q.2‖ = -1 * ((q.2 - r.2) / ‖q.2 - r.2‖) := by
    rw [norm_sub_rev, ← neg_sub, neg_div, neg_one_mul]
  have h2 : (charge r.1).1 * (charge q.1).2 + (charge r.1).2 * (charge q.1).1 =
      (charge q.1).1 * (charge r.1).2 + (charge q.1).2 * (charge r.1).1 := by ring
  have h3 : (-1 : ℂ) ^ ((charge q.1).1 * (charge r.1).2 + (charge q.1).2 * (charge r.1).1) *
      (-1) ^ ((charge r.1).1 * (charge q.1).2) = (-1) ^ ((charge q.1).1 * (charge r.1).2) := by
    rw [← zpow_add₀ (by norm_num), add_assoc, mul_comm (charge r.1).1, ← two_mul,
      zpow_add₀ (by norm_num), zpow_mul (-1) 2]
    norm_num
  rw [pairFactor, pairFactor, h1, h2, mul_zpow, mul_right_comm _ _ ((-1 : ℂ) ^ _), h3,
    norm_sub_rev r.2, mul_comm (momenta R r.1).1, mul_comm (momenta R r.1).2,
    mul_comm ((-1 : ℂ) ^ _)]

/-- The mean of a current in the presence of charges `p`. -/
def current (p : Label → ℝ) (l : List (Label × ℂ)) (z : ℂ) : ℂ :=
  (l.map fun q => (p q.1 : ℂ) / (z - q.2)).sum

/-- The points at which the product of the currents stands. -/
def marginalPoints (l : List (Label × ℂ)) : Finset ℂ :=
  ((l.filter fun q => q.1 = none).map Prod.snd).toFinset

/-- The propagator of a current. -/
def propagator (a b : ℂ) : ℂ := ((a - b) ^ 2)⁻¹

theorem propagator_comm (a b : ℂ) : propagator a b = propagator b a := by
  rw [propagator, propagator, ← neg_sub a b, neg_sq]

/-- The contribution of the holomorphic currents in the presence of charges `p`. -/
def currentPart (p : Label → ℝ) (l : List (Label × ℂ)) : ℂ :=
  wick propagator (current p l) (marginalPoints l)

/-- The correlator. It vanishes unless momentum and winding add up to zero. -/
def correlator (R : ℝ) (l : List (Label × ℂ)) : ℂ :=
  if (l.map fun q => charge q.1).sum = 0 then
    currentPart (fun f => (momenta R f).1) l * conj (currentPart (fun f => (momenta R f).2) l) *
      pairProd (pairFactor R) l
  else 0

theorem currentPart_perm (p : Label → ℝ) {l l' : List (Label × ℂ)} (h : l.Perm l') :
    currentPart p l = currentPart p l' := by
  have h1 : current p l = current p l' := funext fun z => (h.map _).sum_eq
  have h2 : marginalPoints l = marginalPoints l' :=
    List.toFinset_eq_of_perm _ _ ((h.filter _).map _)
  rw [currentPart, currentPart, h1, h2]

/-- **The order of the fields does not matter.** -/
theorem correlator_perm (R : ℝ) {l l' : List (Label × ℂ)} (h : l.Perm l') :
    correlator R l = correlator R l' := by
  rw [correlator, correlator, currentPart_perm _ h, currentPart_perm _ h,
    pairProd_perm (pairFactor_comm R) h, (h.map _).sum_eq]

theorem correlator_nil (R : ℝ) : correlator R [] = 1 := by
  simp [correlator, currentPart, marginalPoints, pairProd]

/-- Additive functions of the charges of a neutral family of fields add up to zero. -/
theorem sum_map_charge {M : Type*} [AddCommMonoid M] (φ : ℤ × ℤ →+ M) {l : List (Label × ℂ)}
    (hl : (l.map fun q => charge q.1).sum = 0) : (l.map fun q => φ (charge q.1)).sum = 0 := by
  have h := map_list_sum φ (l.map fun q => charge q.1)
  rw [hl, map_zero, List.map_map] at h
  exact h.symm

theorem mem_marginalPoints {l : List (Label × ℂ)} {z : ℂ} :
    z ∈ marginalPoints l ↔ (none, z) ∈ l := by
  simp [marginalPoints]

/-- The holomorphic part with one more product of currents. -/
theorem currentPart_cons_none {p : Label → ℝ} (hp : p none = 0) {l : List (Label × ℂ)} {z : ℂ}
    (hz : (none, z) ∉ l) : currentPart p ((none, z) :: l) =
      current p l z * currentPart p l + ∑ a ∈ marginalPoints l,
        propagator z a * wick propagator (current p l) ((marginalPoints l).erase a) := by
  have h1 : current p ((none, z) :: l) = current p l := funext fun w => by
    rw [current, List.map_cons, List.sum_cons, hp, Complex.ofReal_zero, zero_div, zero_add, current]
  have h2 : marginalPoints ((none, z) :: l) = insert z (marginalPoints l) := by
    ext w
    simp [mem_marginalPoints]
  rw [currentPart, h1, h2, wick_insert propagator_comm (mem_marginalPoints.not.2 hz), currentPart]

/-- The charge of the product of the currents is zero. -/
theorem pairFactor_none (R : ℝ) (z : ℂ) (q : Label × ℂ) : pairFactor R (none, z) q = 1 := by
  simp [pairFactor, momenta, charge]

/-- **The correlator with one more product of currents.** -/
theorem correlator_cons_none (R : ℝ) {l : List (Label × ℂ)} (z : ℂ)
    (hl : (l.map fun q => charge q.1).sum = 0) : correlator R ((none, z) :: l) =
      currentPart (fun f => (momenta R f).1) ((none, z) :: l) *
        conj (currentPart (fun f => (momenta R f).2) ((none, z) :: l)) *
          pairProd (pairFactor R) l := by
  have h1 : (l.map (pairFactor R (none, z))).prod = 1 :=
    List.prod_eq_one fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact pairFactor_none R z q
  rw [correlator, if_pos (by simpa [charge] using hl), pairProd, h1, one_mul]

end ComplementaryLemmas.CompactBoson
