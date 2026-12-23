import Canon.Lemmas.Coxeter.SymmetricGroup

/-!
# Flat cochains on the Cayley graph of the symmetric group

Take the Cayley graph of the symmetric group on `n + 1` letters for the adjacent transpositions,
and a function `T` on its oriented edges with values in a commutative group. If the product of `T`
is trivial around every relator loop of the Coxeter presentation (an edge and its reverse, a
commutation square, a braid hexagon), then `T` is the coboundary of a function on the vertices:
`Equiv.Perm.exists_gauge_of_flat`. The proof lifts the right translations to the product of the
group with the coefficients and applies the universal property of the Coxeter presentation
(`Equiv.Perm.exists_lift_of_coxeter_relations`).
-/

namespace Equiv.Perm

variable {n : ℕ} {A : Type*} [CommGroup A]

/-- The adjacent transposition of `i` and `i + 1` in `Fin (n + 1)`. -/
abbrev adjSwap (i : Fin n) : Perm (Fin (n + 1)) := swap i.castSucc i.succ

/-- An adjacent transposition is an involution. -/
theorem adjSwap_mul_self (i : Fin n) : adjSwap i * adjSwap i = 1 := swap_mul_self _ _

/-- Adjacent transpositions with indices at least two apart commute. -/
theorem adjSwap_comm {i j : Fin n} (h : (i : ℕ) + 1 < j) :
    adjSwap i * adjSwap j = adjSwap j * adjSwap i := by
  have h0 := (coxeterSystem n).simple_mul_simple_pow i j
  rw [coxeterSystem_simple, coxeterSystem_simple, SymmetricCoxeter.A_apply,
    if_neg (by intro h'; subst h'; omega), if_neg (by omega)] at h0
  exact (SymmetricCoxeter.mul_pow_two_eq_one_iff (adjSwap_mul_self i) (adjSwap_mul_self j)).mp h0

/-- Consecutive adjacent transpositions satisfy the braid relation. -/
theorem adjSwap_braid {i j : Fin n} (h : (i : ℕ) + 1 = j) :
    adjSwap i * adjSwap j * adjSwap i = adjSwap j * adjSwap i * adjSwap j := by
  have h0 := (coxeterSystem n).simple_mul_simple_pow i j
  rw [coxeterSystem_simple, coxeterSystem_simple, SymmetricCoxeter.A_apply,
    if_neg (by intro h'; subst h'; omega), if_pos (by omega)] at h0
  exact (SymmetricCoxeter.mul_pow_three_eq_one_iff (adjSwap_mul_self i) (adjSwap_mul_self j)).mp h0

/-- A cochain `T` on the Cayley graph of the symmetric group with respect to the adjacent
transpositions, with values in a commutative group, that is flat around the relators of the Coxeter
presentation (back-and-forth edges, commutation squares, braid hexagons) is a coboundary. -/
theorem exists_gauge_of_flat (T : Perm (Fin (n + 1)) → Fin n → A)
    (h1 : ∀ x i, T x i * T (x * adjSwap i) i = 1)
    (h2 : ∀ x (i j : Fin n), (i : ℕ) + 1 < j →
      T x i * T (x * adjSwap i) j = T x j * T (x * adjSwap j) i)
    (h3 : ∀ x (i j : Fin n), (i : ℕ) + 1 = j →
      T x i * T (x * adjSwap i) j * T (x * adjSwap i * adjSwap j) i =
        T x j * T (x * adjSwap j) i * T (x * adjSwap j * adjSwap i) j) :
    ∃ f : Perm (Fin (n + 1)) → A, ∀ x i, T x i = (f x)⁻¹ * f (x * adjSwap i) := by
  classical
  -- the lifted right translations on `Perm × A`
  let F : Fin n → Perm (Fin (n + 1)) × A → Perm (Fin (n + 1)) × A :=
    fun i p => (p.1 * adjSwap i, p.2 * T p.1 i)
  have hF : ∀ i, Function.Involutive (F i) := by
    rintro i ⟨w, ε⟩
    simp only [F, mul_assoc, adjSwap_mul_self, mul_one, h1]
  let ρ : Fin n → Perm (Perm (Fin (n + 1)) × A) := fun i => (hF i).toPerm
  have hρ : ∀ i p, ρ i p = (p.1 * adjSwap i, p.2 * T p.1 i) := fun i p => rfl
  obtain ⟨φ, hφ⟩ := exists_lift_of_coxeter_relations ρ
    (fun i => by
      ext p : 1
      simp only [Perm.mul_apply, Perm.one_apply]
      exact hF i p)
    (fun i j hij => by
      ext p : 1
      obtain ⟨w, ε⟩ := p
      simp only [Perm.mul_apply, hρ]
      have hc := adjSwap_comm hij
      have hT := h2 w i j hij
      refine Prod.ext ?_ ?_
      · simp only [mul_assoc, hc]
      · simp only [mul_assoc, hT])
    (fun i j hij => by
      ext p : 1
      obtain ⟨w, ε⟩ := p
      simp only [Perm.mul_apply, hρ]
      have hb := adjSwap_braid hij
      have hT := h3 w i j hij
      simp only [mul_assoc] at hb hT
      refine Prod.ext ?_ ?_
      · simp only [mul_assoc, hb]
      · simp only [mul_assoc, hT])
  let g : Perm (Fin (n + 1)) → Perm (Fin (n + 1)) × A := fun u => φ u⁻¹ (1, 1)
  have hg : ∀ u i, g (u * adjSwap i) = ((g u).1 * adjSwap i, (g u).2 * T (g u).1 i) := by
    intro u i
    have : (u * adjSwap i)⁻¹ = adjSwap i * u⁻¹ := by
      rw [mul_inv_rev, swap_inv]
    simp only [g, this, map_mul, Perm.mul_apply, hφ, hρ]
  have hg1 : ∀ u, (g u).1 = u := by
    intro u
    induction u using (coxeterSystem n).simple_induction_right with
    | one =>
      show (φ (1 : Perm (Fin (n + 1)))⁻¹ (1, 1)).1 = 1
      rw [inv_one, map_one]
      rfl
    | mul_simple_right u i ih => rw [coxeterSystem_simple, hg, ih]
  refine ⟨fun u => (g u).2, fun x i => ?_⟩
  simp only [hg, hg1]
  rw [inv_mul_cancel_left]

/-- Integer-sign version of `exists_gauge_of_flat`. -/
theorem exists_sign_gauge_of_flat (T : Perm (Fin (n + 1)) → Fin n → ℤˣ)
    (h1 : ∀ x i, T x i * T (x * adjSwap i) i = 1)
    (h2 : ∀ x (i j : Fin n), (i : ℕ) + 1 < j →
      T x i * T (x * adjSwap i) j = T x j * T (x * adjSwap j) i)
    (h3 : ∀ x (i j : Fin n), (i : ℕ) + 1 = j →
      T x i * T (x * adjSwap i) j * T (x * adjSwap i * adjSwap j) i =
        T x j * T (x * adjSwap j) i * T (x * adjSwap j * adjSwap i) j) :
    ∃ f : Perm (Fin (n + 1)) → ℤˣ, ∀ x i, T x i = f x * f (x * adjSwap i) := by
  obtain ⟨f, hf⟩ := exists_gauge_of_flat T h1 h2 h3
  exact ⟨f, fun x i => by rw [hf x i, Int.units_inv_eq_self]⟩

end Equiv.Perm
