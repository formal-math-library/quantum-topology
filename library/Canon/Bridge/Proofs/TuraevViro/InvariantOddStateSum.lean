/-
The Turaev–Viro invariant at an odd level as a multiple of the SO(3) state sum.
-/
import Canon.TuraevViro.InvariantOdd
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Lemmas.TuraevViro.StateSum
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol.Widening.Agreement
import Canon.TuraevViro.InvariantSO3

/-!
# The invariant at an odd level and the SO(3) state sum

The `6j`-symbols with square roots of the invariant at an odd level multiply, over a triangulation,
to the tetrahedral coefficients divided by the trihedral coefficients of the SO(3) state sum: each
face is a side of two tetrahedra, and the two square roots multiply to its face symbol.

## Main results

* `TuraevViro.GluedTetrahedra.invariantOdd_eq_two_zpow_mul`: the invariant is `2^(b₂ - b₀)` times
  the SO(3) invariant.
-/

open QuantumGroup

namespace TuraevViro.GluedTetrahedra

variable {M : Type} [TopologicalSpace M]

/-- The `6j`-symbol without normalising factors at `A²` is that of the state sums at `A`. -/
theorem sixJSymbol_eq_turaevViro_sixJ (A : ℂˣ) (i j k l m n : ℕ) :
    sixJSymbol (A ^ 2) i j k l m n = TuraevViro.sixJ A i j k l m n := by
  simp only [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, TuraevViro.sixJ,
    Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    balancedFactorial_eq_qFactorial, min_assoc]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The factor that a side of a tetrahedron with the multiset `m` of colours contributes to the
`6j`-symbols: `√-1^s Δ(m)`, with `s` the half sum of `m` and `Δ(m)` the principal square root of
`∏_{p ∈ m} [s - p]! / [s + 1]!`, the quantum integers being taken at `A²`. -/
noncomputable def sideFactor (A : ℂˣ) (m : Multiset ℕ) : ℂ :=
  Complex.I ^ (m.sum / 2) *
    (triX A m / QuantumGroup.qFactorial (A ^ 2) (m.sum / 2 + 1)) ^ (1 / 2 : ℂ)

/-- The square of the factor of a side is the face symbol of its three colours. -/
theorem sideFactor_sq (A : ℂˣ) (i j k : ℕ) :
    sideFactor A {i, j, k} ^ 2 = faceSymbol A i j k := by
  rw [faceSymbol_eq, sideFactor, mul_pow, cpow_half_sq, ← pow_mul, mul_comm _ 2, pow_mul,
    Complex.I_sq]
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, add_assoc]
  ring

/-- A triple of even colours that is admissible at an odd level is an admissible triple of the
`6j`-symbols at `e^(2πi/r)`. -/
theorem isAdmissibleTuraevViroTriple_of_admissible {r i j k : ℕ} (hr : Odd r)
    (h : Admissible r i j k) (hi : Even i) (hj : Even j) (hk : Even k) :
    IsAdmissibleTuraevViroTriple r i j k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := h
  obtain ⟨n, rfl⟩ := hr
  have mem : ∀ {a : ℕ}, a + 2 ≤ 2 * n + 1 → Even a → a ∈ turaevViroColors (2 * n + 1) := by
    intro a ha hev
    rw [Nat.even_iff] at hev
    simp only [turaevViroColors, Finset.mem_filter, Finset.mem_range, Nat.even_iff]
    exact ⟨by omega, hev⟩
  exact ⟨mem h1 hi, mem h2 hj, mem h3 hk, by omega, by omega, by omega, by omega⟩

/-- The `6j`-symbol of an admissible 6-tuple of even colours at `e^(2πi/r)` is the product of the
factors of its four triples and of the `6j`-symbol without normalising factors at `A`, where
`A² = e^(2πi/r)`. -/
theorem turaevViroSixJSymbol_eq_sideFactor_mul_sixJ {r : ℕ} (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) {a₁ a₂ a₃ a₄ a₅ a₆ : ℕ}
    (h₁ : IsAdmissibleTuraevViroTriple r a₁ a₂ a₃) (h₂ : IsAdmissibleTuraevViroTriple r a₂ a₄ a₆)
    (h₃ : IsAdmissibleTuraevViroTriple r a₁ a₅ a₆) (h₄ : IsAdmissibleTuraevViroTriple r a₃ a₄ a₅) :
    turaevViroSixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ =
      sideFactor A {a₁, a₂, a₃} * sideFactor A {a₂, a₄, a₆} * sideFactor A {a₁, a₅, a₆} *
        sideFactor A {a₃, a₄, a₅} * sixJ A a₁ a₂ a₃ a₄ a₅ a₆ := by
  have key := turaevViroSixJSymbol_eq_I_pow_mul_sixJSymbol_of_three_le r a₁ a₂ a₃ a₄ a₅ a₆ hr3
    h₁ h₂ h₃ h₄
  dsimp only at key
  have ev : ∀ {a}, a ∈ turaevViroColors r → Even a := fun h => (Finset.mem_filter.1 h).2
  obtain ⟨k₁, e₁⟩ := ev h₁.1
  obtain ⟨k₂, e₂⟩ := ev h₁.2.1
  obtain ⟨k₃, e₃⟩ := ev h₁.2.2.1
  obtain ⟨k₄, e₄⟩ := ev h₂.2.1
  obtain ⟨k₅, e₅⟩ := ev h₃.2.1
  obtain ⟨k₆, e₆⟩ := ev h₂.2.2.1
  have hΔ : ∀ a b c : ℕ,
      (balancedFactorial (turaevViroRoot r) ((a + b - c) / 2) *
        balancedFactorial (turaevViroRoot r) ((b + c - a) / 2) *
          balancedFactorial (turaevViroRoot r) ((a + c - b) / 2) /
            balancedFactorial (turaevViroRoot r) ((a + b + c) / 2 + 1)) ^ (1 / 2 : ℂ) =
        (triX A {a, b, c} / QuantumGroup.qFactorial (A ^ 2) (({a, b, c} : Multiset ℕ).sum / 2 + 1))
          ^ (1 / 2 : ℂ) := by
    intro a b c
    have h1 : (a + b - c) / 2 = (a + (b + c)) / 2 - c := by omega
    have h2 : (b + c - a) / 2 = (a + (b + c)) / 2 - a := by omega
    have h3 : (a + c - b) / 2 = (a + (b + c)) / 2 - b := by omega
    simp only [triX, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      h1, h2, h3, hA, balancedFactorial_eq_qFactorial, add_assoc]
    congr 2
    ring
  have hI : Complex.I ^ (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) =
      Complex.I ^ (({a₁, a₂, a₃} : Multiset ℕ).sum / 2) *
        Complex.I ^ (({a₂, a₄, a₆} : Multiset ℕ).sum / 2) *
          Complex.I ^ (({a₁, a₅, a₆} : Multiset ℕ).sum / 2) *
            Complex.I ^ (({a₃, a₄, a₅} : Multiset ℕ).sum / 2) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  rw [key, hΔ, hΔ, hΔ, hΔ, hI, ← hA, sixJSymbol_eq_turaevViro_sixJ]
  simp only [sideFactor]
  ring

/-- Under an admissible colouring with even colours at an odd level, the `6j`-symbol of a
tetrahedron is the product of the factors of its four sides and of its `6j`-symbol without
normalising factors. -/
theorem turaevViroSixJSymbol_colour_eq {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) (T : GluedTetrahedra M) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    (he : ∀ e, Even (c e)) (t : T.Tet) :
    turaevViroSixJSymbol r (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
        (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
        (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide)) =
      (∏ a : Fin 4, sideFactor A (T.sideMultiset c (t, a))) * T.tetWeight A c t := by
  have ev : ∀ (a b : Fin 4) (h : a ≠ b), Even (T.colour c t a b h) := fun a b h => he _
  have h3 := hc (t, 3)
  have h2 := hc (t, 2)
  have h1 := hc (t, 1)
  have h0 := hc (t, 0)
  rw [sideColours_three] at h3
  rw [sideColours_two] at h2
  rw [sideColours_one] at h1
  rw [sideColours_zero] at h0
  have m3 := T.sideColours_multiset c (t, 3)
  have m2 := T.sideColours_multiset c (t, 2)
  have m1 := T.sideColours_multiset c (t, 1)
  have m0 := T.sideColours_multiset c (t, 0)
  rw [sideColours_three] at m3
  rw [sideColours_two] at m2
  rw [sideColours_one] at m1
  rw [sideColours_zero] at m0
  dsimp only at m0 m1 m2 m3 h0 h1 h2 h3
  have a3 := isAdmissibleTuraevViroTriple_of_admissible hr h3 (ev _ _ _) (ev _ _ _) (ev _ _ _)
  have a2 : IsAdmissibleTuraevViroTriple r (T.colour c t 0 1 (by decide))
      (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide)) := by
    have := isAdmissibleTuraevViroTriple_of_admissible hr h2 (ev _ _ _) (ev _ _ _) (ev _ _ _)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := this
    exact ⟨q1, q3, q2, by omega, by omega, by omega, by omega⟩
  have a1 : IsAdmissibleTuraevViroTriple r (T.colour c t 0 2 (by decide))
      (T.colour c t 2 3 (by decide)) (T.colour c t 0 3 (by decide)) := by
    have := isAdmissibleTuraevViroTriple_of_admissible hr h1 (ev _ _ _) (ev _ _ _) (ev _ _ _)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := this
    exact ⟨q1, q3, q2, by omega, by omega, by omega, by omega⟩
  have a0 : IsAdmissibleTuraevViroTriple r (T.colour c t 1 2 (by decide))
      (T.colour c t 2 3 (by decide)) (T.colour c t 1 3 (by decide)) := by
    have := isAdmissibleTuraevViroTriple_of_admissible hr h0 (ev _ _ _) (ev _ _ _) (ev _ _ _)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := this
    exact ⟨q1, q3, q2, by omega, by omega, by omega, by omega⟩
  rw [turaevViroSixJSymbol_eq_sideFactor_mul_sixJ hr3 hA a3 a1 a2 a0, Fin.prod_univ_four,
    tetWeight]
  simp only [sideMultiset]
  rw [← m0, ← m1, ← m2, ← m3,
    multiset_triple_swap (T.colour c t 0 1 (by decide)) (T.colour c t 1 3 (by decide)),
    multiset_triple_swap (T.colour c t 0 2 (by decide)) (T.colour c t 2 3 (by decide)),
    multiset_triple_swap (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))]
  ring

/-- Under an admissible colouring with even colours at an odd level, the product of the
`6j`-symbols of the tetrahedra is the product of the face symbols of the faces and of the
`6j`-symbols without normalising factors of the tetrahedra: each face is a side of two
tetrahedra, and the two factors of its sides multiply to its face symbol. -/
theorem prod_turaevViroSixJSymbol_eq {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) (T : GluedTetrahedra M) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    (he : ∀ e, Even (c e)) :
    ∏ t : T.Tet, turaevViroSixJSymbol r (T.colour c t 0 1 (by decide))
        (T.colour c t 0 2 (by decide)) (T.colour c t 1 2 (by decide))
        (T.colour c t 2 3 (by decide)) (T.colour c t 1 3 (by decide))
        (T.colour c t 0 3 (by decide)) =
      (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t := by
  rw [Finset.prod_congr rfl fun t _ => turaevViroSixJSymbol_colour_eq hr hr3 hA T hc he t,
    Finset.prod_mul_distrib,
    T.prod_side_eq_sq (fun x => sideFactor A (T.sideMultiset c x))
      (fun f => by rw [T.sideMultiset_glue]), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [faceWeight, sideMultiset, ← T.sideColours_multiset, sideFactor_sq]

/-- For odd `r ≥ 3` the invariant is `2^(b₂ - b₀)` times the SO(3) invariant at a unit `A` with
`A² = exp (2πi/r)`. -/
theorem invariantOdd_eq_two_zpow_mul {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) (T : GluedTetrahedra M) :
    T.invariantOdd r =
      2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :
          ℤ) - T.numClosedComponents) * T.invariantSO3 r A := by
  classical
  have hq : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) (n : ℤ) ≠ (0 : ℂ) := fun n h0 hn =>
    hA ▸ balancedInt_turaevViroRoot_ne_zero hr h0 hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hη : ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^ (2 * Nat.card T.Vertex) =
      ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex := by
    rw [pow_mul]
    congr 1
    rw [hA, Units.val_inv_eq_inv_val, turaevViroRoot_sub_inv_eq_I_mul, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hr0.le, turaevViroZeta]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
  rw [invariantOdd, invariantSO3, hη, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hc1, he⟩ := Finset.mem_filter.1 hc
  rw [admissibleColourings] at hc1
  have hadm := (Finset.mem_filter.1 hc1).2
  have hkl := T.kauffmanLinsWeight_eq hq hadm
  rw [kauffmanLinsWeight] at hkl
  rw [hkl, prod_turaevViroSixJSymbol_eq hr hr3 hA T hadm he, hA, mul_assoc]

end TuraevViro.GluedTetrahedra
