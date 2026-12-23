/-
The row of the full knot complex counts the discs that miss the second basepoint.
-/
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.FloerAnalysis.MINUS.Differential

/-!
# The row of the full knot complex

In the full complex of a doubly pointed diagram the coefficient of `[y, i - k]` in the
differential of `[x, i]` counts the discs of index one from `x` to `y` with multiplicity `k` at
`w`.  When the two multiplicities of every class differ by the difference of the levels of its
ends, the entries between basis elements with one second level are those of the hat differential
with the basepoint `z`, as those with one first level are those with the basepoint `w`.

## Main results

* `FloerAnalysis.Surgery.infinityDifferential_single_apply_sub`: an entry is a coefficient.
* `FloerAnalysis.Surgery.infinityDifferential_row_eq`: the row is the hat differential at `z`.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer KnotFloer Finsupp

namespace FloerAnalysis.Surgery

section Algebra

variable {G : Type*}
  (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2)))

/-- An entry of the full differential is a coefficient of the minus differential. -/
theorem infinityDifferential_single_apply_sub (x y : G) (i : ℤ) (k : ℕ) :
    infinityDifferential δ (single (x, i) 1) (y, i - k) =
      MvPolynomial.coeff (single 0 k) (δ (single x 1) y) := by
  classical
  rw [infinityDifferential_single]
  generalize δ (single (x, i).1 1) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [map_add, hu, hw]
  | single z f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [toInfinity_single_monomial]
      by_cases hz : z = y
      · subst hz
        have hm : m = single 0 (m 0) := Finsupp.ext fun j => by simp [Subsingleton.elim j 0]
        rw [single_eq_same, MvPolynomial.coeff_monomial, single_apply]
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · simp only [Prod.mk.injEq, true_and] at h
          rw [hm]
          congr 1
          omega
        · simp [h]
      · rw [single_eq_of_ne (fun h => hz (Prod.ext_iff.1 h).1.symm), single_eq_of_ne (Ne.symm hz),
          MvPolynomial.coeff_zero]
    | add f g hf hg => simp only [single_add, map_add, Finsupp.add_apply, MvPolynomial.coeff_add,
        hf, hg]

/-- The differential does not raise the first level. -/
theorem infinityDifferential_apply_eq_zero (x y : G) {i j : ℤ} (h : i < j) :
    infinityDifferential δ (single (x, i) 1) (y, j) = 0 := by
  classical
  rw [infinityDifferential_single]
  generalize δ (single (x, i).1 1) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [map_add, hu, hw]
  | single z f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [toInfinity_single_monomial, single_eq_of_ne]
      intro e
      have := (Prod.ext_iff.1 e).2
      simp only at this
      omega
    | add f g hf hg => simp only [single_add, map_add, Finsupp.add_apply, hf, hg, add_zero]

end Algebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- **The row.**  If every class of index one between `x` and `y` that has a disc has a
multiplicity at `w`, non-negative, and one at `z`, their difference being `A x - A y`, then the
entry of the full differential between the elements of second level `s` over `x` and `y` is that of
the hat differential with the basepoint `z`. -/
theorem infinityDifferential_row_eq [Finite ↥(torus.model q a ∩ torus.model q b)]
    (A : ↥(torus.model q a ∩ torus.model q b) → ℤ) (s : ℤ)
    (x y : ↥(torus.model q a ∩ torus.model q b))
    (hfin : Finite (MinusDifferential.IndexOneDiscs q a b J (x : X) (y : X)))
    (hmult : ∀ φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X),
      HasClassMaslovIndex q a b φ 1 →
      Nonempty (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b)
        (x : X) (y : X) φ) →
      ∃ m n : ℤ, 0 ≤ m ∧ (∀ l, HasClassMultiplicity q a b w φ l ↔ l = m) ∧
        (∀ l, HasClassMultiplicity q a b z φ l ↔ l = n) ∧ n - m = A x - A y) :
    infinityDifferential (minusDifferential.model q a b (fun _ : Fin 1 => w) J)
        (single (x, s - A x) 1) (y, s - A y) =
      hatFloerDifferential q a b (fun _ : Fin 1 => z) (fun _ => z) J (single x 1) y := by
  set P : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X) → Prop := fun φ =>
    (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
      ∀ (_ : Fin 1) n, HasClassMultiplicity q a b z φ n ↔ n = 0
  have hfinP : Finite (Σ φ : {φ // HasClassMaslovIndex q a b φ 1 ∧ P φ},
      unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b)
        (x : X) (y : X) φ.1) := by
    refine Finite.of_injective
      (fun p => (⟨⟨p.1.1, p.1.2.1⟩, p.2⟩ : MinusDifferential.IndexOneDiscs q a b J (x : X) (y : X)))
      ?_
    rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
    cases h
    rfl
  rw [HatDifferential.single_apply, HatDifferential.diskCount_eq_natCard (P := P) hfinP]
  rcases lt_or_ge (A y) (A x) with hlt | hle
  · rw [infinityDifferential_apply_eq_zero _ x y (show s - A x < s - A y by omega)]
    have : IsEmpty (Σ φ : {φ // HasClassMaslovIndex q a b φ 1 ∧ P φ},
        unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b)
          (x : X) (y : X) φ.1) := ⟨fun p => by
      obtain ⟨m, n, hm, -, hz, hmn⟩ := hmult p.1.1 p.1.2.1 ⟨p.2⟩
      have := ((hz 0).1 ((p.1.2.2.2 0 0).2 rfl))
      omega⟩
    simp
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ A y - A x by omega)
    rw [show s - A y = s - A x - (k : ℤ) by omega, infinityDifferential_single_apply_sub,
      MinusDifferential.coeff_single_apply hfin]
    refine congrArg Nat.cast ?_
    refine Nat.card_eq_of_bijective (fun p => ⟨⟨p.1.1, p.1.2.1, p.1.2.2.1, fun i n => ?_⟩, p.2⟩)
      ⟨?_, ?_⟩
    · obtain ⟨m, n', -, hw, hz, hmn⟩ := hmult p.1.1 p.1.2.1 ⟨p.2⟩
      have : m = k := by
        have := (hw _).1 ((p.1.2.2.2 0 _).2 rfl)
        simpa using this.symm
      rw [hz]
      omega
    · rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
      cases h
      rfl
    · rintro ⟨⟨φ, h1, h2, h3⟩, O⟩
      obtain ⟨m, n', -, hw, hz, hmn⟩ := hmult φ h1 ⟨O⟩
      have hn : n' = 0 := ((hz 0).1 ((h3 0 0).2 rfl)).symm
      refine ⟨⟨⟨φ, h1, h2, fun i n => ?_⟩, O⟩, rfl⟩
      rw [hw, single_apply, if_pos (Subsingleton.elim _ _)]
      omega

end FloerAnalysis.Surgery
