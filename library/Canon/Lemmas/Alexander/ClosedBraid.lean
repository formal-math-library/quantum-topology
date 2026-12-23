/-
The Alexander polynomials of a knot of the 3-sphere that is a closure of a braid.
-/
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Alexander.KnotComplement
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Burau.ConwayMarkov
import Canon.Lemmas.Burau.FoxOrder
import Canon.Lemmas.Burau.Symmetry
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.ClosedBraidPresentation

/-!
# The Alexander polynomial of a closed braid

Let `K` be a knot of the 3-sphere that is equivalent to the image of a closure of a braid `β`.
The group of `K` is presented by the Artin relators of a word of `β`, and the Alexander matrix
of this presentation is `1 - B` up to a unit, for the Burau matrix `B` of `β`.  So the Alexander
polynomials of `K` are read off the Burau matrix.

* `Alexander.exists_eq_alexander_of_isClosure`: the Burau polynomial `Burau.alexander β` is
  `± T ^ j` times every Alexander polynomial of `K`.
* `Alexander.isAlexanderPolynomial_iff_of_isClosure`: the Alexander polynomials of `K` are the
  Laurent polynomials `± T ^ j * Burau.alexander β`.
* `Alexander.IsAlexanderPolynomial.exists_invert_eq_of_knot`: the Alexander polynomials of a
  knot of the 3-sphere are symmetric up to a power of `T`.
* `Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized`: a knot of the 3-sphere
  has exactly one Conway-normalised Alexander polynomial.
* `Alexander.IsConwayNormalized.eq_alexander_of_isClosure`: it is the Burau polynomial
  `Burau.alexander β` of every braid `β` of which the knot is a closure.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace Alexander

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {n : ℕ} {β : Braid.BraidGroup n} {Δ : ℤ[T;T⁻¹]}

/-- **The Alexander polynomial of a closed braid is its Burau polynomial.**  Let the knot `K`
of the 3-sphere be isotopic to the image of a closure of the braid `β`.  Then the Burau
polynomial `Burau.alexander β` is `± T ^ j` times every Alexander polynomial of `K`. -/
theorem exists_eq_alexander_of_isClosure (hK : K.IsotopicB k.toSphere)
    (hβ : Braid.IsClosure β k) (hΔ : IsAlexanderPolynomial ↥K.complement Δ) :
    ∃ j : ℤ, Burau.alexander β = T j * Δ ∨ Burau.alexander β = -(T j * Δ) := by
  obtain ⟨w₀, L₀, rfl, hL₀, hiso₀⟩ := hβ
  have hn : 0 < n := by
    obtain ⟨f, -⟩ := hL₀
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f 0).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- one more strand and one more crossing: the word is not empty
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1 + 1 - 1), i = Fin.last n := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁, hiso₁⟩ := hL₀.exists_isotopic_stabilised i (by simp [hi]) true
  have hiso : L₁.IsotopicB k := hiso₁.symm.trans hiso₀
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk (n + 1 + 1)
      (FreeGroup.mk (w₀.map Braid.liftLetter ++ [(i, true)]))) k := ⟨_, L₁, rfl, hL₁, hiso⟩
  obtain ⟨-, x, φ, hφ, -, hord⟩ := hΔ
  obtain ⟨e⟩ := hL₁.nonempty_mulEquiv_presentedGroup_complement (by simp)
    (hK.trans (Knot.Link.isotopic_toSphere_iff.2 hiso).symm) x
  obtain ⟨-, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure _ k hcl
  obtain ⟨j, hj⟩ := Burau.exists_eq_alexander_of_isOrder _ hcyc
    (Burau.invert_alexander_of_isClosure _ k hcl) e φ hφ hord
  have hst : Burau.alexander (Braid.BraidGroup.mk (n + 1 + 1) (FreeGroup.mk
      (w₀.map Braid.liftLetter ++ [(i, true)]))) =
      Burau.alexander (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w₀)) := by
    rw [Braid.BraidGroup.mk_map_liftLetter_append, if_pos rfl, hi]
    exact Burau.alexander_stab _
  rw [hst] at hj
  exact ⟨j, hj⟩

/-- The Burau polynomial of a braid whose closure is a knot is symmetric. -/
theorem invert_alexander_of_isClosure (hβ : Braid.IsClosure β k) :
    invert (Burau.alexander β) = Burau.alexander β := by
  obtain ⟨w, L, rfl, hL, hiso⟩ := hβ
  exact Burau.invert_alexander_of_isClosure w k ⟨w, L, rfl, hL, hiso⟩

/-- The value at `T = 1` of the Burau polynomial of a braid whose closure is a knot is `1`. -/
theorem eval₂_one_alexander_of_isClosure (hβ : Braid.IsClosure β k) :
    eval₂ (RingHom.id ℤ) 1 (Burau.alexander β) = 1 := by
  obtain ⟨w, L, rfl, hL, hiso⟩ := hβ
  obtain ⟨-, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w k ⟨w, L, rfl, hL, hiso⟩
  apply Burau.eval₂_one_alexander_of_isCycleOn
  have h := hcyc.inv
  rwa [Braid.strandPerm_eq_toPerm_inv, inv_inv] at h

/-- Every knot of the 3-sphere is isotopic to the image of a closure of a braid. -/
theorem exists_isClosure_of_knot (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      (β : Braid.BraidGroup n), K.IsotopicB k.toSphere ∧ Braid.IsClosure β k := by
  obtain ⟨k, hKk⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨k', hkk', hbr⟩ := k.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := Braid.IsBraided.exists_isClosure (K := k') hbr
  exact ⟨k, n, β, hKk, hβ.of_isotopic hkk'.symm⟩

/-- **The Alexander polynomials of a closed braid.**  Let the knot `K` of the 3-sphere be
isotopic to the image of a closure of the braid `β`.  The Alexander polynomials of `K` are the
Laurent polynomials `± T ^ j * Burau.alexander β`. -/
theorem isAlexanderPolynomial_iff_of_isClosure (hK : K.IsotopicB k.toSphere)
    (hβ : Braid.IsClosure β k) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥K.complement Δ ↔
      ∃ j : ℤ, Δ = T j * Burau.alexander β ∨ Δ = -(T j * Burau.alexander β) := by
  have hT : ∀ j : ℤ, (T (-j) : ℤ[T;T⁻¹]) * T j = 1 := fun j => by rw [← T_add]; simp
  constructor
  · intro hΔ
    obtain ⟨j, hj | hj⟩ := exists_eq_alexander_of_isClosure hK hβ hΔ
    · exact ⟨-j, Or.inl (by rw [hj, ← mul_assoc, hT, one_mul])⟩
    · exact ⟨-j, Or.inr (by rw [hj, mul_neg, neg_neg, ← mul_assoc, hT, one_mul])⟩
  · rintro ⟨j, hj⟩
    obtain ⟨Δ₀, hΔ₀⟩ := exists_isAlexanderPolynomial_knot_complement K
    obtain ⟨i, hi⟩ := exists_eq_alexander_of_isClosure hK hβ hΔ₀
    have hu : ∀ (j : ℤ) (p : ℤ[T;T⁻¹]), Associated p (T j * p) := fun j p =>
      ⟨(isUnit_T j).unit, by rw [IsUnit.unit_spec, mul_comm]⟩
    have hu' : ∀ (j : ℤ) (p : ℤ[T;T⁻¹]), Associated p (-(T j * p)) := fun j p =>
      (hu j p).neg_right
    have h₀ : Associated Δ₀ (Burau.alexander β) := by
      rcases hi with hi | hi <;> rw [hi]
      exacts [hu i Δ₀, hu' i Δ₀]
    refine hΔ₀.of_associated (h₀.trans ?_)
    rcases hj with rfl | rfl
    exacts [hu j _, hu' j _]

/-- **The Alexander polynomial of a knot is symmetric.**  Every Alexander polynomial `Δ` of a
knot of the 3-sphere satisfies `Δ(T⁻¹) = T ^ j Δ(T)` for an integer `j`. -/
theorem IsAlexanderPolynomial.exists_invert_eq_of_knot
    (hΔ : IsAlexanderPolynomial ↥K.complement Δ) :
    ∃ j : ℤ, LaurentPolynomial.invert Δ = T j * Δ := by
  obtain ⟨k, n, β, hK, hβ⟩ := exists_isClosure_of_knot K
  have hinv := invert_alexander_of_isClosure hβ
  have hT : ∀ j : ℤ, (T j : ℤ[T;T⁻¹]) * T (-j) = 1 := fun j => by rw [← T_add]; simp
  obtain ⟨j, hj | hj⟩ := exists_eq_alexander_of_isClosure hK hβ hΔ
  · refine ⟨j + j, ?_⟩
    rw [hj, map_mul, invert_T] at hinv
    calc LaurentPolynomial.invert Δ = T j * (T (-j) * LaurentPolynomial.invert Δ) := by
          rw [← mul_assoc, hT, one_mul]
      _ = T (j + j) * Δ := by rw [hinv, ← mul_assoc, ← T_add]
  · refine ⟨j + j, ?_⟩
    rw [hj, map_neg, map_mul, invert_T, neg_inj] at hinv
    calc LaurentPolynomial.invert Δ = T j * (T (-j) * LaurentPolynomial.invert Δ) := by
          rw [← mul_assoc, hT, one_mul]
      _ = T (j + j) * Δ := by rw [hinv, ← mul_assoc, ← T_add]

/-- The Alexander polynomials of a knot of the 3-sphere are symmetric up to a unit. -/
theorem IsAlexanderPolynomial.associated_invert_of_knot
    (hΔ : IsAlexanderPolynomial ↥K.complement Δ) :
    Associated (LaurentPolynomial.invert Δ) Δ := by
  obtain ⟨j, hj⟩ := hΔ.exists_invert_eq_of_knot
  exact ⟨(isUnit_T (-j)).unit, by rw [hj, IsUnit.unit_spec, mul_comm, ← mul_assoc, ← T_add]; simp⟩

/-- **The Conway-normalised Alexander polynomial of a knot.**  A knot of the 3-sphere has
exactly one Alexander polynomial `Δ` with `Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`. -/
theorem existsUnique_isAlexanderPolynomial_and_isConwayNormalized
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ ∧ IsConwayNormalized Δ := by
  obtain ⟨k, n, β, hK, hβ⟩ := exists_isClosure_of_knot K
  have hn : IsConwayNormalized (Burau.alexander β) :=
    ⟨invert_alexander_of_isClosure hβ, eval₂_one_alexander_of_isClosure hβ⟩
  have hA : IsAlexanderPolynomial ↥K.complement (Burau.alexander β) :=
    (isAlexanderPolynomial_iff_of_isClosure hK hβ _).2 ⟨0, Or.inl (by simp)⟩
  exact ⟨_, ⟨hA, hn⟩, fun Δ h => h.2.eq_of_isAlexanderPolynomial hn h.1 hA⟩

/-- **The Conway-normalised Alexander polynomial of a closed braid.**  Let the knot `K` of the
3-sphere be isotopic to the image of a closure of the braid `β`.  Then the Conway-normalised
Alexander polynomial of `K` is the Burau polynomial `Burau.alexander β`. -/
theorem IsConwayNormalized.eq_alexander_of_isClosure (hn : IsConwayNormalized Δ)
    (hΔ : IsAlexanderPolynomial ↥K.complement Δ) (hK : K.IsotopicB k.toSphere)
    (hβ : Braid.IsClosure β k) : Δ = Burau.alexander β :=
  hn.eq_of_isAlexanderPolynomial
    ⟨invert_alexander_of_isClosure hβ, eval₂_one_alexander_of_isClosure hβ⟩ hΔ
    ((isAlexanderPolynomial_iff_of_isClosure hK hβ _).2 ⟨0, Or.inl (by simp)⟩)

end Alexander
