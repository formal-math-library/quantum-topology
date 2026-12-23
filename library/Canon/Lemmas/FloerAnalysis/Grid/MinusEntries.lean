/-
The entries of the minus and hat differentials against the gradings.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws

/-!
# The differentials against the gradings, with one pair of basepoints

A Maslov grading determines the power of `U` with which a generator occurs in the differential
`∂⁻` of another.  So `∂⁻` lowers the grading by one and becomes the hat differential at `U = 0`,
with no finiteness of the discs.  Likewise an Alexander grading picks out the entries of the hat
differential whose discs avoid the second basepoint: those between generators of one level.

## Main results

* `FloerAnalysis.Grid.minusDifferential_single_mem`: `∂⁻` lowers the Maslov grading by one.
* `FloerAnalysis.Grid.constantPart_minusDifferential_eq`: at `U = 0` it is the hat differential.
* `FloerAnalysis.Grid.hatFloerDifferential_wz_apply`: the entries that avoid both basepoints.
* `FloerAnalysis.Grid.exists_int_sub_eq`: the levels along a non-zero entry differ by an integer.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]

section Maslov

variable {M : ↥(torus a ∩ torus b) → ℤ}
  (hM : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
    (nw : Fin 1 → ℤ),
    HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
    (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b ((fun _ : Fin 1 => w) i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)

include hM

omit [Finite ↥(torus a ∩ torus b)] in
/-- A non-zero count with the power `k` fixes that power by the gradings. -/
theorem maslov_of_diskCount_ne_zero {x y : ↥(torus a ∩ torus b)} {k : Fin 1 →₀ ℕ}
    (h : (diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
        ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk a b ((fun _ : Fin 1 => w) i) φ n ↔ n = k i) ≠ 0) :
    M y - 2 * (k 0 : ℤ) = M x - 1 := by
  obtain ⟨φ, h1, ⟨-, hk⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h
  have h2 := hM x y φ 1 (fun i => (k i : ℤ)) h1 fun i => (hk i _).2 rfl
  simp only [maslovDifference, Fin.sum_univ_one] at h2
  linarith

/-- The coefficient of `U^m y` in `∂⁻ x` is the count with the power `m`. -/
theorem coeff_minusDifferential (x y : ↥(torus a ∩ torus b)) (m : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff m (minusDifferential a b (fun _ : Fin 1 => w) J (Finsupp.single x 1) y) =
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
          ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk a b ((fun _ : Fin 1 => w) i) φ n ↔ n = m i := by
  classical
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  refine (congrArg (MvPolynomial.coeff m) (MinusDifferential.single_apply
    (q := SymmetricProductSpace.mk) (w := fun _ : Fin 1 => w) x y)).trans ?_
  set c : (Fin 1 →₀ ℕ) → ZMod 2 := fun k =>
    diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
        ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk a b ((fun _ : Fin 1 => w) i) φ n ↔ n = k i
  have hsub : {k | c k ≠ 0}.Subsingleton := fun k hk k' hk' => Finsupp.ext fun i => by
    rw [Subsingleton.elim i 0]
    have h1 := maslov_of_diskCount_ne_zero hM hk
    have h2 := maslov_of_diskCount_ne_zero hM hk'
    omega
  have hfin : (Function.support fun k => MvPolynomial.monomial k (c k)).Finite :=
    hsub.finite.subset fun k hk h0 => hk (by simp [h0])
  change MvPolynomial.coeff m (∑ᶠ k, MvPolynomial.monomial k (c k)) = c m
  rw [← MvPolynomial.coeffAddMonoidHom_apply, AddMonoidHom.map_finsum _ hfin,
    finsum_eq_single _ m fun k hk => by simp [MvPolynomial.coeff_monomial, hk]]
  simp [MvPolynomial.coeff_monomial]

/-- **The minus differential lowers the Maslov grading by one.** -/
theorem minusDifferential_single_mem (x : ↥(torus a ∩ torus b)) :
    minusDifferential a b (fun _ : Fin 1 => w) J (Finsupp.single x 1) ∈ maslovPiece M (M x - 1) := by
  refine MinusLaws.mem_maslovPiece_iff.2 fun y m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_minusDifferential hM] at hm
  simpa using maslov_of_diskCount_ne_zero hM hm

/-- **At `U = 0` the minus differential is the hat differential.** -/
theorem constantPart_minusDifferential_eq :
    constantPart (minusDifferential a b (fun _ : Fin 1 => w) J) =
      hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => w)
        J := by
  refine constantPart_minusDifferential a b _ J fun x y => Set.Subsingleton.finite
    fun k hk k' hk' => Finsupp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  have h1 := maslov_of_diskCount_ne_zero hM hk
  have h2 := maslov_of_diskCount_ne_zero hM hk'
  omega

end Maslov

section Alexander

variable {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}
  (hA : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (j : Fin 1)
    (nw nz : Fin 1 → ℤ),
    (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk a b ((fun _ : Fin 1 => w) i) φ (nw i)) →
    (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk a b ((fun _ : Fin 1 => z) i) φ (nz i)) →
      A x j - A y j = alexanderDifference id nw nz j)
  (hz : z ∈ offCurves a b)

include hA hz

omit [Finite ↥(torus a ∩ torus b)] in
/-- Along a class that avoids `w` the level drops by the multiplicity at `z`. -/
theorem exists_multiplicity_eq_sub {x y : ↥(torus a ∩ torus b)}
    {φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y}
    (hφ : HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0) :
    ∃ n : ℤ, A x 0 - A y 0 = n ∧
      ∀ n', HasClassMultiplicity SymmetricProductSpace.mk a b z φ n' ↔ n' = n := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine ⟨f z, ?_, hf z hz⟩
  have h := hA x y φ 0 (fun _ => 0) (fun _ => f z) (fun _ _ => hφ)
    fun _ _ => (hf z hz _).2 rfl
  simpa [alexanderDifference, Finset.filter_true_of_mem] using h

/-- **The entries avoiding both basepoints** are those between generators of one level. -/
theorem hatFloerDifferential_wz_apply (x y : ↥(torus a ∩ torus b)) :
    hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J
        (Finsupp.single x 1) y =
      if A x 0 = A y 0 then
        hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => w)
          J (Finsupp.single x 1) y
      else 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  have hww := HatDifferential.single_apply (q := SymmetricProductSpace.mk) (J := J)
    (w := fun _ : Fin 1 => w) x y
  refine (BrokenCount.linearCombination_single_apply _ x y).trans (Eq.trans ?_
    (congrArg (fun c : ZMod 2 => if A x 0 = A y 0 then c else 0) hww.symm))
  dsimp only
  split_ifs with h
  · refine HatDifferential.diskCount_congr fun φ _ => and_congr_right fun _ => forall_congr' fun i =>
      and_iff_left_of_imp fun hw n => ?_
    obtain ⟨n₀, hn₀, hiff⟩ := exists_multiplicity_eq_sub hA hz ((hw 0).2 rfl)
    rw [h, sub_self] at hn₀
    rw [hiff, show n₀ = 0 by exact_mod_cast hn₀.symm]
  · by_contra h0
    obtain ⟨φ, -, ⟨-, hp⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h0
    obtain ⟨n₀, hn₀, hiff⟩ := exists_multiplicity_eq_sub hA hz ((hp 0).1 0 |>.2 rfl)
    rw [show n₀ = 0 from ((hiff 0).1 (((hp 0).2 0).2 rfl)).symm, Int.cast_zero, sub_eq_zero] at hn₀
    exact h hn₀

/-- The levels along a non-zero entry of the hat differential differ by an integer. -/
theorem exists_int_sub_eq {x y : ↥(torus a ∩ torus b)}
    (h : hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w)
      (fun _ : Fin 1 => w) J (Finsupp.single x 1) y ≠ 0) :
    ∃ n : ℤ, A x 0 - A y 0 = n := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  rw [HatDifferential.single_apply (q := SymmetricProductSpace.mk) (w := fun _ : Fin 1 => w) x y]
    at h
  obtain ⟨φ, -, ⟨-, hp⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h
  obtain ⟨n, hn, -⟩ := exists_multiplicity_eq_sub hA hz ((hp 0 0).2 rfl)
  exact ⟨n, hn⟩

end Alexander

end FloerAnalysis.Grid
