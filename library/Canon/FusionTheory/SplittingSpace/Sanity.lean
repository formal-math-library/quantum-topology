import Canon.FusionTheory.SplittingSpace
import Canon.FusionTheory.Basic.Sanity
import Canon.Lemmas.FusionTheory.Pointed

/-!
# Tests for splitting spaces

The dimension of a splitting space is the fusion multiplicity and the basic splittings are an
orthonormal basis of it. Values: the pointed theory of the symmetric group on three letters,
where the order of the two particles matters; the Ising theory, where a vortex does not split
into two vortices; the Fibonacci theory. Properties that hold in every fusion theory: splitting
off the vacuum, pairs of total charge the vacuum, and the equality of the two ways of counting
the states of three particles.
-/

namespace FusionTheory.SplittingSpaceSanity

open Module

section General

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The dimension of the splitting space is the fusion multiplicity, the number of basic
splittings that the fusion theory records. -/
theorem finrank_eq_card (a b c : M) :
    finrank ℂ (T.SplittingSpace a b c) = Fintype.card (T.V a b c) :=
  finrank_euclideanSpace (𝕜 := ℂ) (ι := T.V a b c)

/-- The basic splittings index an orthonormal basis of the splitting space. -/
theorem nonempty_orthonormalBasis (a b c : M) :
    Nonempty (OrthonormalBasis (T.V a b c) ℂ (T.SplittingSpace a b c)) :=
  ⟨EuclideanSpace.basisFun (T.V a b c) ℂ⟩

/-- Splitting off the vacuum on the right: the states of a particle `a` followed by the vacuum
with total charge `b` form a line when `a = b`, and there are none otherwise. -/
theorem finrank_vacuum_right (a b : M) :
    finrank ℂ (T.SplittingSpace a T.one b) = if a = b then 1 else 0 :=
  (finrank_eq_card T a T.one b).trans (BasicTest.card_V_vacuum_right T a b)

/-- Splitting off the vacuum on the left. -/
theorem finrank_vacuum_left (a b : M) :
    finrank ℂ (T.SplittingSpace T.one a b) = if a = b then 1 else 0 :=
  (finrank_eq_card T T.one a b).trans (BasicTest.card_V_vacuum_left T a b)

/-- Two particles have total charge the vacuum only when the second is the antiparticle of the
first, and then in one way. -/
theorem finrank_one (a b : M) :
    finrank ℂ (T.SplittingSpace a b T.one) = if b = T.dual a then 1 else 0 :=
  (finrank_eq_card T a b T.one).trans (BasicTest.card_V_one T a b)

/-- The states of three particles `a`, `b`, `c` of total charge `u` are counted in two ways, by
the charge `e` of the first two or by the charge `f` of the last two:
`∑_e dim V_e^{ab} · dim V_u^{ec} = ∑_f dim V_u^{af} · dim V_f^{bc}`. -/
theorem sum_finrank_mul_finrank (a b c u : M) :
    ∑ e, finrank ℂ (T.SplittingSpace a b e) * finrank ℂ (T.SplittingSpace e c u) =
      ∑ f, finrank ℂ (T.SplittingSpace a f u) * finrank ℂ (T.SplittingSpace b c f) := by
  simp only [finrank_eq_card]
  have h := BasicTest.card_leftTrees_eq_card_rightTrees T a b c u
  rwa [Fintype.card_sigma, Fintype.card_sigma, Finset.sum_congr rfl fun e _ => Fintype.card_prod _ _,
    Finset.sum_congr rfl fun f _ => Fintype.card_prod _ _] at h

end General

/-- Value: in the pointed theory of a finite group the label `c` has a line of splittings into
`a b` when `a * b = c`, and none otherwise. -/
theorem finrank_pointed (G : Type) [Group G] [Fintype G] [DecidableEq G] (a b c : G) :
    finrank ℂ ((pointed G).SplittingSpace a b c) = if a * b = c then 1 else 0 :=
  (finrank_eq_card _ a b c).trans (card_V_pointed a b c)

/-- The order of the two particles matters. In the pointed theory of the symmetric group on
three letters the product `(0 1) * (1 2)` splits into `(0 1)` followed by `(1 2)`, and it does
not split into `(1 2)` followed by `(0 1)`. -/
theorem finrank_pointed_perm :
    finrank ℂ ((pointed (Equiv.Perm (Fin 3))).SplittingSpace (Equiv.swap 0 1) (Equiv.swap 1 2)
        (Equiv.swap 0 1 * Equiv.swap 1 2)) = 1 ∧
      finrank ℂ ((pointed (Equiv.Perm (Fin 3))).SplittingSpace (Equiv.swap 1 2) (Equiv.swap 0 1)
        (Equiv.swap 0 1 * Equiv.swap 1 2)) = 0 := by
  rw [finrank_pointed, finrank_pointed]
  decide

/-- Values in the Ising theory: two vortices `σ` have a line of states of total charge the
vacuum, a line of states of total charge the fermion `ε`, and no state of total charge `σ`. -/
theorem finrank_ising_σ_σ (c : Anyon.Ising) :
    finrank ℂ (ising.SplittingSpace Anyon.Ising.σ Anyon.Ising.σ c) =
      if c = Anyon.Ising.σ then 0 else 1 := by
  rw [finrank_eq_card]
  change Fintype.card (PLift (Anyon.Ising.fusion Anyon.Ising.σ Anyon.Ising.σ c)) = _
  cases c <;> simp [Anyon.Ising.fusion]

/-- A vortex of the Ising theory cannot split into two vortices: the splitting space is zero. -/
theorem subsingleton_ising_σ_σ_σ :
    Subsingleton (ising.SplittingSpace Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ) :=
  finrank_zero_iff.1 ((finrank_ising_σ_σ _).trans (if_pos rfl))

/-- Values in the Fibonacci theory, with `true` for the particle `τ`: the splitting space of
`c` into `a b` is a line when the number of `τ` among `a`, `b`, `c` is not one, and zero when it
is one. So `τ` splits into `τ τ`, and the vacuum does too. -/
theorem finrank_fibonacci (a b c : Bool) :
    finrank ℂ (fibonacci.SplittingSpace a b c) =
      if a.toNat + b.toNat + c.toNat = 1 then 0 else 1 := by
  rw [finrank_eq_card]
  change Fintype.card (PLift (Anyon.fibN a b c)) = _
  cases a <;> cases b <;> cases c <;> simp [Anyon.fibN]

end FusionTheory.SplittingSpaceSanity
