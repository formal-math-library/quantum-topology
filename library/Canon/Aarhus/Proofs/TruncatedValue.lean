import Canon.Aarhus.Proofs.ColourPairing
import Canon.Bridge.Proofs.Jacobi.Trivalent

/-!
# The balanced sum over pairings within colours, in the truncated algebra

The negative-dimensional integral of degree `n` keeps the graphs with `2n` legs of each colour and
joins them in all pairings within the colours. Its values are taken in the algebra of trivalent
graphs modulo those of degree greater than `n`, where, with a circle counting `-2n`, the sums
over all pairings of `2n + 2` legs vanish.

## Main definitions

* `Canon.FiniteType.LeggedGraph.IsBalanced n c`: every colour has exactly `2n` legs.
* `Canon.FiniteType.LeggedGraph.balancedSum φ δ n c`: the sum over pairings within colours for
  balanced colours, and zero for the others.
* `Jacobi.Space.leglessClass R n`: the class in `A(∅)/D_{>n}` of a graph without legs.

## Main results

* `Jacobi.Space.leglessClass_joinAllPairings`: it kills the sums over all pairings of `2n + 2`
  legs when a circle counts `-2n`.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

variable {L L' ι : Type} [Fintype L] [Fintype L']

/-- Every colour is carried by exactly `2n` legs. -/
def IsBalanced (n : ℕ) (c : L → ι) : Prop :=
  ∀ b, Nat.card {l : L // c l = b} = 2 * n

omit [Fintype L] [Fintype L'] in
/-- Balance does not depend on the names of the legs. -/
theorem isBalanced_congr {n : ℕ} {c : L → ι} {c' : L' → ι} (e : L ≃ L')
    (h : ∀ l, c' (e l) = c l) : IsBalanced n c' ↔ IsBalanced n c :=
  forall_congr' fun b => by
    rw [Nat.card_congr (e.subtypeEquiv (q := fun l => c' l = b) fun l => by rw [h])]

variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (φ : LeggedSpace R Empty →ₗ[R] M) (δ : R)

open scoped Classical in
/-- The negative-dimensional integral of a graph: the sum over the pairings within colours when
every colour has `2n` legs, and zero otherwise. -/
def balancedSum (n : ℕ) (c : L → ι) : LeggedSpace R L →ₗ[R] M :=
  if IsBalanced n c then colourSum φ δ c else 0

/-- With balanced colours it is the sum over pairings within colours. -/
theorem balancedSum_of_isBalanced {n : ℕ} {c : L → ι} (h : IsBalanced n c)
    (u : LeggedSpace R L) : balancedSum φ δ n c u = colourSum φ δ c u := by
  rw [balancedSum, if_pos h]

/-- With unbalanced colours it is zero. -/
theorem balancedSum_of_not_isBalanced {n : ℕ} {c : L → ι} (h : ¬ IsBalanced n c)
    (u : LeggedSpace R L) : balancedSum φ δ n c u = 0 := by
  rw [balancedSum, if_neg h, LinearMap.zero_apply]

/-- The balanced sum does not see the names of the legs. -/
theorem balancedSum_mapLegsCls (n : ℕ) {c : L → ι} {c' : L' → ι} (e : L ≃ L')
    (h : ∀ l, c' (e l) = c l) (u : LeggedSpace R L) :
    balancedSum φ δ n c' (mapLegsCls R e u) = balancedSum φ δ n c u := by
  by_cases hb : IsBalanced n c
  · rw [balancedSum_of_isBalanced φ δ hb, balancedSum_of_isBalanced φ δ
      ((isBalanced_congr e h).2 hb), colourSum_mapLegsCls φ δ e h]
  · rw [balancedSum_of_not_isBalanced φ δ hb, balancedSum_of_not_isBalanced φ δ
      (hb ∘ (isBalanced_congr e h).1)]

end Canon.FiniteType.LeggedGraph

namespace Jacobi.Space

open Canon.FiniteType Canon.FiniteType.LeggedGraph

variable (R : Type) [CommRing R]

/-- The class in `A(∅)/D_{>n}` of a graph without legs of the other part of the library. -/
def leglessClass (n : ℕ) : LeggedSpace R Empty →ₗ[R] Truncated R n :=
  (Truncated.mk R n).toLinearMap ∘ₗ (legged R Empty).symm.toLinearMap

/-- On the class of a graph of this library it is its class in the truncated algebra. -/
theorem leglessClass_legged (n : ℕ) (x : Space R Empty) :
    leglessClass R n (legged R Empty x) = Truncated.mk R n x := by
  simp [leglessClass]

variable [Algebra ℚ R] in
/-- With a circle counting `-2n` the sums over all pairings of `2n + 2` legs vanish in
`A(∅)/D_{>n}`. -/
theorem leglessClass_joinAllPairings (n : ℕ) (J : Type) [Fintype J]
    (hJ : Fintype.card J = 2 * n + 2) (v : LeggedSpace R (J ⊕ Empty)) :
    leglessClass R n (joinAllPairings R J Empty (-(2 * n : R)) v) = 0 := by
  set x := (legged R Empty).symm (joinAllPairings R J Empty (-(2 * n : R)) v)
  have h : trivalentEquiv R x ∈ degreeGTIdeal R n := by
    rw [show trivalentEquiv R x = TrivalentSpace.ofLegged (legged R Empty x) from rfl,
      show legged R Empty x = _ from LinearEquiv.apply_symm_apply _ _]
    exact ofLegged_joinAllPairings_mem n hJ v
  apply (truncatedEquiv R n).injective
  change truncatedEquiv R n (Truncated.mk R n x) = truncatedEquiv R n 0
  rw [truncatedEquiv_mk, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.2 h

end Jacobi.Space

end
