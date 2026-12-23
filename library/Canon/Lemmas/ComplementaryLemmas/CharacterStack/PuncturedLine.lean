/-
The double cover of the punctured line, a torsor without a section.
-/
import Canon.Lemmas.CharacterStack.QuadraticTorsor
import Mathlib.Algebra.Polynomial.Laurent

/-!
# A torsor without a section

Let `k` be a field of characteristic zero, for instance the complex numbers. The square roots of the
coordinate `t` are a torsor under `μ₂` over the punctured line, whose functions are the Laurent
polynomials in `t`. The coordinate has no square root there, so this torsor has no section.

## Main results

* `ComplementaryLemmas.PuncturedLine.torsor`: the torsor of the square roots of `t`.
* `ComplementaryLemmas.PuncturedLine.not_exists_section`: it has no section.
* `ComplementaryLemmas.PuncturedLine.not_isHom_trivial`: it is not the trivial torsor.
-/

open AffineGroup LaurentPolynomial

noncomputable section

namespace ComplementaryLemmas.PuncturedLine

universe u

/-- A torsor with a map from the trivial torsor has a section, the image of the unit section. -/
theorem exists_section_of_isHom_trivial {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing R] [Algebra k R] {P : Torsor k H R}
    {φ : P.carrier →ₐ[k] (Torsor.trivial k H R).carrier}
    (h : Torsor.IsHom (AlgHom.id k R) P (Torsor.trivial k H R) φ) :
    ∃ p : P.carrier →ₐ[k] R, p.comp P.str = AlgHom.id k R := by
  let ε : (Torsor.trivial k H R).carrier →ₐ[k] R := Algebra.TensorProduct.lift (AlgHom.id k R)
    ((Algebra.ofId k R).comp (Bialgebra.counitAlgHom k H)) fun _ _ => .all _ _
  have hε : ∀ r, ε ((Torsor.trivial k H R).str r) = r := fun r =>
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, mul_one]; rfl)
  exact ⟨ε.comp φ, AlgHom.ext fun r => (congrArg ε (h.1 r)).trans (hε r)⟩

variable (k : Type u) [Field k]

/-- The coordinate of the punctured line. -/
def coordinate : k[T;T⁻¹]ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

/-- The coordinate of the punctured line has no square root. -/
theorem mul_self_ne_coordinate (z : k[T;T⁻¹]) : z * z ≠ coordinate k := by
  intro h
  obtain ⟨n, f, hf⟩ := exists_T_pow z
  have h1 : f * f = Polynomial.X ^ (2 * n + 1) := by
    refine Polynomial.toLaurent_injective ?_
    rw [map_mul, hf, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, h]
    change T 1 * (T n * T n) = _
    rw [← T_add, ← T_add]
    congr 1
    push_cast
    ring
  have h2 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_X_pow, ← pow_two, Polynomial.natDegree_pow] at h2
  omega

variable [CharZero k]

/-- The square roots of the coordinate, as a torsor under `μ₂` over the punctured line. -/
def torsor : Torsor k (MonoidAlgebra k (Multiplicative (ZMod 2))) k[T;T⁻¹] :=
  QuadraticTorsor.torsor k (coordinate k)

/-- **The double cover of the punctured line has no section.** -/
theorem not_exists_section :
    ¬ ∃ p : (torsor k).carrier →ₐ[k] k[T;T⁻¹], p.comp (torsor k).str = AlgHom.id k _ :=
  fun h => ((QuadraticTorsor.exists_section_iff k (coordinate k) (AlgHom.id k _)).1 h).elim
    (mul_self_ne_coordinate k)

/-- The double cover of the punctured line is not the trivial torsor: no map of torsors over the
punctured line goes from the trivial torsor to it. -/
theorem not_isHom_trivial (φ : (torsor k).carrier →ₐ[k] (Torsor.trivial k _ k[T;T⁻¹]).carrier) :
    ¬ Torsor.IsHom (AlgHom.id k _) (torsor k) (Torsor.trivial k _ _) φ := fun h =>
  not_exists_section k (exists_section_of_isHom_trivial h)

end ComplementaryLemmas.PuncturedLine
