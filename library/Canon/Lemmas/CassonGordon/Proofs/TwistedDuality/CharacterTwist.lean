/-
The twist of a space by the monomials of a character, and its cap product.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.MapChain
import Canon.Lemmas.CassonGordon.Twisted.CoverChains

/-!
# The twist of a character

A cocycle with values in `ℤ/m × ℤ` twists a space by the inverse monomials of its values.  The
twisted coboundary is that of the inverse of this twist and, up to the involution of the Laurent
polynomials, that of the twist itself, and the twisted intersection number of two cochains is the
value of the second on the cap product of the first.

## Main definitions

* `Knot.CassonGordon.characterTwist`: the twist.

## Main results

* `Knot.CassonGordon.inv_coboundary_characterTwist`, `Knot.CassonGordon.coboundary_characterTwist`:
  the coboundaries.
* `Knot.CassonGordon.linearCombination_cap_characterTwist`: the intersection number.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix

variable {X : Type} [TopologicalSpace X] {m n k : ℕ} {a : singularCochain X (ZMod m × ℤ) 1}

/-- Reindexing a simplex given by a map is composing the map with an affine simplex. -/
theorem reindex_ofMap (τ : Canon.SingularSimplex X n) (f : Fin (k + 1) → Fin (n + 1)) :
    reindex f (ofMap τ) = ofMap (τ.comp (Canon.affineSimplex (Canon.simplexVertex ∘ f))) := by
  rw [reindex, toMap_ofMap]
  exact congrArg ofMap (ContinuousMap.ext fun t => congrArg τ (Canon.map_eq_affineSimplex f t))

/-- The twist of a space by the inverse monomials of the values of a cocycle. -/
def characterTwist (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) :
    Canon.EdgeTwist X ℂ[T;T⁻¹] where
  val σ := ⟨monomial (-a (ofMap σ)), monomial (a (ofMap σ)), monomial_neg_mul _, by
    rw [mul_comm, monomial_neg_mul]⟩
  val_face_one σ := Units.ext <| by
    have h := cocycle_edge ha (ofMap σ) 0 1 2
    have e0 : ![1, 2] = (0 : Fin 3).succAbove := by funext k; fin_cases k <;> rfl
    have e1 : ![0, 2] = (1 : Fin 3).succAbove := by funext k; fin_cases k <;> rfl
    have e2 : ![0, 1] = (2 : Fin 3).succAbove := by funext k; fin_cases k <;> rfl
    rw [e0, e1, e2, ← δ_eq_reindex, ← δ_eq_reindex, ← δ_eq_reindex, δ_ofMap, δ_ofMap, δ_ofMap,
      eq_sub_iff_add_eq] at h
    change monomial (-a (ofMap (σ.face 1))) =
      monomial (-a (ofMap (σ.face 2))) * monomial (-a (ofMap (σ.face 0)))
    rw [← monomial_add, ← neg_add, add_comm (a _)]
    exact congrArg (fun x => monomial (-x)) h.symm

variable (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)

/-- The unit of the twist at a vertex of a simplex. -/
theorem val_height_characterTwist (σ : Canon.SingularSimplex X n) (j : Fin (n + 1)) :
    ((characterTwist ha).height σ (Canon.simplexVertex j) : ℂ[T;T⁻¹]) =
      monomial (-a (reindex ![0, j] (ofMap σ))) := by
  have e : ![Canon.simplexVertex 0, Canon.simplexVertex j] =
      (Canon.simplexVertex : Fin (n + 1) → _) ∘ ![0, j] := by
    funext i; fin_cases i <;> rfl
  rw [reindex_ofMap, ← e]
  rfl

/-- The inverse of the unit of the twist at a vertex of a simplex. -/
theorem val_inv_height_characterTwist (σ : Canon.SingularSimplex X n) (j : Fin (n + 1)) :
    ((characterTwist ha).inv.height σ (Canon.simplexVertex j) : ℂ[T;T⁻¹]) =
      monomial (a (reindex ![0, j] (ofMap σ))) := by
  have e : ![Canon.simplexVertex 0, Canon.simplexVertex j] =
      (Canon.simplexVertex : Fin (n + 1) → _) ∘ ![0, j] := by
    funext i; fin_cases i <;> rfl
  rw [reindex_ofMap, ← e]
  rfl

/-- The coboundary of a twist on a simplex whose heights are known. -/
private theorem coboundary_eq (θ : Canon.EdgeTwist X ℂ[T;T⁻¹]) (φ : singularCochain X ℂ[T;T⁻¹] k)
    (σ : Canon.SingularSimplex X (k + 1)) :
    θ.coboundary k (fun τ => φ (ofMap τ)) σ =
      θ.height σ (Canon.simplexVertex 1) * φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 (ofMap σ)) +
        ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) •
          φ ((TopCat.toSSet.obj (TopCat.of X)).δ i.succ (ofMap σ)) := by
  rw [Canon.EdgeTwist.coboundary_apply, Fin.sum_univ_succ]
  simp only [δ_ofMap, Fin.val_zero, pow_zero, one_mul, Fin.succ_succAbove_zero,
    Canon.EdgeTwist.height_zero, Units.val_one, mul_one, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rfl

/-- The vertices of the edge from the vertex `0` to the vertex `1`. -/
private theorem frontFace_one :
    ((frontFace 1 (k + 1)).toOrderHom : Fin 2 → Fin (k + 2)) = ![0, 1] := by
  funext i
  fin_cases i
  · exact Fin.ext (Nat.zero_min _)
  · exact Fin.ext (Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le k)))

/-- The twisted coboundary is that of the inverse twist. -/
theorem inv_coboundary_characterTwist (φ : singularCochain X ℂ[T;T⁻¹] k)
    (σ : Canon.SingularSimplex X (k + 1)) :
    (characterTwist ha).inv.coboundary k (fun τ => φ (ofMap τ)) σ =
      twistedCoboundary a φ (ofMap σ) := by
  rw [coboundary_eq, val_inv_height_characterTwist, twistedCoboundary, map_eq_reindex,
    frontFace_one]

/-- The conjugate of the twisted coboundary is the coboundary of the conjugate for the twist. -/
theorem coboundary_characterTwist (φ : singularCochain X ℂ[T;T⁻¹] k)
    (σ : Canon.SingularSimplex X (k + 1)) :
    (characterTwist ha).coboundary k (fun τ => conjugate (φ (ofMap τ))) σ =
      conjugate (twistedCoboundary a φ (ofMap σ)) := by
  rw [coboundary_eq (φ := fun τ => conjugate (φ τ)), val_height_characterTwist, twistedCoboundary,
    map_eq_reindex, frontFace_one, ← conjugate_monomial]
  simp only [← conjugateHom_apply, map_add, map_mul, map_sum, map_zsmul]

/-- The twisted intersection number is the value on a cap product. -/
theorem linearCombination_cap_characterTwist (z : singularChain X 4)
    (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    Finsupp.linearCombination ℂ[T;T⁻¹] (fun σ => conjugate (ψ (ofMap σ)))
        ((characterTwist ha).cap (show 2 + 2 = 4 from rfl) (fun σ => φ (ofMap σ))
          (Canon.scalarChain ℂ[T;T⁻¹] 4 (otherChainEquiv X 4 z))) =
      twistedPairing a z φ ψ := by
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedPairing]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, hf, hg]
    exact (map_add _ _ _).symm
  | single s j =>
    obtain ⟨τ, rfl⟩ : ∃ τ, ofMap τ = s := ⟨_, ofMap_toMap s⟩
    rw [twistedPairing_single, otherChainEquiv_single_ofMap, map_zsmul, Canon.scalarChain_toChain,
      map_zsmul, Canon.EdgeTwist.cap_single, map_zsmul, map_smul,
      Canon.EdgeTwist.realize_single, one_smul, map_smul, Finsupp.linearCombination_single,
      one_smul, Function.comp_apply, ← reindex_ofMap, ← reindex_ofMap]
    have ef : Canon.frontIndex (show 2 ≤ 4 by omega) = ![0, 1, 2] := by
      funext i; fin_cases i <;> rfl
    have eb : Canon.backIndex (show 2 + 2 = 4 from rfl) = ![2, 3, 4] := by
      funext i; fin_cases i <;> rfl
    rw [ef, eb, Matrix.cons_val_zero, val_height_characterTwist, conjugate_mul, conjugate_monomial]
    simp only [smul_eq_mul]

end Knot.CassonGordon
