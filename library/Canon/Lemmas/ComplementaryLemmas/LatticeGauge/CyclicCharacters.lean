/-
The characters of a finite cyclic group on its R-matrix.
-/
import Canon.Lemmas.HandleCalculus.Triplets.CyclicRMatrix
import Canon.Lemmas.Hopf.GaugeData.CharData

/-!
# The characters of a finite cyclic group

For a primitive character `ψ` of `ℤ/N` the characters `[a] ↦ ψ(p a)` of the group algebra, for `p`
in `ℤ/N`, take the values `ψ(-p q)` on the R-matrix `N⁻¹ ∑ ψ(a b) [a] ⊗ [b]`. They are local data of
a lattice gauge theory.

## Main results

* `ComplementaryLemmas.LatticeGauge.cyclicChar_add`: the characters multiply as the labels add.
* `ComplementaryLemmas.LatticeGauge.charPair_cyclicChar`: their values on the R-matrix.
* `ComplementaryLemmas.LatticeGauge.cyclicData`: the local data.
-/

open TensorProduct Coalgebra Hopf Hopf.LatticeAlgebra HandleCalculus

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

variable {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ)

/-- The character `[a] ↦ ψ(p a)` of the group algebra of `ℤ/N`. -/
def cyclicChar (p : ZMod N) : MonoidAlgebra ℂ (Multiplicative (ZMod N)) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative (ZMod N)) (ψ.mulShift p).toMonoidHom

omit [NeZero N] in
theorem cyclicChar_cyclicElt (p a : ZMod N) : cyclicChar ψ p (cyclicElt ℂ a) = ψ (p * a) := by
  rw [cyclicChar, cyclicElt, MonoidAlgebra.lift_single, one_smul]
  rfl

omit [NeZero N] in
/-- The characters multiply as the labels add. -/
theorem cyclicChar_add (p q : ZMod N) :
    cyclicChar ψ (p + q) = charMul (cyclicChar ψ p) (cyclicChar ψ q) := by
  refine MonoidAlgebra.algHom_ext (fun g : Multiplicative (ZMod N) => ?_) (Subsingleton.elim _ _)
  have hg : IsGroupLikeElem ℂ (cyclicElt ℂ g.toAdd) := MonoidAlgebra.isGroupLikeElem_single_one _
  change cyclicChar ψ (p + q) (cyclicElt ℂ g.toAdd) = charMul _ _ (cyclicElt ℂ g.toAdd)
  rw [charMul_of_isGroupLikeElem _ _ hg, cyclicChar_cyclicElt, cyclicChar_cyclicElt,
    cyclicChar_cyclicElt, add_mul, AddChar.map_add_eq_mul]

variable {ψ} (hψ : ψ.IsPrimitive)

include hψ

/-- The value of two characters on the R-matrix. -/
theorem charPair_cyclicChar (p q : ZMod N) :
    charPair (cyclicChar ψ p) (cyclicChar ψ q) (cyclicRMatrix ψ) = ψ (-(p * q)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [cyclicRMatrix, map_smul, map_sum]
  simp only [map_sum, map_smul, charPair_tmul, cyclicChar_cyclicElt, smul_eq_mul]
  calc (N : ℂ)⁻¹ * ∑ a, ∑ b, ψ (a * b) * (ψ (p * a) * ψ (q * b))
      = (N : ℂ)⁻¹ * ∑ b, ψ (q * b) * ∑ a, ψ (a * (b + p)) := by
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        exact congrArg ψ (by ring)
    _ = ψ (-(p * q)) := by
        simp only [sum_addChar_mul hψ, add_eq_zero_iff_eq_neg, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [mul_neg, mul_comm q p, mul_comm _ (N : ℂ), inv_mul_cancel_left₀ hN]

theorem norm_charPair_cyclicChar (p q : ZMod N) :
    ‖charPair (cyclicChar ψ p) (cyclicChar ψ q) (cyclicRMatrix ψ)‖ = 1 := by
  rw [charPair_cyclicChar hψ, AddChar.norm_apply]

/-- The local data of a lattice gauge theory with the group algebra of `ℤ/N` and its R-matrix at
every vertex and the characters of `ℤ/N` as labels. -/
abbrev cyclicData (S : Type*) :
    GaugeData (fun _ : S => MonoidAlgebra ℂ (Multiplicative (ZMod N))) (fun _ : ZMod N => Unit) :=
  charData S ⟨cyclicRMatrix ψ,
    isUniversalRMatrix_cyclicRMatrix hψ (Nat.cast_ne_zero.2 (NeZero.ne N))⟩ (cyclicChar ψ)
    (cyclicChar_add ψ) (norm_charPair_cyclicChar hψ)

end ComplementaryLemmas.LatticeGauge
