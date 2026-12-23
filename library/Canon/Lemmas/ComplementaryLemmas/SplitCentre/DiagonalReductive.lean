/-
Groups of diagonal matrices are reductive.
-/
import Canon.Lemmas.AlgebraicSet.MatrixGroup
import Canon.Lemmas.LinearAlgebraicGroup.Basic

/-!
# Groups of diagonal matrices are reductive

* `isClosed_setOf_aeval_eq_zero`: the invertible complex matrices that satisfy given polynomial
  equations with rational coefficients form a closed set in the Zariski topology.
* `isReductive_of_isDiag`: a group of diagonal matrices given by such equations is reductive.
-/

open LinearAlgebraicGroup
open scoped Topology

namespace ComplementaryLemmas.SplitCentre

variable {n : Type*} [Fintype n] [DecidableEq n] (S : Set (MvPolynomial (n × n) ℚ))

theorem isClosed_setOf_aeval_eq_zero : IsClosed[zariskiTopology n ℂ]
    {g : GL n ℂ | ∀ f ∈ S, MvPolynomial.aeval (fun ij : n × n => g.val ij.1 ij.2) f = 0} := by
  let φ (f : MvPolynomial (n × n) ℚ) (g : GL n ℂ) : ℂ :=
    MvPolynomial.aeval (fun ij : n × n => g.val ij.1 ij.2) f
  have h (f : MvPolynomial (n × n) ℚ) : φ f ∈ regularFunctions n ℂ := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      convert const_mem_regularFunctions (n := n) ℂ (a : ℂ) using 2
      simp [φ]
    | add p q hp hq =>
      convert add_mem hp hq using 1
      ext g
      simp [φ]
    | mul_X p i hp =>
      convert mul_mem hp (entry_mem_regularFunctions ℂ i.1 i.2) using 1
      ext g
      simp [φ]
  convert isClosed_zariskiTopology_setOf ℂ (φ '' S) (Set.image_subset_iff.2 fun f _ => h f) using 1
  simp [φ]

theorem isReductive_of_isDiag {G : Subgroup (GL n ℂ)} (hG : ∀ g, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.aeval (fun ij : n × n => g.val ij.1 ij.2) f = 0)
    (h : ∀ g ∈ G, g.val.IsDiag) : IsReductive G := by
  refine ⟨?_, fun H hH _ _ _ hu => (Subgroup.eq_bot_iff_forall H).2 fun u hu' =>
    AlgebraicSet.eq_one_of_diagonal_of_isNilpotent u (fun i j hij => h u (hH hu') hij) (hu u hu')⟩
  rw [show (G : Set (GL n ℂ)) = _ from Set.ext hG]
  exact isClosed_setOf_aeval_eq_zero S

end ComplementaryLemmas.SplitCentre
