import Canon.FoamCategories.Webster.Proofs.MinusculeGlobal
import Canon.Lemmas.FloerLinks.Webster.Assembly
import Canon.Lemmas.FloerLinks.Webster.BelowBoundedSlices

/-!
# The homology of links with minuscule colours is bounded

The rows of minuscule colours, the empty one included, have blocks of finite global dimension,
so the homology of a link with minuscule colours lives in finitely many bidegrees.

## Main statements

* `FloerLinks.Webster.hasMinusculeBound_of_hasStratumSplittings`
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- Over the empty sequence of red strands every block is the field or zero. -/
theorem hasFiniteGlobalDimension_tensorProductAlgebra_zero (lam : Fin 0 → I → ℕ)
    (ν : Multiset I) : HasFiniteGlobalDimension (TensorProductAlgebra Q lam ν) := by
  classical
  have : IsSemisimpleRing (TensorProductAlgebra Q lam ν) := by
    by_cases hν : ν = 0
    · subst hν
      exact (RingEquiv.ofBijective (algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I)))
        (TensorProductAlgebra.algebraMap_zero_bijective Q lam)).isSemisimpleRing
    · have : Subsingleton (TensorProductAlgebra Q lam ν) := subsingleton_of_zero_eq_one
        ((TensorProductAlgebra.sum_idem Q lam).symm.trans (Finset.sum_eq_zero fun s _ =>
          TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam
            (s := s) ⟨⟨0, Multiset.card_pos.2 hν⟩, fun m => m.elim0⟩)).symm
      infer_instance
  exact hasFiniteGlobalDimension_of_isSemisimpleRing _

variable [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D] {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

omit [NeZero D] in
/-- The rows of minuscule colours have blocks of finite global dimension. -/
theorem hasFiniteGlobalDimension_labels (hw : C.IsLongestWord w) (hsplit : HasStratumSplittings Q)
    {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (hr : ∀ a, col.IsMinuscule (r a).1) (ν : Multiset I) :
    HasFiniteGlobalDimension (TensorProductAlgebra Q (labels C w r) ν) := by
  cases n with
  | zero => exact hasFiniteGlobalDimension_tensorProductAlgebra_zero _ ν
  | succ n =>
    exact hasFiniteGlobalDimension_tensorProductAlgebra
      (Fact.out (p := IsParameterPolynomials C Q)) hsplit n _
      (isMinusculeWeight_labels col hw r hr) ν

/-- **With minuscule colours the homology of a link lives in finitely many bidegrees**, for a
longest word, from the splittings of the strata. -/
theorem hasMinusculeBound_of_hasStratumSplittings (hw : C.IsLongestWord w)
    (hsplit : HasStratumSplittings Q) : HasMinusculeBound k Q D col := fun L _ hΦ hL =>
  finite_linkHomology_bidegrees
    (fun r hr ν => hasFiniteGlobalDimension_labels (col := col) hw hsplit r hr ν) L hΦ hL

end FloerLinks.Webster

end
