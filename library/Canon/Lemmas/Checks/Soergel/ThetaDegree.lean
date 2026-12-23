import Canon.Lemmas.Soergel.Yified.CrossingUnknot
import Canon.Lemmas.Soergel.Yified.Structure

/-!
# The degree of the odd variables on y-ified homology

The odd variables `θ` act on the y-ified homology of a link with tridegree `(-2, 1, 0)`, as in
`Soergel.yified_homology_invariant`. A nonzero operator has one tridegree only, and for the unknot
`θ` is not zero. So the negative of this tridegree, `(2, -1, 0)`, which is printed in one place for
the same exterior multiplication, is not a degree of `θ`.

## Main results

* `Checks.YifiedTheta.thetaAct_eq_zero_of_forall_mem`: an odd variable of tridegree `(2, -1, 0)` is
  zero.
* `Checks.YifiedTheta.thetaAct_crossing_ne_zero`: on the unknot it is not zero.
* `Checks.YifiedTheta.not_forall_thetaAct_mem`: it does not have the tridegree `(2, -1, 0)` for
  every link.
-/

open scoped TensorProduct

noncomputable section

namespace Checks.YifiedTheta

open Soergel Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- If an odd variable raises the internal degree by `2` and lowers the Hochschild degree by `1`,
it is zero: it also does the opposite. -/
theorem thetaAct_eq_zero_of_forall_mem {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (T : TwistedAction M σ) (i : Fin n)
    (h : ∀ a j b : ℤ, ∀ z ∈ T.homologyPiece a j b,
      T.thetaAct i z ∈ T.homologyPiece (a + 2) (j - 1) b) : T.thetaAct i = 0 := by
  have hint := T.isInternal_homologyPiece
  have hle : (⨆ d : ℤ × ℤ × ℤ, T.homologyPiece d.1 d.2.1 d.2.2) ≤ LinearMap.ker (T.thetaAct i) := by
    refine iSup_le fun d z hz => ?_
    have h₁ := h _ _ _ z hz
    have h₂ := ((T.homology_relations i i (Quotient.mk _ i) (Quotient.mk _ i)).2.2.2.2.2.2.2
      _ _ _ z hz).2.2
    have hd : Disjoint (T.homologyPiece (d.1 + 2) (d.2.1 - 1) d.2.2)
        (T.homologyPiece (d.1 - 2) (d.2.1 + 1) d.2.2) :=
      hint.submodule_iSupIndep.pairwiseDisjoint
        (i := (d.1 + 2, d.2.1 - 1, d.2.2)) (j := (d.1 - 2, d.2.1 + 1, d.2.2)) fun hc => by
          have := congrArg Prod.fst hc
          simp only at this
          omega
    exact (Submodule.disjoint_def.mp hd) _ h₁ h₂
  rw [hint.submodule_iSup_eq_top, top_le_iff, LinearMap.ker_eq_top] at hle
  exact hle

/-- On the y-ified homology of the unknot the odd variable is not zero. -/
theorem thetaAct_regular_one_ne_zero [Nontrivial k] :
    (TwistedAction.regular k 1).thetaAct 0 ≠ 0 := by
  classical
  intro h
  obtain ⟨e, he⟩ := TwistedAction.exists_yifiedHomologyEquiv_regular (k := k) (n := 1)
  let φ : (Soergel.regular k 1).KoszulCochains Finset.univ :=
    Pi.single ⟨∅, Finset.empty_subset _⟩ (ofPoly 1)
  have h₁ := (he 0 (Quotient.mk _ 0) (e.symm (1 ⊗ₜ[k] φ))).2.2
  rw [h, LinearMap.zero_apply, map_zero, e.apply_symm_apply, scalarEnd_tmul] at h₁
  have h₂ := congrArg (constantPart _ ((Soergel.regular k 1).KoszulCochains Finset.univ)) h₁.symm
  simp only [constantPart_tmul, map_one, one_smul, map_zero] at h₂
  have h₃ := congrFun h₂ ⟨{0}, Finset.subset_univ _⟩
  rw [exteriorMul_apply, if_pos (Finset.mem_singleton_self _),
    show koszulSign ({0} : Finset (Fin 1)) 0 = 1 by decide, one_smul,
    show (⟨({0} : Finset (Fin 1)).erase 0, _⟩ : {I : Finset (Fin 1) // I ⊆ Finset.univ}) =
      ⟨∅, Finset.empty_subset _⟩ from Subtype.ext (by decide)] at h₃
  exact zero_ne_one (α := MvPolynomial (Fin 1) k) (h₃.symm.trans (Pi.single_eq_same _ _))

/-- On the y-ified homology of one crossing of two strands, whose closure is the unknot, the odd
variables are not zero. -/
theorem thetaAct_crossing_ne_zero [Nontrivial k] (b : Bool) (i : Fin 2) :
    (rouquierAction k 2 [(0, b)]).thetaAct i ≠ 0 := by
  intro h
  obtain ⟨e, -, -, -, hθ⟩ := exists_crossingEquiv_unknot (k := k) b
  refine thetaAct_regular_one_ne_zero (k := k) (LinearMap.ext fun z => ?_)
  have h₁ := LinearMap.congr_fun (hθ i) (e.symm z)
  rw [h, LinearMap.comp_zero, LinearMap.zero_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e.apply_symm_apply] at h₁
  exact h₁.symm

/-- The odd variables do not have the tridegree `(2, -1, 0)`: over the integers this fails for the
unknot, the closure of one crossing of two strands. Their tridegree is `(-2, 1, 0)`. -/
theorem not_forall_thetaAct_mem :
    ¬ ∀ (n : ℕ) (β : List (Fin (n - 1) × Bool)) (i : Fin n) (a j b : ℤ),
      ∀ z ∈ (rouquierAction ℤ n β).homologyPiece a j b,
        (rouquierAction ℤ n β).thetaAct i z ∈
          (rouquierAction ℤ n β).homologyPiece (a + 2) (j - 1) b := fun h =>
  thetaAct_crossing_ne_zero (k := ℤ) true 0
    (thetaAct_eq_zero_of_forall_mem _ _ (h 2 [(0, true)] 0))

end Checks.YifiedTheta
