import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Export.Invariant.ClosureCode
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.KnotPolynomial.ColouredTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Kirby

/-!
# Even colours on a closed braid word

For an ascending word that moves every position, the quantum traces in even weights, evaluated at
the inverse of `s` and weighted by the brackets of the unknot, sum to the multi-bracket at `s` of
the closed braid with the even Kirby colour on every component.
-/

noncomputable section

open LaurentPolynomial

namespace Export

open Canon.RankOneBridge (axisComponent)

/-- Inverting the variable and evaluating is evaluating at the inverse. -/
theorem eval₂_invert {R : Type*} [CommRing R] (s : Rˣ) (p : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom R) s (invert p) = eval₂ (Int.castRingHom R) s⁻¹ p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T m a => simp

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The cycles of the permutation of a word are those of its braid in the older part of the library. -/
theorem sameCycle_toPerm_ofWord_iff (p q : Fin n) :
    (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w)).SameCycle p q ↔
      (Braid.strandPerm w).SameCycle p q := by
  rw [← Braid.track_perm_eq_strandPerm w]
  exact Equiv.Perm.sameCycle_inv.symm

/-- The braid of a word in the older part of the library has the permutation of its braid. -/
theorem toPerm_ofWord_eq_toPerm_mk :
    Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) =
      Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  induction w with
  | nil => exact (map_one _).trans (map_one (Braid.BraidGroup.toPerm n)).symm
  | cons a w ih =>
    have h : (FreeGroup.mk (a :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [a] * FreeGroup.mk w := by rw [FreeGroup.mul_mk]; rfl
    rw [Canon.BraidGroup.ofWord_cons, map_mul, ih, h, map_mul, map_mul]
    refine congrArg (· * _) ?_
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [cond_false, map_inv]
      rfl
    · rfl

/-- In even weights the quantum trace of the word, read at `A = T⁻¹`, is the coloured bracket of
its closure diagram. -/
theorem invert_quantumTraceB_eq_coloredBracket (hn : 0 < n)
    (hw : ∀ p, Canon.BraidWord.IsTouched w p) (hasc : Canon.BraidWord.IsAscending w)
    (g : (Canon.BraidWord.closureDiagram w).Component → ℕ) :
    invert (ColoredJones.quantumTraceB w fun p => 2 * g (axisComponent hw p) + 1) =
      (Canon.BraidWord.closureDiagram w).coloredBracket fun x => 2 * (g x : ℤ) := by
  have hax : ColoredJones.colourAfter w (axisComponent hw) = axisComponent hw := by
    refine (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w)).surjective.injective_comp_right ?_
    refine (ColoredJones.colourAfter_comp_toPerm w _).trans (funext fun p => ?_)
    exact ((Canon.RankOneBridge.axisComponent_eq_iff hw).2
      (Equiv.Perm.SameCycle.refl _ _).apply_left).symm
  have h : invert (ColoredJones.quantumTraceB w fun p => 2 * g (axisComponent hw p) + 1) =
      (Canon.BraidWord.closureDiagram w).framedColoredJones fun x => 2 * g x + 1 := by
    rw [Canon.BraidWord.framedColoredJones_eq_braidValue hw hn hasc]
    apply Canon.QHolonomicity.intLaurentToRatFunc_injective
    rw [← ColoredJones.toA_apply, ColoredJones.intLaurentToRatFunc_braidValue _ _ _ hax]
    rfl
  rw [h, Canon.LinkDiagram.framedColoredJones, Finset.prod_eq_one fun x _ => ?_, map_one, one_mul]
  · exact congrArg _ (funext fun x => by push_cast; ring)
  · rw [show (((2 * g x + 1 : ℕ) : ℤ) - 1) = 2 * (g x : ℤ) by push_cast; ring,
      Int.negOnePow_even _ ((even_two_mul _).mul_right _), Units.val_one]

/-- The quantum traces in even weights, weighted by the brackets of the unknot, sum to the
multi-bracket of the closure diagram with the even Kirby colour on every component. -/
theorem sum_unknot_mul_quantumTraceB {R : Type*} [CommRing R] (hn : 0 < n)
    (hw : ∀ p, Canon.BraidWord.IsTouched w p) (hasc : Canon.BraidWord.IsAscending w)
    {J : Type*} [Fintype J] [DecidableEq J] {component : Fin n → J}
    (hsurj : Function.Surjective component)
    (hiff : ∀ p q, component p = component q ↔
      (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w)).SameCycle p q)
    (s : Rˣ) (N : ℕ) :
    ∑ b : J → Fin N,
        (∏ j, (Polynomial.Chebyshev.S R (2 * ((b j : ℕ) : ℤ))).eval
          (-((s ^ 2 : Rˣ) : R) - ((s ^ 2)⁻¹ : Rˣ))) *
          eval₂ (Int.castRingHom R) s⁻¹
            (ColoredJones.quantumTraceB w fun p => 2 * (b (component p) : ℕ) + 1) =
      LinkPoly.multiBracketAt s (Braid.closureDiagram w) fun _ =>
        ∑ i : Fin N, Polynomial.C ((Polynomial.Chebyshev.S R (2 * ((i : ℕ) : ℤ))).eval
          (-((s ^ 2 : Rˣ) : R) - ((s ^ 2)⁻¹ : Rˣ))) *
            Polynomial.Chebyshev.S R (2 * ((i : ℕ) : ℤ)) := by
  classical
  obtain ⟨e, he⟩ :=
    Canon.RankOneBridge.exists_componentEquiv (w := w) hn (hw := hw) hsurj hiff
  have hagree := LinkPoly.cableBracketsAgree_toLinkDiagram (Braid.closureDiagram w)
    (Braid.closureOrientation w)
  obtain ⟨k, hk⟩ : ∃ k : (Braid.closureDiagram w).Component ≃
      (Canon.BraidWord.closureDiagram w).Component,
      LinkPoly.CableBracketsAgree (Braid.closureDiagram w) (Canon.BraidWord.closureDiagram w) k :=
    toLinkDiagram_closureDiagram w ▸ ⟨_, hagree⟩
  rw [LinkPoly.multiBracketAt_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv (Equiv.arrowCongr (k.trans e).symm (Equiv.refl (Fin N))) _ _ fun b => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (Fintype.prod_equiv (k.trans e) _ _ fun x => ?_).symm
    simp
  · rw [← eval₂_invert, show (fun p => 2 * (b (component p) : ℕ) + 1) =
        fun p => 2 * (fun x => (b (e x) : ℕ)) (axisComponent hw p) + 1 from
        funext fun p => by simp only [he],
      invert_quantumTraceB_eq_coloredBracket w hn hw hasc fun x => (b (e x) : ℕ)]
    refine (hk.multiBracketAt_chebyshev s fun x => 2 * ((b (e x) : ℕ) : ℤ)).symm.trans
      (congrArg (LinkPoly.multiBracketAt s _) (funext fun i => ?_))
    simp

end Export

end
