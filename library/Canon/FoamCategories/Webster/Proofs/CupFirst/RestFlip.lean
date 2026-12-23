import Canon.FoamCategories.Webster.Proofs.CupFirst.PositionFlip
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestAction

/-!
# The rest beside the box and the reflection

Turning diagrams upside down commutes with standing beside the box of a cup at the first place.

## Main statements

* `FloerLinks.Webster.CupFirst.flip_restReadHom`: the reflection commutes with juxtaposition.
* `FloerLinks.Webster.CupFirst.exists_flip_restBelow`: the same in coloured strands.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redUnit_mul_toSeq toSeq_mul_redUnit)
open FloerLinks.Webster.RedKLR
open scoped Classical

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- The reflection fixes the unit in front of an arrangement, and dots beside the box pass it. -/
theorem flip_frontUnit (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) (p : ℕ) :
    TensorProductAlgebra.flip Q lamPlus (frontUnit hν hg hQ t) = frontUnit hν hg hQ t ∧
      frontUnit hν hg hQ t * dotPos Q lamPlus p = dotPos Q lamPlus p * frontUnit hν hg hQ t := by
  rw [frontUnit, ← Canon.Stendhal.Placement.sum_idem, map_sum, map_sum]
  refine ⟨Finset.sum_congr rfl fun z _ => ?_, (Finset.sum_mul _ _ _).trans
    ((Finset.sum_congr rfl fun z _ => ?_).trans (Finset.mul_sum _ _ _).symm)⟩
  all_goals
    obtain ⟨s, rfl⟩ := (tripleEquiv (lam := capPair lamPlus (0 : Fin (l + 1))) hg).surjective z
    rw [tripleEquiv_apply, toBelow_idem]
  exacts [TensorProductAlgebra.flip_idem Q lamPlus _, idem_mul_dotPos _ _]

omit [Fintype I] in
/-- **The reflection commutes with standing beside the box.** -/
theorem flip_restReadHom (a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    TensorProductAlgebra.flip Q lamPlus (restReadHom C Q w lamPlus hν hg hQ a) =
      restReadHom C Q w lamPlus hν hg hQ (StendhalAlgebra.flip Q _ a) := by
  obtain ⟨v, rfl⟩ : ∃ v, StendhalAlgebra.ofOther hQ _ hν v = a :=
    ⟨StendhalAlgebra.toOther hQ _ hν a,
      (StendhalAlgebra.otherEquiv hQ _ hν).symm_apply_apply a⟩
  have hto : ∀ y, StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν
      (StendhalAlgebra.ofOther hQ _ hν y) = y :=
    fun y => (StendhalAlgebra.otherEquiv hQ _ hν).apply_symm_apply y
  have hread : ∀ (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ),
      restReadHom C Q w lamPlus hν hg hQ
          (StendhalAlgebra.ofOther hQ _ hν (cornerValue _ _ _ b)) =
        restBelow C Q w lamPlus hν hg hQ b :=
    fun b => restRead_eq hν hg hQ (hto _).symm
  induction v using Canon.StendhalAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul,
      show StendhalAlgebra.flip Q (lamPlus ∘ gapSkip (0 : Fin (l + 1)))
        (1 : StendhalAlgebra Q _ ν) = 1 by rw [StendhalAlgebra.flip_apply, map_one, MulOpposite.unop_one],
      restReadHom_one, map_sum]
    exact congrArg (c • ·) (Finset.sum_congr rfl fun t _ => (flip_frontUnit hν hg hQ t 0).1)
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, TensorProductAlgebra.flip_mul, ha, hb, StendhalAlgebra.flip_mul, map_mul]
  | e W =>
    obtain ⟨t, rfl⟩ := (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν).surjective W
    have hb : restBelow C Q w lamPlus hν hg hQ (Canon.KLR.e _ (t.toTriple hν).toSeq) =
        frontUnit hν hg hQ t := by
      rw [restBelow_eq, redUnit_mul_toSeq, toSeq_mul_redUnit]
      exact congrArg (toBelow C Q w lamPlus 0 hν hg hQ)
        (cornerValue_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl (t.toTriple hν))
    rw [tripleEquiv_apply, ← cornerValue_e, hread, hb, cornerValue_e, StendhalAlgebra.ofOther_e,
      StendhalAlgebra.flip_idem, tripleEquiv_symm_toTriple, (flip_frontUnit hν hg hQ t 0).1, ← hb,
      ← hread, cornerValue_e, StendhalAlgebra.ofOther_e, tripleEquiv_symm_toTriple]
  | x p =>
    rw [← cornerValue_x, hread, restBelow_x, TensorProductAlgebra.flip_mul, map_sum, flip_dotPos,
      Finset.sum_congr rfl fun t _ => (flip_frontUnit hν hg hQ t 0).1]
    refine (Finset.sum_mul _ _ _).trans
      ((Finset.sum_congr rfl fun t _ => (flip_frontUnit hν hg hQ t _).2).trans
        ((Finset.mul_sum _ _ _).symm.trans ?_))
    refine (restBelow_x hν hg hQ p).symm.trans ?_
    rw [← hread, cornerValue_x, StendhalAlgebra.ofOther_x, flip_xPos]
  | tau p =>
    rw [← cornerValue_tau, hread, restBelow_tau, TensorProductAlgebra.flip_mul, map_sum,
      flip_crossPos, Finset.sum_congr rfl fun t _ => (flip_frontUnit hν hg hQ t 0).1]
    refine (Finset.sum_mul _ _ _).trans ?_
    refine Eq.trans (Eq.symm (Fintype.sum_bijective
      (fun t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν => t.swapPos p)
      (Function.Involutive.bijective (f := fun t : StendhalTriple
        (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν => t.swapPos p) fun t => t.swapPos_swapPos p)
      _ _ fun t => (crossPos_mul_frontUnit hν hg hQ p t).1)) ?_
    refine (Finset.mul_sum _ _ _).symm.trans ?_
    refine (restBelow_tau hν hg hQ p).symm.trans ?_
    rw [← hread, cornerValue_tau, StendhalAlgebra.ofOther_tau,
      flip_tauPos]

omit [Fintype I] in
/-- The reflection of a diagram of coloured strands beside the box. -/
theorem exists_flip_restBelow
    (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ) :
    ∃ c, topValue Q lamPlus hν hQ c =
        TensorProductAlgebra.flip Q _ (topValue Q lamPlus hν hQ b) ∧
      restBelow C Q w lamPlus hν hg hQ c =
        TensorProductAlgebra.flip Q lamPlus (restBelow C Q w lamPlus hν hg hQ b) := by
  have hb : cornerValue _ _ _ b = StendhalAlgebra.toOther hQ
      (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν
      (StendhalAlgebra.ofOther hQ _ hν (cornerValue _ _ _ b)) :=
    ((StendhalAlgebra.otherEquiv hQ _ hν).apply_symm_apply _).symm
  obtain ⟨c, hc, hc'⟩ := exists_restReadHom_eq (C := C) (w := w) hν hg hQ
    (StendhalAlgebra.flip Q _ (StendhalAlgebra.ofOther hQ _ hν (cornerValue _ _ _ b)))
  refine ⟨c, ?_, ?_⟩
  · rw [hc', topValue_eq_mk hν hQ hb, TensorProductAlgebra.flip_mk]
  · rw [← hc, ← flip_restReadHom, ← restRead_eq hν hg hQ hb]
    rfl

end FloerLinks.Webster.CupFirst

end
