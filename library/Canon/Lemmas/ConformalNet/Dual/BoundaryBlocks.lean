/-
The blocks of a finite net on the standard space of the inner arc.
-/
import Canon.Lemmas.ConformalNet.Dual.BoundaryRep
import Canon.Lemmas.ConformalNet.Dual.CircleSplit

/-!
# The blocks on the inner arc

The central families of a finite net can be chosen so that each acts nonzero on a given vacuum
circle. On the standard space of the inner arc their operators on the circle are the projections of
the families in the algebra of the arc, and each fixes a unit vector.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_nonzero_centralFamily`: the families.
* `ConformalNet.Net.CircleRep.conj_projAct`: their operators on the inner arc.
* `ConformalNet.Net.CircleRep.exists_unit_fixed`: the unit vectors.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net.CircleRep

variable {A : Net} {C : CircleRep A}

/-- **The summands that do not vanish.** A finite net is cut by central families into irreducible
summands, each of them nonzero on a given vacuum circle. -/
theorem IsVacuum.exists_nonzero_centralFamily (hC : C.IsVacuum) (hA : A.IsConformal)
    (hf : A.IsFinite) :
    ∃ (n : ℕ) (P : Fin n → CentralFamily A),
      (∀ i, (P i).summand.muIndex ≠ ⊤ ∧ (P i).summand.IsIrreducible) ∧
      (∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0) ∧
      (∀ I, ∑ i, (P i).proj I = 1) ∧ ∀ i, C.projAct (P i) ≠ 0 := by
  classical
  obtain ⟨n, P, hP, ho, hone⟩ := hf.exists_centralFamily
  let s : Finset (Fin n) := {i | C.projAct (P i) ≠ 0}
  have hz : ∀ i, i ∉ s → ∀ I, (P i).proj I = 0 := fun i hi I => by
    have hi' : C.projAct (P i) = 0 := by simpa [s] using hi
    let J : Interval := ⟨I.lo, min I.hi (I.lo + 1), lt_min I.lt (lt_add_one _)⟩
    have hJ : J.hi - J.lo < 4 := by
      show min I.hi (I.lo + 1) - I.lo < 4
      linarith [min_le_right I.hi (I.lo + 1)]
    rw [← (P i).map_proj (Interval.Emb.incl (I := J) (J := I) le_rfl (min_le_left _ _)),
      show (P i).proj J = 0 from hC.act_injective hA J hJ
        (((C.act_proj (P i) hJ).trans hi').trans (_root_.map_zero _).symm), _root_.map_zero]
  refine ⟨s.card, fun i => P (s.equivFin.symm i), fun i => hP _, fun i j hij => ho _ _ fun h =>
    hij (s.equivFin.symm.injective (Subtype.ext h)), fun I => ?_, fun i => ?_⟩
  · rw [Equiv.sum_comp s.equivFin.symm (fun i : s => (P i).proj I),
      Finset.sum_coe_sort s fun i => (P i).proj I, ← hone I]
    exact Finset.sum_subset s.subset_univ fun i _ hi => hz i hi I
  · exact (Finset.mem_filter.1 (s.equivFin.symm i).2).2

variable {S₁ : StandardForm (A.alg innerArc).alg} (W₁ : S₁.space ≃ₗᵢ[ℂ] C.space)
  (hW₁ : ∀ u v, W₁ (S₁.rep u v) =
    C.act innerArc separated_innerArc_outerArc.left_length u (W₁ v))

include hW₁ in
/-- On the standard space of the inner arc a block is the projection of its family. -/
theorem conj_projAct (P : CentralFamily A) :
    W₁.symm.conjStarAlgEquiv (C.projAct P) = S₁.rep (P.proj innerArc) :=
  ContinuousLinearMap.ext fun v => by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W₁.symm_symm,
      ← C.act_proj P separated_innerArc_outerArc.left_length, ← hW₁, W₁.symm_apply_apply]

include hW₁ in
/-- A block that acts nonzero fixes a unit vector. -/
theorem exists_unit_fixed {P : CentralFamily A} (hP : C.projAct P ≠ 0) :
    ∃ v, ‖v‖ = 1 ∧ S₁.rep (P.proj innerArc) v = v := by
  obtain ⟨w, hw⟩ : ∃ w, S₁.rep (P.proj innerArc) w ≠ 0 := by
    by_contra! h
    refine hP (ContinuousLinearMap.ext fun v => ?_)
    rw [zero_apply, ← C.act_proj P separated_innerArc_outerArc.left_length,
      ← W₁.apply_symm_apply v, ← hW₁, h, map_zero]
  refine ⟨(‖S₁.rep (P.proj innerArc) w‖⁻¹ : ℂ) • S₁.rep (P.proj innerArc) w,
    norm_smul_inv_norm hw, ?_⟩
  rw [_root_.map_smul, ← mul_apply_eq_comp, ← _root_.map_mul,
    (P.isStarProjection innerArc).isIdempotentElem.eq]

end Net.CircleRep

end ConformalNet
