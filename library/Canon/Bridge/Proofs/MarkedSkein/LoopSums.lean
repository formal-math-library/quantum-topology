/-
Diagrams of loops without null segments are nonempty sums of bracelets of loops.
-/
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Induction

/-!
# Positivity for diagrams of loops

The class of a diagram of loops without null segments is a sum of at least one bracelet of
laminations by loops; with the crossings not cyclic it is a sum of at least two.

## Main results

* `Canon.MarkedSurface.CurveDiagram.mk_mem_closure_loopBracelets`;
* `Canon.MarkedSurface.CurveDiagram.exists_eq_add_of_not_hasCyclicCrossings`.
-/

noncomputable section

open Set Metric Function Polynomial Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The bracelets of the laminations without arcs. -/
def loopBracelets (S : MarkedSurface) : Set (ClassicalSkeinAlgebra S) :=
  IntegerLamination.bracelet '' {μ : IntegerLamination S | ∀ i, μ.isArc i = false}

namespace CurveDiagram

variable {G D : CurveDiagram S}

/-- Diagrams of simple loops that are not null-homotopic have as Chebyshev products nonempty sums
of bracelets of loops. -/
theorem IsCrossingless.prod_chebyshev_mem_loopBracelets (hG : G.IsCrossingless) {n : ℕ}
    (σ : Fin n → Fin G.numCurves) (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (hloop : ∀ i, G.isArc (σ i) = false)
    (hnull : ∀ i, ¬IsNullSegment S.freePoints (G.curve (σ i)) 0 1) :
    ∏ i, aeval (ClassicalSkeinAlgebra.mk (G.single (σ i))) (Chebyshev.C ℤ (k i)) ∈
      AddSubsemigroup.closure (loopBracelets S) := by
  classical
  -- one curve of each class of the loops that bound no disc with few marked points
  let A := Finset.univ.filter fun j : Fin G.numCurves => G.isArc j = false ∧
    ¬∃ f : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = G.component j ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard ≤ bif G.isArc j then 0 else 1
  let cls : Fin G.numCurves → DiagramClass S := fun j => Quot.mk _ (G.single j)
  have hC : ∀ c : ↥(A.image cls), ∃ j ∈ A, cls j = c.1 := fun c => Finset.mem_image.1 c.2
  choose rep hrepA hrep using hC
  let z : ↥(A.image cls) → ClassicalSkeinAlgebra S := fun c =>
    ClassicalSkeinAlgebra.mk (G.single (rep c))
  let f : ↥(A.image cls) → ℕ → ClassicalSkeinAlgebra S := fun c a =>
    if a = 0 then 1 else aeval (z c) (Chebyshev.C ℤ a)
  have hf0 : ∀ c, f c 0 = 1 := fun c => if_pos rfl
  have hf : ∀ c a, a ≠ 0 → f c a = aeval (z c) (Chebyshev.C ℤ a) := fun c a ha => if_neg ha
  let P : (↥(A.image cls) → ℕ) → ClassicalSkeinAlgebra S := fun w => ∏ c, f c (w c)
  -- these products are bracelets
  have hP : ∀ w, P w ∈ loopBracelets S := by
    intro w
    let B := Finset.univ.filter fun c => w c ≠ 0
    let e : Fin B.card → Fin G.numCurves := fun j => rep (B.equivFin.symm j)
    have hrepinj : Injective rep := fun c d h =>
      Subtype.ext ((hrep c).symm.trans ((congrArg cls h).trans (hrep d)))
    have he : Injective e :=
      hrepinj.comp (Subtype.val_injective.comp B.equivFin.symm.injective)
    have hmem : ∀ j, G.isArc (e j) = false := fun j => (Finset.mem_filter.1 (hrepA _)).2.1
    let μ : IntegerLamination S :=
      { toCurveDiagram := G.select e he
        isIrreducible := ⟨hG.select he, fun j => (Finset.mem_filter.1 (hrepA _)).2.2⟩
        weight := fun j => w (B.equivFin.symm j)
        weight_pos := fun j => Nat.pos_of_ne_zero (Finset.mem_filter.1 (B.equivFin.symm j).2).2
        not_isotopic := fun a b hab h => hab (B.equivFin.symm.injective (Subtype.ext (Subtype.ext
          ((hrep _).symm.trans ((Quot.eqvGen_sound (Relation.EqvGen.rel _ _ h)).trans
            (hrep _)))))) }
    refine ⟨μ, hmem, ?_⟩
    show μ.bracelet = ∏ c, f c (w c)
    rw [← Finset.prod_subset (Finset.subset_univ B) fun c _ hc => by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
      rw [hc, hf0], ← Finset.prod_coe_sort B]
    refine Fintype.prod_equiv B.equivFin.symm _ _ fun j => ?_
    rw [hf _ _ (Finset.mem_filter.1 (B.equivFin.symm j).2).2,
      show μ.isArc j = false from hmem j, cond_false]
    rfl
  -- one more polynomial keeps nonempty sums of them
  have hstep : ∀ i, ∀ x ∈ AddSubsemigroup.closure (range P),
      x * aeval (ClassicalSkeinAlgebra.mk (G.single (σ i))) (Chebyshev.C ℤ (k i)) ∈
        AddSubsemigroup.closure (range P) := by
    intro i x hx
    set y := ClassicalSkeinAlgebra.mk (G.single (σ i))
    induction hx using AddSubsemigroup.closure_induction with
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      by_cases hA : σ i ∈ A
      · let c : ↥(A.image cls) := ⟨cls (σ i), Finset.mem_image_of_mem _ hA⟩
        have hy : y = z c := (ClassicalSkeinAlgebra.mk_eq_of_isIsotopic
          ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact (hrep c)))).symm
        set R := ∏ d ∈ Finset.univ.erase c, f d (w d)
        have hR : ∀ b, f c b * R ∈ AddSubsemigroup.closure (range P) := fun b =>
          AddSubsemigroup.subset_closure ⟨update w c b, by
            show ∏ d, f d (update w c b d) = _
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), update_self]
            exact congrArg _ (Finset.prod_congr rfl fun d hd => by
              rw [update_of_ne (Finset.ne_of_mem_erase hd)])⟩
        rw [show P w = f c (w c) * R from
          (Finset.mul_prod_erase _ _ (Finset.mem_univ c)).symm, mul_right_comm, hy]
        rcases Nat.eq_zero_or_pos (w c) with h0 | h0
        · rw [h0, hf0, one_mul, ← hf c _ (hk i).ne']
          exact hR _
        rw [hf c _ h0.ne', ← map_mul, Chebyshev.C_mul_C, map_add, ← Nat.cast_add,
          ← hf c _ (Nat.add_pos_left h0 _).ne', add_mul]
        refine add_mem (hR _) ?_
        rw [← Chebyshev.C_natAbs ℤ ((w c : ℤ) - k i)]
        rcases Nat.eq_zero_or_pos ((w c : ℤ) - k i).natAbs with h | h
        · rw [h, Nat.cast_zero, Chebyshev.C_zero, map_ofNat, two_mul]
          exact add_mem (by simpa [hf0] using hR 0) (by simpa [hf0] using hR 0)
        · rw [← hf c _ h.ne']
          exact hR _
      · -- a loop around a puncture
        have hy : y = bif G.isArc (σ i) then 0 else 2 := hG.mk_single_eq_of_disc
          (fun _ => hnull i)
          (not_not.1 fun h => hA (Finset.mem_filter.2 ⟨Finset.mem_univ _, hloop i, h⟩))
        rw [hloop i, cond_false] at hy
        rw [hy, ← map_ofNat (algebraMap ℤ (ClassicalSkeinAlgebra S)) 2,
          aeval_algebraMap_apply_eq_algebraMap_eval, Chebyshev.C_eval_two, map_ofNat, mul_two]
        exact add_mem (AddSubsemigroup.subset_closure ⟨w, rfl⟩)
          (AddSubsemigroup.subset_closure ⟨w, rfl⟩)
  refine AddSubsemigroup.closure_mono (range_subset_iff.2 hP) ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty =>
    exact AddSubsemigroup.subset_closure ⟨0, by simp [P, hf0]⟩
  | insert i s hi ih => rw [Finset.prod_insert hi, mul_comm]; exact hstep i _ ih

/-- The resolutions of a diagram of loops are diagrams of loops. -/
lemma IsResolution.isArc_eq_false {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    {DA DB : CurveDiagram S} (h : IsResolution φ D DA DB) (hD : ∀ i, D.isArc i = false) :
    (∀ i, DA.isArc i = false) ∧ ∀ i, DB.isArc i = false := by
  have key : ∀ E : CurveDiagram S, E.image \ φ '' modelSquare = D.image \ φ '' modelSquare →
      ∀ i, E.isArc i = false := fun E hE i => by
    by_contra hi
    rw [Bool.not_eq_false] at hi
    have hm := (E.isTransverse.2.2.2.1 i hi false).1
    have hx : E.curve i (endParam false) ∈ E.image \ φ '' modelSquare := by
      refine ⟨mem_iUnion.2 ⟨i, _, by rw [hi]; exact left_mem_Icc.2 zero_le_one, rfl⟩, ?_⟩
      rintro ⟨z, -, hz⟩
      exact (h.1.2.2 z).2.1 (hz ▸ hm)
    rw [hE] at hx
    obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 hx.1
    exact D.isTransverse.notMem_marked (i := j) (t := t) (by rw [hD j]; trivial) (e ▸ hm)
  exact ⟨key DA h.2.2.2.2.1, key DB h.2.2.2.2.2⟩

/-- Deformations keep the kinds of the curves. -/
lemma Deforms.isArc_eq_false {T : CurveDiagram S} (h : D.Deforms T)
    (hD : ∀ i, D.isArc i = false) : ∀ i, T.isArc i = false := by
  obtain ⟨e, he, -⟩ := h
  intro i
  rw [← e.apply_symm_apply i, he]
  exact hD _

/-- **A diagram of loops without null segments** is a nonempty sum of bracelets of loops. -/
theorem mk_mem_closure_loopBracelets (D : CurveDiagram S) (hD : D.HasNoNullSegment)
    (ha : ∀ i, D.isArc i = false) :
    ClassicalSkeinAlgebra.mk D ∈ AddSubsemigroup.closure (loopBracelets S) := by
  induction hn : D.crossingPoints.ncard using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    obtain ⟨T, hT, hle, hmin⟩ := exists_deforms_minimal D
    have htT : T.IsTaut := ⟨hT.not_isNullSegment hD.not_isNullSegment, hmin⟩
    have hTn := htT.hasNoNullSegment
    have hTa := hT.isArc_eq_false ha
    rw [← hD.signedClass_eq, hT.signedClass_eq, hTn.signedClass_eq]
    by_cases hc : T.HasCyclicCrossings
    · obtain ⟨E, hE, hroot⟩ := hTn.exists_roots hc
      choose σ hσ _ hl using hroot
      have hw : ∀ i, ∃ a : ℕ, 0 < a ∧ ClassicalSkeinAlgebra.mk (T.single i) =
          aeval (ClassicalSkeinAlgebra.mk (E.single (σ i))) (Chebyshev.C ℤ a) := fun i => by
        obtain ⟨hnull, x₀, hxD, hr, k, hk, hconj⟩ := hl i (hTa i)
        exact ⟨k.natAbs, Int.natAbs_pos.2 hk, hTn.mk_single_eq_chebyshev (hTa i)
          ((hσ i).trans (hTa i)) (fun a b s hs t ht h => ⟨Subsingleton.elim (α := Fin 1) a b,
            (hE (σ i) (σ i) s hs t ht h).2⟩) hnull hxD hr hk hconj⟩
      choose a ha' heq using hw
      rw [mk_eq_prod_single T, Finset.prod_congr rfl fun i _ => heq i]
      exact hE.prod_chebyshev_mem_loopBracelets σ a ha' (fun i => (hσ i).trans (hTa i))
        fun i => (hl i (hTa i)).1
    obtain ⟨φ, DA, DB, hφ, hA, hB⟩ := exists_good_resolution hTn htT.not_hasSingularBigon hc
    have hlt : (T.crossingPoints \ {φ 0}).ncard < n :=
      (Set.ncard_sdiff_singleton_lt_of_mem hφ.isCrossingWindow.mem_crossingPoints
        (finite_crossingPoints T)).trans_le (hn ▸ hle)
    rw [ClassicalSkeinAlgebra.mk_eq_of_isResolution hφ]
    exact add_mem (ih _ hlt DA hA (hφ.isArc_eq_false hTa).1 (by rw [hφ.crossingPoints_eq.1]))
      (ih _ hlt DB hB (hφ.isArc_eq_false hTa).2 (by rw [hφ.crossingPoints_eq.2]))

/-- **Loops with crossings that are not cyclic** have as class a sum of two nonempty sums of
bracelets of loops, when there is no null segment and no singular bigon. -/
theorem exists_eq_add_of_not_hasCyclicCrossings (hns : D.HasNoNullSegment)
    (hB : ¬D.HasSingularBigon) (ha : ∀ i, D.isArc i = false) (hc : ¬D.HasCyclicCrossings) :
    ∃ x ∈ AddSubsemigroup.closure (loopBracelets S),
      ∃ y ∈ AddSubsemigroup.closure (loopBracelets S), ClassicalSkeinAlgebra.mk D = x + y := by
  obtain ⟨φ, DA, DB, hφ, hA, hB'⟩ := exists_good_resolution hns hB hc
  exact ⟨_, DA.mk_mem_closure_loopBracelets hA (hφ.isArc_eq_false ha).1,
    _, DB.mk_mem_closure_loopBracelets hB' (hφ.isArc_eq_false ha).2,
    ClassicalSkeinAlgebra.mk_eq_of_isResolution hφ⟩

end CurveDiagram

end Canon.MarkedSurface

end
