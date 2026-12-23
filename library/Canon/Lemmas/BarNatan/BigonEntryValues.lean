/-
The entries of the chain maps of the second Reidemeister move, evaluated.
-/
import Canon.BarNatan.ReidemeisterEntry
import Canon.Lemmas.BarNatan.BigonDisks
import Canon.Lemmas.BarNatan.ReidemeisterTwoEntry
import Canon.Lemmas.BarNatan.ReidemeisterTwoReduction

/-!
# The entries of the second Reidemeister move

The chain maps between the cube of the bigon and the parallel strands are the product cobordism
at the smoothing `01`, disks at the smoothing with the circle, with a minus sign towards the
parallel strands, and zero elsewhere.

## Main results

* `BarNatan.bigonEntry_eq`, `BarNatan.bigonEntryInv_eq`.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

namespace BigonEntryValues

/-- The chain map that separates the strands is the product cobordism on the smoothing `01` of
the bigon, the one that is the pair of parallel strands. -/
theorem bigonEntry_false_true (t : parallel.State) :
    bigonEntry ![false, true] t = Cob3l.homMk (Cobordism.disks _ _) :=
  (reducedHom_circleHomotopy_zero_apply_of_ne (X := bigon.smoothing) (Y := parallel.smoothing)
    inferInstance _ _ _ (by decide : (![true, false] : Fin 2 → Bool) ≠ ![true, true])
    (by decide : (![false, true] : Fin 2 → Bool) ≠ ![true, false])
    (by decide : (![false, true] : Fin 2 → Bool) ≠ ![true, true]) t).trans
    ((circleIdent_apply _ _ (by decide : ¬ ((![false, true] : Fin 2 → Bool) = ![false, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, true])) (funext fun i => Fin.elim0 i)).trans
      (one_smul ℤ _))

/-- The chain map that separates the strands has no entry from the smoothing `00` of the
bigon. -/
theorem bigonEntry_false_false (t : parallel.State) : bigonEntry ![false, false] t = 0 :=
  (reducedHom_circleHomotopy_zero_apply_of_ne (X := bigon.smoothing) (Y := parallel.smoothing)
    inferInstance _ _ _ (by decide : (![true, false] : Fin 2 → Bool) ≠ ![true, true])
    (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false])
    (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, true]) t).trans
    (circleIdent_apply_of_contracted _ _ _ (Or.inl rfl))

/-- **The entry of the chain map that separates the strands at the smoothing with the circle**:
minus the cobordism made of disks, a disk that caps the circle off and a saddle between the
two arcs. -/
theorem bigonEntry_true_false (t : parallel.State) :
    bigonEntry ![true, false] t = -Cob3l.homMk (Cobordism.disks _ _) := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  refine (reducedHom_circleHomotopy_zero_apply_circ (X := bigon.smoothing)
    (Y := parallel.smoothing) inferInstance _ _ _
    (by decide : (![true, false] : Fin 2 → Bool) ≠ ![true, true]) _).trans ?_
  have hJ : circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![true, false] ![] = 0 :=
    circleIdent_apply_of_contracted _ _ _ (Or.inr (Or.inl rfl))
  have h1 : cubeDiff bigon.cubeEdgeMap inferInstance ![false, false] ![false, true] =
      Cob3l.homMk (bigon.cubeCob ![false, false] ![false, true]) :=
    (cubeEdge_eq _ _ (by decide : IsCubeEdge (![false, false] : Fin 2 → Bool)
      ![false, true])).trans ((congrArg (· • _) cubeSign_bigon.2.1).trans (one_smul ℤ _))
  have h2 : circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![false, true] ![] =
      Cob3l.homMk (Cobordism.disks _ _) :=
    (circleIdent_apply _ _ (by decide : ¬ ((![false, true] : Fin 2 → Bool) =
      ![false, false] ∨ (![false, true] : Fin 2 → Bool) = ![true, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, true])) rfl).trans (one_smul ℤ _)
  have hsum : (cubeDiff bigon.cubeEdgeMap inferInstance ≫
      circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
        ![true, true] (fun _ => ![]) fun _ => 1) ![false, false] ![] =
      Cob3l.homMk (bigon.cubeCob ![false, false] ![false, true]) ≫
        Cob3l.homMk (Cobordism.disks _ _) := by
    refine (Mat_.comp_apply _ _ _ _).trans
      ((Finset.sum_eq_single (![false, true] : Fin 2 → Bool) ?_ ?_).trans ?_)
    · intro x _ hx
      exact (congrArg (_ ≫ ·) (circleIdent_apply_of_contracted _ _ _
        (bigon_contracted_of_ne x hx))).trans Limits.comp_zero
    · intro h
      exact absurd (Finset.mem_univ _) h
    · exact (congrArg (· ≫ _) h1).trans (congrArg (_ ≫ ·) h2)
  have hs : cubeSign (inferInstance : LinearOrder (Fin 2)) ![false, false] ![true, false] •
      Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, false])
        (bigon.smoothing ![false, false])) = Cob3l.homMk (Cobordism.disks _ _) :=
    (congrArg (· • _) cubeSign_bigon.1).trans (one_smul ℤ _)
  have hc : Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, false])
        (bigon.smoothing ![false, false])) ≫
      Cob3l.homMk (bigon.cubeCob ![false, false] ![false, true]) ≫
        Cob3l.homMk (Cobordism.disks (bigon.smoothing ![false, true])
          (parallel.smoothing ![])) =
      Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, false])
        (parallel.smoothing ![])) :=
    (congrArg (_ ≫ ·) (Cob3l.homMk_comp _ _)).trans ((Cob3l.homMk_comp _ _).trans
      (congrArg Cob3l.homMk ((congrArg (Cobordism.comp _)
        (Cobordism.comp_eq_compSearch _ _)).trans
          ((Cobordism.comp_eq_compSearch _ _).trans bigon_cap_comp_saddle))))
  exact (congrArg₂ (· - ·) hJ ((congrArg₂ (· ≫ ·) hs hsum).trans hc)).trans (zero_sub _)

/-- The chain map that separates the strands has no entry from the smoothing `11` of the
bigon. -/
theorem bigonEntry_true_true (t : parallel.State) : bigonEntry ![true, true] t = 0 := by
  refine (reducedHom_circleHomotopy_zero_apply_top (X := bigon.smoothing)
    (Y := parallel.smoothing) inferInstance _ _ _
    (by decide : (![true, false] : Fin 2 → Bool) ≠ ![true, true]) _).trans ?_
  have hJ : circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![true, true] t = 0 :=
    circleIdent_apply_of_contracted _ _ _ (Or.inr (Or.inr rfl))
  have hsum : (cubeDiff bigon.cubeEdgeMap inferInstance ≫
      circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
        ![true, true] (fun _ => ![]) fun _ => 1) ![true, false] t = 0 := by
    refine (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ => ?_)
    by_cases hx : x = ![false, true]
    · subst hx
      exact (congrArg (· ≫ _) (cubeEdge_eq_zero _ _
        (by decide : ¬ IsCubeEdge (![true, false] : Fin 2 → Bool) ![false, true]))).trans
        Limits.zero_comp
    · exact (congrArg (_ ≫ ·) (circleIdent_apply_of_contracted _ _ _
        (bigon_contracted_of_ne x hx))).trans Limits.comp_zero
  exact (congrArg₂ (· - ·) hJ ((congrArg (_ ≫ ·) hsum).trans Limits.comp_zero)).trans
    (sub_zero _)

/-- The chain map that passes one strand over the other is the product cobordism to the
smoothing `01` of the bigon. -/
theorem bigonEntryInv_false_true (t : parallel.State) :
    bigonEntryInv t ![false, true] = Cob3l.homMk (Cobordism.disks _ _) :=
  (reducedHom_zero_circleHomotopy_apply_of_ne (X := bigon.smoothing) (Y := parallel.smoothing)
    inferInstance _ _ _ (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false]) t
    (by decide : (![false, true] : Fin 2 → Bool) ≠ ![false, false])
    (by decide : (![false, true] : Fin 2 → Bool) ≠ ![true, false])).trans
    ((circleIdentInv_apply _ _ (by decide : ¬ ((![false, true] : Fin 2 → Bool) =
      ![false, false] ∨ (![false, true] : Fin 2 → Bool) = ![true, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, true])) (funext fun i => Fin.elim0 i)).trans
      (one_smul ℤ _))

/-- The chain map that passes one strand over the other has no entry to the smoothing `11` of
the bigon. -/
theorem bigonEntryInv_true_true (t : parallel.State) : bigonEntryInv t ![true, true] = 0 :=
  (reducedHom_zero_circleHomotopy_apply_of_ne (X := bigon.smoothing) (Y := parallel.smoothing)
    inferInstance _ _ _ (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false]) t
    (by decide : (![true, true] : Fin 2 → Bool) ≠ ![false, false])
    (by decide : (![true, true] : Fin 2 → Bool) ≠ ![true, false])).trans
    (circleIdentInv_apply_of_contracted _ _ _ (Or.inr (Or.inr rfl)))

/-- The chain map that passes one strand over the other has no entry to the smoothing `00` of
the bigon. -/
theorem bigonEntryInv_false_false (t : parallel.State) :
    bigonEntryInv t ![false, false] = 0 := by
  refine (reducedHom_zero_circleHomotopy_apply_bot (X := bigon.smoothing)
    (Y := parallel.smoothing) inferInstance _ _ _
    (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false]) t).trans ?_
  have hJ : circleIdentInv bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) t ![false, false] = 0 :=
    circleIdentInv_apply_of_contracted _ _ _ (Or.inl rfl)
  have hsum : (circleIdentInv bigon.smoothing parallel.smoothing ![false, false]
        ![true, false] ![true, true] (fun _ => ![]) (fun _ => 1) ≫
      cubeDiff bigon.cubeEdgeMap inferInstance) t ![true, false] = 0 := by
    refine (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ => ?_)
    by_cases hx : x = ![false, true]
    · subst hx
      exact (congrArg (_ ≫ ·) (cubeEdge_eq_zero _ _
        (by decide : ¬ IsCubeEdge (![false, true] : Fin 2 → Bool) ![true, false]))).trans
        Limits.comp_zero
    · exact (congrArg (· ≫ _) (circleIdentInv_apply_of_contracted _ _ _
        (bigon_contracted_of_ne x hx))).trans Limits.zero_comp
  exact (congrArg₂ (· - ·) hJ ((congrArg (· ≫ _) hsum).trans Limits.zero_comp)).trans
    (sub_zero _)

/-- **The entry of the chain map that passes one strand over the other at the smoothing with
the circle**: the cobordism made of disks, a saddle between the two strands and a disk that
creates the circle; the sign `-1` of the edge from `10` to `11` cancels the sign of the
homotopy. -/
theorem bigonEntryInv_true_false (t : parallel.State) :
    bigonEntryInv t ![true, false] = Cob3l.homMk (Cobordism.disks _ _) := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  refine (reducedHom_zero_circleHomotopy_apply_circ (X := bigon.smoothing)
    (Y := parallel.smoothing) inferInstance _ _ _
    (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false]) _).trans ?_
  have hJ : circleIdentInv bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![] ![true, false] = 0 :=
    circleIdentInv_apply_of_contracted _ _ _ (Or.inr (Or.inl rfl))
  have h1 : cubeDiff bigon.cubeEdgeMap inferInstance ![false, true] ![true, true] =
      Cob3l.homMk (bigon.cubeCob ![false, true] ![true, true]) :=
    (cubeEdge_eq _ _ (by decide : IsCubeEdge (![false, true] : Fin 2 → Bool)
      ![true, true])).trans ((congrArg (· • _) cubeSign_bigon.2.2.1).trans (one_smul ℤ _))
  have h2 : circleIdentInv bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![] ![false, true] =
      Cob3l.homMk (Cobordism.disks _ _) :=
    (circleIdentInv_apply _ _ (by decide : ¬ ((![false, true] : Fin 2 → Bool) =
      ![false, false] ∨ (![false, true] : Fin 2 → Bool) = ![true, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, true])) rfl).trans (one_smul ℤ _)
  have hsum : (circleIdentInv bigon.smoothing parallel.smoothing ![false, false]
        ![true, false] ![true, true] (fun _ => ![]) (fun _ => 1) ≫
      cubeDiff bigon.cubeEdgeMap inferInstance) ![] ![true, true] =
      Cob3l.homMk (Cobordism.disks _ _) ≫
        Cob3l.homMk (bigon.cubeCob ![false, true] ![true, true]) := by
    refine (Mat_.comp_apply _ _ _ _).trans
      ((Finset.sum_eq_single (![false, true] : Fin 2 → Bool) ?_ ?_).trans ?_)
    · intro x _ hx
      exact (congrArg (· ≫ _) (circleIdentInv_apply_of_contracted _ _ _
        (bigon_contracted_of_ne x hx))).trans Limits.zero_comp
    · intro h
      exact absurd (Finset.mem_univ _) h
    · exact (congrArg (_ ≫ ·) h1).trans (congrArg (· ≫ _) h2)
  have hs : cubeSign (inferInstance : LinearOrder (Fin 2)) ![true, false] ![true, true] •
      Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, true])
        (bigon.smoothing ![true, false])) = -Cob3l.homMk (Cobordism.disks _ _) :=
    (congrArg (· • _) cubeSign_bigon.2.2.2).trans (neg_one_zsmul _)
  have hc : (Cob3l.homMk (Cobordism.disks (parallel.smoothing ![])
        (bigon.smoothing ![false, true])) ≫
      Cob3l.homMk (bigon.cubeCob ![false, true] ![true, true])) ≫
        Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, true])
          (bigon.smoothing ![true, false])) =
      Cob3l.homMk (Cobordism.disks (parallel.smoothing ![])
        (bigon.smoothing ![true, false])) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Cob3l.homMk_comp _ _)).trans
      ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk ((congrArg (Cobordism.comp _)
        (Cobordism.comp_eq_compSearch _ _)).trans
          ((Cobordism.comp_eq_compSearch _ _).trans bigon_saddle_comp_cup)))))
  exact (congrArg₂ (· - ·) hJ ((congrArg₂ (· ≫ ·) hsum hs).trans
    ((Preadditive.comp_neg _ _).trans (congrArg Neg.neg hc)))).trans
    ((zero_sub _).trans (neg_neg _))

end BigonEntryValues

open BigonEntryValues in
/-- The entries of the chain map that separates the strands: disks at the two mixed smoothings,
the sign being that of the smoothing. -/
theorem bigonEntry_eq (s : Fin 2 → Bool) (t : parallel.State) :
    bigonEntry s t = (if s = ![false, true] then (1 : ℤ) else if s = ![true, false]
        then -1 else 0) •
      Cob3l.homMk (Cobordism.disks (bigon.smoothing s) (parallel.smoothing t)) := by
  revert s
  rw [forall_cube_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [bigonEntry_false_false, bigonEntry_false_true, bigonEntry_true_false,
      bigonEntry_true_true]

open BigonEntryValues in
/-- The entries of the chain map that passes one strand over the other: disks to the two mixed
smoothings. -/
theorem bigonEntryInv_eq (t : parallel.State) (s : Fin 2 → Bool) :
    bigonEntryInv t s = (if s = ![false, true] ∨ s = ![true, false] then (1 : ℤ) else 0) •
      Cob3l.homMk (Cobordism.disks (parallel.smoothing t) (bigon.smoothing s)) := by
  revert s
  rw [forall_cube_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [bigonEntryInv_false_false, bigonEntryInv_false_true, bigonEntryInv_true_false,
      bigonEntryInv_true_true]

end BarNatan
