/-
The normal multicurve of a simple curve on a cusp.
-/
import Canon.Lemmas.ComparisonTheorems.PeripheralEquation.ChordOrder
import Canon.Lemmas.ThreeDIndex.Homology.Fitted
import Canon.SpineCalculus.SimpleLoop

/-!
# The multicurve of a simple curve

A cusp loop has a simple curve when the chords of its steps can be drawn without crossings.  The
steps at each corner are then ordered by their distance from it, and seen from the two sides of a
face the crossings are the same, in the same order.  So the steps are the arcs of a normal
multicurve, and each is joined there to the next.

## Main result

* `ComparisonTheorems.PeripheralEquation.isSimpleLoop_of_isSimpleRealization`: loops with a simple curve
  are simple in the sense of normal multicurves.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop

namespace ComparisonTheorems.PeripheralEquation

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {L : T.CuspLoop}
  (C : L.SimpleCurve)

/-- The sum of the distances from the corner of a step to the two ends of its chord. -/
def depth (i : Fin (L.n + 1)) : ℝ :=
  C.entry i + C.exit i

open Classical in
/-- The steps that cut off a corner, from the corner outwards. -/
def cornerSteps (t : T.Tet) (a c : Fin 4) : List (Fin (L.n + 1)) :=
  ((List.finRange (L.n + 1)).filter fun i =>
    (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 1 = c).mergeSort
      fun i j => decide (depth C i ≤ depth C j)

/-- A step is listed at a corner just when it cuts that corner off. -/
theorem mem_cornerSteps {t : T.Tet} {a c : Fin 4} {i : Fin (L.n + 1)} :
    i ∈ cornerSteps C t a c ↔ (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 1 = c := by
  simp [cornerSteps]

/-- No step is listed twice at a corner. -/
theorem nodup_cornerSteps (t : T.Tet) (a c : Fin 4) : (cornerSteps C t a c).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange _).filter _)

/-- The steps at a corner are listed by their distance from it. -/
theorem pairwise_depth (t : T.Tet) (a c : Fin 4) :
    (cornerSteps C t a c).Pairwise fun i j => depth C i ≤ depth C j :=
  (List.pairwise_mergeSort (le := fun i j => decide (depth C i ≤ depth C j))
    (fun i j k hij hjk => by
      simp only [decide_eq_true_eq] at hij hjk ⊢
      exact hij.trans hjk)
    (fun i j => by simpa using le_total (depth C i) (depth C j)) _).imp fun h => by simpa using h

/-- The sum of the distances, by the sides of the corner. -/
theorem depth_eq {i : Fin (L.n + 1)} {σ : Perm (Fin 4)} (h0 : (L.step i).2 0 = σ 0)
    (h1 : (L.step i).2 1 = σ 1) : depth C i = meet C i (σ 3) + meet C i (σ 2) := by
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  rcases eq_or_eq_mul_swap _ _ h0 h1 with h | h
  · simp [depth, meet, h, h23, add_comm]
  · have e2 : (L.step i).2 2 = σ 3 := by simp [h, Perm.mul_apply]
    simp [depth, meet, e2, h23.symm]

/-- The steps that cross the side between the corners on `c` and `d`, in order from `c`. -/
def sideSteps (t : T.Tet) (a c d : Fin 4) : List (Fin (L.n + 1)) :=
  cornerSteps C t a c ++ (cornerSteps C t a d).reverse

/-- The distance from the corner on `c` of the point where a chord meets the side opposite to
`b`. -/
def place (b c : Fin 4) (i : Fin (L.n + 1)) : ℝ :=
  if (L.step i).2 1 = c then meet C i b else 1 - meet C i b

/-- The steps that cross a side are listed by their distance from its first corner. -/
theorem pairwise_place (t : T.Tet) (σ : Perm (Fin 4)) :
    (sideSteps C t (σ 0) (σ 1) (σ 2)).Pairwise fun i j =>
      place C (σ 3) (σ 1) i < place C (σ 3) (σ 1) j := by
  have key : ∀ τ : Perm (Fin 4), (cornerSteps C t (τ 0) (τ 1)).Pairwise fun i j =>
      meet C i (τ 3) < meet C j (τ 3) := by
    intro τ
    refine ((pairwise_depth C t _ _).and (nodup_cornerSteps C t _ _)).imp_of_mem ?_
    rintro i j hi hj ⟨hd, hne⟩
    obtain ⟨ti, i0, i1⟩ := (mem_cornerSteps C).1 hi
    obtain ⟨tj, j0, j1⟩ := (mem_cornerSteps C).1 hj
    by_contra hlt
    have h := lt_of_le_of_ne (not_lt.1 hlt)
      (meet_ne_meet C hne (ti.trans tj.symm) ⟨i0, i1⟩ ⟨j0, j1⟩).symm
    have h' := meet_lt_meet C (tj.trans ti.symm) ⟨j0, j1⟩ ⟨i0, i1⟩ h
    rw [depth_eq C i0 i1, depth_eq C j0 j1] at hd
    linarith
  have h12 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  set τ := σ * swap 1 2 with hτ
  have τ0 : τ 0 = σ 0 := by simp [hτ, Perm.mul_apply, swap_apply_def]
  have τ1 : τ 1 = σ 2 := by simp [hτ, Perm.mul_apply]
  have τ3 : τ 3 = σ 3 := by simp [hτ, Perm.mul_apply, swap_apply_def]
  have key' := key τ
  rw [τ0, τ1, τ3] at key'
  refine List.pairwise_append.2 ⟨(key σ).imp_of_mem fun hi hj h => ?_,
    List.pairwise_reverse.2 (key'.imp_of_mem fun hi hj h => ?_), fun i hi j hj => ?_⟩
  · rwa [place, place, if_pos ((mem_cornerSteps C).1 hi).2.2, if_pos ((mem_cornerSteps C).1 hj).2.2]
  · rw [place, place, if_neg (((mem_cornerSteps C).1 hj).2.2 ▸ h12),
      if_neg (((mem_cornerSteps C).1 hi).2.2 ▸ h12)]
    linarith
  · obtain ⟨ti, i0, i1⟩ := (mem_cornerSteps C).1 hi
    obtain ⟨tj, j0, j1⟩ := (mem_cornerSteps C).1 (List.mem_reverse.1 hj)
    rw [place, place, if_pos i1, if_neg (j1 ▸ h12)]
    linarith [meet_add_meet_lt C (ti.trans tj.symm) ⟨i0, i1⟩ ⟨j0, j1⟩]

/-- The step that crosses a side with a given one, on the other side of the face. -/
def across (L : T.CuspLoop) (b : Fin 4) (i : Fin (L.n + 1)) : Fin (L.n + 1) :=
  if (L.step i).2 3 = b then i + 1 else i - 1

/-- The step crosses the side opposite to `b` of the truncation triangle at `a` of `t`. -/
def Crosses (L : T.CuspLoop) (t : T.Tet) (a b : Fin 4) (i : Fin (L.n + 1)) : Prop :=
  (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ ((L.step i).2 2 = b ∨ (L.step i).2 3 = b)

/-- The steps of a side are those that cross it. -/
theorem mem_sideSteps {t : T.Tet} {σ : Perm (Fin 4)} {i : Fin (L.n + 1)} :
    i ∈ sideSteps C t (σ 0) (σ 1) (σ 2) ↔ Crosses L t (σ 0) (σ 3) i := by
  have key : ∀ π σ : Perm (Fin 4), π 0 = σ 0 →
      (π 1 = σ 1 ∨ π 1 = σ 2 ↔ π 2 = σ 3 ∨ π 3 = σ 3) := by decide +kernel
  simp only [sideSteps, List.mem_append, List.mem_reverse, mem_cornerSteps, Crosses]
  constructor
  · rintro (⟨h, h0, h1⟩ | ⟨h, h0, h1⟩)
    exacts [⟨h, h0, (key _ _ h0).1 (.inl h1)⟩, ⟨h, h0, (key _ _ h0).1 (.inr h1)⟩]
  · rintro ⟨h, h0, h1⟩
    exact ((key _ _ h0).2 h1).imp (fun h1 => ⟨h, h0, h1⟩) fun h1 => ⟨h, h0, h1⟩

/-- The hand on which the corner on `c` lies at a step that crosses a side ending there. -/
def hand (L : T.CuspLoop) (c : Fin 4) (i : Fin (L.n + 1)) : Bool :=
  if (L.step i).2 1 = c then decide (Perm.sign (L.step i).2 = 1)
  else !decide (Perm.sign (L.step i).2 = 1)

/-- Place and hand are the same seen from the next triangle. -/
theorem place_hand_succ (h : T.IsOrientedIdeal) (i : Fin (L.n + 1)) {c : Fin 4}
    (h0 : c ≠ (L.step i).2 0) (h3 : c ≠ (L.step i).2 3) :
    place C (T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 3))
        (T.gluingPerm (L.step i).1 ((L.step i).2 3) c) (i + 1) = place C ((L.step i).2 3) c i ∧
      hand L (T.gluingPerm (L.step i).1 ((L.step i).2 3) c) (i + 1) = hand L c i := by
  have hs := corner_succ_iff h L i
  have he := C.entry_succ i
  have h2 := L.gluingPerm_step_three i
  have hv := L.vertex_step_succ i
  set g := T.gluingPerm (L.step i).1 ((L.step i).2 3)
  set π := (L.step i).2 with hπ
  set π' := (L.step (i + 1)).2 with hπ'
  have key : ∀ π π' g : Perm (Fin 4), π' 0 = g (π 0) → g (π 3) = π' 2 →
      π' 1 = g (π 1) ∨ π' 1 = g (π 2) := by
    intro π π' g h0 h3
    obtain ⟨k, hk⟩ := (π.trans g).surjective (π' 1)
    fin_cases k
    · exact absurd (π'.injective (h0.trans hk)) (by decide)
    · exact .inl hk.symm
    · exact .inr hk.symm
    · exact absurd (π'.injective (h3.symm.trans hk)) (by decide)
  have hm : meet C (i + 1) (g (π 3)) = C.entry (i + 1) := by simp [meet, h2, hπ']
  have hm' : meet C i (π 3) = C.exit i := by
    simp [meet, ← hπ, π.injective.eq_iff]
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  rw [place, place, hand, hand, hm, hm', he]
  simp only [← hπ, ← hπ']
  obtain ⟨k, rfl⟩ := π.surjective c
  fin_cases k
  · exact absurd rfl h0
  · simp only [Fin.mk_one]
    rcases key π π' g hv h2 with h1 | h1
    · simp [h1, hs.1 h1.symm]
    · have hne : ¬g (π 1) = π' 1 := fun e => h12 (g.injective (e.trans h1))
      have hsg := mt hs.2 hne
      rw [if_neg (Ne.symm hne), if_neg hne, if_neg (Ne.symm hne)]
      refine ⟨by simp, ?_⟩
      rcases Int.units_eq_one_or (Perm.sign π) with e | e <;>
        rcases Int.units_eq_one_or (Perm.sign π') with e' | e' <;> simp_all
  · simp only [Fin.reduceFinMk]
    rw [if_neg h12, if_neg h12]
    rcases key π π' g hv h2 with h1 | h1
    · have hne : ¬π' 1 = g (π 2) := fun e => h12 (g.injective (h1.symm.trans e))
      simp [h1, hs.1 h1.symm]
    · have hne : ¬g (π 1) = π' 1 := fun e => h12 (g.injective (e.trans h1))
      have hsg := mt hs.2 hne
      rw [if_pos h1, if_neg hne, if_pos h1]
      refine ⟨rfl, ?_⟩
      rcases Int.units_eq_one_or (Perm.sign π) with e | e <;>
        rcases Int.units_eq_one_or (Perm.sign π') with e' | e' <;> simp_all
  · exact absurd rfl h3

/-- The step on the other side of the face crosses the glued side, leaving there when the given step
enters, and the given step is again on the other side of it. -/
theorem crosses_across {t : T.Tet} {a b : Fin 4} {i : Fin (L.n + 1)} (hi : Crosses L t a b i) :
    Crosses L (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b b) (across L b i) ∧
      ((L.step i).2 3 ≠ b → (L.step (across L b i)).2 3 = T.gluingPerm t b b) ∧
        across L (T.gluingPerm t b b) (across L b i) = i := by
  obtain ⟨rfl, rfl, hb⟩ := hi
  have h23 : ∀ i, (L.step i).2 2 ≠ (L.step i).2 3 := fun i =>
    (L.step i).2.injective.ne (by decide)
  by_cases h3 : (L.step i).2 3 = b
  · have h2 := L.gluingPerm_step_three i
    have ht := congrArg Prod.fst (L.tet_step_succ i)
    have hv := L.vertex_step_succ i
    rw [h3] at h2 ht hv
    rw [across, if_pos h3]
    refine ⟨⟨ht, hv, .inl h2.symm⟩, fun e => absurd h3 e, ?_⟩
    rw [across, if_neg, add_sub_cancel_right]
    exact fun e => h23 (i + 1) (h2.symm.trans e.symm)
  · have h2 := hb.resolve_right h3
    rw [across, if_neg h3]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
    rw [add_sub_cancel_right]
    have hn := L.tet_step_succ j
    rw [h2] at hn
    have hn' : T.neighbourSide (L.step (j + 1)).1 b = ((L.step j).1, (L.step j).2 3) := by
      have := congrArg (fun p : T.Tet × Fin 4 => T.neighbourSide p.1 p.2) hn
      rwa [T.neighbourSide_neighbourSide] at this
    have hg : T.gluingPerm (L.step (j + 1)).1 b =
        (T.gluingPerm (L.step j).1 ((L.step j).2 3)).symm := by
      have := congrArg (fun p : T.Tet × Fin 4 => T.gluingPerm p.1 p.2) hn
      rwa [T.gluingPerm_neighbourSide] at this
    have e3 : T.gluingPerm (L.step (j + 1)).1 b b = (L.step j).2 3 := by
      rw [T.gluingPerm_apply_self, hn']
    refine ⟨⟨by rw [hn'], ?_, .inr e3.symm⟩, fun _ => e3.symm, by rw [across, if_pos e3.symm]⟩
    rw [hg, L.vertex_step_succ j, Equiv.symm_apply_apply]

/-- Place and hand are the same on the two sides of a face. -/
theorem place_hand_across (h : T.IsOrientedIdeal) {t : T.Tet} {a b c : Fin 4}
    {i : Fin (L.n + 1)} (hi : Crosses L t a b i) (hca : c ≠ a) (hcb : c ≠ b) :
    place C (T.gluingPerm t b b) (T.gluingPerm t b c) (across L b i) = place C b c i ∧
      hand L (T.gluingPerm t b c) (across L b i) = hand L c i := by
  by_cases h3 : (L.step i).2 3 = b
  · obtain ⟨rfl, rfl, -⟩ := hi
    subst h3
    rw [across, if_pos rfl]
    exact place_hand_succ C h i hca hcb
  · obtain ⟨hj, he, hij⟩ := crosses_across hi
    have e3 := he h3
    set g := T.gluingPerm t b with hg
    set j := across L b i
    rw [across, if_pos e3] at hij
    have hgg : T.gluingPerm (L.step j).1 ((L.step j).2 3) = g.symm := by
      rw [hj.1, e3, hg, T.gluingPerm_apply_self]
      exact T.gluingPerm_neighbourSide t b
    have := place_hand_succ C h j (c := g c)
      (by rw [hj.2.1]; exact g.injective.ne hca) (by rw [e3]; exact g.injective.ne hcb)
    rw [hgg, e3, hij, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- **The steps that cross a side are the same, in the same order, seen from the next triangle.** -/
theorem sideSteps_glue (h : T.IsOrientedIdeal) (t : T.Tet) (σ : Perm (Fin 4)) :
    sideSteps C (T.neighbourSide t (σ 3)).1 (T.gluingPerm t (σ 3) (σ 0))
        (T.gluingPerm t (σ 3) (σ 1)) (T.gluingPerm t (σ 3) (σ 2)) =
      (sideSteps C t (σ 0) (σ 1) (σ 2)).map (across L (σ 3)) := by
  set g := T.gluingPerm t (σ 3) with hg
  set t' := (T.neighbourSide t (σ 3)).1 with ht'
  have h1 := pairwise_place C t' (σ.trans g)
  have h2 : ((sideSteps C t (σ 0) (σ 1) (σ 2)).map (across L (σ 3))).Pairwise fun i j =>
      place C (g (σ 3)) (g (σ 1)) i < place C (g (σ 3)) (g (σ 1)) j := by
    refine List.pairwise_map.2 ((pairwise_place C t σ).imp_of_mem fun {i j} hi hj hlt => ?_)
    have key : ∀ {i}, i ∈ sideSteps C t (σ 0) (σ 1) (σ 2) →
        place C (g (σ 3)) (g (σ 1)) (across L (σ 3) i) = place C (σ 3) (σ 1) i := fun hi =>
      (place_hand_across C h ((mem_sideSteps C).1 hi) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide))).1
    rwa [key hi, key hj]
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab hba.not_gt) h1 h2
    ((List.perm_ext_iff_of_nodup (h1.imp fun hlt he => ?_) (h2.imp fun hlt he => ?_)).2 fun x => ?_)
  · exact absurd hlt (by rw [he]; exact lt_irrefl _)
  · exact absurd hlt (by rw [he]; exact lt_irrefl _)
  · refine (mem_sideSteps C (σ := σ.trans g)).trans ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨hy, -, hxy⟩ := crosses_across hx
      have hn : (t', (σ.trans g) 3) = T.neighbourSide t (σ 3) :=
        Prod.ext rfl (T.gluingPerm_apply_self t (σ 3))
      have hn' : T.neighbourSide t' ((σ.trans g) 3) = (t, σ 3) :=
        (congrArg (fun p : T.Tet × Fin 4 => T.neighbourSide p.1 p.2) hn).trans
          (T.neighbourSide_neighbourSide t (σ 3))
      have hg' : T.gluingPerm t' ((σ.trans g) 3) = g.symm :=
        (congrArg (fun p : T.Tet × Fin 4 => T.gluingPerm p.1 p.2) hn).trans
          (T.gluingPerm_neighbourSide t (σ 3))
      rw [hn', hg'] at hy
      rw [hg'] at hxy
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hy hxy
      exact List.mem_map.2 ⟨_, (mem_sideSteps C).2 hy, hxy⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (crosses_across ((mem_sideSteps C).1 hi)).1

/-- The directions of the steps at a corner, from the corner outwards. -/
def stepArcs (t : T.Tet) (a c : Fin 4) : List Bool :=
  (cornerSteps C t a c).map fun i => decide (Perm.sign (L.step i).2 = 1)

/-- The crossings of a side are the hands of the steps that cross it. -/
theorem fromCorner_stepArcs (t : T.Tet) {a c d : Fin 4} (hcd : c ≠ d) :
    fromCorner not (stepArcs C) t a c d = (sideSteps C t a c d).map (hand L c) := by
  rw [fromCorner, sideSteps, List.map_append, stepArcs, stepArcs, ← List.map_reverse, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [hand, if_pos ((mem_cornerSteps C).1 hi).2.2]
  · refine List.map_congr_left fun i hi => ?_
    rw [hand, if_neg (((mem_cornerSteps C).1 (List.mem_reverse.1 hi)).2.2 ▸ hcd.symm)]
    rfl

/-- The directions of the steps fit along the glued sides. -/
theorem isFitted_stepArcs (h : T.IsOrientedIdeal) : IsFitted not (stepArcs C) := by
  have exists_ordering : ∀ a b c d : Fin 4, a ≠ b → c ≠ b → d ≠ b → a ≠ c → a ≠ d → c ≠ d →
      ∃ σ : Perm (Fin 4), σ 0 = a ∧ σ 1 = c ∧ σ 2 = d ∧ σ 3 = b := by decide +kernel
  intro t b a c d hab hcb hdb hac had hcd
  obtain ⟨σ, rfl, rfl, rfl, rfl⟩ := exists_ordering a b c d hab hcb hdb hac had hcd
  rw [fromCorner_stepArcs C t hcd,
    fromCorner_stepArcs C _ ((T.gluingPerm t (σ 3)).injective.ne hcd), sideSteps_glue C h,
    List.map_map]
  exact List.map_congr_left fun i hi =>
    (place_hand_across C h ((mem_sideSteps C).1 hi) hac.symm hcb).2

/-- The multicurve of a simple curve. -/
def multicurve (h : T.IsOrientedIdeal) : T.NormalMulticurve :=
  (isFitted_stepArcs C h).toMulticurve h fun t a => by
    rw [stepArcs, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    rintro i hi
    obtain ⟨-, h0, h1⟩ := (mem_cornerSteps C).1 hi
    exact absurd ((L.step i).2.injective (h0.trans h1.symm)) (by decide)

/-- The position of a step at its corner. -/
def position (i : Fin (L.n + 1)) : ℕ :=
  (cornerSteps C (L.step i).1 ((L.step i).2 0) ((L.step i).2 1)).idxOf i

/-- A corner has as many arcs as steps. -/
theorem length_stepArcs (t : T.Tet) (a c : Fin 4) :
    (stepArcs C t a c).length = (cornerSteps C t a c).length :=
  List.length_map _

/-- The steps at a corner have the positions there. -/
theorem map_position (t : T.Tet) (a c : Fin 4) :
    (cornerSteps C t a c).map (fun i => ((L.step i).2 1, position C i)) =
      (List.range (stepArcs C t a c).length).map fun k => (c, k) := by
  refine List.ext_getElem (by simp [length_stepArcs]) fun k hk _ => ?_
  simp only [List.length_map] at hk
  simp only [List.getElem_map, List.getElem_range]
  obtain ⟨h, h0, h1⟩ := (mem_cornerSteps C).1 (List.getElem_mem hk)
  rw [position, h, h0, h1, (nodup_cornerSteps C t a c).idxOf_getElem]

/-- The arcs that cross a side, by the steps that cross it. -/
theorem crossingArcs_multicurve (h : T.IsOrientedIdeal) (t : T.Tet) (π : Perm (Fin 4)) :
    (multicurve C h).crossingArcs t π =
      (sideSteps C t (π 0) (π 2) (π 3)).map fun i => ((L.step i).2 1, position C i) := by
  rw [sideSteps, List.map_append, List.map_reverse, map_position, map_position]
  rfl

/-- A step is joined to the step on the other side of a face that it crosses. -/
theorem arcLink_across (h : T.IsOrientedIdeal) {a : Fin 4} {f : T.Face} {i : Fin (L.n + 1)}
    (hi : Crosses L (T.side (f, false)).1 a (T.side (f, false)).2 i) :
    (multicurve C h).ArcLink (SpineCalculus.stepArc L (position C) i)
      (SpineCalculus.stepArc L (position C) (across L (T.side (f, false)).2 i)) := by
  have hi' := (crosses_across hi).1
  rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at hi'
  have hab : a ≠ (T.side (f, false)).2 := by
    obtain ⟨-, rfl, hb | hb⟩ := hi <;> rw [← hb] <;> exact (L.step i).2.injective.ne (by decide)
  obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a _ hab
  refine ⟨f, π, hπ, hb, hi.1, hi.2.1, hi'.1, hi'.2.1, ?_⟩
  have hs := sideSteps_glue C h (T.side (f, false)).1 (π * turnCycle)
  simp only [Perm.mul_apply, turnCycle_zero, turnCycle_one, turnCycle_two, turnCycle_three, hb,
    T.neighbourSide_side_false, T.gluingPerm_side_false] at hs
  have hmem := (mem_sideSteps C (σ := π * turnCycle) (i := i) (t := (T.side (f, false)).1)).2
    (by simpa [Perm.mul_apply, hb] using hi)
  simp only [Perm.mul_apply, turnCycle_zero, turnCycle_one, turnCycle_two] at hmem
  have hrev : ∀ t a c d, (sideSteps C t a d c).reverse = sideSteps C t a c d := fun t a c d => by
    simp [sideSteps]
  rw [crossingArcs_multicurve, crossingArcs_multicurve, ← List.map_reverse]
  simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide, swap_apply_left,
    swap_apply_right]
  rw [hrev, hs, List.map_map, List.zip_map']
  exact List.mem_map.2 ⟨i, hmem, rfl⟩

/-- The steps are the arcs of the multicurve, with their directions, each joined to the next. -/
theorem multicurve_steps (h : T.IsOrientedIdeal) :
    Set.BijOn (SpineCalculus.stepArc L (position C)) Set.univ
        {x | x.2.2.2 < ((multicurve C h).arcs x.1 x.2.1 x.2.2.1).length} ∧
      ∀ i, ((multicurve C h).arcs (L.step i).1 ((L.step i).2 0) ((L.step i).2 1))[position C i]? =
          some (decide (Perm.sign (L.step i).2 = 1)) ∧
        ((multicurve C h).ArcLink (SpineCalculus.stepArc L (position C) i)
            (SpineCalculus.stepArc L (position C) (i + 1)) ∨
          (multicurve C h).ArcLink (SpineCalculus.stepArc L (position C) (i + 1))
            (SpineCalculus.stepArc L (position C) i)) := by
  have hpos : ∀ i, ∃ hi : position C i <
      (cornerSteps C (L.step i).1 ((L.step i).2 0) ((L.step i).2 1)).length,
      (cornerSteps C (L.step i).1 ((L.step i).2 0) ((L.step i).2 1))[position C i] = i := fun i =>
    ⟨List.idxOf_lt_length_iff.2 ((mem_cornerSteps C).2 ⟨rfl, rfl, rfl⟩), List.getElem_idxOf _⟩
  refine ⟨⟨fun i _ => ?_, fun i _ j _ hij => ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · show position C i < (stepArcs C _ _ _).length
    rw [length_stepArcs]
    exact (hpos i).1
  · obtain ⟨hi, ei⟩ := hpos i
    obtain ⟨hj, ej⟩ := hpos j
    simp only [SpineCalculus.stepArc, Prod.mk.injEq] at hij
    obtain ⟨h1, h2, h3, h4⟩ := hij
    rw [← ei, ← ej]
    simp only [h1, h2, h3, h4]
  · rintro ⟨t, a, c, k⟩ hk
    replace hk : k < (cornerSteps C t a c).length := by
      rw [← length_stepArcs]
      exact hk
    obtain ⟨h1, h2, h3⟩ := (mem_cornerSteps C).1 (List.getElem_mem hk)
    refine ⟨(cornerSteps C t a c)[k], Set.mem_univ _, ?_⟩
    simp only [SpineCalculus.stepArc, position, h1, h2, h3,
      (nodup_cornerSteps C t a c).idxOf_getElem]
  · obtain ⟨hi, ei⟩ := hpos i
    show (stepArcs C _ _ _)[position C i]? = _
    rw [stepArcs, List.getElem?_map, List.getElem?_eq_getElem hi, ei]
    rfl
  · obtain ⟨f, β, hf⟩ := T.exists_side_eq ((L.step i).1, (L.step i).2 3)
    have hc : Crosses L (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) i := ⟨rfl, rfl, .inr rfl⟩
    have e : across L ((L.step i).2 3) i = i + 1 := if_pos rfl
    cases β
    · left
      have := arcLink_across C h (f := f) (i := i) (a := (L.step i).2 0) (by rwa [hf])
      rwa [hf, e] at this
    · right
      obtain ⟨h1, -, h2⟩ := crosses_across hc
      rw [e] at h1 h2
      have hn := T.neighbourSide_side_true f
      rw [hf] at hn
      have hg : T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 3) =
          (T.side (f, false)).2 := by
        rw [T.gluingPerm_apply_self]
        exact congrArg Prod.snd hn
      rw [show (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 = (T.side (f, false)).1 from
        congrArg Prod.fst hn, hg] at h1
      have := arcLink_across C h h1
      rwa [← hg, h2] at this

/-- **Loops with a simple curve are simple**: their steps are the arcs of a normal multicurve, each
joined to the next. -/
theorem isSimpleLoop_of_isSimpleRealization (h : T.IsOrientedIdeal) {x : M} {γ : Path x x}
    (hγ : L.IsSimpleRealization γ) : SpineCalculus.IsSimpleLoop L :=
  let ⟨C⟩ := hγ.nonempty_simpleCurve
  ⟨multicurve C h, position C, multicurve_steps C h⟩

end ComparisonTheorems.PeripheralEquation

end
