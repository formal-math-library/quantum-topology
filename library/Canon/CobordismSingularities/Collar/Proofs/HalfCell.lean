import Canon.CobordismSingularities.Collar.Proofs.Front
import Canon.CobordismSingularities.Collar.Proofs.EndCell

/-!
# The standard half cell

The cone of the bent height, thickened by `c` looped directions, is an arrow out of the unit of
the `c`-fold looping of the bordisms with free boundary of dimension `m + 1` in `c + (m + 1)`
directions, at the start of the straight path of thickened cells.  The end of the cell is the
standard end, the included point framed by the directions from `c` on, the radial one last.

## Main definitions

* `CobordismSingularities.Collar.halfTuple`: the thickened cells of the straight path.
* `CobordismSingularities.Collar.halfCell`: the half cell.
* `CobordismSingularities.Collar.endCell`: the standard end as a framed bordism.

## Main results

* `CobordismSingularities.Collar.isTrivialOn_halfTuple`: looped faces and start are trivial.
* `CobordismSingularities.Collar.targetHom_halfCell`: the end is the included standard end.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord
open CobordismProgram CobordismProgram.Fold
open CobordismSingularities.Test

noncomputable section

namespace CobordismSingularities.Collar

variable {m c d l l' : ℕ}

/-- The interval shapes of a cone: two intervals in the first direction, units after it. -/
def cellShape (l a k : ℕ) : IntSimplex k l :=
  if a = 0 then gapIntervals k l else IntSimplex.unitFamily k l

/-- The interval shapes of the end of a cone: the upper interval, then units. -/
def endShape (a k : ℕ) : IntSimplex k 0 :=
  if a = 0 then upperInterval k else IntSimplex.unitFamily k 0

/-- The intervals of the straight path have the shapes of a cone. -/
theorem pathIntervals_eq_cellShape (n l : ℕ) :
    pathIntervals n l = fun i : Fin (n + 1) => cellShape l i (arrowIndex n i).len := by
  funext i
  induction i using Fin.cases with
  | zero =>
    refine IntSimplex.ext (funext fun j => funext fun _ => ?_) (funext fun j => funext fun _ => ?_)
    all_goals
      change Fin 2 at j
      fin_cases j <;> rfl
  | succ i => rfl

/-- The intervals of a cell of the straight path are the shapes of a cone. -/
theorem conePathTuple_intervals (w : Fin (l + 1) → ℝ) :
    (conePathTuple m isConeHeight_bendHeight w).1.1.1 =
      fun i : Fin (m + 1) => cellShape l i (arrowIndex m i).len :=
  pathIntervals_eq_cellShape m l

/-- The first `c` indices of a `c`-morphism are positive. -/
theorem morphismIndex_len_pos {c : ℕ} (i : Fin d) (h : (i : ℕ) < c) :
    0 < (morphismIndex d c i).len := by
  rw [morphismIndex_of_lt h]
  exact Nat.one_pos

/-- From the direction `c` on, the indices of a `(c + 1)`-morphism are those of an arrow. -/
theorem morphismIndex_len_eq_arrowIndex (i : Fin (m + 1)) (j : Fin d) (h : (j : ℕ) = c + i) :
    (morphismIndex d (c + 1) j).len = (arrowIndex m i).len := by
  induction i using Fin.cases with
  | zero => rw [morphismIndex_of_lt (by simp at h; omega)]; rfl
  | succ i => rw [morphismIndex_of_le (by simp at h; omega)]; rfl

/-- The thickened cell of the straight path from the cone to the half-interval at given
weights. -/
def halfTuple (hd : c + (m + 1) = d) (w : Fin (l + 1) → ℝ) :
    StableFrBdryTuple m d 1 (fun i => (morphismIndex d (c + 1) i).len) l :=
  frontFrBdry (J := cellShape l) hd (fun i hi => morphismIndex_len_pos i (Nat.lt_succ_of_lt hi))
    morphismIndex_len_eq_arrowIndex (conePathTuple m isConeHeight_bendHeight w)
    (conePathTuple_intervals w)

/-- The standard half cell. -/
def halfCell (hd : c + (m + 1) = d) :
    (((PBordFrBdryGamma m d).obj (1 : ℕ)).obj (op (morphismIndex d (c + 1)))) _⦋0⦌ :=
  halfTuple hd fun _ => 0

/-- The intervals of a thickened cell: gaps in the first `c` directions, then those of a cone. -/
theorem halfTuple_intervals (hd : c + (m + 1) = d) (w : Fin (l + 1) → ℝ) :
    (halfTuple hd w).1.1.1 =
      frontIntervals (cellShape l) c fun i => (morphismIndex d (c + 1) i).len :=
  rfl

/-- Over a morphism into the boundary of the looping or the start the thickened path is empty. -/
theorem reindex_halfTuple_graph_eq_empty (hd : c + (m + 1) = d) (w : Fin (l + 1) → ℝ)
    ⦃K : Fin d → SimplexCategory⦄ (φ : K ⟶ morphismIndex d (c + 1))
    (h : (UnitPart.outOfUnit ⟨c, by omega⟩ (morphismIndex d (c + 1))).Mem φ) (β : Fin 1) :
    ((halfTuple hd w).reindex fun i => (φ i).toOrderHom).1.1.2 β = ∅ := by
  show frontGraph hd '' _ ∩ _ = ∅
  rcases h with ⟨i, hi, a, ha⟩ | h
  · exact image_frontGraph_inter_face hd (cellShape l) (fun i => (φ i).toOrderHom) hi ha _
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨z, ⟨hz, h0⟩, rfl⟩, hbox⟩
    have hi : ((⟨c, by omega⟩ : Fin d) : ℕ) = c + ((0 : Fin (m + 1)) : ℕ) := by simp
    have hb := (hbox ⟨c, by omega⟩).2
    simp only [halfTuple_intervals, frontGraph, frontTimes_of_eq hd (1 / 2) z.1.1.2.1 hi,
      frontIntervals_of_eq (cellShape l) _ hi, IntSimplex.reindex, h] at hb
    have hb' : z.1.1.2.1 0 < 1 / 4 := by simpa [cellShape, gapIntervals] using hb
    linarith [Looping.half_le_of_mem_conePath isConeHeight_bendHeight w hz h0]

/-- **The thickened path is trivial on the boundary and start of the looping.** -/
theorem isTrivialOn_halfTuple (hd : c + (m + 1) = d) (w : Fin (0 + 1) → ℝ) :
    (UnitPart.outOfUnit ⟨c, by omega⟩ (morphismIndex d (c + 1))).IsTrivialOn
      (A := PBordFrBdryGamma m d) (halfTuple hd w) := by
  intro K φ hφ
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
  refine Eq.trans (b := ∅) (Set.eq_empty_of_forall_notMem fun z hz => ?_)
    (reindex_halfTuple_graph_eq_empty hd w φ hφ j).symm
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
  exact (reindex_halfTuple_graph_eq_empty hd w φ hφ β).subset hz'

/-! ### The end -/

/-- The intervals of the end of the unlooped cone have the shapes of an end. -/
theorem coneEnd_intervals (m : ℕ) :
    (Looping.coneEnd m).1.1 = fun i : Fin (m + 1) => endShape i 0 := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- The end of the unlooped cone is the standard end. -/
theorem coneEnd_graph_endShape (β : Fin 1) :
    (Looping.coneEnd m).1.2 β =
      standardEnd (boxFamily fun i : Fin (m + 1) => endShape i 0) 0 m := by
  obtain rfl : β = 0 := Subsingleton.elim _ _
  rw [coneEnd_graph, ← boxFamily_coneEndIntervals, ← coneEnd_intervals]
  rfl

/-- Over the upper interval the cone is the included end of it. -/
theorem coneVertex_inter_end (β : Fin 1) :
    (coneVertex m isConeHeight_bendHeight).1.1.2 β ∩
        {z | z.1.1.2 ∈ boxFamily fun i : Fin (m + 1) => endShape i 0} =
      GraphInf.shift 1 '' (Looping.coneEnd m).1.2 β := by
  rw [← coneEnd_intervals]
  exact congrArg (fun p : StableFrBdryTuple m (m + 1) 1 (fun i => (zeroIndex (m + 1) i).len) 0 =>
    p.1.1.2 β) (Looping.map_coneTargetHom_coneVertex m)

/-- From the direction `c` on, the indices of a `c`-morphism are zero. -/
theorem morphismIndex_len_eq_zero (_ : Fin (m + 1)) (j : Fin d) {a : ℕ} (h : (j : ℕ) = c + a) :
    (morphismIndex d c j).len = 0 := by
  rw [morphismIndex_of_le (by omega), SimplexCategory.len_mk]

/-- The standard end in `c` looped directions, as a framed bordism. -/
def endCell (hd : c + (m + 1) = d) :
    (((PBordFrGamma (m + 1) d).obj (1 : ℕ)).obj (op (morphismIndex d c))) _⦋0⦌ :=
  frontPlain (J := endShape) hd morphismIndex_len_pos (K := fun _ => 0)
    (fun i j h => morphismIndex_len_eq_zero i j h) (Looping.coneEnd m) (coneEnd_intervals m)

/-- The intervals of the end are those of a link. -/
theorem endCell_intervals (hd : c + (m + 1) = d) :
    (endCell hd).1.1 = linkIntervals d c := by
  funext i
  change frontIntervals endShape c (fun j : Fin d => (morphismIndex d c j).len) i = _
  simp only [frontIntervals, linkIntervals, endShape]
  split_ifs <;> first | rfl | omega

/-- Thickened standard ends are standard ends. -/
theorem image_frontGraph_standardEnd (hd : c + (m + 1) = d) {J : ℕ → ∀ k, IntSimplex k 0}
    {k : Fin d → ℕ} {K : Fin (m + 1) → ℕ} (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i)
    (hK : ∀ (i : Fin (m + 1)) (j : Fin d), (j : ℕ) = c + i → k j = K i) :
    frontGraph hd '' standardEnd (boxFamily fun i : Fin (m + 1) => J i (K i)) 0 m =
      standardEnd (boxFamily (frontIntervals J c k)) c m := by
  induction c generalizing d with
  | zero =>
    obtain rfl : d = m + 1 := by omega
    obtain rfl : k = K := funext fun i => hK i i (by simp)
    rw [frontGraph_zero, Set.image_id, frontIntervals_zero]
  | succ c ih =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨c + (m + 1), by omega⟩
    rw [frontGraph_succ (c := c) (d := e) (by omega) hd, Set.image_comp,
      ih (by omega) (k := fun i => k i.succ) (fun i hi => hk i.succ (by simpa using hi))
        (fun i j hj => hK i j.succ (by simp; omega)),
      image_thickenGraph_standardEnd (hk 0 (by simp)), ← frontIntervals_succ]

/-- The graph of the end is the standard end over the intervals of a link. -/
theorem endCell_graph (hd : c + (m + 1) = d) (β : Fin 1) :
    (endCell hd).1.2 β = standardEnd (boxFamily (linkIntervals d c)) c m := by
  show frontGraph hd '' _ = _
  rw [coneEnd_graph_endShape, image_frontGraph_standardEnd hd (J := endShape) (K := fun _ => 0)
    (k := fun i => (morphismIndex d c i).len) morphismIndex_len_pos
    (fun i j h => morphismIndex_len_eq_zero i j h), ← endCell_intervals hd]
  rfl

/-- Restricted along the inclusion of targets the intervals of a half cell are those of the
end. -/
theorem reindex_targetHom_intervals (hd : c + (m + 1) = d) :
    (fun i => ((halfTuple (l := 0) hd fun _ => 0).1.1.1 i).reindex
      (targetHom ⟨c, by omega⟩ i).toOrderHom) =
      frontIntervals endShape c fun i => (morphismIndex d c i).len := by
  have hcd : c < d := by omega
  funext i
  have hval : (i : ℕ) ≠ c → ∀ x : Fin ((morphismIndex d c i).len + 1),
      ((targetHom (⟨c, by omega⟩ : Fin d) i).toOrderHom x).val = x.val :=
    fun hne x => targetHom_ne_val (i := (⟨c, by omega⟩ : Fin d)) (d := i)
      (fun e => hne (congrArg Fin.val e)) x
  rcases lt_trichotomy (i : ℕ) c with hi | hi | hi
  · rw [halfTuple_intervals, frontIntervals_of_lt _ _ hi, frontIntervals_of_lt _ _ hi]
    exact reindex_gapIntervals _ fun j => by rw [hval hi.ne]
  · have hi0 : (i : ℕ) = c + 0 := hi
    obtain rfl : i = ⟨c, hcd⟩ := Fin.ext hi
    rw [halfTuple_intervals, frontIntervals_of_eq _ _ hi0, frontIntervals_of_eq _ _ hi0]
    refine IntSimplex.ext (funext fun j => funext fun _ => ?_) (funext fun j => funext fun _ => ?_)
    · exact if_neg (by rw [targetHom_self_val]; exact one_ne_zero)
    · exact if_neg (by rw [targetHom_self_val]; exact one_ne_zero)
  · have hi0 : (i : ℕ) = c + (i - c) := by omega
    rw [halfTuple_intervals, frontIntervals_of_eq _ _ hi0, frontIntervals_of_eq _ _ hi0]
    simp only [cellShape, endShape, if_neg (show (i : ℕ) - c ≠ 0 by omega)]
    rfl

/-- **The end of the half cell is the included standard end.** -/
theorem map_targetHom_halfCell (hd : c + (m + 1) = d) :
    (halfTuple (l := 0) hd fun _ => 0).reindex
        (fun i => (targetHom ⟨c, by omega⟩ i).toOrderHom) = (endCell hd).toFrBdry := by
  refine Subtype.ext (Subtype.ext (Prod.ext (reindex_targetHom_intervals hd) (funext fun β => ?_)))
  show frontGraph hd '' (coneVertex m isConeHeight_bendHeight).1.1.2 β ∩
      {z | z.1.1.2 ∈ boxFamily fun i => ((halfTuple (l := 0) hd fun _ => 0).1.1.1 i).reindex
        (targetHom ⟨c, by omega⟩ i).toOrderHom} =
    GraphInf.shift 1 '' (frontGraph hd '' (Looping.coneEnd m).1.2 β)
  rw [reindex_targetHom_intervals, image_frontGraph_inter_box hd (J := endShape) (K := fun _ => 0)
      morphismIndex_len_pos (fun i j h => morphismIndex_len_eq_zero i j h),
    coneVertex_inter_end, Set.image_image, Set.image_image]
  rfl

/-- **The target of the half cell is the included end**, at the index of the looped objects. -/
theorem targetHom_halfCell (hd : c + (m + 1) = d) :
    (((PBordFrBdryGamma m d).obj (1 : ℕ)).map (targetHom ⟨c, by omega⟩).op).app (op ⦋0⦌)
        (halfCell hd) =
      (((PBordFrBdryGamma.inclusion m d).app (1 : ℕ)).app (op (morphismIndex d c))).app (op ⦋0⦌)
        (endCell hd) :=
  map_targetHom_halfCell hd

/-- The end is trivial on the boundary of the looping. -/
theorem isTrivialOn_endCell (hd : c + (m + 1) = d) :
    (UnitPart.looped c (morphismIndex d c)).IsTrivialOn (A := PBordFrGamma (m + 1) d)
      (endCell hd) := by
  rintro K φ ⟨i, hi, a, ha⟩
  have h : ∀ β, ((endCell hd).reindex fun i => (φ i).toOrderHom).1.2 β = ∅ := fun β =>
    image_frontGraph_inter_face hd endShape (fun i => (φ i).toOrderHom) hi ha _
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  refine Eq.trans (b := ∅) (Set.eq_empty_of_forall_notMem fun z hz => ?_) (h j).symm
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
  exact (h β).subset hz'

end CobordismSingularities.Collar
