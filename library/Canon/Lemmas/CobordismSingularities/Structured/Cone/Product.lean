import Canon.CobordismSingularities.Structured.Evaluation
import Canon.Lemmas.CobordismSingularities.Structured.Cone.HalfInterval
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Smoothing
import Canon.Lemmas.CobordismSingularities.Structured.ProductOperations
import Canon.Lemmas.CobordismSingularities.Structured.ProductTop

/-!
# The cone on a link is the half-interval times the link

The half-interval times the link at a label, moved by its smoothing at the standard frame, has
the strata and walls of the cone on the link.

## Main results

* `CobordismSingularities.SingularityDatum.productStratum_halfCone`,
  `CobordismSingularities.SingularityDatum.productTop_halfCone`: the strata agree.
* `CobordismSingularities.SingularityDatum.productWall_halfCone`,
  `CobordismSingularities.SingularityDatum.productTopWall_halfCone`: the walls agree.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

section Times

variable {n k : ℕ}

/-- The box of the intervals of a cone is the unit cube. -/
theorem mem_boxFamily_coneIntervals {q : (Fin n → ℝ) × ExtSimplex 0} :
    q ∈ boxFamily (coneIntervals n k) ↔ ∀ i, 0 < q.1 i ∧ q.1 i < 1 :=
  forall_congr' fun i => by
    rw [(SingularityDatum.coneIntervals_span i q.2).1,
      (SingularityDatum.coneIntervals_span i q.2).2]

/-- The box of the intervals of a link: the unit interval but in the radial direction, where it
is `(3/4, 1)`. -/
theorem mem_boxFamily_linkIntervals_iff {q : (Fin n → ℝ) × ExtSimplex 0} :
    q ∈ boxFamily (linkIntervals n k) ↔
      ∀ i : Fin n, (if (i : ℕ) = k then 3 / 4 else 0) < q.1 i ∧ q.1 i < 1 := by
  refine forall_congr' fun i => ?_
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have hlen : (morphismIndex n k i).len = 1 := by rw [morphismIndex_of_lt h]
    simp [linkIntervals, h, h.ne, endIntervals, hlen]
  · simp [linkIntervals, h, upperInterval]
  · simp [linkIntervals, h.not_gt, h.ne', IntSimplex.unitFamily]

/-- Changing the first of the last times changes the time in the direction `k`. -/
theorem lastTimes_update (hk : k < n) (c : ℝ) (t : Fin (n - (k + 1) + 1) → ℝ) (a : ℝ) :
    lastTimes n k c (Function.update t 0 a) = Function.update (lastTimes n k c t) ⟨k, hk⟩ a := by
  funext i
  by_cases hi : (i : ℕ) = k
  · obtain rfl : i = ⟨k, hk⟩ := Fin.ext hi
    simp [lastTimes, Function.update_apply]
  · rw [Function.update_of_ne fun h => hi (congrArg Fin.val h)]
    unfold lastTimes
    split
    · rfl
    · rw [Function.update_of_ne fun h => hi ?_]
      have := congrArg Fin.val h
      simp only [Fin.val_zero] at this
      omega

/-- The time in the direction `k` is the first of the last times. -/
theorem lastTimes_self (hk : k < n) (c : ℝ) (t : Fin (n - (k + 1) + 1) → ℝ) :
    lastTimes n k c t ⟨k, hk⟩ = t 0 := by
  simp [lastTimes]

/-- Times with the value `c` in the first directions are completed last times. -/
theorem lastTimes_tail (h : k + (n - (k + 1) + 1) = n) {c : ℝ} {T : Fin n → ℝ}
    (hT : ∀ i : Fin n, (i : ℕ) < k → T i = c) :
    lastTimes n k c (fun p => T (lastDirection h p)) = T := by
  funext i
  unfold lastTimes
  split_ifs with hi
  · exact (hT i hi).symm
  · exact congrArg T (Fin.ext (show k + ((i : ℕ) - k) = i by omega))

/-- The vector at which a link is read, as completed last components. -/
theorem linkDirection_eq_lastTimes (w : Fin (n - (k + 1) + 1) → ℝ) :
    linkDirection n k (w 0) (WithLp.toLp 2 fun p : Fin (n - (k + 1)) => w p.succ) =
      lastTimes n k 0 w := by
  funext i
  unfold linkDirection lastTimes
  split_ifs with h1 h2 h3 h4 <;> first | omega | rfl | skip
  · exact congrArg w (Fin.ext (show (i : ℕ) - (k + 1) + 1 = (i : ℕ) - k by omega))
  · exact congrArg w (Fin.ext (show 0 = (i : ℕ) - k by omega))

/-- The completed times lie in the box of a link when the last ones lie in that of the link of
the half-interval. -/
theorem lastTimes_mem_boxFamily_linkIntervals_iff (h : k + (n - (k + 1) + 1) = n)
    {t : (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex 0} :
    ((lastTimes n k (1 / 2) t.1, t.2) : (Fin n → ℝ) × ExtSimplex 0) ∈
        boxFamily (linkIntervals n k) ↔
      t ∈ boxFamily (linkIntervals (n - (k + 1) + 1) 0) := by
  simp only [mem_boxFamily_linkIntervals_iff]
  constructor
  · intro ht p
    have hp := ht (lastDirection h p)
    rw [lastTimes_lastDirection h] at hp
    simpa [lastDirection] using hp
  · intro ht i
    unfold lastTimes
    by_cases hi : (i : ℕ) < k
    · rw [if_pos hi, if_neg hi.ne]
      norm_num
    · have hp := ht ⟨(i : ℕ) - k, by omega⟩
      rw [if_neg hi]
      dsimp only at hp
      split_ifs at hp ⊢ <;> omega

/-- The completed times lie in the box of a cone when the last ones lie in that of the cone of
the half-interval. -/
theorem lastTimes_mem_boxFamily_coneIntervals (h : k + (n - (k + 1) + 1) = n)
    {t : (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex 0} :
    ((lastTimes n k (1 / 2) t.1, t.2) : (Fin n → ℝ) × ExtSimplex 0) ∈
        boxFamily (coneIntervals n k) ↔
      t ∈ boxFamily (coneIntervals (n - (k + 1) + 1) 0) := by
  simp only [mem_boxFamily_coneIntervals]
  constructor
  · intro ht p
    simpa only [lastTimes_lastDirection h] using ht (lastDirection h p)
  · intro ht i
    unfold lastTimes
    split_ifs
    · norm_num
    · exact ht _

/-- Nothing at the slots is nothing. -/
theorem bodySlotEmb_zero (k : ℕ) : bodySlotEmb k 0 = 0 := by
  funext p
  unfold bodySlotEmb
  classical
  rw [Function.extend_def]
  split <;> rfl

/-- Nothing at the slots of a wall is nothing. -/
theorem wallSlotEmb_zero (k : ℕ) : wallSlotEmb k 0 = 0 := by
  have h : shiftInf 0 (0 : ℕ → ℝ) = 0 := funext fun p => by cases p <;> rfl
  conv_lhs => rw [← h]
  rw [wallSlotEmb_shiftInf, bodySlotEmb_zero, h]

/-- The bent segment at the slots plus a moved point of a link is the bent point. -/
theorem wallSlotEmb_shiftInf_zero_add (k : ℕ) (c : ℝ) (p : ℕ → ℝ) :
    wallSlotEmb k (shiftInf c 0) + shiftInf 0 p = shiftInf c p := by
  rw [StructuredSingularityDatum.wallSlotEmb_shiftInf_add, bodySlotEmb_zero, zero_add]

/-- A point of the bent segment times a moved point of a link is the bent point of the link. -/
theorem productVector_bendPoint {F F' : Type} {B B' : Type} {E : B → Type} {E' : B' → Type}
    (hk : k < n) (s : ℝ) (t : (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex 0)
    (w : Fin (n - (k + 1) + 1) → ℝ) (p : PointVector) (v : TotalSpace F E)
    (v' : TotalSpace F' E') :
    productVector (n := n) (k := k) (wallSlotEmb k)
        (bendPoint 0 s ((((0 : ℕ → ℝ), t), ((0 : ℕ → ℝ), w)), v)).1
        (shiftInf 0 p.1, shiftInf 0 p.2) =
      (bendPoint ⟨k, hk⟩ s
        (((p.1, (lastTimes n k (1 / 2) t.1, t.2)), (p.2, lastTimes n k 0 w)), v')).1 := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)
  · exact wallSlotEmb_shiftInf_zero_add k _ _
  · exact lastTimes_update hk _ _ _
  · refine (wallSlotEmb_shiftInf_zero_add k _ _).trans ?_
    exact congrArg (fun a => shiftInf ((1 - deriv coneRise s) * a) p.2)
      (lastTimes_self hk 0 w).symm
  · refine (lastTimes_update hk 0 w _).trans ?_
    exact congrArg (Function.update (lastTimes n k 0 w) (⟨k, hk⟩ : Fin n))
      (congrArg (deriv coneRise s * ·) (lastTimes_self hk 0 w).symm)

end Times

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1))) (β : Fin 1)

/-- The standard frame reads frame coordinates as they are. -/
theorem labelFrame_repr_symm (v : EuclideanSpace ℝ (Fin (n - (k + 1)))) :
    (X.labelFrame x).basis.repr.symm v = v :=
  rfl

/-- The stratum `j` of the half-interval times the moved link is that of the cone. -/
theorem productStratum_halfCone (j : Fin (k + 1)) :
    X.toStructured.productStratum (fun _ => X.labelFrame x) (X.linkSmoothing x) (wallSlotEmb k)
        (shiftInf 0)
        ((halfIntervalEnd (n - (k + 1))).datum.coneGraphs
          (halfIntervalEnd (n - (k + 1))).singularLabel (0 : Fin 1).castSucc β) j =
      X.coneGraphs x j.castSucc β := by
  have hL := X.isLink (Fin.last k) x
  have he := X.toStructured.length_eq
  rw [X.coneGraphs_castSucc x j β]
  ext z
  constructor
  · rintro ⟨zN, hN, e, p, ⟨-, hp⟩, h1, zF, hF, hq, hv, h4⟩
    have hW0 : zF.1.2.2 = linkDirection n k (splitLast zN.2.snd).1 (splitLast zN.2.snd).2 :=
      hv.trans (congrArg (linkDirection n k _) (X.labelFrame_repr_symm x _))
    obtain ⟨s, hs, t, ht, w, rfl⟩ := (mem_coneGraphs_halfIntervalEnd _ β zN).1 hN
    have hsp := splitLast_halfIntervalFrame_apply (n - (k + 1)) w
    have hW : zF.1.2.2 = lastTimes n k 0 w :=
      hW0.trans ((congrArg₂ (linkDirection n k) (congrArg Prod.fst hsp :)
        (congrArg Prod.snd hsp :)).trans (linkDirection_eq_lastTimes w))
    refine ⟨s, hs, _, ⟨_, hL.mem_of_time hF ((lastTimes_mem_boxFamily_linkIntervals_iff he).2 ht)
      fun d hd => if_pos hd, rfl⟩, ?_⟩
    refine Prod.ext ?_ h4.symm
    refine h1.trans ((productVector_bendPoint X.length_le s t w p _ z.2).trans ?_)
    refine congrArg (fun y => (bendPoint (⟨k, X.length_le⟩ : Fin n) s (y, z.2)).1) ?_
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ hW.symm)
    · exact (congrArg Prod.fst hp :).trans (congrArg (linkEmb k k) (congrArg Prod.fst hq :)).symm
    · exact (congrArg Prod.snd hp :).trans (congrArg (linkEmb k k) (congrArg Prod.snd hq :)).symm
  · rintro ⟨s, hs, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨hl, -⟩ := hL.2 j y hy
    have hT := lastTimes_tail he fun d hd => (hl d hd).1
    have hW := lastTimes_tail he fun d hd => (hl d hd).2
    have ht : ((fun q => y.1.1.2.1 (lastDirection he q), y.1.1.2.2) :
        (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex 0) ∈
          boxFamily (linkIntervals (n - (k + 1) + 1) 0) := by
      refine (lastTimes_mem_boxFamily_linkIntervals_iff he).1 ?_
      rw [hT]
      exact (hL.1.1 j).subset_box 0 hy
    refine ⟨_, (mem_coneGraphs_halfIntervalEnd _ β _).2
      ⟨s, hs, _, ht, fun q => y.1.2.2 (lastDirection he q), rfl⟩, (y.1.1.1, y.1.2.1),
      (linkEmb k k y.1.1.1, linkEmb k k y.1.2.1),
      ⟨(X.mem_linkVectors_toStructured x).2 ⟨y, hy, rfl⟩, rfl⟩, ?_, y, hy, rfl, ?_, rfl⟩
    · refine ((productVector_bendPoint X.length_le s _ _
        (linkEmb k k y.1.1.1, linkEmb k k y.1.2.1) _ (linkGraph k k y).2).trans ?_).symm
      dsimp only
      rw [hT, hW]
      rfl
    · have hsp := (splitLast_halfIntervalFrame_apply (n - (k + 1))
        fun q => y.1.2.2 (lastDirection he q)).symm
      exact hW.symm.trans ((linkDirection_eq_lastTimes _).symm.trans
        (congrArg₂ (linkDirection n k) (congrArg Prod.fst hsp :)
          ((congrArg Prod.snd hsp :).trans (X.labelFrame_repr_symm x _).symm)))

/-- The deepest stratum of the half-interval times the moved link is the vertex of the cone. -/
theorem productTop_halfCone :
    X.toStructured.productTop (fun _ => X.labelFrame x)
        ((halfIntervalEnd (n - (k + 1))).datum.coneGraphs
          (halfIntervalEnd (n - (k + 1))).singularLabel (Fin.last 1) β) =
      X.coneGraphs x (Fin.last (k + 1)) β := by
  have he := X.toStructured.length_eq
  have hlast := (halfIntervalEnd (n - (k + 1))).datum.coneGraphs_last
    (halfIntervalEnd (n - (k + 1))).singularLabel β
  rw [X.coneGraphs_last x β]
  ext z
  constructor
  · rintro ⟨zS, hS, h1, h2⟩
    obtain ⟨hb, ht, hh, hb', hw, hval⟩ := (Set.ext_iff.1 hlast _).1 hS
    refine ⟨?_, ?_, fun d hd => ?_, ?_, fun d hd => ?_, ?_⟩
    · rw [h1]
      show wallSlotEmb k zS.1.1.1 + 0 = 0
      rw [hb]
      exact (add_zero _).trans (wallSlotEmb_zero k)
    · rw [h1]
      exact (lastTimes_mem_boxFamily_coneIntervals he).2 ht
    · rw [h1]
      show lastTimes n k (1 / 2) zS.1.1.2.1 d = 1 / 2
      unfold lastTimes
      split_ifs with hdk
      · rfl
      · exact hh _ (show (d : ℕ) - k < 0 + 1 by omega)
    · rw [h1]
      show wallSlotEmb k zS.1.2.1 + 0 = 0
      rw [hb']
      exact (add_zero _).trans (wallSlotEmb_zero k)
    · rw [h1]
      show lastTimes n k 0 zS.1.2.2 d = 0
      unfold lastTimes
      split_ifs with hdk
      · rfl
      · exact hw _ (show (d : ℕ) - k < 0 + 1 by omega)
    · refine h2.trans ?_
      rw [hval]
      refine congrArg (TotalSpace.mk _) ?_
      refine PiLp.ext fun e => ?_
      rw [h1]
      show zS.1.2.2 ⟨0 + 1 + (e : ℕ), _⟩ = lastTimes n k 0 zS.1.2.2 _
      rw [lastTimes, if_neg (show ¬ k + 1 + (e : ℕ) < k by omega)]
      exact congrArg _ (Fin.ext (show 0 + 1 + (e : ℕ) = k + 1 + e - k by omega))
  · rintro ⟨hb, ht, hh, hb', hw, hval⟩
    have hT := lastTimes_tail he fun d hd => hh d (Nat.lt_succ_of_lt hd)
    have hW := lastTimes_tail he fun d hd => hw d (Nat.lt_succ_of_lt hd)
    refine ⟨(((0, (fun q => z.1.1.2.1 (lastDirection he q), z.1.1.2.2)),
      (0, fun q => z.1.2.2 (lastDirection he q))),
      ⟨WithTopology.toTopology ⊥ (halfIntervalEnd (n - (k + 1))).singularLabel,
        vertexFrame (n := n - (k + 1) + 1) (c := 0 + 1) (by omega)
          fun q => z.1.2.2 (lastDirection he q)⟩),
      (Set.ext_iff.1 hlast _).2 ⟨rfl, ?_, fun d hd => ?_, rfl, fun d hd => ?_, rfl⟩, ?_, ?_⟩
    · exact (lastTimes_mem_boxFamily_coneIntervals he).1 (by rw [hT]; exact ht)
    · have hd' : (d : ℕ) < 0 + 1 := hd
      exact hh _ (show k + (d : ℕ) < k + 1 by omega)
    · have hd' : (d : ℕ) < 0 + 1 := hd
      exact hw _ (show k + (d : ℕ) < k + 1 by omega)
    · refine Prod.ext (Prod.ext ?_ (Prod.ext hT.symm rfl)) (Prod.ext ?_ hW.symm)
      · exact hb.trans ((add_zero _).trans (wallSlotEmb_zero k)).symm
      · exact hb'.trans ((add_zero _).trans (wallSlotEmb_zero k)).symm
    · refine hval.trans (congrArg (TotalSpace.mk _) ?_)
      exact PiLp.ext fun e => congrArg z.1.2.2
        (Fin.ext (show k + 1 + (e : ℕ) = k + (0 + 1 + e) by omega))

/-- The wall along the free boundary in the half-interval times the moved link is the wall along
the vertex of the cone. -/
theorem productTopWall_halfCone (j : Fin (k + 1)) :
    StructuredSingularityDatum.productTopWall (n := n) (X.linkSmoothing x)
        ((fun z => z.1) '' (halfIntervalEnd (n - (k + 1))).datum.coneGraphs
          (halfIntervalEnd (n - (k + 1))).singularLabel (Fin.last 1) β) j =
      X.toShape.productWalls (X.coneGraphs x) (Fin.last k) j β := by
  have hlast := (halfIntervalEnd (n - (k + 1))).datum.coneGraphs_last
    (halfIntervalEnd (n - (k + 1))).singularLabel β
  ext w
  constructor
  · rintro ⟨_, ⟨zS, hS, rfl⟩, p, ⟨hlv, hp⟩, h1, h2⟩
    have hz : (((w.1.1 : FamilyVector n 0),
        (⟨WithTopology.toTopology ⊥ x, zS.2.snd⟩ : X.toStructured.topBundle.Total)) :
          X.toStructured.toStructuredShape.Graph (Fin.last (k + 1)) 0) ∈
        X.toStructured.productTop (fun _ => X.labelFrame x)
          ((halfIntervalEnd (n - (k + 1))).datum.coneGraphs
            (halfIntervalEnd (n - (k + 1))).singularLabel (Fin.last 1) β) :=
      ⟨zS, hS, h1, rfl⟩
    rw [X.productTop_halfCone x β] at hz
    obtain ⟨zE, hE, hw⟩ := hlv
    refine SingularityShape.mem_productWalls.2 ⟨⟨_, hz, zE, hE, congrArg Prod.fst hw,
      Prod.ext rfl (congrArg Prod.snd hw :).symm⟩, ?_⟩
    obtain ⟨hb, -, -, hb', -, -⟩ := (Set.ext_iff.1 hlast _).1 hS
    have hz1 : w.1.1.1.1 = 0 ∧ w.1.1.2.1 = 0 := by
      rw [h1]
      refine ⟨?_, ?_⟩ <;> show wallSlotEmb k _ + 0 = 0 <;>
        simp [hb, hb', wallSlotEmb_zero]
    refine h2.trans ?_
    obtain rfl : p = (linkEmb k k w.1.2.1, linkEmb k k w.1.2.2) := hp
    simp [productPoint, hz1.1, hz1.2, hb, hb', wallSlotEmb_zero, linkEmb_succ]
  · intro hw
    obtain ⟨⟨z, hz, zE, hE, hproj, hw1⟩, hw2⟩ := SingularityShape.mem_productWalls.1 hw
    have h1 : w.1.1 = z.1 := congrArg Prod.fst hw1
    have h2 : w.1.2 = zE.1.1 := congrArg Prod.snd hw1
    have hz' : z ∈ X.coneGraphs x (Fin.last (k + 1)) β := hz
    rw [← X.productTop_halfCone x β] at hz'
    obtain ⟨zS, hS, hz1, hz2⟩ := hz'
    have hx : z.2.proj = WithTopology.toTopology ⊥ x := congrArg TotalSpace.proj hz2
    obtain ⟨hb, -, -, hb', -, -⟩ := (Set.ext_iff.1 hlast _).1 hS
    refine ⟨_, ⟨zS, hS, rfl⟩, (linkEmb k k w.1.2.1, linkEmb k k w.1.2.2),
      ⟨⟨zE, hE, Prod.ext (hproj.trans hx) h2.symm⟩, rfl⟩, h1.trans hz1, ?_⟩
    refine hw2.trans ?_
    rw [h1, hz1]
    simp [productPoint, productVector, hb, hb', wallSlotEmb_zero, linkEmb_succ]

/-- A wall inside the half-interval times the moved link is that of the cone. -/
theorem productWall_halfCone (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.toStructured.productWall (fun _ => X.labelFrame x) (X.linkSmoothing x) (wallSlotEmb k)
        (shiftInf 0)
        ((fun z => z.1) '' (halfIntervalEnd (n - (k + 1))).datum.coneGraphs
          (halfIntervalEnd (n - (k + 1))).singularLabel (0 : Fin 1).castSucc β) i j =
      X.toShape.productWalls (X.coneGraphs x) i.castSucc j β := by
  have hL := X.isLink (Fin.last k) x
  have he := X.toStructured.length_eq
  have hpt : ∀ (c c' : ℝ) (eS e : PointVector),
      productPoint (k + 1) i (shiftInf c eS.1, shiftInf c' eS.2) e =
        (shiftInf c (productPoint k i eS e).1, shiftInf c' (productPoint k i eS e).2) := by
    intro c c' eS e
    simp only [productPoint, linkEmb_succ i.isLt.le]
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_) <;> cases p <;> simp [shiftInf]
  ext w
  constructor
  · rintro ⟨_, ⟨zN, hN, rfl⟩, eS, pS, e, p, ⟨-, hpS⟩, ⟨zS, hS, hq, zE, hE, hq', he'⟩, ⟨-, hp⟩,
      h1, h2⟩
    obtain ⟨s, hs, t, ht, u, rfl⟩ := (mem_coneGraphs_halfIntervalEnd _ β zN).1 hN
    obtain ⟨v, hv⟩ := hL.exists_mem_vector
      (hL.mem_of_time hS ((lastTimes_mem_boxFamily_linkIntervals_iff he).2 ht)
        fun d hd => if_pos hd)
      (lastTimes n k 0 u) fun d hd => if_pos hd
    obtain ⟨zE', hE', hb, hproj⟩ := SingularityShape.exists_mem_toStructured_link
      X.isLink (i := i.castSucc) hE
    have hz : bendPoint X.coneDirection s (linkGraph k k
        ((((zS.1.1.1, (lastTimes n k (1 / 2) t.1, t.2)), (zS.1.2.1, lastTimes n k 0 u)),
          ⟨zS.2.proj, v⟩) : X.toShape.Graph i.succ.castSucc 0)) ∈
        X.coneGraphs x i.succ.castSucc β := by
      rw [X.coneGraphs_castSucc x i.succ β]
      exact ⟨s, hs, _, ⟨_, hv, rfl⟩, rfl⟩
    have hw1 : w.1.1 = (bendPoint X.coneDirection s (linkGraph k k
        ((((zS.1.1.1, (lastTimes n k (1 / 2) t.1, t.2)), (zS.1.2.1, lastTimes n k 0 u)),
          ⟨zS.2.proj, v⟩) : X.toShape.Graph i.succ.castSucc 0))).1 := by
      refine h1.trans ((productVector_bendPoint X.length_le s t u pS _
        (⟨zS.2.proj, v⟩ : (X.toStructured.bundle i.succ.castSucc).Total)).trans ?_)
      obtain rfl : pS = (linkEmb k k eS.1, linkEmb k k eS.2) := hpS
      obtain rfl : eS = (zS.1.1.1, zS.1.2.1) := hq.symm
      rfl
    refine SingularityShape.mem_productWalls.2
      ⟨⟨_, hz, zE', hE', hproj, Prod.ext hw1 (hb.trans hq').symm⟩, ?_⟩
    obtain rfl : pS = (linkEmb k k eS.1, linkEmb k k eS.2) := hpS
    obtain rfl : eS = (zS.1.1.1, zS.1.2.1) := hq.symm
    have hpe : p = productPoint k i (linkEmb k k zS.1.1.1, linkEmb k k zS.1.2.1) w.1.2 :=
      hp.trans ((congrArg (fun y : PointVector => (linkEmb k k y.1, linkEmb k k y.2)) he').trans
        (linkEmb_productPoint i.isLt _ _))
    rw [h2, hw1, hpe]
    refine Eq.trans ?_
      (hpt (coneRadial s) _ (linkEmb k k zS.1.1.1, linkEmb k k zS.1.2.1) w.1.2).symm
    refine Prod.ext ?_ ((wallSlotEmb_shiftInf_zero_add k _ _).trans ?_)
    · exact wallSlotEmb_shiftInf_zero_add k _ _
    · exact congrArg (fun a => shiftInf ((1 - deriv coneRise s) * a) _)
        (lastTimes_self X.length_le 0 u).symm
  · intro hw
    obtain ⟨⟨z, hz, zE, hE, hproj, hw1⟩, hw2⟩ := SingularityShape.mem_productWalls.1 hw
    have hz' : z ∈ X.coneGraphs x i.succ.castSucc β := hz
    rw [X.coneGraphs_castSucc x i.succ β] at hz'
    obtain ⟨s, hs, _, ⟨y, hy, rfl⟩, rfl⟩ := hz'
    have h1 : w.1.1 = (bendPoint X.coneDirection s (linkGraph k k y)).1 := congrArg Prod.fst hw1
    have h2 : w.1.2 = zE.1.1 := congrArg Prod.snd hw1
    obtain ⟨zF, hF, hFq, -, -⟩ := hE
    have hproj' : zE.1.2.2.proj = y.2.proj := hproj
    rw [hproj'] at hF
    obtain ⟨z', hz', hzp⟩ := SingularityShape.IsLink.exists_mem_productPoint X.isLink hy hF
    obtain ⟨hl, -⟩ := hL.2 i.succ y hy
    have hT := lastTimes_tail he fun d hd => (hl d hd).1
    have hW := lastTimes_tail he fun d hd => (hl d hd).2
    have ht : ((fun q => y.1.1.2.1 (lastDirection he q), y.1.1.2.2) :
        (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex 0) ∈
          boxFamily (linkIntervals (n - (k + 1) + 1) 0) := by
      refine (lastTimes_mem_boxFamily_linkIntervals_iff he).1 ?_
      rw [hT]
      exact (hL.1.1 i.succ).subset_box 0 hy
    refine ⟨_, ⟨_, (mem_coneGraphs_halfIntervalEnd _ β _).2
      ⟨s, hs, _, ht, fun q => y.1.2.2 (lastDirection he q), rfl⟩, rfl⟩, (y.1.1.1, y.1.2.1),
      (linkEmb k k y.1.1.1, linkEmb k k y.1.2.1), productPoint k i (y.1.1.1, y.1.2.1) w.1.2,
      productPoint k i (linkEmb k k y.1.1.1, linkEmb k k y.1.2.1) w.1.2,
      ⟨(X.mem_linkVectors_toStructured x).2 ⟨y, hy, rfl⟩, rfl⟩,
      ⟨y, hy, rfl, zF, hF, hFq.trans h2.symm, rfl⟩,
      ⟨(X.mem_linkVectors_toStructured x).2 ⟨z', hz', hzp.trans ?_⟩,
        (linkEmb_productPoint i.isLt (y.1.1.1, y.1.2.1) w.1.2).symm⟩, ?_, ?_⟩
    · rw [h2, ← hFq]
      rfl
    · refine h1.trans ((productVector_bendPoint X.length_le s _ _
        (linkEmb k k y.1.1.1, linkEmb k k y.1.2.1) _ (linkGraph k k y).2).trans ?_).symm
      dsimp only
      rw [hT, hW]
      rfl
    · rw [hw2, h1]
      refine (hpt _ _ (linkEmb k k y.1.1.1, linkEmb k k y.1.2.1) w.1.2).trans ?_
      refine Prod.ext (wallSlotEmb_shiftInf_zero_add k _ _).symm ?_
      refine Eq.trans ?_ (wallSlotEmb_shiftInf_zero_add k _ _).symm
      exact congrArg (fun a => shiftInf ((1 - deriv coneRise s) * a) _)
        (congrArg y.1.2.2 (Fin.ext (Nat.add_zero k).symm))

end SingularityDatum

end CobordismSingularities
