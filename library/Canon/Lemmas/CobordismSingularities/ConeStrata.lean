import Canon.CobordismSingularities.ConeModel
import Canon.Lemmas.CobordismSingularities.BendStratum
import Canon.Lemmas.CobordismSingularities.VertexStratum

/-!
# The strata of a cone on a link

The strata of the link at a label of the greatest codimension, bent along the curve of a cone,
are strata with one corner coordinate more, and their collars are products with the cones on the
links: at the vertex with the cone on the whole link, elsewhere as in the link.

## Main results

* `CobordismSingularities.SingularityDatum.isStratum_bendGraph`: the bent strata are strata.
* `CobordismSingularities.SingularityDatum.mem_bendGraph_iff_top`: the collar at the vertex.
* `CobordismSingularities.SingularityDatum.mem_bendGraph_iff_coneGraph`: the other collars.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

/-- Putting `a` in front is adding `a` in the coordinate `0` to putting zero in front. -/
theorem single_add_shiftInf (a : ℝ) (v : ℕ → ℝ) :
    Pi.single 0 a + shiftInf 0 v = shiftInf a v := by
  funext q
  cases q <;> simp [shiftInf]

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The moved link has time `1/2` and speed `0` in the looped directions, and it is a cylinder
in the others. -/
theorem linkObject_cylinder (j : Fin (k + 1))
    {z : X.toShape.Graph j.castSucc 0} (hz : z ∈ linkGraph k k '' X.link (Fin.last k) x j) :
    (∀ d : Fin n, (d : ℕ) < k → z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0) ∧
      ∀ t : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → t d = z.1.1.2.1 d) →
        ((t, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n k) →
        ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) : X.toShape.Graph j.castSucc 0) ∈
          linkGraph k k '' X.link (Fin.last k) x j := by
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨((X.isLink (Fin.last k) x).2 j y hy).1, fun t ht hbox =>
    ⟨_, ((X.isLink (Fin.last k) x).2 j y hy).2 t ht hbox, rfl⟩⟩

/-- The box of a link in the radial direction is `(3/4, 1)`. -/
theorem linkIntervals_radial {d : Fin n} (hd : (d : ℕ) = k) (j s) :
    (linkIntervals n k d).a j s = 3 / 4 ∧ (linkIntervals n k d).b j s = 1 := by
  simp [linkIntervals, hd, upperInterval]

/-- The boxes of links and cones agree off the direction of the cone. -/
theorem intervals_eq_of_ne {d : Fin n} (hd : (d : ℕ) ≠ k)
    (j : Fin ((morphismIndex n (k + 1) d).len + 1)) (j' : Fin ((morphismIndex n k d).len + 1))
    (s : ExtSimplex 0) (hj : (j : ℕ) = (j' : ℕ)) :
    (coneIntervals n k d).a j s = (linkIntervals n k d).a j' s ∧
      (coneIntervals n k d).b j s = (linkIntervals n k d).b j' s := by
  rcases lt_or_gt_of_ne hd with h | h
  · have hj0 : j = 0 ↔ j' = 0 := by rw [Fin.ext_iff, Fin.ext_iff, hj]; rfl
    simp [coneIntervals, linkIntervals, h, h.le, endIntervals, hj0]
  · simp [coneIntervals, linkIntervals, h.not_ge, h.not_gt, h.ne', IntSimplex.unitFamily]

/-- Off the direction of the cone, cones and links have as many intervals. -/
theorem morphismIndex_succ_of_ne {d : Fin n} (hd : (d : ℕ) ≠ k) :
    morphismIndex n (k + 1) d = morphismIndex n k d := by
  unfold morphismIndex
  split <;> split <;> first | rfl | omega

/-- The intervals of a cone in its first `k + 1` directions lie outside `(1/4, 3/4)`. -/
theorem coneIntervals_outer {d : Fin n} (hd : (d : ℕ) ≤ k) (j s) :
    (coneIntervals n k d).b j s ≤ 1 / 4 ∨ 3 / 4 ≤ (coneIntervals n k d).a j s := by
  simp only [coneIntervals, hd, ↓reduceIte, endIntervals]
  split
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl

/-- The box of a cone is the unit box. -/
theorem coneIntervals_span (d : Fin n) (s) :
    (coneIntervals n k d).a 0 s = 0 ∧
      (coneIntervals n k d).b (Fin.last _) s = 1 := by
  by_cases hd : (d : ℕ) ≤ k
  · have hlen : (morphismIndex n (k + 1) d).len = 1 := by
      rw [morphismIndex_of_lt (Nat.lt_succ_of_le hd)]
    simp [coneIntervals, hd, endIntervals, hlen]
  · simp [coneIntervals, hd, IntSimplex.unitFamily]

/-- The interval of a link in the direction of the cone is `[3/4, 1]`. -/
theorem linkIntervals_coneDirection (j s) :
    (linkIntervals n k X.coneDirection).a j s = 3 / 4 ∧
      (linkIntervals n k X.coneDirection).b j s = 1 :=
  linkIntervals_radial rfl j s

/-- Moving the time in the direction of the cone inside `(3/4, 1)` stays in the box of a link. -/
theorem moveTime_mem_box {q : (Fin n → ℝ) × ExtSimplex 0}
    (hq : q ∈ boxFamily (linkIntervals n k)) {τ : ℝ} (h1 : 3 / 4 < τ) (h2 : τ < 1) :
    ((Function.update q.1 X.coneDirection τ, q.2) : (Fin n → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals n k) := by
  intro d
  dsimp only
  by_cases hd : d = X.coneDirection
  · subst hd
    rw [Function.update_self, (X.linkIntervals_coneDirection _ _).1,
      (X.linkIntervals_coneDirection _ _).2]
    exact ⟨h1, h2⟩
  · rw [Function.update_of_ne hd]
    exact hq d

/-- The time at `7/8` in the direction of the cone turns the box of the cone into that of the
link. -/
theorem update_mem_box {q : (Fin n → ℝ) × ExtSimplex 0}
    (hq : q ∈ boxFamily (coneIntervals n k)) :
    ((Function.update q.1 X.coneDirection (7 / 8), q.2) : (Fin n → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals n k) := by
  intro d
  by_cases hd : d = X.coneDirection
  · subst hd
    dsimp only
    rw [Function.update_self, (X.linkIntervals_coneDirection _ _).1,
      (X.linkIntervals_coneDirection _ _).2]
    norm_num
  · have hd' : (d : ℕ) ≠ k := fun h => hd (Fin.ext h)
    dsimp only
    rw [Function.update_of_ne hd,
      ← (intervals_eq_of_ne hd' 0 0 q.2 rfl).1,
      ← (intervals_eq_of_ne hd' (Fin.last _) (Fin.last _) q.2
        (by simp [morphismIndex_succ_of_ne hd'])).2]
    exact hq d

/-- A stratum of the link, bent along the curve of the cone, is a stratum with one corner
coordinate more. -/
theorem isStratum_bendGraph (j : Fin (k + 1)) :
    IsStratum (k - (j : ℕ) + 1) (coneIntervals n k)
      (fun _ : Fin 1 => bendGraph X.coneDirection (linkGraph k k '' X.link (Fin.last k) x j)) := by
  have hL : IsStratum (k - (j : ℕ)) (linkIntervals n k)
      (fun _ : Fin 1 => linkGraph k k '' X.link (Fin.last k) x j) :=
    (X.isTuple_linkObject x).1 j
  refine IsStratum.bend X.coneDirection hL (τ₀ := 7 / 8)
    (fun _ z hz i hi => ((X.linkObject_cylinder x j hz).1 i hi).1) (fun _ z hz τ hτ => ?_)
    (fun s => ⟨0, ?_, ?_⟩) (fun s => ⟨?_, ?_⟩) (fun i hi q s hqs => ?_)
    (fun q s => coneIntervals_outer le_rfl q s)
    (fun s => coneIntervals_span _ s) (fun i hi q s => ?_) fun i hi s => ?_
  · refine (X.linkObject_cylinder x j hz).2 _ (fun d hd => Function.update_of_ne
      (fun h => hd.ne (congrArg Fin.val h)) _ _) ?_
    have h := hτ z.1.1.2.2
    rw [(X.linkIntervals_coneDirection _ _).1, (X.linkIntervals_coneDirection _ _).2] at h
    exact X.moveTime_mem_box (hL.subset_box 0 hz) h.1 h.2
  · rw [(X.linkIntervals_coneDirection _ _).1]
    norm_num
  · rw [(X.linkIntervals_coneDirection _ _).2]
    norm_num
  · rw [(X.linkIntervals_coneDirection _ _).1]
    norm_num
  · rw [(X.linkIntervals_coneDirection _ _).2]
    norm_num
  · rcases coneIntervals_outer (show (i : ℕ) ≤ k from le_of_lt hi) q s with h | h <;>
      linarith [hqs.1, hqs.2]
  · have hne : (i : ℕ) ≠ k := (show k < (i : ℕ) from hi).ne'
    obtain ⟨h1, h2⟩ := intervals_eq_of_ne hne q
      (Fin.cast (by rw [morphismIndex_succ_of_ne hne]) q) s rfl
    exact ⟨_, h1.ge, h2.le⟩
  · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    exact ⟨(intervals_eq_of_ne hne 0 0 s rfl).1, (intervals_eq_of_ne hne _ _ s
      (by simp [morphismIndex_succ_of_ne hne])).2⟩

/-- Near the stratum of the vertex, where the radial coordinate is below `1`, the cone is the
product of the vertex with the cone on the link. -/
theorem mem_bendGraph_iff_top (j : Fin (k + 1)) {z : X.toShape.Graph j.castSucc 0}
    (hz : z.1.1.1 (radialCoord (k + 1) k) < 1) :
    z ∈ bendGraph X.coneDirection (linkGraph k k '' X.link (Fin.last k) x j) ↔
      z ∈ X.toShape.coneGraph (Fin.last k) j (vertexGraph X.length_le (coneIntervals n k) x) := by
  have hrad : radialCoord (k + 1) k = 0 := Nat.sub_self (k + 1)
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨hhalf, -⟩ := (X.isLink (Fin.last k) x).2 j y hy
    rw [hrad] at hz
    have hs : s < 1 := lt_one_of_coneRadial_lt_one hz
    have habs : |s| < 1 := abs_lt.2 ⟨by linarith, hs⟩
    have hbox : (y.1.1.2 : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n k) :=
      ((X.isLink (Fin.last k) x).1.1 j).subset_box 0 hy
    let t : Fin n → ℝ := Function.update y.1.1.2.1 X.coneDirection (1 / 2)
    let vt : Fin n → ℝ := Function.update y.1.2.2 X.coneDirection 0
    let zS : X.toShape.Graph (Fin.last (k + 1)) 0 :=
      ((((0 : ℕ → ℝ), (t, y.1.1.2.2)), ((0 : ℕ → ℝ), vt)),
        ⟨WithTopology.toTopology ⊥ x, vertexFrame X.length_le vt⟩)
    refine ⟨zS, ⟨rfl, fun d => ?_, fun d hd => ?_, rfl, fun d hd => ?_, rfl⟩, y, hy, coneRadial s,
      y.1.2.2 X.coneDirection, coneRadial_nonneg_iff.2 hs0, ?_, ?_, ?_, rfl⟩
    · show _ < t d ∧ t d < _
      rw [(coneIntervals_span d _).1, (coneIntervals_span d _).2]
      by_cases hd : d = X.coneDirection
      · subst hd
        simp only [t, Function.update_self]
        norm_num
      · have hne : (d : ℕ) ≠ k := fun h => hd (Fin.ext h)
        have h := hbox d
        rw [← (intervals_eq_of_ne hne 0 0 _ rfl).1,
          ← (intervals_eq_of_ne hne (Fin.last _) (Fin.last _) _
            (by simp [morphismIndex_succ_of_ne hne])).2,
          (coneIntervals_span d _).1, (coneIntervals_span d _).2] at h
        simp only [t, Function.update_of_ne hd]
        exact h
    · show t d = 1 / 2
      by_cases hd' : d = X.coneDirection
      · subst hd'
        exact Function.update_self _ _ _
      · simp only [t, Function.update_of_ne hd']
        exact (hhalf d (lt_of_le_of_ne (Nat.le_of_lt_succ hd) fun h => hd' (Fin.ext h))).1
    · show vt d = 0
      by_cases hd' : d = X.coneDirection
      · subst hd'
        exact Function.update_self _ _ _
      · simp only [vt, Function.update_of_ne hd']
        exact (hhalf d (lt_of_le_of_ne (Nat.le_of_lt_succ hd) fun h => hd' (Fin.ext h))).2
    · refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show shiftInf _ _ = Pi.single (radialCoord (k + 1) k) _ + linkEmb (k + 1) k _ + 0
        rw [hrad, add_zero, linkEmb_succ le_rfl, single_add_shiftInf]
        rfl
      · show Function.update y.1.1.2.1 _ _ = Function.update y.1.1.2.1 _ _
        rw [coneRise_eq_zero habs.le, add_zero]
    · refine Prod.ext ?_ ?_
      · show shiftInf _ _ = Pi.single (radialCoord (k + 1) k) _ + linkEmb (k + 1) k _ + 0
        rw [hrad, add_zero, linkEmb_succ le_rfl, single_add_shiftInf,
          deriv_coneRise_eq_zero habs]
        simp [linkGraph]
      · show Function.update y.1.2.2 _ _ = Function.update y.1.2.2 _ _
        rw [deriv_coneRise_eq_zero habs, zero_mul]
    · funext d
      unfold linkDirection
      show y.1.2.2 d = _
      split
      next h =>
        have h' : k < (d : ℕ) := h
        show _ = vt ⟨k + 1 + ((d : ℕ) - (k + 1)), _⟩
        have e : (⟨k + 1 + ((d : ℕ) - (k + 1)), by omega⟩ : Fin n) = d := Fin.ext (by simp; omega)
        rw [e]
        exact (Function.update_of_ne (fun e' => h'.ne' (congrArg Fin.val e')) _ _).symm
      next h =>
        split
        next h' =>
          obtain rfl : d = X.coneDirection := Fin.ext h'
          rfl
        next h' => exact (hhalf d (lt_of_le_of_ne (not_lt.1 h) h')).2
  · rintro ⟨zS, ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩, y, hy, a, b, ha, h1, h2, h3, h4⟩
    have hlabel : zS.2.proj.ofTopology = x := by rw [hS6]
    -- the link at the label of the vertex
    have key : ∀ x' (_ : x' = x) y', y' ∈ X.link (Fin.last k) x' j →
        y' ∈ X.link (Fin.last k) x j := by
      rintro x' rfl y' hy'
      exact hy'
    have hy' := key _ hlabel y hy
    obtain ⟨hhalf, hmove⟩ := (X.isLink (Fin.last k) x).2 j y hy'
    have hx0 : z.1.1.1 = shiftInf a (linkEmb k k y.1.1.1) := by
      have e := congrArg (fun w : TotalInf n 0 => w.1) h1
      refine e.trans ?_
      show Pi.single (radialCoord (k + 1) k) a + linkEmb (k + 1) k y.1.1.1 + zS.1.1.1 = _
      rw [hS1, add_zero, hrad, linkEmb_succ le_rfl, single_add_shiftInf]
    rw [hrad, hx0] at hz
    have ha1 : a < 1 := hz
    have habs : |a| < 1 := abs_lt.2 ⟨by linarith, ha1⟩
    let t : Fin n → ℝ := Function.update zS.1.1.2.1 X.coneDirection (7 / 8)
    have htime : z.1.1.2 = zS.1.1.2 := by
      have e := congrArg (fun w : TotalInf n 0 => w.2) h1
      exact e
    have hym := hmove t (fun d hd => ?_) ?_
    · refine ⟨a, ⟨ha, by linarith⟩, _, ⟨_, hym, rfl⟩, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)) h4
      · show _ = shiftInf (coneRadial a) (linkEmb k k y.1.1.1)
        rw [coneRadial_eq_self habs.le]
        exact hx0
      · show z.1.1.2.1 = Function.update t X.coneDirection _
        rw [htime]
        simp only [t, Function.update_idem]
        refine (Function.update_eq_self_iff.2 ?_).symm
        rw [coneRise_eq_zero habs.le, add_zero]
        exact (hS3 X.coneDirection (Nat.lt_succ_self k)).symm
      · exact Subsingleton.elim _ _
      · show _ = shiftInf ((1 - _) * y.1.2.2 X.coneDirection) (linkEmb k k y.1.2.1)
        have e := congrArg Prod.fst h2
        refine e.trans ?_
        show Pi.single (radialCoord (k + 1) k) b + linkEmb (k + 1) k y.1.2.1 + zS.1.2.1 = _
        rw [hS4, add_zero, hrad, linkEmb_succ le_rfl, single_add_shiftInf,
          deriv_coneRise_eq_zero habs, h3]
        simp [linkDirection, coneDirection]
      · show _ = Function.update y.1.2.2 X.coneDirection _
        have e : z.1.2.2 = zS.1.2.2 := by
          have e' := congrArg (fun w : (ℕ → ℝ) × (Fin n → ℝ) => w.2) h2
          exact e'
        rw [e, deriv_coneRise_eq_zero habs, zero_mul]
        funext d
        by_cases hd : d = X.coneDirection
        · subst hd
          rw [Function.update_self]
          exact hS5 _ (Nat.lt_succ_self k)
        · rw [Function.update_of_ne hd, h3]
          have hne : (d : ℕ) ≠ k := fun h => hd (Fin.ext h)
          unfold linkDirection
          split
          next h =>
            rw [hS6]
            show _ = zS.1.2.2 ⟨k + 1 + ((d : ℕ) - (k + 1)), _⟩
            exact congrArg _ (Fin.ext (by simp only [Fin.val_last] at h; simp; omega))
          next h =>
            simp only [Fin.val_last] at h ⊢
            rw [if_neg hne]
            exact hS5 d (show (d : ℕ) < k + 1 by omega)
    · simp only [t, Function.update_of_ne fun h : d = X.coneDirection => hd.ne
        (congrArg Fin.val h)]
      exact (hS3 d (hd.trans (Nat.lt_succ_self k))).trans ((hhalf d hd).1).symm
    · have h := X.update_mem_box hS2
      rw [Subsingleton.elim y.1.1.2.2 zS.1.1.2.2]
      exact h

/-- Near a stratum of the link, the cone on it is the product of the cone on that stratum with
the cones on its links. -/
theorem mem_bendGraph_iff_coneGraph (i : Fin k) (j : Fin ((i : ℕ) + 1))
    {ε : (Fin n → ℝ) × ExtSimplex 0 → ℝ}
    (hε : ∀ z : X.below.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0,
      z.1.1.1 (radialCoord k i) < ε z.1.1.2 →
        (z ∈ linkGraph k k '' X.link (Fin.last k) x (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
          z ∈ X.below.toShape.coneGraph i j
            (linkGraph k k '' X.link (Fin.last k) x i.succ)))
    {z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)).castSucc 0}
    (hz : z.1.1.1 (radialCoord (k + 1) i) <
      ε (Function.update z.1.1.2.1 X.coneDirection (7 / 8), z.1.1.2.2)) :
    z ∈ bendGraph X.coneDirection
        (linkGraph k k '' X.link (Fin.last k) x (j.castLE (Nat.succ_le_succ i.isLt.le))) ↔
      z ∈ X.toShape.coneGraph i.castSucc j
        (bendGraph X.coneDirection (linkGraph k k '' X.link (Fin.last k) x i.succ)) := by
  have hrad : radialCoord (k + 1) i = radialCoord k i + 1 := radialCoord_succ i.isLt
  have hsum : ∀ (r a : ℝ) (u v : ℕ → ℝ),
      shiftInf r (Pi.single (radialCoord k i) a + linkEmb k i u + v) =
        Pi.single (radialCoord (k + 1) i) a + linkEmb (k + 1) i u + shiftInf r v :=
    fun r a u v => (single_add_linkEmb_add_shiftInf i.isLt r a u v).symm
  -- a triple of the link may be taken at the time `7/8` of the direction of the cone
  have hslice : ∀ (j' : Fin (k + 1)) (y : X.toShape.Graph j'.castSucc 0),
      y ∈ linkGraph k k '' X.link (Fin.last k) x j' →
        moveTime X.coneDirection (7 / 8) y ∈ linkGraph k k '' X.link (Fin.last k) x j' := by
    intro j' y hy
    exact (X.linkObject_cylinder x j' hy).2 _ (fun d hd => Function.update_of_ne
      (fun h => hd.ne (congrArg Fin.val h)) _ _)
      (X.moveTime_mem_box (((X.isTuple_linkObject x).1 j').subset_box 0 hy)
        (by norm_num) (by norm_num))
  constructor
  · rintro ⟨s, hs, y, hy, rfl⟩
    have hy' := hslice (j.castLE (Nat.succ_le_succ i.isLt.le)) y hy
    have hlt : (moveTime X.coneDirection (7 / 8) y).1.1.1 (radialCoord k i) <
        ε (moveTime X.coneDirection (7 / 8) y).1.1.2 := by
      rw [hrad] at hz
      simpa [bendPoint, moveTime, shiftInf, Function.update_idem] using hz
    obtain ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩ := (hε _ hlt).1 hy'
    refine ⟨bendPoint X.coneDirection s zS, ⟨s, hs, zS, hS, rfl⟩, zE, hE, a, b, ha, ?_, ?_, h3,
      h4⟩
    · have hx := congrArg (fun w : TotalInf n 0 => w.1) h1
      have ht := congrArg (fun w : TotalInf n 0 => w.2) h1
      refine Prod.ext ?_ ?_
      · show shiftInf _ y.1.1.1 = _
        rw [show y.1.1.1 = _ from hx]
        exact hsum _ _ _ _
      · show ((Function.update y.1.1.2.1 _ _, y.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) =
          (Function.update zS.1.1.2.1 _ _, zS.1.1.2.2)
        have ht' : Function.update y.1.1.2.1 X.coneDirection (7 / 8) = zS.1.1.2.1 :=
          congrArg Prod.fst ht
        rw [← ht', Function.update_idem, show y.1.1.2.2 = zS.1.1.2.2 from Subsingleton.elim _ _]
    · have hx := congrArg (fun w : (ℕ → ℝ) × (Fin n → ℝ) => w.1) h2
      have ht : y.1.2.2 = zS.1.2.2 :=
        (congrArg (fun w : (ℕ → ℝ) × (Fin n → ℝ) => w.2) h2 :)
      refine Prod.ext ?_ ?_
      · show shiftInf ((1 - _) * y.1.2.2 _) y.1.2.1 = _
        rw [show y.1.2.1 = _ from hx, ht]
        exact hsum _ _ _ _
      · show Function.update y.1.2.2 _ _ = Function.update zS.1.2.2 _ _
        rw [ht]
  · rintro ⟨_, ⟨s, hs, zS₀, hS₀, rfl⟩, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    let zS := moveTime X.coneDirection (7 / 8) zS₀
    have hS : zS ∈ linkGraph k k '' X.link (Fin.last k) x i.succ := hslice i.succ zS₀ hS₀
    let y : X.below.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0 :=
      (((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS.1.1.1, zS.1.1.2),
        (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + zS.1.2.1, zS.1.2.2)), zE.2)
    have hcone : y ∈ X.below.toShape.coneGraph i j
        (linkGraph k k '' X.link (Fin.last k) x i.succ) :=
      ⟨zS, hS, zE, hE, a, b, ha, rfl, rfl, h3, rfl⟩
    have hx := congrArg (fun w : TotalInf n 0 => w.1) h1
    have ht := congrArg (fun w : TotalInf n 0 => w.2) h1
    have hzx : z.1.1.1 = shiftInf (coneRadial s)
        (Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS₀.1.1.1) :=
      hx.trans (hsum _ _ _ _).symm
    have hlt : y.1.1.1 (radialCoord k i) < ε y.1.1.2 := by
      rw [hrad, hzx] at hz
      have hzt : z.1.1.2 =
          (Function.update zS₀.1.1.2.1 X.coneDirection (1 / 2 + coneRise s), zS₀.1.1.2.2) := ht
      rw [hzt, Function.update_idem] at hz
      exact hz
    refine ⟨s, hs, y, (hε y hlt).2 hcone, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext hzx (ht.trans ?_)) ?_) h4
    · exact Prod.ext (Function.update_idem _ _ _).symm rfl
    · have hv := congrArg Prod.fst h2
      refine Prod.ext (hv.trans (hsum _ _ _ _).symm) ?_
      exact (congrArg (fun w : (ℕ → ℝ) × (Fin n → ℝ) => w.2) h2 :)

end SingularityDatum

end CobordismSingularities
