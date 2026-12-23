/-
Where the lanes of a coupon piece go in the standard picture.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponFaces
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponMiddle

/-!
# Target lanes of a coupon piece

The lanes of a piece get target positions in the drawn coupon between strands, and a lane goes to
the standard picture of two slides around that drawing.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.CouponLanes.IsTarget`: target positions that keep the orders.
* `DefectTQFT.FrobeniusNetwork.laneTarget`: a lane of the standard picture over the heights.

## Main results

* `DefectTQFT.FrobeniusNetwork.CouponLanes.exists_target`: targets and their diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open RibbonDiagramB (legShape)
open RibbonGraphB.RowPicture (rowPos)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- A function on a list without repetitions may take any values there. -/
theorem exists_map_eq {α β : Type*} [Inhabited β] {l : List α} (hl : l.Nodup) {m : List β}
    (h : l.length = m.length) : ∃ e : α → β, l.map e = m := by
  classical
  refine ⟨fun a => m.getD (l.idxOf a) default, List.ext_getElem (by simpa using h)
    fun i hi hi' => ?_⟩
  rw [List.getElem_map, hl.idxOf_getElem, List.getD_eq_getElem _ _ hi']

/-- A list of functions indexed by the entries of a list, read through that list. -/
theorem exists_get_map_iff {α β γ : Type*} {l : List α} {f : α → β} {e : α → γ}
    {F : Fin (l.map f).length → γ} (h : l.map e = List.ofFn F) (p : γ → β → Prop) :
    (∃ i, p (F i) ((l.map f).get i)) ↔ ∃ r ∈ l, p (e r) (f r) := by
  have hF : ∀ (n : ℕ) (hn : n < l.length), F ⟨n, by simpa using hn⟩ = e l[n] := fun n hn => by
    have hn' : n < (List.ofFn F).length := by simpa using hn
    have h2 := List.getElem_of_eq h (i := n) (by simpa using hn)
    rw [List.getElem_map, List.getElem_ofFn] at h2
    exact h2.symm
  constructor
  · rintro ⟨⟨n, hn⟩, hp⟩
    have hn' : n < l.length := by simpa using hn
    refine ⟨l[n], List.getElem_mem _, ?_⟩
    rw [hF n hn'] at hp
    simpa using hp
  · rintro ⟨r, hr, hp⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hr
    refine ⟨⟨n, by simpa using hn⟩, ?_⟩
    rw [hF n hn]
    simpa using hp

/-- The position over the height `k` of a lane that slides from `a` to `E 0`, runs along `E`
and slides to `b`. -/
def laneTarget (E : ℝ → ℝ) (a b k : ℝ) : ℝ :=
  E (4 * k - 2) + (1 - smoothStep (1 / 3) (2 / 3) (2 * k)) * (a - E 0) +
    smoothStep (1 / 3) (2 / 3) (4 * k - 3) * (b - E 1)

theorem contDiff_laneTarget {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (a b : ℝ) :
    ContDiff ℝ ∞ (laneTarget E a b) := by
  have h := contDiff_smoothStep (1 / 3 : ℝ) (2 / 3)
  exact ((hE.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
    ((contDiff_const.sub (h.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)).add
    ((h.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)

/-- In the first half a lane slides from `a`. -/
theorem laneTarget_of_le {E : ℝ → ℝ} (h0 : ∀ t ≤ 0, E t = E 0) (a b : ℝ) {k : ℝ} (hk : k ≤ 1 / 2) :
    laneTarget E a b k = slidePath a (E 0) (2 * k) := by
  rw [laneTarget, h0 _ (by linarith),
    smoothStep_of_le (by norm_num) (show 4 * k - 3 ≤ 1 / 3 by linarith), slidePath]
  ring

/-- In the third quarter a lane runs along `E`. -/
theorem laneTarget_of_mem (E : ℝ → ℝ) (a b : ℝ) {k : ℝ} (hk : k ∈ Icc (1 / 2) (3 / 4)) :
    laneTarget E a b k = E (4 * k - 2) := by
  rw [laneTarget, smoothStep_of_ge (by norm_num) (show 2 / 3 ≤ 2 * k by linarith [hk.1]),
    smoothStep_of_le (by norm_num) (show 4 * k - 3 ≤ 1 / 3 by linarith [hk.2])]
  ring

/-- In the last quarter a lane slides to `b`. -/
theorem laneTarget_of_ge {E : ℝ → ℝ} (h1 : ∀ t, 1 ≤ t → E t = E 1) (a b : ℝ) {k : ℝ}
    (hk : 3 / 4 ≤ k) : laneTarget E a b k = slidePath (E 1) b (4 * k - 3) := by
  rw [laneTarget, h1 _ (by linarith),
    smoothStep_of_ge (by norm_num) (show 2 / 3 ≤ 2 * k by linarith), slidePath]
  ring

/-- A slide between ordered pairs keeps the order. -/
theorem slidePath_lt {a b a' b' : ℝ} (ha : a < a') (hb : b < b') (t : ℝ) :
    slidePath a b t < slidePath a' b' t := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) t
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) t
  simp only [slidePath]
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 ha), mul_le_mul_of_nonneg_left hb.le h0]
  · rw [h]
    linarith

/-- Ordered data give ordered lanes. -/
theorem laneTarget_lt {E E' : ℝ → ℝ} (h0 : ∀ t ≤ 0, E t = E 0) (h0' : ∀ t ≤ 0, E' t = E' 0)
    (h1 : ∀ t, 1 ≤ t → E t = E 1) (h1' : ∀ t, 1 ≤ t → E' t = E' 1) (hE : ∀ t, E t < E' t)
    {a a' b b' k : ℝ} (ha : k < 1 / 2 → a < a') (hb : 3 / 4 < k → b < b') :
    laneTarget E a b k < laneTarget E' a' b' k := by
  rcases lt_or_ge k (1 / 2) with hk | hk
  · rw [laneTarget_of_le h0 a b hk.le, laneTarget_of_le h0' a' b' hk.le]
    exact slidePath_lt (ha hk) (hE 0) _
  · rcases lt_or_ge (3 / 4) k with hk' | hk'
    · rw [laneTarget_of_ge h1 a b hk'.le, laneTarget_of_ge h1' a' b' hk'.le]
      exact slidePath_lt (hE 1) (hb hk') _
    · rw [laneTarget_of_mem E a b ⟨hk, hk'⟩, laneTarget_of_mem E' a' b' ⟨hk, hk'⟩]
      exact hE _

/-- A lane stays in the open interval. -/
theorem laneTarget_mem {E : ℝ → ℝ} (h0 : ∀ t ≤ 0, E t = E 0) (h1 : ∀ t, 1 ≤ t → E t = E 1)
    (hE : ∀ t, E t ∈ Ioo (0 : ℝ) 1) {a b k : ℝ} (ha : k < 1 / 2 → a ∈ Ioo (0 : ℝ) 1)
    (hb : 3 / 4 < k → b ∈ Ioo (0 : ℝ) 1) : laneTarget E a b k ∈ Ioo (0 : ℝ) 1 := by
  have hconv : ∀ {x y : ℝ} (t : ℝ), x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 →
      slidePath x y t ∈ Ioo (0 : ℝ) 1 := fun t hx hy =>
    (convex_Ioo (0 : ℝ) 1) hx hy (sub_nonneg.2 (smoothStep_le_one _ _ t))
      (smoothStep_nonneg _ _ t) (sub_add_cancel _ _)
  rcases lt_or_ge k (1 / 2) with hk | hk
  · rw [laneTarget_of_le h0 a b hk.le]
    exact hconv _ (ha hk) (hE 0)
  · rcases lt_or_ge (3 / 4) k with hk' | hk'
    · rw [laneTarget_of_ge h1 a b hk'.le]
      exact hconv _ (hE 1) (hb hk')
    · rw [laneTarget_of_mem E a b ⟨hk, hk'⟩]
      exact hE _

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {D : Diagram X Y}

namespace CouponLanes

variable (L : CouponLanes D)

/-- Positions in the drawn coupon between strands that keep the orders of the lanes. -/
structure IsTarget (e : Fin D.graph.ribbons → ℝ → ℝ) : Prop where
  contDiff : ∀ r, ContDiff ℝ ∞ (e r)
  const_low : ∀ r, ∀ t ≤ 0, e r t = e r 0
  const_high : ∀ r, ∀ t, 1 ≤ t → e r t = e r 1
  mem : ∀ r t, e r t ∈ Ioo (0 : ℝ) 1
  face_order : ∀ top t, (L.face top).Pairwise fun r r' => e r t < e r' t
  mid_left : ∀ r ∈ L.lefts, ∀ t, e r t < 5 / 16
  mid_right : ∀ r ∈ L.rights, ∀ t, 7 / 16 < e r t
  below_mem : ∀ r ∈ L.below, e r (1 / 3) ∈ Ioo (5 / 16 : ℝ) (7 / 16)
  above_mem : ∀ r ∈ L.above, e r (2 / 3) ∈ Ioo (5 / 16 : ℝ) (7 / 16)

/-- The heights of a target lane in the drawn coupon. -/
def middleSpan (r : Fin D.graph.ribbons) : Set ℝ :=
  if r ∈ L.below then Icc 0 (1 / 3) else if r ∈ L.above then Icc (2 / 3) 1 else Icc 0 1

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Targets and their diagram.** -/
theorem exists_target (hθ : TensorCat.IsRibbon θ)
    (g : tensorList ((L.below.map (endOf D)).map signedObj) ⟶
      tensorList ((L.above.map (endOf D)).map signedObj)) :
    ∃ e, L.IsTarget e ∧ ∃ (X' Y' : Boundary C) (hX' : X'.IsCentred) (hY' : Y'.IsCentred)
      (eX : X'.colWord = L.lefts.map (endOf D) ++
        (L.below.map (endOf D) ++ L.rights.map (endOf D)))
      (eY : Y'.colWord = L.lefts.map (endOf D) ++
        (L.above.map (endOf D) ++ L.rights.map (endOf D)))
      (E : Diagram X' Y'),
      places X' = (L.face false).map (fun r => e r 0) ∧
      places Y' = (L.face true).map (fun r => e r 1) ∧
      (∀ z, z ∈ E.figure.1 ↔
        ∃ r, z ∈ (planarFigure (L.middleSpan r) (e r) (endOf D r)).1) ∧
      E.figure.2 = {(unitSquare.domRestrict fun q => (1 / 2, 5 / 16 + q.1 / 8, 1 / 3 + q.2 / 3),
        Arrow.mk g)} ∧
      planarValue hθ E hX' hY' = (castIso signedObj eX).hom ≫
        listWhiskerLeft signedObj (L.lefts.map (endOf D))
          ((appIso signedObj (L.below.map (endOf D)) (L.rights.map (endOf D))).hom ≫
          ((tensorListIso signedObj _).inv ≫ g ≫ (tensorListIso signedObj _).hom) ▷
            listObj signedObj (L.rights.map (endOf D)) ≫
              (appIso signedObj (L.above.map (endOf D)) (L.rights.map (endOf D))).inv) ≫
          (castIso signedObj eY).inv := by
  obtain ⟨X', Y', hX', hY', eX, eY, E, hpX, hpY, hf, hc, hv⟩ :=
    exists_middle hθ (L.lefts.map (endOf D)) (L.below.map (endOf D)) (L.above.map (endOf D))
      (L.rights.map (endOf D)) g
  set l := L.lefts.map (endOf D) with hl
  set a := L.below.map (endOf D) with ha
  set b := L.above.map (endOf D) with hb
  set r' := L.rights.map (endOf D) with hr
  let Fl : Fin l.length → ℝ → ℝ := fun i _ => rowPos l i / 4
  let Fa : Fin a.length → ℝ → ℝ := fun i h => legShape false (rowPos a i) h / 2
  let Fb : Fin b.length → ℝ → ℝ := fun i h => legShape true (rowPos b i) h / 2
  let Fr : Fin r'.length → ℝ → ℝ := fun i _ => 1 / 2 + rowPos r' i / 2
  obtain ⟨e, he⟩ := exists_map_eq (β := ℝ → ℝ) L.nodup
    (m := List.ofFn Fl ++ List.ofFn Fa ++ List.ofFn Fr ++ List.ofFn Fb)
    (by simp [hl, ha, hb, hr])
  simp only [List.map_append] at he
  obtain ⟨he, eb⟩ := List.append_inj' he (by simp [hb])
  obtain ⟨he, er⟩ := List.append_inj' he (by simp [hr])
  obtain ⟨el, ea⟩ := List.append_inj' he (by simp [ha])
  have hl0 : ∀ y, legShape false y 0 = 1 / 2 + y / 2 := by
    intro y
    simp only [legShape, Bool.false_eq_true, if_false]
    rw [RibbonDiagramB.legStep_of_free false (by norm_num)]
    ring
  have hl1 : ∀ y, legShape true y 1 = 1 / 2 + y / 2 := by
    intro y
    simp only [legShape, if_true]
    rw [RibbonDiagramB.legStep_of_free true (by norm_num)]
    ring
  have hcases : ∀ {P : (ℝ → ℝ) → Prop}, (∀ i, P (Fl i)) → (∀ i, P (Fa i)) → (∀ i, P (Fb i)) →
      (∀ i, P (Fr i)) → ∀ r, P (e r) := by
    intro P h₁ h₂ h₃ h₄ r
    have hall := L.mem_all r
    simp only [List.mem_append] at hall
    rcases hall with ((h | h) | h) | h
    all_goals
      first
      | (obtain ⟨i, hi⟩ := List.mem_ofFn.1 (el ▸ List.mem_map_of_mem (f := e) h); exact hi ▸ h₁ i)
      | (obtain ⟨i, hi⟩ := List.mem_ofFn.1 (ea ▸ List.mem_map_of_mem (f := e) h); exact hi ▸ h₂ i)
      | (obtain ⟨i, hi⟩ := List.mem_ofFn.1 (eb ▸ List.mem_map_of_mem (f := e) h); exact hi ▸ h₃ i)
      | (obtain ⟨i, hi⟩ := List.mem_ofFn.1 (er ▸ List.mem_map_of_mem (f := e) h); exact hi ▸ h₄ i)
  have hpos := fun (w : List (C × Bool)) i => RowPicture.rowPos_mem w i
  have hleg := fun top y t (hy : y ∈ Ioo (0 : ℝ) 1) => RowPicture.legShape_mem top hy t
  have hbase : ∀ top (w : List (C × Bool)) i,
      legShape top (rowPos w i) (if top then 2 / 3 else 1 / 3) / 2 ∈
        Ioo (5 / 16 : ℝ) (7 / 16) := by
    intro top w i
    rw [RowPicture.legShape_base]
    obtain ⟨h0, h1⟩ := hpos w i
    exact ⟨by linarith, by linarith⟩
  have hmap : ∀ (t : ℝ) {ls : List (Fin D.graph.ribbons)} {n : ℕ} {F : Fin n → ℝ → ℝ},
      ls.map e = List.ofFn F → ls.map (fun r => e r t) = List.ofFn fun i => F i t := by
    intro t ls n F h
    have := congrArg (List.map fun f : ℝ → ℝ => f t) h
    rw [List.map_map, List.map_ofFn] at this
    exact this
  refine ⟨e, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, X', Y', hX', hY', eX, eY, E, ?_, ?_, ?_, hc,
    hv⟩
  · exact hcases (fun _ => contDiff_const)
      (fun i => (RibbonDiagramB.contDiff_legShape _ _).div_const _)
      (fun i => (RibbonDiagramB.contDiff_legShape _ _).div_const _) fun _ => contDiff_const
  · exact hcases (P := fun f => ∀ t ≤ 0, f t = f 0) (fun _ _ _ => rfl)
      (fun i t ht => congrArg (· / 2) (RowPicture.legShape_const _ _ (Or.inl ⟨ht, le_rfl⟩)))
      (fun i t ht => congrArg (· / 2) (RowPicture.legShape_const _ _ (Or.inl ⟨ht, le_rfl⟩)))
      fun _ _ _ => rfl
  · exact hcases (P := fun f => ∀ t, 1 ≤ t → f t = f 1) (fun _ _ _ => rfl)
      (fun i t ht => congrArg (· / 2) (RowPicture.legShape_const _ _ (Or.inr ⟨ht, le_rfl⟩)))
      (fun i t ht => congrArg (· / 2) (RowPicture.legShape_const _ _ (Or.inr ⟨ht, le_rfl⟩)))
      fun _ _ _ => rfl
  · refine hcases (P := fun f => ∀ t, f t ∈ Ioo (0 : ℝ) 1)
      (fun i t => ?_) (fun i t => ?_) (fun i t => ?_) fun i t => ?_
    · show rowPos l i / 4 ∈ _
      exact ⟨by linarith [(hpos l i).1], by linarith [(hpos l i).2]⟩
    · show legShape _ _ t / 2 ∈ _
      exact ⟨by linarith [(hleg false _ t (hpos a i)).1],
        by linarith [(hleg false _ t (hpos a i)).2]⟩
    · show legShape _ _ t / 2 ∈ _
      exact ⟨by linarith [(hleg true _ t (hpos b i)).1], by linarith [(hleg true _ t (hpos b i)).2]⟩
    · show 1 / 2 + rowPos r' i / 2 ∈ _
      exact ⟨by linarith [(hpos r' i).1], by linarith [(hpos r' i).2]⟩
  · intro top t
    rw [← List.pairwise_map (f := fun r => e r t) (R := (· < ·))]
    have hsort : ∀ (top : Bool) (w : List (C × Bool)),
        ((List.ofFn fun i => rowPos l i / 4) ++
          (List.ofFn fun i => legShape top (rowPos w i) t / 2) ++
          List.ofFn fun i => 1 / 2 + rowPos r' i / 2).Pairwise (· < ·) := by
      intro top w
      simp only [List.pairwise_append, List.pairwise_ofFn, List.mem_append, List.mem_ofFn]
      refine ⟨⟨fun i j h => ?_, fun i j h => ?_, ?_⟩, fun i j h => ?_, ?_⟩
      · linarith [RowPicture.strictMono_rowPos l h]
      · have := RowPicture.strictMono_legShape top t (RowPicture.strictMono_rowPos w h)
        simp only at this
        linarith
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        linarith [(hleg top _ t (hpos w j)).1, (hpos l i).2]
      · linarith [RowPicture.strictMono_rowPos r' h]
      · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ ⟨j, rfl⟩
        · linarith [(hpos l i).2, (hpos r' j).1]
        · linarith [(hleg top _ t (hpos w i)).2, (hpos r' j).1]
    cases top
    · simp only [face, Bool.false_eq_true, if_false, List.map_append, hmap t el, hmap t ea,
        hmap t er]
      exact hsort false a
    · simp only [face, if_true, List.map_append, hmap t el, hmap t eb, hmap t er]
      exact hsort true b
  · intro r h t
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (el ▸ List.mem_map_of_mem (f := e) h)
    rw [← hi]
    show rowPos l i / 4 < _
    linarith [(hpos l i).2]
  · intro r h t
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (er ▸ List.mem_map_of_mem (f := e) h)
    rw [← hi]
    show _ < 1 / 2 + rowPos r' i / 2
    linarith [(hpos r' i).1]
  · intro r h
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (ea ▸ List.mem_map_of_mem (f := e) h)
    rw [← hi]
    exact hbase false a i
  · intro r h
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (eb ▸ List.mem_map_of_mem (f := e) h)
    rw [← hi]
    exact hbase true b i
  · rw [hpX]
    simp only [face, Bool.false_eq_true, if_false, List.map_append, hmap 0 el, hmap 0 ea,
      hmap 0 er, List.append_assoc]
    refine congrArg (_ ++ ·) (congrArg (· ++ _) (congrArg List.ofFn (funext fun i => ?_)))
    show _ = legShape false (rowPos a i) 0 / 2
    rw [hl0]
    ring
  · rw [hpY]
    simp only [face, if_true, List.map_append, hmap 1 el, hmap 1 eb, hmap 1 er, List.append_assoc]
    refine congrArg (_ ++ ·) (congrArg (· ++ _) (congrArg List.ofFn (funext fun i => ?_)))
    show _ = legShape true (rowPos b i) 1 / 2
    rw [hl1]
    ring
  · intro z
    rw [hf z]
    have hn := L.nodup
    simp only [List.nodup_append, List.mem_append] at hn
    have sl : ∀ r ∈ L.lefts, L.middleSpan r = Icc 0 1 := fun r h => by
      rw [middleSpan, if_neg fun h' => hn.1.1.2.2 r h r h' rfl,
        if_neg fun h' => hn.2.2 r (Or.inl (Or.inl h)) r h' rfl]
    have sr : ∀ r ∈ L.rights, L.middleSpan r = Icc 0 1 := fun r h => by
      rw [middleSpan, if_neg fun h' => hn.1.2.2 r (Or.inr h') r h rfl,
        if_neg fun h' => hn.2.2 r (Or.inr h) r h' rfl]
    have sa : ∀ r ∈ L.below, L.middleSpan r = Icc 0 (1 / 3) := fun r h => if_pos h
    have sb : ∀ r ∈ L.above, L.middleSpan r = Icc (2 / 3) 1 := fun r h => by
      rw [middleSpan, if_neg fun h' => hn.2.2 r (Or.inl (Or.inr h')) r h rfl, if_pos h]
    rw [exists_get_map_iff (F := Fl) el (fun f c => z ∈ (planarFigure (Icc 0 1) f c).1),
      exists_get_map_iff (F := Fa) ea (fun f c => z ∈ (planarFigure (Icc 0 (1 / 3)) f c).1),
      exists_get_map_iff (F := Fb) eb (fun f c => z ∈ (planarFigure (Icc (2 / 3) 1) f c).1),
      exists_get_map_iff (F := Fr) er (fun f c => z ∈ (planarFigure (Icc 0 1) f c).1)]
    constructor
    · rintro (⟨r, h, hz⟩ | ⟨r, h, hz⟩ | ⟨r, h, hz⟩ | ⟨r, h, hz⟩) <;> refine ⟨r, ?_⟩
      exacts [by rwa [sl r h], by rwa [sa r h], by rwa [sb r h], by rwa [sr r h]]
    · rintro ⟨r, hz⟩
      have hall := L.mem_all r
      simp only [List.mem_append] at hall
      rcases hall with ((h | h) | h) | h
      exacts [Or.inl ⟨r, h, by rwa [← sl r h]⟩, Or.inr (Or.inl ⟨r, h, by rwa [← sa r h]⟩),
        Or.inr (Or.inr (Or.inr ⟨r, h, by rwa [← sr r h]⟩)),
        Or.inr (Or.inr (Or.inl ⟨r, h, by rwa [← sb r h]⟩))]

end CouponLanes

end DefectTQFT.FrobeniusNetwork

end
