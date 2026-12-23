/-
The straight middle and the four cuts of a nested picture of stairs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.MiddlePicture
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairLevels

/-!
# The middle of the stairs made straight

In a stripped picture of nested stairs the four sides are threads between the middle levels with
all else between the inner two, and the four levels are ready for cuts with the rows of two
layers round the strands.  So a move that rests off a neighbourhood of these times gives a
diagram with a straight middle and centred cuts that read these rows.

## Main results

* `FurtherProofs.Orbifold.StairPicture.exists_levelRow`: the rows.
* `FurtherProofs.Orbifold.StairPicture.isSidedBand`, `hasCutLevels`: the band and the levels.
* `FurtherProofs.Orbifold.exists_straightStairs`: the straightened diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT FieldTheoryResults.Orbifold
open scoped ContDiff

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {T : C} {sl : Fin g → C}
  {coupon : RegionIndex g → Bool → Arrow C}

namespace StairPicture

section Points

variable {F : Figure C} (P : StairPicture F T sl coupon)

/-- The points at a level with their letters, in their order across. -/
def levelPoints (h : Bool) (i : Fin 2) : List ((C × Bool) × (ℝ × ℝ × ℝ)) :=
  let z := P.step h i 0
  let threads := (regionOrder g).map fun s => (regionFactor T sl s, P.thread s h z)
  if i = 0 then
    [((T, true), P.side 1 false z)] ++
      (([((T, true), P.side 0 false z)] ++ (threads ++ [((T, false), P.side 0 true z)])) ++
        [((T, false), P.side 1 true z)])
  else [((T, true), P.side 1 false z)] ++ (threads ++ [((T, false), P.side 1 true z)])

/-- The threads are inside the sides that reach their level. -/
theorem thread_lt_side {j : Fin 2} {right h : Bool} {z : ℝ} {s : RegionStrand g}
    (hs : z ∈ threadSpan P.cut P.step s h) (hj : z ∈ sideSpan P.step g j right) :
    0 < outward right * ((P.side j right z).2.1 - (P.thread s h z).2.1) := by
  have h₁ := P.side_beyond j right z hj s
  obtain ⟨h₂, h₃⟩ := abs_lt.1 (P.thread_place s h z hs)
  cases right <;> simp [outward] at h₁ ⊢ <;> linarith

/-- The times of the middle are in the spans of all sides. -/
theorem middle_mem_sideSpan (j : Fin 2) (right : Bool) {z : ℝ}
    (hz : z ∈ Icc (P.cut 1) (P.cut 2)) : z ∈ sideSpan P.step g j right := by
  have h₀ : ∀ h, P.step h 0 0 ∈ sideSpan P.step g j right := fun h => by
    fin_cases j
    exacts [(P.level_mem_sideSpan h 0 right).1, (P.level_mem_sideSpan h 0 right).2 rfl]
  have e₀ := (h₀ false).1
  have e₁ := (h₀ true).2
  rw [P.step_zero] at e₀ e₁
  exact ⟨e₀.trans hz.1, hz.2.trans e₁⟩

/-- The levels are the cuts. -/
theorem exists_step_eq_cut (m : Fin 4) :
    ∃ h i, P.cut m = P.step h i 0 ∧ ((m = 0 ∨ m = 3) ↔ i = 1) := by
  fin_cases m
  exacts [⟨false, 1, by simp [P.step_zero], by decide⟩,
    ⟨false, 0, by simp [P.step_zero], by decide⟩, ⟨true, 0, by simp [P.step_zero], by decide⟩,
    ⟨true, 1, by simp [P.step_zero], by decide⟩]

variable {P}

/-- The points at a level stand in their order across. -/
theorem pairwise_levelPoints (hn : P.IsNested) (h : Bool) (i : Fin 2) :
    (P.levelPoints h i).Pairwise fun x y => x.2.2.1 < y.2.2.1 := by
  set z := P.step h i 0
  have hth : ∀ s, z ∈ threadSpan P.cut P.step s h := P.level_mem_threadSpan h i
  have hsp₁ : ∀ right, z ∈ sideSpan P.step g 1 right := fun right => by
    fin_cases i
    exacts [(P.level_mem_sideSpan h 0 right).2 rfl, (P.level_mem_sideSpan h 1 right).1]
  have h1L : ∀ s, (P.side 1 false z).2.1 < (P.thread s h z).2.1 := fun s => by
    simpa [outward] using P.thread_lt_side (hth s) (hsp₁ false)
  have h1R : ∀ s, (P.thread s h z).2.1 < (P.side 1 true z).2.1 := fun s => by
    simpa [outward] using P.thread_lt_side (hth s) (hsp₁ true)
  set s₀ : RegionStrand g := .inl (.inr (0, false))
  have h11 := (h1L s₀).trans (h1R s₀)
  have hthreads : ((regionOrder g).map fun s =>
      (regionFactor T sl s, P.thread s h z)).Pairwise fun x y => x.2.2.1 < y.2.2.1 := by
    rw [List.pairwise_map]
    refine List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_
    have e₁ := P.place_apart ⟨a, ha⟩ ⟨b, hb⟩ hab
    have e₂ := abs_lt.1 (P.thread_place (regionOrder g)[a] h z (hth _))
    have e₃ := abs_lt.1 (P.thread_place (regionOrder g)[b] h z (hth _))
    simp only [Fin.getElem_fin] at e₁
    linarith [e₂.2, e₃.1, P.gap_pos]
  unfold levelPoints
  rcases (show i = 1 ∨ i = 0 by fin_cases i <;> simp) with rfl | rfl
  · simp only [one_ne_zero, if_false, List.cons_append, List.nil_append,
      List.pairwise_cons, List.pairwise_append, List.forall_mem_cons, List.forall_mem_append,
      List.forall_mem_map]
    exact ⟨⟨fun s _ => h1L s, h11, List.forall_mem_nil _⟩, hthreads,
      ⟨List.forall_mem_nil _, List.Pairwise.nil⟩, fun s _ => ⟨h1R s, List.forall_mem_nil _⟩⟩
  · have hsp₀ : ∀ right, z ∈ sideSpan P.step g 0 right := fun right =>
      (P.level_mem_sideSpan h 0 right).1
    have h0L : ∀ s, (P.side 0 false z).2.1 < (P.thread s h z).2.1 := fun s => by
      simpa [outward] using P.thread_lt_side (hth s) (hsp₀ false)
    have h0R : ∀ s, (P.thread s h z).2.1 < (P.side 0 true z).2.1 := fun s => by
      simpa [outward] using P.thread_lt_side (hth s) (hsp₀ true)
    have h10 : (P.side 1 false z).2.1 < (P.side 0 false z).2.1 := by
      simpa [outward] using hn.side false z (hsp₁ false) (hsp₀ false)
    have h01 : (P.side 0 true z).2.1 < (P.side 1 true z).2.1 := by
      simpa [outward] using hn.side true z (hsp₁ true) (hsp₀ true)
    have hL := (h0L s₀).trans (h0R s₀)
    simp only [if_true, List.cons_append, List.nil_append,
      List.pairwise_cons, List.pairwise_append, List.forall_mem_cons, List.forall_mem_append,
      List.forall_mem_map]
    exact ⟨⟨h10, ⟨fun s _ => h1L s, h10.trans hL, List.forall_mem_nil _⟩, h11,
        List.forall_mem_nil _⟩,
      ⟨⟨fun s _ => h0L s, hL, List.forall_mem_nil _⟩, hL.trans h01, List.forall_mem_nil _⟩,
      ⟨hthreads, ⟨List.forall_mem_nil _, List.Pairwise.nil⟩,
        fun s _ => ⟨h0R s, List.forall_mem_nil _⟩⟩,
      ⟨List.forall_mem_nil _, List.Pairwise.nil⟩, fun s _ => ⟨h1R s, List.forall_mem_nil _⟩,
      ⟨h01, List.forall_mem_nil _⟩, List.forall_mem_nil _⟩

end Points

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} {D : Diagram A B}
  {P : StairPicture D.figure T sl coupon}

/-- The passes at the points of a level. -/
theorem levelPoints_pass (h : Bool) (i : Fin 2) {x : (C × Bool) × (ℝ × ℝ × ℝ)}
    (hx : x ∈ P.levelPoints h i) :
    x.2.2.2 = P.step h i 0 ∧ (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = x.2) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = x.2 →
        (deriv (D.strand r) s).2.2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
          (D.colouring.ribbon r, D.rowSign r s) = x.1 := by
  set z := P.step h i 0
  have hside : ∀ j right, z ∈ sideSpan P.step g j right → x = ((T, !right), P.side j right z) →
      x.2.2.2 = z ∧ (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = x.2) ∧
        ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = x.2 →
          (deriv (D.strand r) s).2.2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
            (D.colouring.ribbon r, D.rowSign r s) = x.1 := fun j right hz e => by
    subst e
    obtain ⟨r, s, hs, e, -⟩ := exists_strand_of_shows (P.side_shows j right).1 hz
    refine ⟨(P.side_shows j right).2 z hz, ⟨r, s, hs, e⟩, fun r s hs e => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := side_pass P hz hs e
    exact ⟨h₁, h₂, Prod.ext h₃ h₄⟩
  have hthread : ∀ t, x = (regionFactor T sl t, P.thread t h z) →
      x.2.2.2 = z ∧ (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = x.2) ∧
        ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = x.2 →
          (deriv (D.strand r) s).2.2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
            (D.colouring.ribbon r, D.rowSign r s) = x.1 := fun t e => by
    subst e
    have hz := P.level_mem_threadSpan h i t
    obtain ⟨r, s, hs, e, -⟩ := exists_strand_of_shows (P.thread_shows t h).1 hz
    refine ⟨(P.thread_shows t h).2 z hz, ⟨r, s, hs, e⟩, fun r s hs e => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := thread_pass P h i t hs e
    exact ⟨h₁, h₂, Prod.ext h₃ h₄⟩
  have hsp₁ : ∀ right, z ∈ sideSpan P.step g 1 right := fun right => by
    fin_cases i
    exacts [(P.level_mem_sideSpan h 0 right).2 rfl, (P.level_mem_sideSpan h 1 right).1]
  unfold levelPoints at hx
  rcases (show i = 1 ∨ i = 0 by fin_cases i <;> simp) with rfl | rfl
  · simp only [one_ne_zero, if_false, List.singleton_append, List.mem_cons, List.mem_append,
      List.mem_map, List.not_mem_nil, or_false] at hx
    rcases hx with e | ⟨t, -, e⟩ | e
    exacts [hside 1 false (hsp₁ _) e, hthread t e.symm, hside 1 true (hsp₁ _) e]
  · simp only [if_true, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.mem_map, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | (⟨t, -, e⟩ | e) | e
    exacts [hside 1 false (hsp₁ _) e, hside 0 false (P.level_mem_sideSpan h 0 _).1 e,
      hthread t e.symm, hside 0 true (P.level_mem_sideSpan h 0 _).1 e, hside 1 true (hsp₁ _) e]

/-- Every pass at a level is at one of its points. -/
theorem exists_levelPoint (h : Bool) (i : Fin 2) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hz : (D.strand r s).2.2 = P.step h i 0) :
    ∃ x ∈ P.levelPoints h i, x.2 = D.strand r s := by
  rcases P.level_point h i (show ((D.strand r s, _, _, _) : _) ∈ D.figure.1 from
    ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩) hz with ⟨t, e⟩ | ⟨j, right, hj, e⟩
  · refine ⟨(regionFactor T sl t, P.thread t h (P.step h i 0)), ?_, e.symm⟩
    have hm : (regionFactor T sl t, P.thread t h (P.step h i 0)) ∈ (regionOrder g).map
        fun s => (regionFactor T sl s, P.thread s h (P.step h i 0)) :=
      List.mem_map_of_mem (mem_regionOrder t)
    unfold levelPoints
    split <;> simp only [List.mem_append, hm, true_or, or_true]
  · refine ⟨((T, !right), P.side j right (P.step h i 0)), ?_, e.symm⟩
    rcases (show i = 1 ∨ i = 0 by fin_cases i <;> simp) with rfl | rfl
    · have hj1 : j = 1 := by
        fin_cases j
        exacts [absurd hj (P.level_notMem_sideSpan h right), rfl]
      subst hj1
      cases right <;> simp [levelPoints]
    · fin_cases j <;> cases right <;> simp [levelPoints]

variable (hseam : ∀ r, D.graph.annular r = true →
    (D.strand r 0).2.2 ∉ range P.cut ∧ (D.strand r 1).2.2 ∉ range P.cut)
include hseam

theorem seam_ne (h : Bool) (i : Fin 2) :
    ∀ r, D.graph.annular r = true →
      (D.strand r 0).2.2 ≠ P.step h i 0 ∧ (D.strand r 1).2.2 ≠ P.step h i 0 := fun r hr => by
  obtain ⟨h₀, h₁⟩ := hseam r hr
  constructor <;> intro e <;> rw [P.step_zero] at e
  exacts [h₀ ⟨_, e.symm⟩, h₁ ⟨_, e.symm⟩]

/-- **The row at a level.** -/
theorem exists_levelRow (hn : P.IsNested) (h : Bool) (i : Fin 2) :
    ∃ (n : ℕ) (r : Fin n → Fin D.graph.ribbons) (s : Fin n → ℝ),
      D.IsRowAt (P.step h i 0) r s ∧ D.rowWord r s = (P.levelPoints h i).map Prod.fst :=
  exists_row_of_list (seam_ne hseam h i) _ (pairwise_levelPoints hn h i)
    (fun _ hx => ⟨(levelPoints_pass h i hx).1, (levelPoints_pass h i hx).2.1,
      fun r s hs e => ((levelPoints_pass h i hx).2.2 r s hs e).2.2⟩)
    fun r _ hs hz => exists_levelPoint h i r hs hz

/-- **The levels are ready for cuts.** -/
theorem hasCutLevels (hn : P.IsNested) : HasCutLevels D (range P.cut) where
  finite := finite_range _
  mem := range_subset_iff.2 P.cut_mem
  coupon c q hq := by
    rintro ⟨m, e⟩
    obtain ⟨h, i, em, -⟩ := P.exists_step_eq_cut m
    rcases P.boxes _ (show (unitSquare.domRestrict (D.plaque c),
      Arrow.mk (D.colouring.coupon c)) ∈ D.figure.2 from ⟨c, rfl⟩) with hmid | ⟨h', x, n, -, -, hb⟩
    · have hm : P.cut m ∈ Ioo (P.cut 1) (P.cut 2) := e ▸ hmid ⟨q, hq⟩
      have h₁ := P.cut_mono.lt_iff_lt.1 hm.1
      have h₂ := P.cut_mono.lt_iff_lt.1 hm.2
      omega
    · have hm := (hb ⟨q, hq⟩).2.2
      change (D.plaque c q).2.2 ∈ _ at hm
      rw [← e, em, (mem_band_iff (P.step_lt h' (layerOf x) n n.2)).1] at hm
      obtain ⟨rfl, hi⟩ := P.layer_eq rfl
        ((P.step_mono h' (layerOf x) (Nat.zero_le _) n.2.le).trans hm.1.le) fun h0 => by
          rw [h0] at hm
          exact hm.2.trans_le ((P.step_mono h' 0 (Nat.succ_le_of_lt n.2) le_rfl).trans
            (P.last_lt h').le)
      subst hi
      exact ((P.step_mono h' (layerOf x) (Nat.zero_le _) n.2.le).trans_lt hm.1).false
  regular r s hs hz := by
    obtain ⟨m, e⟩ := hz
    obtain ⟨h, i, em, -⟩ := P.exists_step_eq_cut m
    obtain ⟨x, hx, ex⟩ := exists_levelPoint h i r hs (e.symm.trans em)
    exact ((levelPoints_pass h i hx).2.2 r s hs ex.symm).1
  places r r' s hs s' hs' hz e := by
    obtain ⟨m, em⟩ := hz
    obtain ⟨h, i, em', -⟩ := P.exists_step_eq_cut m
    have hz : (D.strand r s).2.2 = P.step h i 0 := em.symm.trans em'
    obtain ⟨x, hx, ex⟩ := exists_levelPoint h i r hs hz
    obtain ⟨y, hy, ey⟩ := exists_levelPoint h i r' hs'
      ((congrArg Prod.snd e).symm.trans hz)
    have hxy : x = y := by
      have hacross : x.2.2.1 = y.2.2.1 := by rw [ex, ey]; exact congrArg Prod.fst e
      obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hx
      obtain ⟨b, rfl⟩ := List.mem_iff_get.1 hy
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact absurd hacross (List.pairwise_iff_get.1 (pairwise_levelPoints hn h i) a b hab).ne
      · rfl
      · exact absurd hacross (List.pairwise_iff_get.1 (pairwise_levelPoints hn h i) b a hab).ne'
    obtain ⟨rfl, rfl⟩ := pass_eq (seam_ne hseam h i) hs hs' hz (ex.symm.trans (hxy ▸ ey))
    rfl
  framed r s hs hz := by
    obtain ⟨m, e⟩ := hz
    obtain ⟨h, i, em, -⟩ := P.exists_step_eq_cut m
    obtain ⟨x, hx, ex⟩ := exists_levelPoint h i r hs (e.symm.trans em)
    exact ((levelPoints_pass h i hx).2.2 r s hs ex.symm).2.1

omit hseam

/-- A coupon in the middle is on none of the sides. -/
theorem plaque_ne_side {c : Fin D.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare) {j : Fin 2}
    {right : Bool} {z : ℝ} (hz : z ∈ Icc (P.cut 1) (P.cut 2)) :
    D.plaque c q ≠ P.side j right z := fun e => by
  have hh : ∀ w ∈ Icc (P.cut 1) (P.cut 2), (P.side j right w).2.2 = w := fun w hw =>
    (P.side_shows j right).2 w (P.middle_mem_sideSpan j right hw)
  have hin : z ∈ Ioo (P.cut 1) (P.cut 2) := by
    rcases P.boxes _ (show (unitSquare.domRestrict (D.plaque c),
      Arrow.mk (D.colouring.coupon c)) ∈ D.figure.2 from ⟨c, rfl⟩) with hmid | ⟨h, x, n, -, -, hb⟩
    · have := hmid ⟨q, hq⟩
      change (D.plaque c q).2.2 ∈ _ at this
      rwa [e, hh z hz] at this
    · exfalso
      have hm := (hb ⟨q, hq⟩).2.2
      change (D.plaque c q).2.2 ∈ _ at hm
      rw [e, hh z hz, (mem_band_iff (P.step_lt h (layerOf x) n n.2)).1] at hm
      have h₀ := (P.inner_le h (layerOf x)).trans
        ((P.step_mono h (layerOf x) (Nat.zero_le _) n.2.le).trans hm.1.le)
      have hlt := ((P.inner_le h (layerOf x)).trans
        (P.step_mono h (layerOf x) (Nat.zero_le _) n.2.le)).trans_lt hm.1
      rw [P.step_zero] at hlt
      cases h <;> simp [outward] at hlt <;> linarith [hz.1, hz.2]
  obtain ⟨r, s, hs, e₁, -⟩ :=
    exists_strand_of_shows (P.side_shows j right).1 (P.middle_mem_sideSpan j right hz)
  obtain ⟨b, top, hleg, rfl, -⟩ := D.strand_plaque r c s q hs hq (e₁.trans e.symm)
  have hann : D.graph.annular r = false :=
    Bool.eq_false_iff.2 fun hr => D.graph.annular_not_leg r b c top hr hleg
  obtain ⟨θ, hθc, hθ⟩ := exists_lift (γ := P.side j right) hann
    (fun w hw => ((P.side_shows j right).1 w
      (P.middle_mem_sideSpan j right hw)).1.continuousAt.continuousWithinAt)
    (fun w hw => by
      obtain ⟨r', s', hs', e', -⟩ :=
        exists_strand_of_shows (P.side_shows j right).1 (P.middle_mem_sideSpan j right hw)
      exact ⟨r', s', hs', e'⟩) ⟨z, hz, _, hs, e₁⟩
  have hz0 : θ z = level b :=
    (strand_eq_of_not_annular hann (hθ z hz).1 hs ((hθ z hz).2.trans e₁.symm)).2
  set φ : ℝ → ℝ := fun w => |θ w - level b|
  have hφc : ContinuousOn φ (Icc (P.cut 1) (P.cut 2)) := (hθc.sub continuousOn_const).abs
  have hφ : InjOn φ (Icc (P.cut 1) (P.cut 2)) := fun v hv w hw he => by
    have hval : θ v = θ w := by
      obtain ⟨v₀, v₁⟩ := (hθ v hv).1
      obtain ⟨w₀, w₁⟩ := (hθ w hw).1
      cases b
      · simpa [φ, level, abs_of_nonneg v₀, abs_of_nonneg w₀] using he
      · simp only [φ, level, if_true, abs_of_nonpos (sub_nonpos.2 v₁),
          abs_of_nonpos (sub_nonpos.2 w₁)] at he
        linarith
    rw [← hh v hv, ← hh w hw, ← (hθ v hv).2, hval, (hθ w hw).2]
  have hφz : φ z = 0 := by simp [φ, hz0]
  have hab : P.cut 1 ≤ P.cut 2 := hz.1.trans hz.2
  set c₀ := min (φ (P.cut 1)) (φ (P.cut 2))
  have hc₀ : 0 < c₀ := lt_min
    (lt_of_le_of_ne (abs_nonneg _) fun h0 => hin.1.ne
      (hφ (left_mem_Icc.2 hab) hz (h0.symm.trans hφz.symm)))
    (lt_of_le_of_ne (abs_nonneg _) fun h0 => hin.2.ne
      (hφ hz (right_mem_Icc.2 hab) (hφz.trans h0)))
  obtain ⟨v, hv, ev⟩ := intermediate_value_Icc' hin.1.le (hφc.mono (Icc_subset_Icc le_rfl hz.2))
    (show c₀ ∈ Icc (φ z) (φ (P.cut 1)) from ⟨hφz ▸ hc₀.le, min_le_left _ _⟩)
  obtain ⟨w, hw, ew⟩ := intermediate_value_Icc hin.2.le (hφc.mono (Icc_subset_Icc hz.1 le_rfl))
    (show c₀ ∈ Icc (φ z) (φ (P.cut 2)) from ⟨hφz ▸ hc₀.le, min_le_right _ _⟩)
  have hvw := hφ ⟨hv.1, hv.2.trans hz.2⟩ ⟨hz.1.trans hw.1, hw.2⟩ (ev.trans ew.symm)
  have hvz : v = z := le_antisymm hv.2 (hvw ▸ hw.1)
  rw [hvz, hφz] at ev
  linarith

/-- The four sides in their order across. -/
theorem exists_side_index (j : Fin 2) (right : Bool) :
    ∃ m : Fin 4, (![P.side 1 false, P.side 0 false, P.side 0 true, P.side 1 true] :
      Fin 4 → ℝ → ℝ × ℝ × ℝ) m = P.side j right := by
  fin_cases j <;> cases right
  exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩]

/-- **The band between the middle levels.** -/
theorem isSidedBand (hn : P.IsNested) (hs : P.IsStripped) :
    IsSidedBand D (P.cut 1) (P.cut 2)
      ![P.side 1 false, P.side 0 false, P.side 0 true, P.side 1 true] := by
  set γ : Fin 4 → ℝ → ℝ × ℝ × ℝ := ![P.side 1 false, P.side 0 false, P.side 0 true, P.side 1 true]
  have key : ∀ m, ∃ j right, γ m = P.side j right := fun m => by
    fin_cases m
    exacts [⟨1, false, rfl⟩, ⟨0, false, rfl⟩, ⟨0, true, rfl⟩, ⟨1, true, rfl⟩]
  have hmem := fun {z : ℝ} (hz : z ∈ Icc (P.cut 1) (P.cut 2)) j right =>
    P.middle_mem_sideSpan j right hz
  refine ⟨(P.cut_mem 1).1, P.cut_mono (by decide), (P.cut_mem 2).2, fun m z hz => ?_,
    fun m z hz => ?_, fun m z hz => ?_, fun m z hz r s hrs e => ?_, fun m z hz r s hrs e => ?_,
    fun z hz => ?_, fun p hp hpz => ?_, fun c q hq hz => ?_⟩
  · obtain ⟨j, right, em⟩ := key m
    exact em ▸ ((P.side_shows j right).1 z (hmem hz j right)).1.continuousAt.continuousWithinAt
  · obtain ⟨j, right, em⟩ := key m
    exact em ▸ (P.side_shows j right).2 z (hmem hz j right)
  · obtain ⟨j, right, em⟩ := key m
    obtain ⟨r, s, hrs, e, -⟩ := exists_strand_of_shows (P.side_shows j right).1 (hmem hz j right)
    exact ⟨r, s, hrs, em ▸ e⟩
  · obtain ⟨j, right, em⟩ := key m
    rw [em] at e
    exact (side_pass P (hmem hz j right) hrs e).1
  · obtain ⟨j, right, em⟩ := key m
    rw [em] at e
    exact (side_pass P (hmem hz j right) hrs e).2.1
  · set s₀ : RegionStrand g := .inl (.inr (0, false))
    have e₁ : (P.side 1 false z).2.1 < (P.side 0 false z).2.1 := by
      simpa [outward] using hn.side false z (hmem hz 1 _) (hmem hz 0 _)
    have e₂ : (P.side 0 true z).2.1 < (P.side 1 true z).2.1 := by
      simpa [outward] using hn.side true z (hmem hz 1 _) (hmem hz 0 _)
    have e₃ : (P.side 0 false z).2.1 < (P.side 0 true z).2.1 := by
      have a₁ := P.side_beyond 0 false z (hmem hz 0 _) s₀
      have a₂ := P.side_beyond 0 true z (hmem hz 0 _) s₀
      simp [outward] at a₁ a₂
      linarith [P.gap_pos]
    refine Fin.strictMono_iff_lt_succ.2 fun m => ?_
    fin_cases m
    exacts [e₁, e₃, e₂]
  · have hy : (∃ x ∈ D.figure.1, x.1 = p) ∨ ∃ w ∈ D.figure.2, ∃ a, w.1 a = p := by
      rcases hp with hp | hp
      · obtain ⟨r, s, hrs, rfl⟩ := mem_iUnion.1 hp
        exact .inl ⟨_, ⟨r, s, hrs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        exact .inr ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩
    refine (hs p hy hpz).imp_left ?_
    rintro ⟨j, right, e⟩
    obtain ⟨m, em⟩ := exists_side_index (P := P) j right
    exact ⟨m, e.trans (congrFun em.symm _)⟩
  · refine (hs _ (.inr ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩) hz).resolve_left ?_
    rintro ⟨j, right, e⟩
    exact plaque_ne_side hq hz e

end StairPicture

/-! ### The straight middle -/

variable [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] {k : Type w} [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {A B : Boundary C}

/-- **The middle of nested and stripped stairs made straight, with the four cuts.**  A diagram
with the same figure is moved by a move at the cuts resting off a given neighbourhood of the cuts
and of the middle, its framings changed there alone and kept to the viewer; the value is kept,
the middle is straight and the centred cuts have the words of two layers. -/
theorem exists_straightStairs (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (d : SpecialOrbifoldDatum k θ) {sl : Fin g → C} {coupon : RegionIndex g → Bool → Arrow C}
    (D : Diagram A B) (P : StairPicture D.figure d.T sl coupon) (hn : P.IsNested)
    (hs : P.IsStripped) {U : Set ℝ} (hU : IsOpen U) (hcut : ∀ m, P.cut m ∈ U)
    (hmid : Icc (P.cut 1) (P.cut 2) ⊆ U) :
    ∃ (D₀ : Diagram A B) (β ξ : ℝ × ℝ → ℝ) (F : Fin D₀.graph.ribbons → ℝ → ℝ × ℝ × ℝ)
      (E : Diagram A B)
      (hE : E.shape = Shape.mk D₀.graph D₀.colouring (fun r s => cutMove β ξ 1 (D₀.strand r s)) F
        (fun c q => cutMove β ξ 1 (D₀.plaque c q))) (X : Fin 4 → Boundary C),
      D₀.figure = D.figure ∧ ((∀ r, D.graph.dir r = true) → ∀ r, D₀.graph.dir r = true) ∧
      ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ ξ ∧ (∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0)) ∧
      (∀ p, p.2 ∉ U → β =ᶠ[𝓝 p] 0 ∧ ξ =ᶠ[𝓝 p] 0) ∧
      (∀ r s, (D₀.strand r s).2.2 ∉ U → F r s = D₀.framing r s) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, IsToViewer (deriv (D₀.strand r) s) (D₀.framing r s) →
        IsToViewer (deriv ((E.ofShape _ hE).strand r) s) (F r s)) ∧
      E.presentedVal hθ hA hB = D.presentedVal hθ hA hB ∧
      (∀ p, (X p).IsCentred) ∧
      (∀ p, (E.ofShape _ hE).toSurface.IsCut (P.cut p) ∧
        (X p).toSurface.IsSection (E.ofShape _ hE).toSurface.figure (P.cut p)) ∧
      (∀ p : Fin 4, p = 0 ∨ p = 3 → (X p).colWord =
        [(d.T, true)] ++ ((regionOrder g).map (regionFactor d.T sl) ++ [(d.T, false)])) ∧
      (∀ p : Fin 4, p = 1 ∨ p = 2 → (X p).colWord =
        [(d.T, true)] ++ (([(d.T, true)] ++
          ((regionOrder g).map (regionFactor d.T sl) ++ [(d.T, false)])) ++ [(d.T, false)])) ∧
      IsStraightMiddle d (E.ofShape _ hE) (P.cut 1) (P.cut 2) (X 1) (X 2) := by
  obtain ⟨D₀, hfig, hdir, hseam⟩ := exists_seamsOff D (finite_range P.cut) fun r s hs hz => by
    obtain ⟨m, e⟩ := hz
    obtain ⟨h, i, em, -⟩ := P.exists_step_eq_cut m
    obtain ⟨x, hx, ex⟩ := StairPicture.exists_levelPoint h i r hs (e.symm.trans em)
    exact ((StairPicture.levelPoints_pass h i hx).2.2 r s hs ex.symm).1
  obtain ⟨Q, hnQ, hsQ, hQ⟩ : ∃ Q : StairPicture D₀.figure d.T sl coupon,
      Q.IsNested ∧ Q.IsStripped ∧ Q.cut = P.cut := by
    rw [hfig]
    exact ⟨P, hn, hs, rfl⟩
  rw [← hQ] at hseam hcut hmid ⊢
  have hval : D₀.presentedVal hθ hA hB = D.presentedVal hθ hA hB :=
    presentedVal_eq_of_figure_eq hθ hA hB hfig
  set ℓ : Fin 4 → C × Bool := middleLetters d
  have hband := StairPicture.isSidedBand hnQ hsQ
  obtain ⟨β, ξ, F, E, hE, hβ, hξ, hslope, hoff, hF, hview, hv, hstraight, hrows⟩ :=
    exists_straightMiddle hθ hA hB D₀ hband (ℓ := ℓ) (fun m z hz r s hrs e => by
      have key : ∀ j right, (d.T, !right) = ℓ m → D₀.strand r s = Q.side j right z →
          D₀.colouring.ribbon r = (ℓ m).1 ∧ D₀.rowSign r s = (ℓ m).2 := fun j right el e' => by
        rw [← el]
        exact (StairPicture.side_pass Q (Q.middle_mem_sideSpan j right hz) hrs e').2.2
      fin_cases m
      exacts [key 1 false rfl e, key 0 false rfl e, key 0 true rfl e, key 1 true rfl e])
      (StairPicture.hasCutLevels hseam hnQ) ⟨1, rfl⟩ ⟨2, rfl⟩
      (fun z hz hzI => by
        obtain ⟨m, rfl⟩ := hz
        have h₁ := Q.cut_mono.le_iff_le.1 hzI.1
        have h₂ := Q.cut_mono.le_iff_le.1 hzI.2
        rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
        exacts [.inl rfl, .inr rfl])
      hU (range_subset_iff.2 hcut) hmid
  have hX : ∀ p, ∃ (h : Bool) (i : Fin 2) (X : Boundary C), ((p = 0 ∨ p = 3) ↔ i = 1) ∧
      (E.ofShape _ hE).toSurface.IsCut (Q.cut p) ∧ X.IsCentred ∧
      X.toSurface.IsSection (E.ofShape _ hE).toSurface.figure (Q.cut p) ∧
      X.colWord = (Q.levelPoints h i).map Prod.fst := fun p => by
    obtain ⟨h, i, ep, hi⟩ := Q.exists_step_eq_cut p
    obtain ⟨n, r, s, hrow, hword⟩ := StairPicture.exists_levelRow hseam hnQ h i
    obtain ⟨hc, X, hX₁, hX₂, hX₃⟩ := hrows _ ⟨p, rfl⟩ r s (ep.symm ▸ hrow)
    exact ⟨h, i, X, hi, hc, hX₁, hX₂, hX₃.trans hword⟩
  choose h i X hi hc hX₁ hX₂ hX₃ using hX
  refine ⟨D₀, β, ξ, F, E, hE, X, hfig, hdir, hβ, hξ, hslope, hoff, hF, hview, hv.trans hval, hX₁,
    fun p => ⟨hc p, hX₂ p⟩, fun p hp => ?_, fun p hp => ?_,
    hstraight.isStraightMiddle d (Q.cut_mono (by decide)) (hX₁ 1) (hX₁ 2) (hX₂ 1) (hX₂ 2)⟩
  · rw [hX₃]
    simp [StairPicture.levelPoints, (hi p).1 hp, List.map_map, Function.comp_def]
  · have h0 : i p = 0 := by
      have hne : i p ≠ 1 := fun e => by
        rcases hp with rfl | rfl <;> exact absurd ((hi _).2 e) (by decide)
      omega
    rw [hX₃]
    simp [StairPicture.levelPoints, h0, List.map_map, Function.comp_def]

end FurtherProofs.Orbifold

end
