/-
The straight picture of an open book inside a set that contains it outside a slab at the seam.
-/
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.ExtraFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamClosure

/-!
# The straight picture inside a set

The part of the image of the straight picture of a book inside a set that contains all of it
outside a slab of times at the seam is the image of the picture cut at the slab, with the ribbons
kept in the slab added.  These are parts of the vertical strands of the triangles of the row.

## Main definitions

* `FieldTheoryResults.Orbifold.rowStrands`: the vertical strands of the triangles of the row.

## Main results

* `FieldTheoryResults.Orbifold.fst_straightFigure_start`, `FieldTheoryResults.Orbifold.fst_straightFigure_end`,
  `FieldTheoryResults.Orbifold.fst_straightFigure_seam`: the picture next to the seam.
* `FieldTheoryResults.Orbifold.figureWithin_image_straightFigure`: the part inside a set.
-/

open Set Filter Topology RibbonGraphB CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightFigure
  straightPoint lane laneSpan toSpace windowTime centroid laneFraming bookChart IsStraightening)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord rowTable bookSchedule
  slots)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} {Cat : Type u} [Category.{v} Cat]

/-- The strands of the triangles of the row at the times in `I`, with the centres at the
slots. -/
def rowStrands (I : Set ℝ) (col : Fin (4 * (n + 1)) → Cat) : Figure Cat :=
  ⨆ i, lane (fun _ => slots n) (rowTable n i) I (col i)

/-- The spider of a flip keeps away from the seam. -/
theorem spider_time_bounds (c : Fin n → ℂ) (k : Fin (bookFlips w).length) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DefectTQFT.MoveBall.solid) :
    let t := (Cell.spider c (bookFlips w)[k.1] (C.straighten k) (bookFlips w).length k p).2.2
    1 / 2 - DefectTQFT.MoveBall.rate < (bookFlips w).length * t ∧
      (bookFlips w).length * t <
        (bookFlips w).length - (1 / 2 - DefectTQFT.MoveBall.rate) := by
  intro t
  have hu := (C.straightening k).bijOn.mapsTo
    (Cell.slot_mem_solid (bookFlips w)[k.1].order hp)
  obtain ⟨h₁, h₂⟩ := abs_le.1 (Cell.abs_windowTime_sub_le k hu).1
  have hk : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
  have hk' : (k.1 : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast k.2
  have ht : t = windowTime (bookFlips w).length k.1
      (C.straighten k (Cell.slot (bookFlips w)[k.1].order p)) := rfl
  rw [DefectTQFT.MoveBall.rate, ht]
  constructor <;> linarith

/-- A room of times that is short of the first spider is short of the first window too. -/
theorem margin_short (E : BookScene C) :
    (bookFlips w).length * E.margin + DefectTQFT.MoveBall.rate ≤ 1 / 2 := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (Cell.bookFlips_pos w)
  have hm := (le_div_iff₀ (by positivity)).1 E.margin_le
  rw [DefectTQFT.MoveBall.rate]
  linarith [hm]

/-- **The straight picture just after the seam**: at times at which the centres stand at the slots
and before the first spider, the strands of the triangles of the row. -/
theorem fst_straightFigure_start (C : BookChoices s slack) {I : Set ℝ} {b : ℝ}
    (hI : I ⊆ Icc 0 b) (hb : (bookFlips w).length * b + DefectTQFT.MoveBall.rate ≤ 1 / 2)
    (hc : ∀ t ∈ I, ∀ᶠ u in 𝓝 t, (centres (bookWord w) ∘ (bookSchedule w).time) u = slots n)
    (obj : Fin (bookFlips w).length → Fin 4 → Cat) (coupon : Fin (bookFlips w).length → Arrow Cat)
    (col : ℕ → Fin (4 * (n + 1)) → Cat) :
    {z ∈ (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w)
        C.straighten obj coupon col).1 | z.1.2.2 ∈ I} =
      (rowStrands I (col 0)).1 := by
  classical
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (Cell.bookFlips_pos w)
  have hif : ∀ (P : Prop) {h : Decidable P},
      0 ≤ @ite _ P h (DefectTQFT.MoveBall.rate / 12) 0 ∧
        @ite _ P h (DefectTQFT.MoveBall.rate / 12) 0 ≤ DefectTQFT.MoveBall.rate := fun P h => by
    split <;> norm_num [DefectTQFT.MoveBall.rate]
  -- near a time of the room the centres stand at the slots
  have hev : ∀ t ∈ I, ∀ i,
      (fun u => toSpace (centroid ((centres (bookWord w) ∘ (bookSchedule w).time) u)
        (rowTable n i)) u) =ᶠ[𝓝 t] fun u => toSpace (centroid (slots n) (rowTable n i)) u :=
    fun t ht i => by
      filter_upwards [hc t ht] with u hu
      rw [hu]
  ext z
  simp only [straightFigure, rowStrands, Prod.fst_sup, Prod.fst_iSup, sup_eq_union,
    iSup_eq_iUnion, mem_ofPred_eq, mem_union, mem_iUnion]
  constructor
  · rintro ⟨⟨k, y, ⟨j, t, ht, _, -, _, -, _, rfl⟩, rfl⟩ | ⟨k, i, hz⟩, htime⟩
    · have := mul_le_mul_of_nonneg_left (hI htime).2 hF.le
      have := (spider_time_bounds (C := C)
        ((centres (bookWord w) ∘ (bookSchedule w).time) (((k.1 : ℝ) + 1 / 2) /
          (bookFlips w).length)) k (p := DualModel.leg j t)
        fun i => (DualModel.leg_mem_openTetrahedron j ht i).le).1
      linarith
    · obtain ⟨u, hu, q, hq, r, hr, e, rfl⟩ := hz
      replace htime : u ∈ I := htime
      have hu' := mul_le_mul_of_nonneg_left (hI htime).2 hF.le
      have hk : k.1 = 0 := by
        by_contra hk
        obtain ⟨-, h₀, -⟩ := hu
        rw [div_le_iff₀ hF] at h₀
        have : (1 : ℝ) ≤ k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
        have hrate : (0 : ℝ) < DefectTQFT.MoveBall.rate := by norm_num [DefectTQFT.MoveBall.rate]
        split_ifs at h₀ <;> linarith
      obtain rfl : k = 0 := Fin.ext hk
      refine ⟨i, u, htime, q, hq, r, hr, e, ?_⟩
      simp only [Fin.val_zero, List.take_zero, Stages.after, List.foldl_nil]
      rw [(hev u htime i).eq_of_nhds, (hev u htime i).deriv_eq, (hc u htime).self_of_nhds]
  · rintro ⟨i, u, htime, q, hq, r, hr, e, rfl⟩
    have hu' := mul_le_mul_of_nonneg_left (hI htime).2 hF.le
    have hF1 : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast Cell.bookFlips_pos w
    refine ⟨Or.inr ⟨0, i, u, ⟨⟨(hI htime).1, ?_⟩, ?_, ?_⟩, q, hq, r, hr, e, ?_⟩, htime⟩
    · rw [DefectTQFT.MoveBall.rate] at hb
      nlinarith [(hI htime).1]
    · rw [div_le_iff₀ hF]
      have : 0 ≤ u * (bookFlips w).length := mul_nonneg (hI htime).1 hF.le
      simp only [Fin.val_zero, Nat.cast_zero]
      refine le_trans ?_ this
      refine (add_le_add le_rfl (hif _).2).trans ?_
      norm_num [DefectTQFT.MoveBall.rate]
    · rw [le_div_iff₀ hF]
      simp only [Fin.val_zero, Nat.cast_zero]
      refine le_trans ?_ (sub_le_sub_left (hif _).2 _)
      linarith
    · simp only [Fin.val_zero, List.take_zero, Stages.after, List.foldl_nil]
      rw [(hev u htime i).eq_of_nhds, (hev u htime i).deriv_eq, (hc u htime).self_of_nhds]

/-- **The straight picture just before the end of the turn**: the strands of the row, with the
colours carried across the seam. -/
theorem fst_straightFigure_end (C : BookChoices s slack) {I : Set ℝ} {a : ℝ}
    (hI : I ⊆ Icc a 1) (ha : (bookFlips w).length * (1 - a) + DefectTQFT.MoveBall.rate ≤ 1 / 2)
    (hc : ∀ t ∈ I, ∀ᶠ u in 𝓝 t, (centres (bookWord w) ∘ (bookSchedule w).time) u =
      slots n ∘ Braid.strandPerm (bookWord w))
    (obj : Fin (bookFlips w).length → Fin 4 → Cat)
    (coupon : Fin (bookFlips w).length → Arrow Cat) {col : ℕ → Fin (4 * (n + 1)) → Cat}
    (hcol : ∀ i, col (bookFlips w).length i = col 0 (Stages.wordIndex (bookWord w) i)) :
    {z ∈ (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w)
        C.straighten obj coupon col).1 | z.1.2.2 ∈ I} =
      (rowStrands I (col 0)).1 := by
  classical
  set l := bookFlips w with hldef
  have hl := Cell.bookFlips_pos w
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 hl
  have hif : ∀ (P : Prop) {h : Decidable P},
      0 ≤ @ite _ P h (DefectTQFT.MoveBall.rate / 12) 0 ∧
        @ite _ P h (DefectTQFT.MoveBall.rate / 12) 0 ≤ DefectTQFT.MoveBall.rate := fun P h => by
    split <;> norm_num [DefectTQFT.MoveBall.rate]
  -- the last table at the centres of the end is the row at the slots
  have hrow : ∀ i, rowTable n (Stages.wordIndex (bookWord w) i) =
      Stages.renameTri (Model.rename (Braid.strandPerm (bookWord w)))
        (Stages.after (rowTable n) l i) := Stages.bookFlips_closing w
  have hev : ∀ t ∈ I, ∀ i,
      (fun u => toSpace (centroid ((centres (bookWord w) ∘ (bookSchedule w).time) u)
        (Stages.after (rowTable n) l i)) u) =ᶠ[𝓝 t] fun u =>
          toSpace (centroid (slots n) (rowTable n (Stages.wordIndex (bookWord w) i))) u :=
    fun t ht i => by
      filter_upwards [hc t ht] with u hu
      rw [hu, hrow i]
      simp [centroid, Stages.renameTri, Model.position_rename]
  have hlane : ∀ t ∈ I, ∀ i (q r e : ℝ) (Y : Cat),
      ((toSpace (centroid ((centres (bookWord w) ∘ (bookSchedule w).time) t)
          (Stages.after (rowTable n) l i)) t,
        (q * outward (Stages.after (rowTable n) l i).2) • deriv (fun u => toSpace (centroid
          ((centres (bookWord w) ∘ (bookSchedule w).time) u) (Stages.after (rowTable n) l i)) u) t,
        r • toSpace (laneFraming ((centres (bookWord w) ∘ (bookSchedule w).time) t)
          (Stages.after (rowTable n) l i)) 0 + e • deriv (fun u => toSpace (centroid
          ((centres (bookWord w) ∘ (bookSchedule w).time) u) (Stages.after (rowTable n) l i)) u) t,
        Y) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Cat) =
      (toSpace (centroid (slots n) (rowTable n (Stages.wordIndex (bookWord w) i))) t,
        (q * outward (rowTable n (Stages.wordIndex (bookWord w) i)).2) • deriv (fun u => toSpace
          (centroid (slots n) (rowTable n (Stages.wordIndex (bookWord w) i))) u) t,
        r • toSpace (laneFraming (slots n) (rowTable n (Stages.wordIndex (bookWord w) i))) 0 +
          e • deriv (fun u => toSpace
            (centroid (slots n) (rowTable n (Stages.wordIndex (bookWord w) i))) u) t, Y) :=
    fun t ht i q r e Y => by
      rw [(hev t ht i).eq_of_nhds, (hev t ht i).deriv_eq, (hc t ht).self_of_nhds, hrow i]
      simp [laneFraming, Stages.renameTri, Model.position_rename]
  ext z
  simp only [straightFigure, rowStrands, Prod.fst_sup, Prod.fst_iSup, sup_eq_union,
    iSup_eq_iUnion, mem_ofPred_eq, mem_union, mem_iUnion]
  constructor
  · rintro ⟨⟨k, y, ⟨j, t, ht, _, -, _, -, _, rfl⟩, rfl⟩ | ⟨k, i, hz⟩, htime⟩
    · have := mul_le_mul_of_nonneg_left (hI htime).1 hF.le
      have := (spider_time_bounds (C := C)
        ((centres (bookWord w) ∘ (bookSchedule w).time) (((k.1 : ℝ) + 1 / 2) / l.length))
        k (p := DualModel.leg j t)
        fun i => (DualModel.leg_mem_openTetrahedron j ht i).le).2
      linarith
    · obtain ⟨u, hu, q, hq, r, hr, e, rfl⟩ := hz
      replace htime : u ∈ I := htime
      have hu' := mul_le_mul_of_nonneg_left (hI htime).1 hF.le
      have hk : k.1 = l.length := by
        by_contra hk
        obtain ⟨-, -, h₁⟩ := hu
        rw [le_div_iff₀ hF] at h₁
        have hk' : (k.1 : ℝ) + 1 ≤ l.length := by
          exact_mod_cast lt_of_le_of_ne (Nat.lt_succ_iff.1 k.2) hk
        have hrate : (0 : ℝ) < DefectTQFT.MoveBall.rate := by norm_num [DefectTQFT.MoveBall.rate]
        split_ifs at h₁ <;> linarith
      refine ⟨Stages.wordIndex (bookWord w) i, u, htime, q, hq, r, hr, e, ?_⟩
      rw [hk, List.take_length, ← hcol]
      exact hlane u htime i q r e _
  · rintro ⟨i', u, htime, q, hq, r, hr, e, rfl⟩
    obtain ⟨i, rfl⟩ := (Stages.wordIndex (bookWord w)).surjective i'
    have hu' := mul_le_mul_of_nonneg_left (hI htime).1 hF.le
    have hF1 : (1 : ℝ) ≤ l.length := by exact_mod_cast hl
    rw [DefectTQFT.MoveBall.rate] at ha
    refine ⟨Or.inr ⟨⟨l.length, Nat.lt_succ_self _⟩, i, u,
      ⟨⟨?_, (hI htime).2⟩, ?_, ?_⟩, q, hq, r, hr, e, ?_⟩, htime⟩
    · nlinarith [(hI htime).1]
    · rw [div_le_iff₀ hF]
      refine le_trans (add_le_add le_rfl (hif _).2) ?_
      rw [DefectTQFT.MoveBall.rate]
      linarith
    · rw [le_div_iff₀ hF]
      refine le_trans ?_ (sub_le_sub_left (hif _).2 _)
      rw [DefectTQFT.MoveBall.rate]
      nlinarith [(hI htime).2]
    · simp only [hldef, List.take_length]
      rw [← hcol]
      exact (hlane u htime i q r e _).symm

/-- **The straight picture in a slab at the seam**: the strands of the triangles of the row. -/
theorem fst_straightFigure_seam (E : BookScene C) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ E.margin)
    (obj : Fin (bookFlips w).length → Fin 4 → Cat) (coupon : Fin (bookFlips w).length → Arrow Cat)
    (col : ℕ → Fin (4 * (n + 1)) → Cat) :
    {z ∈ (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w)
        C.straighten obj coupon col).1 | z.1.2.2 ∈ Ioo a b} =
      (rowStrands (Ioo a b) (col 0)).1 :=
  fst_straightFigure_start C (fun _ h => ⟨ha.trans h.1.le, h.2.le.trans hb⟩) (margin_short E)
    (fun t ht => by
      filter_upwards [Iio_mem_nhds (show t < 2 * E.seamTime by
        linarith [ht.2, E.margin_lt, E.seamTime_pos])] with u hu
      exact (E.seam_still u).1 (le_of_lt hu)) obj coupon col

variable {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (2 + 1)) V]

/-- **The part of the image inside a set** that contains the picture outside the slab: the image
of the picture cut at the slab with the strands kept in the slab added. -/
theorem figureWithin_image_straightFigure (E : BookScene C) {t₂ : ℝ} (ht₂ : 0 ≤ t₂)
    (f : ℝ × ℝ × ℝ → V) (obj : Fin (bookFlips w).length → Fin 4 → Cat)
    (coupon : Fin (bookFlips w).length → Arrow Cat) (col : ℕ → Fin (4 * (n + 1)) → Cat)
    {U : Set V}
    (hU : ∀ p ∈ Cell.straightSupport (bookSchedule w) C.straighten,
      p.2.2 ∉ Ioo t₂ E.margin → f p ∈ U) :
    let F := straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n)
      (bookFlips w) C.straighten obj coupon col
    figureWithin (Figure.image (𝓡∂ (2 + 1)) f F : BordismFigure Cat V) U =
      Figure.image (𝓡∂ (2 + 1)) f (cutSlab t₂ E.margin F ⊔
        ({z ∈ (rowStrands (Ioo t₂ E.margin) (col 0)).1 | f z.1 ∈ U}, ∅)) := by
  intro F
  rw [← fst_straightFigure_seam E ht₂ le_rfl obj coupon col]
  refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    by_cases h : z.1.2.2 ∈ Ioo t₂ E.margin
    · exact ⟨z, Or.inr ⟨⟨hz, h⟩, hx⟩, rfl⟩
    · exact ⟨z, Or.inl ⟨hz, h⟩, rfl⟩
  · rintro ⟨z, hz | hz, rfl⟩
    · exact ⟨⟨z, hz.1, rfl⟩, hU _ (Cell.fst_straightFigure_mem _ obj coupon col z hz.1) hz.2⟩
    · exact ⟨⟨z, hz.1.1, rfl⟩, hz.2⟩
  · rintro ⟨⟨q, hq, h⟩, -⟩
    exact ⟨q, Or.inl hq, h⟩
  · rintro ⟨q, hq | hq, h, hs⟩
    · refine ⟨⟨q, hq, h, hs⟩, ?_⟩
      rw [hs.range_eq]
      rintro _ ⟨e, rfl⟩
      refine hU _ (Cell.snd_straightFigure_mem _ obj coupon col q hq e) ?_
      change q ∈ F.2 at hq
      simp only [F, straightFigure, lane, curveFigureOn, Prod.snd_sup, Prod.snd_iSup,
        sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion, mem_empty_iff_false, exists_false,
        or_false] at hq
      obtain ⟨k, y, hy, rfl⟩ := hq
      obtain rfl : y = _ := hy
      intro ht
      have := mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg (α := ℝ) (bookFlips w).length)
      refine (spider_time_bounds (C := C) _ k fun i =>
        (DualModel.square_mem_openTetrahedron ?_ i).le).1.not_ge (this.trans ?_)
      swap
      · linarith [margin_short E]
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := e.2
      refine ⟨⟨h₁, h₂⟩, ?_⟩
      split <;> constructor <;> simp only <;> linarith
    · exact hq.elim

end FieldTheoryResults.Orbifold

end
