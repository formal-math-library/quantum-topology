/-
The strands of a pure word in a thin box of the slab, and a squeeze of the slab into a box.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Cut
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.BraidMove
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusArcs
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotChart
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# A word in a thin box of the slab

The strands of a pure word, pressed into the middle ninth of the height, form a tangle: straight
slots in a box inside the open slab with the word inserted.  They are joined to the strands
themselves by graphs that never meet.  Space is squeezed sideways into the box of the braids,
fixing all such strands.

## Main definitions and results

* `Canon.BraidWord.thinStrand`, `Canon.BraidWord.thinTangle`
* `Canon.BraidWord.isInserted_thinTangle`
* `Canon.BraidWord.exists_boxSqueeze`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BraidWord

open SlabTangle (slotBox slot IsInserted)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The height on a strand that is shown at height `z` once the box is pressed by the share `u`
into the middle ninth of the height. -/
def thinHeight (u z : ℝ) : ℝ := (1 + 8 * u) * z - 4 * u

/-- Outside the open interval the pressed height stays outside it. -/
theorem thinHeight_notMem {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hz : z ∉ Ioo (0 : ℝ) 1) :
    thinHeight u z ∉ Ioo (0 : ℝ) 1 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hz ⊢
  unfold thinHeight
  rcases hz with hz | hz
  · left; nlinarith [hu.1, hu.2]
  · right; nlinarith [hu.1, hu.2]

/-- The strand of a word pressed by the share `u` into the middle ninth of the height. -/
def thinStrand (w : BraidWord m) (u : ℝ) (p : Fin m) (z : ℝ) : V :=
  !₂[strand w p (thinHeight u z) 0, strand w p (thinHeight u z) 1, z]

/-- Unpressed, these are the strands. -/
theorem thinStrand_zero (w : BraidWord m) (p : Fin m) (z : ℝ) :
    thinStrand w 0 p z = strand w p z := by
  ext i
  fin_cases i <;> simp [thinStrand, thinHeight, strand]

/-- Pressed strands of the empty word are straight. -/
theorem thinStrand_nil (u : ℝ) (p : Fin m) (z : ℝ) :
    thinStrand ([] : BraidWord m) u p z = strand ([] : BraidWord m) p z := by
  simp [thinStrand, strand_nil]

/-- The height of a pressed strand is its parameter. -/
@[simp] theorem thinStrand_two (w : BraidWord m) (u : ℝ) (p : Fin m) (z : ℝ) :
    thinStrand w u p z 2 = z := by simp [thinStrand]

/-- The pressed strands are smooth in share and height. -/
theorem contDiff_thinStrand (w : BraidWord m) (p : Fin m) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => thinStrand w x.1 p x.2 := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ => strand w p (thinHeight x.1 x.2) :=
    (contDiff_strand w p).comp (by unfold thinHeight; fun_prop)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [thinStrand]
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp h
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp h
  · fun_prop

/-- The pressed strands are smooth in the height. -/
theorem contDiff_thinStrand_apply (w : BraidWord m) (u : ℝ) (p : Fin m) :
    ContDiff ℝ ∞ (thinStrand w u p) :=
  ContDiff.comp (g := fun x : ℝ × ℝ => thinStrand w x.1 p x.2) (f := fun z : ℝ => (u, z))
    (contDiff_thinStrand w p) (contDiff_prodMk_right u)

/-- Where the pressed height is outside the box a pressed strand is straight. -/
theorem thinStrand_eq_nil (w : BraidWord m) (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    {u : ℝ} (p : Fin m) {z : ℝ} (hz : thinHeight u z ∉ Ioo (0 : ℝ) 1) :
    thinStrand w u p z = strand ([] : BraidWord m) p z := by
  unfold thinStrand
  rw [strand_eq_nil w hw p hz, strand_nil, strand_nil]
  ext i
  fin_cases i <;> simp

/-- Pressed strands stay between the outermost positions, at most one half from the plane. -/
theorem thinStrand_mem (w : BraidWord m) (u : ℝ) (p : Fin m) (z : ℝ) :
    (1 ≤ thinStrand w u p z 0 ∧ thinStrand w u p z 0 ≤ m) ∧ |thinStrand w u p z 1| ≤ 1 / 2 := by
  simpa [thinStrand, strand] using strand_mem_box w p (w.length * (1 - thinHeight u z))

/-- Pressed strands do not meet. -/
theorem thinStrand_injective (w : BraidWord m) {u : ℝ} {p q : Fin m} {z z' : ℝ}
    (h : thinStrand w u p z = thinStrand w u q z') : p = q ∧ z = z' := by
  obtain rfl : z = z' := by simpa using congrArg (fun x : V => x 2) h
  exact ⟨strandXY_injective w (by simpa [thinStrand, strand] using congrArg (fun x : V => x 0) h)
    (by simpa [thinStrand, strand] using congrArg (fun x : V => x 1) h), rfl⟩

/-- Pressed strands of a pure word may take the place of straight ones. -/
theorem isStrands_thinStrand (w : BraidWord m)
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsStrands (thinStrand w u) where
  contDiff := contDiff_thinStrand_apply w u
  height := thinStrand_two w u
  straight p z hz := thinStrand_eq_nil w hw p (thinHeight_notMem hu hz)
  mem p z hz := by
    obtain ⟨⟨a, b⟩, c⟩ := thinStrand_mem w u p z
    rw [abs_le] at c
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [c.1], by linarith [c.2]⟩,
      by simpa using hz⟩
  injective p q z _ h := (thinStrand_injective w h).1

/-- The tangle of the strands of a pure word pressed into the middle ninth of the height. -/
def thinTangle (w : BraidWord m) (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) :
    SlabTangle m 0 where
  toFun p z := thinStrand w 1 p z
  smooth p := contDiff_thinStrand_apply w 1 p
  deriv_ne_zero p t _ h := by
    have hd : DifferentiableAt ℝ (fun z => thinStrand w 1 p z) t :=
      (contDiff_thinStrand_apply w 1 p).differentiable (by simp) t
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt
    rw [h, map_zero] at h2
    have h1 : HasDerivAt (fun z : ℝ => thinStrand w 1 p z 2) 1 t := by
      simp only [thinStrand_two]
      exact hasDerivAt_id t
    exact one_ne_zero (h1.unique h2)
  vertical := ⟨4 / 9, by norm_num, fun p t ht => by
    rw [← strand_nil]
    refine thinStrand_eq_nil w hw p ?_
    simp only [mem_Ioo, not_and_or, not_lt, thinHeight]
    rcases ht with ht | ht
    · left; linarith
    · right; linarith⟩
  mem_slab p t ht := by simpa using ht
  injective p q s _ t _ h := thinStrand_injective w h
  avoids p t _ := fun ⟨j, _⟩ => j.elim0

/-- The box is pressed into the middle third of the slab. -/
def thinBox (x : V) : V := !₂[x 0, x 1, (x 2 + 4) / 9]

/-- Pressing the box is a positive embedding. -/
theorem isPositiveEmbedding_thinBox :
    Skein.IsPositiveEmbedding (standardOrientation 3) thinBox := by
  have h := SplitModel.isPositiveEmbeddingOn_triangular (f := id) (g := id)
    (k := fun t => (t + 4) / 9) (u := fun _ => 1) (w := fun _ => 1)
    (fun t => ⟨1, one_pos, hasDerivAt_id t⟩) (fun t => ⟨1, one_pos, hasDerivAt_id t⟩)
    (fun t => ⟨1 / 9, by norm_num, ((hasDerivAt_id t).add_const (4 : ℝ)).div_const 9⟩)
    contDiff_id contDiff_id (by fun_prop) contDiff_const contDiff_const (fun _ => one_pos)
    fun _ => one_pos
  have e : (fun p : V => !₂[id (p 0), id (1 * p 1), (1 * p 2 + 4) / 9]) = thinBox := by
    funext p; simp [thinBox]
  rw [e] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, contMDiffOn_univ.1 h2, h3, fun p => h4 p (mem_univ p)⟩
  exact h1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding

/-- A pressed strand is the image of the strand in the pressed box. -/
theorem thinBox_strand (w : BraidWord m) (p : Fin m) (z : ℝ) :
    thinBox (strand w p z) = thinStrand w 1 p ((z + 4) / 9) := by
  have e : thinHeight 1 ((z + 4) / 9) = z := by simp only [thinHeight]; ring
  ext i
  fin_cases i <;> simp [thinBox, thinStrand, e, strand_two]

/-- In the pressed box the tangle of a word shows its strands. -/
theorem image_thinTangle_inter (w : BraidWord m)
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) :
    (thinTangle w hw).image ∩ thinBox '' slotBox m =
      thinBox '' ⋃ p, strand w p '' Icc (-1) 2 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hy, x, hx, rfl⟩
    obtain ⟨p, z, -, hz⟩ := mem_iUnion.1 hy
    have e : x = strand w p (9 * z - 4) := isPositiveEmbedding_thinBox.1.injective <| by
      rw [thinBox_strand, show (9 * z - 4 + 4) / 9 = z by ring]
      exact hz.symm
    refine ⟨x, mem_iUnion.2 ⟨p, 9 * z - 4, ?_, e.symm⟩, rfl⟩
    have := hx.2.2
    rwa [e, strand_two] at this
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact ⟨mem_iUnion.2 ⟨p, (z + 4) / 9, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      (thinBox_strand w p z).symm⟩, mem_image_of_mem _ (SlabTangle.strand_mem_slotBox w p hz)⟩

/-- Off the pressed box the tangle of a word is that of the empty word. -/
theorem toFun_thinTangle_of_notMem (w : BraidWord m)
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) (p : Fin m) {z : ℝ}
    (hz : (thinTangle w hw).toFun p z ∉ thinBox '' slotBox m) :
    (thinTangle w hw).toFun p z = strand ([] : BraidWord m) p z := by
  refine thinStrand_eq_nil w hw p fun hm => hz ?_
  refine ⟨strand w p (thinHeight 1 z), SlabTangle.strand_mem_slotBox w p
    ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
  rw [thinBox_strand]
  show thinStrand w 1 p _ = thinStrand w 1 p z
  congr 1
  simp only [thinHeight]
  ring

/-- **The tangle of a word is the insertion of its strands in straight slots.** -/
theorem isInserted_thinTangle (w : BraidWord m)
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) :
    IsInserted thinBox (∅ : Finset (Fin m)) (fun p => strand w p '' Icc (-1) 2)
      (thinTangle [] (by simp [BraidGroup.ofWord])) (thinTangle w hw) := by
  refine ⟨isPositiveEmbedding_thinBox, fun x hx => ?_, ?_, ?_, ?_, fun p => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := hx
    simp only [thinBox, mem_Ioo]
    constructor <;> simp <;> linarith
  · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, image_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro y ⟨⟨j, -⟩, -⟩
    exact j.elim0
  · simpa [slot] using image_thinTangle_inter ([] : BraidWord m) (by simp [BraidGroup.ofWord])
  · simpa using image_thinTangle_inter w hw
  · ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨⟨z, hz, ?_⟩, hy⟩
      rw [toFun_thinTangle_of_notMem _ _ p hy]
      exact thinStrand_eq_nil w hw p fun hm => hy ⟨strand ([] : BraidWord m) p (thinHeight 1 z),
        SlabTangle.strand_mem_slotBox _ p ⟨by linarith [hm.1], by linarith [hm.2]⟩, by
          rw [thinBox_strand]
          show thinStrand _ 1 p _ = thinStrand _ 1 p z
          congr 1
          simp only [thinHeight]
          ring⟩
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨⟨z, hz, ?_⟩, hy⟩
      rw [toFun_thinTangle_of_notMem _ _ p hy]
      exact thinStrand_nil 1 p z

/-- A positive embedding squeezes the slab into the box of the braids on `m` strands and fixes
what lies between the outermost positions, at most one half from the plane. -/
theorem exists_boxSqueeze (m : ℕ) : ∃ g : V → V,
    Skein.IsPositiveEmbedding (standardOrientation 3) g ∧
      (∀ x : V, x 2 ∈ Icc (0 : ℝ) 1 → g x ∈ box m) ∧
      ∀ x : V, x 0 ∈ Icc (1 / 2 : ℝ) (m + 1 / 2) → |x 1| ≤ 1 / 2 → g x = x := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨f, cf, hf, f_mem, f_eq⟩ := YGraphModel.exists_lineSqueeze (((m : ℝ) + 1) / 2)
    (b := (m : ℝ) / 2) (B := ((m : ℝ) + 1) / 2) (by linarith) (by linarith)
  obtain ⟨k, ck, hk, k_mem, k_eq⟩ :=
    YGraphModel.exists_lineSqueeze 0 (b := 1 / 2) (B := 1) (by norm_num) (by norm_num)
  obtain ⟨h1, h2, h3, h4⟩ := SplitModel.isPositiveEmbeddingOn_triangular (g := k)
    (k := id) (u := fun _ => 1) (w := fun _ => 1) hf hk
    (fun t => ⟨1, one_pos, hasDerivAt_id t⟩) cf ck contDiff_id contDiff_const contDiff_const
    (fun _ => one_pos) fun _ => one_pos
  refine ⟨_, ⟨h1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding, contMDiffOn_univ.1 h2, h3,
    fun p => h4 p (mem_univ p)⟩, fun x hx => ?_, fun x h0 h1' => ?_⟩
  · obtain ⟨a, a'⟩ := f_mem (x 0)
    obtain ⟨b, b'⟩ := k_mem (1 * x 1)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp at b b' ⊢ <;> linarith [hx.1, hx.2]
  · ext i
    fin_cases i
    · simpa using f_eq (x 0) (abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩)
    · simpa using k_eq (x 1) (by simpa using h1')
    · simp

end Canon.BraidWord
