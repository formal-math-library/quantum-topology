/-
The first square of a strip with its crosscut straightened.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedRuns
import Canon.Lemmas.FloerAnalysis.NICE.CellsDiscSquare
import Canon.Lemmas.Jordan.ConvexCrosscut

/-!
# The first square of a strip

The closed disc of the first square of a strip is a square whose lower and upper side are the
arcs at the crossings `0` and `k`.  A homeomorphism of the square and a shear make the crosscut
the middle line.

## Main results

* `FloerAnalysis.BDC.faceOf_firstSquare`: the first square is a face.
* `FloerAnalysis.BDC.IsResolution.exists_squareMap`: the straightened square.
* `FloerAnalysis.BDC.IsSquareMap.neg`: the square turned half round.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)
open Cells (box squareCoord squareSide sideTime)

/-- The abscissa sheared so that the middle line goes to `μ`. -/
def shear (μ x : ℝ) : ℝ :=
  x + μ * (1 - |x|)

theorem shear_lt {μ x x' : ℝ} (hμ : |μ| < 1) (h : x < x') : shear μ x < shear μ x' := by
  unfold shear
  have h1 : |(|x'| - |x|)| ≤ x' - x :=
    (abs_abs_sub_abs_le x' x).trans_eq (abs_of_pos (sub_pos.2 h))
  have h2 : μ * (|x'| - |x|) ≤ |μ| * |(|x'| - |x|)| := by rw [← abs_mul]; exact le_abs_self _
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg μ),
    mul_lt_mul_of_pos_right hμ (sub_pos.2 h)]

theorem shear_mem_Ioo {μ x : ℝ} (hμ : |μ| < 1) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    shear μ x ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by simpa [shear] using shear_lt hμ hx.1, by simpa [shear] using shear_lt hμ hx.2⟩

theorem shear_mem_Icc {μ x : ℝ} (hμ : |μ| < 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    shear μ x ∈ Icc (-1 : ℝ) 1 := by
  have h := (StrictMono.monotone fun x x' => shear_lt hμ : Monotone (shear μ))
  exact ⟨by simpa [shear] using h hx.1, by simpa [shear] using h hx.2⟩

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c χ : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ}

/-- The first square on `[-1, 1] × [-1, 1]`: the lower side is the arc of `u`, the upper one the
arc of `u'`, the middle line the crosscut; the left half of the lower side and the right half of
the upper one stay. -/
structure IsSquareMap (a b : Fin g × Circle → Y) (pt : Fin m → Y)
    (c : Fin m → OpenPartialHomeomorph S ℂ) (arc : Fin m × ZMod 4 → ℝ → Y)
    (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k : ℕ) (γ : ℝ → Y) (t₀ t₁ : ℝ)
    (u u' : Fin m × ZMod 4) (Q : ℝ × ℝ → Y) (α β : ℝ → ℝ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn Q (Icc (-1) 1 ×ˢ Icc (-1) 1)
  /-- It is one to one. -/
  injOn : InjOn Q (Icc (-1) 1 ×ˢ Icc (-1) 1)
  /-- Its inside is the region of the square. -/
  image : Q '' Ioo (-1) 1 ×ˢ Ioo (-1) 1 = cornerRegion (range a ∪ range b) c (corner hc o k 0)
  /-- The left side is upper. -/
  left : ∀ y ∈ Icc (-1 : ℝ) 1, Q (-1, y) ∈ range b
  /-- The right side is upper. -/
  right : ∀ y ∈ Icc (-1 : ℝ) 1, Q (1, y) ∈ range b
  /-- The times on the lower side. -/
  bottomTime : ContinuousOn α (Icc (-1) 1) ∧ StrictMonoOn α (Icc (-1) 1) ∧ α (-1) = 0 ∧ α 1 = 1
  /-- The times on the upper side. -/
  topTime : ContinuousOn β (Icc (-1) 1) ∧ StrictMonoOn β (Icc (-1) 1) ∧ β (-1) = 0 ∧ β 1 = 1
  /-- The lower side. -/
  bottom : ∀ x ∈ Icc (-1 : ℝ) 1, Q (x, -1) = arc u (α x)
  /-- The upper side. -/
  top : ∀ x ∈ Icc (-1 : ℝ) 1, Q (x, 1) = arc u' (β x)
  /-- The middle line. -/
  middle : (fun y => Q (0, y)) '' Icc (-1) 1 = γ '' Icc 0 1
  /-- The right half of the lower side goes. -/
  bottom_deleted : ∀ x ∈ Ioo (0 : ℝ) 1, Q (x, -1) ∈ deletedPart hc o arc k t₀ t₁
  /-- The left half of the upper side goes. -/
  top_deleted : ∀ x ∈ Ioo (-1 : ℝ) 0, Q (x, 1) ∈ deletedPart hc o arc k t₀ t₁
  /-- The left half of the lower side stays. -/
  bottom_kept : ∀ x ∈ Ioc (-1 : ℝ) 0, Q (x, -1) ∈
    (resolvedLower hc o a arc k γ t₀ t₁ ∪ range b) \ pt '' outsideArc hc o k
  /-- The right half of the upper side stays. -/
  top_kept : ∀ x ∈ Ico (0 : ℝ) 1, Q (x, 1) ∈
    (resolvedLower hc o a arc k γ t₀ t₁ ∪ range b) \ pt '' outsideArc hc o k
  /-- The lower side is a lower arc. -/
  colour : endColour u = false
  /-- Below the square is another region. -/
  outer : cornerRegion (range a ∪ range b) c u ≠
    cornerRegion (range a ∪ range b) c (corner hc o k 0)
  /-- Above the square is another region. -/
  outer_top : cornerRegion (range a ∪ range b) c (edge u') ≠
    cornerRegion (range a ∪ range b) c (corner hc o k 0)
  /-- The upper side is seen from the square. -/
  mem_face : u' ∈ faceOf edge (corner hc o k 0)

/-- **The first square of a strip is a face**, with four corners at different crossings. -/
theorem faceOf_firstSquare (h : IsStrip hc o P L k N) :
    faceOf edge (corner hc o k 0) = square hc o k 1 ∧
      faceOf edge (corner hc o 1 2) = square hc o k 1 ∧ (square hc o k 1).card = 4 ∧
      InjOn Prod.fst (square hc o k 1 : Set (Fin m × ZMod 4)) := by
  classical
  have h2 := h.lt_left
  have hL := h.lt_right
  have hN := h.one_le
  obtain ⟨e1, e2, e3, e4⟩ := h.faceNext_square (i := 0) hN
  have hsq : square hc o k 1 =
      {corner hc o 1 2, corner hc o 0 3, corner hc o k 0, corner hc o (k + 1) 1} := by
    simp [square]
  simp only [Nat.zero_add, Nat.add_zero] at e1 e2 e3 e4
  have hface : faceOf edge (corner hc o 1 2) = square hc o k 1 := by
    ext d
    rw [mem_faceOf_iff hc.edge_edge, hsq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [iterate_succ_apply']
        rcases ih with e | e | e | e <;> rw [e]
        exacts [Or.inr (Or.inl e1), Or.inr (Or.inr (Or.inl e2)), Or.inr (Or.inr (Or.inr e3)),
          Or.inl e4]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, e1⟩, ⟨2, by simp [e1, e2]⟩, ⟨3, by simp [e1, e2, e3]⟩]
  have hmem : corner hc o k 0 ∈ faceOf edge (corner hc o 1 2) := by
    rw [hface, hsq]; simp
  refine ⟨(CodeDarts.faceOf_eq_of_mem hc.edge_edge hmem).trans hface, hface, ?_, ?_⟩
  · rw [hsq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h.corner_inj (show 1 < L by omega), h.corner_inj (show 0 < L by omega),
        h.corner_inj (show k < L by omega), show 0 < L by omega, show k < L by omega,
        show k + 1 < L by omega] <;> omega
  · intro x hx y hy e
    rw [hsq] at hx hy
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd (h.pt_inj _ _ (by omega) (by omega) e) (by omega)

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
include R

/-- **The first square is a face**, with four corners at different crossings. -/
theorem faceOf_square :
    faceOf edge (corner hc o k 0) = square hc o k 1 ∧
      faceOf edge (corner hc o 1 2) = square hc o k 1 ∧ (square hc o k 1).card = 4 ∧
      InjOn Prod.fst (square hc o k 1 : Set (Fin m × ZMod 4)) :=
  faceOf_firstSquare R.strip

/-- The first square is off the basepoint. -/
theorem corner_notMem : corner hc o k 0 ∉ P :=
  R.strip.off 1 le_rfl R.strip.one_le _ (by simp [square])

/-- A corner with the region of the first square is one of its corners. -/
theorem mem_square_of_region {d : Fin m × ZMod 4}
    (hd : cornerRegion (range a ∪ range b) c d =
      cornerRegion (range a ∪ range b) c (corner hc o k 0)) : d ∈ square hc o k 1 :=
  R.faceOf_square.1 ▸ R.cells.face _ _ R.corner_notMem hd

/-- The regions below and above the first square are others. -/
theorem cornerRegion_outer :
    cornerRegion (range a ∪ range b) c (pos hc o 0) ≠
        cornerRegion (range a ∪ range b) c (corner hc o k 0) ∧
      cornerRegion (range a ∪ range b) c (corner hc o (k + 1) 2) ≠
        cornerRegion (range a ∪ range b) c (corner hc o k 0) := by
  have h := R.strip
  have h2 := R.two_le
  have hL := h.lt_right
  have hN := h.one_le
  constructor <;> intro e <;> have hm := R.mem_square_of_region e
  · rw [← corner_zero hc o, mem_square_iff] at hm
    rcases hm with e | e | e | e <;> have := (h.corner_inj (by omega) (by omega)).1 e <;>
      revert this <;> simp <;> first | omega | decide
  · rw [mem_square_iff] at hm
    rcases hm with e | e | e | e <;> have := (h.corner_inj (by omega) (by omega)).1 e <;>
      revert this <;> simp <;> first | omega | decide

/-- An inner point of the first arc before the crosscut stays. -/
theorem arc_zero_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) t₀) : arc (pos hc o 0) t ∈
    (resolvedLower hc o a arc k γ t₀ t₁ ∪ range b) \ pt '' outsideArc hc o k := by
  have C := R.cells
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt R.mem₀.2⟩
  refine ⟨Or.inl ?_, fun ⟨p, _, e⟩ => C.arc_notMem _ t ht1 ⟨p, e⟩⟩
  have hm := C.arc_mem (pos hc o 0) t (Ioo_subset_Icc_self ht1)
  rw [(colour_pos hc o 0).trans R.strip.colour] at hm
  refine Or.inl ⟨hm, ?_⟩
  have h := R.strip
  have h2 := R.two_le
  have hL := h.lt_right
  have hN := h.one_le
  have hne : ∀ i, 1 ≤ i → i ≤ k → ∀ s ∈ Ioo (0 : ℝ) 1,
      arc (pos hc o i) s ≠ arc (pos hc o 0) t := by
    intro i h1 hi s hs e
    rcases C.eq_of_arc_eq ht1 hs e.symm with ⟨e', -⟩ | ⟨e', -⟩
    · rw [← corner_zero hc o, ← corner_zero hc o 0, h.corner_inj (by omega) (by omega)] at e'
      omega
    · rw [edge_pos hc o, ← corner_zero hc o, h.corner_inj (by omega) (by omega)] at e'
      exact absurd e'.2 (by decide)
  rintro ((⟨s, hs, e⟩ | hd) | ⟨s, hs, e⟩)
  · rcases hs.2.eq_or_lt with rfl | h1
    · exact C.arc_notMem _ t ht1 ⟨_, (C.arc_one _).symm.trans e⟩
    · exact absurd (C.injOn_arc _ ⟨R.mem₀.1.trans hs.1, h1⟩ ht1 e) (ne_of_gt (ht.2.trans_lt hs.1))
  · simp only [mem_iUnion, exists_prop] at hd
    obtain ⟨i, hi, s, hs, e⟩ := hd
    rcases hs.1.eq_or_lt with rfl | h0
    · exact C.arc_notMem _ t ht1 ⟨_, (C.arc_zero _).symm.trans e⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · exact C.arc_notMem _ t ht1 ⟨_, (C.arc_one _).symm.trans e⟩
    · exact hne i hi.1 hi.2.le s ⟨h0, h1⟩ e
  · rcases hs.1.eq_or_lt with rfl | h0
    · exact C.arc_notMem _ t ht1 ⟨_, (C.arc_zero _).symm.trans e⟩
    · exact hne k (by omega) le_rfl s ⟨h0, hs.2.trans R.mem₁.2⟩ e

/-- An inner point of the last arc after the crosscut stays. -/
theorem arc_k_mem {t : ℝ} (ht : t ∈ Ico t₁ 1) : arc (pos hc o k) t ∈
    (resolvedLower hc o a arc k γ t₀ t₁ ∪ range b) \ pt '' outsideArc hc o k := by
  have C := R.cells
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨R.mem₁.1.trans_le ht.1, ht.2⟩
  refine ⟨Or.inl ?_, fun ⟨p, _, e⟩ => C.arc_notMem _ t ht1 ⟨p, e⟩⟩
  have hm := C.arc_mem (pos hc o k) t (Ioo_subset_Icc_self ht1)
  rw [(colour_pos hc o k).trans R.strip.colour] at hm
  refine Or.inl ⟨hm, ?_⟩
  have h := R.strip
  have h2 := R.two_le
  have hL := h.lt_right
  have hN := h.one_le
  have hne : ∀ i < k, ∀ s ∈ Ioo (0 : ℝ) 1, arc (pos hc o i) s ≠ arc (pos hc o k) t := by
    intro i hi s hs e
    rcases C.eq_of_arc_eq ht1 hs e.symm with ⟨e', -⟩ | ⟨e', -⟩
    · rw [← corner_zero hc o, ← corner_zero hc o k, h.corner_inj (by omega) (by omega)] at e'
      omega
    · rw [edge_pos hc o, ← corner_zero hc o, h.corner_inj (by omega) (by omega)] at e'
      omega
  rintro ((⟨s, hs, e⟩ | hd) | ⟨s, hs, e⟩)
  · rcases hs.2.eq_or_lt with rfl | h1
    · exact C.arc_notMem _ t ht1 ⟨_, (C.arc_one _).symm.trans e⟩
    · exact hne 0 (by omega) s ⟨R.mem₀.1.trans hs.1, h1⟩ e
  · simp only [mem_iUnion, exists_prop] at hd
    obtain ⟨i, hi, s, hs, e⟩ := hd
    rcases hs.1.eq_or_lt with rfl | h0
    · exact C.arc_notMem _ t ht1 ⟨_, (C.arc_zero _).symm.trans e⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · exact C.arc_notMem _ t ht1 ⟨_, (C.arc_one _).symm.trans e⟩
    · exact hne i hi.2 s ⟨h0, h1⟩ e
  · rcases hs.1.eq_or_lt with rfl | h0
    · exact C.arc_notMem _ t ht1 ⟨_, (C.arc_zero _).symm.trans e⟩
    · exact absurd (C.injOn_arc _ ⟨h0, hs.2.trans R.mem₁.2⟩ ht1 e) (ne_of_lt (hs.2.trans_le ht.1))

/-- **The first square with the crosscut in the middle.** -/
theorem exists_squareMap [T2Space Y] : ∃ (Q : ℝ × ℝ → Y) (α β : ℝ → ℝ),
    IsSquareMap a b pt c arc hc o k γ t₀ t₁ (pos hc o 0) (pos hc o k) Q α β ∧
      α 0 = t₀ ∧ β 0 = t₁ := by
  classical
  have C := R.cells
  have hR := C.readOff
  have h := R.strip
  have hk2 := R.two_le
  have hN := h.one_le
  obtain ⟨hface, hface', hcard, hinj⟩ := R.faceOf_square
  set u := corner hc o 1 2
  have huP : u ∉ P := h.off 1 le_rfl hN _ (by simp [square, u])
  have hreg : cornerRegion (range a ∪ range b) c u =
      cornerRegion (range a ∪ range b) c (corner hc o k 0) := by
    refine hR.cornerRegion_of_mem_faceOf ?_
    rw [hface]; simp [square, u]
  obtain ⟨G, hGc, hGi, hGb, hGr⟩ := C.cell u huP (by rw [hface']; exact hinj)
  rw [hface', hcard] at hGr
  rw [hreg] at hGb
  obtain ⟨e1, e2, e3, -⟩ := h.faceNext_square (i := 0) hN
  simp only [Nat.zero_add, Nat.add_zero] at e1 e2 e3
  -- the square as it is, seen with the crossing `0` on the left
  let F : ℂ → Y := fun z => G (squareCoord ⟨-z.re, z.im⟩)
  have hflip : ∀ z : ℂ, z ∈ box 1 1 → (⟨-z.re, z.im⟩ : ℂ) ∈ box 1 1 := fun z hz => by
    simpa [Cells.mem_box] using hz
  have hflipi : ∀ z : ℂ, z ∈ interior (box 1 1) → (⟨-z.re, z.im⟩ : ℂ) ∈ interior (box 1 1) :=
    fun z hz => by simpa [Cells.mem_interior_box] using hz
  have hFc : ContinuousOn F (box 1 1) := hGc.comp
    (Cells.continuous_squareCoord.comp (by
      exact (Complex.continuous_conj.neg).congr fun z =>
        Complex.ext (by simp) (by simp))).continuousOn
    fun z hz => Cells.squareCoord_mem_closedBall (hflip z hz)
  have hFi : InjOn F (box 1 1) := fun z hz z' hz' e => by
    have e' := Cells.injective_squareCoord (hGi (Cells.squareCoord_mem_closedBall (hflip z hz))
      (Cells.squareCoord_mem_closedBall (hflip z' hz')) e)
    simp only [Complex.ext_iff, neg_inj] at e' ⊢
    exact e'
  have hFim : F '' interior (box 1 1) = cornerRegion (range a ∪ range b) c (corner hc o k 0) := by
    rw [← hGb]
    refine Subset.antisymm (image_subset_iff.2 fun z hz =>
      mem_image_of_mem G (Cells.squareCoord_mem_ball (hflipi z hz))) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Cells.exists_squareCoord_eq (ball_subset_closedBall hx)
    have hzi : z ∈ interior (box 1 1) := by
      rw [mem_ball_zero_iff, Cells.norm_squareCoord, ← mem_ball_zero_iff,
        ← Cells.image_boxHomeomorph_interior (ha := one_pos) (hb := one_pos)] at hx
      exact (Homeomorph.injective _).mem_set_image.1 hx
    exact ⟨⟨-z.re, z.im⟩, hflipi z hzi, by simp [F]⟩
  have hside : ∀ j : ℕ, j < 4 → ∀ y ∈ Icc (-1 : ℝ) 1,
      G (squareCoord (squareSide j y)) = arc ((faceNext edge)^[j] u) (sideTime y) := by
    intro j hj y hy
    rw [Cells.squareCoord_squareSide j hy]
    exact hGr j hj _ (Cells.sideTime_mem_Icc hy)
  have hFbot : ∀ x ∈ Icc (-1 : ℝ) 1, F ⟨x, -1⟩ = arc (pos hc o 0) (sideTime x) := by
    intro x hx
    have hx' : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have e := hside 0 (by norm_num) (-x) hx'
    rw [(Cells.squareSide_eq (-x)).1, Cells.sideTime_neg, iterate_zero_apply] at e
    refine e.trans ?_
    rw [show u = edge (pos hc o 0) from (edge_pos hc o 0).symm,
      C.arc_edge _ _ ⟨by linarith [(Cells.sideTime_mem_Icc hx).2],
        by linarith [(Cells.sideTime_mem_Icc hx).1]⟩, sub_sub_cancel]
  have hFtop : ∀ x ∈ Icc (-1 : ℝ) 1, F ⟨x, 1⟩ = arc (pos hc o k) (sideTime x) := by
    intro x hx
    have e := hside 2 (by norm_num) x hx
    rw [(Cells.squareSide_eq x).2.2.1] at e
    refine e.trans ?_
    rw [show (faceNext edge)^[2] u = pos hc o k by
      simp [u, e1, e2, corner_zero]]
  have hup : ∀ (d : Fin m × ZMod 4), endColour d = true → ∀ t ∈ Icc (0 : ℝ) 1,
      arc d t ∈ range b := fun d hd t ht => by simpa [hd] using C.arc_mem d t ht
  have hFright : ∀ y ∈ Icc (-1 : ℝ) 1, F ⟨1, y⟩ ∈ range b := by
    intro y hy
    have hy' : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have e := hside 3 (by norm_num) (-y) hy'
    rw [(Cells.squareSide_eq (-y)).2.2.2, neg_neg] at e
    show G (squareCoord ⟨-1, y⟩) ∈ _
    rw [e, show (faceNext edge)^[3] u = corner hc o (k + 1) 1 by simp [u, e1, e2, e3]]
    exact hup _ (by rw [endColour_corner hc o h.colour]; rfl) _ (Cells.sideTime_mem_Icc hy')
  have hFleft : ∀ y ∈ Icc (-1 : ℝ) 1, F ⟨-1, y⟩ ∈ range b := by
    intro y hy
    have e := hside 1 (by norm_num) y hy
    rw [(Cells.squareSide_eq y).2.1] at e
    show G (squareCoord ⟨- -1, y⟩) ∈ _
    rw [neg_neg, e, show (faceNext edge)^[1] u = corner hc o 0 3 by simp [u, e1]]
    exact hup _ (by rw [endColour_corner hc o h.colour]; rfl) _ (Cells.sideTime_mem_Icc hy)
  -- the ends of the crosscut on the sides
  have hst : Continuous sideTime := by unfold Cells.sideTime; fun_prop
  have hx : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ioo (-1 : ℝ) 1, sideTime x = t := fun t ht => by
    obtain ⟨x, hx, e⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hst.continuousOn
      (by rw [Cells.sideTime_neg_one, Cells.sideTime_one]; exact ht)
    exact ⟨x, hx, e⟩
  obtain ⟨x₀, hx₀, hx₀t⟩ := hx t₀ R.mem₀
  obtain ⟨x₁, hx₁, hx₁t⟩ := hx t₁ R.mem₁
  -- the crosscut in the square
  have hγbox : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ F '' box 1 1 := fun t ht => by
    rcases R.crosscut_cases (mem_image_of_mem γ ht) with e | e | ⟨e, -⟩
    · exact ⟨⟨x₀, -1⟩, Cells.mem_box.2 ⟨abs_le.2 ⟨hx₀.1.le, hx₀.2.le⟩, by simp⟩,
        by rw [hFbot _ (Ioo_subset_Icc_self hx₀), hx₀t, e]⟩
    · exact ⟨⟨x₁, 1⟩, Cells.mem_box.2 ⟨abs_le.2 ⟨hx₁.1.le, hx₁.2.le⟩, by simp⟩,
        by rw [hFtop _ (Ioo_subset_Icc_self hx₁), hx₁t, e]⟩
    · rw [← hFim] at e
      exact image_mono interior_subset e
  let δ : ℝ → ℂ := fun t => invFunOn F (box 1 1) (γ t)
  have hδF : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ box 1 1 ∧ F (δ t) = γ t := fun t ht =>
    ⟨invFunOn_mem (hγbox t ht), invFunOn_eq (hγbox t ht)⟩
  have hδc : ContinuousOn δ (Icc 0 1) :=
    (Jordan.continuousOn_invFunOn Cells.isCompact_box hFc hFi).comp R.continuousOn hγbox
  have hδi : InjOn δ (Icc 0 1) := fun t ht t' ht' e =>
    R.injOn ht ht' (by rw [← (hδF t ht).2, ← (hδF t' ht').2, e])
  have hbx₀ : (⟨x₀, -1⟩ : ℂ) ∈ box 1 1 :=
    Cells.mem_box.2 ⟨abs_le.2 ⟨hx₀.1.le, hx₀.2.le⟩, by simp⟩
  have hbx₁ : (⟨x₁, 1⟩ : ℂ) ∈ box 1 1 :=
    Cells.mem_box.2 ⟨abs_le.2 ⟨hx₁.1.le, hx₁.2.le⟩, by simp⟩
  have hδ0 : δ 0 = ⟨x₀, -1⟩ := hFi (hδF 0 (left_mem_Icc.2 zero_le_one)).1 hbx₀
    (by rw [(hδF 0 (left_mem_Icc.2 zero_le_one)).2, R.zero,
      hFbot _ (Ioo_subset_Icc_self hx₀), hx₀t])
  have hδ1 : δ 1 = ⟨x₁, 1⟩ := hFi (hδF 1 (right_mem_Icc.2 zero_le_one)).1 hbx₁
    (by rw [(hδF 1 (right_mem_Icc.2 zero_le_one)).2, R.one,
      hFtop _ (Ioo_subset_Icc_self hx₁), hx₁t])
  have hδint : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ interior (box 1 1) := fun t ht => by
    have hmem := R.inner t ht
    rw [← hFim] at hmem
    obtain ⟨z, hz, e⟩ := hmem
    rwa [hFi (hδF t (Ioo_subset_Icc_self ht)).1 (interior_subset hz)
      ((hδF t (Ioo_subset_Icc_self ht)).2.trans e.symm)]
  -- the straight crosscut
  let μ : ℝ → ℝ := fun y => ((1 - y) * x₀ + (1 + y) * x₁) / 2
  have hμ : ∀ y ∈ Icc (-1 : ℝ) 1, |μ y| < 1 := fun y hy => by
    rw [abs_lt]
    constructor <;> simp only [μ] <;>
      rcases hy.1.eq_or_lt with e | e <;>
        first
          | (subst e; linarith [hx₀.1, hx₀.2])
          | nlinarith [hy.2, hx₀.1, hx₀.2, hx₁.1, hx₁.2]
  let σ : ℝ × ℝ → ℂ := fun q => ⟨shear (μ q.2) q.1, q.2⟩
  have hσc : Continuous σ := by
    have : σ = fun q => ((shear (μ q.2) q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I :=
      funext fun q => Complex.ext (by simp [σ]) (by simp [σ])
    rw [this]
    simp only [shear, μ]
    fun_prop
  let l : ℝ → ℂ := fun t => σ (0, 2 * t - 1)
  have hl : ∀ t, l t = ⟨μ (2 * t - 1), 2 * t - 1⟩ := fun t => by simp [l, σ, shear]
  have harc : Jordan.IsArc (l '' Icc 0 1) (⟨x₀, -1⟩ : ℂ) ⟨x₁, 1⟩ := by
    refine ⟨l, (hσc.comp (by fun_prop)).continuousOn, fun t _ t' _ e => ?_, rfl, ?_, ?_⟩
    · simp only [hl, Complex.ext_iff] at e
      linarith [e.2]
    · rw [hl]; norm_num [μ]
    · rw [hl]; norm_num [μ]
  have hlbox : ∀ t ∈ Ioo (0 : ℝ) 1, l t ∈ interior (box 1 1) := fun t ht => by
    rw [hl, Cells.mem_interior_box]
    exact ⟨hμ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hfr : ∀ z : ℂ, z ∈ box 1 1 → |z.im| = 1 → z ∈ frontier (box 1 1) := fun z hz e => by
    rw [frontier, Cells.isCompact_box.isClosed.closure_eq]
    exact ⟨hz, fun hi => by rw [Cells.mem_interior_box] at hi; linarith [hi.2]⟩
  obtain ⟨Φ, hΦfix, hΦim⟩ := Jordan.exists_homeomorph_crosscut_of_convex (A := box 1 1)
    Cells.convex_box Cells.isCompact_box harc
    (L' := δ '' Icc 0 1) ⟨δ, hδc, hδi, rfl, hδ0, hδ1⟩
    (hfr _ hbx₀ (by simp)) (hfr _ hbx₁ (by simp))
    (by
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h0
      · exact Or.inr (Or.inl (by rw [hl]; norm_num [μ]))
      rcases ht.2.eq_or_lt with rfl | h1
      · exact Or.inr (Or.inr (by rw [hl]; norm_num [μ]))
      · exact Or.inl (hlbox t ⟨h0, h1⟩))
    (by
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h0
      · exact Or.inr (Or.inl hδ0)
      rcases ht.2.eq_or_lt with rfl | h1
      · exact Or.inr (Or.inr hδ1)
      · exact Or.inl (hδint t ⟨h0, h1⟩))
  have hΦint : ∀ z, z ∈ interior (box 1 1) ↔ Φ z ∈ interior (box 1 1) := fun z => by
    by_cases hz : z ∈ interior (box 1 1)
    · refine iff_of_true hz ?_
      by_contra h'
      have := Φ.injective (hΦfix _ h')
      exact h' (this.symm ▸ hz)
    · rw [hΦfix z hz]
  have hΦbox : ∀ z ∈ box 1 1, Φ z ∈ box 1 1 := fun z hz => by
    by_cases hzi : z ∈ interior (box 1 1)
    · exact interior_subset ((hΦint z).1 hzi)
    · rwa [hΦfix z hzi]
  have hσbox : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, σ q ∈ box 1 1 := fun q hq =>
    Cells.mem_box.2 ⟨abs_le.2 (shear_mem_Icc (hμ _ hq.2) hq.1), abs_le.2 hq.2⟩
  have hσfix : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (|q.1| = 1 ∨ |q.2| = 1) → Φ (σ q) = σ q := by
    intro q hq hb
    refine hΦfix _ fun hi => ?_
    obtain ⟨h1, h2⟩ := Cells.mem_interior_box.1 hi
    simp only [σ] at h1 h2
    rcases hb with e | e
    · rw [shear, e, sub_self, mul_zero, add_zero] at h1
      linarith
    · linarith
  let Q : ℝ × ℝ → Y := fun q => F (Φ (σ q))
  let α : ℝ → ℝ := fun x => sideTime (shear x₀ x)
  let β : ℝ → ℝ := fun x => sideTime (shear x₁ x)
  have hμm : μ (-1) = x₀ ∧ μ 1 = x₁ := ⟨by simp only [μ]; ring, by simp only [μ]; ring⟩
  have hQbot : ∀ x ∈ Icc (-1 : ℝ) 1, Q (x, -1) = arc (pos hc o 0) (α x) := fun x hx => by
    show F (Φ (σ (x, -1))) = _
    rw [hσfix _ ⟨hx, by simp⟩ (Or.inr (by simp))]
    simp only [σ, hμm.1]
    exact hFbot _ (shear_mem_Icc (abs_lt.2 hx₀) hx)
  have hQtop : ∀ x ∈ Icc (-1 : ℝ) 1, Q (x, 1) = arc (pos hc o k) (β x) := fun x hx => by
    show F (Φ (σ (x, 1))) = _
    rw [hσfix _ ⟨hx, by simp⟩ (Or.inr (by simp))]
    simp only [σ, hμm.2]
    exact hFtop _ (shear_mem_Icc (abs_lt.2 hx₁) hx)
  have htime : ∀ x' ∈ Ioo (-1 : ℝ) 1, ContinuousOn (fun x => sideTime (shear x' x)) (Icc (-1) 1) ∧
      StrictMonoOn (fun x => sideTime (shear x' x)) (Icc (-1) 1) ∧
      sideTime (shear x' (-1)) = 0 ∧ sideTime (shear x' 1) = 1 := fun x' hx' =>
    ⟨(hst.comp (by unfold shear; fun_prop)).continuousOn,
      fun x _ y _ hxy => Cells.strictMono_sideTime (shear_lt (abs_lt.2 hx') hxy),
      by simp [shear], by simp [shear]⟩
  have hα0 : α 0 = t₀ := by simp [α, shear, hx₀t]
  have hβ0 : β 0 = t₁ := by simp [β, shear, hx₁t]
  obtain ⟨-, hαm, hαl, hαr⟩ := htime x₀ hx₀
  obtain ⟨-, hβm, hβl, hβr⟩ := htime x₁ hx₁
  have hmono : ∀ {f : ℝ → ℝ}, StrictMonoOn f (Icc (-1 : ℝ) 1) → f (-1) = 0 → f 1 = 1 →
      ∀ {u v x : ℝ}, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 →
        x ∈ Ioo u v → f x ∈ Ioo (f u) (f v) :=
    fun {f} hf _ _ {u v x} hu hv hx =>
      ⟨hf hu ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩ hx.1,
        hf ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩ hv hx.2⟩
  have hI : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by simp, by simp, by simp⟩
  refine ⟨Q, α, β, ⟨?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_, htime x₀ hx₀, htime x₁ hx₁, hQbot,
    hQtop, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    (colour_pos hc o 0).trans h.colour, R.cornerRegion_outer.1, ?_, ?_⟩, hα0, hβ0⟩
  · exact hFc.comp (Φ.continuous.comp hσc).continuousOn fun q hq => hΦbox _ (hσbox q hq)
  · intro q hq q' hq' e
    have e' := Φ.injective (hFi (hΦbox _ (hσbox q hq)) (hΦbox _ (hσbox q' hq')) e)
    simp only [σ, Complex.ext_iff] at e'
    obtain ⟨e1, e2⟩ := e'
    refine Prod.ext ?_ e2
    rw [← e2] at e1
    exact (StrictMono.injective fun x x' => shear_lt (hμ _ hq.2)) e1
  · rw [← hFim]
    refine Subset.antisymm (image_subset_iff.2 fun q hq => ?_) ?_
    · refine mem_image_of_mem F ((hΦint _).1 (Cells.mem_interior_box.2 ⟨?_, abs_lt.2 hq.2⟩))
      exact abs_lt.2 (shear_mem_Ioo (hμ _ (Ioo_subset_Icc_self hq.2)) hq.1)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z', rfl⟩ := Φ.surjective z
      obtain ⟨h1, h2⟩ := Cells.mem_interior_box.1 ((hΦint z').2 hz)
      have hy : z'.im ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 h2
      obtain ⟨x, hx, e⟩ := intermediate_value_Ioo (f := shear (μ z'.im))
        (by norm_num : (-1 : ℝ) ≤ 1) (by unfold shear; fun_prop)
        (show z'.re ∈ Ioo (shear (μ z'.im) (-1)) (shear (μ z'.im) 1) by
          simpa [shear] using abs_lt.1 h1)
      refine ⟨(x, z'.im), ⟨hx, hy⟩, ?_⟩
      show F (Φ (σ (x, z'.im))) = _
      congr 2
      exact Complex.ext e rfl
  · show F (Φ (σ (-1, y))) ∈ _
    rw [hσfix _ ⟨hI.1, hy⟩ (Or.inl (by simp))]
    simpa [σ, shear] using hFleft y hy
  · show F (Φ (σ (1, y))) ∈ _
    rw [hσfix _ ⟨hI.2.2, hy⟩ (Or.inl (by simp))]
    simpa [σ, shear] using hFright y hy
  · have hseg : (fun y => σ (0, y)) '' Icc (-1) 1 = l '' Icc 0 1 := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(y + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by simp only [l]; ring_nf⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    show (fun y => F (Φ (σ (0, y)))) '' Icc (-1) 1 = _
    rw [← image_image (fun z => F (Φ z)), hseg, ← image_image F, hΦim, image_image]
    exact image_congr fun t ht => (hδF t ht).2
  · rw [hQbot x ⟨by linarith [hx.1], hx.2.le⟩]
    obtain ⟨h1, h2⟩ := hmono hαm hαl hαr hI.2.1 hI.2.2 hx
    exact Or.inl (Or.inl ⟨_, ⟨hα0 ▸ h1, (hαr ▸ h2).le⟩, rfl⟩)
  · rw [hQtop x ⟨hx.1.le, by linarith [hx.2]⟩]
    obtain ⟨h1, h2⟩ := hmono hβm hβl hβr hI.1 hI.2.1 hx
    exact Or.inr ⟨_, ⟨(hβl ▸ h1).le, hβ0 ▸ h2⟩, rfl⟩
  · rw [hQbot x ⟨hx.1.le, by linarith [hx.2]⟩]
    refine R.arc_zero_mem ⟨?_, ?_⟩
    · exact hαl ▸ hαm hI.1 ⟨hx.1.le, by linarith [hx.2]⟩ hx.1
    · exact hα0 ▸ hαm.monotoneOn ⟨hx.1.le, by linarith [hx.2]⟩ hI.2.1 hx.2
  · rw [hQtop x ⟨by linarith [hx.1], hx.2.le⟩]
    refine R.arc_k_mem ⟨?_, ?_⟩
    · exact hβ0 ▸ hβm.monotoneOn hI.2.1 ⟨by linarith [hx.1], hx.2.le⟩ hx.1
    · exact hβr ▸ hβm ⟨by linarith [hx.1], hx.2.le⟩ hI.2.2 hx.2
  · rw [edge_pos hc o]
    exact R.cornerRegion_outer.2
  · rw [hface, ← corner_zero hc o]
    simp [square]

end IsResolution

namespace IsSquareMap

variable {u u' : Fin m × ZMod 4} {Q : ℝ × ℝ → Y} {α β : ℝ → ℝ}

/-- **The square turned half round** has the other two sides. -/
theorem neg (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
    (H : IsSquareMap a b pt c arc hc o k γ t₀ t₁ (pos hc o 0) (pos hc o k) Q α β) :
    IsSquareMap a b pt c arc hc o k γ t₀ t₁ (corner hc o (k + 1) 2) (corner hc o 1 2)
      (fun q => Q (-q.1, -q.2)) (fun x => 1 - β (-x)) (fun x => 1 - α (-x)) := by
  have hneg : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → -x ∈ Icc (-1 : ℝ) 1 := fun hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hbox : MapsTo (fun q : ℝ × ℝ => (-q.1, -q.2)) (Icc (-1) 1 ×ˢ Icc (-1) 1)
      (Icc (-1) 1 ×ˢ Icc (-1) 1) := fun q hq => ⟨hneg hq.1, hneg hq.2⟩
  have htime : ∀ {f : ℝ → ℝ}, (ContinuousOn f (Icc (-1) 1) ∧ StrictMonoOn f (Icc (-1) 1) ∧
      f (-1) = 0 ∧ f 1 = 1) → (ContinuousOn (fun x => 1 - f (-x)) (Icc (-1) 1) ∧
      StrictMonoOn (fun x => 1 - f (-x)) (Icc (-1) 1) ∧ 1 - f (- -1) = 0 ∧ 1 - f (-1) = 1) := by
    rintro f ⟨hf, hm, hl, hr⟩
    refine ⟨continuousOn_const.sub (hf.comp continuous_neg.continuousOn fun x hx => hneg hx),
      fun x hx y hy hxy => ?_, by simp [hr], by simp [hl]⟩
    have := hm (hneg hy) (hneg hx) (by linarith)
    simp only
    linarith
  have himg : ∀ {f : ℝ → ℝ}, (ContinuousOn f (Icc (-1) 1) ∧ StrictMonoOn f (Icc (-1) 1) ∧
      f (-1) = 0 ∧ f 1 = 1) → ∀ x ∈ Icc (-1 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
    rintro f ⟨-, hm, hl, hr⟩ x hx
    exact ⟨hl ▸ hm.monotoneOn (by simp) hx hx.1, hr ▸ hm.monotoneOn hx (by simp) hx.2⟩
  refine ⟨H.continuousOn.comp (by fun_prop) hbox, fun q hq q' hq' e => ?_, ?_,
    fun y hy => ?_, fun y hy => ?_, htime H.topTime, htime H.bottomTime, fun x hx => ?_,
    fun x hx => ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    ?_, R.cornerRegion_outer.2, ?_, ?_⟩
  · have := H.injOn (hbox hq) (hbox hq') e
    simpa [Prod.ext_iff] using this
  · rw [← H.image, ← image_image Q]
    congr 1
    ext ⟨x, y⟩
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨rfl, rfl⟩ : -q.1 = x ∧ -q.2 = y := Prod.mk.injEq _ _ _ _ ▸ e
      exact ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩,
        by linarith [hq.2.2], by linarith [hq.2.1]⟩
    · intro hq
      exact ⟨(-x, -y), ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, by linarith [hq.2.2],
        by linarith [hq.2.1]⟩, by simp⟩
  · simpa using H.right (-y) (hneg hy)
  · exact H.left (-y) (hneg hy)
  · show Q (-x, - -1) = _
    rw [neg_neg, H.top _ (hneg hx), ← edge_pos hc o k,
      R.cells.arc_edge _ _ ⟨by linarith [(himg H.topTime _ (hneg hx)).2],
        by linarith [(himg H.topTime _ (hneg hx)).1]⟩, sub_sub_cancel]
  · show Q (-x, -1) = _
    rw [H.bottom _ (hneg hx), show corner hc o 1 2 = edge (pos hc o 0) from (edge_pos hc o 0).symm,
      R.cells.arc_edge _ _ ⟨by linarith [(himg H.bottomTime _ (hneg hx)).2],
        by linarith [(himg H.bottomTime _ (hneg hx)).1]⟩, sub_sub_cancel]
  · show (fun y => Q (-0, -y)) '' Icc (-1) 1 = _
    rw [← H.middle, ← image_image (fun y => Q (0, y)) Neg.neg (Icc (-1) 1) |>.trans
      (image_congr fun y _ => by rw [neg_zero]), image_neg_Icc, neg_neg]
  · show Q (-x, - -1) ∈ _
    rw [neg_neg]
    exact H.top_deleted _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · exact H.bottom_deleted _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · show Q (-x, - -1) ∈ _
    rw [neg_neg]
    exact H.top_kept _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · exact H.bottom_kept _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rw [endColour_corner hc o R.strip.colour]
    rfl
  · rw [show edge (corner hc o 1 2) = pos hc o 0 from edge_corner_two hc o 0]
    exact R.cornerRegion_outer.1
  · rw [R.faceOf_square.1]
    simp [square]

end IsSquareMap

end FloerAnalysis.BDC
