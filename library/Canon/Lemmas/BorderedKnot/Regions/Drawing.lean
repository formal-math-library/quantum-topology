/-
The regions of a marked sliced diagram in the plane.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Glue
import Canon.Lemmas.Skein.Spider.Drawing.Faces

/-!
# The regions of a drawn diagram

A marked sliced diagram is drawn in the plane, one row below the other, by straight strands.  The
regions, which are the intervals of the lines glued through the rows, are the connected components
of the complement of the drawing.

## Main definitions

* `BorderedKnot.MarkedSlicedDiagram.numbers`: the numbers of strands, which give the drawing.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.exists_region_equiv_connectedComponents`: the regions are the
  components of the complement.
-/

open Set

namespace BorderedKnot.MarkedSlicedDiagram

open Diagram BorderedKnot.Regions BorderedKnot.StateSum Skein WebDrawing

variable (D : MarkedSlicedDiagram)

/-- The numbers of strands of the lines above and below a row. -/
theorem exists_lineCount_eq {r : ℕ} (hr : r < D.word.length) : ∃ q,
    lineCount D.word r = place D.word r + (piece D.word r).ends true + q ∧
      lineCount D.word (r + 1) = place D.word r + (piece D.word r).ends false + q :=
  let ⟨q, h⟩ := D.isRowDiagram.shape hr
  ⟨q, h.top, h.bottom⟩

/-- The numbers of strands of the diagram, from the bottom up: the row `r` from the top is the
piece number `D.word.length - 1 - r` from the bottom. -/
noncomputable def numbers : Numbers where
  length := D.word.length
  width L := lineCount D.word (D.word.length - L)
  left j := place D.word (D.word.length - 1 - j)
  right j := lineCount D.word (D.word.length - 1 - j) -
    (place D.word (D.word.length - 1 - j) + (piece D.word (D.word.length - 1 - j)).ends true)
  lower j := (piece D.word (D.word.length - 1 - j)).ends false
  upper j := (piece D.word (D.word.length - 1 - j)).ends true
  width_zero := lineCount_length _
  width_eq j hj := by
    obtain ⟨q, ht, hb⟩ := D.exists_lineCount_eq (r := D.word.length - 1 - j) (by omega)
    rw [show D.word.length - j = D.word.length - 1 - j + 1 by omega, hb, ht]
    omega
  width_succ j hj := by
    obtain ⟨q, ht, -⟩ := D.exists_lineCount_eq (r := D.word.length - 1 - j) (by omega)
    rw [show D.word.length - (j + 1) = D.word.length - 1 - j by omega, ht]
    omega

/-- Beside the piece of a row the slab regions at its two lines are the same. -/
theorem topNode_eq_botNode {e : Elementary} (he : e ≠ Elementary.id) {p a : ℕ} (h : a ≤ p) :
    topNode e p a = botNode e p a := by
  cases e <;> simp [topNode, botNode, turnNode, plainNode] at he ⊢ <;> split_ifs <;> omega

/-- An interval beyond the strands of its line counts to the unbounded region. -/
theorem regionOf_of_lt {p : ℕ × ℕ} (h : lineCount D.word p.1 < p.2) :
    D.regionOf p = D.regionOf (0, 0) :=
  (dif_neg fun h' => h.not_ge h'.2).trans (regionOf_eq_mk ⟨Nat.zero_le _, Nat.zero_le _⟩).symm

/-- The regions are colours of the gaps that go on beside the pieces. -/
theorem isColouring_regionOf :
    D.numbers.IsColouring fun L i => D.regionOf (D.word.length - L, i) := by
  intro j hj
  have hj : j < D.word.length := hj
  obtain ⟨q, ht, hb⟩ := D.exists_lineCount_eq (r := D.word.length - 1 - j) (by omega)
  obtain ⟨_, hs⟩ := D.isRowDiagram.shape (show D.word.length - 1 - j < D.word.length by omega)
  have hne : piece D.word (D.word.length - 1 - j) ≠ Elementary.id := hs.ne_id
  have e : D.word.length - j = D.word.length - 1 - j + 1 := by omega
  have e' : D.word.length - (j + 1) = D.word.length - 1 - j := by omega
  have hr : D.word.length - 1 - j < D.word.length := by omega
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi : i ≤ place D.word (D.word.length - 1 - j) := hi
    simp only [e, e']
    exact regionOf_eq_of_node_eq hr (by omega) (by omega) (topNode_eq_botNode hne hi)
  · have hi : place D.word (D.word.length - 1 - j) ≤ i := hi
    change D.regionOf (D.word.length - (j + 1), i + (piece D.word _).ends true) =
      D.regionOf (D.word.length - j, i + (piece D.word _).ends false)
    rw [e, e']
    by_cases hq : i ≤ place D.word (D.word.length - 1 - j) + q
    · refine regionOf_eq_of_node_eq hr (by omega) (by omega) ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [add_right_comm, add_right_comm _ n]
      exact node_right hne _ n
    · exact (D.regionOf_of_lt (by dsimp only; omega)).trans
        (D.regionOf_of_lt (by dsimp only; omega)).symm

/-! ### The complement in the plane -/

/-- The uppermost line has no points. -/
theorem numbers_width_length : D.numbers.width D.numbers.length = 0 := by
  change lineCount D.word (D.word.length - D.word.length) = 0
  rw [Nat.sub_self]
  exact lineCount_zero D.isRowDiagram

/-- The drawing lies below the real line. -/
theorem im_lt_of_mem_drawing {z : ℂ} (hz : z ∈ D.numbers.drawing) : z.im < 0 := by
  obtain ⟨j, hj, h⟩ := hz
  have hj' : D.numbers.height (j + 1) ≤ 0 :=
    (Numbers.height_le_height.2 hj).trans_eq Numbers.height_length
  rw [Numbers.height_succ] at hj'
  rcases h with rfl | ⟨-, h, -⟩ | ⟨-, h, i, hi, -⟩
  · exact (by linarith : D.numbers.height j + 1 < 0)
  · linarith
  · refine h.trans_lt ?_
    rw [← Numbers.height_length (W := D.numbers), Numbers.height_lt_height]
    refine (Nat.succ_le_of_lt hj).lt_of_ne fun e => ?_
    rw [show j + 1 = D.numbers.length from e, numbers_width_length] at hi
    exact hi.not_ge (Nat.zero_le _)

/-- Two points of the lower half plane are in one component of the complement exactly when they
are in one face. -/
theorem mem_connectedComponentIn_compl_iff {x y : ℂ} (hx : x ∈ D.numbers.outside)
    (hy : y ∈ D.numbers.outside) :
    y ∈ connectedComponentIn D.numbers.drawingᶜ x ↔ y ∈ D.numbers.face x := by
  refine ⟨fun h => ?_, fun h => connectedComponentIn_mono x (fun _ h => h.2) h⟩
  set f : ℂ → ℂ := fun z => ⟨z.re, min z.im 0⟩ with hf
  have hc : Continuous f := by
    have : f = fun z : ℂ => (z.re : ℂ) + (min z.im 0 : ℝ) * Complex.I := by
      funext z
      simp [hf, Complex.ext_iff]
    rw [this]
    fun_prop
  have hfix : ∀ z : ℂ, z.im ≤ 0 → f z = z := fun z hz => Complex.ext rfl (min_eq_left hz)
  refine ((isPreconnected_connectedComponentIn (F := D.numbers.drawingᶜ) (x := x)).image f
    hc.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx.2, hfix x hx.1⟩ ?_ ⟨y, h, hfix y hy.1⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(min_le_right _ _ : min z.im 0 ≤ 0), fun h => ?_⟩
  have h₁ : min z.im 0 < 0 := D.im_lt_of_mem_drawing h
  have h₂ : z.im < 0 := (min_lt_iff.1 h₁).resolve_right (lt_irrefl _)
  exact connectedComponentIn_subset _ _ hz (hfix z h₂.le ▸ h)

/-! ### Regions and components -/

/-- The intervals at a slab region are beside the piece of the row. -/
theorem beside_of_node_eq {e : Elementary} (he : e ≠ Elementary.id) {p a b : ℕ}
    (h : topNode e p a = botNode e p b) :
    a ≤ p ∧ a = b ∨ ∃ i, p ≤ i ∧ a = i + e.ends true ∧ b = i + e.ends false := by
  have key : a ≤ p ∧ a = b ∨ p + e.ends true ≤ a ∧ a + e.ends false = b + e.ends true := by
    cases e <;> simp only [ne_eq, not_true, topNode, botNode, turnNode, plainNode,
      Elementary.ends] at he h ⊢ <;> split_ifs at h <;> omega
  refine key.imp_right fun h => ⟨a - e.ends true, ?_⟩
  omega

variable {D} in
/-- Glued intervals have one colour. -/
theorem eq_of_isGlued {C : Type*} {g : ℕ → ℕ → C} (hg : D.numbers.IsColouring g)
    {a b : D.LineInterval} (h : D.IsGlued a b) :
    g (D.word.length - a.1.1) a.1.2 = g (D.word.length - b.1.1) b.1.2 := by
  obtain ⟨hr, hb, hn⟩ := node_eq_of_isGlued h
  obtain ⟨_, hs⟩ := D.isRowDiagram.shape hr
  have hc := hg (D.word.length - b.1.1) (show _ < D.word.length by omega)
  have e : D.word.length - b.1.1 + 1 = D.word.length - a.1.1 := by omega
  have e' : D.word.length - 1 - (D.word.length - b.1.1) = a.1.1 := by omega
  rw [e] at hc
  have h₁ : D.numbers.left (D.word.length - b.1.1) = place D.word a.1.1 :=
    congrArg (place D.word) e'
  have h₂ : D.numbers.lower (D.word.length - b.1.1) = (piece D.word a.1.1).ends false :=
    congrArg (fun r => (piece D.word r).ends false) e'
  have h₃ : D.numbers.upper (D.word.length - b.1.1) = (piece D.word a.1.1).ends true :=
    congrArg (fun r => (piece D.word r).ends true) e'
  rw [h₁, h₂, h₃] at hc
  obtain ⟨h₄, h₅⟩ | ⟨i, h₄, h₅, h₆⟩ := beside_of_node_eq (e := piece D.word a.1.1) hs.ne_id hn
  · rw [← h₅]
    exact hc.1 _ h₄
  · rw [h₅, h₆]
    exact hc.2 _ h₄

/-- The middle of an interval of a line of the drawn diagram. -/
noncomputable def middle (p : D.LineInterval) : ℂ :=
  D.numbers.gap (D.word.length - p.1.1) p.1.2

/-- The middles of the intervals are not in the drawing. -/
theorem middle_mem (p : D.LineInterval) : D.middle p ∈ D.numbers.outside :=
  Numbers.gap_mem (W := D.numbers) (Nat.sub_le _ _) _

/-- The intervals of a line are the gaps of its strands. -/
theorem le_numbers_width (p : D.LineInterval) :
    p.1.2 ≤ D.numbers.width (D.word.length - p.1.1) := by
  change p.1.2 ≤ lineCount D.word (D.word.length - (D.word.length - p.1.1))
  rw [Nat.sub_sub_self p.2.1]
  exact p.2.2

/-- Two intervals are in one region exactly when their middles are in one component of the
complement. -/
theorem mk_eq_mk_iff_middle (p q : D.LineInterval) :
    (Quot.mk _ p : D.Region) = Quot.mk _ q ↔
      D.middle q ∈ connectedComponentIn D.numbers.drawingᶜ (D.middle p) := by
  rw [D.mem_connectedComponentIn_compl_iff (D.middle_mem p) (D.middle_mem q)]
  constructor
  · intro h
    have key (a b : D.LineInterval) (hab : D.IsGlued a b) :
        (D.middle a ∈ D.numbers.face (D.middle p)) =
          (D.middle b ∈ D.numbers.face (D.middle p)) := by
      have h := eq_of_isGlued (Numbers.isColouring_face (p := D.middle p)) hab
      rwa [Bool.eq_iff_iff, Numbers.colour_eq_true_iff, Numbers.colour_eq_true_iff,
        min_eq_left (D.le_numbers_width a), min_eq_left (D.le_numbers_width b), ← eq_iff_iff] at h
    exact (congrArg (Quot.lift _ key) h).mp (mem_connectedComponentIn (D.middle_mem p))
  · intro h
    have hg := D.isColouring_regionOf
    obtain ⟨h₁, -⟩ := hg.subset_regions isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn (D.middle_mem p))
      (Numbers.mem_regions_iff.2
        ⟨_, Nat.sub_le _ _, _, D.le_numbers_width p, rfl, Numbers.gap_mem_region _ _⟩)
    obtain ⟨L, hL, i, hi, h₂, h₃⟩ := Numbers.mem_regions_iff.1 (h₁ h)
    have h₄ (r : D.LineInterval) :
        D.regionOf (D.word.length - (D.word.length - r.1.1), r.1.2) = Quot.mk _ r := by
      rw [Nat.sub_sub_self r.2.1]
      exact regionOf_eq_mk r.2
    exact (h₄ p).symm.trans (h₂.symm.trans ((hg.eq_of_mem hL (Nat.sub_le _ _) hi
      (D.le_numbers_width q) (D.middle_mem q) h₃ (Numbers.gap_mem_region _ _)).trans (h₄ q)))

/-- Every component of the complement holds the middle of an interval. -/
theorem exists_middle_mem {z : ℂ} (hz : z ∉ D.numbers.drawing) :
    ∃ p : D.LineInterval, D.middle p ∈ connectedComponentIn D.numbers.drawingᶜ z := by
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ D.numbers.outside, w ∈ connectedComponentIn D.numbers.drawingᶜ z := by
    rcases le_total z.im 0 with h | h
    · exact ⟨z, ⟨h, hz⟩, mem_connectedComponentIn hz⟩
    · have h₀ : {w : ℂ | 0 ≤ w.im} ⊆ D.numbers.drawingᶜ := fun w hw hw' =>
        (D.im_lt_of_mem_drawing hw').not_ge hw
      exact ⟨0, ⟨le_refl (0 : ℝ), h₀ (le_refl (0 : ℝ))⟩, (convex_halfSpace_im_ge 0).isPreconnected
        |>.subset_connectedComponentIn h h₀ (le_refl (0 : ℝ))⟩
  obtain ⟨L, hL, i, hi, h⟩ := Numbers.exists_region (W := D.numbers) hw.1
  let p : D.LineInterval := ⟨(D.word.length - L, i), Nat.sub_le _ _, hi⟩
  refine ⟨p, connectedComponentIn_eq hwz ▸
    (D.mem_connectedComponentIn_compl_iff hw (D.middle_mem p)).2 ?_⟩
  change D.numbers.gap (D.word.length - (D.word.length - L)) i ∈ _
  rw [Nat.sub_sub_self (show L ≤ D.word.length from hL), Numbers.gap_mem_face_iff hL hw h]
  exact mem_connectedComponentIn hw

/-- **The regions are the components of the complement.**  The regions of a marked sliced diagram,
which are the intervals of its lines glued through the rows, correspond to the connected components
of the complement of the drawn diagram in the plane: the region of an interval is the component of
its middle. -/
theorem exists_region_equiv_connectedComponents :
    ∃ e : D.Region ≃ ConnectedComponents ↥(D.numbers.drawingᶜ : Set ℂ), ∀ p : D.LineInterval,
      e (Quot.mk _ p) = ConnectedComponents.mk ⟨D.middle p, (D.middle_mem p).2⟩ := by
  have key (x y : ↥(D.numbers.drawingᶜ : Set ℂ)) : ConnectedComponents.mk x = .mk y ↔
      y.1 ∈ connectedComponentIn D.numbers.drawingᶜ x.1 := by
    rw [connectedComponentIn_eq_image x.2, Subtype.val_injective.mem_set_image, eq_comm]
    exact ConnectedComponents.coe_eq_coe'
  refine ⟨Equiv.ofBijective (Quot.lift (fun p => .mk ⟨D.middle p, (D.middle_mem p).2⟩)
    fun p q h => (key _ _).2 ((D.mk_eq_mk_iff_middle p q).1 (Quot.sound h))) ⟨?_, ?_⟩,
    fun _ => rfl⟩
  · exact Quot.ind fun p => Quot.ind fun q h => (D.mk_eq_mk_iff_middle p q).2 ((key _ _).1 h)
  · intro z
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe z
    obtain ⟨p, hp⟩ := D.exists_middle_mem z.2
    exact ⟨Quot.mk _ p, ((key _ _).2 hp).symm⟩

end BorderedKnot.MarkedSlicedDiagram
