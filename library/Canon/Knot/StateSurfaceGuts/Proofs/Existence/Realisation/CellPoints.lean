/-
The ends of the chords of the cells, and charts of the faces.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.GapPartner
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Members

/-!
# Ends of chords in the faces

The chord over a gap runs from the last point of the interval of its cell at one edge to the
first at the next, and every edge of a cell is next to one.  Chords of one cell at different
parameters or over different gaps are disjoint.  A face is a disc with these ends on its rim.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.cellPoint`: a point of the interval of a cell at an edge.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_cellNext_eq`: every edge is next to one.
* `SkeinStructure.Guts.DiscSystem.disjoint_gapPoint`: chords of gaps are disjoint.
* `SkeinStructure.Guts.DiscSystem.exists_rimFaceChart`: the chart of a face, the sides and the
  parabolic part on its rim.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {t r : ℝ}

variable (D) in
/-- The point `r` widths from the position of the cell `V` at its edge `x`. -/
def cellPoint (V : Set (Σ i, Fin (D.sides i))) (x : Σ i, Fin (D.sides i)) (t r : ℝ) :
    closedBall (0 : ℂ) 1 :=
  ⟨D.rimAt x.1 (2 * (x.2 : ℕ) + D.cellPos V x + r * D.cellWidth x.1 t),
    mem_closedBall_zero_iff.2 (norm_rimAt _ _).le⟩

/-- The points of the interval at an edge are on that edge. -/
theorem cellPoint_mem_edgeArc (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) {x : Σ i, Fin (D.sides i)}
    (hx : x ∈ V) (ht : |t| ≤ 1) (hr : |r| ≤ 1) :
    D.cellPoint V x t r ∈ D.edgeArc x.1 x.2 := by
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := t) x.1 x.2.pos ht
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV hx
  have hk : (0 : ℝ) < 1 / D.sides x.1 := div_pos one_pos (Nat.cast_pos.2 x.2.pos)
  have ek : 3 / (16 * (D.sides x.1 : ℝ)) = 3 / 16 * (1 / D.sides x.1) := by ring
  obtain ⟨r₁, r₂⟩ := abs_le.1 hr
  have b₁ : -D.cellWidth x.1 t ≤ r * D.cellWidth x.1 t := by nlinarith
  have b₂ : r * D.cellWidth x.1 t ≤ D.cellWidth x.1 t := by nlinarith
  refine ⟨Real.pi * (2 * (x.2 : ℕ) + D.cellPos V x + r * D.cellWidth x.1 t) / D.sides x.1,
    ⟨?_, ?_⟩, rfl⟩ <;>
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      (Nat.cast_nonneg _) <;> linarith

/-- Beside a side the interval at an edge lies in the face of the edge. -/
theorem side_cellPoint_mem (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) {x : Σ i, Fin (D.sides i)}
    (hx : x ∈ V) (b : Bool) (ht : |t| ≤ 1) (hr : |r| ≤ 1) :
    D.side x.1 b (D.cellPoint V x t r) ∈ D.edgeFace x.1 b x.2 := by
  have hedge := cellPoint_mem_edgeArc hD hV hx ht hr
  rw [edgeFace, ← face_side_eq b (edgePoint_mem_edges D x.1 x.2)
    (show _ ∈ connectedComponentIn (D.edges x.1) (D.edgePoint x.1 x.2) by
      rw [connectedComponentIn_edgePoint]; exact hedge)]
  exact mem_connectedComponentIn (side_mem b (edgeArc_subset_edges _ _ hedge))

/-- An interval is injective in its parameter. -/
theorem cellPoint_inj (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) {x y : Σ i, Fin (D.sides i)}
    (hx : x ∈ V) (hy : y ∈ V) (ht : |t| ≤ 1) {r' : ℝ} (hr : |r| ≤ 1) (hr' : |r'| ≤ 1)
    (h : D.cellPoint V x t r = D.cellPoint V y t r') : x = y ∧ r = r' := by
  obtain ⟨i, f⟩ := x
  obtain ⟨i', g⟩ := y
  obtain rfl : i = i' := fst_eq_of_mem_cells hV hx hy
  obtain rfl := eq_of_mem_edgeArc (cellPoint_mem_edgeArc hD hV hx ht hr)
    (h ▸ cellPoint_mem_edgeArc hD hV hy ht hr')
  refine ⟨rfl, ?_⟩
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := t) i f.pos ht
  have hk : (2 : ℝ) ≤ D.sides i := by exact_mod_cast hD.two_le_sides i
  have ek : 3 / (16 * (D.sides i : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨r₁, r₂⟩ := abs_le.1 hr
  obtain ⟨s₁, s₂⟩ := abs_le.1 hr'
  by_contra hne
  have hval := congrArg Subtype.val h
  simp only [cellPoint] at hval
  have key : ∀ a c : ℝ, a < c → -1 ≤ a → c ≤ 1 →
      D.rimAt i (2 * (f : ℕ) + D.cellPos V ⟨i, f⟩ + a * D.cellWidth i t) ≠
        D.rimAt i (2 * (f : ℕ) + D.cellPos V ⟨i, f⟩ + c * D.cellWidth i t) := fun a c hac ha hc =>
    rimAt_ne (by nlinarith) (by nlinarith)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  exacts [key _ _ hlt r₁ s₂ hval, key _ _ hlt s₁ r₂ hval.symm]

/-- The chord of a gap starts at the last point of the interval at its edge. -/
theorem gapPoint_zero (q : D.gaps) (t : ℝ) :
    D.gapPoint q t 0 = D.cellPoint q.1.2.1 q.1.2.2 t 1 := by
  refine Subtype.ext ?_
  simp [gapPoint, cellPoint, gapStart, q.2.1.2 _ q.2.2.1]

/-- The chord of a gap ends at the first point of the interval at the next edge. -/
theorem gapPoint_one (hD : D.IsPrime) (q : D.gaps) (t : ℝ) :
    D.gapPoint q t 1 = D.cellPoint q.1.2.1 (D.cellNext q.1.2.1 q.1.2.2) t (-1) := by
  obtain ⟨⟨⟨i, b⟩, V, s⟩, ⟨hV, hVi⟩, hs, -⟩ := q
  obtain ⟨hy, -, hya⟩ := cellNext_spec hD hV s
  obtain ⟨l, hl⟩ := exists_steps_cast ((hVi s hs).trans (hVi _ hy).symm)
  refine Subtype.ext ?_
  simp only [gapPoint, cellPoint, Icc.coe_one, AffineMap.lineMap_apply_one, gapStop]
  have hys := hVi _ hy
  generalize D.cellNext V s = y at hy hya hl hys ⊢
  obtain ⟨j, g⟩ := y
  obtain ⟨j', f⟩ := s
  obtain rfl : j = i := hys
  obtain rfl : j' = j := hVi _ hs
  rw [← rimAt_add_period j' (2 * ((f : ℕ) + _) + _ - _) l]
  congr 1
  rw [hl, hya]
  ring

/-- Two edges of a cell are not before one edge. -/
theorem cellNext_injOn (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) : InjOn (D.cellNext V) V := by
  intro s hs s' hs' he
  by_contra hne
  obtain ⟨hy, hye, hya⟩ := cellNext_spec hD hV s'
  obtain ⟨-, hze, hza⟩ := cellNext_spec hD hV s
  rw [← he] at hya hy hye
  generalize D.cellNext V s = y at hy hye hze hya hza
  obtain ⟨j, e⟩ := s
  obtain ⟨j', e'⟩ := s'
  obtain rfl : j = j' := fst_eq_of_mem_cells hV hs hs'
  obtain ⟨j'', g⟩ := y
  obtain rfl : j'' = j := fst_eq_of_mem_cells hV hy hs
  have hpos := slotSteps_pos (D := D) (f := e) (g := e') fun h => hne (h ▸ rfl)
  have h1 := firstStep_le hs' (s := ⟨j'', e⟩) fun h => hne h.symm
  have h2 := firstStep_le hs (s := ⟨j'', e'⟩) hne
  have h3 := slotSteps_sub (D := D) e e' g
  have h4 := slotSteps_sub (D := D) e e' e
  have h0 : D.slotSteps (⟨j'', e⟩ : Σ i, Fin (D.sides i)) ⟨j'', e⟩ = 0 := by simp [slotSteps_eq]
  rw [h0] at h4
  have hlt := slotSteps_lt (⟨j'', e⟩ : Σ i, Fin (D.sides i)) ⟨j'', g⟩
  simp only at hlt
  have hpos' := slotSteps_pos (D := D) (f := e') (g := g) fun h => hye (h ▸ rfl)
  have hpos'' := slotSteps_pos (D := D) (f := e) (g := g) fun h => hze (h ▸ rfl)
  split_ifs at h3 h4 <;> omega

/-- **Every edge of a cell is next to one of them.** -/
theorem exists_cellNext_eq (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) {x : Σ i, Fin (D.sides i)}
    (hx : x ∈ V) : ∃ s ∈ V, D.cellNext V s = x :=
  ((toFinite V).injOn_iff_bijOn_of_mapsTo (fun s _ => (cellNext_spec hD hV s).1)).1
    (cellNext_injOn hD hV) |>.surjOn hx

/-- The chord of one gap is on the positive side of the chord of another at a greater
parameter. -/
theorem chordMap_gapChord_pos (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    {s s' : Σ i, Fin (D.sides i)} (hs : s ∈ V) (hs' : s' ∈ V) {t' : ℝ} (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) (h : t' < t ∨ t' = t ∧ s' ≠ s) (u : I) :
    0 < chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
      (AffineMap.lineMap (D.rimAt s.1 (D.gapStart V t' s')) (D.rimAt s.1 (D.gapStop V t' s'))
        (u : ℝ)) := by
  obtain ⟨hy, -, hya⟩ := cellNext_spec hD hV s'
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) (t := t') s.1 s.2.pos ht'
  have hw' : t' < t → D.cellWidth s.1 t' < D.cellWidth s.1 t := fun hlt => by
    have : (0 : ℝ) < 16 * D.sides s.1 := by have := s.2.pos; positivity
    exact div_lt_div_of_pos_right (by linarith) this
  have hle : D.cellWidth s.1 t' ≤ D.cellWidth s.1 t := by
    rcases h with hlt | ⟨rfl, -⟩
    exacts [(hw' hlt).le, le_rfl]
  have hstrict : ∀ x ∈ V, ∀ d : ℝ, |d| = D.cellWidth s.1 t' →
      (t' = t → ¬ ((x = s ∧ d = D.cellWidth s.1 t) ∨
        (x = D.cellNext V s ∧ d = -D.cellWidth s.1 t))) →
      0 < chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
        (D.rimAt s.1 (2 * (x.2 : ℕ) + D.cellPos V x + d)) := by
    intro x hx d hd hne
    refine (chordMap_edge hD hV hs hx ht (hd ▸ hle)).2 ?_
    rcases h with hlt | ⟨rfl, -⟩
    · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
      · rw [abs_of_pos (w₁.trans (hw' hlt))] at hd
        exact (hw' hlt).ne' hd
      · rw [abs_neg, abs_of_pos (w₁.trans (hw' hlt))] at hd
        exact (hw' hlt).ne' hd
    · exact hne rfl
  have h0 : 0 < chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
      (D.rimAt s.1 (D.gapStart V t' s')) := by
    have e0 : D.gapStart V t' s' = 2 * (s'.2 : ℕ) + D.cellPos V s' + D.cellWidth s.1 t' := by
      rw [gapStart, fst_eq_of_mem_cells hV hs hs']
    rw [e0]
    refine hstrict s' hs' _ (abs_of_pos w₁) fun ht'' => ?_
    rintro (⟨he, -⟩ | ⟨-, he⟩)
    · exact (h.resolve_left ht''.not_lt).2 he
    · rw [ht''] at he w₁
      linarith
  have h1 : 0 < chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
      (D.rimAt s.1 (D.gapStop V t' s')) := by
    obtain ⟨l, hl⟩ := exists_steps_cast (fst_eq_of_mem_cells hV hs' hy)
    have e1 : D.rimAt s.1 (D.gapStop V t' s') = D.rimAt s.1
        (2 * ((D.cellNext V s').2 : ℕ) + D.cellPos V (D.cellNext V s') +
          -D.cellWidth s.1 t') := by
      rw [← rimAt_add_period s.1 (D.gapStop V t' s') l, gapStop, hl, hya,
        fst_eq_of_mem_cells hV hs hs']
      congr 1
      ring
    rw [e1]
    refine hstrict _ hy _ (by rw [abs_neg, abs_of_pos w₁]) fun ht'' => ?_
    rintro (⟨-, he⟩ | ⟨he, -⟩)
    · rw [ht''] at he w₁
      linarith
    · exact (h.resolve_left ht''.not_lt).2 (cellNext_injOn hD hV hs' hs he)
  rw [AffineMap.lineMap_apply_module,
    Convex.combo_affine_apply (sub_add_cancel 1 (u : ℝ)), smul_eq_mul, smul_eq_mul]
  rcases (u.2.1 : (0 : ℝ) ≤ u).eq_or_lt with hu | hu
  · rw [← hu]; linarith
  · nlinarith [u.2.2, mul_pos hu h1]

/-- **Chords of gaps on one side at all parameters are disjoint.** -/
theorem disjoint_gapPoint (hX : IsPared P) (hD : D.IsPrime) {q q' : D.gaps}
    (hw : q'.1.1.1 = q.1.1.1) {t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : (q'.1.2, t') ≠ (q.1.2, t)) (u u' : I) : D.gapPoint q t u ≠ D.gapPoint q' t' u' := by
  intro he
  rcases eq_or_ne q'.1.2.1 q.1.2.1 with hV | hV
  · have key : ∀ (q q' : D.gaps) (t t' : ℝ) (u u' : I), q'.1.1.1 = q.1.1.1 →
        q'.1.2.1 = q.1.2.1 → |t| ≤ 1 → |t'| ≤ 1 → (t' < t ∨ t' = t ∧ q'.1.2.2 ≠ q.1.2.2) →
        D.gapPoint q t u ≠ D.gapPoint q' t' u' := by
      intro q q' t t' u u' hw hV ht ht' h he
      have hpos := chordMap_gapChord_pos hD q.2.1.1 q.2.2.1 (hV ▸ q'.2.2.1) ht ht' h u'
      have hq : D.gapPoint q' t' u' = (AffineMap.lineMap
          (D.rimAt q.1.2.2.1 (D.gapStart q.1.2.1 t' q'.1.2.2))
          (D.rimAt q.1.2.2.1 (D.gapStop q.1.2.1 t' q'.1.2.2)) (u' : ℝ) : ℂ) := by
        simp only [gapPoint, hw, hV, q.2.1.2 _ q.2.2.1]
      rw [← hq, q.2.1.2 _ q.2.2.1] at hpos
      have hzero : chordMap (D.rimAt q.1.1.1 (D.gapStart q.1.2.1 t q.1.2.2))
          (D.rimAt q.1.1.1 (D.gapStop q.1.2.1 t q.1.2.2)) (D.gapPoint q t u) = 0 :=
        ((setOf_chordMap_eq_zero (norm_rimAt _ _) (norm_rimAt _ _)
          (rimAt_gapStart_ne hD q.2.1.1 q.2.2.1 (q.2.1.2 _ q.2.2.1) ht)).ge
            ((range_gapPoint q t).subset ⟨_, mem_range_self u, rfl⟩)).2
      rw [← he] at hpos
      exact hpos.ne' hzero
    rcases lt_trichotomy t' t with hlt | rfl | hlt
    · exact key q q' t t' u u' hw hV ht ht' (Or.inl hlt) he
    · exact key q q' t' t' u u' hw hV ht ht' (Or.inr ⟨rfl, fun hs => h (by
        rw [show q'.1.2 = q.1.2 from Prod.ext hV hs])⟩) he
    · exact key q' q t' t u' u hw.symm hV.symm ht' ht (Or.inl hlt) he.symm
  · have hmem : ∀ (q : D.gaps) (t : ℝ) (u : I), |t| ≤ 1 →
        (D.gapPoint q t u : ℂ) ∈ D.cellSection q.1.1.1 q.1.2.1 t := fun q t u ht =>
      cellChord_subset hD q.2.1.1 q.2.2.1 (q.2.1.2 _ q.2.2.1) ht
        ((range_gapPoint q t).subset ⟨_, mem_range_self u, rfl⟩)
    refine disjoint_left.1 (disjoint_cellSection hX hD q.2.1.1 q'.2.1.1 (Ne.symm hV)
      (fun s hs => hs.elim (q.2.1.2 s) fun h' => (q'.2.1.2 s h').trans hw) ht ht') (hmem q t u ht) ?_
    rw [he, ← hw]
    exact hmem q' t' u' ht'

/-- **A face is a disc with the sides and the parabolic part on its rim.** -/
theorem exists_rimFaceChart (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hD : D.IsPrime)
    (i : Fin m) (b : Bool) (f : Fin (D.sides i)) :
    ∃ φ : ℂ → X, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = D.edgeFace i b f ∧
      (∀ v ∈ ball (0 : ℂ) 1, ∀ i b z, φ v ≠ D.side i b z) ∧
      (∀ j c z, D.side j c z ∈ D.edgeFace i b f → ∃ u : Circle, φ u = D.side j c z) ∧
      ∀ v ∈ ball (0 : ℂ) 1, φ v ∉ parabolic P := by
  have := hX.t2Space
  obtain ⟨e, he, her, hrim⟩ := exists_disc_face hX hP i.pos
    (x := D.side i b (D.edgePoint i f))
    (fun i _ _ _ => (lt_of_lt_of_le two_pos (hD.two_le_sides i)).ne')
    (side_mem b (edgePoint_mem_edges D i f))
  let φ : ℂ → X := Function.extend Subtype.val e fun _ => e ⟨0, mem_closedBall_self zero_le_one⟩
  have hφ : ∀ z : closedBall (0 : ℂ) 1, φ z = e z :=
    fun z => Subtype.val_injective.extend_apply _ _ z
  have hbd : ∀ z : closedBall (0 : ℂ) 1, ∀ j c w, e z = D.side j c w → ‖(z : ℂ)‖ = 1 := by
    intro z j c w h
    have hw : D.side j c w ∈ D.face (D.side i b (D.edgePoint i f)) :=
      h ▸ her ▸ mem_range_self z
    obtain ⟨k, hk⟩ := exists_mem_edgeArc ((D.slab_mem_iff j _).1 (face_subset _ hw).1)
      (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le two_pos (hD.two_le_sides j)))
    have hmem := mem_boundary_face_of_side _ hk hw
    refine (hrim z (her ▸ mem_range_self z)).1 ?_
    convert hmem using 1
    exact Subtype.ext h
  refine ⟨φ, ?_, fun z hz z' hz' h => ?_, ?_, fun v hv j c w h => ?_, fun j c z h => ?_,
    fun v hv hpar => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert he.continuous using 1
    exact funext hφ
  · rw [show z = ((⟨z, hz⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl,
      show z' = ((⟨z', hz'⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl] at h ⊢
    rw [hφ, hφ] at h
    rw [he.injective h]
  · show φ '' closedBall 0 1 = D.face _
    rw [← her, image_eq_range]
    exact congrArg range (funext hφ)
  · have h' : e ⟨v, ball_subset_closedBall hv⟩ = D.side j c w := (hφ _).symm.trans h
    exact (mem_ball_zero_iff.1 hv).ne (hbd _ _ _ _ h')
  · obtain ⟨w, hw⟩ := her.ge h
    refine ⟨⟨w, mem_sphere_zero_iff_norm.2 (hbd w _ _ _ hw)⟩, ?_⟩
    exact (hφ w).trans hw
  · -- inside, the face is the boundary of the manifold nearby
    set w : closedBall (0 : ℂ) 1 := ⟨v, ball_subset_closedBall hv⟩
    have hw : e w ∈ D.face _ := her ▸ mem_range_self w
    have hnb := face_mem_nhdsWithin_boundary hX hD hP.2.2.2.2.2.2.1 hw fun hb =>
      (mem_ball_zero_iff.1 hv).ne ((hrim w hw).1 hb)
    obtain ⟨U, hU, hwU, hUF⟩ := mem_nhdsWithin.1 hnb
    rw [show φ v = e w from hφ w, parabolic, _root_.mem_closure_iff] at hpar
    obtain ⟨y, hyU, hyb, hyP⟩ := hpar U hU hwU
    exact hyP (face_subset _ (hUF ⟨hyU, hyb⟩)).1

end SkeinStructure.Guts.DiscSystem

end
