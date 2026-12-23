import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Torus

/-!
# The code of the diagram of the solid torus

The β-circle meets each loop once.  The curves cut the torus into a hexagon, with the base point,
and two triangles with a corner at the common point of the loops.  The clauses of the code are
proved one by one, for the torus and for the torus without the centres of the triangles.
-/

namespace BorderedFloer.BorderedDiagramTest

noncomputable section

open HeegaardFloer SolidTorus
open Set Topology

/-- The α-curve through a crossing of the diagram. -/
def solidLow : Fin 3 → Fin 0 ⊕ Fin 2 := ![Sum.inr 0, Sum.inr 1, Sum.inr 0]

/-- The β-circle through a crossing of the diagram. -/
def solidUp (_ : Fin 3) : Fin (0 + 1) := 0

/-- The arcs of the diagram. -/
def solidEdge (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  (![![(2, 2), (1, 0), (2, 0), (1, 2)], ![(0, 1), (2, 3), (0, 3), (2, 1)],
    ![(0, 2), (1, 3), (0, 0), (1, 1)]] : Fin 3 → Fin 4 → Fin 3 × ZMod 4) d.1 d.2

/-- The corners in the region of the base point. -/
def solidBase : Finset (Fin 3 × ZMod 4) :=
  {(0, 0), (2, 1), (1, 2), (0, 2), (2, 3), (1, 0)}

/-- The piece of the square of a corner: the hexagon `0`, or one of the two triangles. -/
def pieceOf (d : Fin 3 × ZMod 4) : Fin 3 :=
  (![![0, 1, 0, 2], ![0, 2, 0, 1], ![1, 0, 2, 0]] : Fin 3 → Fin 4 → Fin 3) d.1 d.2

/-- Twice the position of the crossing of a corner in the closed square. -/
def spotInt (d : Fin 3 × ZMod 4) : ℤ × ℤ :=
  (![![(2, 2), (2, 0), (0, 0), (0, 2)], ![(1, 2), (1, 2), (1, 0), (1, 0)],
    ![(2, 1), (2, 1), (0, 1), (0, 1)]] : Fin 3 → Fin 4 → ℤ × ℤ) d.1 d.2

/-- Where the crossing of a corner sits in the closed square. -/
def spot (d : Fin 3 × ZMod 4) : ℂ := ⟨(spotInt d).1 / 2, (spotInt d).2 / 2⟩

/-- Twice the way along the arc of an end. -/
def stepInt (d : Fin 3 × ZMod 4) : ℤ × ℤ :=
  (![![(0, -1), (-1, 0), (0, 1), (1, 0)], ![(1, 0), (-1, -1), (-1, 0), (1, 1)],
    ![(0, -1), (-1, -1), (0, 1), (1, 1)]] : Fin 3 → Fin 4 → ℤ × ℤ) d.1 d.2

/-- The unit vector of an end. -/
def ray (j : ZMod 4) : ℂ := (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) j

/-- The diagonal of a quarter. -/
def diag (j : ZMod 4) : ℂ :=
  (![⟨1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩] : Fin 4 → ℂ) j

theorem ray_eq (j : ZMod 4) : Complex.I ^ j.val = ray j := by
  fin_cases j <;> simp [ray, ZMod.val, pow_succ]

theorem diag_mem_sector (j : ZMod 4) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    (s / 4) • diag j ∈ sector j := by
  refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, ?_, ?_⟩ <;> fin_cases j <;>
    simp [diag, ZMod.val, pow_succ, abs_div, abs_of_pos h0] <;> linarith

/-- The signs of the coordinates in a quarter. -/
theorem sector_signs {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) :
    z ∈ Metric.ball (0 : ℂ) 1 ∧ 0 < (diag j).re * z.re ∧ 0 < (diag j).im * z.im := by
  obtain ⟨hn, h1, h2⟩ := hz
  refine ⟨mem_ball_zero_iff.2 hn, ?_⟩
  fin_cases j <;> simp [diag, ZMod.val, pow_succ] at h1 h2 ⊢ <;> constructor <;> linarith

/-- The pieces of the open square. -/
def piece (i : Fin 3) : Set ℂ :=
  {w | (0 < w.re ∧ w.re < 1) ∧ (0 < w.im ∧ w.im < 1) ∧
    (![-1 / 2, -1, 1 / 2] : Fin 3 → ℝ) i < w.im - w.re ∧
    w.im - w.re < (![1 / 2, -1 / 2, 1] : Fin 3 → ℝ) i}

/-- Their closures. -/
def closedPiece (i : Fin 3) : Set ℂ :=
  {w | (0 ≤ w.re ∧ w.re ≤ 1) ∧ (0 ≤ w.im ∧ w.im ≤ 1) ∧
    (![-1 / 2, -1, 1 / 2] : Fin 3 → ℝ) i ≤ w.im - w.re ∧
    w.im - w.re ≤ (![1 / 2, -1 / 2, 1] : Fin 3 → ℝ) i}

/-- The surface off the curves. -/
abbrev offCurves : Set Space := surface \ (solidA ∪ solidB)

/-- The image of a piece. -/
abbrev face (i : Fin 3) : Set Space := (fun w => (torusMap w : Space)) '' piece i

theorem face_subset (i : Fin 3) : face i ⊆ offCurves := by
  rintro _ ⟨w, ⟨⟨x1, x2⟩, ⟨y1, y2⟩, d1, d2⟩, rfl⟩
  refine ⟨(torusMap w).2, ?_⟩
  rintro (h | h)
  · rcases (mem_solidA w).1 h with h | h
    · exact not_int_of_between 0 (by simpa using x1) (by simpa using x2) h
    · exact not_int_of_between 0 (by simpa using y1) (by simpa using y2) h
  · rw [mem_solidB] at h
    fin_cases i <;> simp at d1 d2
    · exact not_int_of_between (-1) (by norm_num; linarith) (by norm_num; linarith) h
    · exact not_int_of_between (-2) (by norm_num; linarith) (by norm_num; linarith) h
    · exact not_int_of_between 0 (by norm_num; linarith) (by norm_num; linarith) h

theorem exists_face {p : Space} (hp : p ∈ offCurves) : ∃ i, p ∈ face i := by
  obtain ⟨w, hw, hx, hy⟩ := exists_torusMap ⟨p, hp.1⟩
  have hwp : (torusMap w : Space) = p := congrArg Subtype.val hw
  have hA := hp.2
  rw [← hwp, mem_union, mem_solidA, mem_solidB, not_or, not_or] at hA
  obtain ⟨⟨nx, ny⟩, nd⟩ := hA
  have x0 : 0 < w.re := hx.1.lt_of_ne fun e => nx ⟨0, by simp [← e]⟩
  have y0 : 0 < w.im := hy.1.lt_of_ne fun e => ny ⟨0, by simp [← e]⟩
  rcases lt_trichotomy (w.im - w.re) (-1 / 2) with h | h | h
  · exact ⟨1, w, ⟨⟨x0, hx.2⟩, ⟨y0, hy.2⟩, by simp; linarith [hx.2], by simpa using h⟩, hwp⟩
  · exact absurd ⟨-1, by rw [h]; norm_num⟩ nd
  rcases lt_trichotomy (w.im - w.re) (1 / 2) with h' | h' | h'
  · exact ⟨0, w, ⟨⟨x0, hx.2⟩, ⟨y0, hy.2⟩, by simpa using h, by simpa using h'⟩, hwp⟩
  · exact absurd ⟨0, by rw [h']; norm_num⟩ nd
  · exact ⟨2, w, ⟨⟨x0, hx.2⟩, ⟨y0, hy.2⟩, by simpa using h', by simp; linarith [hy.2]⟩, hwp⟩

theorem eq_of_mem_face {i k : Fin 3} {p : Space} (hi : p ∈ face i) (hk : p ∈ face k) : i = k := by
  obtain ⟨v, ⟨vx, vy, vd⟩, rfl⟩ := hi
  obtain ⟨w, ⟨wx, wy, wd⟩, h⟩ := hk
  obtain rfl := eq_of_torusMap (v := w) (w := v)
    (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) (Subtype.ext h)
  fin_cases i <;> fin_cases k <;> simp at vd wd ⊢ <;> linarith

theorem mem_face_of_mem_closedPiece {i : Fin 3} {w : ℂ} (hw : w ∈ closedPiece i)
    (h : (torusMap w : Space) ∈ offCurves) : (torusMap w : Space) ∈ face i := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, d1, d2⟩ := hw
  have hA := h.2
  rw [mem_union, mem_solidA, mem_solidB, not_or, not_or] at hA
  obtain ⟨⟨nx, ny⟩, nd⟩ := hA
  have a1 : 0 < w.re := x1.lt_of_ne fun e => nx ⟨0, by simp [← e]⟩
  have a2 : w.re < 1 := x2.lt_of_ne fun e => nx ⟨1, by simp [e]⟩
  have a3 : 0 < w.im := y1.lt_of_ne fun e => ny ⟨0, by simp [← e]⟩
  have a4 : w.im < 1 := y2.lt_of_ne fun e => ny ⟨1, by simp [e]⟩
  refine ⟨w, ⟨⟨a1, a2⟩, ⟨a3, a4⟩, d1.lt_of_ne fun e => ?_, d2.lt_of_ne fun e => ?_⟩, rfl⟩ <;>
    fin_cases i <;> simp at e <;>
    first
      | exact nd ⟨-1, by push_cast; linarith⟩
      | exact nd ⟨0, by push_cast; linarith⟩

theorem convex_piece (i : Fin 3) : Convex ℝ (piece i) := by
  intro v hv w hw a b ha hb hab
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩, v5, v6⟩ := hv
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, w5, w6⟩ := hw
  obtain rfl : b = 1 - a := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    rcases eq_or_lt_of_le ha with h | h <;> first | (subst h; simpa) | nlinarith

theorem isOpen_piece (i : Fin 3) : IsOpen (piece i) := by
  simp only [piece, ofPred_and]
  refine ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)).inter
    (((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)))
    <;> fun_prop

theorem piece_nonempty (i : Fin 3) : (piece i).Nonempty :=
  ⟨(![⟨1 / 2, 1 / 2⟩, ⟨5 / 6, 1 / 6⟩, ⟨1 / 6, 5 / 6⟩] : Fin 3 → ℂ) i, by
    fin_cases i <;> norm_num [piece]⟩

/-- The pieces are drawn on the torus without overlaps. -/
theorem isEmbedding_piece (i : Fin 3) : IsEmbedding fun w : piece i => (torusMap w : Space) := by
  have hinj : InjOn torusMap (piece i) := fun v hv w hw h => eq_of_torusMap
    (abs_lt.2 ⟨by linarith [hv.1, hw.1], by linarith [hv.1, hw.1]⟩)
    (abs_lt.2 ⟨by linarith [hv.2.1, hw.2.1], by linarith [hv.2.1, hw.2.1]⟩) h
  have hopen : IsOpenEmbedding fun w : piece i => torusMap w :=
    .of_continuous_injective_isOpenMap
      ((continuous_torusMap.subtype_mk fun w => (torusMap w).2).comp continuous_subtype_val)
      hinj.injective (isOpenMap_torusMap.comp (isOpen_piece i).isOpenMap_subtype_val)
  exact IsEmbedding.subtypeVal.comp hopen.isEmbedding

/-- A face is a copy of its piece. -/
theorem exists_homeomorph_piece (i : Fin 3) :
    ∃ f : face i ≃ₜ piece i, ∀ x, (torusMap (f x) : Space) = x := by
  have hr : range (fun w : piece i => (torusMap w : Space)) = face i := by
    ext y; simp [face]
  refine ⟨(Homeomorph.setCongr hr).symm.trans (isEmbedding_piece i).toHomeomorph.symm, fun x => ?_⟩
  exact congrArg Subtype.val ((isEmbedding_piece i).toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr hr).symm x))

/-- A face is a disc. -/
theorem nonempty_homeomorph_face (i : Fin 3) :
    Nonempty (face i ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have hb : Bornology.IsBounded (piece i) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun w hw => ?_
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hw
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [abs_of_pos h1, abs_of_pos h3]; linarith
  obtain ⟨e, he, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_piece i) ((isOpen_piece i).interior_eq.symm ▸ piece_nonempty i) hb
  rw [(isOpen_piece i).interior_eq] at he
  obtain ⟨f, -⟩ := exists_homeomorph_piece i
  exact ⟨f.trans ((e.image (piece i)).trans (Homeomorph.setCongr he))⟩

/-- The faces are the regions. -/
theorem region_eq_face {i : Fin 3} {p : Space} (hp : p ∈ face i) :
    region surface (solidA ∪ solidB) p = face i := by
  refine Subset.antisymm (fun q hq => ?_) (((convex_piece i).isPreconnected.image _
    continuous_torusMap.continuousOn).subset_connectedComponentIn hp (face_subset i))
  let t : Fin 3 → Set Space := fun k => (fun w => (torusMap w : Space)) '' closedPiece k
  have ht : ∀ k, IsClosed (t k) := fun k => by
    refine (IsCompact.image ?_ continuous_torusMap).isClosed
    refine (IsCompact.reProdIm (s := Icc (0 : ℝ) 1) (t := Icc (0 : ℝ) 1) isCompact_Icc
      isCompact_Icc).of_isClosed_subset ?_ fun w hw => ⟨hw.1, hw.2.1⟩
    simp only [closedPiece, ofPred_and]
    refine ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (((isClosed_le ?_ ?_).inter
      (isClosed_le ?_ ?_)).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_))) <;> fun_prop
  have hsub : ∀ k, face k ⊆ t k := fun k => image_mono fun w ⟨a, b, c, d⟩ =>
    ⟨⟨a.1.le, a.2.le⟩, ⟨b.1.le, b.2.le⟩, c.le, d.le⟩
  have hback : ∀ k y, y ∈ t k → y ∈ offCurves → y ∈ face k := by
    rintro k _ ⟨w, hw, rfl⟩ h
    exact mem_face_of_mem_closedPiece hw h
  obtain ⟨k, hk⟩ := exists_face (connectedComponentIn_subset _ _ hq)
  by_contra hne
  have hki : k ≠ i := fun e => hne (e ▸ hk)
  obtain ⟨r, hr, hri, hrj⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (t i) (⋃ j ∈ ({i}ᶜ : Set (Fin 3)), t j) (ht i)
    ((Set.toFinite _).isClosed_biUnion fun j _ => ht j)
    (fun y hy => by
      obtain ⟨j, hj⟩ := exists_face (connectedComponentIn_subset _ _ hy)
      by_cases e : j = i
      · exact Or.inl (hsub i (e ▸ hj))
      · exact Or.inr (mem_biUnion e (hsub j hj)))
    ⟨p, mem_connectedComponentIn (face_subset i hp), hsub i hp⟩
    ⟨q, hq, mem_biUnion hki (hsub k hk)⟩
  obtain ⟨j, hj, hrj⟩ := mem_iUnion₂.1 hrj
  have hro := connectedComponentIn_subset _ _ hr
  exact hj (eq_of_mem_face (hback j r hrj hro) (hback i r hri hro))

/-- A corner lies in the piece it is assigned to. -/
theorem spot_mem_piece (d : Fin 3 × ZMod 4) {z : ℂ} (hz : z ∈ sector d.2) :
    spot d + (1 / 16 : ℝ) • lin d.1 z ∈ piece (pieceOf d) := by
  obtain ⟨hb, h1, h2⟩ := sector_signs hz
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hb
  obtain ⟨p, j⟩ := d
  fin_cases p <;> fin_cases j <;>
    simp [diag, spot, spotInt, pieceOf, piece, lin_apply, axis₁, axis₂] at h1 h2 ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The spot of a corner lies over its crossing. -/
theorem torusMap_spot (d : Fin 3 × ZMod 4) (v : ℂ) :
    torusMap (spot d + v) = torusMap (centre d.1 + v) := by
  rw [torusMap_eq_iff]
  obtain ⟨p, j⟩ := d
  fin_cases p <;> fin_cases j <;>
    norm_num [spot, spotInt, centre] <;>
    first
      | exact ⟨1, by push_cast; ring⟩
      | exact ⟨⟨1, by push_cast; ring⟩, 1, by push_cast; ring⟩

/-- The charts `c` of a part `S` of the surface have the discs of the charts of the surface. -/
def AreCharts {S : Set Space} (c : Fin 3 → OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ p, (c p).target = Metric.ball 0 1 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (((c p).symm z : S) : Space) = torusMap (planeChart p z)

theorem areCharts_chart : AreCharts chart := fun _ => ⟨rfl, fun _ _ => rfl⟩

theorem cornerSet_subset_face {S : Set Space} {c : Fin 3 → OpenPartialHomeomorph S ℂ}
    (hc : AreCharts c) (d : Fin 3 × ZMod 4) : cornerSet (c d.1) d.2 ⊆ face (pieceOf d) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨_, spot_mem_piece d hz, ?_⟩
  simp only
  rw [(hc d.1).2 z (mem_ball_zero_iff.2 hz.1)]
  exact congrArg Subtype.val (torusMap_spot d _)

/-- Along an arc the spot moves to that of the next corner. -/
theorem spot_faceNext (d : Fin 3 × ZMod 4) :
    spot (faceNext solidEdge d) = spot d + (1 / 2 : ℝ) • lin d.1 (ray d.2) ∧
      spot d = spot (faceNext solidEdge d) +
        (1 / 2 : ℝ) • lin (solidEdge d).1 (ray (solidEdge d).2) ∧
      pieceOf (faceNext solidEdge d) = pieceOf d := by
  have hs : ∀ e : Fin 3 × ZMod 4, lin e.1 (ray e.2) = ⟨(stepInt e).1, (stepInt e).2⟩ := by
    rintro ⟨p, j⟩
    fin_cases p <;> fin_cases j <;>
      simp [stepInt, lin_apply, axis₁, axis₂, ray, Complex.ext_iff]
  have h : ∀ e, spotInt (faceNext solidEdge e) = spotInt e + stepInt e ∧
      spotInt e = spotInt (faceNext solidEdge e) + stepInt (solidEdge e) ∧
      pieceOf (faceNext solidEdge e) = pieceOf e := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := h d
  refine ⟨?_, ?_, h3⟩
  · rw [hs, spot, spot, h1]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  · rw [hs (solidEdge d), spot, spot]
    nth_rw 1 2 [h2]
    refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- An arc lies on the curves and, inside, avoids the crossings. -/
theorem arc_mem (d : Fin 3 × ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (torusMap (spot d + (t / 2) • lin d.1 (ray d.2)) : Space) ∈ solidA ∪ solidB ∧
      (torusMap (spot d + (t / 2) • lin d.1 (ray d.2)) : Space) ∉ range crossing := by
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨p, j⟩ := d
  have hno : ∀ c : Fin 3, (∃ a : ℤ, 2 * (centre c).re = a) ∧ ∃ b : ℤ, 2 * (centre c).im = b :=
    fun c => by
      refine ⟨⟨(![0, 1, 0] : Fin 3 → ℤ) c, ?_⟩, (![0, 0, 1] : Fin 3 → ℤ) c, ?_⟩ <;>
        fin_cases c <;> simp [centre]
  refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [mem_union, mem_solidA, mem_solidB]
    fin_cases p <;> fin_cases j <;> simp [spot, spotInt, lin_apply, axis₁, axis₂, ray] <;>
      first
        | exact Or.inl (Or.inl ⟨0, by push_cast; linarith⟩)
        | exact Or.inl (Or.inl ⟨1, by push_cast; linarith⟩)
        | exact Or.inl (Or.inr ⟨0, by push_cast; linarith⟩)
        | exact Or.inl (Or.inr ⟨1, by push_cast; linarith⟩)
        | exact Or.inr ⟨0, by push_cast; linarith⟩
        | exact Or.inr ⟨-1, by push_cast; linarith⟩
  · obtain ⟨i, k, h1, h2⟩ := torusMap_eq_iff.1 (Subtype.ext hc)
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hno c
    have ex : ∃ n : ℤ, 2 * (spot (p, j) + (t / 2) • lin p (ray j)).re = n :=
      ⟨a - 2 * i, by push_cast; linarith⟩
    have ey : ∃ n : ℤ, 2 * (spot (p, j) + (t / 2) • lin p (ray j)).im = n :=
      ⟨b - 2 * k, by push_cast; linarith⟩
    fin_cases p <;> fin_cases j <;> simp [spot, spotInt, lin_apply, axis₁, axis₂, ray] at ex ey <;>
      first
        | exact not_int_of_between 0 (by push_cast; linarith) (by push_cast; linarith) ex
        | exact not_int_of_between 1 (by push_cast; linarith) (by push_cast; linarith) ex
        | exact not_int_of_between 0 (by push_cast; linarith) (by push_cast; linarith) ey
        | exact not_int_of_between 1 (by push_cast; linarith) (by push_cast; linarith) ey

/-- The centre of a triangle. -/
def hole (i : Fin 3) : ℂ := (![0, ⟨5 / 6, 1 / 6⟩, ⟨1 / 6, 5 / 6⟩] : Fin 3 → ℂ) i

/-- The centres of the triangles on the torus. -/
def holes : Set Space :=
  {(torusMap ⟨5 / 6, 1 / 6⟩ : Space), (torusMap ⟨1 / 6, 5 / 6⟩ : Space)}

/-- A point over one near the lower left corner of the square is no centre of a triangle. -/
theorem notMem_holes {w : ℂ} (hr : -1 / 6 < w.re ∧ w.re < 5 / 6)
    (hi : -1 / 6 < w.im ∧ w.im < 5 / 6) : (torusMap w : Space) ∉ holes := by
  rintro (h | h) <;> obtain ⟨i, j, h1, h2⟩ := torusMap_eq_iff.1 (Subtype.ext h)
  · exact not_int_of_between (x := w.re - 5 / 6) (-1) (by push_cast; linarith)
      (by push_cast; linarith) ⟨i, by rw [h1]; ring⟩
  · exact not_int_of_between (x := w.im - 5 / 6) (-1) (by push_cast; linarith)
      (by push_cast; linarith) ⟨j, by rw [h2]; ring⟩

/-- The part `S` of the surface has all its points but perhaps the centres of the triangles. -/
def IsAlmostAll (S : Set Space) : Prop := surface \ holes ⊆ S ∧ S ⊆ surface

theorem isAlmostAll_surface : IsAlmostAll surface := ⟨sdiff_subset, subset_rfl⟩

/-! ### The triangles without their centres -/

theorem mem_holes {i : Fin 3} {w : ℂ} (hw : w ∈ piece i) (h : (torusMap w : Space) ∈ holes) :
    w = hole i := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, d1, d2⟩ := hw
  rcases h with h | h <;>
    obtain rfl := eq_of_torusMap (abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩)
      (abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩) (Subtype.ext h) <;>
    fin_cases i <;> first | rfl | (exfalso; revert d1 d2; norm_num)

/-- A small circle round the centre of a triangle. -/
def round (i : Fin 3) (u : Circle) : ℂ := hole i + (1 / 24 : ℝ) * (u : ℂ)

theorem round_mem_piece {i : Fin 3} (hi : i ≠ 0) (u : Circle) : round i u ∈ piece i := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe u).le)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans (Circle.norm_coe u).le)
  fin_cases i
  · exact absurd rfl hi
  all_goals
    simp [piece, round, hole]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Without its centre a triangle is no disc. -/
theorem not_disc {i : Fin 3} (hi : i ≠ 0) :
    ¬ Nonempty (region (surface \ holes) (solidA ∪ solidB) (torusMap (round i 1)) ≃ₜ
      Metric.ball (0 : ℂ) 1) := by
  rintro ⟨f⟩
  have hne : ∀ u, round i u ≠ hole i := fun u h => by simp [round] at h
  have hmem : ∀ u, (torusMap (round i u) : Space) ∈ (surface \ holes) \ (solidA ∪ solidB) :=
    fun u =>
      have h1 := face_subset i ⟨_, round_mem_piece hi u, rfl⟩
      ⟨⟨h1.1, fun h => hne u (mem_holes (round_mem_piece hi u) h)⟩, h1.2⟩
  have hround : Continuous fun u => (torusMap (round i u) : Space) :=
    continuous_torusMap.comp (by unfold round; fun_prop)
  -- the small circle runs in the region, which is the triangle without its centre
  have hin : ∀ u, (torusMap (round i u) : Space) ∈
      region (surface \ holes) (solidA ∪ solidB) (torusMap (round i 1)) := fun u =>
    (isPreconnected_range hround).subset_connectedComponentIn ⟨1, rfl⟩ (range_subset_iff.2 hmem)
      ⟨u, rfl⟩
  have hsub : ∀ x ∈ region (surface \ holes) (solidA ∪ solidB) (torusMap (round i 1)),
      x ∈ face i ∧ x ∉ holes := fun x hx =>
    ⟨region_eq_face ⟨_, round_mem_piece hi 1, rfl⟩ ▸
      connectedComponentIn_mono _ (sdiff_subset_sdiff_left sdiff_subset) hx,
      (connectedComponentIn_subset _ _ hx).1.2⟩
  obtain ⟨g, hg⟩ := exists_homeomorph_piece i
  let v : region (surface \ holes) (solidA ∪ solidB) (torusMap (round i 1)) → ℂ := fun x =>
    (g ⟨x, (hsub x x.2).1⟩ : ℂ) - hole i
  have hv : Continuous v := by fun_prop
  have hv0 : ∀ x, v x ≠ 0 := fun x h => (hsub x x.2).2 (by
    rw [← hg ⟨x, (hsub x x.2).1⟩, sub_eq_zero.1 h]
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl rfl
    · exact Or.inr rfl)
  let ang : region (surface \ holes) (solidA ∪ solidB) (torusMap (round i 1)) → Circle := fun x =>
    ⟨v x / ‖v x‖, mem_sphere_zero_iff_norm.2 (by simp [hv0 x])⟩
  have hang : Continuous ang :=
    (hv.div (Complex.continuous_ofReal.comp hv.norm) fun x => by simpa using hv0 x).subtype_mk _
  have hvu : ∀ u, v ⟨_, hin u⟩ = (1 / 24 : ℝ) * (u : ℂ) := fun u => by
    have : (g ⟨_, (hsub _ (hin u)).1⟩ : ℂ) = round i u :=
      congrArg Subtype.val
        ((isEmbedding_piece i).injective (a₂ := ⟨_, round_mem_piece hi u⟩) (hg _))
    simp only [v, this]
    exact add_sub_cancel_left _ _
  -- the region is contracted to a point
  let k : Circle × unitInterval → Metric.ball (0 : ℂ) 1 := fun q =>
    ⟨((1 - q.2 : ℝ) : ℂ) * f ⟨_, hin q.1⟩, by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 q.2.2.2)]
      have h1 := mem_ball_zero_iff.1 (f ⟨_, hin q.1⟩).2
      nlinarith [q.2.2.1, q.2.2.2, norm_nonneg (f ⟨_, hin q.1⟩ : ℂ)]⟩
  have hk : Continuous k := ((Complex.continuous_ofReal.comp (by fun_prop)).mul
    (continuous_subtype_val.comp (f.continuous.comp
      ((hround.comp continuous_fst).subtype_mk fun q => hin q.1)))).subtype_mk _
  obtain ⟨L, hL, hu⟩ := exists_angle (f := id) (c := ang (f.symm ⟨0, by simp⟩))
    (hang.comp (f.symm.continuous.comp hk)) (fun u => by
      have h1 : k (u, 0) = f ⟨_, hin u⟩ := Subtype.ext (by simp [k])
      simp only [Function.comp_apply, h1, f.symm_apply_apply]
      exact Circle.ext (by simp [ang, hvu, Circle.norm_coe]; ring)) fun u => by
        have h1 : k (u, 1) = ⟨0, by simp⟩ := Subtype.ext (by simp [k])
        simp only [Function.comp_apply, h1]
  exact no_angle L hL hu

/-! ### The clauses of the code -/

theorem crossing_mem {p : Fin 3} (hp : p ≠ 0) : crossing p ∈ solidA ∩ solidB := by
  simp only [crossing, mem_inter_iff, mem_solidA, mem_solidB]
  fin_cases p
  · exact absurd rfl hp
  · exact ⟨Or.inr ⟨0, by simp [centre]⟩, -1, by simp [centre]; norm_num⟩
  · exact ⟨Or.inl ⟨0, by simp [centre]⟩, 0, by simp [centre]⟩

/-- The crossings are distinct; they are the common point of the loops, which is on no β-circle,
and the points where the β-circle meets a loop. -/
theorem solid_points : Function.Injective crossing ∧ crossing 0 = solidLoop 0 1 ∧
    crossing 0 ∉ solidB ∧
    ∀ y, y ∈ range crossing ↔ y = solidLoop 0 1 ∨ y ∈ solidA ∩ solidB := by
  have hl : solidLoop 0 1 = crossing 0 := by
    have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
    simp [solidLoop, annulus, crossing, torusMap, centre, h1]
  refine ⟨fun p q h => ?_, hl.symm, ?_, fun y => ⟨?_, ?_⟩⟩
  · obtain ⟨i, j, h1, h2⟩ := torusMap_eq_iff.1 (Subtype.ext h)
    fin_cases p <;> fin_cases q <;> simp [centre] at h1 h2 ⊢ <;>
      first
        | (have : (2 * i : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * i = 1)
           omega)
        | (have : (2 * i : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * i = -1)
           omega)
        | (have : (2 * j : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = 1)
           omega)
        | (have : (2 * j : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = -1)
           omega)
  · rw [crossing, mem_solidB]
    exact not_int_of_between (-1) (by norm_num [centre]) (by norm_num [centre])
  · rintro ⟨p, rfl⟩
    by_cases hp : p = 0
    · exact Or.inl (by rw [hp, hl])
    · exact Or.inr (crossing_mem hp)
  · rintro (rfl | ⟨hA, hB⟩)
    · exact ⟨0, hl.symm⟩
    · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hB
      obtain rfl : j = 0 := Fin.ext (by omega)
      have hm : solidBeta 0 u ∈ surface := by
        simp [solidBeta, meridian, surface, collar, core, norm_polar]
      obtain ⟨w, hw, -, -⟩ := exists_torusMap ⟨_, hm⟩
      have e : solidBeta 0 u = (torusMap w : Space) := (congrArg Subtype.val hw).symm
      rw [e] at hA hB ⊢
      rw [mem_solidA] at hA
      rw [mem_solidB] at hB
      obtain ⟨k, hk⟩ := hB
      rcases hA with ⟨n, hn⟩ | ⟨n, hn⟩
      · refine ⟨2, congrArg Subtype.val (torusMap_eq_iff.2 ⟨-n, -(k + n), ?_, ?_⟩)⟩ <;>
          simp [centre] <;> linarith
      · refine ⟨1, congrArg Subtype.val (torusMap_eq_iff.2 ⟨k - n + 1, -n, ?_, ?_⟩)⟩ <;>
          simp [centre] <;> linarith

/-- The crossing `1` is on the second loop, the crossing `2` on the first. -/
theorem solid_curves {p : Fin 3} (hp : p ≠ 0) :
    (∃ u, Sum.elim (fun i : Fin 0 => (i.elim0 : Circle → Space)) solidLoop (solidLow p) u =
      crossing p) ∧ ∃ u, solidBeta (solidUp p) u = crossing p := by
  refine ⟨?_, by simpa [solidUp] using (crossing_mem hp).2⟩
  fin_cases p
  · exact absurd rfl hp
  · exact (mem_loop_one _).2 ⟨0, by simp [centre]⟩
  · exact (mem_loop_zero _).2 ⟨0, by simp [centre]⟩

variable {S : Set Space} {c : Fin 3 → OpenPartialHomeomorph S ℂ}

/-- In the charts the curves are the axes. -/
theorem solid_charts (hc : AreCharts c) (p : Fin 3) : (c p).target = Metric.ball 0 1 ∧
    (((c p).symm 0 : S) : Space) = crossing p ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((((c p).symm z : S) : Space) ∈ (if p = 0 then range (solidLoop 0) else solidA) ↔
        z.im = 0) ∧
      ((((c p).symm z : S) : Space) ∈ (if p = 0 then range (solidLoop 1) else solidB) ↔
        z.re = 0) ∧
      (p = 0 → (((c p).symm z : S) : Space) ∈ solidA → z.im = 0 ∨ z.re = 0) ∧
      (p = 0 → (((c p).symm z : S) : Space) ∉ solidB) := by
  refine ⟨(hc p).1, ?_, fun z hz => ?_⟩
  · rw [(hc p).2 0 (Metric.mem_ball_self one_pos)]
    simp [planeChart, crossing]
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hz
  rw [(hc p).2 z hz]
  fin_cases p <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, Fin.reduceFinMk,
    one_ne_zero, mem_loop_zero, mem_loop_one, mem_solidA, mem_solidB, planeChart_re,
    planeChart_im, centre, axis₁, axis₂, show (2 : Fin 3) ≠ 0 by decide]
  · refine ⟨?_, ?_, fun _ h => ?_, fun _ => ?_⟩
    · rw [eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith)]
      simp
    · rw [eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith)]
      simp
    · rw [eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith),
        eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith)] at h
      simp at h
      rcases h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · exact not_int_of_between (-1) (by simp; linarith) (by simp; linarith)
  · refine ⟨?_, ?_, fun h => h.elim, fun h => h.elim⟩
    · have hx : ¬ ∃ n : ℤ, ((1 : ℝ) / 2 + (z.re + -1 * z.im) / 16) = n :=
        not_int_of_between 0 (by norm_num; linarith) (by norm_num; linarith)
      simp at hx ⊢
      constructor
      · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
        · exact absurd (by linarith : _ = (n : ℝ)) (hx n)
        · have := (eq_zero_of_small (x := -z.im / 16)
            (by simp [abs_lt]; constructor <;> linarith)).1 ⟨n, by linarith⟩
          linarith
      · intro h
        exact Or.inr ⟨0, by simp [h]⟩
    · constructor
      · rintro ⟨n, hn⟩
        simp at hn
        have := (eq_zero_of_small (x := -z.re / 16) (by simp [abs_lt]; constructor <;> linarith)).1
          ⟨n + 1, by push_cast; linarith⟩
        linarith
      · intro h
        exact ⟨-1, by simp [h]; linarith⟩
  · refine ⟨?_, ?_, fun h => h.elim, fun h => h.elim⟩
    · have hy : ¬ ∃ n : ℤ, ((1 : ℝ) / 2 + (-1 * z.re + -1 * z.im) / 16) = n :=
        not_int_of_between 0 (by norm_num; linarith) (by norm_num; linarith)
      simp at hy ⊢
      constructor
      · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
        · have := (eq_zero_of_small (x := -z.im / 16)
            (by simp [abs_lt]; constructor <;> linarith)).1 ⟨n, by linarith⟩
          linarith
        · exact absurd (by linarith : _ = (n : ℝ)) (hy n)
      · intro h
        exact Or.inl ⟨0, by simp [h]⟩
    · constructor
      · rintro ⟨n, hn⟩
        simp at hn
        have := (eq_zero_of_small (x := -z.re / 16) (by simp [abs_lt]; constructor <;> linarith)).1
          ⟨n, by linarith⟩
        linarith
      · intro h
        exact ⟨0, by simp [h]⟩

/-- The last parts of the loops are the positive axes of the chart at their common point. -/
theorem solid_ends (hc : AreCharts c) : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∃ r ∈ Ioo (0 : ℝ) 1,
      solidLoop 0 (Circle.exp (2 * Real.pi * -t)) = (((c 0).symm (r : ℂ) : S) : Space)) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, solidLoop 1 (Circle.exp (2 * Real.pi * -t)) =
      (((c 0).symm (r * Complex.I) : S) : Space) := by
  refine ⟨1 / 16, by norm_num, fun t ht => ?_⟩
  have hr : 16 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : -16 * -t = 16 * t := by ring
  refine ⟨⟨16 * t, hr, ?_⟩, 16 * t, hr, ?_⟩
  · rw [(solidLoop_exp (-t)).1, e, (hc 0).2 _ (by simpa [abs_of_pos ht.1] using hr.2)]
    rfl
  · rw [(solidLoop_exp (-t)).2, e, (hc 0).2 _ (by simpa [abs_of_pos ht.1] using hr.2)]
    rfl

/-- The charts induce one orientation. -/
theorem solid_coherent (hS : IsAlmostAll S) (hc : AreCharts c) : AreCoherentlyOriented c := by
  refine fun p q => ⟨fun t z => (torusMap ((1 - t) • planeChart p z + t • planeChart q z) : Space),
    ?_, fun t ht => ⟨fun z hz w hw h => injOn_interp p q ht hz hw (Subtype.ext h),
      fun z hz => hS.1 ⟨(torusMap _).2, ?_⟩⟩,
    fun z hz => ⟨by simp [(hc p).2 z hz], by simp [(hc q).2 z hz]⟩⟩
  · refine (continuous_torusMap.comp ?_).continuousOn
    exact ((continuous_const.sub continuous_fst).smul
      ((continuous_planeChart p).comp continuous_snd)).add
      (continuous_fst.smul ((continuous_planeChart q).comp continuous_snd))
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hz
    have h : ∀ k, (-1 / 6 < (planeChart k z).re ∧ (planeChart k z).re < 5 / 6) ∧
        -1 / 6 < (planeChart k z).im ∧ (planeChart k z).im < 5 / 6 := fun k => by
      rw [planeChart_re, planeChart_im]
      fin_cases k <;> simp [centre, axis₁, axis₂] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    refine notMem_holes ?_ ?_
    · simpa using convex_Ioo _ _ (h p).1 (h q).1 ht' ht.1 (by ring)
    · simpa using convex_Ioo _ _ (h p).2 (h q).2 ht' ht.1 (by ring)

/-- The point at time `t` and height `s` of the strip along the arc that leaves by the end `d`. -/
def strip (d : Fin 3 × ZMod 4) (t s : ℝ) : ℂ :=
  (1 - t) • (spot d + (s / 64) • lin d.1 (diag d.2)) +
    t • (spot (faceNext solidEdge d) + (s / 64) • lin (faceNext solidEdge d).1
      (diag (faceNext solidEdge d).2))

/-- Off the arc, the strip stays in the piece of its first corner. -/
theorem strip_mem_piece (d : Fin 3 × ZMod 4) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) : strip d t s ∈ piece (pieceOf d) := by
  have hm : ∀ e : Fin 3 × ZMod 4, spot e + (s / 64) • lin e.1 (diag e.2) ∈ piece (pieceOf e) :=
    fun e => by
      have h := spot_mem_piece e (diag_mem_sector e.2 hs.1 hs.2)
      rwa [map_smul, smul_smul, show (1 / 16 : ℝ) * (s / 4) = s / 64 by ring] at h
  have h2 := hm (faceNext solidEdge d)
  rw [(spot_faceNext d).2.2] at h2
  exact convex_piece _ (hm d) h2 (sub_nonneg.2 ht.2) ht.1 (by ring)

/-- A half-plane that contains the arc leaving by an end but not the centre of the triangle of its
corner: the points `w` with `6 * (x * w.re + y * w.im) < z`.  In the hexagon it is the plane. -/
def wall (d : Fin 3 × ZMod 4) : ℤ × ℤ × ℤ :=
  (![![(0, 0, 1), (0, 1, 1), (0, 0, 1), (0, -1, -5)],
    ![(0, 0, 1), (-1, 1, 4), (0, 0, 1), (1, -1, 4)],
    ![(-1, 0, -5), (0, 0, 1), (1, 0, 1), (0, 0, 1)]] : Fin 3 → Fin 4 → ℤ × ℤ × ℤ) d.1 d.2

/-- The half-plane of the arc that ends at a corner. -/
def wallBefore (d : Fin 3 × ZMod 4) : ℤ × ℤ × ℤ :=
  (![![(0, 0, 1), (-1, 0, -5), (0, 0, 1), (1, 0, 1)],
    ![(0, 0, 1), (0, -1, -5), (0, 0, 1), (0, 1, 1)],
    ![(1, -1, 4), (0, 0, 1), (-1, 1, 4), (0, 0, 1)]] : Fin 3 → Fin 4 → ℤ × ℤ × ℤ) d.1 d.2

theorem corner_mem_walls (d : Fin 3 × ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    let w := spot d + (s / 64) • lin d.1 (diag d.2)
    6 * ((wall d).1 * w.re + (wall d).2.1 * w.im) < (wall d).2.2 ∧
      6 * ((wallBefore d).1 * w.re + (wallBefore d).2.1 * w.im) < (wallBefore d).2.2 := by
  obtain ⟨p, j⟩ := d
  obtain ⟨s0, s1⟩ := hs
  fin_cases p <;> fin_cases j <;>
    simp [wall, wallBefore, spot, spotInt, lin_apply, axis₁, axis₂, diag] <;>
    first | done | (constructor <;> linarith)

/-- The strip misses the centres of the triangles. -/
theorem strip_notMem_holes (d : Fin 3 × ZMod 4) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) : (torusMap (strip d t s) : Space) ∉ holes := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, d1, d2⟩ := strip_mem_piece d ht hs
  have hw : 6 * ((wall d).1 * (strip d t s).re + (wall d).2.1 * (strip d t s).im) <
      (wall d).2.2 := by
    have h1 := (corner_mem_walls d hs).1
    have h2 := (corner_mem_walls (faceNext solidEdge d) hs).2
    rw [(by decide : ∀ d, wallBefore (faceNext solidEdge d) = wall d) d] at h2
    have h := convex_Iio ((wall d).2.2 : ℝ) h1 h2 (sub_nonneg.2 ht.2) ht.1 (by ring)
    simp only [mem_Iio, smul_eq_mul] at h
    simp only [strip, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] at h ⊢
    linarith
  rintro (h | h) <;>
    rw [eq_of_torusMap (abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩)
      (abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩) (Subtype.ext h)] at d1 d2 hw <;>
    clear h x1 x2 y1 y2 <;> obtain ⟨p, j⟩ := d <;> fin_cases p <;> fin_cases j <;>
    simp [pieceOf, wall] at d1 d2 hw <;> linarith

/-- Each arc bounds a strip that runs from corner to corner. -/
theorem solid_arcs (hS : IsAlmostAll S) (hc : AreCharts c) (d : Fin 3 × ZMod 4) :
    solidEdge (solidEdge d) = d ∧ solidEdge d ≠ d ∧ ∃ h : ℝ → ℝ → Space,
      ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
      h 0 0 = crossing d.1 ∧ h 1 0 = crossing (solidEdge d).1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ solidA ∪ solidB ∧ h t 0 ∉ range crossing) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Space)) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((c (solidEdge d).1).symm (r * Complex.I ^ (solidEdge d).2.val) : S) : Space)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (c d.1) d.2 ∧
        h 1 s ∈ cornerSet (c (faceNext solidEdge d).1) (faceNext solidEdge d).2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ (solidA ∪ solidB) := by
  obtain ⟨hn1, hn2, -⟩ := spot_faceNext d
  have hball : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → ∀ j : ZMod 4,
      (r * Complex.I ^ j.val : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun hr j => by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hcorner : ∀ (e : Fin 3 × ZMod 4) {s : ℝ}, s ∈ Ioc (0 : ℝ) 1 →
      (torusMap (spot e + (s / 64) • lin e.1 (diag e.2)) : Space) ∈ cornerSet (c e.1) e.2 :=
    fun e s hs => by
      have hm := diag_mem_sector e.2 hs.1 hs.2
      refine ⟨_, hm, ?_⟩
      simp only
      rw [(hc e.1).2 _ (mem_ball_zero_iff.2 hm.1), torusMap_spot, planeChart, map_smul, smul_smul,
        show (1 / 16 : ℝ) * (s / 4) = s / 64 by ring]
  have h0 : ∀ t, strip d t 0 = spot d + (t / 2) • lin d.1 (ray d.2) := fun t => by
    rw [strip, hn1]
    simp only [zero_div, zero_smul, add_zero]
    module
  refine ⟨?_, ?_, fun t s => (torusMap (strip d t s) : Space), ?_, ?_, ?_, fun t ht => ?_,
    ⟨1 / 8, by norm_num, fun t ht => ?_⟩, ⟨1 / 8, by norm_num, fun t ht => ?_⟩,
    fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · exact (by decide : ∀ d, solidEdge (solidEdge d) = d) d
  · exact (by decide : ∀ d, solidEdge d ≠ d) d
  · refine (continuous_torusMap.comp ?_).continuousOn
    unfold strip
    fun_prop
  · simp only [h0, zero_div, zero_smul]
    exact congrArg Subtype.val ((torusMap_spot d 0).trans (by rw [add_zero]))
  · simp only [strip, sub_self, one_smul, zero_smul, zero_add, add_zero, zero_div]
    exact congrArg Subtype.val ((by simpa using torusMap_spot (faceNext solidEdge d) 0 :))
  · simp only [h0]
    exact arc_mem d ht
  · have hr : 8 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨8 * t, hr, ?_⟩
    simp only [(hc d.1).2 _ (hball hr _), h0]
    refine congrArg Subtype.val (Eq.trans (congrArg torusMap ?_) (torusMap_spot d _))
    rw [← ray_eq, show ((8 * t : ℝ) : ℂ) * Complex.I ^ d.2.val =
      (8 * t) • Complex.I ^ d.2.val by simp [Complex.real_smul], map_smul]
    module
  · have hr : 8 * (1 - t) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨8 * (1 - t), hr, ?_⟩
    simp only [(hc (solidEdge d).1).2 _ (hball hr _)]
    refine congrArg Subtype.val (Eq.trans (congrArg torusMap ?_)
      (torusMap_spot (faceNext solidEdge d) _))
    rw [show ((8 * (1 - t) : ℝ) : ℂ) * Complex.I ^ (solidEdge d).2.val =
      (8 * (1 - t)) • Complex.I ^ (solidEdge d).2.val by simp [Complex.real_smul], map_smul,
      ray_eq, strip, zero_div, zero_smul, zero_smul, add_zero, add_zero]
    nth_rw 1 [hn2]
    module
  · have := hcorner d hs
    simpa [strip] using this
  · have := hcorner (faceNext solidEdge d) hs
    simpa [strip] using this
  · have hf := face_subset _ ⟨_, strip_mem_piece d ht hs, rfl⟩
    exact ⟨hS.1 ⟨hf.1, strip_notMem_holes d ht hs⟩, hf.2⟩

/-- A face that lies in the part `S` of the surface is a region there, and contains the corners
that are assigned to it. -/
theorem solid_corners (hS : S ⊆ surface) (hc : AreCharts c) {i : Fin 3} {w : Space}
    (hw : w ∈ face i) (hi : face i ⊆ S) : region S (solidA ∪ solidB) w = face i ∧
      ∀ d : Fin 3 × ZMod 4,
        cornerSet (c d.1) d.2 ⊆ region S (solidA ∪ solidB) w ↔ pieceOf d = i := by
  have h : region S (solidA ∪ solidB) w = face i := by
    refine Subset.antisymm ?_ (((convex_piece i).isPreconnected.image _
      continuous_torusMap.continuousOn).subset_connectedComponentIn hw fun x hx =>
        ⟨hi hx, (face_subset i hx).2⟩)
    rw [← region_eq_face hw]
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left hS)
  refine ⟨h, fun d => ?_⟩
  rw [h]
  refine ⟨fun hd => ?_, fun hd => hd ▸ cornerSet_subset_face hc d⟩
  have hne : (cornerSet (c d.1) d.2).Nonempty := ⟨_, _, diag_mem_sector d.2 one_pos le_rfl, rfl⟩
  obtain ⟨q, hq⟩ := hne
  exact eq_of_mem_face (cornerSet_subset_face hc d hq) (hd hq)

end

end BorderedFloer.BorderedDiagramTest
