/-
The columns of the flow over the boundary of a manifold with a height with one maximum.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopFlow
import Canon.Lemmas.Sutured.DiagramOfField.Reach

/-!
# Columns over the boundary

The orbit through a point of the collar is a column over a point of the start: it has one point
of each height up to the lower critical value, and up to the upper one unless the point is a
foot, one whose orbit runs into a saddle of index one.  Together the columns are smooth and
regular, and injective.

## Main definitions

* `BorderedFloer.IsMiddleFlow`: a flow of a height with one maximum centred at a middle level.
* `BorderedFloer.collarBase`, `BorderedFloer.column`: the columns.
* `BorderedFloer.columnFeet`, `BorderedFloer.columnDomain`: where they are defined.

## Main results

* `BorderedFloer.IsTopHeight.exists_isMiddleFlow`
* `BorderedFloer.IsMiddleFlow.exists_saddles`, `exists_saddles_upper`: the saddle charts.
* `BorderedFloer.IsMiddleFlow.contMDiffAt_column`, `bijective_mfderiv_column`,
  `exists_hasMFDerivAt_column`, `injOn_column`, `continuousWithinAt_column`, `finite_columnFeet`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BorderedFloer

open Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}

/-- The flow `Θ` of a height with one maximum, for the height measured from the middle level
`c`. -/
structure IsMiddleFlow (W : BordismB M N) (f : W.carrier → ℝ)
    (v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (δ low high : ℝ) (top : W.carrier) (c : ℝ)
    (v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → W.carrier → W.carrier) : Prop where
  /-- The height. -/
  height : IsTopHeight W f v δ low high top
  /-- The middle level separates the two critical values. -/
  mem : c ∈ Ioo low high
  /-- The flow. -/
  flow : Sutured.IsHeightFlow v' (fun q => f q - c) Θ
  /-- Away from the boundary it follows the field. -/
  eq_field : ∀ q, δ / 4 ≤ f q → v' q = v q
  /-- It is the field slowed down by the height. -/
  exists_slowing : ∃ κ : ℝ → ℝ, ∀ q, v' q = κ (f q) • v q
  /-- The zeros. -/
  eq_zero_iff : ∀ q, v' q = 0 ↔ f q = 0 ∨ Canon.IsCriticalPoint (𝓡∂ 3) f q

/-- Every height with one maximum has such a flow. -/
theorem IsTopHeight.exists_isMiddleFlow [IsEmpty N.carrier]
    (h : IsTopHeight W f v δ low high top) (hc : c ∈ Ioo low high) :
    ∃ v' Θ, IsMiddleFlow W f v δ low high top c v' Θ := by
  obtain ⟨v', Θ, h1, h2, h3, h4⟩ := h.exists_heightFlow (c := c)
    ⟨by linarith [h.pos, h.lt_low, hc.1], by linarith [h.high_lt, h.top_lt_one, hc.2]⟩
  exact ⟨v', Θ, h, hc, h1, h2, h3, h4⟩

/-- The point of the collar at half the width over a point of the start. -/
def collarBase (W : BordismB M N) (δ : ℝ) (x : M.carrier) : W.carrier :=
  W.inCollar (Manifold.halfLineMk (δ / 2), x)

/-- The point of height `a` on the column over `x`. -/
def column (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ) (Θ : ℝ → W.carrier → W.carrier)
    (a : ℝ) (x : M.carrier) : W.carrier :=
  if a < δ then W.inCollar (Manifold.halfLineMk a, x)
  else Sutured.levelPoint (fun q => f q - c) Θ (a - c) (collarBase W δ x)

/-- The points of the start whose orbits run into saddles of the lower value. -/
def columnFeet (W : BordismB M N) (f : W.carrier → ℝ) (δ low : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) : Set M.carrier :=
  {x | ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = low ∧
    Tendsto (fun t => Θ t (collarBase W δ x)) atTop (𝓝 p)}

/-- The heights and points at which the columns are defined. -/
def columnDomain (W : BordismB M N) (f : W.carrier → ℝ) (δ low high : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) : Set (ℝ × M.carrier) :=
  {a | a.1 ∈ Ico 0 low ∨ a.1 ∈ Ico 0 high ∧ a.2 ∉ columnFeet W f δ low Θ}

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)

include F

omit [IsEmpty N.carrier] in
/-- The middle level is above the width. -/
theorem lt_middle : δ < c := F.height.lt_low.trans F.mem.1

omit [IsEmpty N.carrier] in
/-- A zero off the boundary is critical, with one of the three values. -/
theorem critical_of_zero {q : W.carrier} (hq : 0 < f q) (hv : v' q = 0) :
    Canon.IsCriticalPoint (𝓡∂ 3) f q ∧
      (q = top ∨ f q = low ∨ f q = high ∧ q ≠ top) := by
  have hc := ((F.eq_zero_iff q).1 hv).resolve_left hq.ne'
  obtain ⟨-, -, i, hi, -⟩ := F.height.critical q hc
  exact ⟨hc, hi.imp And.right fun h => h.imp And.right And.right⟩

omit [IsEmpty N.carrier] in
/-- Below the upper value the zeros off the boundary have the lower value. -/
theorem eq_low_of_zero {q : W.carrier} (hq : f q ∈ Ioo 0 high) (hv : v' q = 0) :
    Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = low := by
  obtain ⟨hc, rfl | h | ⟨h, -⟩⟩ := F.critical_of_zero hq.1 hv
  · exact absurd F.height.high_lt (not_lt.2 hq.2.le)
  · exact ⟨hc, h⟩
  · exact absurd h hq.2.ne

omit [IsEmpty N.carrier] in
/-- At a critical point of index `i` the chart reads the field as the linear one. -/
theorem exists_reading {q : W.carrier} (hc : Canon.IsCriticalPoint (𝓡∂ 3) f q) :
    ∃ i, ((i = 3 ∧ q = top) ∨ (i = 1 ∧ f q = low) ∨ (i = 2 ∧ f q = high ∧ q ≠ top)) ∧
      ∃ φ : OpenPartialHomeomorph W.carrier E3, q ∈ φ.source ∧ φ q = 0 ∧
        φ.source ⊆ (𝓡∂ 3).interior W.carrier ∧
        ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ φ φ.source ∧
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.source, f y = f q + ∑ l, morseSign i l * φ y l ^ 2 ∧
          (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) φ y (v' y)) =
            WithLp.toLp 2 fun l => morseSign i l * φ y l := by
  obtain ⟨hint, hq, i, hi, φ, h1, h2, h3, h4, h5⟩ := F.height.critical q hc
  set U := (𝓡∂ 3).interior W.carrier ∩ {y | δ / 4 < f y}
  have hU : IsOpen U := (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).inter
    (isOpen_lt continuous_const F.height.contMDiff.continuous)
  refine ⟨i, hi, φ.restrOpen U hU,
    ⟨h1, hint, show δ / 4 < f q by linarith [F.height.pos]⟩, h2,
    fun y hy => hy.2.1, h3.mono fun y hy => hy.1, h4.mono fun y hy => hy.1, fun y hy => ?_⟩
  obtain ⟨e1, e2⟩ := h5 y hy.1
  refine ⟨e1, ?_⟩
  rw [F.eq_field y (le_of_lt hy.2.2)]
  exact PiLp.ext fun l => e2 l

omit [IsEmpty N.carrier] in
/-- The zeros above any positive height are finitely many. -/
theorem finite_zeros {a : ℝ} (ha : 0 < a) : {q | v' q = 0 ∧ a ≤ f q}.Finite := by
  set Z := {q | v' q = 0 ∧ a ≤ f q}
  have hclosed : IsClosed Z := by
    refine isClosed_iff_frequently.2 fun q hq => ?_
    have hfq : a ≤ f q := not_lt.1 fun hlt => hq
      ((F.height.contMDiff.continuous.continuousAt.eventually (eventually_lt_nhds hlt)).mono
        fun y hy hy' => hy.not_ge hy'.2)
    refine ⟨by_contra fun hv => hq ?_, hfq⟩
    exact (F.flow.eventually_field_ne_zero hv).mono fun y hy hy' => hy hy'.1
  refine IsCompact.finite hclosed.isCompact
    (isDiscrete_iff_forall_mem_exists_isOpen.2 fun q hq => ?_)
  obtain ⟨i, -, φ, h1, h2, -, -, -, h5⟩ :=
    F.exists_reading (F.critical_of_zero (ha.trans_le hq.2) hq.1).1
  refine ⟨φ.source, φ.open_source, Set.ext fun y => ⟨fun ⟨hys, hy⟩ => ?_, ?_⟩⟩
  swap
  · rintro rfl; exact ⟨h1, hq⟩
  have h6 := (h5 y hys).2
  rw [hy.1] at h6
  have h7 : φ y = 0 := PiLp.ext fun l => by
    have h8 := congrArg (fun z : E3 => z l)
      ((mfderiv (𝓡∂ 3) (𝓡 3) φ y).map_zero.symm.trans h6)
    have h9 : morseSign i l * φ y l = 0 := h8.symm
    rcases mul_eq_zero.1 h9 with h | h
    · unfold morseSign at h; split_ifs at h <;> norm_num at h
    · simpa using h
  exact φ.injOn hys h1 (h7.trans h2.symm)

omit [IsEmpty N.carrier] in
/-- The saddles of the lower value, with their charts. -/
theorem exists_saddles : ∃ (n : ℕ) (p : Fin n → W.carrier)
    (Φ : Fin n → OpenPartialHomeomorph W.carrier E3), Injective p ∧
    (∀ j, Sutured.IsSaddleChart v' (p j) 0 (Φ j)) ∧
    range p = {q | Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = low} := by
  set Z := {q | Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = low}
  have hpos : 0 < low := F.height.pos.trans F.height.lt_low
  have hfin : Z.Finite := (F.finite_zeros hpos).subset
    fun q hq => ⟨(F.eq_zero_iff q).2 (.inr hq.1), hq.2.ge⟩
  have := hfin.fintype
  set e := (Fintype.equivFin Z).symm
  have hi : ∀ j, ∃ φ, Sutured.IsSaddleChart v' ((e j : Z) : W.carrier) 0 φ := fun j => by
    obtain ⟨hq, hlow⟩ := (e j).2
    obtain ⟨i, hi, φ, h1, h2, h3, h4, h5, h6⟩ := F.exists_reading hq
    obtain rfl : i = 1 := by
      rcases hi with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
      · have := congrArg f h
        rw [hlow] at this
        linarith [F.height.low_lt, F.height.high_lt]
      · exact h
      · linarith [F.height.low_lt]
    refine ⟨φ, h1, h2, h3, h4, h5, fun y hy => (h6 y hy).2.trans (PiLp.ext fun l => ?_)⟩
    fin_cases l <;> simp [Sutured.saddleSign, morseSign]
  choose φ hφ using hi
  refine ⟨_, fun j => (e j : W.carrier), φ, Subtype.val_injective.comp e.injective, hφ, ?_⟩
  exact (e.surjective.range_comp Subtype.val).trans Subtype.range_val

omit [IsEmpty N.carrier] in
/-- The saddles of the upper value, with their charts for the opposite field. -/
theorem exists_saddles_upper : ∃ (n : ℕ) (p : Fin n → W.carrier)
    (Φ : Fin n → OpenPartialHomeomorph W.carrier E3), Injective p ∧
    (∀ j, Sutured.IsSaddleChart (fun q => -v' q) (p j) 2 (Φ j)) ∧
    range p = {q | Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = high} := by
  set Z := {q | Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = high}
  have hpos : 0 < high := (F.height.pos.trans F.height.lt_low).trans F.height.low_lt
  have hfin : Z.Finite := (F.finite_zeros hpos).subset
    fun q hq => ⟨(F.eq_zero_iff q).2 (.inr hq.1), hq.2.ge⟩
  have := hfin.fintype
  set e := (Fintype.equivFin Z).symm
  have hi : ∀ j, ∃ φ, Sutured.IsSaddleChart (fun q => -v' q) ((e j : Z) : W.carrier) 2 φ :=
    fun j => by
    obtain ⟨hq, hhigh⟩ := (e j).2
    obtain ⟨i, hi, φ, h1, h2, h3, h4, h5, h6⟩ := F.exists_reading hq
    obtain rfl : i = 2 := by
      rcases hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -, -⟩
      · have := congrArg f h
        rw [hhigh] at this
        linarith [F.height.high_lt]
      · linarith [F.height.low_lt]
      · exact h
    refine ⟨φ, h1, h2, h3, h4, h5, fun y hy => ?_⟩
    show mfderiv (𝓡∂ 3) (𝓡 3) φ y (-v' y) = _
    rw [map_neg]
    refine (congrArg (fun z : E3 => -z) (h6 y hy).2).trans (PiLp.ext fun l => ?_)
    fin_cases l <;> simp [Sutured.saddleSign, morseSign]
  choose φ hφ using hi
  refine ⟨_, fun j => (e j : W.carrier), φ, Subtype.val_injective.comp e.injective, hφ, ?_⟩
  exact (e.surjective.range_comp Subtype.val).trans Subtype.range_val

omit [IsEmpty N.carrier] in
/-- The bases are at half the width. -/
theorem f_collarBase (x : M.carrier) : f (collarBase W δ x) = δ / 2 := by
  have h : (Manifold.halfLineMk (δ / 2)).1 0 = δ / 2 :=
    Manifold.halfLineCoord_mk_of_nonneg (by linarith [F.height.pos])
  rw [collarBase, F.height.inCollar _ (by rw [h]; linarith [F.height.pos]), h]

omit [IsEmpty N.carrier] in
/-- The bases are not zeros. -/
theorem field_collarBase (x : M.carrier) : v' (collarBase W δ x) ≠ 0 := fun hv => by
  have hf := F.f_collarBase x
  obtain ⟨-, h⟩ := F.eq_low_of_zero
    ⟨by linarith [F.height.pos], by linarith [F.height.lt_low, F.height.low_lt, F.height.pos]⟩ hv
  linarith [F.height.lt_low, F.height.pos]

omit [IsEmpty N.carrier] in
/-- Every point at half the width is a base. -/
theorem exists_collarBase_eq {q : W.carrier} (hq : f q = δ / 2) : ∃ x, collarBase W δ x = q := by
  obtain ⟨r, hr, rfl⟩ := F.height.exists_inCollar (show f q < δ by linarith [F.height.pos])
  refine ⟨r.2, congrArg (fun u => W.inCollar (u, r.2)) ?_⟩
  rw [← hq, ← hr]
  exact Manifold.halfLineMk_coord r.1

omit [IsEmpty N.carrier] F in
/-- Different points have different bases. -/
theorem injective_collarBase : Injective (collarBase W δ) := fun _ _ h =>
  (Prod.ext_iff.1 (W.injective_inCollar h)).2

omit [IsEmpty N.carrier] F in
/-- The bases depend smoothly on the point. -/
theorem contMDiff_collarBase : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (collarBase W δ) :=
  W.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsEmpty N.carrier] in
/-- The points of the columns: every height of the domain is reached on the orbit of the base. -/
theorem exists_time_column {a : ℝ × M.carrier} (ha : a ∈ columnDomain W f δ low high Θ)
    (ha0 : 0 < a.1) : ∃ t, f (Θ t (collarBase W δ a.2)) - c = a.1 - c := by
  have hb := F.f_collarBase a.2
  have hd := F.height.pos
  have hll := F.height.lt_low
  have hlh := F.height.low_lt
  have hah : a.1 < high := by rcases ha with ⟨-, h⟩ | ⟨⟨-, h⟩, -⟩ <;> linarith
  have hzero : ∀ q, f q - c ∈ Icc (min a.1 (δ / 2) - c) (max a.1 (δ / 2) - c) → v' q = 0 →
      f q = low := fun q hq hv => (F.eq_low_of_zero
    ⟨by linarith [hq.1, lt_min ha0 (half_pos hd)],
      by linarith [hq.2, max_lt hah (show δ / 2 < high by linarith)]⟩ hv).2
  rcases lt_or_ge a.1 low with hlt | hge
  · exact F.flow.exists_time_of_slab (lo := min a.1 (δ / 2) - c) (hi := max a.1 (δ / 2) - c)
      (fun q hq hv => by
        linarith [hzero q hq hv, hq.2, max_lt hlt (show δ / 2 < low by linarith)])
      ⟨by linarith [min_le_right a.1 (δ / 2)], by linarith [le_max_right a.1 (δ / 2)]⟩
      ⟨by linarith [min_le_left a.1 (δ / 2)], by linarith [le_max_left a.1 (δ / 2)]⟩
  have hnf : a.2 ∉ columnFeet W f δ low Θ := (ha.resolve_left fun h => h.2.not_ge hge).2
  have hb' : δ / 2 ≤ a.1 := by linarith
  have hmem : ∀ q, -(f q - c) ∈ Icc (-(a.1 - c)) (-(f (collarBase W δ a.2) - c)) →
      -v' q = 0 → Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = low := fun q hq hv =>
    F.eq_low_of_zero ⟨by linarith [hq.2], by linarith [hq.1]⟩ (neg_eq_zero.1 hv)
  rcases F.flow.neg.exists_time_or_tendsto_atBot (q := collarBase W δ a.2) (c := -(a.1 - c))
    (neg_ne_zero.2 (F.field_collarBase a.2)) (by linarith)
    ((F.finite_zeros (half_pos hd)).subset fun q hq =>
      ⟨neg_eq_zero.1 hq.1, by linarith [hq.2.2]⟩) with ⟨t, ht⟩ | ⟨q, hq, hgq, hlim⟩
  · exact ⟨-t, neg_injective ht⟩
  · obtain ⟨hc, hl⟩ := hmem q hgq hq
    refine absurd ⟨q, hc, hl, ?_⟩ hnf
    simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot

/-- A column is the orbit of its base. -/
theorem column_eq {a : ℝ × M.carrier} (ha : a ∈ columnDomain W f δ low high Θ) (ha0 : 0 < a.1) :
    column W f δ c Θ a.1 a.2 =
      Sutured.levelPoint (fun q => f q - c) Θ (a.1 - c) (collarBase W δ a.2) := by
  obtain ⟨t, ht⟩ := F.exists_time_column ha ha0
  rw [column]
  split_ifs with hlt
  · obtain ⟨κ, hκ⟩ := F.exists_slowing
    have hft : f (Θ t (collarBase W δ a.2)) = a.1 := by linarith
    rw [Sutured.levelPoint, F.flow.levelTime_eq (F.field_collarBase a.2) ht]
    have h2 : (Manifold.halfLineMk (δ / 2)).1 0 = δ / 2 :=
      Manifold.halfLineCoord_mk_of_nonneg (by linarith [F.height.pos])
    have h := F.height.flow_inCollar F.flow hκ
      (p := (Manifold.halfLineMk (δ / 2), a.2)) (t := t) (by rw [h2]; linarith [F.height.pos])
      (by rw [h2]; linarith [F.height.pos]) (hft.trans_lt hlt)
    rw [collarBase] at hft ⊢
    rw [h, hft]
  · rfl

/-- The height of a column. -/
theorem f_column {a : ℝ × M.carrier} (ha : a ∈ columnDomain W f δ low high Θ) :
    f (column W f δ c Θ a.1 a.2) = a.1 := by
  have hd := F.height.pos
  have h0 : 0 ≤ a.1 := by rcases ha with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> linarith
  rcases h0.eq_or_lt with h | h
  · have e : (Manifold.halfLineMk a.1).1 0 = a.1 := Manifold.halfLineCoord_mk_of_nonneg h0
    rw [column, if_pos (by linarith), F.height.inCollar _ (by rw [e]; linarith), e]
  · rw [F.column_eq ha h]
    have h1 : f (Sutured.levelPoint (fun q => f q - c) Θ (a.1 - c) (collarBase W δ a.2)) - c =
        a.1 - c :=
      Sutured.IsHeightFlow.height_levelPoint (g := (fun q => f q - c)) (F.exists_time_column ha h)
    linarith

/-- A column descends to its base. -/
theorem levelPoint_column {a : ℝ × M.carrier} (ha : a ∈ columnDomain W f δ low high Θ)
    (ha0 : 0 < a.1) :
    Sutured.levelPoint (fun q => f q - c) Θ (δ / 2 - c) (column W f δ c Θ a.1 a.2) =
        collarBase W δ a.2 := by
  have hv := F.field_collarBase a.2
  have hb : f (collarBase W δ a.2) - c = δ / 2 - c := by rw [F.f_collarBase]
  rw [F.column_eq ha ha0, F.flow.levelPoint_levelPoint hv ⟨0, by rw [F.flow.map_zero]; exact hb⟩,
    F.flow.levelPoint_self hv hb]

/-- The columns are injective. -/
theorem injOn_column :
    InjOn (fun a => column W f δ c Θ a.1 a.2) (columnDomain W f δ low high Θ) := by
  intro a ha b hb e
  simp only at e
  have h1 : a.1 = b.1 := by rw [← F.f_column ha, e, F.f_column hb]
  refine Prod.ext h1 ?_
  have h0 : 0 ≤ a.1 := by rcases ha with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> linarith
  rcases h0.eq_or_lt with h | h
  · rw [column, column, if_pos (by linarith [F.height.pos]),
      if_pos (by linarith [F.height.pos])] at e
    exact (Prod.ext_iff.1 (W.injective_inCollar e)).2
  · refine injective_collarBase (W := W) (δ := δ) ?_
    rw [← F.levelPoint_column ha h, e, F.levelPoint_column hb (h1 ▸ h)]

omit [IsEmpty N.carrier] in
/-- The feet are finitely many. -/
theorem finite_columnFeet : (columnFeet W f δ low Θ).Finite := by
  obtain ⟨n, p, Φ, -, hΦ, hp⟩ := F.exists_saddles
  refine Set.Finite.of_finite_image (f := collarBase W δ) ?_ injective_collarBase.injOn
  refine (Set.finite_iUnion fun j => ((hΦ j).finite_descending_level F.flow
    ((F.eq_zero_iff _).2 (.inr (hp.subset (mem_range_self j)).1)) (δ / 2 - c)).1).subset ?_
  rintro _ ⟨x, ⟨q, hq, hl, hlim⟩, rfl⟩
  obtain ⟨j, rfl⟩ : q ∈ range p := hp ▸ ⟨hq, hl⟩
  exact mem_iUnion.2 ⟨j, F.field_collarBase x, by rw [F.f_collarBase], hlim⟩

omit [IsEmpty N.carrier] in
/-- Off height zero the domain is open. -/
theorem domain_mem_nhds {a : ℝ × M.carrier} (ha : a ∈ columnDomain W f δ low high Θ)
    (ha0 : 0 < a.1) : {b | b ∈ columnDomain W f δ low high Θ ∧ 0 < b.1} ∈ 𝓝 a := by
  have hfeet : IsOpen (columnFeet W f δ low Θ)ᶜ := F.finite_columnFeet.isClosed.isOpen_compl
  rcases ha with h | ⟨h, hn⟩
  · filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show a.1 ∈ Ioo 0 low from ⟨ha0, h.2⟩)] with b hb
    exact ⟨.inl ⟨hb.1.le, hb.2⟩, hb.1⟩
  · filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show a.1 ∈ Ioo 0 high from ⟨ha0, h.2⟩), (hfeet.preimage continuous_snd).mem_nhds hn]
      with b hb hb'
    exact ⟨.inr ⟨⟨hb.1.le, hb.2⟩, hb'⟩, hb.1⟩

/-- Off height zero the columns are smooth. -/
theorem contMDiffAt_column {a : ℝ × M.carrier} (ha : a ∈ columnDomain W f δ low high Θ)
    (ha0 : 0 < a.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞
      (fun b => column W f δ c Θ b.1 b.2) a := by
  have hint : collarBase W δ a.2 ∈ (𝓡∂ 3).interior W.carrier :=
    (F.height.isInteriorPoint_iff _).2 (by rw [F.f_collarBase]; linarith [F.height.pos])
  have hlp := F.flow.contMDiffAt_levelPoint (c := a.1 - c) hint (F.field_collarBase a.2)
    (F.exists_time_column ha ha0)
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ∞
      (fun b : ℝ × M.carrier => (b.1 - c, collarBase W δ b.2)) a :=
    ((contMDiffAt_fst.sub contMDiffAt_const)).prodMk
      ((contMDiff_collarBase a.2).comp a contMDiffAt_snd)
  refine (ContMDiffAt.comp
    (g := fun y : ℝ × W.carrier => Sutured.levelPoint (fun q => f q - c) Θ y.1 y.2) a hlp
    hmap).congr_of_eventuallyEq ?_
  filter_upwards [F.domain_mem_nhds ha ha0] with b hb using F.column_eq hb.1 hb.2

/-- Off height zero the columns are regular. -/
theorem bijective_mfderiv_column {a : ℝ × M.carrier} (ha : a ∈ columnDomain W f δ low high Θ)
    (ha0 : 0 < a.1) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3)
      (fun b => column W f δ c Θ b.1 b.2) a) := by
  set P : ℝ × M.carrier → W.carrier := fun b => column W f δ c Θ b.1 b.2
  set r₀ : EuclideanHalfSpace 1 × M.carrier := (Manifold.halfLineMk (δ / 2), a.2)
  have hl := W.isLocalDiffeomorph_inCollar r₀
  have hd := F.height.pos
  have hP := F.contMDiffAt_column ha ha0
  have hlp : Sutured.levelPoint (fun q => f q - c) Θ (δ / 2 - c) (P a) = W.inCollar r₀ :=
    F.levelPoint_column ha ha0
  have hv : v' (P a) ≠ 0 := by
    show v' (column W f δ c Θ a.1 a.2) ≠ 0
    rw [F.column_eq ha ha0]
    exact F.flow.field_flow_ne_zero (F.field_collarBase a.2) _
  have hint : P a ∈ (𝓡∂ 3).interior W.carrier :=
    (F.height.isInteriorPoint_iff _).2 (by rw [F.f_column ha]; exact ha0)
  have hex : ∃ t, f (Θ t (P a)) - c = δ / 2 - c := by
    obtain ⟨t, ht⟩ : ∃ t, Θ t (P a) = collarBase W δ a.2 := ⟨_, hlp⟩
    exact ⟨t, by rw [ht, F.f_collarBase]⟩
  set R : W.carrier → ℝ × M.carrier := fun q =>
    (f q, (hl.localInverse (Sutured.levelPoint (fun q => f q - c) Θ (δ / 2 - c) q)).2)
  have hR : ContMDiffAt (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ R (P a) := by
    refine F.height.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp
      (g := fun r : EuclideanHalfSpace 1 × M.carrier => r.2) (P a)
      (contMDiffAt_snd (I := 𝓡∂ 1) (J := 𝓡 2)) ?_)
    exact ContMDiffAt.comp (g := hl.localInverse) (P a) (hlp.symm ▸ hl.localInverse_contMDiffAt)
      (F.flow.contMDiffAt_flow_levelTime hint hv hex)
  have hleft : (R ∘ P) =ᶠ[𝓝 a] id := by
    have hev : ∀ᶠ b in 𝓝 a, (Manifold.halfLineMk (δ / 2), b.2) ∈ hl.localInverse.target :=
      (continuous_const.prodMk continuous_snd).continuousAt.preimage_mem_nhds
        (hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target)
    filter_upwards [F.domain_mem_nhds ha ha0, hev] with b hb hb'
    refine Prod.ext (F.f_column hb.1) ?_
    show (hl.localInverse (Sutured.levelPoint (fun q => f q - c) Θ (δ / 2 - c) (P b))).2 = b.2
    rw [F.levelPoint_column hb.1 hb.2, collarBase, hl.localInverse_left_inv hb']
  have hcomp : (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) R (P a)).comp
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) P a) = ContinuousLinearMap.id ℝ _ := by
    rw [← mfderiv_comp a (hR.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp)),
      hleft.mfderiv_eq, mfderiv_id]
  set L : ℝ × E2 →ₗ[ℝ] E3 :=
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) P a).toLinearMap
  have hinj : Injective L := fun x y e => by
    have h := congrArg (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) R (P a)) e
    exact ((DFunLike.congr_fun hcomp x).symm.trans h).trans (DFunLike.congr_fun hcomp y)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := ℝ × E2)
    (V₂ := E3) (f := L) (by simp)).1 hinj⟩

/-- Off height zero a column runs along the field. -/
theorem exists_hasMFDerivAt_column {a : ℝ × M.carrier} (ha : a ∈ columnDomain W f δ low high Θ)
    (ha0 : 0 < a.1) : ∃ s : ℝ, 0 < s ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u => column W f δ c Θ u a.2) a.1
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (s • v (column W f δ c Θ a.1 a.2))) := by
  have hd := F.height.pos
  rcases lt_or_ge a.1 δ with hlt | hge
  · refine ⟨1, one_pos, ?_⟩
    have e : (Manifold.halfLineMk a.1).1 0 = a.1 := Manifold.halfLineCoord_mk_of_nonneg ha0.le
    have h1 := ((W.isLocalDiffeomorph_inCollar (Manifold.halfLineMk a.1, a.2)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp a.1
        ((Manifold.hasMFDerivAt_halfLineMk ha0).prodMk (hasMFDerivAt_const a.2 a.1))
    refine (h1.congr_of_eventuallyEq ?_).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    · filter_upwards [eventually_lt_nhds hlt] with u hu
      simp only [column, if_pos hu, comp_apply]
    · show mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar (Manifold.halfLineMk a.1, a.2)
        ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm (1 : ℝ), 0) =
          (1 : ℝ) • ((1 : ℝ) • v (column W f δ c Θ a.1 a.2))
      rw [one_smul, one_smul, column, if_pos hlt, F.height.field_inCollar _ (by rw [e]; exact hlt),
        Manifold.equivOfUnique_symm_eq_single]
  · have hint : collarBase W δ a.2 ∈ (𝓡∂ 3).interior W.carrier :=
      (F.height.isInteriorPoint_iff _).2 (by rw [F.f_collarBase]; linarith)
    set q := column W f δ c Θ a.1 a.2 with hqdef
    have hq : Sutured.levelPoint (fun q => f q - c) Θ (a.1 - c) (collarBase W δ a.2) = q :=
      (F.column_eq ha ha0).symm
    have hsec : Tendsto (fun u : ℝ => ((u, a.2) : ℝ × M.carrier)) (𝓝 a.1) (𝓝 a) :=
      (continuous_id.prodMk continuous_const).tendsto _
    have hev : ∀ᶠ u in 𝓝 a.1, (u, a.2) ∈ columnDomain W f δ low high Θ ∧ 0 < u :=
      hsec.eventually (F.domain_mem_nhds ha ha0)
    have hshift : Tendsto (fun b : ℝ => b + c) (𝓝 (a.1 - c)) (𝓝 a.1) :=
      (continuous_id.add continuous_const).tendsto' _ _ (sub_add_cancel _ _)
    have hex : ∀ᶠ b in 𝓝 (a.1 - c), ∃ t, f (Θ t (collarBase W δ a.2)) - c = b := by
      filter_upwards [hshift.eventually hev] with b hb
      simpa using F.exists_time_column hb.1 hb.2
    have h1 := F.flow.hasMFDerivAt_levelPoint hint (F.field_collarBase a.2) hex
    set s : ℝ := (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => f q - c) q (v' q))⁻¹
    have hv' : v' q = v q := F.eq_field q (by rw [hqdef, F.f_column ha]; linarith)
    have hvq : v' q ≠ 0 := hq ▸ F.flow.field_flow_ne_zero (F.field_collarBase a.2) _
    refine ⟨s, inv_pos.2 (F.flow.mfderiv_pos q hvq), ?_⟩
    rw [hq] at h1
    have h2 := h1.comp a.1 (((hasDerivAt_id a.1).sub_const c).hasFDerivAt.hasMFDerivAt)
    refine (h2.congr_of_eventuallyEq ?_).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    · filter_upwards [hev] with u hu
      exact F.column_eq hu.1 hu.2
    · show ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) 1) • (s • v' q) = (1 : ℝ) • (s • v q)
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul, hv', one_smul]

omit [IsEmpty N.carrier] in
/-- The columns are continuous at height zero. -/
theorem continuousWithinAt_column (x : M.carrier) :
    ContinuousWithinAt (fun b : ℝ × M.carrier => column W f δ c Θ b.1 b.2) (Ici 0 ×ˢ univ)
      (0, x) := by
  refine (((W.continuous_inCollar.comp ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk
    continuous_snd)).continuousAt (x := (0, x))).congr ?_).continuousWithinAt
  filter_upwards [(continuous_fst.tendsto ((0 : ℝ), x)).eventually
    (eventually_lt_nhds F.height.pos)] with b hb
  simp [column, hb]

end IsMiddleFlow

end BorderedFloer
