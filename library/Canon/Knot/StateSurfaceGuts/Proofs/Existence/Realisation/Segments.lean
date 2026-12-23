/-
The segments in the faces between paired ends.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.FaceHulls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Pairing

/-!
# Segments between paired ends

In the chart of a face the paired ends of the chords of the gaps are joined by straight segments,
one for each width.  Segments of one region are disjoint because adjacent ends have the other
intervals on one side, segments of two regions because their cells do not interleave.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.IsGapPairing`: the gaps across and the turns of a pairing.
* `SkeinStructure.Guts.DiscSystem.endFace`, `SkeinStructure.Guts.DiscSystem.rimEnd`: the face at
  an end and the end on the circle.
* `SkeinStructure.Guts.DiscSystem.faceSegment`: the segments.

## Main results

* `SkeinStructure.Guts.DiscSystem.eq_of_faceSegment_eq`: segments are disjoint.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {φ : Set X → ℂ → X} {mate : D.gaps → D.gaps} {rev : D.gaps → Bool}
variable {Φ Φ' : Set (Set X)} {F : Set X} {q q' : D.gaps} {e e' : Bool} {t t' : ℝ}

variable (D) in
/-- The gaps paired across the walls with the turns of their ends. -/
def IsGapPairing (mate : D.gaps → D.gaps) (rev : D.gaps → Bool) : Prop :=
  ∀ q, mate (mate q) = q ∧ (mate q).1.1 ≠ q.1.1 ∧ rev (mate q) = rev q ∧
    D.gapRegion (mate q) = D.gapRegion q ∧
    ∀ (e : Bool) (φ : ℂ → X) (F : Set X), D.IsFaceChart φ F → F ∈ D.gapRegion q →
      D.gapSide q 1 (endPoint e) ∈ F →
      ∃ a b : Circle, φ a = D.gapSide q 1 (endPoint e) ∧
        φ b = D.gapSide (mate q) 1 (turn (rev q) (endPoint e)) ∧
        D.Adjacent φ (D.gapRegion q) 1 a b

variable (D) in
/-- One chart for every face of a region. -/
def AreFaceCharts (φ : Set X → ℂ → X) : Prop :=
  ∀ Φ ∈ D.regions, ∀ F ∈ Φ, D.IsFaceChart (φ F) F

variable (D) in
/-- The face at an end of the chord of a gap. -/
def endFace (q : D.gaps) (e : Bool) : Set X :=
  D.face (D.gapSide q 1 (endPoint e))

variable (D) in
/-- An end of the chord of a gap on the circle, in the chart of its face. -/
def rimEnd (φ : Set X → ℂ → X) (q : D.gaps) (e : Bool) (t : ℝ) : Circle :=
  Function.invFun (fun u : Circle => φ (D.endFace q e) u)
    (D.gapSide q (projIcc (-1 : ℝ) 1 (by norm_num) t) (endPoint e))

variable (D) in
/-- The segments between paired ends, in the charts of the faces. -/
def faceSegment (φ : Set X → ℂ → X) (mate : D.gaps → D.gaps) (rev : D.gaps → Bool) (q : D.gaps)
    (e : Bool) (p : ℝ × I) : X :=
  φ (D.endFace q e) (AffineMap.lineMap (D.rimEnd φ q e p.1 : ℂ)
    (D.rimEnd φ (mate q) (rev q ^^ e) p.1 : ℂ) (p.2 : ℝ))

/-- The end of the chord of a gap as an end of an interval, at every width. -/
theorem exists_gapEndEdge (hD : D.IsPrime) (q : D.gaps) (e : Bool) :
    ∃ x ∈ q.1.2.1, ∃ r : ℝ, (r = 1 ∨ r = -1) ∧
      D.edgeFace x.1 q.1.1.2 x.2 = D.endFace q e ∧
      ∀ t, D.gapSide q t (endPoint e) = D.side x.1 q.1.1.2 (D.cellPoint q.1.2.1 x t r) := by
  obtain ⟨x, hx, rfl, hxF⟩ := exists_edge_gapSide hD q e
  refine ⟨_, hx, bif e then -1 else 1, by cases e <;> simp, hxF, fun t => ?_⟩
  cases e
  · simp [gapSide, endPoint, gapPoint_zero, q.2.1.2 _ q.2.2.1]
  · simp [gapSide, endPoint, gapPoint_one hD,
      q.2.1.2 _ (cellNext_spec hD q.2.1.1 q.1.2.2).1]

/-- The ends of all widths are in one face. -/
theorem gapSide_mem_endFace (hD : D.IsPrime) (q : D.gaps) (e : Bool) (ht : |t| ≤ 1) :
    D.gapSide q t (endPoint e) ∈ D.endFace q e ∧
      D.face (D.gapSide q t (endPoint e)) = D.endFace q e := by
  obtain ⟨x, hx, r, hr, hxF, h⟩ := exists_gapEndEdge hD q e
  have hr' : |r| ≤ 1 := by rcases hr with rfl | rfl <;> simp
  have hmem : D.gapSide q t (endPoint e) ∈ D.endFace q e := by
    rw [h, ← hxF]
    exact side_cellPoint_mem hD q.2.1.1 hx _ ht hr'
  exact ⟨hmem, (connectedComponentIn_eq hmem).symm⟩

/-- The chart of the face at an end. -/
theorem isFaceChart_endFace (hD : D.IsPrime) (hφ : D.AreFaceCharts φ) (q : D.gaps) (e : Bool) :
    D.IsFaceChart (φ (D.endFace q e)) (D.endFace q e) :=
  hφ _ (gapRegion_mem_regions q) _ (face_gapSide_mem hD q e).1

/-- The end on the circle is sent to the end. -/
theorem chart_rimEnd (hD : D.IsPrime) (hφ : D.AreFaceCharts φ) (q : D.gaps) (e : Bool)
    (ht : |t| ≤ 1) :
    φ (D.endFace q e) (D.rimEnd φ q e t) = D.gapSide q t (endPoint e) := by
  rw [rimEnd, projIcc_of_mem _ (abs_le.1 ht)]
  refine Function.invFun_eq (f := fun u : Circle => φ (D.endFace q e) u) ?_
  obtain ⟨x, hx, r, hr, hxF, h⟩ := exists_gapEndEdge hD q e
  dsimp only
  rw [h]
  exact exists_chart_eq hD (isFaceChart_endFace hD hφ q e) ⟨(q.1.1, q.1.2.1), q.2.1, rfl⟩ ht hx
    hxF (by rcases hr with rfl | rfl <;> simp)

/-- The end moves continuously with the width. -/
theorem continuous_rimEnd (hX : IsPared P) (hD : D.IsPrime) (hφ : D.AreFaceCharts φ) (q : D.gaps)
    (e : Bool) : Continuous (D.rimEnd φ q e) := by
  have := hX.t2Space
  have hc := isFaceChart_endFace hD hφ q e
  have hcont : Continuous fun u : Circle => φ (D.endFace q e) u :=
    hc.continuousOn.comp_continuous continuous_subtype_val
      fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  refine (hcont.isClosedEmbedding fun u v => hc.eq_of_eq).isEmbedding.isInducing.continuous_iff.2 ?_
  have he : (fun u : Circle => φ (D.endFace q e) u) ∘ D.rimEnd φ q e = fun t =>
      D.gapSide q (projIcc (-1 : ℝ) 1 (by norm_num) t) (endPoint e) := funext fun t => by
    have := chart_rimEnd hD hφ q e (abs_le.2 (projIcc (-1 : ℝ) 1 (by norm_num) t).2)
    rw [rimEnd, projIcc_val] at this
    exact this
  rw [he]
  exact (continuous_side _ _).comp
    (continuous_gapPoint q (continuous_subtype_val.comp continuous_projIcc) continuous_const)

/-- An end on the circle determines the end. -/
theorem eq_of_rimEnd_eq (hX : IsPared P) (hD : D.IsPrime) (hφ : D.AreFaceCharts φ) (ht : |t| ≤ 1)
    (hF : D.endFace q' e' = D.endFace q e) (h : D.rimEnd φ q' e' t = D.rimEnd φ q e t) :
    q' = q ∧ e' = e := by
  refine gapSide_endPoint_inj hX hD ht ?_
  rw [← chart_rimEnd hD hφ q e ht, ← chart_rimEnd hD hφ q' e' ht, hF, h]

namespace IsGapPairing

/-- The paired end is in the same face, and the two are adjacent at the greatest width. -/
theorem endFace_mate (hM : D.IsGapPairing mate rev) (hD : D.IsPrime) (hφ : D.AreFaceCharts φ)
    (q : D.gaps) (e : Bool) :
    D.endFace (mate q) (rev q ^^ e) = D.endFace q e ∧
      D.Adjacent (φ (D.endFace q e)) (D.gapRegion q) 1 (D.rimEnd φ q e 1)
        (D.rimEnd φ (mate q) (rev q ^^ e) 1) := by
  have hc := isFaceChart_endFace hD hφ q e
  obtain ⟨hF, hqF⟩ := face_gapSide_mem hD q e
  obtain ⟨a, b, ha, hb, hab⟩ := (hM q).2.2.2.2 e _ _ hc hF hqF
  rw [turn_endPoint] at hb
  have hbF : D.gapSide (mate q) 1 (endPoint (rev q ^^ e)) ∈ D.endFace q e := hb ▸ hc.mem b
  have he : D.endFace (mate q) (rev q ^^ e) = D.endFace q e :=
    (eq_face_of_gapSide_mem (by rw [(hM q).2.2.2.1]; exact hF) hbF).symm
  have h1 := chart_rimEnd hD hφ q e abs_one.le
  have h2 := chart_rimEnd hD hφ (mate q) (rev q ^^ e) abs_one.le
  rw [he] at h2
  exact ⟨he, hc.eq_of_eq (h1.trans ha.symm) ▸ hc.eq_of_eq (h2.trans hb.symm) ▸ hab⟩

/-- Paired ends are adjacent at every width. -/
theorem adjacent (hM : D.IsGapPairing mate rev) (hX : IsPared P) (hD : D.IsPrime)
    (hφ : D.AreFaceCharts φ) (q : D.gaps) (e : Bool) (ht : |t| ≤ 1) :
    D.Adjacent (φ (D.endFace q e)) (D.gapRegion q) t (D.rimEnd φ q e t)
      (D.rimEnd φ (mate q) (rev q ^^ e) t) := by
  obtain ⟨he, hadj⟩ := hM.endFace_mate hD hφ q e
  obtain ⟨x, hx, r, hr, -, h⟩ := exists_gapEndEdge hD q e
  obtain ⟨y, hy, s, hs, -, h'⟩ := exists_gapEndEdge hD (mate q) (rev q ^^ e)
  let p : D.Member (D.gapRegion q) := ⟨(q.1.1, q.1.2.1), q.2.1, rfl⟩
  let p' : D.Member (D.gapRegion q) :=
    ⟨((mate q).1.1, (mate q).1.2.1), (mate q).2.1, (hM q).2.2.2.1⟩
  have ha : ∀ t, |t| ≤ 1 → φ (D.endFace q e) (D.rimEnd φ q e t) =
      D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r) := fun t ht =>
    (chart_rimEnd hD hφ q e ht).trans (h t)
  have hb : ∀ t, |t| ≤ 1 → φ (D.endFace q e) (D.rimEnd φ (mate q) (rev q ^^ e) t) =
      D.side y.1 p'.1.1.2 (D.cellPoint p'.1.2 y t s) := fun t ht => by
    rw [← he]
    exact (chart_rimEnd hD hφ (mate q) (rev q ^^ e) ht).trans (h' t)
  exact (adjacent_scale hX hD (gapRegion_mem_regions q) (face_gapSide_mem hD q e).1
    (isFaceChart_endFace hD hφ q e) abs_one.le ht (p := p) (p' := p') hx hy hr hs
    (ha 1 abs_one.le) (hb 1 abs_one.le) (ha t ht) (hb t ht) hadj).1

/-- The end on the circle of an end of a chord is one of a gap. -/
theorem isGapEnd (hD : D.IsPrime) (hφ : D.AreFaceCharts φ) (q : D.gaps) (e : Bool)
    (ht : |t| ≤ 1) : D.IsGapEnd (φ (D.endFace q e)) (D.gapRegion q) t (D.rimEnd φ q e t) :=
  ⟨q, e, rfl, chart_rimEnd hD hφ q e ht⟩

/-- Pairing back gives the first end. -/
theorem rev_mate_xor (hM : D.IsGapPairing mate rev) (q : D.gaps) (e : Bool) :
    mate (mate q) = q ∧ (rev (mate q) ^^ (rev q ^^ e)) = e :=
  ⟨(hM q).1, by rw [(hM q).2.2.1, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]⟩

end IsGapPairing

/-- A point of the interval at a width, as one of the greatest width in the section. -/
theorem exists_sectionPoint_one (hD : D.IsPrime) {p : D.Member Φ} {φ₀ : ℂ → X} {u : Circle}
    (ht : |t| ≤ 1) (hu : u ∈ D.memberArc φ₀ p t) :
    ∃ z : closedBall (0 : ℂ) 1, φ₀ u = D.side p.1.1.1 p.1.1.2 z ∧
      (z : ℂ) ∈ D.cellSection p.1.1.1 p.1.2 1 := by
  obtain ⟨x, hx, r, hr, hu⟩ := memberArc_mono abs_one.le ht (abs_le.1 ht).2 p hu
  obtain ⟨he, hmem, -⟩ := exists_sectionPoint hD p hx abs_one.le hr
  exact ⟨_, hu.trans he, hmem⟩

/-- **Segments between ends of two regions do not meet.** -/
theorem disjoint_segment_of_ne (hX : IsPared P) (hD : D.IsPrime) (hF : F ∈ Φ) (hne : Φ ≠ Φ')
    {φ₀ : ℂ → X} (hφ : D.IsFaceChart φ₀ F) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {p₁ p₂ : D.Member Φ}
    {p₃ p₄ : D.Member Φ'} {a b c d : Circle} (ha : a ∈ D.memberArc φ₀ p₁ t)
    (hb : b ∈ D.memberArc φ₀ p₂ t) (hc : c ∈ D.memberArc φ₀ p₃ t')
    (hd : d ∈ D.memberArc φ₀ p₄ t') (hab : a ≠ b) :
    Disjoint (segment ℝ (a : ℂ) b) (segment ℝ (c : ℂ) d) := by
  obtain ⟨za, hza, hma⟩ := exists_sectionPoint_one hD ht ha
  obtain ⟨zb, hzb, hmb⟩ := exists_sectionPoint_one hD ht hb
  obtain ⟨zc, hzc, hmc⟩ := exists_sectionPoint_one hD ht' hc
  obtain ⟨zd, hzd, hmd⟩ := exists_sectionPoint_one hD ht' hd
  -- points on intervals of the two regions differ
  have hdiff : ∀ {p : D.Member Φ} {p' : D.Member Φ'} {u v : Circle} {z z' : closedBall (0 : ℂ) 1},
      φ₀ u = D.side p.1.1.1 p.1.1.2 z → (z : ℂ) ∈ D.cellSection p.1.1.1 p.1.2 1 →
      φ₀ v = D.side p'.1.1.1 p'.1.1.2 z' → (z' : ℂ) ∈ D.cellSection p'.1.1.1 p'.1.2 1 → u ≠ v := by
    rintro ⟨⟨⟨i, β⟩, V⟩, hV, hVΦ⟩ ⟨⟨⟨i', β'⟩, V'⟩, hV', hV'Φ⟩ u v z z' hu hz hv hz' rfl
    obtain ⟨hw, rfl⟩ := side_inj (hu.symm.trans hv)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    refine disjoint_left.1 (disjoint_cellSection hX hD hV.1 hV'.1
      (fun h => hne (hVΦ.symm.trans (h ▸ hV'Φ)))
      (fun s hs => hs.elim (hV.2 s) (hV'.2 s)) abs_one.le abs_one.le) hz hz'
  refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hm => ?_)
  obtain ⟨θ, hθ, hθ', e0, e2, e13⟩ := exists_alternating_of_meet hab
    (hdiff hza hma hzc hmc) (hdiff hza hma hzd hmd) (hdiff hzb hmb hzc hmc)
    (hdiff hzb hmb hzd hmd) hm
  obtain ⟨x, -, hxi, hxF, -⟩ := exists_memberEdge hD p₁ hF
  obtain ⟨i, j⟩ := x
  rcases e13 with ⟨e1, e3⟩ | ⟨e1, e3⟩
  · refine false_of_interleaved_cells hX hD hφ.continuousOn hφ.injOn
      (hφ.image_eq.trans hxF.symm) hφ.ne_side abs_one.le hθ hθ'
      ![p₁.1.1, p₃.1.1, p₂.1.1, p₄.1.1] ![za, zc, zb, zd] ![p₁.1.2, p₃.1.2, p₂.1.2, p₄.1.2]
      ?_ ?_ ?_ (p₁.2.2.trans p₂.2.2.symm) (p₃.2.2.trans p₄.2.2.symm)
      (fun h => hne (p₁.2.2.symm.trans (h.trans p₃.2.2)))
    · intro k
      fin_cases k
      exacts [p₁.2.1, p₃.2.1, p₂.2.1, p₄.2.1]
    · intro k
      fin_cases k
      exacts [hma, hmc, hmb, hmd]
    · intro k
      fin_cases k
      exacts [e0 ▸ hza, e1 ▸ hzc, e2 ▸ hzb, e3 ▸ hzd]
  · refine false_of_interleaved_cells hX hD hφ.continuousOn hφ.injOn
      (hφ.image_eq.trans hxF.symm) hφ.ne_side abs_one.le hθ hθ'
      ![p₁.1.1, p₄.1.1, p₂.1.1, p₃.1.1] ![za, zd, zb, zc] ![p₁.1.2, p₄.1.2, p₂.1.2, p₃.1.2]
      ?_ ?_ ?_ (p₁.2.2.trans p₂.2.2.symm) (p₄.2.2.trans p₃.2.2.symm)
      (fun h => hne (p₁.2.2.symm.trans (h.trans p₄.2.2)))
    · intro k
      fin_cases k
      exacts [p₁.2.1, p₄.2.1, p₂.2.1, p₃.2.1]
    · intro k
      fin_cases k
      exacts [hma, hmd, hmb, hmc]
    · intro k
      fin_cases k
      exacts [e0 ▸ hza, e1 ▸ hzd, e2 ▸ hzb, e3 ▸ hzc]

/-- A function affine on segments, positive at both ends, is positive between. -/
theorem chordMap_pos_of_mem_segment {A B a b z : ℂ} (ha : 0 < chordMap A B a)
    (hb : 0 < chordMap A B b) (hz : z ∈ segment ℝ a b) : 0 < chordMap A B z := by
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hz
  rw [Convex.combo_affine_apply hrs, smul_eq_mul, smul_eq_mul]
  rcases hr.eq_or_lt with rfl | hr
  · rw [show s = 1 by linarith]; linarith
  · nlinarith [mul_pos hr ha, mul_nonneg hs hb.le]

/-- A chord vanishes on its segment. -/
theorem chordMap_eq_zero_of_mem_segment {α β : ℝ} (hne : Circle.exp α ≠ Circle.exp β) {a b : Circle}
    (hp : ({Circle.exp α, Circle.exp β} : Set Circle) = {a, b}) {z : ℂ}
    (hz : z ∈ segment ℝ (a : ℂ) b) : chordMap (Circle.exp α) (Circle.exp β) z = 0 := by
  refine ((setOf_chordMap_eq_zero (Circle.norm_coe _) (Circle.norm_coe _)
    fun h => hne (Circle.ext h)).ge ?_).2
  rcases pair_eq_pair_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hz, segment_symm ℝ (Circle.exp β : ℂ) (Circle.exp α) ▸ hz]

/-- **Segments of one region at two widths, or between other ends, do not meet.** -/
theorem disjoint_segment_of_adjacent (hX : IsPared P) (hD : D.IsPrime) (hΦ : Φ ∈ D.regions)
    (hF : F ∈ Φ) {φ₀ : ℂ → X} (hφ : D.IsFaceChart φ₀ F) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hle : t' ≤ t) {a b c d : Circle} (h : D.Adjacent φ₀ Φ t a b)
    (h' : D.Adjacent φ₀ Φ t' c d) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    Disjoint (segment ℝ (a : ℂ) b) (segment ℝ (c : ℂ) d) := by
  obtain ⟨α, β, hαβ, hβ, hp, hd⟩ := exists_gapArc hX hD hΦ hF hφ ht h
  have hne : Circle.exp α ≠ Circle.exp β := fun he => by
    have := circleExp_inj he (abs_lt.2 ⟨by linarith, by linarith [Real.pi_pos]⟩)
    linarith
  have hends : ∀ {u : Circle}, u ≠ a → u ≠ b → u ≠ Circle.exp α ∧ u ≠ Circle.exp β :=
    fun {u} hua hub => by
      constructor <;> intro he
      · exact (hp.le (Or.inl rfl)).elim (fun h => hua (he.trans h)) fun h => hub (he.trans h)
      · exact (hp.le (Or.inr rfl)).elim (fun h => hua (he.trans h)) fun h => hub (he.trans h)
  obtain ⟨-, ⟨p, hpc⟩, ⟨p', hpd⟩, -⟩ := h'
  obtain ⟨hc₁, hc₂⟩ := hends hca hcb
  obtain ⟨hd₁, hd₂⟩ := hends hda hdb
  refine disjoint_left.2 fun z hz hz' => ?_
  exact (chordMap_pos_of_mem_segment
    (chordMap_pos_of_memberArc ht ht' hle hαβ hβ hd hpc.mem hc₁ hc₂)
    (chordMap_pos_of_memberArc ht ht' hle hαβ hβ hd hpd.mem hd₁ hd₂) hz').ne'
      (chordMap_eq_zero_of_mem_segment hne hp hz)

/-- Ends of one region at two widths are different. -/
theorem rimEnd_ne_of_lt (hD : D.IsPrime) (hφ : D.AreFaceCharts φ) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hlt : t' < t) (hF : D.endFace q' e' = D.endFace q e)
    (hq : D.gapRegion q' = D.gapRegion q) :
    D.rimEnd φ q' e' t' ≠ D.rimEnd φ q e t := by
  intro he
  obtain ⟨x, hx, r, hr, -, hxr⟩ := exists_gapEndEdge hD q e
  obtain ⟨y, hy, s, hs, -, hys⟩ := exists_gapEndEdge hD q' e'
  have h' : φ (D.endFace q e) (D.rimEnd φ q' e' t') = D.gapSide q' t' (endPoint e') :=
    hF ▸ chart_rimEnd hD hφ q' e' ht'
  rw [he] at h'
  exact hlt.ne (eq_of_end_mem_narrower hD ht ht' hlt.le (Φ := D.gapRegion q)
    (p := ⟨(q.1.1, q.1.2.1), q.2.1, rfl⟩) (p' := ⟨(q'.1.1, q'.1.2.1), q'.2.1, hq⟩) hx hr
    ((chart_rimEnd hD hφ q e ht).trans (hxr t))
    ⟨y, hy, s, by rcases hs with rfl | rfl <;> simp, h'.trans (hys t')⟩).2

/-- The segments are continuous. -/
theorem continuous_faceSegment (hX : IsPared P) (hD : D.IsPrime) (hφ : D.AreFaceCharts φ)
    (q : D.gaps) (e : Bool) : Continuous (D.faceSegment φ mate rev q e) := by
  refine (isFaceChart_endFace hD hφ q e).continuousOn.comp_continuous ?_ fun p =>
    (convex_closedBall (0 : ℂ) 1).lineMap_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) p.2.2
  have h1 := continuous_rimEnd hX hD hφ q e
  have h2 := continuous_rimEnd hX hD hφ (mate q) (rev q ^^ e)
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

namespace IsGapPairing

/-- The segments run between paired ends. -/
theorem faceSegment_ends (hM : D.IsGapPairing mate rev) (hD : D.IsPrime)
    (hφ : D.AreFaceCharts φ) (q : D.gaps) (e : Bool) (ht : |t| ≤ 1) :
    D.faceSegment φ mate rev q e (t, 0) = D.gapSide q t (endPoint e) ∧
      D.faceSegment φ mate rev q e (t, 1) =
        D.gapSide (mate q) t (turn (rev q) (endPoint e)) := by
  refine ⟨by simp [faceSegment, chart_rimEnd hD hφ q e ht], ?_⟩
  simp only [faceSegment, Icc.coe_one, AffineMap.lineMap_apply_one, turn_endPoint]
  rw [← (hM.endFace_mate hD hφ q e).1]
  exact chart_rimEnd hD hφ _ _ ht

/-- The segment from across is the segment run backwards. -/
theorem faceSegment_mate (hM : D.IsGapPairing mate rev) (hD : D.IsPrime)
    (hφ : D.AreFaceCharts φ) (q : D.gaps) (e : Bool) (t : ℝ) (u : I) :
    D.faceSegment φ mate rev (mate q) (rev q ^^ e) (t, u) =
      D.faceSegment φ mate rev q e (t, unitInterval.symm u) := by
  simp only [faceSegment, (hM.endFace_mate hD hφ q e).1, (hM.rev_mate_xor q e).1,
    (hM.rev_mate_xor q e).2, unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]

/-- A segment lies in its face, off the parabolic part, and meets the sides at its ends only. -/
theorem faceSegment_mem (hM : D.IsGapPairing mate rev) (hX : IsPared P) (hD : D.IsPrime)
    (hφ : D.AreFaceCharts φ) (q : D.gaps) (e : Bool) (ht : |t| ≤ 1) (u : I) :
    D.faceSegment φ mate rev q e (t, u) ∈ D.endFace q e ∧
      D.faceSegment φ mate rev q e (t, u) ∈ P \ parabolic P ∧
      ((∃ i b z, D.faceSegment φ mate rev q e (t, u) = D.side i b z) → u = 0 ∨ u = 1) := by
  have hc := isFaceChart_endFace hD hφ q e
  obtain ⟨hab, ⟨p, hp⟩, ⟨p', hp'⟩, -⟩ := hM.adjacent hX hD hφ q e ht
  set a := D.rimEnd φ q e t with ha
  set b := D.rimEnd φ (mate q) (rev q ^^ e) t with hb
  have hA := mem_closedBall_zero_iff.2 (Circle.norm_coe a).le
  have hB := mem_closedBall_zero_iff.2 (Circle.norm_coe b).le
  set z := AffineMap.lineMap (a : ℂ) (b : ℂ) (u : ℝ) with hz
  have hmem : φ (D.endFace q e) z ∈ D.endFace q e :=
    hc.image_eq.subset ⟨z, (convex_closedBall (0 : ℂ) 1).lineMap_mem hA hB u.2, rfl⟩
  have hball : u ≠ 0 → u ≠ 1 → z ∈ ball (0 : ℂ) 1 := fun h0 h1 => by
    refine openSegment_subset_ball_of_ne hA hB (fun h => hab (Circle.ext h)) ?_
    rw [openSegment_eq_image_lineMap]
    exact ⟨u, ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩, rfl⟩
  refine ⟨hmem, ⟨(face_subset _ hmem).1, ?_⟩, fun ⟨i, c, w, hs⟩ => ?_⟩
  · show φ (D.endFace q e) z ∉ parabolic P
    by_cases h0 : u = 0
    · obtain ⟨x, hx, r, hr, hxr⟩ := hp
      obtain ⟨he, -, him⟩ := exists_sectionPoint hD p hx ht
        (show |r| ≤ 1 by rcases hr with rfl | rfl <;> simp)
      rw [hz, h0, Icc.coe_zero, AffineMap.lineMap_apply_zero, hxr, he]
      exact side_notMem_parabolic him
    by_cases h1 : u = 1
    · obtain ⟨x, hx, r, hr, hxr⟩ := hp'
      obtain ⟨he, -, him⟩ := exists_sectionPoint hD p' hx ht
        (show |r| ≤ 1 by rcases hr with rfl | rfl <;> simp)
      rw [hz, h1, Icc.coe_one, AffineMap.lineMap_apply_one, hxr, he]
      exact side_notMem_parabolic him
    exact hc.notMem_parabolic _ (hball h0 h1)
  · by_contra! h
    exact hc.ne_side _ (hball h.1 h.2) i c w hs

/-- **The segments are disjoint.** -/
theorem eq_of_faceSegment_eq (hM : D.IsGapPairing mate rev) (hX : IsPared P) (hD : D.IsPrime)
    (hφ : D.AreFaceCharts φ) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {u u' : I}
    (h : D.faceSegment φ mate rev q e (t, u) = D.faceSegment φ mate rev q' e' (t', u')) :
    t' = t ∧ ((q' = q ∧ e' = e ∧ u' = u) ∨
      (q' = mate q ∧ e' = (rev q ^^ e) ∧ u' = unitInterval.symm u)) := by
  have hc := isFaceChart_endFace hD hφ q e
  have hFF : D.endFace q' e' = D.endFace q e :=
    (connectedComponentIn_eq (hM.faceSegment_mem hX hD hφ q' e' ht' u').1).trans
      (connectedComponentIn_eq (h ▸ (hM.faceSegment_mem hX hD hφ q e ht u).1)).symm
  have hFm := (hM.endFace_mate hD hφ q e).1
  have hFm' := (hM.endFace_mate hD hφ q' e').1
  have hadj := hM.adjacent hX hD hφ q e ht
  have hadj' := hM.adjacent hX hD hφ q' e' ht'
  simp only [faceSegment, hFF] at h
  rw [hFF] at hadj'
  set a := D.rimEnd φ q e t with ha
  set b := D.rimEnd φ (mate q) (rev q ^^ e) t with hb
  set c := D.rimEnd φ q' e' t' with hc'
  set d := D.rimEnd φ (mate q') (rev q' ^^ e') t' with hd
  have hball : ∀ v : Circle, (v : ℂ) ∈ closedBall (0 : ℂ) 1 := fun v =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe v).le
  have hz := hc.injOn ((convex_closedBall (0 : ℂ) 1).lineMap_mem (hball a) (hball b) u.2)
    ((convex_closedBall (0 : ℂ) 1).lineMap_mem (hball c) (hball d) u'.2) h
  have hzab : AffineMap.lineMap (a : ℂ) (b : ℂ) (u : ℝ) ∈ segment ℝ (a : ℂ) b := by
    rw [segment_eq_image_lineMap]; exact ⟨u, u.2, rfl⟩
  have hzcd : AffineMap.lineMap (a : ℂ) (b : ℂ) (u : ℝ) ∈ segment ℝ (c : ℂ) d := by
    rw [hz, segment_eq_image_lineMap]; exact ⟨u', u'.2, rfl⟩
  have hreg : D.gapRegion q' = D.gapRegion q := by
    by_contra hne
    obtain ⟨hab, ⟨p₁, h₁⟩, ⟨p₂, h₂⟩, -⟩ := hadj
    obtain ⟨-, ⟨p₃, h₃⟩, ⟨p₄, h₄⟩, -⟩ := hadj'
    exact disjoint_left.1 (disjoint_segment_of_ne hX hD (face_gapSide_mem hD q e).1
      (fun h => hne h.symm) hc ht ht' h₁.mem h₂.mem h₃.mem h₄.mem hab) hzab hzcd
  have hΦ := gapRegion_mem_regions q
  have hF := (face_gapSide_mem hD q e).1
  rw [hreg] at hadj'
  have hab : (a : ℂ) ≠ b := fun h => hadj.1 (Circle.ext h)
  have hreg₁ := (hM q).2.2.2.1
  have hreg₂ : D.gapRegion (mate q') = D.gapRegion q := (hM q').2.2.2.1.trans hreg
  rcases lt_trichotomy t' t with hlt | rfl | hlt
  · refine absurd hzcd (disjoint_left.1 (disjoint_segment_of_adjacent hX hD hΦ hF hc ht ht' hlt.le
      hadj hadj' ?_ ?_ ?_ ?_) hzab)
    · exact rimEnd_ne_of_lt hD hφ ht ht' hlt hFF hreg
    · exact rimEnd_ne_of_lt hD hφ ht ht' hlt (hFF.trans hFm.symm) (hreg.trans hreg₁.symm)
    · exact rimEnd_ne_of_lt hD hφ ht ht' hlt (hFm'.trans hFF) hreg₂
    · exact rimEnd_ne_of_lt hD hφ ht ht' hlt ((hFm'.trans hFF).trans hFm.symm)
        (hreg₂.trans hreg₁.symm)
  · refine ⟨rfl, ?_⟩
    have hlin := AffineMap.lineMap_injective ℝ hab
    obtain ⟨p, hp⟩ := hadj.2.1
    obtain ⟨p₂, hp₂⟩ := hadj.2.2.1
    have hU := existsUnique_adjacent hX hD hΦ hF hc ht hp
    have hU' := existsUnique_adjacent hX hD hΦ hF hc ht hp₂
    have key₁ : c = a → (q' = q ∧ e' = e ∧ u' = u) := fun he => by
      obtain ⟨rfl, rfl⟩ := eq_of_rimEnd_eq hX hD hφ ht hFF he
      exact ⟨rfl, rfl, Subtype.ext (hlin hz).symm⟩
    have key₂ : c = b → (q' = mate q ∧ e' = (rev q ^^ e) ∧ u' = unitInterval.symm u) :=
      fun he => by
      obtain ⟨hq, he'⟩ := eq_of_rimEnd_eq hX hD hφ ht (hFF.trans hFm.symm) he
      refine ⟨hq, he', Subtype.ext ?_⟩
      have hda : d = a := hU'.unique (he ▸ hadj') hadj.symm
      rw [he, hda, ← AffineMap.lineMap_apply_one_sub (a : ℂ) (b : ℂ) (u' : ℝ)] at hz
      have := hlin hz
      rw [unitInterval.coe_symm_eq]
      linarith
    by_cases hca : c = a
    · exact Or.inl (key₁ hca)
    by_cases hcb : c = b
    · exact Or.inr (key₂ hcb)
    have hda : d ≠ a := fun he => hcb (hU.unique hadj (he ▸ hadj'.symm)).symm
    have hdb : d ≠ b := fun he => hca (hU'.unique hadj.symm (he ▸ hadj'.symm)).symm
    exact absurd hzcd (disjoint_left.1 (disjoint_segment_of_adjacent hX hD hΦ hF hc ht ht le_rfl
      hadj hadj' hca hcb hda hdb) hzab)
  · refine absurd hzab (disjoint_left.1 (disjoint_segment_of_adjacent hX hD hΦ hF hc ht' ht hlt.le
      hadj' hadj ?_ ?_ ?_ ?_) hzcd)
    · exact rimEnd_ne_of_lt hD hφ ht' ht hlt hFF.symm hreg.symm
    · exact rimEnd_ne_of_lt hD hφ ht' ht hlt (hFm'.trans hFF).symm hreg₂.symm
    · exact rimEnd_ne_of_lt hD hφ ht' ht hlt (hFm.trans hFF.symm) (hreg₁.trans hreg.symm)
    · exact rimEnd_ne_of_lt hD hφ ht' ht hlt (hFm.trans (hFm'.trans hFF).symm)
        (hreg₁.trans hreg₂.symm)

end IsGapPairing

end SkeinStructure.Guts.DiscSystem

end
