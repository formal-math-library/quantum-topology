/-
The ends and circles of the code of a Heegaard diagram form a dart code.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The circles of a cell code

In a cell code read off a Heegaard diagram an arc between crossings avoids all crossings, so it
lies on one circle, the circle of both of its ends.  In the angle of that circle it runs from one
crossing to a neighbouring one and covers everything between them, as it arrives along another
end.  The arcs met by going straight on therefore cover a closed and open part of the circle,
which is all of it.

## Main results

* `FloerAnalysis.BDC.isDartCode_of_isHeegaardDiagram`: the code is a dart code.
-/

open Set Filter Topology Function HeegaardFloer

namespace FloerAnalysis.BDC

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y} {m g : ℕ}

/-! ### The four ends in a crossing chart -/

/-- The coordinate that vanishes on the axis of a family. -/
def axisCoord (b : Bool) (z : ℂ) : ℝ :=
  bif b then z.re else z.im

/-- The directions of the four ends. -/
theorem dir_eq : Complex.I ^ (0 : ZMod 4).val = 1 ∧ Complex.I ^ (1 : ZMod 4).val = Complex.I ∧
    Complex.I ^ (2 : ZMod 4).val = -1 ∧ Complex.I ^ (3 : ZMod 4).val = -Complex.I :=
  ⟨pow_zero _, pow_one _, Complex.I_sq, by
    rw [show (3 : ZMod 4).val = 2 + 1 from rfl, pow_succ, Complex.I_sq, neg_one_mul]⟩

/-- The radius of direction `i ^ j` is on the axis of the family of the end `j`. -/
theorem axisCoord_ray_eq_zero_iff (p : Fin m) (j : ZMod 4) {r : ℝ} (hr : 0 < r) (b : Bool) :
    axisCoord b (r * Complex.I ^ j.val) = 0 ↔ CodeDarts.endColour (p, j) = b := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
  all_goals cases b <;> simp [axisCoord, CodeDarts.endColour, hr.ne', dir_eq,
    (by decide : (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3)]

/-- Two radii of one family on one side of the centre are one radius. -/
theorem eq_of_ray_pos (p : Fin m) {j k : ZMod 4} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {b : Bool}
    (hj : CodeDarts.endColour (p, j) = b) (hk : CodeDarts.endColour (p, k) = b)
    (h : 0 < axisCoord (!b) (r * Complex.I ^ j.val) * axisCoord (!b) (r' * Complex.I ^ k.val)) :
    j = k := by
  subst hj
  have h4 := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3)
  have := mul_pos hr hr'
  rcases h4 j with rfl | rfl | rfl | rfl <;> rcases h4 k with rfl | rfl | rfl | rfl <;>
    simp [CodeDarts.endColour, axisCoord, dir_eq,
      (by decide : (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3)]
      at hk h ⊢ <;> nlinarith

/-- A point of an axis other than the centre is on one of the two radii of its family. -/
theorem exists_ray (p : Fin m) {z : ℂ} (hz : z ≠ 0) {b : Bool} (h : axisCoord b z = 0) :
    ∃ (j : ZMod 4) (r : ℝ), 0 < r ∧ CodeDarts.endColour (p, j) = b ∧
      z = r * Complex.I ^ j.val := by
  cases b
  · have him : z.im = 0 := h
    rcases lt_trichotomy z.re 0 with hs | hs | hs
    · exact ⟨2, -z.re, neg_pos.2 hs, rfl, Complex.ext (by simp [dir_eq])
        (by simp [dir_eq, him])⟩
    · exact absurd (Complex.ext hs him) hz
    · exact ⟨0, z.re, hs, rfl, Complex.ext (by simp) (by simp [him])⟩
  · have hre : z.re = 0 := h
    rcases lt_trichotomy z.im 0 with hs | hs | hs
    · exact ⟨3, -z.im, neg_pos.2 hs, rfl, Complex.ext (by simp [dir_eq, hre])
        (by simp [dir_eq])⟩
    · exact absurd (Complex.ext hre hs) hz
    · exact ⟨1, z.im, hs, rfl, Complex.ext (by simp [dir_eq, hre]) (by simp [dir_eq])⟩

/-! ### Circles read by a code -/

/-- The circles `C false`, `C true` of the two families are read by the arcs `edge` and the
incidences `circ` through the crossings `pt` and the charts `c`. -/
structure ReadsCircles (C : Bool → Fin g → Circle → Y)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g) (pt : Fin m → Y)
    (c : Fin m → OpenPartialHomeomorph S ℂ) : Prop where
  /-- The circles are embedded. -/
  isEmbedding : ∀ b i, IsEmbedding (C b i)
  /-- The circles lie on the surface. -/
  subset : ∀ b i, range (C b i) ⊆ S
  /-- The circles of one family are disjoint. -/
  disjoint : ∀ b, Pairwise fun i i' => Disjoint (range (C b i)) (range (C b i'))
  /-- The crossings are numbered once. -/
  pt_injective : Injective pt
  /-- A point of both families is a crossing. -/
  mem_range_pt : ∀ y, (∀ b, ∃ i, y ∈ range (C b i)) → y ∈ range pt
  /-- A crossing is on its two circles. -/
  pt_mem : ∀ p b, pt p ∈ range (C b (circ (p, b)))
  /-- The image of a chart is the disc. -/
  target : ∀ p, (c p).target = Metric.ball 0 1
  /-- A chart is centred at its crossing. -/
  centre : ∀ p, (((c p).symm 0 : S) : Y) = pt p
  /-- The two families are the axes. -/
  axis : ∀ p, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ b,
    ((∃ i, (((c p).symm z : S) : Y) ∈ range (C b i)) ↔ axisCoord b z = 0)
  /-- An arc has two ends. -/
  edge_edge : ∀ d, edge (edge d) = d
  /-- The two ends differ. -/
  edge_ne : ∀ d, edge d ≠ d
  /-- The arc at an end leaves along it and arrives along the other end. -/
  exists_arc : ∀ d : Fin m × ZMod 4, ∃ γ : ℝ → Y, ContinuousOn γ (Icc 0 1) ∧
    γ 0 = pt d.1 ∧ γ 1 = pt (edge d).1 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, (∃ b i, γ t ∈ range (C b i)) ∧ γ t ∉ range pt) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      γ t = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y)) ∧
    ∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      γ t = (((c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) : S) : Y)

namespace ReadsCircles

variable {C : Bool → Fin g → Circle → Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph S ℂ}

/-- A point of the disc on a radius. -/
theorem ray_mem_ball {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (j : ZMod 4) :
    (r : ℂ) * Complex.I ^ j.val ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [abs_of_pos hr.1] using hr.2

/-- A radius point lies on a circle of the family of its end, and only of that family. -/
theorem exists_mem_range_ray_iff (h : ReadsCircles C edge circ pt c) (d : Fin m × ZMod 4) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    (∃ i, (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y) ∈ range (C b i)) ↔
      CodeDarts.endColour d = b :=
  (h.axis d.1 _ (ray_mem_ball hr d.2) b).trans (axisCoord_ray_eq_zero_iff d.1 d.2 hr.1 b)

/-- **An arc lies on the circle of each of its ends.** -/
theorem arc_circle [T2Space Y] (h : ReadsCircles C edge circ pt c) {d : Fin m × ZMod 4}
    {γ : ℝ → Y} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = pt d.1) (h1 : γ 1 = pt (edge d).1)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, (∃ b i, γ t ∈ range (C b i)) ∧ γ t ∉ range pt)
    (hs : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      γ t = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y))
    (he : ∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      γ t = (((c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) : S) : Y)) :
    CodeDarts.endColour (edge d) = CodeDarts.endColour d ∧
      circ ((edge d).1, CodeDarts.endColour d) = circ (d.1, CodeDarts.endColour d) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        γ t ∈ range (C (CodeDarts.endColour d) (circ (d.1, CodeDarts.endColour d))) := by
  let F : Bool × Fin g → Set Y := fun k => range (C k.1 k.2)
  have hF : ∀ k, IsClosed (F k) := fun k =>
    (isCompact_range (h.isEmbedding k.1 k.2).continuous).isClosed
  have huniq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k k', γ t ∈ F k → γ t ∈ F k' → k = k' := by
    rintro t ht ⟨b, i⟩ ⟨b', i'⟩ hk hk'
    by_cases hb : b = b'
    · subst hb
      by_contra hne
      exact Set.disjoint_left.1 (h.disjoint b fun e => hne (congrArg (Prod.mk b) e)) hk hk'
    · refine absurd (h.mem_range_pt _ fun e => ?_) (hin t ht).2
      obtain rfl | rfl : e = b ∨ e = b' := by revert hb; cases b <;> cases b' <;> cases e <;> simp
      exacts [⟨i, hk⟩, ⟨i', hk'⟩]
  obtain ⟨b₀, i₀, hk₀⟩ := (hin (1 / 2) ⟨by norm_num, by norm_num⟩).1
  have hall : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ F (b₀, i₀) := by
    intro t ht
    by_contra hnot
    have hpre : IsPreconnected (γ '' Ioo 0 1) :=
      isPreconnected_Ioo.image γ (hγ.mono Ioo_subset_Icc_self)
    let R : Set Y := ⋃ k ∈ {k : Bool × Fin g | k ≠ (b₀, i₀)}, F k
    have hR : IsClosed R := (Set.toFinite _).isClosed_biUnion fun k _ => hF k
    have hcover : γ '' Ioo 0 1 ⊆ F (b₀, i₀) ∪ R := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨b, i, hk⟩ := (hin s hs).1
      by_cases e : (b, i) = (b₀, i₀)
      · exact Or.inl (e ▸ hk)
      · exact Or.inr (mem_iUnion₂.2 ⟨(b, i), e, hk⟩)
    obtain ⟨_, ⟨s, hs, rfl⟩, hsF, hsR⟩ := isPreconnected_closed_iff.1 hpre _ _ (hF _) hR hcover
      ⟨_, mem_image_of_mem γ ⟨by norm_num, by norm_num⟩, hk₀⟩
      ⟨_, mem_image_of_mem γ ht, ((hcover (mem_image_of_mem γ ht)).resolve_left hnot)⟩
    obtain ⟨k, hk, hkmem⟩ := mem_iUnion₂.1 hsR
    exact hk (huniq s hs _ _ hkmem hsF)
  have hclos : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ F (b₀, i₀) := fun t ht => by
    have hsub := ContinuousOn.image_closure (s := Ioo (0 : ℝ) 1) (f := γ)
      (by rwa [closure_Ioo zero_ne_one])
    rw [closure_Ioo zero_ne_one] at hsub
    exact closure_minimal (image_subset_iff.2 (show Ioo 0 1 ⊆ γ ⁻¹' F (b₀, i₀) from hall)) (hF _)
      (hsub (mem_image_of_mem γ ht))
  have hend : ∀ e : Fin m × ZMod 4, ∀ t ∈ Ioo (0 : ℝ) 1,
      (∃ r ∈ Ioo (0 : ℝ) 1, γ t = (((c e.1).symm (r * Complex.I ^ e.2.val) : S) : Y)) →
      CodeDarts.endColour e = b₀ := fun e t ht ⟨r, hr, hγt⟩ =>
    (h.exists_mem_range_ray_iff e hr b₀).1 ⟨i₀, hγt ▸ hall t ht⟩
  obtain ⟨ε, hε, hs⟩ := hs
  obtain ⟨ε', hε', he⟩ := he
  have ha : min ε 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [lt_min hε one_pos, min_le_right ε 1]
  have hcd := hend d _ ha (hs _ ⟨ha.1, by linarith [min_le_left ε 1, lt_min hε one_pos]⟩)
  have hb : 1 - min ε' 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [lt_min hε' one_pos, min_le_right ε' 1]
  have hce := hend (edge d) _ hb (he _ ⟨by linarith [min_le_left ε' 1, lt_min hε' one_pos], hb.2⟩)
  have hcirc : ∀ p, pt p ∈ F (b₀, i₀) → circ (p, b₀) = i₀ := fun p hp => by
    by_contra hne
    exact Set.disjoint_left.1 (h.disjoint b₀ hne) (h.pt_mem p b₀) hp
  rw [hcd, hcirc _ (h1 ▸ hclos 1 (right_mem_Icc.2 zero_le_one)),
    hcirc _ (h0 ▸ hclos 0 (left_mem_Icc.2 zero_le_one))]
  exact ⟨hce, rfl, hclos⟩

/-- Near the angle of a crossing, on either side, a circle runs along one radius. -/
theorem exists_side_eq (h : ReadsCircles C edge circ pt c) (p : Fin m) (b : Bool) {i : Fin g}
    {k : ℝ} (hk : C b i (Circle.exp k) = pt p) :
    ∃ δ > 0, ∀ u v : ℝ, |u - k| < δ → |v - k| < δ → 0 < (u - k) * (v - k) →
      ∀ (j l : ZMod 4) (r r' : ℝ), r ∈ Ioo (0 : ℝ) 1 → r' ∈ Ioo (0 : ℝ) 1 →
        C b i (Circle.exp u) = (((c p).symm (r * Complex.I ^ j.val) : S) : Y) →
        C b i (Circle.exp v) = (((c p).symm (r' * Complex.I ^ l.val) : S) : Y) → j = l := by
  let φ : ℝ → S := fun u => ⟨C b i (Circle.exp u), h.subset b i (mem_range_self _)⟩
  have hφ : Continuous φ :=
    ((h.isEmbedding b i).continuous.comp Circle.exp.continuous).subtype_mk _
  have h0 : (0 : ℂ) ∈ (c p).target := by rw [h.target]; exact Metric.mem_ball_self one_pos
  have hφk : φ k = (c p).symm 0 := Subtype.ext (hk.trans (h.centre p).symm)
  have hsrc : φ ⁻¹' (c p).source ∈ 𝓝 k :=
    hφ.continuousAt.preimage_mem_nhds ((c p).open_source.mem_nhds
      (hφk ▸ (c p).map_target h0))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hsrc
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun u v hu hv huv j l r r' hr hr' hju hlv => ?_⟩
  set z : ℝ → ℂ := fun w => c p (φ w)
  have hmem : ∀ w, |w - k| < min δ Real.pi → φ w ∈ (c p).source := fun w hw =>
    hsub (by rw [Metric.mem_ball, Real.dist_eq]; exact hw.trans_le (min_le_left _ _))
  have hzb : ∀ w, |w - k| < min δ Real.pi → axisCoord b (z w) = 0 := fun w hw => by
    refine (h.axis p _ (by rw [← h.target p]; exact (c p).map_source (hmem w hw)) b).1 ⟨i, ?_⟩
    rw [(c p).left_inv (hmem w hw)]
    exact mem_range_self _
  have hne : ∀ w, |w - k| < min δ Real.pi → w ≠ k → axisCoord (!b) (z w) ≠ 0 :=
      fun w hw hwk h0' => by
    have hz0 : z w = 0 := by
      have := hzb w hw
      cases b
      · exact Complex.ext h0' this
      · exact Complex.ext this h0'
    have : φ w = φ k := by rw [hφk, ← hz0, (c p).left_inv (hmem w hw)]
    have hexp : Circle.exp w = Circle.exp k :=
      (h.isEmbedding b i).injective (congrArg Subtype.val this)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hwk (by simpa using hn)
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h2 : |w - k| = |(n : ℝ)| * (2 * Real.pi) := by
        rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [min_le_right δ Real.pi, Real.pi_pos]
  have hzu : z u = r * Complex.I ^ j.val := by
    have e : φ u = (c p).symm (r * Complex.I ^ j.val) := Subtype.ext hju
    simp only [z, e, (c p).right_inv (show (r : ℂ) * Complex.I ^ j.val ∈ (c p).target from
      h.target p ▸ ray_mem_ball hr j)]
  have hzv : z v = r' * Complex.I ^ l.val := by
    have e : φ v = (c p).symm (r' * Complex.I ^ l.val) := Subtype.ext hlv
    simp only [z, e, (c p).right_inv (show (r' : ℂ) * Complex.I ^ l.val ∈ (c p).target from
      h.target p ▸ ray_mem_ball hr' l)]
  refine eq_of_ray_pos p hr.1 hr'.1 ((axisCoord_ray_eq_zero_iff p j hr.1 b).1 (hzu ▸ hzb u hu))
    ((axisCoord_ray_eq_zero_iff p l hr'.1 b).1 (hzv ▸ hzb v hv)) ?_
  rw [← hzu, ← hzv]
  by_contra hle
  have hmid : ∀ w ∈ uIcc u v, |w - k| < min δ Real.pi ∧ w ≠ k := fun w hw => by
    rw [mem_uIcc] at hw
    rw [abs_lt] at hu hv ⊢
    rcases mul_pos_iff.1 huv with h' | h' <;>
      exact ⟨⟨by rcases hw with hw | hw <;> linarith, by rcases hw with hw | hw <;> linarith⟩,
        fun e => by rcases hw with hw | hw <;> linarith⟩
  have hcont : ContinuousOn (fun w => axisCoord (!b) (z w)) (uIcc u v) := by
    have hz : ContinuousOn z (uIcc u v) :=
      (c p).continuousOn.comp hφ.continuousOn fun w hw => hmem w (hmid w hw).1
    cases b
    · exact Complex.continuous_re.comp_continuousOn hz
    · exact Complex.continuous_im.comp_continuousOn hz
  have h0mem : (0 : ℝ) ∈ uIcc (axisCoord (!b) (z u)) (axisCoord (!b) (z v)) := by
    rw [mem_uIcc]
    rcases le_or_gt 0 (axisCoord (!b) (z u)) with hp | hp
    · exact Or.inr ⟨by
        by_contra hv0
        exact hle (mul_pos (lt_of_le_of_ne hp (hne u hu (hmid u left_mem_uIcc).2).symm)
          (not_le.1 hv0)), hp⟩
    · exact Or.inl ⟨hp.le, by
        by_contra hv0
        exact hle (mul_pos_of_neg_of_neg hp (not_le.1 hv0))⟩
  obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hcont h0mem
  exact hne w (hmid w hw).1 (hmid w hw).2 hw0

/-- **An arc covers the part of its circle around each of its inner points.** -/
theorem arc_mem_nhdsWithin [T2Space Y] (h : ReadsCircles C edge circ pt c) {d : Fin m × ZMod 4}
    {γ : ℝ → Y} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = pt d.1) (h1 : γ 1 = pt (edge d).1)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, (∃ b i, γ t ∈ range (C b i)) ∧ γ t ∉ range pt)
    (hs : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      γ t = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y))
    (he : ∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      γ t = (((c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) : S) : Y))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    γ '' Icc 0 1 ∈
      𝓝[range (C (CodeDarts.endColour d) (circ (d.1, CodeDarts.endColour d)))] (γ t) := by
  obtain ⟨-, -, hon⟩ := h.arc_circle hγ h0 h1 hin hs he
  set b := CodeDarts.endColour d
  set i := circ (d.1, b)
  let e := (h.isEmbedding b i).toHomeomorph
  let u : C(unitInterval, Circle) := ⟨fun s => e.symm ⟨γ s, hon s s.2⟩,
    e.symm.continuous.comp ((hγ.comp_continuous continuous_subtype_val fun s => s.2).subtype_mk _)⟩
  have hu : ∀ s : unitInterval, C b i (u s) = γ s := fun s =>
    congrArg Subtype.val (e.apply_symm_apply ⟨γ s, hon s s.2⟩)
  obtain ⟨k, hk⟩ := Circle.exp_surjective (u 0)
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts u k hk.symm
  let θ : ℝ → ℝ := fun s => Γ (projIcc 0 1 zero_le_one s)
  have hθ : Continuous θ := Γ.continuous.comp continuous_projIcc
  have hθγ : ∀ s ∈ Icc (0 : ℝ) 1, C b i (Circle.exp (θ s)) = γ s := fun s hs' => by
    rw [show Circle.exp (θ s) = u (projIcc 0 1 zero_le_one s) from congrFun hΓ _, hu,
      projIcc_of_mem _ hs']
  have hI0 := left_mem_Icc.2 (zero_le_one' ℝ)
  have hI1 := right_mem_Icc.2 (zero_le_one' ℝ)
  have hnot : ∀ s ∈ Ioo (0 : ℝ) 1, θ s ≠ θ 0 ∧ θ s ≠ θ 1 := fun s hs' => by
    refine ⟨fun e' => (hin s hs').2 ⟨d.1, ?_⟩, fun e' => (hin s hs').2 ⟨(edge d).1, ?_⟩⟩ <;>
      rw [← hθγ s (Ioo_subset_Icc_self hs'), e']
    · rw [hθγ 0 hI0, h0]
    · rw [hθγ 1 hI1, h1]
  have hivt : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ({θ 0, θ 1} : Set ℝ),
      x ∉ uIcc (θ s) (θ s') := fun s hs' s' hs'' x hx hmem => by
    obtain ⟨w, hw, rfl⟩ := intermediate_value_uIcc hθ.continuousOn hmem
    have hw' : w ∈ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset hs' hs'' hw
    rcases hx with hx | hx
    exacts [(hnot w hw').1 hx, (hnot w hw').2 hx]
  -- the two ends are at different angles
  have hne : θ 0 ≠ θ 1 := fun e01 => by
    have hp : (edge d).1 = d.1 :=
      h.pt_injective (by rw [← h1, ← h0, ← hθγ 1 hI1, ← hθγ 0 hI0, e01])
    obtain ⟨δ, hδ, hside⟩ := h.exists_side_eq d.1 b (i := i) (k := θ 0) (by rw [hθγ 0 hI0, h0])
    obtain ⟨ε, hε, hs⟩ := hs
    obtain ⟨ε', hε', he⟩ := he
    have h0' : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) ε ∧ s ∈ Ioo (0 : ℝ) 1 ∧ |θ s - θ 0| < δ := by
      filter_upwards [Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT (zero_lt_one' ℝ), nhdsWithin_le_nhds
        (hθ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (θ 0) hδ))] with s h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩
    have h1' : ∀ᶠ s in 𝓝[<] (1 : ℝ),
        s ∈ Ioo (1 - ε') 1 ∧ s ∈ Ioo (0 : ℝ) 1 ∧ |θ s - θ 0| < δ := by
      filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) - ε' < 1 by linarith),
        Ioo_mem_nhdsLT (zero_lt_one' ℝ), nhdsWithin_le_nhds
        (hθ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (θ 1) hδ))] with s h₁ h₂ h₃
      exact ⟨h₁, h₂, e01 ▸ h₃⟩
    obtain ⟨s, hsε, hs01, hsδ⟩ := h0'.exists
    obtain ⟨s', hs'ε, hs'01, hs'δ⟩ := h1'.exists
    obtain ⟨r, hr, hγs⟩ := hs s hsε
    obtain ⟨r', hr', hγs'⟩ := he s' hs'ε
    rw [hp] at hγs'
    have hpos : 0 < (θ s - θ 0) * (θ s' - θ 0) := by
      by_contra hle
      refine hivt s hs01 s' hs'01 (θ 0) (Or.inl rfl) ?_
      rw [mem_uIcc]
      rcases lt_or_gt_of_ne (hnot s hs01).1 with hlt | hlt
      · exact Or.inl ⟨hlt.le, le_of_not_gt fun hlt' => hle
          (mul_pos_of_neg_of_neg (sub_neg.2 hlt) (sub_neg.2 hlt'))⟩
      · exact Or.inr ⟨le_of_not_gt fun hlt' => hle (mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt')),
          hlt.le⟩
    have := hside _ _ hsδ hs'δ hpos d.2 (edge d).2 r r' hr hr'
      (by rw [hθγ s (Ioo_subset_Icc_self hs01), hγs])
      (by rw [hθγ s' (Ioo_subset_Icc_self hs'01), hγs'])
    exact h.edge_ne d (Prod.ext hp this.symm)
  -- so an inner point is strictly between them
  have hbetween : θ t ∈ Ioo (min (θ 0) (θ 1)) (max (θ 0) (θ 1)) := by
    obtain ⟨hn0, hn1⟩ := hnot t ht
    have key : ∀ x, x = θ 0 ∨ x = θ 1 → ∀ x', (x' = θ 0 ∨ x' = θ 1) → x ≠ x' →
        ¬ (x ∈ uIoo x' (θ t)) := by
      intro x hx x' hx' hxx hmem
      have hs' : ∃ a ∈ ({0, 1} : Set ℝ), θ a = x' := by
        rcases hx' with rfl | rfl
        exacts [⟨0, Or.inl rfl, rfl⟩, ⟨1, Or.inr rfl, rfl⟩]
      obtain ⟨a, ha, rfl⟩ := hs'
      obtain ⟨w, hw, rfl⟩ := intermediate_value_uIcc hθ.continuousOn (uIoo_subset_uIcc_self hmem)
      have hwa : w ≠ a := fun e' => hxx (e' ▸ rfl)
      have hw' : w ∈ Ioo (0 : ℝ) 1 := by
        rw [mem_uIcc] at hw
        rcases ha with rfl | rfl
        · rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
            exact ⟨lt_of_le_of_ne (by linarith [ht.1]) hwa.symm, by linarith [ht.2]⟩
        · rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
            exact ⟨by linarith [ht.1], lt_of_le_of_ne (by linarith [ht.2]) hwa⟩
      rcases hx with hx | hx
      exacts [(hnot w hw').1 hx, (hnot w hw').2 hx]
    rcases lt_or_gt_of_ne hne with h01 | h01
    · rw [min_eq_left h01.le, max_eq_right h01.le]
      refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
      · exact key (θ 0) (Or.inl rfl) (θ 1) (Or.inr rfl) hne
          (mem_uIoo_of_gt (lt_of_le_of_ne hle hn0) h01)
      · exact key (θ 1) (Or.inr rfl) (θ 0) (Or.inl rfl) hne.symm
          (mem_uIoo_of_lt h01 (lt_of_le_of_ne hle hn1.symm))
    · rw [min_eq_right h01.le, max_eq_left h01.le]
      refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
      · exact key (θ 1) (Or.inr rfl) (θ 0) (Or.inl rfl) hne.symm
          (mem_uIoo_of_gt (lt_of_le_of_ne hle hn1) h01)
      · exact key (θ 0) (Or.inl rfl) (θ 1) (Or.inr rfl) hne
          (mem_uIoo_of_lt h01 (lt_of_le_of_ne hle hn0.symm))
  have himg : Circle.exp '' Ioo (min (θ 0) (θ 1)) (max (θ 0) (θ 1)) ∈ 𝓝 (Circle.exp (θ t)) :=
    (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).mem_nhds (mem_image_of_mem _ hbetween)
  rw [← hθγ t (Ioo_subset_Icc_self ht), ← (h.isEmbedding b i).map_nhds_eq]
  refine mem_of_superset (image_mem_map himg) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨s, hs', rfl⟩ := intermediate_value_uIcc hθ.continuousOn
    (Ioo_subset_Icc_self hw : w ∈ uIcc (θ 0) (θ 1))
  rw [uIcc_of_le zero_le_one] at hs'
  exact ⟨s, hs', (hθγ s hs').symm⟩

/-- **An arc covers a beginning of its radius.** -/
theorem exists_radius_subset (h : ReadsCircles C edge circ pt c) {d : Fin m × ZMod 4}
    {γ : ℝ → Y} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = pt d.1)
    (hs : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      γ t = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y) ∈ γ '' Icc 0 1 := by
  obtain ⟨ε, hε, hs⟩ := hs
  obtain ⟨t₀, ht₀, hε₀, h1₀⟩ : ∃ t₀, 0 < t₀ ∧ t₀ < ε ∧ t₀ < 1 :=
    ⟨min ε 1 / 2, by linarith [lt_min hε one_pos],
      by linarith [min_le_left ε 1, lt_min hε one_pos],
      by linarith [min_le_right ε 1, lt_min hε one_pos]⟩
  choose! R hR hγR using hs
  have h00 : (0 : ℂ) ∈ (c d.1).target := by rw [h.target]; exact Metric.mem_ball_self one_pos
  let φ : Icc (0 : ℝ) t₀ → S := fun t => if ht : (t : ℝ) = 0 then (c d.1).symm 0
    else (c d.1).symm (R t * Complex.I ^ d.2.val)
  have hφval : ∀ t, (φ t : Y) = γ t := fun t => by
    by_cases ht : (t : ℝ) = 0
    · simp only [φ, dif_pos ht, ht, h0, h.centre]
    · simp only [φ, dif_neg ht]
      exact (hγR _ ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2.trans_lt hε₀⟩).symm
  have hφ : Continuous φ := continuous_induced_rng.2
    ((hγ.comp_continuous continuous_subtype_val fun t : Icc (0 : ℝ) t₀ =>
      ⟨t.2.1, t.2.2.trans h1₀.le⟩).congr fun t => (hφval t).symm)
  have hmem : ∀ t, φ t ∈ (c d.1).source := fun t => by
    by_cases ht : (t : ℝ) = 0
    · simp only [φ, dif_pos ht]
      exact (c d.1).map_target h00
    · simp only [φ, dif_neg ht]
      refine (c d.1).map_target (h.target d.1 ▸ ray_mem_ball (hR _ ?_) d.2)
      exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2.trans_lt hε₀⟩
  have hρ : Continuous fun t => ‖c d.1 (φ t)‖ :=
    ((c d.1).continuousOn.comp_continuous hφ hmem).norm
  refine ⟨R t₀, (hR t₀ ⟨ht₀, hε₀⟩).1, fun r hr => ?_⟩
  have : PreconnectedSpace (Icc (0 : ℝ) t₀) := isPreconnected_iff_preconnectedSpace.1
    isPreconnected_Icc
  have hz : ∀ t : Icc (0 : ℝ) t₀, (t : ℝ) ≠ 0 →
      c d.1 (φ t) = R t * Complex.I ^ d.2.val := fun t ht => by
    simp only [φ, dif_neg ht]
    exact (c d.1).right_inv (h.target d.1 ▸ ray_mem_ball
      (hR _ ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2.trans_lt hε₀⟩) d.2)
  obtain ⟨t, ht⟩ := intermediate_value_univ (⟨0, le_rfl, ht₀.le⟩ : Icc (0 : ℝ) t₀)
    ⟨t₀, ht₀.le, le_rfl⟩ hρ (show r ∈ Icc _ _ from ⟨by
      simp only [φ, dif_pos, (c d.1).right_inv h00, norm_zero]
      exact hr.1.le, by
      rw [hz ⟨t₀, ht₀.le, le_rfl⟩ ht₀.ne']
      simpa [abs_of_pos (hR t₀ ⟨ht₀, hε₀⟩).1] using hr.2.le⟩)
  have ht0 : (t : ℝ) ≠ 0 := fun e => by
    simp only [φ, dif_pos e, (c d.1).right_inv h00, norm_zero] at ht
    linarith [hr.1]
  have htI : (t : ℝ) ∈ Ioo 0 ε := ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), t.2.2.trans_lt hε₀⟩
  simp only [hz t ht0, norm_mul, Complex.norm_real, norm_pow, Complex.norm_I, one_pow, mul_one,
    Real.norm_eq_abs, abs_of_pos (hR _ htI).1] at ht
  exact ⟨t, ⟨t.2.1, t.2.2.trans h1₀.le⟩, by rw [← ht]; exact hγR _ htI⟩

/-- **Going straight on reaches every crossing of a circle.** -/
theorem isDartCode [T2Space Y] (h : ReadsCircles C edge circ pt c) :
    CodeDarts.IsDartCode edge circ := by
  classical
  choose γ hγ hγ0 hγ1 hin hs he using h.exists_arc
  have hcol : ∀ d, CodeDarts.endColour (edge d) = CodeDarts.endColour d := fun d =>
    (h.arc_circle (hγ d) (hγ0 d) (hγ1 d) (hin d) (hs d) (he d)).1
  have hcirc : ∀ d, circ ((edge d).1, CodeDarts.endColour d) = circ (d.1, CodeDarts.endColour d) :=
    fun d => (h.arc_circle (hγ d) (hγ0 d) (hγ1 d) (hin d) (hs d) (he d)).2.1
  refine ⟨h.edge_edge, h.edge_ne, hcol, hcirc, fun d q hq => ?_⟩
  set st : Fin m × ZMod 4 → Fin m × ZMod 4 := fun e => ((edge e).1, (edge e).2 + 2)
  set b := CodeDarts.endColour d
  set i := circ (d.1, b)
  have h22 : ∀ j : ZMod 4, j + 2 + 2 = j := by decide
  have hst : Injective st := fun e e' hee => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hee
    rw [← h.edge_edge e, ← h.edge_edge e',
      show edge e = edge e' from Prod.ext h1 (add_right_cancel h2)]
  set O : Set (Fin m × ZMod 4) := {e | ∃ k : ℕ, st^[k] d = e}
  have hOst : ∀ e ∈ O, ∃ e' ∈ O, st e' = e := by
    rintro e ⟨k, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, minimalPeriod st d = n + 1 := ⟨minimalPeriod st d - 1,
      (Nat.succ_pred_eq_of_pos (minimalPeriod_pos_of_mem_periodicPts
        (hst.mem_periodicPts d))).symm⟩
    refine ⟨st^[k + n] d, ⟨k + n, rfl⟩, ?_⟩
    rw [← iterate_succ_apply' st (k + n) d, Nat.succ_eq_add_one, add_assoc, ← hn,
      iterate_add_apply, iterate_minimalPeriod]
  have hOcol : ∀ e ∈ O, CodeDarts.endColour e = b ∧ circ (e.1, b) = i := by
    rintro e ⟨k, rfl⟩
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [← ih.1, ← hcol (st^[k] d)]
        exact (by decide : ∀ j : ZMod 4, decide (j + 2 = 1 ∨ j + 2 = 3) = decide (j = 1 ∨ j = 3)) _
      · have := hcirc (st^[k] d)
        rw [ih.1] at this
        exact this.trans ih.2
  set A : Set (Fin m × ZMod 4) := O ∪ edge '' O
  have hAcol : ∀ e ∈ A, CodeDarts.endColour e = b ∧ circ (e.1, b) = i := by
    rintro e (he' | ⟨e, he', rfl⟩)
    · exact hOcol e he'
    · obtain ⟨h1, h2⟩ := hOcol e he'
      exact ⟨(hcol e).trans h1, by rw [← h1, hcirc e, h1, h2]⟩
  set U : Set Y := ⋃ e ∈ A, γ e '' Icc 0 1
  have hU : IsClosed U := A.toFinite.isClosed_biUnion fun e _ =>
    (isCompact_Icc.image_of_continuousOn (hγ e)).isClosed
  -- the crossings met by the arcs are met by the orbit
  have hvert : ∀ e ∈ A, (∃ o ∈ O, o.1 = e.1) ∧ ∃ o ∈ O, o.1 = (edge e).1 := by
    rintro e (he' | ⟨e, ⟨k, rfl⟩, rfl⟩)
    · exact ⟨⟨e, he', rfl⟩, st e,
        he'.elim fun k hk => ⟨k + 1, by rw [iterate_succ_apply', hk]⟩, rfl⟩
    · exact ⟨⟨st (st^[k] d), ⟨k + 1, iterate_succ_apply' _ _ _⟩, rfl⟩,
        st^[k] d, ⟨k, rfl⟩, by rw [h.edge_edge]⟩
  have hopen : ∀ y ∈ U, U ∈ 𝓝[range (C b i)] y := by
    intro y hy
    obtain ⟨e, he', t, ht, rfl⟩ := mem_iUnion₂.1 hy
    by_cases hcr : γ e t ∈ range pt
    · obtain ⟨p, hp⟩ := hcr
      obtain ⟨o, hoO, hop⟩ : ∃ o ∈ O, o.1 = p := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [hγ0] at hp
          exact h.pt_injective hp ▸ (hvert e he').1
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rw [hγ1] at hp
          exact h.pt_injective hp ▸ (hvert e he').2
        exact absurd ⟨p, hp⟩ (hin e t ⟨ht0, ht1⟩).2
      subst hop
      obtain ⟨o', ho', ho'o⟩ := hOst o hoO
      have hopp : edge o' = (o.1, o.2 + 2) := by
        rw [← ho'o]
        exact Prod.ext rfl (h22 _).symm
      have hoppA : (o.1, o.2 + 2) ∈ A := Or.inr ⟨o', ho', hopp⟩
      obtain ⟨r₁, hr₁, hsub₁⟩ := h.exists_radius_subset (hγ o) (hγ0 o) (hs o)
      obtain ⟨r₂, hr₂, hsub₂⟩ := h.exists_radius_subset (hγ (o.1, o.2 + 2))
        (hγ0 (o.1, o.2 + 2)) (hs (o.1, o.2 + 2))
      have h00 : (0 : ℂ) ∈ (c o.1).target := by
        rw [h.target]; exact Metric.mem_ball_self one_pos
      obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 ((c o.1).isOpen_inter_preimage
        (Metric.isOpen_ball (x := (0 : ℂ)) (ε := min r₁ r₂)))
      have hpW : γ e t ∈ W := by
        rw [← hp, ← h.centre]
        have : (c o.1).symm 0 ∈ (c o.1).source ∩ c o.1 ⁻¹' Metric.ball 0 (min r₁ r₂) :=
          ⟨(c o.1).map_target h00, by simp [(c o.1).right_inv h00, hr₁, hr₂]⟩
        rw [← hW] at this
        exact this
      refine mem_nhdsWithin.2 ⟨W, hWo, hpW, ?_⟩
      rintro y ⟨hyW, hyC⟩
      obtain ⟨hys, hyball⟩ : (⟨y, h.subset b i hyC⟩ : S) ∈
          (c o.1).source ∩ c o.1 ⁻¹' Metric.ball 0 (min r₁ r₂) := by
        rw [← hW]; exact hyW
      set z := c o.1 ⟨y, h.subset b i hyC⟩
      have hyz : (((c o.1).symm z : S) : Y) = y := congrArg Subtype.val ((c o.1).left_inv hys)
      by_cases hz0 : z = 0
      · refine mem_iUnion₂.2 ⟨o, Or.inl hoO, 0, left_mem_Icc.2 zero_le_one, ?_⟩
        rw [hγ0, ← hyz, hz0, h.centre]
      · obtain ⟨j, r, hr, hjb, hzr⟩ := exists_ray o.1 hz0
          ((h.axis o.1 z (h.target o.1 ▸ (c o.1).map_source hys) b).1 ⟨i, hyz.symm ▸ hyC⟩)
        have hrlt : r < min r₁ r₂ := by
          simpa [z, hzr, abs_of_pos hr] using hyball
        have hj2 : ∀ j k : ZMod 4, decide (j = 1 ∨ j = 3) = decide (k = 1 ∨ k = 3) →
            j = k ∨ j = k + 2 := by decide
        rcases hj2 j o.2 (hjb.trans (hOcol o hoO).1.symm) with rfl | rfl
        · refine mem_iUnion₂.2 ⟨o, Or.inl hoO, ?_⟩
          rw [← hyz, hzr]
          exact hsub₁ r ⟨hr, hrlt.trans_le (min_le_left _ _)⟩
        · refine mem_iUnion₂.2 ⟨_, hoppA, ?_⟩
          rw [← hyz, hzr]
          exact hsub₂ r ⟨hr, hrlt.trans_le (min_le_right _ _)⟩
    · have ht' : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 fun e' => hcr ⟨e.1, by rw [← e', hγ0]⟩,
          lt_of_le_of_ne ht.2 fun e' => hcr ⟨(edge e).1, by rw [e', hγ1]⟩⟩
      have := h.arc_mem_nhdsWithin (hγ e) (hγ0 e) (hγ1 e) (hin e) (hs e) (he e) ht'
      rw [(hAcol e he').1, (hAcol e he').2] at this
      exact mem_of_superset this (subset_biUnion_of_mem (u := fun e => γ e '' Icc 0 1) he')
  have hemb := h.isEmbedding b i
  have hclopen : IsClopen (C b i ⁻¹' U) := ⟨hU.preimage hemb.continuous,
    isOpen_iff_mem_nhds.2 fun u hu => by
      have := hopen _ hu
      rw [← hemb.map_nhds_eq] at this
      exact this⟩
  obtain ⟨u₀, hu₀⟩ : pt d.1 ∈ range (C b i) := h.pt_mem d.1 b
  have hne : (C b i ⁻¹' U).Nonempty :=
    ⟨u₀, mem_iUnion₂.2 ⟨d, Or.inl ⟨0, rfl⟩, 0, left_mem_Icc.2 zero_le_one, by rw [hγ0, hu₀]⟩⟩
  obtain ⟨u, hu⟩ : pt q ∈ range (C b i) := hq ▸ h.pt_mem q b
  have huU : pt q ∈ U := hu ▸ (hclopen.eq_univ hne ▸ mem_univ u : u ∈ C b i ⁻¹' U)
  obtain ⟨e, he', t, ht, hqt⟩ := mem_iUnion₂.1 huU
  obtain ⟨o, ⟨k, hk⟩, ho⟩ : ∃ o ∈ O, o.1 = q := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hγ0] at hqt
      exact h.pt_injective hqt ▸ (hvert e he').1
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [hγ1] at hqt
      exact h.pt_injective hqt ▸ (hvert e he').2
    exact absurd ⟨q, hqt.symm⟩ (hin e t ⟨ht0, ht1⟩).2
  exact ⟨k, by rw [hk, ho]⟩

end ReadsCircles

/-- **The code of a Heegaard diagram is a dart code.** -/
theorem isDartCode_of_isHeegaardDiagram [T2Space Y] {H₁ H₂ : Set Y} {a b : Fin g → Circle → Y}
    {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} (hdiag : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P) :
    CodeDarts.IsDartCode edge circ := by
  obtain ⟨pt, c, ⟨hinj, hpt⟩, hon, hchart, -, hedge, -⟩ := hcode
  have hr : ∀ (f : Fin g → Circle → Y) y, y ∈ range (uncurry f) ↔ ∃ i, y ∈ range (f i) :=
    fun f y => by simp only [mem_range, Prod.exists, uncurry_apply_pair]
  refine ReadsCircles.isDartCode (C := fun e => bif e then b else a) (pt := pt) (c := c)
    ⟨?_, ?_, ?_, hinj, fun y hy => ?_, fun p e => ?_, fun p => (hchart p).1,
      fun p => (hchart p).2.1, fun p z hz e => ?_, fun d => (hedge d).1, fun d => (hedge d).2.1,
      fun d => ?_⟩
  · intro e; cases e
    exacts [hdiag.lower_isEmbedding, hdiag.upper_isEmbedding]
  · intro e; cases e
    exacts [hdiag.lower_subset, hdiag.upper_subset]
  · intro e; cases e
    exacts [hdiag.lower_disjoint, hdiag.upper_disjoint]
  · exact (hpt y).2 ⟨(hr a y).2 (hy false), (hr b y).2 (hy true)⟩
  · obtain ⟨⟨u, hu⟩, v, hv⟩ := hon p
    cases e
    exacts [⟨u, hu⟩, ⟨v, hv⟩]
  · cases e
    · exact (hr a _).symm.trans ((hchart p).2.2 z hz).1
    · exact (hr b _).symm.trans ((hchart p).2.2 z hz).2
  · obtain ⟨h, hh, h0, h1, harc, hs, he, -⟩ := (hedge d).2.2
    refine ⟨fun t => h t 0, hh.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
      fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩, h0, h1, fun t ht => ⟨?_, (harc t ht).2⟩, hs, he⟩
    rcases (harc t ht).1 with h' | h'
    exacts [⟨false, (hr a _).1 h'⟩, ⟨true, (hr b _).1 h'⟩]

end FloerAnalysis.BDC
