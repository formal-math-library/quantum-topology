/-
The pairing of the chords of gaps in the faces.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.FaceCycles
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.HeldGaps
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Planarity

/-!
# Pairs of gaps

On the rim of a face the end of the chord of a gap is next to the end of the chord of a further
gap of the same region.  By planarity the two other ends are in one face and next to each other
there, whatever the charts of the two faces, so every gap has one gap across for both ends.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.IsPaired`: ends of two chords next to each other in a face.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsPaired.other`: the other ends are next to each other.
* `SkeinStructure.Guts.DiscSystem.exists_gapPairing`: the pairing of the gaps.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {φ ψ : ℂ → X} {F G : Set X} {Φ : Set (Set X)} {q q' q'' : D.gaps} {e e' e'' : Bool}

variable (D) in
/-- Ends of the chords of two gaps of one region are next to each other in the chart of a
face. -/
def IsPaired (φ : ℂ → X) (q : D.gaps) (e : Bool) (q' : D.gaps) (e' : Bool) : Prop :=
  D.gapRegion q' = D.gapRegion q ∧ ∃ a b : Circle, φ a = D.gapSide q 1 (endPoint e) ∧
    φ b = D.gapSide q' 1 (endPoint e') ∧ D.Adjacent φ (D.gapRegion q) 1 a b

/-- The region of a gap is a region. -/
theorem gapRegion_mem_regions (q : D.gaps) : D.gapRegion q ∈ D.regions :=
  ⟨q.1.1, q.1.2.1, q.2.1, rfl⟩

/-- The face at an end of the chord of a gap is one of the faces of its region. -/
theorem face_gapSide_mem (hD : D.IsPrime) (q : D.gaps) (e : Bool) :
    D.face (D.gapSide q 1 (endPoint e)) ∈ D.gapRegion q ∧
      D.gapSide q 1 (endPoint e) ∈ D.face (D.gapSide q 1 (endPoint e)) := by
  obtain ⟨x, hx, -, hxF⟩ := exists_edge_gapSide hD q e
  refine ⟨⟨x, hx, hxF⟩, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ?_)⟩
  exact ⟨_, hxF.subset (side_mem_edgeFace x.1 q.1.1.2 x.2)⟩

/-- A face of a region that holds an end of a chord is the face at that end. -/
theorem eq_face_of_gapSide_mem (hF : F ∈ D.gapRegion q)
    (h : D.gapSide q 1 (endPoint e) ∈ F) : F = D.face (D.gapSide q 1 (endPoint e)) := by
  obtain ⟨x, -, rfl⟩ := hF
  exact connectedComponentIn_eq h

/-- The ends of the chords of the gaps are different. -/
theorem gapSide_endPoint_inj (hX : IsPared P) (hD : D.IsPrime) {t : ℝ} (ht : |t| ≤ 1)
    (h : D.gapSide q t (endPoint e) = D.gapSide q' t (endPoint e')) : q' = q ∧ e' = e := by
  obtain ⟨hw, hp⟩ := side_inj h
  have hq : q' = q := by
    refine Subtype.ext (Prod.ext hw.symm ?_)
    by_contra hne
    exact disjoint_gapPoint hX hD (Prod.ext_iff.1 hw).1.symm ht ht
      (fun h => hne (congrArg Prod.fst h)) _ _ hp
  subst hq
  refine ⟨rfl, ?_⟩
  obtain ⟨hn, hne, -⟩ := cellNext_spec hD q'.2.1.1 q'.1.2.2
  have key : D.gapPoint q' t 0 ≠ D.gapPoint q' t 1 := fun he => by
    rw [gapPoint_zero, gapPoint_one hD] at he
    exact hne (cellPoint_inj hD q'.2.1.1 q'.2.2.1 hn ht abs_one.le (by simp) he).1.symm
  cases e <;> cases e' <;> first | rfl | exact absurd hp key | exact absurd hp key.symm

/-- The side of a point of an interval is the side of its member. -/
theorem side_eq_of_mem_memberArc {p : D.Member Φ} {t : ℝ} {u : Circle}
    (hu : u ∈ D.memberArc φ p t) {i : Fin m} {b : Bool} {z : closedBall (0 : ℂ) 1}
    (h : φ u = D.side i b z) : p.1.1 = (i, b) := by
  obtain ⟨x, hx, r, -, hx'⟩ := hu
  rw [← (side_inj (hx'.symm.trans h)).1, p.2.1.2 x hx]

/-- The middle point of an interval is not an end of one. -/
theorem not_isMemberEnd_of_mid (hD : D.IsPrime) {p p' : D.Member Φ} {x : Σ i, Fin (D.sides i)}
    (hx : x ∈ p.1.2) {u : Circle} (hu : φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0)) :
    ¬ D.IsMemberEnd φ p' 1 u := by
  intro he
  obtain rfl : p = p' := by
    by_contra hne
    exact disjoint_left.1 (disjoint_memberArc (φ := φ) hD hne (t := 1) (t' := 1))
      ⟨x, hx, 0, by simp, hu⟩ he.mem
  obtain ⟨y, hy, r, hr, hy'⟩ := he
  obtain ⟨-, he⟩ := side_inj (hu.symm.trans hy')
  have := (cellPoint_inj hD p.2.1.1 hx hy abs_one.le (by simp)
    (by rcases hr with rfl | rfl <;> simp) he).2
  rcases hr with rfl | rfl <;> norm_num at this

/-- **Next to an end of a chord is an end of a chord of the same region on another side.** -/
theorem exists_isPaired (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hD : D.IsPrime)
    (h2 : D.HasTwoSides) (hφ : D.IsFaceChart φ F) (hF : F ∈ D.gapRegion q)
    (h : D.gapSide q 1 (endPoint e) ∈ F) : ∃ q' e', D.IsPaired φ q e q' e' := by
  have hΦ := gapRegion_mem_regions q
  obtain ⟨a, ha⟩ := hφ.exists_circle _ _ _ h
  have hga : D.IsGapEnd φ (D.gapRegion q) 1 a := ⟨q, e, rfl, ha⟩
  obtain ⟨p, hp⟩ := hga.isMemberEnd hD
  obtain ⟨b, hb, -⟩ := existsUnique_adjacent hX hD hΦ hF hφ abs_one.le hp
  obtain ⟨p', hp'⟩ := hb.2.2.1
  by_cases hgb : D.IsGapEnd φ (D.gapRegion q) 1 b
  · obtain ⟨q', e', hq', hb'⟩ := hgb
    exact ⟨q', e', hq', a, b, ha, hb', hb⟩
  · obtain ⟨c, hc, hgc, -⟩ :=
      exists_adjacent_of_not_isGapEnd hX hP hD h2 hF hφ abs_one.le hp' hgb
    obtain rfl := (existsUnique_adjacent hX hD hΦ hF hφ abs_one.le hp').unique hb.symm hc
    exact absurd hga hgc

/-- The end next to an end of a chord is unique. -/
theorem IsPaired.unique (hX : IsPared P) (hD : D.IsPrime) (hφ : D.IsFaceChart φ F)
    (hF : F ∈ D.gapRegion q) (h : D.IsPaired φ q e q' e') (h' : D.IsPaired φ q e q'' e'') :
    q'' = q' ∧ e'' = e' := by
  obtain ⟨-, a, b, ha, hb, hab⟩ := h
  obtain ⟨-, a', b', ha', hb', hab'⟩ := h'
  obtain rfl := hφ.eq_of_eq (ha'.trans ha.symm)
  obtain ⟨p, hp⟩ := hab.2.1
  obtain rfl := (existsUnique_adjacent hX hD (gapRegion_mem_regions q) hF hφ abs_one.le hp).unique
    hab hab'
  exact gapSide_endPoint_inj hX hD abs_one.le (hb.symm.trans hb')

/-- Being paired is symmetric. -/
theorem IsPaired.symm (h : D.IsPaired φ q e q' e') : D.IsPaired φ q' e' q e := by
  obtain ⟨hq, a, b, ha, hb, hab⟩ := h
  exact ⟨hq.symm, b, a, hb, ha, hq.symm ▸ hab.symm⟩

/-- Paired ends are in the face. -/
theorem IsPaired.mem (h : D.IsPaired φ q e q' e') (hφ : D.IsFaceChart φ F) :
    D.gapSide q 1 (endPoint e) ∈ F ∧ D.gapSide q' 1 (endPoint e') ∈ F := by
  obtain ⟨-, a, b, ha, hb, -⟩ := h
  exact ⟨ha ▸ hφ.mem a, hb ▸ hφ.mem b⟩

/-- Paired gaps are on different sides. -/
theorem IsPaired.side_ne (hX : IsPared P) (hD : D.IsPrime) (hφ : D.IsFaceChart φ F)
    (hF : F ∈ D.gapRegion q) (h : D.IsPaired φ q e q' e') : q'.1.1 ≠ q.1.1 := by
  intro hs
  obtain ⟨-, a, b, ha, hb, hab⟩ := h
  obtain ⟨p, hp⟩ := hab.2.1
  obtain ⟨p', hp'⟩ := hab.2.2.1
  have hpp : p'.1.1 = p.1.1 := by
    rw [side_eq_of_mem_memberArc hp.mem ha, side_eq_of_mem_memberArc hp'.mem hb]
    exact hs
  obtain ⟨⟨w, V⟩, hV, hVΦ⟩ := p
  obtain ⟨⟨w', V'⟩, hV', hVΦ'⟩ := p'
  simp only at hpp
  subst hpp
  obtain rfl := eq_of_cellFaces_eq hD hV hV' (hVΦ.trans hVΦ'.symm)
  exact ne_of_adjacent hX hD (gapRegion_mem_regions q) hF hφ abs_one.le hp hp' hab rfl

/-- **A straight segment between two points of the rim of a face joins them in the face, off the
sides except at its ends.** -/
theorem IsFaceChart.segment_spec (hX : IsPared P) (hφ : D.IsFaceChart φ F) (u v : Circle) :
    φ '' segment ℝ (u : ℂ) v ⊆ F ∧ IsClosed (φ '' segment ℝ (u : ℂ) v) ∧
      IsPreconnected (φ '' segment ℝ (u : ℂ) v) ∧ φ u ∈ φ '' segment ℝ (u : ℂ) v ∧
      φ v ∈ φ '' segment ℝ (u : ℂ) v ∧ ∀ i b z, D.side i b z ∈ φ '' segment ℝ (u : ℂ) v →
        D.side i b z = φ u ∨ D.side i b z = φ v := by
  have := hX.t2Space
  have hball : segment ℝ (u : ℂ) v ⊆ closedBall 0 1 := (convex_closedBall 0 1).segment_subset
    (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
    (mem_closedBall_zero_iff.2 (Circle.norm_coe v).le)
  refine ⟨(image_mono hball).trans hφ.image_eq.subset, ?_,
    (convex_segment _ _).isPreconnected.image _ (hφ.continuousOn.mono hball),
    mem_image_of_mem φ (left_mem_segment ℝ _ _), mem_image_of_mem φ (right_mem_segment ℝ _ _),
    fun i b z hz => ?_⟩
  · refine (IsCompact.image_of_continuousOn ?_ (hφ.continuousOn.mono hball)).isClosed
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  · obtain ⟨y, hy, hyz⟩ := hz
    rw [← hyz]
    have hy1 : ‖y‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 (hball hy))
      (not_lt.1 fun hlt => hφ.ne_side y (mem_ball_zero_iff.2 hlt) i b z hyz)
    rcases eq_or_eq_of_mem_chordSet (u := ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩)
      (v := ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩) (z := ⟨y, hball hy⟩) hy hy1
      with he | he
    exacts [Or.inl (congrArg φ (congrArg Subtype.val he)),
      Or.inr (congrArg φ (congrArg Subtype.val he))]

/-- **A segment between middle points of intervals misses that between adjacent ends.** -/
theorem exists_midsJoin (hX : IsPared P) (hD : D.IsPrime) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) {a b : Circle} (h : D.Adjacent φ Φ 1 a b) (p p' : D.Member Φ)
    {x x' : Σ i, Fin (D.sides i)} (hx : x ∈ p.1.2) (hx' : x' ∈ p'.1.2)
    (hxF : D.edgeFace x.1 p.1.1.2 x.2 = F) (hx'F : D.edgeFace x'.1 p'.1.1.2 x'.2 = F) :
    ∃ K ⊆ F, IsClosed K ∧ IsPreconnected K ∧ Disjoint K (φ '' segment ℝ (a : ℂ) b) ∧
      D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) ∈ K ∧
      D.side x'.1 p'.1.1.2 (D.cellPoint p'.1.2 x' 1 0) ∈ K ∧
      ∀ i b z, D.side i b z ∈ K → D.side i b z = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) ∨
        D.side i b z = D.side x'.1 p'.1.1.2 (D.cellPoint p'.1.2 x' 1 0) := by
  obtain ⟨α, β, hαβ, hβ, hpair, hd⟩ := exists_gapArc hX hD hΦ hF hφ abs_one.le h
  set L := chordMap (Circle.exp α : ℂ) (Circle.exp β) with hL
  have hne : (Circle.exp α : ℂ) ≠ Circle.exp β := fun he =>
    hαβ.ne (circleExp_inj (Circle.ext he) (abs_lt.2 ⟨by linarith, by linarith [Real.pi_pos]⟩))
  have hpos : ∀ (p : D.Member Φ) (x : Σ i, Fin (D.sides i)), x ∈ p.1.2 →
      D.edgeFace x.1 p.1.1.2 x.2 = F →
      ∃ u : Circle, φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) ∧ 0 < L u := by
    intro p x hx hxF
    obtain ⟨u, hu⟩ := exists_chart_eq hD hφ p abs_one.le hx hxF (r := 0) (by simp)
    have hend : ∀ c : Circle, c ∈ ({Circle.exp α, Circle.exp β} : Set Circle) →
        ∃ p : D.Member Φ, D.IsMemberEnd φ p 1 c := fun c hc => by
      rw [hpair] at hc
      rcases hc with rfl | rfl
      exacts [h.2.1, h.2.2.1]
    refine ⟨u, hu, chordMap_pos_of_memberArc abs_one.le abs_one.le le_rfl hαβ hβ hd
      ⟨x, hx, 0, by simp, hu⟩ (fun he => ?_) (fun he => ?_)⟩
    · obtain ⟨p', hp'⟩ := hend u (Or.inl he)
      exact not_isMemberEnd_of_mid hD hx hu hp'
    · obtain ⟨p', hp'⟩ := hend u (Or.inr he)
      exact not_isMemberEnd_of_mid hD hx hu hp'
  obtain ⟨u, hu, hu0⟩ := hpos p x hx hxF
  obtain ⟨v, hv, hv0⟩ := hpos p' x' hx' hx'F
  have hball : segment ℝ (u : ℂ) v ⊆ closedBall 0 1 := (convex_closedBall 0 1).segment_subset
    (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
    (mem_closedBall_zero_iff.2 (Circle.norm_coe v).le)
  obtain ⟨hKF, hKc, hKp, huK, hvK, hKs⟩ := hφ.segment_spec hX u v
  refine ⟨_, hKF, hKc, hKp, ?_, hu ▸ huK, hv ▸ hvK, hu ▸ hv ▸ hKs⟩
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  have hab : y' ∈ segment ℝ (Circle.exp α : ℂ) (Circle.exp β) := by
    rcases pair_eq_pair_iff.1 hpair with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    exacts [hy', segment_symm ℝ (a : ℂ) b ▸ hy']
  have h0 : L y' = 0 :=
    ((setOf_chordMap_eq_zero (Circle.norm_coe _) (Circle.norm_coe _) hne).ge hab).2
  have hy0 : 0 < L y := ((convex_Ioi (0 : ℝ)).affine_preimage L).segment_subset hu0 hv0 hy
  obtain rfl : y' = y := hφ.injOn ((convex_closedBall 0 1).segment_subset
    (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
    (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) hy') (hball hy) he
  exact hy0.ne' h0

/-- **An open arc between ends of intervals without middle point meets no interval.** -/
theorem disjoint_memberArc_of_no_mid (hX : IsPared P) (hD : D.IsPrime) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) {α β : ℝ} (hαβ : α < β) (hβ : β < α + 2 * π)
    (hα : ∃ p : D.Member Φ, D.IsMemberEnd φ p 1 (Circle.exp α))
    (hβ' : ∃ p : D.Member Φ, D.IsMemberEnd φ p 1 (Circle.exp β))
    (hmid : ∀ (p : D.Member Φ), ∀ x ∈ p.1.2, ∀ u : Circle,
      φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) → u ∉ Circle.exp '' Ioo α β)
    (p : D.Member Φ) : Disjoint (Circle.exp '' Ioo α β) (D.memberArc φ p 1) := by
  rw [disjoint_left]
  intro u hu hup
  obtain ⟨x, hx, -, hxF, -⟩ := exists_memberEdge hD p hF
  obtain ⟨w, hw⟩ := exists_chart_eq hD hφ p abs_one.le hx hxF (r := 0) (by simp)
  obtain ⟨γ, hγ, hrange, hends⟩ := exists_memberPath hX hD hφ hF p abs_one.le
  obtain ⟨s₀, rfl⟩ := hrange ▸ hup
  obtain ⟨s₁, rfl⟩ : w ∈ range γ := hrange ▸ ⟨x, hx, 0, by simp, hw⟩
  set L := chordMap (Circle.exp α : ℂ) (Circle.exp β)
  have hzero : ∀ c : Circle, L c = 0 → ∃ p : D.Member Φ, D.IsMemberEnd φ p 1 c := fun c hc => by
    obtain ⟨r, ⟨hr₁, hr₂⟩, rfl⟩ : c ∈ Circle.exp '' Icc α β := by
      by_contra hno
      exact (ne_of_gt ((chordMap_exp_pos_iff hαβ hβ).2 hno)) hc
    rcases hr₁.eq_or_lt with rfl | h₁
    · exact hα
    rcases hr₂.eq_or_lt with rfl | h₂
    · exact hβ'
    exact absurd hc ((chordMap_exp_neg_iff hαβ hβ h₁.le (by linarith)).2 ⟨h₁, h₂⟩).ne
  have h₀ : L (γ s₀) < 0 :=
    not_le.1 fun hle => (chordMap_exp_nonneg_iff hαβ hβ).1 hle hu
  have h₁ : 0 < L (γ s₁) := by
    refine lt_of_le_of_ne ((chordMap_exp_nonneg_iff hαβ hβ).2 (hmid p x hx _ hw)) fun he => ?_
    obtain ⟨p', hp'⟩ := hzero _ he.symm
    exact not_isMemberEnd_of_mid hD hx hw hp'
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (a := s₀) (b := s₁) (f := fun s => L (γ s))
    ((continuous_chordMap _ _).comp (continuous_subtype_val.comp γ.continuous)).continuousOn
    (show (0 : ℝ) ∈ uIcc (L (γ s₀)) (L (γ s₁)) from mem_uIcc_of_le h₀.le h₁.le)
  simp only at hs0
  obtain ⟨p', hp'⟩ := hzero _ hs0
  obtain rfl : p' = p := by
    by_contra hne
    exact disjoint_left.1 (disjoint_memberArc (φ := φ) hD hne (t := 1) (t' := 1)) hp'.mem
      (hrange ▸ mem_range_self s)
  have hs₀ : s ≠ s₀ := by rintro rfl; linarith
  have hs₁ : s ≠ s₁ := by rintro rfl; linarith
  have hs' : (0 : I) < s ∧ s < 1 := by
    rcases mem_uIcc.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [⟨unitInterval.nonneg'.trans_lt (h.lt_of_ne hs₀.symm),
        (h'.lt_of_ne hs₁).trans_le unitInterval.le_one'⟩,
      ⟨unitInterval.nonneg'.trans_lt (h.lt_of_ne hs₁.symm),
        (h'.lt_of_ne hs₀).trans_le unitInterval.le_one'⟩]
  rcases (hends _).1 hp' with he | he
  exacts [hs'.1.ne' (hγ he), hs'.2.ne (hγ he)]

/-- An arc without middle point makes its ends adjacent. -/
theorem adjacent_of_no_mid (hX : IsPared P) (hD : D.IsPrime) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) {α β : ℝ} (hαβ : α < β) (hβ : β < α + 2 * π)
    (hα : ∃ p : D.Member Φ, D.IsMemberEnd φ p 1 (Circle.exp α))
    (hβ' : ∃ p : D.Member Φ, D.IsMemberEnd φ p 1 (Circle.exp β))
    (hmid : ∀ (p : D.Member Φ), ∀ x ∈ p.1.2, ∀ u : Circle,
      φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) → u ∉ Circle.exp '' Ioo α β) :
    D.Adjacent φ Φ 1 (Circle.exp α) (Circle.exp β) := by
  refine ⟨fun he => hαβ.ne
      (circleExp_inj he (abs_lt.2 ⟨by linarith, by linarith [Real.pi_pos]⟩)), hα, hβ',
    Circle.exp '' Icc α β, isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn,
    mem_image_of_mem _ (left_mem_Icc.2 hαβ.le), mem_image_of_mem _ (right_mem_Icc.2 hαβ.le),
    fun p => ?_⟩
  rintro _ ⟨⟨r, ⟨hr₁, hr₂⟩, rfl⟩, hp⟩
  rcases hr₁.eq_or_lt with rfl | h₁
  · exact Or.inl rfl
  rcases hr₂.eq_or_lt with rfl | h₂
  · exact Or.inr rfl
  exact absurd hp (disjoint_left.1 (disjoint_memberArc_of_no_mid hX hD hF hφ hαβ hβ hα hβ' hmid p)
    ⟨r, ⟨h₁, h₂⟩, rfl⟩)

/-- **The other ends of paired chords are paired, whatever the charts.** -/
theorem IsPaired.other (hX : IsPared P) (hD : D.IsPrime) (hφ : D.IsFaceChart φ F)
    (hF : F ∈ D.gapRegion q) (hψ : D.IsFaceChart ψ G) (hG : G ∈ D.gapRegion q)
    (hqG : D.gapSide q 1 (endPoint !e) ∈ G) (h : D.IsPaired φ q e q' e') :
    D.IsPaired ψ q (!e) q' (!e') := by
  have hne := h.side_ne hX hD hφ hF
  have hFe := eq_face_of_gapSide_mem hF (h.mem hφ).1
  have hGe := eq_face_of_gapSide_mem hG hqG
  obtain ⟨hq, a, b, ha, hb, hab⟩ := h
  have hΦ := gapRegion_mem_regions q
  set S := φ '' segment ℝ (a : ℂ) b
  obtain ⟨hSF, hSc, hSp, haS, hbS, hSs⟩ := hφ.segment_spec hX a b
  replace hSF := hSF.trans hFe.subset
  rw [ha] at haS hSs
  rw [hb] at hbS hSs
  have hK : ∀ (p p' : D.Member (D.gapRegion q)) (x x' : Σ i, Fin (D.sides i)),
      x ∈ p.1.2 → x' ∈ p'.1.2 →
      D.edgeFace x.1 p.1.1.2 x.2 = D.face (D.gapSide q 1 (endPoint e)) →
      D.edgeFace x'.1 p'.1.1.2 x'.2 = D.face (D.gapSide q 1 (endPoint e)) →
      ∃ K ⊆ D.face (D.gapSide q 1 (endPoint e)), IsClosed K ∧ IsPreconnected K ∧ Disjoint K S ∧
        D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) ∈ K ∧
        D.side x'.1 p'.1.1.2 (D.cellPoint p'.1.2 x' 1 0) ∈ K ∧
        ∀ i c z, D.side i c z ∈ K → D.side i c z = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) ∨
          D.side i c z = D.side x'.1 p'.1.1.2 (D.cellPoint p'.1.2 x' 1 0) := by
    intro p p' x x' hx hx' hxF hx'F
    rw [← hFe] at hxF hx'F ⊢
    exact exists_midsJoin hX hD hΦ hF hφ hab p p' hx hx' hxF hx'F
  have heF : D.face (D.gapSide q' 1 (endPoint e')) = D.face (D.gapSide q 1 (endPoint e)) :=
    (connectedComponentIn_eq (hSF hbS)).symm
  have hG' := face_gapSide_eq_of_joined hX hD q q' e e' hne hq heF hSc hSp hSF haS hbS hSs
    (fun w w' V V' x x' hV hV' hVq hV'q => hK ⟨(w, V), hV, hVq⟩ ⟨(w', V'), hV', hV'q⟩ x x')
  obtain ⟨a₁, ha₁⟩ := hψ.exists_circle _ _ _ hqG
  obtain ⟨b₁, hb₁⟩ : ∃ u : Circle, ψ u = D.gapSide q' 1 (endPoint !e') :=
    hψ.exists_circle _ _ _ (by
      show D.gapSide q' 1 (endPoint !e') ∈ G
      rw [hGe, ← hG']
      exact (face_gapSide_mem hD q' _).2)
  have hend : ∀ (q₁ : D.gaps) (c : Bool) (u : Circle), D.gapRegion q₁ = D.gapRegion q →
      ψ u = D.gapSide q₁ 1 (endPoint c) →
      ∃ p : D.Member (D.gapRegion q), D.IsMemberEnd ψ p 1 u := fun q₁ c u hr hu =>
    IsGapEnd.isMemberEnd hD ⟨q₁, c, hr, hu⟩
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a₁
  obtain ⟨β, ⟨hαβ, hβ⟩, rfl⟩ := exists_exp_eq_mem_Ioc b₁ α
  have hβ2 : β < α + 2 * π := hβ.lt_of_ne fun he => hne (by
    rw [he, Circle.exp_add_two_pi] at hb₁
    rw [(gapSide_endPoint_inj hX hD abs_one.le (ha₁.symm.trans hb₁)).1])
  refine ⟨hq, Circle.exp α, Circle.exp β, ha₁, hb₁, ?_⟩
  have hα' := hend q (!e) _ rfl ha₁
  have hβ' := hend q' (!e') _ hq hb₁
  by_cases hm₁ : ∀ (p : D.Member (D.gapRegion q)), ∀ x ∈ p.1.2, ∀ u : Circle,
      ψ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) → u ∉ Circle.exp '' Ioo α β
  · exact adjacent_of_no_mid hX hD hG hψ hαβ hβ2 hα' hβ' hm₁
  by_cases hm₃ : ∀ (p : D.Member (D.gapRegion q)), ∀ x ∈ p.1.2, ∀ u : Circle,
      ψ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x 1 0) → u ∉ Circle.exp '' Ioo β (α + 2 * π)
  · have := adjacent_of_no_mid hX hD hG hψ hβ2 (by linarith) hβ'
      (by rwa [Circle.exp_add_two_pi]) hm₃
    rw [Circle.exp_add_two_pi] at this
    exact this.symm
  push Not at hm₁ hm₃
  obtain ⟨p₁, y₁, hy₁, u₁, hu₁, c₁, hc₁, rfl⟩ := hm₁
  obtain ⟨p₃, y₃, hy₃, u₃, hu₃, c₃, hc₃, rfl⟩ := hm₃
  obtain ⟨x₁, hx₁, -, hx₁F, -⟩ := exists_memberEdge hD p₁ hF
  obtain ⟨x₃, hx₃, -, hx₃F, -⟩ := exists_memberEdge hD p₃ hF
  obtain ⟨K, hKF, hKc, hKp, hKS, hK₁, hK₃, hKs⟩ :=
    hK p₁ p₃ x₁ x₃ hx₁ hx₃ (hx₁F.trans hFe) (hx₃F.trans hFe)
  exfalso
  exact false_of_separated_mids hX hD q q' e e' hq hSc hSp hSF haS hbS hSs p₁.2.1 p₃.2.1
    p₁.2.2 p₃.2.2 hx₁ hx₃ hy₁ hy₃ hKF hKc hKp hKS hK₁ hK₃ hKs hψ.continuousOn hψ.injOn
    (hψ.image_eq.trans hGe) hψ.ne_side (θ := ![α, c₁, β, c₃])
    (by intro i j hij; fin_cases i <;> fin_cases j <;>
          simp at hij ⊢ <;> linarith [hc₁.1, hc₁.2, hc₃.1, hc₃.2])
    (by simpa using hc₃.2) ha₁ hb₁ hu₁ hu₃

/-- **The gaps are paired across the walls.** -/
theorem exists_gapPairing (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) :
    ∃ (mate : D.gaps → D.gaps) (rev : D.gaps → Bool), ∀ q, mate (mate q) = q ∧
      (mate q).1.1 ≠ q.1.1 ∧ rev (mate q) = rev q ∧ D.gapRegion (mate q) = D.gapRegion q ∧
      ∀ (e : Bool) (φ : ℂ → X) (F : Set X), D.IsFaceChart φ F → F ∈ D.gapRegion q →
        D.gapSide q 1 (endPoint e) ∈ F →
        ∃ a b : Circle, φ a = D.gapSide q 1 (endPoint e) ∧
          φ b = D.gapSide (mate q) 1 (turn (rev q) (endPoint e)) ∧
          D.Adjacent φ (D.gapRegion q) 1 a b := by
  let Good : D.gaps → D.gaps → Bool → Prop := fun q q' r => ∀ (e : Bool) (φ : ℂ → X) (F : Set X),
    D.IsFaceChart φ F → F ∈ D.gapRegion q → D.gapSide q 1 (endPoint e) ∈ F →
      D.IsPaired φ q e q' (r ^^ e)
  have chart : ∀ q e, ∃ φ, D.IsFaceChart φ (D.face (D.gapSide q 1 (endPoint e))) := fun q e =>
    exists_isFaceChart hX hP hD (gapRegion_mem_regions q) (face_gapSide_mem hD q e).1
  have hex : ∀ q, ∃ q' r, Good q q' r := fun q => by
    obtain ⟨φ₀, h₀⟩ := chart q false
    obtain ⟨φ₁, h₁⟩ := chart q true
    obtain ⟨hF₀, hq₀⟩ := face_gapSide_mem hD q false
    obtain ⟨hF₁, hq₁⟩ := face_gapSide_mem hD q true
    obtain ⟨q', r, h⟩ := exists_isPaired hX hP hD h2 h₀ hF₀ hq₀
    have hother : D.IsPaired φ₁ q (!false) q' (!r) :=
      h.other hX hD h₀ hF₀ h₁ hF₁ (by rw [Bool.not_false]; exact hq₁)
    rw [Bool.not_false] at hother
    refine ⟨q', r, fun e φ F hφ hF hqF => ?_⟩
    cases e
    · rw [Bool.xor_false]
      have := hother.other (e := true) hX hD h₁ hF₁ hφ hF (by rw [Bool.not_true]; exact hqF)
      rwa [Bool.not_true, Bool.not_not] at this
    · rw [Bool.xor_true]
      exact h.other (e := false) hX hD h₀ hF₀ hφ hF hqF
  choose mate rev hgood using hex
  have huniq : ∀ q q' r, Good q q' r → q' = mate q ∧ r = rev q := fun q q' r h => by
    obtain ⟨φ₀, h₀⟩ := chart q false
    obtain ⟨hF₀, hq₀⟩ := face_gapSide_mem hD q false
    obtain ⟨h1, h2⟩ := (hgood q false φ₀ _ h₀ hF₀ hq₀).unique hX hD h₀ hF₀
      (h false φ₀ _ h₀ hF₀ hq₀)
    exact ⟨h1, by simpa using h2⟩
  have hregion : ∀ q, D.gapRegion (mate q) = D.gapRegion q ∧ (mate q).1.1 ≠ q.1.1 := fun q => by
    obtain ⟨φ₀, h₀⟩ := chart q false
    obtain ⟨hF₀, hq₀⟩ := face_gapSide_mem hD q false
    have h := hgood q false φ₀ _ h₀ hF₀ hq₀
    exact ⟨h.1, h.side_ne hX hD h₀ hF₀⟩
  refine ⟨mate, rev, fun q => ?_⟩
  have hback : Good (mate q) q (rev q) := fun e φ F hφ hF hqF => by
    set e₀ := rev q ^^ e with he₀
    have he : (rev q ^^ e₀) = e := by simp [he₀]
    obtain ⟨φ₀, h₀⟩ := chart q e₀
    obtain ⟨hF₀, hq₀⟩ := face_gapSide_mem hD q e₀
    have hp := hgood q e₀ φ₀ _ h₀ hF₀ hq₀
    rw [he] at hp
    have hFF : F = D.face (D.gapSide q 1 (endPoint e₀)) :=
      (eq_face_of_gapSide_mem hF hqF).trans (connectedComponentIn_eq (hp.mem h₀).2).symm
    subst hFF
    have h := hgood q e₀ φ _ hφ hF₀ hq₀
    rw [he] at h
    exact h.symm
  obtain ⟨hm, hr⟩ := huniq _ _ _ hback
  refine ⟨hm.symm, (hregion q).2, hr.symm, (hregion q).1, fun e φ F hφ hF hqF => ?_⟩
  rw [turn_endPoint]
  exact (hgood q e φ F hφ hF hqF).2

end SkeinStructure.Guts.DiscSystem

end
