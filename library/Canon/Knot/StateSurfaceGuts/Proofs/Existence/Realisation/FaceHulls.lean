/-
The hulls of the regions in the disc of a face.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.FaceChords
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.FaceCycles
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.HeldGaps

/-!
# Hulls of the regions in a face

The part of the disc of a face on the inner side of the chords of the gaps of a region is a convex
cell.  Its rim on the circle is the part that the region takes, and the rest of its frontier is
made of these chords.  The intervals of another region lie under one of the chords, as cells with
different faces do not interleave, so segments between them and their hull miss this cell.

## Main results

* `SkeinStructure.Guts.DiscSystem.faceHull_spec`: the cell, its rim and its frontier.
* `SkeinStructure.Guts.DiscSystem.segment_subset_faceHull`,
  `SkeinStructure.Guts.DiscSystem.disjoint_segment_faceHull`: segments between adjacent ends.
* `SkeinStructure.Guts.DiscSystem.exists_gap_of_ne`: another region lies under one chord.
* `SkeinStructure.Guts.DiscSystem.disjoint_segment_faceHull_of_ne`,
  `SkeinStructure.Guts.DiscSystem.disjoint_faceHull`: hulls of different regions are disjoint.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {φ : ℂ → X} {F : Set X} {Φ Φ' : Set (Set X)} {t : ℝ}

/-- A region has two members. -/
theorem nontrivial_member (hD : D.IsPrime) (hΦ : Φ ∈ D.regions) : Nontrivial (D.Member Φ) := by
  obtain ⟨w, V, hV, hVΦ⟩ := hΦ
  obtain ⟨w', V', hne, hV', he⟩ := exists_member_ne hD (w := w) hV
  exact ⟨⟨⟨(w', V'), hV', he.trans hVΦ⟩, ⟨(w, V), hV, hVΦ⟩,
    fun h => hne (congrArg (fun p : D.Member Φ => p.1.1) h)⟩⟩

/-- A point of an interval of a member is in its section and in the inside of an edge. -/
theorem exists_sectionPoint (hD : D.IsPrime) (p : D.Member Φ) {x : Σ i, Fin (D.sides i)}
    (hx : x ∈ p.1.2) (ht : |t| ≤ 1) {r : ℝ} (hr : |r| ≤ 1) :
    D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r) =
      D.side p.1.1.1 p.1.1.2 (D.cellPoint p.1.2 x t r) ∧
    (D.cellPoint p.1.2 x t r : ℂ) ∈ D.cellSection p.1.1.1 p.1.2 t ∧
    0 < ((D.cellPoint p.1.2 x t r : ℂ) ^ D.sides p.1.1.1).im := by
  have hi := p.2.1.2 x hx
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := t) x.1 x.2.pos ht
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD p.2.1.1 hx
  obtain ⟨r₁, r₂⟩ := abs_le.1 hr
  have hk : (0 : ℝ) < D.sides x.1 := Nat.cast_pos.2 x.2.pos
  have hd : |r * D.cellWidth x.1 t| ≤ D.cellWidth x.1 t := by
    rw [abs_mul, abs_of_pos w₁]
    exact mul_le_of_le_one_left w₁.le hr
  refine ⟨by rw [hi], ?_, ?_⟩
  · rw [← hi]
    exact rimAt_mem_cellSection hD p.2.1.1 hx rfl ht hd
  · rw [← hi]
    have hval : (D.cellPoint p.1.2 x t r : ℂ) ^ D.sides x.1 =
        Circle.exp (π * (D.cellPos p.1.2 x + r * D.cellWidth x.1 t) +
          (x.2 : ℕ) * (2 * π)) := by
      simp only [cellPoint, rimAt, ← Circle.coe_pow, ← Circle.exp_natCast_mul]
      congr 2
      field_simp
      ring
    rw [hval, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add_nat_mul_two_pi]
    obtain ⟨d₁, d₂⟩ := abs_le.1 hd
    have ek : 3 / (16 * (D.sides x.1 : ℝ)) = 3 / 16 * (1 / D.sides x.1) := by ring
    have : 0 < 1 / (D.sides x.1 : ℝ) := by positivity
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) ?_
    exact mul_lt_of_lt_one_right Real.pi_pos (by linarith)

/-- A point of a side inside an edge is off the parabolic part. -/
theorem side_notMem_parabolic {i : Fin m} {b : Bool} {z : closedBall (0 : ℂ) 1}
    (hz : 0 < ((z : ℂ) ^ D.sides i).im) : D.side i b z ∉ parabolic P := by
  intro h
  have ho : IsOpen (D.slab i '' {q | 0 < ((q.1 : ℂ) ^ D.sides i).im}) :=
    (D.isOpenEmbedding_slab i).isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨_, ⟨q, hq, rfl⟩, hb, hP⟩ :=
    _root_.mem_closure_iff.1 h _ ho ⟨(z, height b), hz, rfl⟩
  exact hP ((D.slab_mem_iff i q).2 ⟨(D.slab_mem_boundary_iff i q).1 hb, hq.le⟩)

/-- The intervals of another region are off the part of the rim that a region takes. -/
theorem notMem_regionRim (hX : IsPared P) (hD : D.IsPrime) (hne : Φ ≠ Φ') (ht : |t| ≤ 1)
    {p : D.Member Φ'} {u : Circle} (hu : u ∈ D.memberArc φ p t) : u ∉ D.regionRim φ Φ := by
  obtain ⟨⟨⟨i, b⟩, V⟩, hV, hVΦ⟩ := p
  obtain ⟨x, hx, r, hr, hu⟩ := hu
  obtain ⟨he, hmem, him⟩ := exists_sectionPoint hD ⟨((i, b), V), hV, hVΦ⟩ hx ht hr
  rintro (⟨⟨i', b'⟩, V', z, hV', hV'Φ, hz, hzu⟩ | ⟨hpar, -⟩)
  · obtain ⟨hw, rfl⟩ := side_inj (hzu.trans (hu.trans he))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    refine disjoint_left.1 (disjoint_cellSection hX hD hV.1 hV'.1 ?_
      (fun s hs => hs.elim (hV.2 s) (hV'.2 s)) ht (by simp)) hmem hz
    rintro rfl
    exact hne (hV'Φ.symm.trans hVΦ)
  · exact side_notMem_parabolic him (by rwa [← he, ← hu])

/-- The middle point of the interval of a member, which does not depend on the parameter. -/
theorem exists_midPoint (hD : D.IsPrime) (hF : F ∈ Φ) (hφ : D.IsFaceChart φ F) (p : D.Member Φ) :
    ∃ u ∈ D.memberArc φ p 0, ∃ z : closedBall (0 : ℂ) 1,
      φ u = D.side p.1.1.1 p.1.1.2 z ∧
      ∀ t : ℝ, |t| ≤ 1 → (z : ℂ) ∈ D.cellSection p.1.1.1 p.1.2 t := by
  obtain ⟨x, hx, -, hxF, -⟩ := exists_memberEdge hD p hF
  obtain ⟨u, hu⟩ := exists_chart_eq hD hφ p (t := 0) (by simp) hx hxF (r := 0) (by simp)
  refine ⟨u, ⟨x, hx, 0, by simp, hu⟩, _,
    hu.trans (exists_sectionPoint hD p hx (by simp) (by simp)).1, fun t ht => ?_⟩
  have : D.cellPoint p.1.2 x 0 0 = D.cellPoint p.1.2 x t 0 := Subtype.ext (by simp [cellPoint])
  rw [this]
  exact (exists_sectionPoint hD p hx ht (by simp)).2.1

/-- An end adjacent to an end of a gap is an end of a gap. -/
theorem isGapEnd_of_adjacent (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) {a b : Circle} (h : D.Adjacent φ Φ t a b)
    (ha : D.IsGapEnd φ Φ t a) : D.IsGapEnd φ Φ t b := by
  by_contra hb
  obtain ⟨p, hp⟩ := h.2.2.1
  obtain ⟨c, hc, hcg, -⟩ := exists_adjacent_of_not_isGapEnd hX hP hD h2 hF hφ ht hp hb
  obtain rfl := (existsUnique_adjacent hX hD hΦ hF hφ ht hp).unique h.symm hc
  exact hcg ha

/-- **The cycle of a region with the cell that it spans.** -/
theorem exists_hullCycle (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) :
    ∃ (lo hi nx : D.Member Φ → ℝ) (π₁ : Equiv.Perm (D.Member Φ)),
      (∀ p, D.memberArc φ p 0 = Circle.exp '' Icc (lo p) (hi p) ∧ lo p < hi p ∧ hi p < nx p ∧
        nx p < lo p + 2 * π ∧ Circle.exp (nx p) = Circle.exp (lo (π₁ p)) ∧ π₁ p ≠ p ∧
        ∀ p' : D.Member Φ, Disjoint (Circle.exp '' Ioo (hi p) (nx p)) (D.memberArc φ p' 0)) ∧
      (⋃ p, D.memberArc φ p 0 ∪ Circle.exp '' Icc (hi p) (nx p)) = univ ∧
      (∀ a b, D.Adjacent φ Φ 0 a b ↔
        ∃ p, ({a, b} : Set Circle) = {Circle.exp (hi p), Circle.exp (nx p)}) ∧
      D.faceHull φ Φ = closedBall 0 1 ∩ {z | ∀ p,
        p ∉ {p | ¬ D.IsGapEnd φ Φ 0 (Circle.exp (hi p))} →
          0 ≤ chordMap (Circle.exp (hi p)) (Circle.exp (nx p)) z} ∧
      ∀ u, u ∈ D.regionRim φ Φ ↔ (∃ p : D.Member Φ, u ∈ D.memberArc φ p 0) ∨
        ∃ p, ¬ D.IsGapEnd φ Φ 0 (Circle.exp (hi p)) ∧
          u ∈ Circle.exp '' Icc (hi p) (nx p) := by
  obtain ⟨lo, hi, nx, π₁, hc, -, hcover, hadj, hS⟩ :=
    exists_memberCycle hX hD hΦ hF hφ (t := 0) (by simp)
  refine ⟨lo, hi, nx, π₁, hc, hcover, hadj, ?_, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · ext z
    refine and_congr_right fun _ => ⟨fun h p hp => ?_, fun h α β hαβ hβ had hg hfree => ?_⟩
    · obtain ⟨-, h1, h2', h3, -, -, h7⟩ := hc p
      exact h _ _ h2' (by linarith) ((hadj _ _).2 ⟨p, rfl⟩) (not_not.1 hp) h7
    · obtain ⟨p, hp⟩ := (hadj _ _).1 had
      rcases pair_eq_pair_iff.1 hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
        exact h p (not_not.2 (ha ▸ hg))
      · -- just after the end of a gap comes an interval
        obtain ⟨-, -, -, -, hnx, -, -⟩ := hc p
        obtain ⟨hA, h1, -, -, -, -, -⟩ := hc (π₁ p)
        set ε := min (β - α) (hi (π₁ p) - lo (π₁ p)) / 2
        have hε : 0 < ε := half_pos (lt_min (by linarith) (by linarith))
        have h₁ := min_le_left (β - α) (hi (π₁ p) - lo (π₁ p))
        have h₂ := min_le_right (β - α) (hi (π₁ p) - lo (π₁ p))
        refine absurd ?_ (disjoint_left.1 (hfree (π₁ p))
          ⟨α + ε, ⟨by linarith, by simp only [ε]; linarith⟩, rfl⟩)
        rw [hA]
        exact ⟨lo (π₁ p) + ε, ⟨by linarith, by simp only [ε]; linarith⟩,
          circleExp_eq_of_sub_eq (hnx.symm.trans ha.symm) (by ring)⟩
  · rcases exists_held_of_mem_regionRim hX hP hD h2 hF hφ hu with
      h | ⟨a, b, hab, hg, S, hSp, haS, hbS, huS, hsub⟩
    · exact Or.inl h
    · obtain ⟨p, hp⟩ := (hadj a b).1 hab
      have hmem : Circle.exp (hi p) ∈ S ∧ Circle.exp (nx p) ∈ S := by
        have h1 : ∀ v ∈ ({a, b} : Set Circle), v ∈ S := by rintro v (rfl | rfl) <;> assumption
        exact ⟨h1 _ (hp ▸ Or.inl rfl), h1 _ (hp ▸ Or.inr rfl)⟩
      refine Or.inr ⟨p, ?_, hS p S hSp hmem.1 hmem.2 (fun p' => hp ▸ hsub p') ▸ huS⟩
      intro hgp
      rcases pair_eq_pair_iff.1 hp with ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [hg hgp, hg (isGapEnd_of_adjacent hX hP hD h2 hΦ hF hφ (by simp) hab.symm hgp)]
  · rintro (⟨p, hp⟩ | ⟨p, hg, hp⟩)
    · exact memberArc_subset_regionRim hD p (by simp) le_rfl hp
    · have hab := (hadj (Circle.exp (hi p)) (Circle.exp (nx p))).2 ⟨p, rfl⟩
      obtain ⟨q, hq⟩ := hab.2.1
      obtain ⟨b, hb, -, S, hSp, haS, hbS, hsub, hrim⟩ :=
        exists_adjacent_of_not_isGapEnd hX hP hD h2 hF hφ (by simp) hq hg
      obtain rfl := (existsUnique_adjacent hX hD hΦ hF hφ (by simp) hq).unique hab hb
      exact hrim (hS p S hSp haS hbS hsub ▸ hp)

/-- **The hull of a region in a face is a convex cell**: its rim is the part that the region
takes, the rest of its frontier the chords of the gaps. -/
theorem faceHull_spec (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) :
    Convex ℝ (D.faceHull φ Φ) ∧ IsCompact (D.faceHull φ Φ) ∧
      (interior (D.faceHull φ Φ)).Nonempty ∧
      (∀ u : Circle, (u : ℂ) ∈ D.faceHull φ Φ ↔ u ∈ D.regionRim φ Φ) ∧
      frontier (D.faceHull φ Φ) = (↑) '' D.regionRim φ Φ ∪
        {z : ℂ | ∃ a b : Circle, D.Adjacent φ Φ 0 a b ∧ D.IsGapEnd φ Φ 0 a ∧
          z ∈ segment ℝ (a : ℂ) b} := by
  have := nontrivial_member hD hΦ
  obtain ⟨lo, hi, nx, π₁, hc, -, hadj, hH, hrim⟩ := exists_hullCycle hX hP hD h2 hΦ hF hφ
  obtain ⟨hconv, hcpt, hint, hfr, hsph, -⟩ := exists_arcs_hull (lo := lo) (π₁ := π₁)
    (fun p => ⟨(hc p).2.1, (hc p).2.2.1, (hc p).2.2.2.1, (hc p).2.2.2.2.1⟩)
    (fun p q => (hc q).1 ▸ (hc p).2.2.2.2.2.2 q)
    (fun p q h => by simpa only [← (hc p).1, ← (hc q).1] using disjoint_memberArc hD h)
    {p | ¬ D.IsGapEnd φ Φ 0 (Circle.exp (hi p))}
  rw [← hH] at hconv hcpt hint hfr hsph
  have himg : D.faceHull φ Φ ∩ sphere 0 1 = (↑) '' D.regionRim φ Φ := by
    rw [hsph]
    ext z
    constructor
    · rintro (h | h)
      · obtain ⟨p, s, hs, rfl⟩ := mem_iUnion.1 h
        exact ⟨_, (hrim _).2 (Or.inl ⟨p, (hc p).1 ▸ mem_image_of_mem _ hs⟩), rfl⟩
      · obtain ⟨p, hp, s, hs, rfl⟩ := mem_iUnion₂.1 h
        exact ⟨_, (hrim _).2 (Or.inr ⟨p, hp, mem_image_of_mem _ hs⟩), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rcases (hrim u).1 hu with ⟨p, hp⟩ | ⟨p, hg, s, hs, rfl⟩
      · rw [(hc p).1] at hp
        obtain ⟨s, hs, rfl⟩ := hp
        exact Or.inl (mem_iUnion.2 ⟨p, s, hs, rfl⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨p, hg, s, hs, rfl⟩)
  refine ⟨hconv, hcpt, hint, fun u => ⟨fun hu => ?_, fun hu => ?_⟩, ?_⟩
  · obtain ⟨v, hv, he⟩ := himg.subset ⟨hu, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)⟩
    exact Circle.ext he ▸ hv
  · exact (himg.superset ⟨u, hu, rfl⟩).1
  rw [hfr, ← hsph, himg]
  congr 1
  ext z
  simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_not, exists_prop]
  constructor
  · rintro ⟨p, hg, hz⟩
    exact ⟨_, _, (hadj _ _).2 ⟨p, rfl⟩, hg, hz⟩
  · rintro ⟨a, b, hab, hg, hz⟩
    obtain ⟨p, hp⟩ := (hadj a b).1 hab
    refine ⟨p, ?_, ?_⟩
    · rcases pair_eq_pair_iff.1 hp with ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [hg, isGapEnd_of_adjacent hX hP hD h2 hΦ hF hφ (by simp) hab hg]
    · rcases pair_eq_pair_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hz, segment_symm ℝ (Circle.exp (nx p) : ℂ) _ ▸ hz]

/-- Below the parameter `0` segments between adjacent ends lie in the hull. -/
theorem segment_subset_faceHull (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) (h0 : t ≤ 0) {a b : Circle}
    (h : D.Adjacent φ Φ t a b) : segment ℝ (a : ℂ) b ⊆ D.faceHull φ Φ := by
  obtain ⟨hconv, -, -, hrim, -⟩ := faceHull_spec hX hP hD h2 hΦ hF hφ
  obtain ⟨-, ⟨p, hp⟩, ⟨q, hq⟩, -⟩ := h
  exact hconv.segment_subset ((hrim a).2 (memberArc_subset_regionRim hD p ht h0 hp.mem))
    ((hrim b).2 (memberArc_subset_regionRim hD q ht h0 hq.mem))

/-- A segment between two points under the chord of a gap misses the hull. -/
theorem disjoint_segment_of_mem_gap {α β : ℝ} (hαβ : α < β) (hβ : β < α + 2 * π)
    (hab : D.Adjacent φ Φ 0 (Circle.exp α) (Circle.exp β))
    (hg : D.IsGapEnd φ Φ 0 (Circle.exp α))
    (hfree : ∀ p : D.Member Φ, Disjoint (Circle.exp '' Ioo α β) (D.memberArc φ p 0))
    {a b : Circle} (ha : a ∈ Circle.exp '' Ioo α β) (hb : b ∈ Circle.exp '' Ioo α β) :
    Disjoint (segment ℝ (a : ℂ) b) (D.faceHull φ Φ) := by
  have hneg : ∀ u ∈ Circle.exp '' Ioo α β,
      chordMap (Circle.exp α) (Circle.exp β) (u : ℂ) < 0 := fun u hu =>
    not_le.1 fun h => (chordMap_exp_nonneg_iff hαβ hβ).1 h hu
  refine disjoint_left.2 fun z hz hzH => (hzH.2 α β hαβ hβ hab hg hfree).not_gt ?_
  exact ((convex_Iio (0 : ℝ)).affine_preimage
    (chordMap (Circle.exp α) (Circle.exp β))).segment_subset (hneg a ha) (hneg b hb) hz

/-- Above the parameter `0` segments between the ends of gaps miss the hull. -/
theorem disjoint_segment_faceHull (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) (h0 : 0 < t) {a b : Circle}
    (h : D.Adjacent φ Φ t a b) (hg : D.IsGapEnd φ Φ t a) :
    Disjoint (segment ℝ (a : ℂ) b) (D.faceHull φ Φ) := by
  obtain ⟨q, e, rfl, hq⟩ := hg
  obtain ⟨x, hx, r, hr, hxr⟩ : ∃ x ∈ q.1.2.1, ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∀ s,
      D.gapSide q s (endPoint e) = D.side x.1 q.1.1.2 (D.cellPoint q.1.2.1 x s r) := by
    cases e
    · exact ⟨_, q.2.2.1, 1, Or.inl rfl, fun s => by
        simp [gapSide, endPoint, gapPoint_zero, q.2.1.2 _ q.2.2.1]⟩
    · exact ⟨_, (cellNext_spec hD q.2.1.1 q.1.2.2).1, -1, Or.inr rfl, fun s => by
        simp [gapSide, endPoint, gapPoint_one hD,
          q.2.1.2 _ (cellNext_spec hD q.2.1.1 q.1.2.2).1]⟩
  have hr1 : |r| ≤ 1 := by rcases hr with rfl | rfl <;> simp
  let p : D.Member (D.gapRegion q) := ⟨(q.1.1, q.1.2.1), q.2.1, rfl⟩
  have hxF := edgeFace_eq_of_chart_eq hD hφ hF p ht hx hr1 (hq.trans (hxr t))
  obtain ⟨a', ha'⟩ := exists_chart_eq hD hφ p (t := 0) (by simp) hx hxF hr1
  obtain ⟨p', x', hx', r', hr', hb⟩ := h.2.2.1
  have hr1' : |r'| ≤ 1 := by rcases hr' with rfl | rfl <;> simp
  have hx'F := edgeFace_eq_of_chart_eq hD hφ hF p' ht hx' hr1' hb
  obtain ⟨b', hb'⟩ := exists_chart_eq hD hφ p' (t := 0) (by simp) hx' hx'F hr1'
  obtain ⟨hab', hin⟩ := adjacent_scale hX hD hΦ hF hφ ht (t' := 0) (by simp) (p := p) hx hx' hr hr'
    (hq.trans (hxr t)) hb ha' hb' h
  obtain ⟨α, β, hαβ, hβ, hpair, hfree⟩ := exists_gapArc hX hD hΦ hF hφ (by simp) hab'
  obtain ⟨haI, hbI⟩ := hin α β hαβ hβ hpair hfree h0
  have hga : D.IsGapEnd φ (D.gapRegion q) 0 a' := ⟨q, e, rfl, ha'.trans (hxr 0).symm⟩
  rcases pair_eq_pair_iff.1 hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact disjoint_segment_of_mem_gap hαβ hβ (e1 ▸ e2 ▸ hab') (e1 ▸ hga) hfree haI hbI
  · exact disjoint_segment_of_mem_gap hαβ hβ (e1 ▸ e2 ▸ hab'.symm)
      (e1 ▸ isGapEnd_of_adjacent hX hP hD h2 hΦ hF hφ (by simp) hab' hga) hfree haI hbI

/-- **The intervals of another region lie under the chord of one gap.** -/
theorem exists_gap_of_ne (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hΦ : Φ ∈ D.regions) (hΦ' : Φ' ∈ D.regions)
    (hF : F ∈ Φ) (hF' : F ∈ Φ') (hne : Φ ≠ Φ') (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) :
    ∃ α β : ℝ, α < β ∧ β < α + 2 * π ∧ D.Adjacent φ Φ 0 (Circle.exp α) (Circle.exp β) ∧
      D.IsGapEnd φ Φ 0 (Circle.exp α) ∧
      (∀ p : D.Member Φ, Disjoint (Circle.exp '' Ioo α β) (D.memberArc φ p 0)) ∧
      ∀ p : D.Member Φ', D.memberArc φ p t ⊆ Circle.exp '' Ioo α β := by
  obtain ⟨lo, hi, nx, π₁, hc, hcover, hadj, -, hrim⟩ := exists_hullCycle hX hP hD h2 hΦ hF hφ
  obtain ⟨p₀⟩ := (nontrivial_member hD hΦ').to_nonempty
  obtain ⟨γ, -, hγ, -⟩ := exists_memberPath hX hD hφ hF' p₀ ht
  have hout : ∀ {p : D.Member Φ'} {u : Circle}, u ∈ D.memberArc φ p t →
      (∀ k, u ∉ D.memberArc φ k 0) ∧ ∀ k, ¬ D.IsGapEnd φ Φ 0 (Circle.exp (hi k)) →
        u ∉ Circle.exp '' Icc (hi k) (nx k) := fun {p u} hu =>
    ⟨fun k hk => notMem_regionRim hX hD hne ht hu ((hrim u).2 (Or.inl ⟨k, hk⟩)),
      fun k hg hk => notMem_regionRim hX hD hne ht hu ((hrim u).2 (Or.inr ⟨k, hg, hk⟩))⟩
  have ha : γ 0 ∈ D.memberArc φ p₀ t := hγ ▸ mem_range_self 0
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover.superset (mem_univ (γ 0)))
  obtain ⟨α₀, hα₀, hea⟩ := hk.resolve_left ((hout ha).1 k)
  obtain ⟨hA, h1, h2', h3, hnx, hπ, hfree⟩ := hc k
  obtain ⟨hA', h1', -, -, -, -, -⟩ := hc (π₁ k)
  have hg : D.IsGapEnd φ Φ 0 (Circle.exp (hi k)) := by
    by_contra hg
    exact (hout ha).2 k hg ⟨α₀, hα₀, hea⟩
  have hlo' : Circle.exp (nx k) ∈ D.memberArc φ (π₁ k) 0 := by
    rw [hA', hnx]
    exact mem_image_of_mem _ (left_mem_Icc.2 h1'.le)
  have hα₁ : hi k < α₀ := hα₀.1.lt_of_ne fun e => (hout ha).1 k (by
    rw [hA, ← hea, ← e]
    exact mem_image_of_mem _ (right_mem_Icc.2 h1.le))
  have hα₂ : α₀ < nx k := hα₀.2.lt_of_ne fun e => (hout ha).1 (π₁ k) (by rwa [← hea, e])
  refine ⟨hi k, nx k, h2', by linarith, (hadj _ _).2 ⟨k, rfl⟩, hg, hfree, fun p u hu => ?_⟩
  by_contra hu'
  obtain ⟨xF, -, -, hxF, -⟩ := exists_memberEdge hD p₀ hF'
  obtain ⟨m₂, hm₂, z₂, hz₂, hs₂⟩ := exists_midPoint hD hF hφ (π₁ k)
  obtain ⟨m₄, hm₄, z₄, hz₄, hs₄⟩ := exists_midPoint hD hF hφ k
  rw [hA'] at hm₂
  rw [hA] at hm₄
  obtain ⟨s₂, hs₂I, rfl⟩ := hm₂
  obtain ⟨s₄, hs₄I, rfl⟩ := hm₄
  obtain ⟨x₁, hx₁, r₁, hr₁, hz₁⟩ := ha
  obtain ⟨x₃, hx₃, r₃, hr₃, hz₃⟩ := hu
  obtain ⟨e₁, hs₁, -⟩ := exists_sectionPoint hD p₀ hx₁ ht hr₁
  obtain ⟨e₃, hs₃, -⟩ := exists_sectionPoint hD p hx₃ ht hr₃
  obtain ⟨β, hβI, hβe⟩ := exists_exp_eq_mem_Ioc u α₀
  have hb := (hout (p := p) (u := u) ⟨x₃, hx₃, r₃, hr₃, hz₃⟩).1
  have hβ₁ : nx k < β := by
    refine not_le.1 fun h => ?_
    rcases h.eq_or_lt with h | h
    · exact hb (π₁ k) (by rwa [← hβe, h])
    · exact hu' ⟨β, ⟨hα₁.trans hβI.1, h⟩, hβe⟩
  have hβ₂ : nx k + (hi (π₁ k) - lo (π₁ k)) < β := by
    refine not_le.1 fun h => hb (π₁ k) ?_
    rw [hA', ← hβe]
    exact ⟨lo (π₁ k) + (β - nx k), ⟨by linarith, by linarith⟩,
      circleExp_eq_of_sub_eq hnx.symm (by ring)⟩
  have hβ₃ : β < lo k + 2 * π := by
    refine not_le.1 fun h => ?_
    by_cases h' : β ≤ hi k + 2 * π
    · refine hb k ?_
      rw [hA, ← hβe]
      exact ⟨β - 2 * π, ⟨by linarith, by linarith⟩, Circle.exp_sub_two_pi _⟩
    · exact hu' ⟨β - 2 * π, ⟨by linarith, by linarith [hβI.2]⟩,
        (Circle.exp_sub_two_pi _).trans hβe⟩
  set c₂ := nx k + (s₂ - lo (π₁ k))
  have hc₂ : Circle.exp c₂ = Circle.exp s₂ := circleExp_eq_of_sub_eq hnx (by simp [c₂])
  refine false_of_interleaved_cells hX hD hφ.continuousOn hφ.injOn (hφ.image_eq.trans hxF.symm)
    hφ.ne_side ht
    (θ := ![α₀, c₂, β, s₄ + 2 * π]) ?_ ?_
    ![p₀.1.1, (π₁ k).1.1, p.1.1, k.1.1]
    ![D.cellPoint p₀.1.2 x₁ t r₁, z₂, D.cellPoint p.1.2 x₃ t r₃, z₄]
    ![p₀.1.2, (π₁ k).1.2, p.1.2, k.1.2] ?_ ?_ ?_ ?_ ?_ ?_
  · refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
    fin_cases j <;> simp [c₂] <;> linarith [hs₂I.1, hs₂I.2, hs₄I.1, hs₄I.2]
  · simp
    linarith [hs₄I.2]
  · exact Fin.forall_fin_succ.2 ⟨p₀.2.1, Fin.forall_fin_succ.2
      ⟨(π₁ k).2.1, Fin.forall_fin_two.2 ⟨p.2.1, k.2.1⟩⟩⟩
  · exact Fin.forall_fin_succ.2 ⟨hs₁, Fin.forall_fin_succ.2
      ⟨hs₂ t ht, Fin.forall_fin_two.2 ⟨hs₃, hs₄ t ht⟩⟩⟩
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · simpa [hea] using hz₁.trans e₁
    · simpa [hc₂] using hz₂
    · simpa [hβe] using hz₃.trans e₃
    · simpa using hz₄
  · exact p₀.2.2.trans p.2.2.symm
  · exact (π₁ k).2.2.trans k.2.2.symm
  · exact fun h => hne ((π₁ k).2.2.symm.trans (h.symm.trans p₀.2.2))

/-- Segments between adjacent ends of another region miss the hull. -/
theorem disjoint_segment_faceHull_of_ne (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hΦ : Φ ∈ D.regions) (hΦ' : Φ' ∈ D.regions)
    (hF : F ∈ Φ) (hF' : F ∈ Φ') (hne : Φ ≠ Φ') (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1)
    {a b : Circle} (h : D.Adjacent φ Φ' t a b) :
    Disjoint (segment ℝ (a : ℂ) b) (D.faceHull φ Φ) := by
  obtain ⟨α, β, hαβ, hβ, hab, hg, hfree, hsub⟩ :=
    exists_gap_of_ne hX hP hD h2 hΦ hΦ' hF hF' hne hφ ht
  obtain ⟨-, ⟨p, hp⟩, ⟨q, hq⟩, -⟩ := h
  exact disjoint_segment_of_mem_gap hαβ hβ hab hg hfree (hsub p hp.mem) (hsub q hq.mem)

/-- **The hulls of different regions in a face are disjoint.** -/
theorem disjoint_faceHull (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hΦ : Φ ∈ D.regions) (hΦ' : Φ' ∈ D.regions)
    (hF : F ∈ Φ) (hF' : F ∈ Φ') (hne : Φ ≠ Φ') (hφ : D.IsFaceChart φ F) :
    Disjoint (D.faceHull φ Φ) (D.faceHull φ Φ') := by
  obtain ⟨α, β, hαβ, hβ, hab, hg, hfree, hsub⟩ :=
    exists_gap_of_ne hX hP hD h2 hΦ hΦ' hF hF' hne hφ (t := 0) (by simp)
  obtain ⟨-, hcpt, -, -, hfr⟩ := faceHull_spec hX hP hD h2 hΦ' hF' hφ
  obtain ⟨lo, hi, nx, π₁, hc, -, -, -, hrim⟩ := exists_hullCycle hX hP hD h2 hΦ' hF' hφ
  set f := chordMap (Circle.exp α) (Circle.exp β)
  have hneg : ∀ u ∈ Circle.exp '' Ioo α β, f (u : ℂ) < 0 := fun u hu =>
    not_le.1 fun h => (chordMap_exp_nonneg_iff hαβ hβ).1 h hu
  -- the ends of the gap are on intervals of the first region, so off the other
  have hends : Circle.exp α ∉ D.regionRim φ Φ' ∧ Circle.exp β ∉ D.regionRim φ Φ' := by
    obtain ⟨-, ⟨p, hp⟩, ⟨q, hq⟩, -⟩ := hab
    exact ⟨notMem_regionRim hX hD hne.symm (by simp) hp.mem,
      notMem_regionRim hX hD hne.symm (by simp) hq.mem⟩
  have hzero : ∀ u ∈ D.regionRim φ Φ', f (u : ℂ) ≠ 0 := fun u hu h0 => by
    have hIcc : u ∈ Circle.exp '' Icc α β := by
      by_contra h
      exact ((chordMap_exp_pos_iff hαβ hβ).2 h).ne' h0
    obtain ⟨s, hs, rfl⟩ := hIcc
    rcases hs.1.eq_or_lt with rfl | hs₁
    · exact hends.1 hu
    rcases hs.2.eq_or_lt with rfl | hs₂
    · exact hends.2 hu
    exact (hneg _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩).ne h0
  have hrimneg : ∀ u ∈ D.regionRim φ Φ', f (u : ℂ) < 0 := fun u hu => by
    rcases (hrim u).1 hu with ⟨p, hp⟩ | ⟨p, hgp, s, hs, rfl⟩
    · exact hneg u (hsub p hp)
    by_contra hle
    obtain ⟨hA, h1, -, -, -, -, -⟩ := hc p
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hs.1
      (f := fun s => f (Circle.exp s : ℂ))
      ((f.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp Circle.exp.continuous)).continuousOn)
      ⟨(hneg _ (hsub p (hA ▸ mem_image_of_mem _ (right_mem_Icc.2 h1.le)))).le, not_lt.1 hle⟩
    exact hzero _ ((hrim _).2 (Or.inr ⟨p, hgp, v, ⟨hv.1, hv.2.trans hs.2⟩, rfl⟩)) hv0
  have hlin : f.linear ≠ 0 := fun h => by
    have hconst : f (Circle.exp ((α + β) / 2) : ℂ) = f (Circle.exp α : ℂ) := by
      have := f.linearMap_vsub (Circle.exp ((α + β) / 2) : ℂ) (Circle.exp α : ℂ)
      rw [h] at this
      simpa only [LinearMap.zero_apply, vsub_eq_sub, eq_comm (a := (0 : ℝ)), sub_eq_zero] using this
    have h0 : f (Circle.exp α : ℂ) = 0 := by simp [f, chordMap_apply]
    exact (hneg _ ⟨(α + β) / 2, ⟨by linarith, by linarith⟩, rfl⟩).ne (hconst.trans h0)
  refine disjoint_right.2 fun z hz hz' => (hz'.2 α β hαβ hβ hab hg hfree).not_gt ?_
  refine neg_of_neg_on_frontier hcpt hlin (fun w hw => ?_) hz
  rw [hfr] at hw
  rcases hw with ⟨u, hu, rfl⟩ | ⟨a, b, h, -, hw⟩
  · exact hrimneg u hu
  · obtain ⟨-, ⟨p, hp⟩, ⟨q, hq⟩, -⟩ := h
    exact ((convex_Iio (0 : ℝ)).affine_preimage f).segment_subset
      (hneg a (hsub p hp.mem)) (hneg b (hsub q hq.mem)) hw

end SkeinStructure.Guts.DiscSystem

end
