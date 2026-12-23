/-
The chords of the gaps paired in the faces, with the discs of the regions.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Segments
import Canon.Lemmas.SkeinStructure.Guts.BlockCharts

/-!
# Matings

The gaps paired across the walls, the segments between paired ends in the charts of the faces, and
the images of the hulls of the regions in these charts make a mating of a prime disc system with
two sides at every edge.

## Main results

* `SkeinStructure.Guts.DiscSystem.nonempty_mating`: a mating exists.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {Φ : Set (Set X)} {F : Set X}

/-- A convex cell in a chart gives a disc in the face. -/
theorem exists_hullMap [T2Space X] {φ₀ : ℂ → X} (hφ : D.IsFaceChart φ₀ F) {H : Set ℂ}
    (hH : Convex ℝ H) (hc : IsCompact H) (hi : (interior H).Nonempty) (hsub : H ⊆ closedBall 0 1) :
    ∃ f : C(closedBall (0 : ℂ) 1, X), IsEmbedding f ∧ range f = φ₀ '' H ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = φ₀ '' frontier H := by
  obtain ⟨h, hh⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ) (F := ℂ) rfl
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ) one_ne_zero]) hH hc hi
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hh
  have hcont : Continuous fun z : closedBall (0 : ℂ) 1 => φ₀ (h z) :=
    hφ.continuousOn.comp_continuous (continuous_subtype_val.comp h.continuous)
      fun z => hsub (h z).2
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨⟨_, hcont⟩, (hcont.isClosedEmbedding fun z z' e => h.injective
    (Subtype.ext (hφ.injOn (hsub (h z).2) (hsub (h z').2) e))).isEmbedding, ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨h z, (h z).2, hz⟩,
      fun ⟨z, hz, e⟩ => ⟨h.symm ⟨z, hz⟩, by simpa using e⟩⟩
  · ext x
    exact ⟨fun ⟨z, hz, e⟩ => ⟨h z, (hh z).1 hz, e⟩, fun ⟨z, hz, e⟩ =>
      ⟨h.symm ⟨z, hc.isClosed.frontier_subset hz⟩,
        (hh _).2 (by simpa using hz), by simpa using e⟩⟩

/-- A face of a region that shares a point with the face at an end is that face. -/
theorem eq_endFace_of_mem (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ) {q : D.gaps} {e : Bool} {x : X}
    (hx : x ∈ F) (hxe : x ∈ D.endFace q e) : F = D.endFace q e := by
  obtain ⟨w, V, -, rfl⟩ := hΦ
  obtain ⟨y, -, rfl⟩ := hF
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hxe).symm

/-- A face of a region is in `P` and in the balls. -/
theorem region_face_subset (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ) : F ⊆ P ∩ D.cut := by
  obtain ⟨w, V, -, rfl⟩ := hΦ
  obtain ⟨y, -, rfl⟩ := hF
  exact connectedComponentIn_subset _ _

/-- A point of the chart of a face on a side or on the parabolic part is a point of the circle. -/
theorem IsFaceChart.exists_eq_coe {φ₀ : ℂ → X} (hφ : D.IsFaceChart φ₀ F) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1)
    (h : (∃ i b w, φ₀ z = D.side i b w) ∨ φ₀ z ∈ parabolic P) : ∃ u : Circle, (u : ℂ) = z := by
  refine ⟨⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) ?_)⟩, rfl⟩
  refine not_lt.1 fun hlt => ?_
  rcases h with ⟨i, b, w, h⟩ | h
  exacts [hφ.ne_side z (mem_ball_zero_iff.2 hlt) i b w h,
    hφ.notMem_parabolic z (mem_ball_zero_iff.2 hlt) h]

/-- **A mating exists.** -/
theorem nonempty_mating (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) : Nonempty (Mating D) := by
  classical
  have := hX.t2Space
  have := hX.connectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨mate, rev, hM⟩ := exists_gapPairing hX hP hD h2
  replace hM : D.IsGapPairing mate rev := hM
  -- one chart for every face
  let φ : Set X → ℂ → X := fun F =>
    if h : ∃ φ₀, D.IsFaceChart φ₀ F then h.choose else fun _ => x₀
  have hφ : D.AreFaceCharts φ := fun Φ hΦ F hF => by
    have h := exists_isFaceChart hX hP hD hΦ hF
    simp only [φ, dif_pos h]
    exact h.choose_spec
  -- the discs of the regions
  let hull : Set (Set X) → Set X → C(closedBall (0 : ℂ) 1, X) := fun Φ F =>
    if h : ∃ f : C(closedBall (0 : ℂ) 1, X), IsEmbedding f ∧ range f = φ F '' D.faceHull (φ F) Φ ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = φ F '' frontier (D.faceHull (φ F) Φ)
    then h.choose else ContinuousMap.const _ x₀
  have hhull : ∀ {Φ F}, Φ ∈ D.regions → F ∈ Φ → IsEmbedding (hull Φ F) ∧
      range (hull Φ F) = φ F '' D.faceHull (φ F) Φ ∧
      hull Φ F '' {z | ‖(z : ℂ)‖ = 1} = φ F '' frontier (D.faceHull (φ F) Φ) := by
    intro Φ F hΦ hF
    have hc := hφ Φ hΦ F hF
    obtain ⟨h1, h2', h3, -, -⟩ := faceHull_spec hX hP hD h2 hΦ hF hc
    have h := exists_hullMap hc h1 h2' h3 inter_subset_left
    simp only [hull, dif_pos h]
    exact h.choose_spec
  have hxor : ∀ r e : Bool, (bif r then !e else e) = (r ^^ e) := fun r e => by
    cases r <;> cases e <;> rfl
  let seg : D.gaps → Bool → C(ℝ × I, X) := fun q e =>
    ⟨D.faceSegment φ mate rev q e, continuous_faceSegment hX hD hφ q e⟩
  have hsubH : ∀ φ₀ Φ, D.faceHull φ₀ Φ ⊆ closedBall 0 1 := fun _ _ => inter_subset_left
  -- a point of a segment in the hull of a region
  have hseg : ∀ {Φ F}, Φ ∈ D.regions → F ∈ Φ → ∀ q e t u, |t| ≤ 1 → seg q e (t, u) ∈ F →
      (seg q e (t, u) ∈ range (hull Φ F) ↔ D.gapRegion q = Φ ∧ t ≤ 0) := by
    intro Φ F hΦ hF q e t u ht hsF
    have hc := hφ Φ hΦ F hF
    obtain rfl : F = D.endFace q e :=
      eq_endFace_of_mem hΦ hF hsF (hM.faceSegment_mem hX hD hφ q e ht u).1
    have hadj := hM.adjacent hX hD hφ q e ht
    have hgap := IsGapPairing.isGapEnd hD hφ q e ht
    have hq := gapRegion_mem_regions q
    have hqF := (face_gapSide_mem hD q e).1
    set z : ℂ := AffineMap.lineMap (D.rimEnd φ q e t : ℂ)
      (D.rimEnd φ (mate q) (rev q ^^ e) t : ℂ) (u : ℝ) with hz
    have hzs : z ∈ segment ℝ (D.rimEnd φ q e t : ℂ) (D.rimEnd φ (mate q) (rev q ^^ e) t) := by
      rw [segment_eq_image_lineMap]; exact ⟨u, u.2, rfl⟩
    have hzb : z ∈ closedBall (0 : ℂ) 1 := (convex_closedBall (0 : ℂ) 1).segment_subset
      (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) hzs
    rw [(hhull hΦ hF).2.1, show seg q e (t, u) = φ (D.endFace q e) z from rfl,
      hc.injOn.mem_image_iff (hsubH _ _) hzb]
    rcases eq_or_ne (D.gapRegion q) Φ with rfl | hne
    · refine ⟨fun h => ⟨rfl, not_lt.1 fun h0 => ?_⟩, fun h => ?_⟩
      · exact disjoint_left.1
          (disjoint_segment_faceHull hX hP hD h2 hΦ hF hc ht h0 hadj hgap) hzs h
      · exact segment_subset_faceHull hX hP hD h2 hΦ hF hc ht h.2 hadj hzs
    · exact ⟨fun h => absurd h (disjoint_left.1 (disjoint_segment_faceHull_of_ne hX hP hD h2 hΦ hq
        hF hqF hne.symm hc ht hadj) hzs), fun h => absurd h.1 hne⟩
  refine ⟨{
    mate := mate
    rev := rev
    seg := seg
    mate_mate := fun q => (hM q).1
    mate_side_ne := fun q => (hM q).2.1
    rev_mate := fun q => (hM q).2.2.1
    region_mate := fun q => (hM q).2.2.2.1
    seg_zero := fun q e _ ht => (hM.faceSegment_ends hD hφ q e ht).1
    seg_one := fun q e _ ht => (hM.faceSegment_ends hD hφ q e ht).2
    seg_mem := fun q e t ht u => ?_
    seg_mate := fun q e t _ u => by rw [hxor]; exact hM.faceSegment_mate hD hφ q e t u
    seg_inj := fun {q q' e e'} {_ _} ht ht' {u u'} h => by
      rw [hxor]; exact hM.eq_of_faceSegment_eq hX hD hφ ht ht' h
    hull := hull
    isEmbedding_hull := fun {Φ F} hΦ hF => ⟨(hhull hΦ hF).1, ?_⟩
    side_mem_hull_iff := fun {Φ F} hΦ hF i b w => ?_
    parabolic_mem_hull_iff := fun {Φ F} hΦ hF x hx => ?_
    seg_mem_hull_iff := hseg
    disjoint_hull := fun {Φ Φ' F} hΦ hΦ' hF hF' hne => ?_
    rim_hull := fun {Φ F} hΦ hF => ?_ }⟩
  · rw [(gapSide_mem_endFace hD q e ht).2]
    exact hM.faceSegment_mem hX hD hφ q e ht u
  · rw [(hhull hΦ hF).2.1]
    exact (image_mono inter_subset_left).trans (hφ Φ hΦ F hF).image_eq.subset
  · -- the sides
    have hc := hφ Φ hΦ F hF
    obtain ⟨-, -, -, hrim, -⟩ := faceHull_spec hX hP hD h2 hΦ hF hc
    rw [(hhull hΦ hF).2.1]
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨u, rfl⟩ := hc.exists_eq_coe hz.1 (Or.inl ⟨i, b, w, he⟩)
      have huF : D.side i b w ∈ F := he ▸ hc.mem u
      refine ⟨huF, ?_⟩
      rcases (hrim u).1 hz with h | ⟨hp, hM'⟩
      · exact he ▸ h
      · rw [he] at hp hM'
        exact side_mem_memberSet_of_parabolic hX hP hD h2 hp (region_face_subset hΦ hF huF) hM'
    · rintro ⟨hwF, hwM⟩
      obtain ⟨u, hu⟩ := hc.exists_circle _ _ _ hwF
      exact ⟨u, (hrim u).2 (Or.inl (hu ▸ hwM)), hu⟩
  · -- the parabolic part
    have hc := hφ Φ hΦ F hF
    obtain ⟨-, -, -, hrim, -⟩ := faceHull_spec hX hP hD h2 hΦ hF hc
    rw [(hhull hΦ hF).2.1]
    obtain ⟨z, hzb, rfl⟩ := hc.image_eq.superset hx.1
    obtain ⟨u, rfl⟩ := hc.exists_eq_coe hzb (Or.inr hx.2)
    rw [hc.injOn.mem_image_iff (hsubH _ _) hzb, hrim]
    refine ⟨?_, fun h => Or.inr ⟨hx.2, h⟩⟩
    rintro (h | ⟨-, h⟩)
    · exact ⟨_, mem_connectedComponentIn ⟨hx.2, (region_face_subset hΦ hF hx.1).2⟩, h⟩
    · exact h
  · -- two regions
    have hc := hφ Φ hΦ F hF
    rw [(hhull hΦ hF).2.1, (hhull hΦ' hF').2.1, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz'
    exact disjoint_left.1 (disjoint_faceHull hX hP hD h2 hΦ hΦ' hF hF' hne hc) hz
      ((hc.injOn.mem_image_iff (hsubH _ _) hz.1).1 hz')
  · -- the rim
    have hc := hφ Φ hΦ F hF
    obtain ⟨-, hcpt, -, hrim, hfr⟩ := faceHull_spec hX hP hD h2 hΦ hF hc
    have hsub : D.faceHull (φ F) Φ ⊆ closedBall 0 1 := inter_subset_left
    obtain ⟨-, hran, hsph⟩ := hhull hΦ hF
    rw [hsph]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨hran.superset ⟨z, hcpt.isClosed.frontier_subset hz, rfl⟩, ?_⟩
      rw [hfr] at hz
      rcases hz with ⟨u, hu, rfl⟩ | ⟨a, b, hab, ⟨q, e, hq, ha⟩, hz⟩
      · rcases hu with ⟨w, V, v, -, -, -, h⟩ | ⟨h, -⟩
        · exact Or.inl ⟨_, _, v, h.symm⟩
        · exact Or.inr (Or.inl h)
      · subst hq
        obtain rfl : F = D.endFace q e := eq_endFace_of_mem hΦ hF (ha ▸ hc.mem a)
          (gapSide_mem_endFace hD q e (by simp)).1
        have h0 := hM.adjacent hX hD hφ q e (t := 0) (by simp)
        obtain rfl : a = D.rimEnd φ q e 0 :=
          hc.eq_of_eq (ha.trans (chart_rimEnd hD hφ q e (by simp)).symm)
        obtain ⟨p, hp⟩ := hab.2.1
        obtain rfl := (existsUnique_adjacent hX hD hΦ hF hc (by simp) hp).unique hab h0
        rw [segment_eq_image_lineMap] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        exact Or.inr (Or.inr ⟨q, e, ⟨u, hu⟩, rfl⟩)
    · rintro x ⟨hxr, hx⟩
      obtain ⟨z, hz, rfl⟩ := hran.subset hxr
      refine ⟨z, ?_, rfl⟩
      rw [hfr]
      rcases hx with ⟨i, b, w, h⟩ | h | ⟨q, e, u, h⟩
      · obtain ⟨v, rfl⟩ := hc.exists_eq_coe (hsub hz) (Or.inl ⟨i, b, w, h⟩)
        exact Or.inl ⟨v, (hrim v).1 hz, rfl⟩
      · obtain ⟨v, rfl⟩ := hc.exists_eq_coe (hsub hz) (Or.inr h)
        exact Or.inl ⟨v, (hrim v).1 hz, rfl⟩
      · have hmF : seg q e (0, u) ∈ F := h ▸ hc.image_eq.subset ⟨z, hsub hz, rfl⟩
        obtain ⟨rfl, -⟩ := (hseg hΦ hF q e 0 u (by simp) hmF).1 (h ▸ hxr)
        obtain rfl : F = D.endFace q e :=
          eq_endFace_of_mem hΦ hF hmF (hM.faceSegment_mem hX hD hφ q e (by simp) u).1
        refine Or.inr ⟨_, _, hM.adjacent hX hD hφ q e (by simp),
          IsGapPairing.isGapEnd hD hφ q e (by simp), ?_⟩
        rw [segment_eq_image_lineMap]
        refine ⟨u, u.2, hc.injOn ?_ (hsub hz) h.symm⟩
        exact (convex_closedBall (0 : ℂ) 1).lineMap_mem
          (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
          (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) u.2

end SkeinStructure.Guts.DiscSystem

end
