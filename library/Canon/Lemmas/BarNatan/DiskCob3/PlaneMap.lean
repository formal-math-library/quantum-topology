/-
Homeomorphisms of the disc act on smoothings and on embedded cobordisms.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Basic
import Canon.Lemmas.BarNatan.DiskCob3.Family

/-!
# Homeomorphisms of the disc act on the category `Cob³(B)`

A homeomorphism `g` of the plane that moves only points of a smaller disc carries smoothings to
smoothings.  A surface is moved by a homeomorphism of `ℂ × ℝ` that is `g` on the top and `g'` on the
bottom, and up to isotopy the result depends only on `g` and `g'`.

## Main definitions

* `BarNatan.DiskCob3.IsInner g`: the homeomorphism `g` moves only points of a smaller disc.
* `BarNatan.DiskCob3.Carries g S T`: such a homeomorphism `g` carries the smoothing `S` to `T`.
* `BarNatan.DiskCob3.move hS hS' f`: the cobordism `f`, moved by `g` on the top and by `g'` on the
  bottom.
* `BarNatan.DiskCob3.traceIso hS`: the isomorphism from `S` to the smoothing to which it is carried.
-/

open Set Metric Topology CategoryTheory
open TopManifold (HasFlatChartAt)

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain mem_solidCylinder)

variable {B : Set ℂ}

/-- The homeomorphism `g` of the plane moves only points of a disc about the origin of radius less
than one. -/
def IsInner (g : ℂ ≃ₜ ℂ) : Prop :=
  ∃ r < 1, ∀ z, r < ‖z‖ → g z = z

theorem IsInner.refl : IsInner (Homeomorph.refl ℂ) :=
  ⟨0, one_pos, fun _ _ => rfl⟩

theorem IsInner.symm {g : ℂ ≃ₜ ℂ} (h : IsInner g) : IsInner g.symm := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [g.symm_apply_eq, h z hz]

theorem IsInner.trans {g g' : ℂ ≃ₜ ℂ} (h : IsInner g) (h' : IsInner g') : IsInner (g.trans g') := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  refine ⟨max r r', max_lt hr hr', fun z hz => ?_⟩
  rw [max_lt_iff] at hz
  rw [Homeomorph.trans_apply, h z hz.1, h' z hz.2]

/-- The homeomorphism `G` is `g` near and above the top of the cylinder, `g'` near and below the
bottom, and the identity near and outside the wall. -/
structure IsTrack (g g' : ℂ ≃ₜ ℂ) (G : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)) : Prop where
  top : ∃ ε > 0, ∀ z t, 1 - ε < t → G (z, t) = (g z, t)
  bottom : ∃ ε > 0, ∀ z t, t < ε → G (z, t) = (g' z, t)
  wall : ∃ r < 1, ∀ z t, r < ‖z‖ → G (z, t) = (z, t)

variable {g g' g'' h h' : ℂ ≃ₜ ℂ} {G G' H : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)}

theorem IsTrack.refl : IsTrack (Homeomorph.refl ℂ) (Homeomorph.refl ℂ) (Homeomorph.refl _) :=
  ⟨⟨1, one_pos, fun _ _ _ => rfl⟩, ⟨1, one_pos, fun _ _ _ => rfl⟩, ⟨0, one_pos, fun _ _ _ => rfl⟩⟩

theorem IsTrack.symm (hG : IsTrack g g' G) : IsTrack g.symm g'.symm G.symm := by
  obtain ⟨⟨ε, hε, h1⟩, ⟨ε', hε', h2⟩, r, hr, h3⟩ := hG
  refine ⟨⟨ε, hε, fun z t ht => ?_⟩, ⟨ε', hε', fun z t ht => ?_⟩, r, hr, fun z t hz => ?_⟩
  · rw [G.symm_apply_eq, h1 _ _ ht, g.apply_symm_apply]
  · rw [G.symm_apply_eq, h2 _ _ ht, g'.apply_symm_apply]
  · rw [G.symm_apply_eq, h3 _ _ hz]

theorem IsTrack.trans (hG : IsTrack g g' G) (hH : IsTrack h h' H) :
    IsTrack (g.trans h) (g'.trans h') (G.trans H) := by
  obtain ⟨⟨ε₁, hε₁, h1⟩, ⟨ε₂, hε₂, h2⟩, r, hr, h3⟩ := hG
  obtain ⟨⟨δ₁, hδ₁, k1⟩, ⟨δ₂, hδ₂, k2⟩, s, hs, k3⟩ := hH
  refine ⟨⟨min ε₁ δ₁, lt_min hε₁ hδ₁, fun z t ht => ?_⟩,
    ⟨min ε₂ δ₂, lt_min hε₂ hδ₂, fun z t ht => ?_⟩, max r s, max_lt hr hs, fun z t hz => ?_⟩
  · rw [Homeomorph.trans_apply, h1 z t (by linarith [min_le_left ε₁ δ₁]),
      k1 _ t (by linarith [min_le_right ε₁ δ₁]), Homeomorph.trans_apply]
  · rw [Homeomorph.trans_apply, h2 z t (by linarith [min_le_left ε₂ δ₂]),
      k2 _ t (by linarith [min_le_right ε₂ δ₂]), Homeomorph.trans_apply]
  · rw [max_lt_iff] at hz
    rw [Homeomorph.trans_apply, h3 z t hz.1, k3 z t hz.2]

theorem IsInner.isTrack_prod (hg : IsInner g) : IsTrack g g (g.prodCongr (Homeomorph.refl ℝ)) := by
  obtain ⟨r, hr, h⟩ := hg
  exact ⟨⟨1, one_pos, fun _ _ _ => rfl⟩, ⟨1, one_pos, fun _ _ _ => rfl⟩, r, hr,
    fun z t hz => Prod.ext (h z hz) rfl⟩

/-- Two homeomorphisms of a smaller disc are the two ends of a homeomorphism of the cylinder. -/
theorem exists_isTrack (hg : IsInner g) (hg' : IsInner g') : ∃ G, IsTrack g g' G := by
  have key : ∀ {g : ℂ ≃ₜ ℂ}, IsInner g → ∃ G, IsTrack (Homeomorph.refl ℂ) g G := by
    rintro g ⟨r, hr, h⟩
    obtain ⟨G, s, hs, h1, h2, h3⟩ := exists_track g hr h
    exact ⟨G, ⟨1 / 3, by norm_num, fun z t ht => h1 z t (by linarith)⟩,
      ⟨1 / 3, by norm_num, fun z t ht => h2 z t ht.le⟩, s, hs, h3⟩
  obtain ⟨G, hG⟩ := key hg
  obtain ⟨G', hG'⟩ := key hg'
  have := (hG.symm.trans hg.isTrack_prod).trans hG'
  have e1 : (((Homeomorph.refl ℂ).symm.trans g).trans (Homeomorph.refl ℂ)) = g := by
    ext z
    rfl
  have e2 : (g.symm.trans g).trans g' = g' := by
    ext z
    simp
  rw [e1, e2] at this
  exact ⟨_, this⟩

theorem IsTrack.isInner_left (hG : IsTrack g g' G) : IsInner g := by
  obtain ⟨⟨ε, hε, h1⟩, -, r, hr, h3⟩ := hG
  exact ⟨r, hr, fun z hz => congrArg Prod.fst ((h1 z 1 (by linarith)).symm.trans (h3 z 1 hz))⟩

theorem IsTrack.isInner_right (hG : IsTrack g g' G) : IsInner g' := by
  obtain ⟨-, ⟨ε, hε, h1⟩, r, hr, h3⟩ := hG
  exact ⟨r, hr, fun z hz => congrArg Prod.fst ((h1 z 0 hε).symm.trans (h3 z 0 hz))⟩

/-- Off the open cylinder a track is known by its ends. -/
theorem IsTrack.apply_of_notMem (hG : IsTrack g g' G) {p : ℂ × ℝ} (hp : p ∉ openCylinder) :
    G p = (if p.2 ≤ 0 then g' p.1 else if 1 ≤ p.2 then g p.1 else p.1, p.2) := by
  obtain ⟨z, t⟩ := p
  obtain ⟨⟨ε, hε, h1⟩, ⟨ε', hε', h2⟩, r, hr, h3⟩ := hG
  rw [mem_openCylinder] at hp
  split_ifs with h h'
  · exact h2 z t (lt_of_le_of_lt h hε')
  · have h'' : 1 ≤ t := h'
    exact h1 z t (by linarith)
  · refine h3 z t (hr.trans_le ?_)
    by_contra hz
    exact hp ⟨not_le.1 hz, not_le.1 h, not_le.1 h'⟩

theorem IsTrack.notMem (hG : IsTrack g g' G) {p : ℂ × ℝ} (hp : p ∉ openCylinder) :
    G p ∉ openCylinder := by
  rw [hG.apply_of_notMem hp]
  obtain ⟨z, t⟩ := p
  rw [mem_openCylinder] at hp ⊢
  rintro ⟨hz, h0, h1⟩
  rw [if_neg (not_le.2 h0), if_neg (not_le.2 h1)] at hz
  exact hp ⟨hz, h0, h1⟩

theorem IsTrack.mem_openCylinder_iff (hG : IsTrack g g' G) (p : ℂ × ℝ) :
    G p ∈ openCylinder ↔ p ∈ openCylinder := by
  refine ⟨fun h => by_contra fun hp => hG.notMem hp h, fun h => by_contra fun hp => ?_⟩
  have := hG.symm.notMem hp
  rw [G.symm_apply_apply] at this
  exact this h

theorem IsInner.norm_le_one (hg : IsInner g) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖g z‖ ≤ 1 := by
  obtain ⟨r, hr, h⟩ := hg
  by_contra hc
  rw [not_le] at hc
  have := g.injective (h (g z) (by linarith))
  rw [this] at hc
  linarith

theorem IsInner.norm_lt_one (hg : IsInner g) {z : ℂ} (hz : ‖z‖ < 1) : ‖g z‖ < 1 := by
  obtain ⟨r, hr, h⟩ := hg
  by_contra hc
  rw [not_lt] at hc
  have := g.injective (h (g z) (by linarith))
  rw [this] at hc
  linarith

theorem IsTrack.mem_solidCylinder (hG : IsTrack g g' G) {p : ℂ × ℝ} (hp : p ∈ solidCylinder) :
    G p ∈ solidCylinder := by
  by_cases h : p ∈ openCylinder
  · exact openCylinder_subset ((hG.mem_openCylinder_iff p).2 h)
  · rw [hG.apply_of_notMem h]
    obtain ⟨z, t⟩ := p
    have hp' := EmbeddedCob3.mem_solidCylinder.1 hp
    refine EmbeddedCob3.mem_solidCylinder.2 ⟨?_, hp'.2⟩
    split_ifs
    exacts [hG.isInner_right.norm_le_one hp'.1, hG.isInner_left.norm_le_one hp'.1, hp'.1]

theorem IsTrack.snd_le_one (hG : IsTrack g g' G) {p : ℂ × ℝ} (hp : p.2 ≤ 1) : (G p).2 ≤ 1 := by
  by_cases h : p ∈ openCylinder
  · exact (mem_interior_solidCylinder.1 ((hG.mem_openCylinder_iff p).2 h)).2.2.le
  · rwa [hG.apply_of_notMem h]

theorem IsTrack.snd_pos (hG : IsTrack g g' G) {p : ℂ × ℝ} (hp : 0 < p.2) : 0 < (G p).2 := by
  by_cases h : p ∈ openCylinder
  · exact (mem_interior_solidCylinder.1 ((hG.mem_openCylinder_iff p).2 h)).2.1
  · rwa [hG.apply_of_notMem h]

/-- Two tracks with the same ends carry a set to isotopic sets. -/
theorem IsTrack.isotopic (hG : IsTrack g g' G) (hG' : IsTrack g g' G') (C : Set (ℂ × ℝ)) :
    Isotopic (G '' C) (G' '' C) :=
  isotopic_image hG.mem_openCylinder_iff
    (fun p hp => by rw [hG.apply_of_notMem hp, hG'.apply_of_notMem hp]) C

/-- A track carries isotopic sets to isotopic sets. -/
theorem IsTrack.isotopic_image (hG : IsTrack g g' G) {C C' : Set (ℂ × ℝ)} (hC : Isotopic C C') :
    Isotopic (G '' C) (G '' C') := by
  obtain ⟨e, he, rfl⟩ := isotopic_iff.1 hC
  refine isotopic_iff.2 ⟨(G.symm.trans e).trans G, fun p hp => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, he _ (hG.symm.notMem hp),
      G.apply_symm_apply]
  · rw [image_image, image_image]
    exact image_congr fun p _ => by simp

@[simp]
theorem lower_symm_apply (z : ℂ) (t : ℝ) : lower.symm (z, t) = (z, 2⁻¹ * t) := rfl

@[simp]
theorem upper_symm_apply (z : ℂ) (t : ℝ) : upper.symm (z, t) = (z, 2⁻¹ * (t + 1)) := rfl

/-- The map that is `G'` in the lower half and `G` in the upper half of the cylinder. -/
noncomputable def stackMap (G G' : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)) (p : ℂ × ℝ) : ℂ × ℝ :=
  if p.2 ≤ 1 / 2 then lower.symm (G' (lower p)) else upper.symm (G (upper p))

theorem stackMap_of_le {p : ℂ × ℝ} (hp : p.2 ≤ 1 / 2) :
    stackMap G G' p = lower.symm (G' (lower p)) :=
  if_pos hp

theorem stackMap_of_lt {p : ℂ × ℝ} (hp : 1 / 2 < p.2) :
    stackMap G G' p = upper.symm (G (upper p)) :=
  if_neg (not_le.2 hp)

theorem IsTrack.stackMap_of_ge (hG : IsTrack g g' G) (hG' : IsTrack g' g'' G') {p : ℂ × ℝ}
    (hp : 1 / 2 ≤ p.2) : stackMap G G' p = upper.symm (G (upper p)) := by
  obtain ⟨z, t⟩ := p
  rcases hp.eq_or_lt with h | h
  · obtain rfl : 1 / 2 = t := h
    obtain ⟨-, ⟨ε, hε, h1⟩, -⟩ := hG
    obtain ⟨⟨ε', hε', h2⟩, -⟩ := hG'
    rw [stackMap_of_le le_rfl, lower_apply, upper_apply, h1 z _ (by linarith),
      h2 z _ (by linarith), lower_symm_apply, upper_symm_apply]
    norm_num
  · exact stackMap_of_lt h

theorem IsTrack.continuous_stackMap (hG : IsTrack g g' G) (hG' : IsTrack g' g'' G') :
    Continuous (stackMap G G') := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd continuous_const
    fun p hp => ?_
  rw [← hG.stackMap_of_ge hG' hp.ge, stackMap_of_le hp.le]

theorem IsTrack.stackMap_symm_stackMap (hG : IsTrack g g' G) (hG' : IsTrack g' g'' G') (p : ℂ × ℝ) :
    stackMap G.symm G'.symm (stackMap G G' p) = p := by
  rcases le_or_gt p.2 (1 / 2) with h | h
  · have h1 : (G' (lower p)).2 ≤ 1 := hG'.snd_le_one (by
      change 2 * p.2 ≤ 1
      linarith)
    rw [stackMap_of_le h, stackMap_of_le]
    · simp
    · change 2⁻¹ * (G' (lower p)).2 ≤ 1 / 2
      linarith
  · have h1 : 0 < (G (upper p)).2 := hG.snd_pos (by
      change 0 < 2 * p.2 - 1
      linarith)
    rw [stackMap_of_lt h, stackMap_of_lt]
    · simp
    · change 1 / 2 < 2⁻¹ * ((G (upper p)).2 + 1)
      linarith

/-- Two tracks that agree in the middle may be stacked. -/
theorem IsTrack.exists_stack (hG : IsTrack g g' G) (hG' : IsTrack g' g'' G') :
    ∃ H, IsTrack g g'' H ∧ ∀ C D, C ⊆ solidCylinder → D ⊆ solidCylinder →
      H '' stack C D = stack (G '' C) (G' '' D) := by
  let H : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    { toFun := stackMap G G'
      invFun := stackMap G.symm G'.symm
      left_inv := hG.stackMap_symm_stackMap hG'
      right_inv := hG.symm.stackMap_symm_stackMap hG'.symm
      continuous_toFun := hG.continuous_stackMap hG'
      continuous_invFun := hG.symm.continuous_stackMap hG'.symm }
  refine ⟨H, ⟨?_, ?_, ?_⟩, fun C D hC hD => ?_⟩
  · obtain ⟨ε, hε, h⟩ := hG.top
    refine ⟨min ε 1 / 2, by positivity, fun z t ht => ?_⟩
    have h1 := min_le_left ε 1
    have h2 := min_le_right ε 1
    change stackMap G G' (z, t) = _
    rw [stackMap_of_lt (show 1 / 2 < t by linarith), upper_apply, h z _ (by linarith),
      upper_symm_apply]
    ring_nf
  · obtain ⟨ε, hε, h⟩ := hG'.bottom
    refine ⟨min ε 1 / 2, by positivity, fun z t ht => ?_⟩
    have h1 := min_le_left ε 1
    have h2 := min_le_right ε 1
    change stackMap G G' (z, t) = _
    rw [stackMap_of_le (show t ≤ 1 / 2 by linarith), lower_apply, h z _ (by linarith),
      lower_symm_apply]
    ring_nf
  · obtain ⟨r, hr, h⟩ := hG.wall
    obtain ⟨r', hr', h'⟩ := hG'.wall
    refine ⟨max r r', max_lt hr hr', fun z t hz => ?_⟩
    rw [max_lt_iff] at hz
    change stackMap G G' (z, t) = _
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [stackMap_of_le ht, lower_apply, h' z _ hz.2, ← lower_apply, lower.symm_apply_apply]
    · rw [stackMap_of_lt ht, upper_apply, h z _ hz.1, ← upper_apply, upper.symm_apply_apply]
  · rw [stack_eq_union, stack_eq_union, image_union, image_image, image_image, image_image,
      image_image]
    congr 1
    · refine image_congr fun p hp => ?_
      change stackMap G G' (lower.symm p) = _
      rw [stackMap_of_le, lower.apply_symm_apply]
      change 2⁻¹ * p.2 ≤ 1 / 2
      linarith [(EmbeddedCob3.mem_solidCylinder.1 (hD hp)).2.2]
    · refine image_congr fun p hp => ?_
      change stackMap G G' (upper.symm p) = _
      rw [hG.stackMap_of_ge hG', upper.apply_symm_apply]
      change 1 / 2 ≤ 2⁻¹ * (p.2 + 1)
      linarith [(EmbeddedCob3.mem_solidCylinder.1 (hC hp)).2.1]

/-! ### Smoothings and cobordisms -/

/-- The homeomorphism `g` moves only points of a smaller disc and carries the smoothing `S` to the
smoothing `T`. -/
structure Carries (g : ℂ ≃ₜ ℂ) (S T : DiskCob3 B) : Prop where
  isInner : IsInner g
  image_eq : g '' S.curve = T.curve

variable {S S' S'' T T' T'' U U' : DiskCob3 B}

theorem Carries.refl (S : DiskCob3 B) : Carries (Homeomorph.refl ℂ) S S :=
  ⟨IsInner.refl, image_id _⟩

theorem Carries.symm (h : Carries g S T) : Carries g.symm T S :=
  ⟨h.isInner.symm, by rw [← h.image_eq, g.image_symm, g.injective.preimage_image]⟩

theorem Carries.trans (hS : Carries g S T) (hT : Carries h T U) : Carries (g.trans h) S U :=
  ⟨hS.isInner.trans hT.isInner, by rw [← hT.image_eq, ← hS.image_eq, image_image]; rfl⟩

theorem Carries.mem_iff (h : Carries g S T) (z : ℂ) : z ∈ T.curve ↔ g.symm z ∈ S.curve := by
  rw [← h.image_eq, g.image_eq_preimage_symm, mem_preimage]

/-- A track carries cobordisms to cobordisms. -/
theorem IsTrack.isCobordism (hG : IsTrack g g' G) (hS : Carries g S T) (hS' : Carries g' S' T')
    {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) : IsCobordism T T' (G '' C) := by
  have hmem : ∀ p, p ∈ G '' C ↔ G.symm p ∈ C := fun p => by
    rw [G.image_eq_preimage_symm, mem_preimage]
  obtain ⟨⟨ε, hε, h1⟩, ⟨ε', hε', h2⟩, r, hr, h3⟩ := hG.symm
  refine .of_radial (G.isClosedMap _ hC.isCompact.isClosed) (image_subset_iff.2 fun p hp =>
    hG.mem_solidCylinder (hC.subset_solidCylinder hp)) ?_ ?_ ?_ ?_
  · obtain ⟨δ, hδ, h⟩ := hC.exists_top
    refine ⟨min ε δ, lt_min hε hδ, fun z t ht ht' => ?_⟩
    rw [hmem, h1 z t (by linarith [min_le_left ε δ]), h _ t (by linarith [min_le_right ε δ]) ht',
      hS.mem_iff]
  · obtain ⟨δ, hδ, h⟩ := hC.exists_bottom
    refine ⟨min ε' δ, lt_min hε' hδ, fun z t ht ht' => ?_⟩
    rw [hmem, h2 z t (by linarith [min_le_left ε' δ]), h _ t ht (by linarith [min_le_right ε' δ]),
      hS'.mem_iff]
  · obtain ⟨s, hs, h⟩ := hC.exists_radial
    refine ⟨max r s, max_lt hr hs, fun z t hz hz' ht ht' => ?_⟩
    rw [max_lt_iff] at hz
    rw [hmem, h3 z t hz.1, h z t hz.2 hz' ht ht']
  · rintro _ ⟨p, hp, rfl⟩ hp'
    exact (hC.isFlat p hp ((hG.mem_openCylinder_iff p).1 hp')).image_homeomorph G

/-! ### The action on morphisms -/

/-- A homeomorphism of `ℂ × ℝ` with the ends `g` and `g'`. -/
noncomputable def track (hg : IsInner g) (hg' : IsInner g') : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (exists_isTrack hg hg').choose

theorem isTrack_track (hg : IsInner g) (hg' : IsInner g') : IsTrack g g' (track hg hg') :=
  (exists_isTrack hg hg').choose_spec

/-- The cobordism `f`, moved by a homeomorphism of `ℂ × ℝ` that is `g` on the top and `g'` on the
bottom. -/
noncomputable def move (hS : Carries g S T) (hS' : Carries g' S' T') : (S ⟶ S') → (T ⟶ T') :=
  Quotient.map (fun C => ⟨track hS.isInner hS'.isInner '' C.1,
    (isTrack_track hS.isInner hS'.isInner).isCobordism hS hS' C.2⟩)
    fun _ _ h => (isTrack_track hS.isInner hS'.isInner).isotopic_image h

theorem IsTrack.move_homMk (hG : IsTrack g g' G) (hS : Carries g S T) (hS' : Carries g' S' T')
    {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) :
    move hS hS' (homMk C hC) = homMk (G '' C) (hG.isCobordism hS hS' hC) :=
  homMk_eq_homMk.2 ((isTrack_track hS.isInner hS'.isInner).isotopic hG C)

theorem move_comp_move (hS : Carries g S T) (hS' : Carries g' S' T') (hS'' : Carries g'' S'' T'')
    (f : S ⟶ S') (f' : S' ⟶ S'') :
    move hS hS' f ≫ move hS' hS'' f' = move hS hS'' (f ≫ f') := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  obtain ⟨D, hD, rfl⟩ := exists_eq_homMk f'
  have hG := isTrack_track hS.isInner hS'.isInner
  have hG' := isTrack_track hS'.isInner hS''.isInner
  obtain ⟨H, hH, h⟩ := hG.exists_stack hG'
  rw [hG.move_homMk, hG'.move_homMk, homMk_comp_homMk, homMk_comp_homMk, hH.move_homMk]
  exact homMk_eq_homMk.2 (by rw [h C D hC.subset_solidCylinder hD.subset_solidCylinder])

theorem move_move (hS : Carries g S T) (hS' : Carries g' S' T') (hT : Carries h T U)
    (hT' : Carries h' T' U') (f : S ⟶ S') :
    move hT hT' (move hS hS' f) = move (hS.trans hT) (hS'.trans hT') f := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  have hG := isTrack_track hS.isInner hS'.isInner
  have hG' := isTrack_track hT.isInner hT'.isInner
  rw [hG.move_homMk, hG'.move_homMk, (hG.trans hG').move_homMk]
  exact homMk_eq_homMk.2 (by rw [image_image]; rfl)

@[simp]
theorem move_refl (f : S ⟶ S') : move (Carries.refl S) (Carries.refl S') f = f := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  rw [IsTrack.refl.move_homMk]
  exact homMk_eq_homMk.2 (by simpa using Isotopic.refl C)

@[simp]
theorem move_id (hS : Carries g S T) : move hS hS (𝟙 S) = 𝟙 T := by
  rw [id_eq_homMk, id_eq_homMk, hS.isInner.isTrack_prod.move_homMk]
  have : g.prodCongr (Homeomorph.refl ℝ) '' curtain S.curve = curtain T.curve := by
    rw [← hS.image_eq]
    exact (prodMap_image_prod g id S.curve (Icc 0 1)).trans (by rw [image_id]; rfl)
  exact homMk_eq_homMk.2 (by rw [this])

/-! ### Smoothings carried to each other are isomorphic -/

/-- The isomorphism from a smoothing to its image under a homeomorphism of a smaller disc. -/
noncomputable def traceIso (hS : Carries g S T) : S ≅ T where
  hom := move (Carries.refl S) hS (𝟙 S)
  inv := move hS (Carries.refl S) (𝟙 S)
  hom_inv_id := by rw [move_comp_move, Category.comp_id, move_id]
  inv_hom_id := by rw [move_comp_move, Category.comp_id, move_id]

theorem traceIso_hom (hS : Carries g S T) :
    (traceIso hS).hom = move (Carries.refl S) hS (𝟙 S) := rfl

theorem traceIso_inv (hS : Carries g S T) :
    (traceIso hS).inv = move hS (Carries.refl S) (𝟙 S) := rfl

/-- The isomorphisms `traceIso` are natural. -/
theorem traceIso_hom_comp_move (hS : Carries g S T) (hS' : Carries g' S' T') (f : S ⟶ S') :
    (traceIso hS).hom ≫ move hS hS' f = f ≫ (traceIso hS').hom := by
  conv_rhs => rw [← move_refl f]
  rw [traceIso_hom, traceIso_hom, move_comp_move, move_comp_move, Category.id_comp,
    Category.comp_id]

theorem traceIso_hom_comp_traceIso_hom (hS : Carries g S T) (hT : Carries h T U) :
    (traceIso hS).hom ≫ (traceIso hT).hom = (traceIso (hS.trans hT)).hom := by
  conv_lhs => rw [traceIso_hom hT, ← move_id hS, move_move]
  exact (move_comp_move (Carries.refl S) hS (hS.trans hT) (𝟙 S) (𝟙 S)).trans
    (by rw [Category.comp_id, traceIso_hom])

/-- Moving a cobordism is composing it with the isomorphisms `traceIso`. -/
theorem move_eq (hS : Carries g S T) (hS' : Carries g' S' T') (f : S ⟶ S') :
    move hS hS' f = (traceIso hS).inv ≫ f ≫ (traceIso hS').hom := by
  rw [← traceIso_hom_comp_move hS hS', Iso.inv_hom_id_assoc]

end BarNatan.DiskCob3
