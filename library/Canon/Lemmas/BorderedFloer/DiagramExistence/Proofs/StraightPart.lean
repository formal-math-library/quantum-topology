/-
The part below the surface straightened along the radii of the finger.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Finger
import Canon.Lemmas.Jordan.Arc

/-!
# The straightened lower part

Sliding the columns over the annulus `1 / 2 ≤ r ≤ 3 / 4` along the radii carries the part of the
manifold below the middle level outside the open column over the marked disc onto the part below
the surface of the diagram, the top, the bottom and the wall of that column onto its face.

## Main definitions

* `BorderedFloer.straightPart`, `BorderedFloer.straightFace`, `BorderedFloer.lowerFace`.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_homeomorph_straightPart`
* `BorderedFloer.IsMiddleFlow.isCompact_straightPart`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ low high c : ℝ} {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}
  {ψ : Z.Surface ≃ₜ M.carrier}

/-- The point at the height `a.1` over the polygon coordinate `a.2`. -/
def polygonColumn (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) (a : ℝ × ℂ) : W.carrier :=
  column W f δ c Θ a.1 (ψ (Z.planePoint a.2))

/-- The part below the middle level outside the open column over the marked disc. -/
def straightPart (W : BordismB M N) (f : W.carrier → ℝ) (δ high c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) : Set W.carrier :=
  {q | f q ≤ c} \ polygonColumn W f δ c Θ ψ '' (Ico 0 high ×ˢ ball 0 (1 / 2))

/-- Its top and bottom and the wall of the column. -/
def straightFace (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) : Set W.carrier :=
  ({q | f q = c} \ column W f δ c Θ c '' fingerSet ψ (ball 0 (1 / 2))) ∪
    column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ∪
      polygonColumn W f δ c Θ ψ '' (Icc 0 c ×ˢ sphere 0 (1 / 2))

/-- The surface with the boundary outside the open marked disc. -/
def lowerFace (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) : Set W.carrier :=
  fingerSurface W f δ c Θ ψ ∪ column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ

/-- The radius at which the cap has the height `a`. -/
def riseRadius (c a : ℝ) : ℝ :=
  invFunOn (capHeight c) (Icc (1 / 2) (5 / 8)) a

theorem image_capHeight (hc : 0 < c) : capHeight c '' Icc (1 / 2) (5 / 8) = Icc 0 c := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with rfl | h
    · rw [capHeight_half]
      exact ⟨le_rfl, hc.le⟩
    · exact Ioc_subset_Icc_self (capHeight_mem hc h)
  · have h := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8)
      (contDiff_capHeight c).continuous.continuousOn
    rwa [capHeight_half, capHeight_of_le c le_rfl] at h

theorem riseRadius_spec (hc : 0 < c) {a : ℝ} (ha : a ∈ Icc 0 c) :
    riseRadius c a ∈ Icc (1 / 2) (5 / 8) ∧ capHeight c (riseRadius c a) = a :=
  invFunOn_pos ((image_capHeight hc).ge ha)

theorem riseRadius_le_iff (hc : 0 < c) {a r : ℝ} (ha : a ∈ Icc 0 c) (hr : 1 / 2 ≤ r) :
    riseRadius c a ≤ r ↔ a ≤ floorHeight c r := by
  obtain ⟨hm, he⟩ := riseRadius_spec hc ha
  rcases le_or_gt (5 / 8) r with h | h
  · simp only [floorHeight_of_le hc.le h, ha.2, iff_true]
    exact hm.2.trans h
  · have hfl : floorHeight c r = capHeight c r := by
      rcases hr.eq_or_lt with rfl | h'
      · rw [floorHeight_of_le_half hc le_rfl, capHeight_half]
      · exact floorHeight_of_half_lt hc h'
    conv_rhs => rw [hfl, ← he]
    exact ((capHeight_strictMonoOn hc).le_iff_le hm.2 h.le).symm

theorem eq_floorHeight_iff (hc : 0 < c) {a r : ℝ} (ha : a ∈ Icc 0 c)
    (hr : riseRadius c a ≤ r) : a = floorHeight c r ↔ a = c ∨ r = riseRadius c a := by
  obtain ⟨hm, he⟩ := riseRadius_spec hc ha
  have hfl : ∀ {s}, s ∈ Icc (1 / 2 : ℝ) (5 / 8) → floorHeight c s = capHeight c s := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | h'
    · rw [floorHeight_of_le_half hc le_rfl, capHeight_half]
    · exact floorHeight_of_half_lt hc h'
  constructor
  · intro h
    rcases le_or_gt (5 / 8) r with h' | h'
    · exact .inl (h.trans (floorHeight_of_le hc.le h'))
    · refine .inr ((capHeight_strictMonoOn hc).injOn h'.le hm.2 ?_)
      rw [← hfl ⟨hm.1.trans hr, h'.le⟩, ← h, he]
  · rintro (rfl | rfl)
    · refine (floorHeight_of_le hc.le ?_).symm
      refine ((capHeight_strictMonoOn hc).injOn hm.2 self_mem_Iic ?_).ge.trans hr
      rw [he, capHeight_of_le _ le_rfl]
    · rw [hfl hm, he]

/-- The radius `s` moved from `[1 / 2, 3 / 4]` into `[riseRadius c a, 3 / 4]`. -/
def slideRadius (c a s : ℝ) : ℝ :=
  riseRadius c a + (4 * s - 2) * (3 / 4 - riseRadius c a)

theorem slideRadius_mem (hc : 0 < c) {a s : ℝ} (ha : a ∈ Icc 0 c)
    (hs : s ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    slideRadius c a s ∈ Icc (riseRadius c a) (3 / 4) := by
  have hm := (riseRadius_spec hc ha).1
  have h : 0 ≤ 3 / 4 - riseRadius c a := by linarith [hm.2]
  constructor <;> simp only [slideRadius] <;> nlinarith [hs.1, hs.2]

/-- The radius is continuous in the height. -/
theorem continuousOn_riseRadius (hc : 0 < c) : ContinuousOn (riseRadius c) (Icc 0 c) :=
  image_capHeight hc ▸ Jordan.continuousOn_invFunOn isCompact_Icc
    (contDiff_capHeight c).continuous.continuousOn
    ((capHeight_strictMonoOn hc).injOn.mono fun _ hr => hr.2)

/-- The point `a` slid along the radius. -/
def slidePoint (c : ℝ) (a : ℝ × ℂ) : ℝ × ℂ :=
  (a.1, (slideRadius c a.1 ‖a.2‖ / ‖a.2‖) • a.2)

theorem norm_slidePoint (hc : 0 < c) {a : ℝ × ℂ} (ha : a.1 ∈ Icc 0 c)
    (hs : ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4)) : ‖(slidePoint c a).2‖ = slideRadius c a.1 ‖a.2‖ := by
  have h := slideRadius_mem hc ha hs
  have hm := (riseRadius_spec hc ha).1
  rw [slidePoint, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [h.1, hm.1])
    (norm_nonneg _)), div_mul_cancel₀ _ (by linarith [hs.1])]

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (hψ : IsLanded W f v δ low high c Θ ψ)

include F hψ

omit [IsEmpty N.carrier] F in
theorem polygonColumn_mem_domain {a : ℝ × ℂ} (ha : a.1 ∈ Ico 0 high) (hz : ‖a.2‖ ≤ 3 / 4) :
    (a.1, ψ (Z.planePoint a.2)) ∈ columnDomain W f δ low high Θ :=
  .inr ⟨ha, hψ.disc_notMem _ hz⟩

theorem f_polygonColumn {a : ℝ × ℂ} (ha : a.1 ∈ Ico 0 high) (hz : ‖a.2‖ ≤ 3 / 4) :
    f (polygonColumn W f δ c Θ ψ a) = a.1 :=
  F.f_column (polygonColumn_mem_domain hψ ha hz)

theorem polygonColumn_eq_iff {a : ℝ × ℂ} (ha : a.1 ∈ Ico 0 high) (hz : ‖a.2‖ ≤ 3 / 4)
    {b : ℝ × ℂ} (hb : b.1 ∈ Ico 0 high) (hz' : ‖b.2‖ ≤ 3 / 4) :
    polygonColumn W f δ c Θ ψ a = polygonColumn W f δ c Θ ψ b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have h := F.injOn_column (polygonColumn_mem_domain hψ ha hz)
    (polygonColumn_mem_domain hψ hb hz') e
  exact Prod.ext (congrArg Prod.fst h :) (Z.eq_of_planePoint_eq (hz.trans_lt (by norm_num))
    (hz'.trans (by norm_num)) (ψ.injective (congrArg Prod.snd h :)))

/-- The columns over an open disc inside radius three quarters form an open set. -/
theorem isOpen_image_polygonColumn {r : ℝ} (hr : r ≤ 3 / 4) :
    IsOpen (polygonColumn W f δ c Θ ψ '' (Ico 0 high ×ˢ ball 0 r)) := by
  have hU : IsOpen (fingerSet ψ (ball 0 r)) :=
    isOpen_fingerSet ψ isOpen_ball (ball_subset_ball (by linarith))
  have he : polygonColumn W f δ c Θ ψ '' (Ico 0 high ×ˢ ball 0 r) =
      (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) ''
          (Ioo 0 high ×ˢ fingerSet ψ (ball 0 r)) ∪
        (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) ''
          (Ico 0 δ ×ˢ fingerSet ψ (ball 0 r)) := by
    ext q
    constructor
    · rintro ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩
      rcases ha.1.eq_or_lt with rfl | hpos
      · exact .inr ⟨(0, _), ⟨⟨le_rfl, F.height.pos⟩, z, hz, rfl⟩, rfl⟩
      · exact .inl ⟨(a, _), ⟨⟨hpos, ha.2⟩, z, hz, rfl⟩, rfl⟩
    · rintro (⟨⟨a, x⟩, ⟨ha, z, hz, rfl⟩, rfl⟩ | ⟨⟨a, x⟩, ⟨ha, z, hz, rfl⟩, rfl⟩)
      · exact ⟨(a, z), ⟨Ioo_subset_Ico_self ha, hz⟩, rfl⟩
      · exact ⟨(a, z), ⟨⟨ha.1, ha.2.trans (F.lt_middle.trans F.mem.2)⟩, hz⟩, rfl⟩
  rw [he]
  refine (F.isOpen_image_column (isOpen_Ioo.prod hU) fun a ha => ⟨?_, ha.1.1⟩).union
    (isOpen_image_collar (Θ := Θ) hU)
  exact hψ.fingerSet_mem_domain
    (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr)) ha.2)
    (Ioo_subset_Ico_self ha.1)

/-- The straightened part is compact. -/
theorem isCompact_straightPart : IsCompact (straightPart W f δ high c Θ ψ) :=
  ((isClosed_le F.height.contMDiff.continuous continuous_const).sdiff
    (F.isOpen_image_polygonColumn hψ (by norm_num))).isCompact

/-- Over the annulus the straightened part is all of the columns up to the middle level. -/
theorem polygonColumn_mem_straightPart {a : ℝ × ℂ} (ha : a.1 ∈ Icc 0 c)
    (hz : ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    polygonColumn W f δ c Θ ψ a ∈ straightPart W f δ high c Θ ψ := by
  have ha' : a.1 ∈ Ico 0 high := ⟨ha.1, ha.2.trans_lt F.mem.2⟩
  refine ⟨(F.f_polygonColumn hψ ha' hz.2).trans_le ha.2, ?_⟩
  rintro ⟨b, ⟨hb, hbz⟩, e⟩
  rw [mem_ball_zero_iff] at hbz
  obtain rfl := (F.polygonColumn_eq_iff hψ hb (hbz.le.trans (by norm_num)) ha' hz.2).1 e
  exact hz.1.not_gt hbz

/-- The face lies in the straightened part. -/
theorem straightFace_subset :
    straightFace W f δ c Θ ψ ⊆ straightPart W f δ high c Θ ψ := by
  have hc := F.middle_pos
  rintro q ((⟨hq, hn⟩ | ⟨y, hy, rfl⟩) | ⟨a, ⟨ha, hz⟩, rfl⟩)
  · refine ⟨hq.le, ?_⟩
    rintro ⟨⟨b, z⟩, ⟨hb, hz⟩, rfl⟩
    have hbc : b = c := (F.f_polygonColumn hψ hb
      ((mem_ball_zero_iff.1 hz).le.trans (by norm_num))).symm.trans hq
    subst hbc
    exact hn ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · have hd : ((0 : ℝ), y) ∈ columnDomain W f δ low high Θ :=
      .inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩
    refine ⟨(F.f_column hd).trans_le hc.le, ?_⟩
    rintro ⟨⟨b, z⟩, ⟨hb, hz⟩, e⟩
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ ψ (Z.planePoint z) = y := Prod.ext_iff.1
      (F.injOn_column (polygonColumn_mem_domain hψ (a := (b, z)) hb
        ((mem_ball_zero_iff.1 hz).le.trans (by norm_num))) hd e)
    exact hy ⟨z, hz, rfl⟩
  · refine F.polygonColumn_mem_straightPart hψ ha ?_
    rw [mem_sphere_zero_iff_norm.1 hz]
    norm_num

/-- Over the annulus the lower part is the columns up to the cap. -/
theorem polygonColumn_mem_lowerPart_iff {a : ℝ × ℂ} (ha : a.1 ∈ Icc 0 c)
    (hz : ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    polygonColumn W f δ c Θ ψ a ∈ lowerPart W f δ c Θ ψ ↔ a.1 ≤ floorHeight c ‖a.2‖ := by
  have hc := F.middle_pos
  have ha' : a.1 ∈ Ico 0 high := ⟨ha.1, ha.2.trans_lt F.mem.2⟩
  have hfa := F.f_polygonColumn hψ ha' hz.2
  constructor
  · rintro ⟨-, hrem⟩
    by_contra hlt
    rw [not_le] at hlt
    refine hrem ⟨(a.1, _), ⟨ha, .inr ⟨⟨a.2, mem_closedBall_zero_iff.2 (not_lt.1 fun h => ?_), rfl⟩,
      ?_⟩⟩, rfl⟩
    · rw [floorHeight_of_le hc.le h.le] at hlt
      exact hlt.not_ge ha.2
    · show fingerTop c ψ _ < a.1
      rw [fingerTop_planePoint c ψ (hz.2.trans (by norm_num))]
      exact hlt
  · intro hle
    refine ⟨hfa.trans_le ha.2, ?_⟩
    rintro ⟨⟨b, x⟩, ⟨hb, hx⟩, e⟩
    obtain ⟨z, hzb, rfl⟩ : x ∈ fingerSet ψ (closedBall 0 (5 / 8)) :=
      hx.elim (fun h => image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))) h) And.left
    rw [mem_closedBall_zero_iff] at hzb
    obtain rfl := (F.polygonColumn_eq_iff hψ (a := (b, z)) ⟨hb.1, hb.2.trans_lt F.mem.2⟩
      (hzb.trans (by norm_num)) ha' hz.2).1 e
    rcases hx with hx | ⟨-, hlt⟩
    · exact hz.1.not_gt (mem_ball_zero_iff.1 ((mem_fingerSet_iff ψ (hzb.trans_lt (by norm_num))
        ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)).1 hx))
    · change fingerTop c ψ _ < b at hlt
      rw [fingerTop_planePoint c ψ (hzb.trans (by norm_num))] at hlt
      exact hlt.not_ge hle

/-- Over the annulus the face of the straightened part is top, bottom and wall. -/
theorem polygonColumn_mem_straightFace_iff {a : ℝ × ℂ} (ha : a.1 ∈ Icc 0 c)
    (hz : ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    polygonColumn W f δ c Θ ψ a ∈ straightFace W f δ c Θ ψ ↔
      a.1 = c ∨ a.1 = 0 ∨ ‖a.2‖ = 1 / 2 := by
  have hc := F.middle_pos
  have ha' : a.1 ∈ Ico 0 high := ⟨ha.1, ha.2.trans_lt F.mem.2⟩
  have hfa := F.f_polygonColumn hψ ha' hz.2
  constructor
  · rintro ((⟨hq, -⟩ | ⟨y, -, e⟩) | ⟨b, ⟨hb, hbz⟩, e⟩)
    · exact .inl (hfa.symm.trans hq)
    · refine .inr (.inl (hfa.symm.trans ((congrArg f e).symm.trans ?_)))
      exact F.f_column (a := (0, y)) (.inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩)
    · rw [mem_sphere_zero_iff_norm] at hbz
      obtain rfl := (F.polygonColumn_eq_iff hψ (a := b) ⟨hb.1, hb.2.trans_lt F.mem.2⟩
        (hbz.le.trans (by norm_num)) ha' hz.2).1 e
      exact .inr (.inr hbz)
  · rintro (h | h | h)
    · refine .inl (.inl ⟨hfa.trans h, ?_⟩)
      rintro ⟨_, ⟨z, hzb, rfl⟩, e⟩
      rw [mem_ball_zero_iff] at hzb
      obtain rfl := (F.polygonColumn_eq_iff hψ (a := (c, z)) ⟨hc.le, F.mem.2⟩
        (hzb.le.trans (by norm_num)) ha' hz.2).1 e
      exact hz.1.not_gt hzb
    · refine .inl (.inr ⟨ψ (Z.planePoint a.2), fun hm => hz.1.not_gt (mem_ball_zero_iff.1
        ((mem_fingerSet_iff ψ (hz.2.trans_lt (by norm_num))
          ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)).1 hm)), ?_⟩)
      show column W f δ c Θ 0 _ = column W f δ c Θ a.1 _
      rw [h]
    · exact .inr ⟨a, ⟨ha, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

/-- Over the annulus, below the cap, the face of the lower part is the bottom and the cap. -/
theorem polygonColumn_mem_lowerFace_iff {a : ℝ × ℂ} (ha : a.1 ∈ Icc 0 c)
    (hz : ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    polygonColumn W f δ c Θ ψ a ∈ lowerFace W f δ c Θ ψ ↔
      a.1 = 0 ∨ a.1 = floorHeight c ‖a.2‖ := by
  have hc := F.middle_pos
  have ha' : a.1 ∈ Ico 0 high := ⟨ha.1, ha.2.trans_lt F.mem.2⟩
  have hfa := F.f_polygonColumn hψ ha' hz.2
  have htop := fingerTop_planePoint c ψ (z := a.2) (hz.2.trans (by norm_num))
  constructor
  · rintro ((⟨hq, hn⟩ | ⟨x, ⟨z, ⟨hzb, -⟩, rfl⟩, e⟩) | ⟨y, -, e⟩)
    · refine .inr (hfa.symm.trans (hq.trans
        (floorHeight_of_le hc.le (not_lt.1 fun h => hn ?_)).symm))
      refine ⟨_, ⟨a.2, mem_ball_zero_iff.2 h, rfl⟩, ?_⟩
      show column W f δ c Θ c _ = column W f δ c Θ a.1 _
      rw [hfa.symm.trans hq]
    · rw [mem_closedBall_zero_iff] at hzb
      have ht := fingerTop_mem hc ψ (ψ (Z.planePoint z))
      obtain rfl := (F.polygonColumn_eq_iff hψ
        (a := (fingerTop c ψ (ψ (Z.planePoint z)), z)) ⟨ht.1, ht.2.trans_lt F.mem.2⟩
        (hzb.trans (by norm_num)) ha' hz.2).1 e
      exact .inr htop
    · refine .inl (hfa.symm.trans ((congrArg f e).symm.trans ?_))
      exact F.f_column (a := (0, y)) (.inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩)
  · rintro (h | h)
    · refine .inr ⟨ψ (Z.planePoint a.2), fun hm => hz.1.not_gt (mem_ball_zero_iff.1
        ((mem_fingerSet_iff ψ (hz.2.trans_lt (by norm_num))
          ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)).1 hm)), ?_⟩
      show column W f δ c Θ 0 _ = column W f δ c Θ a.1 _
      rw [h]
    · refine .inl ?_
      rcases lt_or_ge ‖a.2‖ (5 / 8) with hlt | hge
      · refine .inr ⟨_, ⟨a.2, ⟨mem_closedBall_zero_iff.2 hlt.le,
          fun hb => hz.1.not_gt (mem_ball_zero_iff.1 hb)⟩, rfl⟩, ?_⟩
        show column W f δ c Θ (fingerTop c ψ _) _ = column W f δ c Θ a.1 _
        rw [htop, h]
      · refine .inl ⟨hfa.trans (h.trans (floorHeight_of_le hc.le hge)), ?_⟩
        rintro ⟨_, ⟨z, hzb, rfl⟩, e⟩
        rw [mem_ball_zero_iff] at hzb
        obtain rfl := (F.polygonColumn_eq_iff hψ (a := (c, z)) ⟨hc.le, F.mem.2⟩
          (hzb.le.trans (by norm_num)) ha' hz.2).1 e
        exact hge.not_gt hzb

/-- **Straightening the lower part.**  A homeomorphism carries the straightened part onto the
part below the surface, face onto face.  It fixes the points outside the columns over the disc of
radius three quarters and over the annulus keeps heights and directions. -/
theorem exists_homeomorph_straightPart :
    ∃ Q : straightPart W f δ high c Θ ψ ≃ₜ lowerPart W f δ c Θ ψ,
      (∀ x : straightPart W f δ high c Θ ψ,
        (x : W.carrier) ∈ straightFace W f δ c Θ ψ ↔ (Q x : W.carrier) ∈ lowerFace W f δ c Θ ψ) ∧
      (∀ x : straightPart W f δ high c Θ ψ,
        (x : W.carrier) ∉ polygonColumn W f δ c Θ ψ '' (Icc 0 c ×ˢ closedBall 0 (3 / 4)) →
          (Q x : W.carrier) = x) ∧
      ∀ a : ℝ × ℂ, a.1 ∈ Icc 0 c → ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4) →
        ∀ hx, (Q ⟨polygonColumn W f δ c Θ ψ a, hx⟩ : W.carrier) =
          polygonColumn W f δ c Θ ψ (slidePoint c a) := by
  classical
  have hc := F.middle_pos
  have hch := F.mem.2
  set g := polygonColumn W f δ c Θ ψ
  set A : Set (ℝ × ℂ) := Icc 0 c ×ˢ ((fun z : ℂ => ‖z‖) ⁻¹' Icc (1 / 2) (3 / 4))
  have hAsub : A ⊆ Icc 0 c ×ˢ closedBall 0 (3 / 4) := fun a ha =>
    ⟨ha.1, mem_closedBall_zero_iff.2 ha.2.2⟩
  have hAc : IsCompact A :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) (3 / 4))).of_isClosed_subset
    (isClosed_Icc.prod (isClosed_Icc.preimage continuous_norm)) hAsub
  have hIco : Icc 0 c ⊆ Ico 0 high := fun a ha => ⟨ha.1, ha.2.trans_lt hch⟩
  have hgc : ContinuousOn g A := by
    refine F.continuousOn_column.comp (continuousOn_fst.prodMk (ψ.continuous.comp_continuousOn
      (Z.continuousOn_planePoint.comp continuousOn_snd fun a ha => ?_))) fun a ha =>
        polygonColumn_mem_domain hψ (hIco ha.1) ha.2.2
    exact mem_closedBall_zero_iff.2 (ha.2.2.trans (by norm_num))
  have hinj : ∀ a ∈ A, ∀ b ∈ A, g a = g b → a = b := fun a ha b hb e =>
    (F.polygonColumn_eq_iff hψ (hIco ha.1) ha.2.2 (hIco hb.1) hb.2.2).1 e
  have hslide : ∀ a ∈ A, slidePoint c a ∈ A ∧ riseRadius c a.1 ≤ ‖(slidePoint c a).2‖ := by
    intro a ha
    have h := slideRadius_mem hc ha.1 ha.2
    have hn := norm_slidePoint hc ha.1 ha.2
    refine ⟨⟨ha.1, ?_⟩, hn ▸ h.1⟩
    show ‖(slidePoint c a).2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4)
    rw [hn]
    exact ⟨(riseRadius_spec hc ha.1).1.1.trans h.1, h.2⟩
  set P : W.carrier → W.carrier := fun q =>
    if hq : q ∈ g '' A then g (slidePoint c hq.choose) else q
  have hP : ∀ a ∈ A, P (g a) = g (slidePoint c a) := fun a ha => by
    have hq : g a ∈ g '' A := mem_image_of_mem g ha
    simp only [P, dif_pos hq]
    exact congrArg (fun b => g (slidePoint c b)) (hinj _ hq.choose_spec.1 _ ha hq.choose_spec.2)
  set O := g '' (Ico 0 high ×ˢ ball 0 (3 / 4))
  set K₀ := {q | f q ≤ c} \ O
  have hK₀ : IsClosed K₀ := (isClosed_le F.height.contMDiff.continuous continuous_const).sdiff
    (F.isOpen_image_polygonColumn hψ le_rfl)
  have hid : ∀ q ∈ K₀, P q = q := by
    rintro q ⟨-, hO⟩
    by_cases hm : q ∈ g '' A
    · obtain ⟨a, ha, rfl⟩ := hm
      rw [hP a ha]
      have h34 : ‖a.2‖ = 3 / 4 := le_antisymm ha.2.2 (not_lt.1 fun h =>
        hO ⟨a, ⟨hIco ha.1, mem_ball_zero_iff.2 h⟩, rfl⟩)
      refine congrArg g (Prod.ext rfl ?_)
      show (slideRadius c a.1 ‖a.2‖ / ‖a.2‖) • a.2 = a.2
      rw [slideRadius, h34]
      norm_num
    · simp only [P, dif_neg hm]
  have hstraight : straightPart W f δ high c Θ ψ = K₀ ∪ g '' A := by
    ext q
    constructor
    · rintro ⟨hq, hn⟩
      by_cases hO : q ∈ O
      · obtain ⟨a, ⟨ha, hz⟩, rfl⟩ := hO
        have hz' := mem_ball_zero_iff.1 hz
        refine .inr ⟨a, ⟨⟨ha.1, ?_⟩, ⟨not_lt.1 fun h => hn ⟨a, ⟨ha, mem_ball_zero_iff.2 h⟩, rfl⟩,
          hz'.le⟩⟩, rfl⟩
        rw [← F.f_polygonColumn hψ ha hz'.le]
        exact hq
      · exact .inl ⟨hq, hO⟩
    · rintro (⟨hq, hO⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨hq, fun h => hO
          (image_mono (prod_mono Subset.rfl (ball_subset_ball (by norm_num))) h)⟩
      · exact F.polygonColumn_mem_straightPart hψ ha.1 ha.2
  have hlow : lowerPart W f δ c Θ ψ = K₀ ∪ g '' {a ∈ A | a.1 ≤ floorHeight c ‖a.2‖} := by
    ext q
    constructor
    · intro hq
      by_cases hO : q ∈ O
      · obtain ⟨a, ⟨ha, hz⟩, rfl⟩ := hO
        have hz' := mem_ball_zero_iff.1 hz
        have hfa := F.f_polygonColumn hψ ha hz'.le
        have hac : a.1 ∈ Icc 0 c := ⟨ha.1, hfa ▸ hq.1⟩
        have hhalf : 1 / 2 ≤ ‖a.2‖ := not_lt.1 fun h =>
          hq.2 ⟨(a.1, _), ⟨hac, .inl ⟨a.2, mem_ball_zero_iff.2 h, rfl⟩⟩, rfl⟩
        exact .inr ⟨a, ⟨⟨hac, hhalf, hz'.le⟩,
          (F.polygonColumn_mem_lowerPart_iff hψ hac ⟨hhalf, hz'.le⟩).1 hq⟩, rfl⟩
      · exact .inl ⟨hq.1, hO⟩
    · rintro (⟨hq, hO⟩ | ⟨a, ⟨ha, hle⟩, rfl⟩)
      · refine ⟨hq, ?_⟩
        rintro ⟨⟨b, x⟩, ⟨hb, hx⟩, rfl⟩
        obtain ⟨z, hzb, rfl⟩ : x ∈ fingerSet ψ (closedBall 0 (5 / 8)) :=
          hx.elim (fun h => image_mono (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by norm_num))) h) And.left
        exact hO ⟨(b, z), ⟨hIco hb, closedBall_subset_ball (by norm_num) hzb⟩, rfl⟩
      · exact (F.polygonColumn_mem_lowerPart_iff hψ ha.1 ha.2).2 hle
  have hcont : ContinuousOn (slidePoint c) A := by
    have h1 : ContinuousOn (fun a : ℝ × ℂ => riseRadius c a.1) A :=
      (continuousOn_riseRadius hc).comp continuousOn_fst fun a ha => ha.1
    have h2 : ContinuousOn (fun a : ℝ × ℂ => ‖a.2‖) A :=
      (continuous_norm.comp continuous_snd).continuousOn
    exact continuousOn_fst.prodMk
      (((h1.add (((continuousOn_const.mul h2).sub continuousOn_const).mul
      (continuousOn_const.sub h1))).div h2 fun a ha => by linarith [ha.2.1]).smul continuousOn_snd)
  have hgA : ContinuousOn P (g '' A) := by
    have hcomp : ContinuousOn (P ∘ g) A :=
      (hgc.comp hcont fun a ha => (hslide a ha).1).congr hP
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨g '' (A ∩ (P ∘ g) ⁻¹' t), ?_, ?_⟩
    · exact ((hAc.of_isClosed_subset (hcomp.preimage_isClosed_of_isClosed hAc.isClosed ht)
        inter_subset_left).image_of_continuousOn (hgc.mono inter_subset_left)).isClosed
    · ext q
      constructor
      · rintro ⟨hq, a, ha, rfl⟩
        exact ⟨⟨a, ⟨ha, hq⟩, rfl⟩, a, ha, rfl⟩
      · rintro ⟨⟨a, ⟨ha, hat⟩, rfl⟩, -⟩
        exact ⟨hat, a, ha, rfl⟩
  have hPc : ContinuousOn P (straightPart W f δ high c Θ ψ) := hstraight ▸
    (continuousOn_id.congr hid).union_of_isClosed hgA hK₀
      (hAc.image_of_continuousOn hgc).isClosed
  have hmaps : MapsTo P (straightPart W f δ high c Θ ψ) (lowerPart W f δ c Θ ψ) := fun q hq => by
    rw [hlow]
    rw [hstraight] at hq
    rcases hq with hq | ⟨a, ha, rfl⟩
    · exact .inl ((hid q hq).symm ▸ hq)
    · rw [hP a ha]
      obtain ⟨h1, h2⟩ := hslide a ha
      exact .inr ⟨_, ⟨h1, (riseRadius_le_iff hc ha.1 h1.2.1).1 h2⟩, rfl⟩
  have hPinj : InjOn P (straightPart W f δ high c Θ ψ) := by
    intro q hq q' hq' e
    rw [hstraight] at hq hq'
    have key : ∀ a ∈ A, ∀ q' ∈ K₀, g (slidePoint c a) = q' → g a = q' := fun a ha q' hq' e => by
      obtain ⟨h1, -⟩ := hslide a ha
      have h34 : ‖(slidePoint c a).2‖ = 3 / 4 := le_antisymm h1.2.2 (not_lt.1 fun h =>
        (e ▸ hq').2 ⟨_, ⟨hIco h1.1, mem_ball_zero_iff.2 h⟩, rfl⟩)
      rw [norm_slidePoint hc ha.1 ha.2, slideRadius] at h34
      have hs : ‖a.2‖ = 3 / 4 := by
        have := (riseRadius_spec hc ha.1).1.2
        nlinarith [ha.2.2]
      refine Eq.trans ?_ e
      refine congrArg g (Prod.ext rfl ?_)
      show a.2 = (slideRadius c a.1 ‖a.2‖ / ‖a.2‖) • a.2
      rw [slideRadius, hs]
      norm_num
    rcases hq with hq | ⟨a, ha, rfl⟩ <;> rcases hq' with hq' | ⟨b, hb, rfl⟩
    · rwa [hid q hq, hid q' hq'] at e
    · rw [hid q hq, hP b hb] at e
      exact (key b hb q hq e.symm).symm
    · rw [hP a ha, hid q' hq'] at e
      exact key a ha q' hq' e
    · rw [hP a ha, hP b hb] at e
      have e' := hinj _ (hslide a ha).1 _ (hslide b hb).1 e
      have h1 : a.1 = b.1 := (congrArg Prod.fst e' :)
      have h2 := congrArg (fun w : ℝ × ℂ => ‖w.2‖) e'
      simp only [norm_slidePoint hc ha.1 ha.2, norm_slidePoint hc hb.1 hb.2, slideRadius, h1] at h2
      have hn : ‖a.2‖ = ‖b.2‖ := by
        have := (riseRadius_spec hc hb.1).1.2
        nlinarith
      have h3 : (slideRadius c a.1 ‖a.2‖ / ‖a.2‖) • a.2 =
          (slideRadius c b.1 ‖b.2‖ / ‖b.2‖) • b.2 := congrArg Prod.snd e'
      rw [h1, hn] at h3
      refine congrArg g (Prod.ext h1 (smul_right_injective ℂ (div_ne_zero ?_ ?_) h3))
      · linarith [(slideRadius_mem hc hb.1 hb.2).1, (riseRadius_spec hc hb.1).1.1]
      · linarith [hb.2.1]
  have hsurj : SurjOn P (straightPart W f δ high c Θ ψ) (lowerPart W f δ c Θ ψ) := by
    rw [hlow, hstraight]
    rintro q (hq | ⟨b, ⟨hb, hle⟩, rfl⟩)
    · exact ⟨q, .inl hq, hid q hq⟩
    · have hG := (riseRadius_spec hc hb.1).1
      have hGle := (riseRadius_le_iff hc hb.1 hb.2.1).2 hle
      set s := ((‖b.2‖ - riseRadius c b.1) / (3 / 4 - riseRadius c b.1) + 2) / 4
      have hd : (0 : ℝ) < 3 / 4 - riseRadius c b.1 := by linarith [hG.2]
      have hq1 : (‖b.2‖ - riseRadius c b.1) / (3 / 4 - riseRadius c b.1) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith [hb.2.2])⟩
      have hs : s ∈ Icc (1 / 2 : ℝ) (3 / 4) := ⟨by simp only [s]; linarith [hq1.1],
        by simp only [s]; linarith [hq1.2]⟩
      have hb0 : ‖b.2‖ ≠ 0 := by linarith [hb.2.1]
      set w : ℝ × ℂ := (b.1, (s / ‖b.2‖) • b.2)
      have hw : ‖w.2‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hs.1]) (norm_nonneg _)),
          div_mul_cancel₀ _ hb0]
      have hwA : w ∈ A := ⟨hb.1, show ‖w.2‖ ∈ _ from hw ▸ hs⟩
      refine ⟨g w, .inr ⟨w, hwA, rfl⟩, (hP w hwA).trans (congrArg g (Prod.ext rfl ?_))⟩
      show (slideRadius c b.1 ‖w.2‖ / ‖w.2‖) • (s / ‖b.2‖) • b.2 = b.2
      have hslid : slideRadius c b.1 s = ‖b.2‖ := by
        simp only [slideRadius, s]
        rw [show ∀ x : ℝ, 4 * ((x + 2) / 4) - 2 = x from fun x => by ring, div_mul_cancel₀ _ hd.ne']
        ring
      rw [hw, hslid, smul_smul, div_mul_div_cancel₀ (by linarith [hs.1] : s ≠ 0),
        div_self hb0, one_smul]
  have : CompactSpace (straightPart W f δ high c Θ ψ) :=
    isCompact_iff_compactSpace.1 (F.isCompact_straightPart hψ)
  let Qe : straightPart W f δ high c Θ ψ ≃ lowerPart W f δ c Θ ψ :=
    BijOn.equiv P ⟨hmaps, hPinj, hsurj⟩
  have hQc : Continuous Qe :=
    (hPc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Qe) hQc, fun ⟨q, hq⟩ => ?_, fun x hx => ?_,
    fun a ha hz hx => hP a ⟨ha, hz⟩⟩
  · show q ∈ _ ↔ P q ∈ _
    have hcap : ∀ {a}, a ∈ A → g a ∈ O ∨ g a ∈ K₀ := fun {a} ha => by
      by_cases h : g a ∈ O
      exacts [.inl h, .inr ⟨(hstraight ▸ Or.inr ⟨a, ha, rfl⟩ :
        g a ∈ straightPart W f δ high c Θ ψ).1, h⟩]
    by_cases hm : q ∈ g '' A
    · obtain ⟨a, ha, rfl⟩ := hm
      obtain ⟨h1, h2⟩ := hslide a ha
      rw [hP a ha, F.polygonColumn_mem_straightFace_iff hψ ha.1 ha.2,
        F.polygonColumn_mem_lowerFace_iff hψ h1.1 h1.2]
      show _ ↔ a.1 = 0 ∨ a.1 = _
      rw [eq_floorHeight_iff hc ha.1 h2, norm_slidePoint hc ha.1 ha.2]
      have hG := (riseRadius_spec hc ha.1).1.2
      constructor
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr (by rw [slideRadius, h]; ring))
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · simp only [slideRadius, add_eq_left, mul_eq_zero] at h
          rcases h with h | h
          · exact .inr (.inr (by linarith))
          · linarith
    · have hqK : q ∈ K₀ := ((hstraight ▸ hq : q ∈ K₀ ∪ g '' A)).resolve_right hm
      rw [hid q hqK]
      constructor
      · rintro ((⟨hfq, -⟩ | h) | ⟨a, ⟨ha, hs⟩, rfl⟩)
        · refine .inl (.inl ⟨hfq, ?_⟩)
          rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact hqK.2 ⟨(c, z), ⟨⟨hc.le, hch⟩, ball_subset_ball (by norm_num) hz⟩, rfl⟩
        · exact .inr h
        · exact absurd ⟨a, ⟨hIco ha, mem_ball_zero_iff.2
            ((mem_sphere_zero_iff_norm.1 hs).trans_lt (by norm_num))⟩, rfl⟩ hqK.2
      · rintro ((⟨hfq, -⟩ | ⟨_, ⟨z, ⟨hz, -⟩, rfl⟩, rfl⟩) | h)
        · refine .inl (.inl ⟨hfq, ?_⟩)
          rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact hqK.2 ⟨(c, z), ⟨⟨hc.le, hch⟩, ball_subset_ball (by norm_num) hz⟩, rfl⟩
        · exact absurd ⟨(_, z), ⟨hIco (fingerTop_mem hc ψ _),
            closedBall_subset_ball (by norm_num) hz⟩, rfl⟩ hqK.2
        · exact .inl (.inr h)
  · show P x = x
    exact hid _ (((hstraight ▸ x.2 : (x : W.carrier) ∈ K₀ ∪ g '' A)).resolve_right
      fun hm => hx (image_mono hAsub hm))

end IsMiddleFlow

end BorderedFloer
