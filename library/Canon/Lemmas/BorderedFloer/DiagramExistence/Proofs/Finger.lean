/-
The finger along the marked disc cuts the manifold into an upper and a lower part.
-/
import Canon.BorderedFloer.BorderedManifold
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonCharts
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.LandedDisc
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceQuotient
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen

/-!
# The finger

Over a landed parametrisation of the boundary the columns over the marked disc, cut off below by
the height of the cap, are taken from the part below the middle level and added to the part
above.  The two parts so obtained meet in
the surface of the diagram with its boundary circle, and they meet the boundary in the marked
disc and in the rest.

## Main definitions

* `BorderedFloer.floorHeight`, `BorderedFloer.fingerTop`, `BorderedFloer.upperPart`,
  `BorderedFloer.lowerPart`, `BorderedFloer.fingerSurface`.

## Main results

* `BorderedFloer.IsMiddleFlow.continuousOn_column`, `isOpen_image_column`.
* `BorderedFloer.upperPart_union_lowerPart`, `upperPart_inter_lowerPart`,
  `upperPart_inter_boundary`, `lowerPart_inter_boundary`, `isCompact_lowerPart`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ low high c : ℝ} {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}

/-- The height of the cap, continued by zero inside radius one half. -/
def floorHeight (c r : ℝ) : ℝ :=
  max 0 (capHeight c r)

theorem continuous_floorHeight (c : ℝ) : Continuous (floorHeight c) :=
  continuous_const.max (contDiff_capHeight c).continuous

theorem floorHeight_of_le_half (hc : 0 < c) {r : ℝ} (hr : r ≤ 1 / 2) : floorHeight c r = 0 :=
  max_eq_left <| capHeight_half c ▸ (capHeight_strictMonoOn hc).monotoneOn
    (show r ∈ Iic (5 / 8 : ℝ) from hr.trans (by norm_num))
    (show (1 / 2 : ℝ) ∈ Iic (5 / 8 : ℝ) by norm_num) hr

theorem floorHeight_of_le (hc : 0 ≤ c) {r : ℝ} (hr : 5 / 8 ≤ r) : floorHeight c r = c := by
  rw [floorHeight, capHeight_of_le c hr, max_eq_right hc]

theorem floorHeight_of_half_lt (hc : 0 < c) {r : ℝ} (hr : 1 / 2 < r) :
    floorHeight c r = capHeight c r :=
  max_eq_right (capHeight_mem hc hr).1.le

theorem floorHeight_mem (hc : 0 < c) (r : ℝ) : floorHeight c r ∈ Icc 0 c := by
  rcases le_or_gt r (1 / 2) with h | h
  · rw [floorHeight_of_le_half hc h]
    exact ⟨le_rfl, hc.le⟩
  · rw [floorHeight_of_half_lt hc h]
    exact Ioc_subset_Icc_self (capHeight_mem hc h)

/-- The profile of the finger as a function on the surface of the circle. -/
def surfaceTop (Z : PointedMatchedCircle k) (c : ℝ) : Z.Surface → ℝ :=
  Quot.lift (fun z : closedBall (0 : ℂ) 1 => floorHeight c ‖(z : ℂ)‖) fun x y h => by
    have hxy : ‖(x : ℂ)‖ = 1 ∧ ‖(y : ℂ)‖ = 1 := by
      rcases h with ⟨p, u, -, hx, hy⟩ | ⟨hx, -, hy, -⟩
      · exact ⟨hx ▸ PointedMatchedCircle.norm_sidePoint_eq _ _,
          hy ▸ PointedMatchedCircle.norm_sidePoint_eq _ _⟩
      · exact ⟨hx, hy⟩
    simp only [hxy.1, hxy.2]

/-- The top of the finger over a point of the start. -/
def fingerTop (c : ℝ) (ψ : Z.Surface ≃ₜ M.carrier) (x : M.carrier) : ℝ :=
  surfaceTop Z c (ψ.symm x)

/-- The image of a set of the plane in the start. -/
def fingerSet (ψ : Z.Surface ≃ₜ M.carrier) (s : Set ℂ) : Set M.carrier :=
  (fun z => ψ (Z.planePoint z)) '' s

/-- The part above: the upper side of the middle level with the finger. -/
def upperPart (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ) (Θ : ℝ → W.carrier → W.carrier)
    (ψ : Z.Surface ≃ₜ M.carrier) : Set W.carrier :=
  {q | c ≤ f q} ∪ (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) ''
    {a | a.2 ∈ fingerSet ψ (closedBall 0 (5 / 8)) ∧ a.1 ∈ Icc (fingerTop c ψ a.2) c}

/-- The part below: the lower side of the middle level without the finger. -/
def lowerPart (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ) (Θ : ℝ → W.carrier → W.carrier)
    (ψ : Z.Surface ≃ₜ M.carrier) : Set W.carrier :=
  {q | f q ≤ c} \ (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) ''
    {a | a.1 ∈ Icc 0 c ∧ (a.2 ∈ fingerSet ψ (ball 0 (1 / 2)) ∨
      a.2 ∈ fingerSet ψ (closedBall 0 (5 / 8)) ∧ fingerTop c ψ a.2 < a.1)}

/-- The surface: the middle level off the finger, and the top of the finger. -/
def fingerSurface (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) : Set W.carrier :=
  {q | f q = c ∧ q ∉ column W f δ c Θ c '' fingerSet ψ (ball 0 (5 / 8))} ∪
    (fun x => column W f δ c Θ (fingerTop c ψ x) x) ''
      fingerSet ψ (closedBall 0 (5 / 8) \ ball 0 (1 / 2))

theorem fingerTop_planePoint (c : ℝ) (ψ : Z.Surface ≃ₜ M.carrier) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    fingerTop c ψ (ψ (Z.planePoint z)) = floorHeight c ‖z‖ := by
  rw [fingerTop, ψ.symm_apply_apply, Z.planePoint_of_le hz]
  rfl

theorem continuous_fingerTop (c : ℝ) (ψ : Z.Surface ≃ₜ M.carrier) :
    Continuous (fingerTop c ψ) :=
  (continuous_quot_lift _ ((continuous_floorHeight c).comp
    (continuous_norm.comp continuous_subtype_val))).comp ψ.symm.continuous

theorem exists_planePoint_eq (x : Z.Surface) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ Z.planePoint z = x := by
  obtain ⟨z, rfl⟩ := Quot.exists_rep x
  exact ⟨z, mem_closedBall_zero_iff.1 z.2,
    by rw [Z.planePoint_of_le (mem_closedBall_zero_iff.1 z.2)]; rfl⟩

theorem fingerTop_mem (hc : 0 < c) (ψ : Z.Surface ≃ₜ M.carrier) (x : M.carrier) :
    fingerTop c ψ x ∈ Icc 0 c := by
  obtain ⟨z, hz, hzx⟩ := exists_planePoint_eq (ψ.symm x)
  rw [fingerTop, ← hzx, Z.planePoint_of_le hz]
  exact floorHeight_mem hc _

theorem mem_fingerSet_iff (ψ : Z.Surface ≃ₜ M.carrier) {z : ℂ} (hz : ‖z‖ < 1) {s : Set ℂ}
    (hs : s ⊆ closedBall 0 1) : ψ (Z.planePoint z) ∈ fingerSet ψ s ↔ z ∈ s := by
  refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
  rintro ⟨w, hw, he⟩
  rwa [Z.eq_of_planePoint_eq hz (mem_closedBall_zero_iff.1 (hs hw)) (ψ.injective he).symm]

theorem isOpen_fingerSet (ψ : Z.Surface ≃ₜ M.carrier) {s : Set ℂ} (hs : IsOpen s)
    (h1 : s ⊆ ball 0 1) : IsOpen (fingerSet ψ s) := by
  have he : fingerSet ψ s = ψ '' (Z.discEmb '' (Subtype.val ⁻¹' s)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, h1 hz⟩, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [he]
  exact ψ.isOpenMap _ (Z.isOpenEmbedding_discEmb.isOpenMap _ (hs.preimage continuous_subtype_val))

theorem isCompact_fingerSet (ψ : Z.Surface ≃ₜ M.carrier) {s : Set ℂ} (hs : IsCompact s)
    (h1 : s ⊆ closedBall 0 1) : IsCompact (fingerSet ψ s) :=
  hs.image_of_continuousOn
    (ψ.continuous.comp_continuousOn (Z.continuousOn_planePoint.mono h1))

/-- Over the finger the columns are defined up to the upper critical value. -/
theorem IsLanded.fingerSet_mem_domain {ψ : Z.Surface ≃ₜ M.carrier}
    (hψ : IsLanded W f v δ low high c Θ ψ) {x : M.carrier}
    (hx : x ∈ fingerSet ψ (closedBall 0 (3 / 4))) {a : ℝ} (ha : a ∈ Ico 0 high) :
    (a, x) ∈ columnDomain W f δ low high Θ := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact .inr ⟨ha, hψ.disc_notMem z (mem_closedBall_zero_iff.1 hz)⟩

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)

include F

/-- The columns are continuous where they are defined. -/
theorem continuousOn_column :
    ContinuousOn (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2)
      (columnDomain W f δ low high Θ) := by
  rintro ⟨t, x⟩ ha
  have h0 : 0 ≤ t := by rcases ha with h | ⟨h, -⟩ <;> exact h.1
  rcases h0.eq_or_lt with rfl | hpos
  · refine (F.continuousWithinAt_column x).mono fun b hb => ⟨?_, trivial⟩
    rcases hb with h | ⟨h, -⟩ <;> exact h.1
  · exact (F.contMDiffAt_column ha hpos).continuousAt.continuousWithinAt

/-- Off height zero the columns map open sets to open sets. -/
theorem isOpen_image_column {V : Set (ℝ × M.carrier)} (hV : IsOpen V)
    (hVd : ∀ a ∈ V, a ∈ columnDomain W f δ low high Θ ∧ 0 < a.1) :
    IsOpen ((fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [← Manifold.map_nhds_eq_of_surjective_mfderiv
    ((F.contMDiffAt_column (hVd a ha).1 (hVd a ha).2).of_le (by simp))
    (F.bijective_mfderiv_column (hVd a ha).1 (hVd a ha).2).2
    BoundarylessManifold.isInteriorPoint]
  exact image_mem_map (hV.mem_nhds ha)

omit [IsEmpty N.carrier] F in
/-- In the collar the columns map open sets to open sets. -/
theorem isOpen_image_collar {U : Set M.carrier} (hU : IsOpen U) :
    IsOpen ((fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) '' (Ico 0 δ ×ˢ U)) := by
  have he : (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) '' (Ico 0 δ ×ˢ U) =
      W.inCollar '' ({r | r.1.1 0 < δ} ∩ Prod.snd ⁻¹' U) := by
    ext q
    constructor
    · rintro ⟨⟨a, x⟩, ⟨ha, hx⟩, rfl⟩
      refine ⟨(Manifold.halfLineMk a, x), ⟨?_, hx⟩, by simp [column, ha.2]⟩
      simpa [Manifold.halfLineMk, ha.1] using ha.2
    · rintro ⟨⟨⟨w, hw⟩, x⟩, ⟨hwδ, hx⟩, rfl⟩
      refine ⟨(w 0, x), ⟨⟨hw, hwδ⟩, hx⟩, ?_⟩
      simp only [column, if_pos (show w 0 < δ from hwδ)]
      congr 2
      refine Subtype.ext (PiLp.ext fun i => ?_)
      rw [Subsingleton.elim i 0]
      simp [Manifold.halfLineMk, hw]
  rw [he]
  exact W.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenMap _
    ((isOpen_Iio.preimage (f := fun r : EuclideanHalfSpace 1 × M.carrier => r.1.1 0)
      (by fun_prop)).inter (hU.preimage continuous_snd))

variable {ψ : Z.Surface ≃ₜ M.carrier} (hψ : IsLanded W f v δ low high c Θ ψ)

include hψ

omit [IsEmpty N.carrier] hψ in
/-- The two parts cover the manifold. -/
theorem upperPart_union_lowerPart :
    upperPart W f δ c Θ ψ ∪ lowerPart W f δ c Θ ψ = univ := by
  refine eq_univ_of_forall fun q => ?_
  by_cases hq : c ≤ f q
  · exact .inl (.inl hq)
  by_cases hr : q ∈ lowerPart W f δ c Θ ψ
  · exact .inr hr
  obtain ⟨a, ⟨ha, hx⟩, rfl⟩ := by_contra fun h => hr ⟨(not_le.1 hq).le, h⟩
  refine .inl (.inr ⟨a, ?_, rfl⟩)
  rcases hx with ⟨z, hz, hzx⟩ | ⟨hx, ht⟩
  · refine ⟨⟨z, ?_, hzx⟩, ?_, ha.2⟩
    · exact closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hz)
    · rw [← hzx, fingerTop_planePoint c ψ ((mem_ball_zero_iff.1 hz).le.trans (by norm_num)),
        floorHeight_of_le_half F.middle_pos (mem_ball_zero_iff.1 hz).le]
      exact ha.1
  · exact ⟨hx, ht.le, ha.2⟩

/-- The two parts meet in the surface. -/
theorem upperPart_inter_lowerPart :
    upperPart W f δ c Θ ψ ∩ lowerPart W f δ c Θ ψ = fingerSurface W f δ c Θ ψ := by
  have hc := F.middle_pos
  have hch : c < high := F.mem.2
  have hdom : ∀ {x}, x ∈ fingerSet ψ (closedBall 0 (5 / 8)) → ∀ {a}, a ∈ Icc 0 c →
      (a, x) ∈ columnDomain W f δ low high Θ := fun hx a ha =>
    hψ.fingerSet_mem_domain (image_mono (closedBall_subset_closedBall (by norm_num)) hx)
      ⟨ha.1, ha.2.trans_lt hch⟩
  have hsmall : ball (0 : ℂ) (1 / 2) ⊆ closedBall 0 (5 / 8) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  ext q
  constructor
  · rintro ⟨hu, hfq, hrem⟩
    have hrem' : ∀ a : ℝ × M.carrier, column W f δ c Θ a.1 a.2 = q → a.1 ∈ Icc 0 c →
        a.2 ∉ fingerSet ψ (ball 0 (1 / 2)) ∧
          (a.2 ∈ fingerSet ψ (closedBall 0 (5 / 8)) → a.1 ≤ fingerTop c ψ a.2) :=
      fun a he ha => ⟨fun h => hrem ⟨a, ⟨ha, .inl h⟩, he⟩,
        fun h => not_lt.1 fun ht => hrem ⟨a, ⟨ha, .inr ⟨h, ht⟩⟩, he⟩⟩
    have hgraph : ∀ a : ℝ × M.carrier, a.2 ∈ fingerSet ψ (closedBall 0 (5 / 8)) →
        column W f δ c Θ a.1 a.2 = q → a.1 ∈ Icc (fingerTop c ψ a.2) c →
        q ∈ fingerSurface W f δ c Θ ψ := fun a hx he ha => by
      obtain ⟨h1, h2⟩ := hrem' a he ⟨(fingerTop_mem hc ψ _).1.trans ha.1, ha.2⟩
      refine .inr ⟨a.2, ?_, ?_⟩
      · obtain ⟨z, hz, hzx⟩ := hx
        exact ⟨z, ⟨hz, fun h => h1 ⟨z, h, hzx⟩⟩, hzx⟩
      · show column W f δ c Θ (fingerTop c ψ a.2) a.2 = q
        rw [le_antisymm ha.1 (h2 hx)]
        exact he
    rcases hu with hu | ⟨a, ⟨hx, ha⟩, rfl⟩
    · have hfc : f q = c := le_antisymm hfq hu
      by_cases hq : q ∈ column W f δ c Θ c '' fingerSet ψ (ball 0 (5 / 8))
      · obtain ⟨x, hx, rfl⟩ := hq
        exact hgraph (c, x) (image_mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num))) hx) rfl
          ⟨(fingerTop_mem hc ψ x).2, le_rfl⟩
      · exact .inl ⟨hfc, hq⟩
    · exact hgraph a hx rfl ha
  · rintro (⟨hfq, hq⟩ | ⟨x, ⟨z, ⟨hz, hz'⟩, rfl⟩, rfl⟩)
    · refine ⟨.inl hfq.ge, hfq.le, ?_⟩
      rintro ⟨⟨a, x⟩, ⟨ha, hx⟩, he⟩
      have hxd : x ∈ fingerSet ψ (closedBall 0 (5 / 8)) :=
        hx.elim (fun h => image_mono hsmall h) And.left
      obtain rfl : a = c := (F.f_column (hdom hxd ha)).symm.trans ((congrArg f he).trans hfq)
      refine hq ⟨x, ?_, he⟩
      rcases hx with ⟨z, hz, rfl⟩ | ⟨⟨z, hz, rfl⟩, ht⟩
      · exact ⟨z, ball_subset_ball (by norm_num) hz, rfl⟩
      · refine ⟨z, mem_ball_zero_iff.2 (not_le.1 fun h => ht.ne ?_), rfl⟩
        rw [fingerTop_planePoint a ψ ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)),
          floorHeight_of_le hc.le h]
    · have hxd : ψ (Z.planePoint z) ∈ fingerSet ψ (closedBall 0 (5 / 8)) := ⟨z, hz, rfl⟩
      have ht := fingerTop_mem hc ψ (ψ (Z.planePoint z))
      refine ⟨.inr ⟨(_, _), ⟨hxd, le_rfl, ht.2⟩, rfl⟩, ?_, ?_⟩
      · show f _ ≤ c
        rw [F.f_column (hdom hxd ht)]
        exact ht.2
      rintro ⟨⟨a, y⟩, ⟨ha, hy⟩, he⟩
      have hyd : y ∈ fingerSet ψ (closedBall 0 (5 / 8)) :=
        hy.elim (fun h => image_mono hsmall h) And.left
      have h := F.injOn_column (hdom hyd ha) (hdom hxd ht) he
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases hy with hy | ⟨-, hlt⟩
      · exact hz' ((mem_fingerSet_iff ψ ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))
          (hsmall.trans (closedBall_subset_closedBall (by norm_num)))).1 hy)
      · exact lt_irrefl _ hlt

omit hψ in
/-- A point of the start at height zero on its column is on the boundary. -/
theorem mem_boundary_iff_column_zero {q : W.carrier} :
    q ∈ (𝓡∂ 3).boundary W.carrier ↔ ∃ x, column W f δ c Θ 0 x = q := by
  constructor
  · intro hq
    have h0 : f q = 0 := (F.height.isBoundaryPoint_iff q).1 hq
    obtain ⟨⟨⟨w, hw⟩, x⟩, hp, rfl⟩ := F.height.exists_inCollar (h0.trans_lt F.height.pos)
    refine ⟨x, ?_⟩
    simp only [column, if_pos F.height.pos]
    congr 2
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simpa [Manifold.halfLineMk] using (hp.trans h0).symm
  · rintro ⟨x, rfl⟩
    refine (F.height.isBoundaryPoint_iff _).2 ?_
    exact F.f_column (a := (0, x)) (.inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩)

/-- The part above meets the boundary in the marked disc. -/
theorem upperPart_inter_boundary :
    upperPart W f δ c Θ ψ ∩ (𝓡∂ 3).boundary W.carrier =
      column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) := by
  have hc := F.middle_pos
  have h0 : ∀ y, ((0 : ℝ), y) ∈ columnDomain W f δ low high Θ := fun y =>
    .inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩
  ext q
  constructor
  · rintro ⟨hu, hb⟩
    obtain ⟨y, rfl⟩ := F.mem_boundary_iff_column_zero.1 hb
    rcases hu with hu | ⟨⟨a, x⟩, ⟨⟨z, hz, rfl⟩, ha⟩, he⟩
    · change c ≤ f _ at hu
      rw [F.f_column (a := (0, y)) (h0 y)] at hu
      exact absurd hu hc.not_ge
    have hd := hψ.fingerSet_mem_domain
      (⟨z, closedBall_subset_closedBall (by norm_num) hz, rfl⟩ :
        ψ (Z.planePoint z) ∈ fingerSet ψ (closedBall 0 (3 / 4)))
      ⟨(fingerTop_mem hc ψ _).1.trans ha.1, ha.2.trans_lt F.mem.2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ F.injOn_column hd (h0 y) he
    refine ⟨_, ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 fun h => ?_), rfl⟩, rfl⟩
    have h2 := ha.1
    rw [fingerTop_planePoint c ψ ((mem_closedBall_zero_iff.1 hz).trans (by norm_num))] at h2
    rw [floorHeight_of_half_lt hc h] at h2
    exact (capHeight_mem hc h).1.not_ge h2
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨.inr ⟨(0, _), ⟨⟨z, closedBall_subset_closedBall (by norm_num) hz, rfl⟩, ?_, hc.le⟩,
      rfl⟩, F.mem_boundary_iff_column_zero.2 ⟨_, rfl⟩⟩
    show fingerTop c ψ _ ≤ 0
    rw [fingerTop_planePoint c ψ ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)),
      floorHeight_of_le_half hc (mem_closedBall_zero_iff.1 hz)]

/-- The part below meets the boundary off the open marked disc. -/
theorem lowerPart_inter_boundary :
    lowerPart W f δ c Θ ψ ∩ (𝓡∂ 3).boundary W.carrier =
      column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ := by
  have hc := F.middle_pos
  have h0 : ∀ y, ((0 : ℝ), y) ∈ columnDomain W f δ low high Θ := fun y =>
    .inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩
  ext q
  constructor
  · rintro ⟨⟨-, hrem⟩, hb⟩
    obtain ⟨y, rfl⟩ := F.mem_boundary_iff_column_zero.1 hb
    exact ⟨y, fun h => hrem ⟨(0, y), ⟨⟨le_rfl, hc.le⟩, .inl h⟩, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨?_, ?_⟩, F.mem_boundary_iff_column_zero.2 ⟨_, rfl⟩⟩
    · show f _ ≤ c
      rw [F.f_column (a := (0, y)) (h0 y)]
      exact hc.le
    rintro ⟨⟨a, x⟩, ⟨ha, hx⟩, he⟩
    have hxd : x ∈ fingerSet ψ (closedBall 0 (3 / 4)) := by
      rcases hx with h | ⟨h, -⟩
      · exact image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) h
      · exact image_mono (closedBall_subset_closedBall (by norm_num)) h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸
      F.injOn_column (hψ.fingerSet_mem_domain hxd ⟨ha.1, ha.2.trans_lt F.mem.2⟩) (h0 y) he
    rcases hx with h | ⟨-, h⟩
    · exact hy h
    · exact h.not_ge (fingerTop_mem hc ψ _).1

/-- The part below is compact. -/
theorem isCompact_lowerPart : IsCompact (lowerPart W f δ c Θ ψ) := by
  have hc := F.middle_pos
  have hδc := F.lt_middle
  set P : ℝ × M.carrier → W.carrier := fun a => column W f δ c Θ a.1 a.2
  have hball : IsOpen (fingerSet ψ (ball 0 (1 / 2))) :=
    isOpen_fingerSet ψ isOpen_ball (ball_subset_ball (by norm_num))
  set V : Set (ℝ × M.carrier) := Ioo 0 high ×ˢ fingerSet ψ (ball 0 (1 / 2)) ∪
    ((Ioo 0 high ×ˢ fingerSet ψ (ball 0 (5 / 8))) ∩ {a | fingerTop c ψ a.2 < a.1})
  have hV : IsOpen V := (isOpen_Ioo.prod hball).union
    ((isOpen_Ioo.prod (isOpen_fingerSet ψ isOpen_ball (ball_subset_ball (by norm_num)))).inter
      (isOpen_lt ((continuous_fingerTop c ψ).comp continuous_snd) continuous_fst))
  have hVd : ∀ a ∈ V, a ∈ columnDomain W f δ low high Θ ∧ 0 < a.1 := by
    rintro ⟨t, x⟩ (⟨ht, hx⟩ | ⟨⟨ht, hx⟩, -⟩) <;>
      exact ⟨hψ.fingerSet_mem_domain (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))) hx) (Ioo_subset_Ico_self ht), ht.1⟩
  set O := P '' V ∪ P '' (Ico 0 δ ×ˢ fingerSet ψ (ball 0 (1 / 2))) ∪ {q | c < f q}
  have hO : IsOpen O := ((F.isOpen_image_column hV hVd).union (isOpen_image_collar (Θ := Θ) hball)).union
    (isOpen_lt continuous_const F.height.contMDiff.continuous)
  suffices h : lowerPart W f δ c Θ ψ = Oᶜ from h ▸ hO.isClosed_compl.isCompact
  ext q
  constructor
  · rintro ⟨hfq, hrem⟩ ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | hlt)
    · have hle : a.1 ≤ c := by rw [← F.f_column (hVd a ha).1]; exact hfq
      refine hrem ⟨a, ⟨⟨(hVd a ha).2.le, hle⟩, ?_⟩, rfl⟩
      rcases ha with ⟨-, hx⟩ | ⟨⟨-, hx⟩, ht⟩
      · exact .inl hx
      · exact .inr ⟨image_mono ball_subset_closedBall hx, ht⟩
    · exact hrem ⟨a, ⟨⟨ha.1.1, ha.1.2.le.trans hδc.le⟩, .inl ha.2⟩, rfl⟩
    · exact (show c < f q from hlt).not_ge hfq
  · intro hq
    simp only [O, mem_compl_iff, mem_union, not_or] at hq
    refine ⟨show f q ≤ c from not_lt.1 hq.2, ?_⟩
    rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    have hth : t < high := ht.2.trans_lt F.mem.2
    rcases hx with hx | ⟨⟨z, hz, rfl⟩, hlt⟩
    · rcases ht.1.eq_or_lt with rfl | hpos
      · exact hq.1.2 ⟨(0, x), ⟨⟨le_rfl, F.height.pos⟩, hx⟩, rfl⟩
      · exact hq.1.1 ⟨(t, x), .inl ⟨⟨hpos, hth⟩, hx⟩, rfl⟩
    · have hpos : 0 < t := (fingerTop_mem hc ψ _).1.trans_lt hlt
      refine hq.1.1 ⟨(t, _), .inr ⟨⟨⟨hpos, hth⟩, z, mem_ball_zero_iff.2 (not_le.1 fun h => ?_),
        rfl⟩, hlt⟩, rfl⟩
      change fingerTop c ψ (ψ (Z.planePoint z)) < t at hlt
      rw [fingerTop_planePoint c ψ ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)),
        floorHeight_of_le hc.le (by linarith)] at hlt
      exact hlt.not_ge ht.2

end IsMiddleFlow

end BorderedFloer
