/-
A standard core at an interior mark.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Local
import Canon.Lemmas.DefectTQFT.FRS.Net.MarkMove
import Canon.Lemmas.DefectTQFT.FRS.Net.Substar

/-!
# Cores at marks

In a disc around an interior mark in which a net is a star, two moves at the mark replace the
inside of the concentric disc of half the radius by a standard core: the circle of that radius, a
chord through the mark and the circle of a quarter of the radius
(`DefectTQFT.Net.relatedNear_graft`).  Two nets with the same core then agree near the mark.

## Main definitions

* `DefectTQFT.Net.Disc.chord`, `DefectTQFT.Net.Disc.core`, `DefectTQFT.Net.Disc.graft`.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The point of polar coordinates with negative radius. -/
theorem polar_neg (c : Plane) (ρ t : ℝ) : polar c (-ρ) t = polar c ρ (t + π) := by
  ext i
  fin_cases i <;> simp [polar, dir, Real.cos_add_pi, Real.sin_add_pi]

namespace Disc

variable (D : Disc X)

/-- The concentric disc of half the radius. -/
def half : Disc X :=
  D.shrink (D.radius / 2) (half_pos D.radius_pos) (half_le_self D.radius_pos.le)

/-- The concentric disc of a quarter of the radius. -/
def quarter : Disc X :=
  D.shrink (D.radius / 4) (by linarith [D.radius_pos]) (by linarith [D.radius_pos])

/-- The chord through the centre in the direction `u`, of half length `ρ`. -/
def chord (u ρ : ℝ) : Set X :=
  D.coord.symm '' ((fun s => polar D.centre s u) '' Icc (-ρ) ρ)

/-- The standard core: two circles and a chord. -/
def core (u : ℝ) : Set X := D.half.rim ∪ D.chord u (D.radius / 2) ∪ D.quarter.rim

/-- The set with the inside of the disc of half the radius replaced by the core. -/
def graft (u : ℝ) (G : Set X) : Set X := G \ D.half.openPart ∪ D.core u

variable {D}

/-- Off the boundary line the whole closed disc of the chart is there. -/
theorem mem_upper (hoff : D.radius < D.centre 0) {z : Plane}
    (hz : z ∈ closedBall D.centre D.radius) : z ∈ upper := by
  have h := (abs_le.1 ((Real.dist_eq (z 0) (D.centre 0)) ▸
    (PiLp.dist_apply_le (p := 2) z D.centre 0).trans (mem_closedBall.1 hz))).1
  show 0 ≤ z 0
  linarith

/-- The points of coordinates in the disc. -/
theorem symm_mem (hoff : D.radius < D.centre 0) {z : Plane}
    (hz : z ∈ closedBall D.centre D.radius) :
    D.coord.symm z ∈ D.chart.source ∧ D.coord (D.coord.symm z) = z := by
  have ht := D.mem_target hz (D.mem_upper hoff hz)
  exact ⟨D.coord_source ▸ D.coord.map_target ht, D.coord.right_inv ht⟩

/-- The polar map into the disc is continuous. -/
theorem continuousOn_symm_polar {α : Type*} [TopologicalSpace α] (hoff : D.radius < D.centre 0)
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) {s : Set α}
    (hs : ∀ a ∈ s, |f a| ≤ D.radius) :
    ContinuousOn (fun a => D.coord.symm (polar D.centre (f a) (g a))) s := by
  refine D.continuousOn_coord_symm.comp (continuous_polar _ hf hg).continuousOn fun a ha => ?_
  have hb : polar D.centre (f a) (g a) ∈ closedBall D.centre D.radius := by
    rw [mem_closedBall, dist_polar]; exact hs a ha
  exact ⟨hb, D.mem_upper hoff hb⟩

/-- The points of the chord. -/
theorem mem_chord_iff (hoff : D.radius < D.centre 0) {u ρ : ℝ} (hρ : ρ ≤ D.radius) {x : X} :
    x ∈ D.chord u ρ ↔
      x ∈ D.carrier ∧ ∃ s ∈ Icc (-ρ) ρ, D.coord x = polar D.centre s u := by
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hb : polar D.centre s u ∈ closedBall D.centre D.radius := by
      rw [mem_closedBall, dist_polar]
      exact (abs_le.2 hs).trans hρ
    obtain ⟨h1, h2⟩ := D.symm_mem hoff hb
    exact ⟨⟨h1, show D.coord (D.coord.symm _) ∈ closedBall D.centre D.radius by rwa [h2]⟩,
      s, hs, h2⟩
  · rintro ⟨hx, s, hs, he⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    show D.coord.symm (polar D.centre s u) = x
    rw [← he]
    exact D.coord.left_inv (by rw [D.coord_source]; exact hx.1)

/-- The chord is connected. -/
theorem isPreconnected_chord (hoff : D.radius < D.centre 0) {u ρ : ℝ} (hρ : ρ ≤ D.radius) :
    IsPreconnected (D.chord u ρ) := by
  rw [chord, image_image]
  exact isPreconnected_Icc.image _ (D.continuousOn_symm_polar hoff continuous_id continuous_const
    fun s hs => (abs_le.2 hs).trans hρ)

/-- The chord is closed. -/
theorem isClosed_chord [T2Space X] (hoff : D.radius < D.centre 0) {u ρ : ℝ} (hρ : ρ ≤ D.radius) :
    IsClosed (D.chord u ρ) := by
  rw [chord, image_image]
  exact (isCompact_Icc.image_of_continuousOn (D.continuousOn_symm_polar hoff continuous_id
    continuous_const fun s hs => (abs_le.2 hs).trans hρ)).isClosed

/-- A shorter chord is the part of a longer one in the smaller disc. -/
theorem chord_eq_inter (hoff : D.radius < D.centre 0) {u r : ℝ} (hr : 0 < r) (hle : r ≤ D.radius) :
    D.chord u r = D.chord u D.radius ∩ (D.shrink r hr hle).carrier := by
  ext x
  rw [mem_inter_iff, D.mem_chord_iff hoff hle, D.mem_chord_iff hoff le_rfl]
  constructor
  · rintro ⟨hx, s, hs, he⟩
    refine ⟨⟨hx, s, Icc_subset_Icc (neg_le_neg hle) hle hs, he⟩, hx.1, ?_⟩
    show dist (D.coord x) D.centre ≤ r
    rw [he, dist_polar]
    exact abs_le.2 hs
  · rintro ⟨⟨hx, s, -, he⟩, hxr⟩
    refine ⟨hx, s, abs_le.1 ?_, he⟩
    rw [← dist_polar D.centre s u, ← he]
    exact mem_closedBall.1 hxr.2

/-- The two directions of a chord. -/
def chordAngles (u : ℝ) : Fin 2 → ℝ → ℝ := fun j _ => if j = 0 then u else u + π

/-- The chord is a star of two rays. -/
theorem isStar_chord (hoff : D.radius < D.centre 0) (u : ℝ) :
    IsStar (D.chord u D.radius) D (chordAngles u) := by
  refine ⟨two_pos, fun j => continuous_const, fun j => contDiffOn_const, fun ρ _ j i h => ?_, ?_⟩
  · have hne : dir u ≠ dir (u + π) := fun he => by
      have h0 := congrArg (fun v : Plane => v 0) he
      have h1 := congrArg (fun v : Plane => v 1) he
      simp [Real.cos_add_pi, Real.sin_add_pi] at h0 h1
      nlinarith [Real.sin_sq_add_cos_sq u]
    fin_cases j <;> fin_cases i <;> simp_all [chordAngles]
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    obtain ⟨-, s, hs, he⟩ := (D.mem_chord_iff hoff le_rfl).1 hx
    rcases le_total 0 s with h | h
    · exact mem_insert_of_mem _ (mem_iUnion.2 ⟨0, s, ⟨h, hs.2⟩, by simp [chordAngles, he]⟩)
    · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨1, -s, ⟨by linarith, by linarith [hs.1]⟩, ?_⟩)
      show polar D.centre (-s) (u + π) = D.coord x
      rw [← polar_neg, neg_neg, he]
  · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (-D.radius) D.radius, polar D.centre s u = z := by
      rcases mem_insert_iff.1 hz with rfl | hz
      · exact ⟨0, ⟨by linarith [D.radius_pos], D.radius_pos.le⟩, polar_zero _ _⟩
      · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
        fin_cases j
        · exact ⟨ρ, ⟨by linarith [hρ.1, D.radius_pos], hρ.2⟩, by simp [chordAngles]⟩
        · exact ⟨-ρ, ⟨by linarith [hρ.2], by linarith [hρ.1, D.radius_pos]⟩,
            by simp [chordAngles, polar_neg]⟩
    have hb : polar D.centre s u ∈ closedBall D.centre D.radius := by
      rw [mem_closedBall, dist_polar]
      exact abs_le.2 hs
    obtain ⟨h1, h2⟩ := D.symm_mem hoff hb
    exact ⟨_, ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, h1,
      show D.coord (D.coord.symm _) ∈ closedBall D.centre D.radius by rwa [h2]⟩, h2⟩

end Disc

/-- A star with a chord in free directions is a star. -/
theorem IsStar.union_chord {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G D θ) (hoff : D.radius < D.centre 0) {u : ℝ}
    (hu : ∀ j, ∀ ρ ∈ Icc 0 D.radius, dir (θ j ρ) ≠ dir u ∧ dir (θ j ρ) ≠ dir (u + π)) :
    IsStar (G ∪ D.chord u D.radius) D (Fin.append θ (Disc.chordAngles u)) ∧
      G ∩ D.chord u D.radius ⊆ {D.centrePt} := by
  have hc := D.isStar_chord hoff u
  have hne : ∀ ρ ∈ Icc 0 D.radius, ∀ j i, dir (θ j ρ) ≠ dir (Disc.chordAngles u i ρ) := by
    intro ρ hρ j i
    fin_cases i <;> simp [Disc.chordAngles]
    exacts [(hu j ρ hρ).1, (hu j ρ hρ).2]
  refine ⟨⟨Nat.add_pos_left h.pos 2, fun i => ?_, fun i => ?_, fun ρ hρ i j e => ?_, ?_⟩, ?_⟩
  · induction i using Fin.addCases <;> simp [h.continuous, hc.continuous]
  · induction i using Fin.addCases <;> simp [h.smooth, hc.smooth]
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left] at e; rw [h.separated ρ hρ e]
      | right j => simp only [Fin.append_left, Fin.append_right] at e; exact absurd e (hne ρ hρ i j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd e.symm (hne ρ hρ j i)
      | right j => simp only [Fin.append_right] at e; rw [hc.separated ρ hρ e]
  · rw [union_inter_distrib_right, image_union, h.image_eq, hc.image_eq]
    ext z
    simp only [rays, mem_union, mem_insert_iff, mem_iUnion, mem_image]
    constructor
    · rintro ((h | ⟨j, hj⟩) | (h | ⟨j, hj⟩))
      · exact Or.inl h
      · exact Or.inr ⟨Fin.castAdd 2 j, by simpa using hj⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.natAdd n j, by simpa using hj⟩
    · rintro (h | ⟨j, hj⟩)
      · exact Or.inl (Or.inl h)
      · induction j using Fin.addCases with
        | left j => exact Or.inl (Or.inr ⟨j, by simpa using hj⟩)
        | right j => exact Or.inr (Or.inr ⟨j, by simpa using hj⟩)
  · rintro x ⟨hxG, hxc⟩
    have hx := ((D.mem_chord_iff hoff le_rfl).1 hxc).1
    have hl : D.coord.symm (D.coord x) = x := D.coord.left_inv (by rw [D.coord_source]; exact hx.1)
    rcases mem_insert_iff.1 ((h.mem_iff hx).1 hxG) with hm | hm
    · exact hl.symm.trans (congrArg D.coord.symm hm)
    obtain ⟨j, ρ, hρ, he⟩ := mem_iUnion.1 hm
    rcases hρ.1.eq_or_lt with h0 | h0
    · refine hl.symm.trans (congrArg D.coord.symm (he.symm.trans ?_))
      simp only [← h0, polar_zero]
    rcases mem_insert_iff.1 ((hc.mem_iff hx).1 hxc) with hm' | hm'
    · exact hl.symm.trans (congrArg D.coord.symm hm')
    obtain ⟨i, ρ', hρ', he'⟩ := mem_iUnion.1 hm'
    have hρρ : ρ' = ρ := by
      have h1 := congrArg (fun z => dist z D.centre) (he'.trans he.symm)
      simpa [dist_polar, abs_of_nonneg hρ'.1, abs_of_pos h0] using h1
    subst hρρ
    exact absurd (smul_right_injective _ h0.ne' (add_left_cancel (he.trans he'.symm)))
      (hne ρ' hρ j i)

section graft

variable [T2Space X] {M G : Set X} {D : Disc X} {u : ℝ}

omit [T2Space X] in
/-- The closed disc of half the radius lies in the open disc. -/
theorem Disc.half_subset_openPart : D.half.carrier ⊆ D.openPart := fun _ hx =>
  ⟨hx.1, (mem_closedBall.1 hx.2).trans_lt (by
    show D.radius / 2 < D.radius
    linarith [D.radius_pos])⟩

/-- The intermediate net, with one circle and the chord. -/
theorem isNet_half {n : ℕ} {θ : Fin n → ℝ → ℝ} (hG : IsNet G)
    (hS : IsStar (G ∪ D.chord u D.radius) D θ) (hoff : D.radius < D.centre 0)
    (hmeet : G ∩ D.chord u D.radius ⊆ {D.centrePt}) :
    IsNet (G \ D.half.openPart ∪ D.half.rim ∪ D.chord u (D.radius / 2)) := by
  have hR := D.radius_pos
  have hSc : IsClosed (G ∪ D.chord u D.radius) :=
    hG.isClosed.union (D.isClosed_chord hoff le_rfl)
  have hr2 : D.radius / 2 < D.radius := half_lt_self hR
  have hcut : CutsCleanly ∅ (G ∪ D.chord u D.radius) D.half :=
    hS.cutsCleanly_shrink (M := ∅) hSc (by simp) (half_pos hR) hr2
  set G₂ := G \ D.half.openPart ∪ D.half.rim ∪ D.chord u (D.radius / 2) with hG₂
  have hchord := D.chord_eq_inter hoff (u := u) (half_pos hR) (half_le_self hR.le)
  have hcl : IsClosed G₂ :=
    ((hG.isClosed.sdiff D.half.isOpen_openPart).union D.half.isClosed_rim).union
      (D.isClosed_chord hoff (half_le_self hR.le))
  have hch : ∀ {y}, y ∈ D.chord u (D.radius / 2) →
      y ∈ D.chord u D.radius ∧ y ∈ D.half.carrier := fun hy => by rw [hchord] at hy; exact hy
  have hbd : ∀ x ∈ (𝓡∂ 2).boundary X, x ∉ D.half.carrier := fun x hx h =>
    D.not_isBoundaryPoint hoff (D.openPart_subset_carrier (D.half_subset_openPart h)) hx
  refine ⟨hcl, fun x hx => Or.inl (Or.inl ⟨hG.boundary_subset hx,
    fun h => hbd x hx (D.half.openPart_subset_carrier h)⟩), fun x hx => ?_⟩
  have hout : G₂ \ D.half.carrier = G \ D.half.carrier := by
    refine Subset.antisymm ?_ fun y hy =>
      ⟨Or.inl (Or.inl ⟨hy.1, fun h => hy.2 (D.half.openPart_subset_carrier h)⟩), hy.2⟩
    rintro y ⟨(⟨hy, -⟩ | hy) | hy, hyc⟩
    exacts [⟨hy, hyc⟩, absurd (D.half.rim_subset_carrier hy) hyc,
      absurd (hch hy).2 hyc]
  by_cases hxo : x ∈ D.half.openPart
  · -- inside it is the chord
    have hxc : x ∈ D.chord u D.radius ∩ D.half.carrier := by
      rcases hx with (h | h) | h
      exacts [absurd hxo h.2, absurd (mem_sphere.1 h.2) (mem_ball.1 hxo.2).ne, hch h]
    refine ((D.isStar_chord hoff u).hasStar_of_mem_openPart
      ⟨hxc.1, D.half_subset_openPart hxc.2⟩).congr (D.half.isOpen_openPart.mem_nhds hxo) ?_
    refine Subset.antisymm (fun y hy => ⟨Or.inr (hchord ▸
      ⟨hy.1, D.half.openPart_subset_carrier hy.2⟩), hy.2⟩) ?_
    rintro y ⟨(hy | hy) | hy, hyo⟩
    exacts [absurd hyo hy.2, absurd (mem_sphere.1 hy.2) (mem_ball.1 hyo.2).ne,
      ⟨(hch hy).1, hyo⟩]
  by_cases hxr : x ∈ D.half.rim
  swap
  · -- outside it is the old net
    have hxc : x ∉ D.half.carrier := fun h =>
      ((D.half.openPart_union_rim.symm ▸ h).elim hxo hxr)
    have hxG : x ∈ G := (hout ▸ ⟨hx, hxc⟩ : x ∈ G \ D.half.carrier).1
    exact (hG.hasStar x hxG).congr (D.half.isClosed_carrier.isOpen_compl.mem_nhds hxc)
      (by rw [← Set.sdiff_eq, ← Set.sdiff_eq, hout])
  -- on the circle it is part of the star with the circle
  set S := G ∪ D.chord u D.radius
  have hsub : G₂ ⊆ S ∪ D.half.rim := by
    rintro y ((hy | hy) | hy)
    exacts [Or.inl (Or.inl hy.1), Or.inr hy, Or.inl (Or.inr (hch hy).1)]
  refine (hcut.hasStar_union_rim hSc hxr).of_subset hsub hcl hx ?_ ?_
  · -- a circle has no isolated point
    intro hev
    have hev' : ∀ᶠ y in 𝓝[≠] x, y ∉ D.half.rim := hev.mono fun y hy h => hy (Or.inl (Or.inr h))
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev')
    have hp : ∀ t, D.coord.symm (polar D.centre (D.radius / 2) t) ∈ D.half.rim ∧
        D.coord (D.coord.symm (polar D.centre (D.radius / 2) t)) =
          polar D.centre (D.radius / 2) t := fun t => by
      have hd : dist (polar D.centre (D.radius / 2) t) D.centre = D.radius / 2 := by
        rw [dist_polar, abs_of_pos (half_pos hR)]
      obtain ⟨h1, h2⟩ := D.symm_mem hoff (mem_closedBall.2 (hd.le.trans hr2.le))
      exact ⟨⟨h1, show dist (D.coord (D.coord.symm _)) D.centre = D.radius / 2 by rw [h2, hd]⟩, h2⟩
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ D.half.rim, y ≠ x := by
      by_contra hall
      push Not at hall
      have h0 := congrArg D.coord ((hall _ (hp 0).1).trans (hall _ (hp π).1).symm)
      rw [(hp 0).2, (hp π).2] at h0
      have h2 := congrArg (fun v : Plane => v 0)
        (smul_right_injective _ (half_pos hR).ne' (add_left_cancel h0))
      norm_num at h2
    obtain ⟨z, hz, hzO, hzx⟩ := D.half.isPreconnected_rim O {x}ᶜ hOo isOpen_compl_singleton
      (fun w _ => (em (w = x)).elim (fun h => Or.inl (h.symm ▸ hxO)) Or.inr) ⟨x, hxr, hxO⟩ ⟨y, hy, hyx⟩
    exact hO z hzO hzx hz
  · have hP : (S ∩ D.half.rim).Finite := hcut.finite
    have hW : (((S ∩ D.half.rim) \ {x})ᶜ ∩ {D.centrePt}ᶜ) ∩ D.openPart ∈ 𝓝 x := inter_mem
      (inter_mem ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
        (isOpen_compl_singleton.mem_nhds fun (h : x = D.centrePt) => hxo
          (h ▸ D.half.centrePt_mem_openPart)))
      (D.isOpen_openPart.mem_nhds (D.half_subset_openPart (D.half.rim_subset_carrier hxr)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with y hyW hyx hy
    by_cases hyr : y ∈ D.half.rim
    · -- the circle alone
      have hyS : y ∉ S := fun h => hyW.1.1 ⟨⟨h, hyr⟩, hyx⟩
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Sᶜ, hSc.isOpen_compl.mem_nhds hyS, ?_⟩
      exact fun z hz => Or.inl (Or.inr (hz.2.resolve_left hz.1))
    by_cases hyo : y ∈ D.half.openPart
    · -- the chord alone
      have hyc : y ∈ D.chord u (D.radius / 2) := by
        rcases hy with (h | h) | h
        exacts [absurd hyo h.2, absurd h hyr, h]
      by_cases hyG : y ∈ G
      · -- not at the centre
        exact absurd (show y = D.centrePt from hmeet ⟨hyG, (hch hyc).1⟩) hyW.1.2
      · refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Gᶜ ∩ D.half.openPart,
          inter_mem (hG.isClosed.isOpen_compl.mem_nhds hyG)
            (D.half.isOpen_openPart.mem_nhds hyo), ?_⟩
        rintro z ⟨⟨hzG, hzo⟩, (h | h) | h⟩
        exacts [absurd h hzG, Or.inr (hchord ▸ ⟨h, D.half.openPart_subset_carrier hzo⟩),
          Or.inl (Or.inr h)]
    · -- outside, the old net alone
      have hyc : y ∉ D.half.carrier := fun h => (D.half.openPart_union_rim.symm ▸ h).elim hyo hyr
      have hyG : y ∈ G := (hout ▸ ⟨hy, hyc⟩ : y ∈ G \ D.half.carrier).1
      have hync : y ∉ D.chord u D.radius := fun h => hyc (by
        rw [show y = D.centrePt from hmeet ⟨hyG, h⟩]
        exact D.half.openPart_subset_carrier D.half.centrePt_mem_openPart)
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨(D.chord u D.radius)ᶜ ∩ D.half.carrierᶜ,
        inter_mem ((D.isClosed_chord hoff le_rfl).isOpen_compl.mem_nhds hync)
          (D.half.isClosed_carrier.isOpen_compl.mem_nhds hyc), ?_⟩
      rintro z ⟨⟨hzn, hzc⟩, (h | h) | h⟩
      exacts [Or.inl (Or.inl ⟨h, fun h' => hzc (D.half.openPart_subset_carrier h')⟩), absurd h hzn,
        Or.inl (Or.inr h)]

omit [T2Space X] in
/-- The graft is the intermediate net with the second circle. -/
theorem Disc.graft_eq :
    D.graft u G = G \ D.half.openPart ∪ D.half.rim ∪ D.chord u (D.radius / 2) ∪ D.quarter.rim := by
  simp only [Disc.graft, Disc.core, union_assoc]

omit [T2Space X] in
/-- Inside the disc of half the radius the intermediate net is the chord. -/
theorem half_inter_eq (hoff : D.radius < D.centre 0) :
    (G \ D.half.openPart ∪ D.half.rim ∪ D.chord u (D.radius / 2)) ∩ D.half.openPart =
      D.chord u D.radius ∩ D.half.openPart := by
  have hchord : D.chord u (D.radius / 2) = D.chord u D.radius ∩ D.half.carrier :=
    D.chord_eq_inter hoff (half_pos D.radius_pos) (half_le_self D.radius_pos.le)
  refine Subset.antisymm ?_ fun x hx => ⟨Or.inr ?_, hx.2⟩
  · rintro x ⟨(h | h) | h, hx⟩
    · exact absurd hx h.2
    · exact absurd (mem_sphere.1 h.2) (mem_ball.1 hx.2).ne
    · rw [hchord] at h
      exact ⟨h.1, hx⟩
  · rw [hchord]
    exact ⟨hx.1, D.half.openPart_subset_carrier hx.2⟩

/-- The quarter circle crosses the intermediate net cleanly. -/
theorem cutsCleanly_half_quarter (hoff : D.radius < D.centre 0) {M : Set X}
    (hM : M ∩ D.carrier ⊆ {D.centrePt}) :
    CutsCleanly M (G \ D.half.openPart ∪ D.half.rim ∪ D.chord u (D.radius / 2)) D.quarter := by
  have hR := D.radius_pos
  refine ((D.isStar_chord hoff u).cutsCleanly_shrink (D.isClosed_chord hoff le_rfl) hM
    (by linarith) (show D.radius / 4 < D.radius by linarith)).congr D.half.isOpen_openPart
    (fun x hx => ⟨hx.1, ?_⟩) (half_inter_eq hoff).symm
  show dist (D.coord x) D.centre < D.radius / 2
  rw [show dist (D.coord x) D.centre = D.radius / 4 from mem_sphere.1 hx.2]
  linarith

/-- **The graft is a net.** -/
theorem isNet_graft {n : ℕ} {θ : Fin n → ℝ → ℝ} (hG : IsNet G)
    (hS : IsStar (G ∪ D.chord u D.radius) D θ) (hoff : D.radius < D.centre 0)
    (hmeet : G ∩ D.chord u D.radius ⊆ {D.centrePt}) : IsNet (D.graft u G) := by
  rw [D.graft_eq]
  exact (isNet_half hG hS hoff hmeet).union_rim (cutsCleanly_half_quarter hoff (M := ∅) (by simp))

omit [T2Space X] in
/-- The graft holds the marks. -/
theorem Disc.subset_graft (hoff : D.radius < D.centre 0) (hMG : M ⊆ G)
    (hM : M ∩ D.carrier ⊆ {D.centrePt}) : M ⊆ D.graft u G := fun m hm => by
  by_cases hmc : m ∈ D.half.openPart
  · rw [hM ⟨hm, D.openPart_subset_carrier
      (D.half_subset_openPart (D.half.openPart_subset_carrier hmc))⟩]
    refine Or.inr (Or.inl (Or.inr ((D.mem_chord_iff hoff (half_le_self D.radius_pos.le)).2
      ⟨D.openPart_subset_carrier D.centrePt_mem_openPart, 0,
        ⟨by linarith [D.radius_pos], by linarith [D.radius_pos]⟩, ?_⟩)))
    rw [D.coord_centrePt, polar_zero]
  · exact Or.inl ⟨hMG hm, hmc⟩

omit [T2Space X] in
/-- Where a star and a chord avoid a direction, the radius in it meets neither. -/
theorem notMem_radial {n : ℕ} {S : Set X} {θ : Fin n → ℝ → ℝ} (hS : IsStar S D θ) {t : ℝ}
    (ht : ∀ j, ∀ ρ ∈ Icc 0 D.radius, dir (θ j ρ) ≠ dir t) {x : X} (hx : x ∈ D.carrier)
    (hxt : x ∈ D.radial t) : x ∉ S := by
  intro hxS
  obtain ⟨ρ, hρ, he⟩ := hxt
  replace he : polar D.centre ρ t = D.coord x := he
  rcases mem_insert_iff.1 ((hS.mem_iff hx).1 hxS) with hm | hm
  · have h1 := dist_polar D.centre ρ t
    rw [he, hm, dist_self, abs_of_pos hρ] at h1
    exact (ne_of_lt hρ) h1
  · obtain ⟨j, ρ', hρ', he'⟩ := mem_iUnion.1 hm
    have hρρ : ρ' = ρ := by
      have h1 := congrArg (fun z => dist z D.centre) (he'.trans he.symm)
      simpa [dist_polar, abs_of_nonneg hρ'.1, abs_of_pos (mem_Ioi.1 hρ)] using h1
    subst hρρ
    exact ht j ρ' hρ'
      (smul_right_injective _ (ne_of_gt hρ) (add_left_cancel (he'.trans he.symm)))

omit [T2Space X] in
/-- A concentric circle without its point on a radius is connected. -/
theorem isPreconnected_rim_sdiff_radial (hoff : D.radius < D.centre 0) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ D.radius) (t : ℝ) :
    IsPreconnected ((D.shrink r hr hle).rim \ D.radial t) := by
  have hs : ∀ a : ℝ, D.coord.symm (polar D.centre r a) ∈ D.chart.source ∧
      D.coord (D.coord.symm (polar D.centre r a)) = polar D.centre r a := fun a =>
    D.symm_mem hoff (by rw [mem_closedBall, dist_polar, abs_of_pos hr]; exact hle)
  have heq : (D.shrink r hr hle).rim \ D.radial t =
      (fun a => D.coord.symm (polar D.centre r a)) '' Ioo t (t + 2 * π) := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxt⟩
      have hd : dist (D.coord x) D.centre = r := mem_sphere.1 hx.2
      obtain ⟨a, ha⟩ := exists_polar_eq D.centre (D.coord x)
      rw [hd] at ha
      set a' := toIcoMod Real.two_pi_pos t a with ha'
      have hm := toIcoMod_mem_Ico Real.two_pi_pos t a
      have hdir : dir a' = dir a := dir_eq_dir_iff.2
        ⟨toIcoDiv Real.two_pi_pos t a, by
          have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos t a
          rw [zsmul_eq_mul] at this
          linarith⟩
      have he : polar D.centre r a' = D.coord x := by rw [← ha]; simp only [polar, hdir]
      refine ⟨a', ⟨hm.1.lt_of_ne fun h => hxt ⟨r, hr, ?_⟩, hm.2⟩, ?_⟩
      · show polar D.centre r t = D.coord x
        rw [h, he]
      · show D.coord.symm (polar D.centre r a') = x
        rw [he]
        exact D.coord.left_inv (by rw [D.coord_source]; exact hx.1)
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := hs a
      refine ⟨⟨h1, mem_sphere.2 ?_⟩, ?_⟩
      · show dist (D.coord (D.coord.symm (polar D.centre r a))) D.centre = r
        rw [h2, dist_polar, abs_of_pos hr]
      rintro ⟨ρ, hρ, he⟩
      replace he : polar D.centre ρ t = polar D.centre r a := he.trans h2
      have hρr : ρ = r := by
        simpa [dist_polar, abs_of_pos (mem_Ioi.1 hρ), abs_of_pos hr] using
          congrArg (fun z => dist z D.centre) he
      subst hρr
      obtain ⟨k, hk⟩ :=
        dir_eq_dir_iff.1 (smul_right_injective _ hr.ne' (add_left_cancel he))
      have h0 : (0 : ℝ) < k := by nlinarith [ha.1, Real.pi_pos]
      have h1' : (k : ℝ) < 1 := by nlinarith [ha.2, Real.pi_pos]
      norm_cast at h0 h1'
      omega
  rw [heq]
  exact isPreconnected_Ioo.image _ (D.continuousOn_symm_polar hoff continuous_const continuous_id
    fun a _ => by rw [abs_of_pos hr]; exact hle)

omit [T2Space X] in
/-- A radius meets a concentric circle once. -/
theorem subsingleton_rim_radial {r : ℝ} (hr : 0 < r) (hle : r ≤ D.radius) (t : ℝ) :
    ((D.shrink r hr hle).rim ∩ D.radial t).Subsingleton := by
  have key : ∀ x ∈ (D.shrink r hr hle).rim ∩ D.radial t, D.coord x = polar D.centre r t := by
    rintro x ⟨hx, ρ, hρ, he⟩
    replace he : polar D.centre ρ t = D.coord x := he
    have h1 : dist (D.coord x) D.centre = r := mem_sphere.1 hx.2
    rw [← he, dist_polar, abs_of_pos (mem_Ioi.1 hρ)] at h1
    rw [← he, h1]
  exact fun x hx y hy => D.coord.injOn (by rw [D.coord_source]; exact hx.1.1)
    (by rw [D.coord_source]; exact hy.1.1) ((key x hx).trans (key y hy).symm)

/-- **A core by moves at the mark.** In a small disc around an interior mark in which the net is a
star, the graft of a core along a chord in free directions differs by two moves at the mark. -/
theorem relatedNear_graft {Z : X → Disc X} {n : ℕ} {θ : Fin n → ℝ → ℝ} (hG : IsNet G)
    (hs : IsStar G D θ) (hoff : D.radius < D.centre 0) (hMG : M ⊆ G)
    (hM : M ∩ D.carrier ⊆ {D.centrePt}) (hcm : D.centrePt ∈ M)
    (hZ : D.chart = (Z D.centrePt).chart ∧ D.centre = (Z D.centrePt).centre ∧
      D.radius < (Z D.centrePt).radius)
    {t : ℝ}
    (hu : ∀ j, ∀ ρ ∈ Icc 0 D.radius, dir (θ j ρ) ≠ dir u ∧ dir (θ j ρ) ≠ dir (u + π))
    (ht : ∀ j, ∀ ρ ∈ Icc 0 D.radius, dir (θ j ρ) ≠ dir t)
    (htu : dir t ≠ dir u ∧ dir t ≠ dir (u + π)) :
    RelatedNear Z M G (D.graft u G) := by
  have hR := D.radius_pos
  obtain ⟨hS, hmeet⟩ := hs.union_chord hoff hu
  set G₂ := G \ D.half.openPart ∪ D.half.rim ∪ D.chord u (D.radius / 2) with hG₂
  have hchord : D.chord u (D.radius / 2) = D.chord u D.radius ∩ D.half.carrier :=
    D.chord_eq_inter hoff (half_pos hR) (half_le_self hR.le)
  have hn₂ : IsNet G₂ := isNet_half hG hS hoff hmeet
  -- the two discs of the moves
  have h34 : 0 < 3 * D.radius / 4 := by linarith
  have h34R : 3 * D.radius / 4 < D.radius := by linarith
  set E := D.shrink (3 * D.radius / 4) h34 h34R.le with hE
  have h38 : 0 < 3 * D.radius / 8 := by linarith
  have h38R : 3 * D.radius / 8 < D.radius := by linarith
  set E' := D.shrink (3 * D.radius / 8) h38 h38R.le with hE'
  have hEoff : E.radius < E.centre 0 := h34R.trans hoff
  have hE'off : E'.radius < E'.centre 0 := h38R.trans hoff
  have hhalfE : D.half.carrier ⊆ E.openPart := fun x hx => ⟨hx.1, (mem_closedBall.1 hx.2).trans_lt
    (show D.radius / 2 < 3 * D.radius / 4 by linarith)⟩
  have hE'half : E'.carrier ⊆ D.half.openPart := fun x hx => ⟨hx.1,
    (mem_closedBall.1 hx.2).trans_lt (show 3 * D.radius / 8 < D.radius / 2 by linarith)⟩
  have hEM : M ∩ E.carrier ⊆ {E.centrePt} := fun x hx =>
    hM ⟨hx.1, D.carrier_shrink_subset h34 h34R.le hx.2⟩
  have hE'M : M ∩ E'.carrier ⊆ {E'.centrePt} := fun x hx =>
    hM ⟨hx.1, D.carrier_shrink_subset h38 h38R.le hx.2⟩
  have hM₂ : M ⊆ G₂ := by
    intro m hm
    rcases (D.graft_eq ▸ D.subset_graft hoff hMG hM hm :
      m ∈ G₂ ∪ D.quarter.rim) with h | h
    · exact h
    · have hmc : m = D.centrePt := hM ⟨hm, h.1, (mem_sphere.1 h.2).le.trans
        (show D.radius / 4 ≤ D.radius by linarith)⟩
      have h1 : dist (D.coord m) D.centre = D.radius / 4 := mem_sphere.1 h.2
      rw [hmc, D.coord_centrePt, dist_self] at h1
      linarith
  -- outside the disc of half the radius the two agree
  set U := D.half.carrierᶜ
  have hU : IsOpen U := D.half.isClosed_carrier.isOpen_compl
  have hEU : E.rim ⊆ U := fun x hx h => (mem_ball.1 (hhalfE h).2).ne (mem_sphere.1 hx.2)
  have heq₂ : G ∩ U = G₂ ∩ U := by
    refine Subset.antisymm (fun x hx => ⟨Or.inl (Or.inl ⟨hx.1,
      fun h => hx.2 (D.half.openPart_subset_carrier h)⟩), hx.2⟩) ?_
    rintro x ⟨(h | h) | h, hx⟩
    · exact ⟨h.1, hx⟩
    · exact absurd (D.half.rim_subset_carrier h) hx
    · rw [hchord] at h
      exact absurd h.2 hx
  have hagree : ∀ {H : Set X}, G ∩ U = H ∩ U → G \ E.openPart = H \ E.openPart := fun {H} h => by
    ext x
    by_cases hx : x ∈ U
    · exact ⟨fun hh => ⟨((h ▸ ⟨hh.1, hx⟩ : x ∈ H ∩ U)).1, hh.2⟩,
        fun hh => ⟨(h.symm ▸ ⟨hh.1, hx⟩ : x ∈ G ∩ U).1, hh.2⟩⟩
    · exact ⟨fun hh => absurd (hhalfE (not_not.1 hx)) hh.2,
        fun hh => absurd (hhalfE (not_not.1 hx)) hh.2⟩
  have hcE : CutsCleanly M G E := hs.cutsCleanly_shrink hG.isClosed hM h34 h34R
  have hsE : IsStar G E θ := hs.shrink h34 h34R.le
  obtain ⟨p, hp, hpr⟩ := hsE.exists_mem_rim
  have hctrE : E.centrePt ∈ G ∩ E.carrier :=
    ⟨hsE.centrePt_mem, E.openPart_subset_carrier E.centrePt_mem_openPart⟩
  -- everything is linked to the mark
  have hl : ∀ x ∈ G ∩ E.carrier, Linked G E E.centrePt x := fun x hx =>
    hsE.isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn hctrE subset_rfl hx
  have hctr : D.centrePt ∈ D.chord u (D.radius / 2) :=
    (D.mem_chord_iff hoff (half_le_self hR.le)).2
      ⟨D.openPart_subset_carrier D.centrePt_mem_openPart, 0, ⟨by linarith, by linarith⟩,
        by rw [D.coord_centrePt, polar_zero]⟩
  -- the ends of the chord are on the circle
  have hpolar : ∀ (s a : ℝ), |s| ≤ D.radius →
      D.coord.symm (polar D.centre s a) ∈ D.chart.source ∧
        dist (D.coord (D.coord.symm (polar D.centre s a))) D.centre = |s| ∧
        D.coord (D.coord.symm (polar D.centre s a)) = polar D.centre s a := fun s a hs => by
    obtain ⟨h1, h2⟩ := D.symm_mem hoff (z := polar D.centre s a)
      (by rw [mem_closedBall, dist_polar]; exact hs)
    exact ⟨h1, by rw [h2, dist_polar], h2⟩
  have hnS : ∀ x ∈ D.carrier, x ∈ D.radial t → x ∉ G ∧ x ∉ D.chord u D.radius := by
    refine fun x hx hxt => ⟨notMem_radial hs ht hx hxt,
      notMem_radial (D.isStar_chord hoff u) (fun j ρ _ => ?_) hx hxt⟩
    fin_cases j <;> simp [Disc.chordAngles]
    exacts [htu.1.symm, htu.2.symm]
  -- with a set off the nets removed the new net is still linked
  have key₂ : ∀ S : Set X, Disjoint ((G ∪ D.chord u D.radius) ∩ D.carrier) S →
      IsPreconnected (D.half.rim \ S) →
      ∀ x ∈ (G₂ \ S) ∩ E.carrier, Linked (G₂ \ S) E E.centrePt x := by
    intro S hdis hrimS
    have hend : D.coord.symm (polar D.centre (D.radius / 2) u) ∈
        D.chord u (D.radius / 2) ∩ D.half.rim := by
      obtain ⟨h1, h2, -⟩ := hpolar (D.radius / 2) u (by rw [abs_of_pos (half_pos hR)]; linarith)
      refine ⟨⟨_, ⟨D.radius / 2, ⟨by linarith, le_rfl⟩, rfl⟩, rfl⟩, h1, ?_⟩
      rw [mem_preimage, mem_sphere]
      exact h2.trans (abs_of_pos (half_pos hR))
    have hcS : ∀ y ∈ D.chord u (D.radius / 2), y ∉ S := fun y hy => by
      rw [hchord] at hy
      exact hdis.notMem_of_mem_left
        ⟨Or.inr hy.1, ((D.mem_chord_iff hoff le_rfl).1 hy.1).1⟩
    have hC : IsPreconnected (D.chord u (D.radius / 2) ∪ D.half.rim \ S) :=
      (D.isPreconnected_chord hoff (half_le_self hR.le)).union _ hend.1
        ⟨hend.2, hcS _ hend.1⟩ hrimS
    have hCsub : D.chord u (D.radius / 2) ∪ D.half.rim \ S ⊆ (G₂ \ S) ∩ E.carrier := by
      refine union_subset
        (fun y hy => ⟨⟨Or.inr hy, hcS y hy⟩, E.openPart_subset_carrier (hhalfE ?_)⟩)
        fun y hy => ⟨⟨Or.inl (Or.inr hy.1), hy.2⟩,
          E.openPart_subset_carrier (hhalfE (D.half.rim_subset_carrier hy.1))⟩
      rw [hchord] at hy
      exact hy.2
    intro x hx
    rcases hx.1.1 with (hxG | hxr) | hxc
    rotate_left
    · exact hC.subset_connectedComponentIn (Or.inl hctr) hCsub (Or.inr ⟨hxr, hx.1.2⟩)
    · exact hC.subset_connectedComponentIn (Or.inl hctr) hCsub (Or.inl hxc)
    -- an outer piece of a ray reaches the circle
    rcases mem_insert_iff.1 ((hsE.mem_iff hx.2).1 hxG.1) with hm | hm
    · exact absurd ⟨hx.2.1, show dist (D.coord x) D.centre < D.radius / 2 by
        rw [show D.coord x = D.centre from hm, dist_self]; linarith⟩ hxG.2
    obtain ⟨j, ρ, hρ, he⟩ := mem_iUnion.1 hm
    replace he : polar D.centre ρ (θ j ρ) = D.coord x := he
    have hρ2 : D.radius / 2 ≤ ρ := by
      by_contra hlt
      exact hxG.2 ⟨hx.2.1, show dist (D.coord x) D.centre < D.radius / 2 by
        rw [← he, dist_polar, abs_of_nonneg hρ.1]; linarith⟩
    have hρR : ρ ≤ 3 * D.radius / 4 := hρ.2
    set seg := (fun σ => D.coord.symm (polar D.centre σ (θ j σ))) '' Icc (D.radius / 2) ρ
    have habs : ∀ σ ∈ Icc (D.radius / 2) ρ, |σ| ≤ D.radius := fun σ hσ => by
      rw [abs_of_nonneg (le_trans (by linarith) hσ.1)]
      linarith [hσ.2]
    have hseg : IsPreconnected seg := isPreconnected_Icc.image _
      (D.continuousOn_symm_polar hoff continuous_id (hs.continuous j) habs)
    have hsegsub : seg ⊆ (G₂ \ S) ∩ E.carrier := by
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hpolar σ (θ j σ) (habs σ hσ)
      have hσ0 : 0 ≤ σ := le_trans (by linarith) hσ.1
      have hcar : D.coord.symm (polar D.centre σ (θ j σ)) ∈ E.carrier :=
        ⟨h1, show dist (D.coord _) D.centre ≤ 3 * D.radius / 4 by
          rw [h2, abs_of_nonneg hσ0]; linarith [hσ.2]⟩
      have hσG : D.coord.symm (polar D.centre σ (θ j σ)) ∈ G := (hsE.mem_iff hcar).2
        (mem_insert_of_mem _ (mem_iUnion.2 ⟨j, σ, ⟨hσ0, hσ.2.trans hρR⟩, h3.symm⟩))
      refine ⟨⟨Or.inl (Or.inl ⟨hσG, fun h => ?_⟩), hdis.notMem_of_mem_left
        ⟨Or.inl hσG, D.carrier_shrink_subset h34 h34R.le hcar⟩⟩, hcar⟩
      · have h4 : dist (D.coord _) D.centre < D.radius / 2 := mem_ball.1 h.2
        rw [h2, abs_of_nonneg hσ0] at h4
        linarith [hσ.1]
    have hstart : D.coord.symm (polar D.centre (D.radius / 2) (θ j (D.radius / 2))) ∈
        D.half.rim := by
      obtain ⟨h1, h2, -⟩ := hpolar (D.radius / 2) (θ j (D.radius / 2))
        (habs _ (left_mem_Icc.2 hρ2))
      exact ⟨h1, mem_sphere.2 (h2.trans (abs_of_pos (half_pos hR)))⟩
    have hstart' : D.coord.symm (polar D.centre (D.radius / 2) (θ j (D.radius / 2))) ∈ seg :=
      ⟨_, left_mem_Icc.2 hρ2, rfl⟩
    have hC' : IsPreconnected (D.chord u (D.radius / 2) ∪ D.half.rim \ S ∪ seg) :=
      IsPreconnected.union (s := D.chord u (D.radius / 2) ∪ D.half.rim \ S)
        (D.coord.symm (polar D.centre (D.radius / 2) (θ j (D.radius / 2))))
        (Or.inr ⟨hstart, (hsegsub hstart').1.2⟩) hstart' hC hseg
    refine hC'.subset_connectedComponentIn (Or.inl (Or.inl hctr)) (union_subset hCsub hsegsub)
      (Or.inr ⟨ρ, right_mem_Icc.2 hρ2, ?_⟩)
    show D.coord.symm (polar D.centre ρ (θ j ρ)) = x
    rw [he]
    exact D.coord.left_inv (by rw [D.coord_source]; exact hx.2.1)
  have hl₂ : ∀ x ∈ G₂ ∩ E.carrier, Linked G₂ E E.centrePt x := fun x hx => by
    simpa only [sdiff_empty] using
      key₂ ∅ (disjoint_empty _) (by simpa using D.half.isPreconnected_rim) x ⟨⟨hx.1, id⟩, hx.2⟩
  -- the radius left free
  have hdisj : Disjoint ((G ∪ D.chord u D.radius) ∩ D.carrier) (D.radial t) :=
    disjoint_left.2 fun x hx hxt => hx.1.elim (hnS x hx.2 hxt).1 (hnS x hx.2 hxt).2
  have hgap : ∀ H : Set X, H ⊆ G ∪ D.chord u D.radius ∪ D.half.rim →
      (H ∩ E.carrier ∩ E.radial t).Subsingleton := fun H hH => by
    refine (subsingleton_rim_radial (half_pos hR) (half_le_self hR.le) t).anti ?_
    rintro x ⟨⟨hxH, hxE⟩, hxt⟩
    obtain ⟨hn1, hn2⟩ := hnS x (D.carrier_shrink_subset h34 h34R.le hxE) hxt
    rcases hH hxH with (h | h) | h
    exacts [absurd h hn1, absurd h hn2, ⟨h, hxt⟩]
  have hfree : ∀ H : Set X, H ⊆ G ∪ D.chord u D.radius ∪ D.half.rim →
      Disjoint (H ∩ E.rim) (E.radial t) := fun H hH => disjoint_left.2 fun x hx hxt => by
    obtain ⟨hn1, hn2⟩ := hnS x (D.carrier_shrink_subset h34 h34R.le (E.rim_subset_carrier hx.2)) hxt
    rcases hH hx.1 with (h | h) | h
    exacts [hn1 h, hn2 h,
      (mem_ball.1 (hhalfE (D.half.rim_subset_carrier h)).2).ne (mem_sphere.1 hx.2.2)]
  have hVE : E.chart = (Z E.centrePt).chart ∧ E.centre = (Z E.centrePt).centre ∧
      E.radius < (Z E.centrePt).radius := ⟨hZ.1, hZ.2.1, h34R.trans hZ.2.2⟩
  have hG₂sub : G₂ ⊆ G ∪ D.chord u D.radius ∪ D.half.rim := by
    rintro x ((h | h) | h)
    · exact Or.inl (Or.inl h.1)
    · exact Or.inr h
    · rw [hchord] at h
      exact Or.inl (Or.inr h.1)
  have hV : IsOpen (D.chart.source \ (G ∪ D.chord u D.radius)) := D.chart.open_source.sdiff
    (hG.isClosed.union (D.isClosed_chord hoff le_rfl))
  have harc₂ : ∀ x ∈ G₂ ∩ E.carrier ∩ E.radial t,
      ∀ᶠ y in 𝓝 x, y ∈ G₂ ↔ dist (E.coord y) E.centre = dist (E.coord x) E.centre := by
    intro x hx
    have hn := hdisj.notMem_of_mem_right hx.2
    have hxD : x ∈ D.carrier := D.carrier_shrink_subset h34 h34R.le hx.1.2
    have hxr : x ∈ D.half.rim :=
      (hG₂sub hx.1.1).resolve_left fun h => hn ⟨h, hxD⟩
    filter_upwards [hV.mem_nhds ⟨hxr.1, fun h => hn ⟨h, hxD⟩⟩] with y hy
    rw [show dist (E.coord x) E.centre = D.radius / 2 from mem_sphere.1 hxr.2]
    refine ⟨fun h => mem_sphere.1 ((hG₂sub h).resolve_left hy.2).2, fun h => ?_⟩
    exact Or.inl (Or.inr ⟨hy.1, mem_sphere.2 h⟩)
  have step₁ : IsMarkMove Z M G G₂ E := IsMarkMove.of_linked hG hn₂
    (hagree heq₂) hEM hMG hM₂ hcE (hcE.congr hU hEU heq₂) hcm hEoff hVE hl hl₂
    ⟨p, hp.1, hpr⟩ ⟨t, disjoint_left.2 fun x hx hxt => hdisj.notMem_of_mem_left
      ⟨Or.inl hx.1, D.carrier_shrink_subset h34 h34R.le hx.2⟩ hxt,
      hgap G₂ hG₂sub, harc₂,
      key₂ _ hdisj (isPreconnected_rim_sdiff_radial hoff (half_pos hR) (half_le_self hR.le) t)⟩
  -- the second circle
  have hsc : IsStar (D.chord u D.radius) E' (Disc.chordAngles u) :=
    (D.isStar_chord hoff u).shrink h38 h38R.le
  have hin : G₂ ∩ E'.carrier = D.chord u D.radius ∩ E'.carrier := by
    ext x
    refine ⟨fun hx => ⟨((half_inter_eq hoff).subset ⟨hx.1, hE'half hx.2⟩).1, hx.2⟩,
      fun hx => ⟨((half_inter_eq hoff).symm.subset ⟨hx.1, hE'half hx.2⟩).1, hx.2⟩⟩
  have hctrE' : E'.centrePt ∈ D.chord u D.radius ∩ E'.carrier :=
    ⟨hsc.centrePt_mem, E'.openPart_subset_carrier E'.centrePt_mem_openPart⟩
  have hl₃ : ∀ x ∈ G₂ ∩ E'.carrier, Linked G₂ E' E'.centrePt x := fun x hx => by
    rw [hin] at hx
    exact hsc.isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn hctrE'
      hin.symm.subset hx
  obtain ⟨q', hq', hqr'⟩ :=
    ((D.isStar_chord hoff u).shrink (r := D.radius / 4) (by linarith) (by linarith)).exists_mem_rim
  have hquart : D.quarter.carrier ⊆ E'.openPart := fun x hx =>
    ⟨hx.1, (mem_closedBall.1 hx.2).trans_lt (show D.radius / 4 < 3 * D.radius / 8 by linarith)⟩
  have hn₃ : IsNet (G₂ ∪ D.quarter.rim) := hn₂.union_rim (cutsCleanly_half_quarter hoff hM)
  have hqE' : q' ∈ D.chord u D.radius ∩ E'.carrier :=
    ⟨hq'.1, E'.openPart_subset_carrier (hquart hq'.2)⟩
  have key₄ : ∀ S : Set X, Disjoint (D.chord u D.radius ∩ E'.carrier) S →
      IsPreconnected (D.quarter.rim \ S) → ∀ x ∈ ((G₂ ∪ D.quarter.rim) \ S) ∩ E'.carrier,
        Linked ((G₂ ∪ D.quarter.rim) \ S) E' E'.centrePt x := by
    intro S hdis hrimS x hx
    have hC : IsPreconnected (D.chord u D.radius ∩ E'.carrier ∪ D.quarter.rim \ S) :=
      IsPreconnected.union q' hqE' ⟨hqr', hdis.notMem_of_mem_left hqE'⟩
        hsc.isConnected_inter_carrier.isPreconnected hrimS
    refine hC.subset_connectedComponentIn
      (F := ((G₂ ∪ D.quarter.rim) \ S) ∩ E'.carrier) (Or.inl hctrE')
      (union_subset
        (fun y hy => ⟨⟨Or.inl (hin.symm.subset hy).1, hdis.notMem_of_mem_left hy⟩, hy.2⟩)
        fun y hy => ⟨⟨Or.inr hy.1, hy.2⟩,
          E'.openPart_subset_carrier (hquart (D.quarter.rim_subset_carrier hy.1))⟩) ?_
    exact hx.1.1.imp (fun h => hin.subset ⟨h, hx.2⟩) fun h => ⟨h, hx.1.2⟩
  have hl₄ : ∀ x ∈ (G₂ ∪ D.quarter.rim) ∩ E'.carrier,
      Linked (G₂ ∪ D.quarter.rim) E' E'.centrePt x := fun x hx => by
    simpa only [sdiff_empty] using
      key₄ ∅ (disjoint_empty _) (by simpa using D.quarter.isPreconnected_rim) x ⟨⟨hx.1, id⟩, hx.2⟩
  have hrimH : E'.rim ⊆ D.half.openPart := fun x hx => hE'half (E'.rim_subset_carrier hx)
  have hc₃ : CutsCleanly M G₂ E' := ((D.isStar_chord hoff u).cutsCleanly_shrink
    (D.isClosed_chord hoff le_rfl) hM h38 h38R).congr D.half.isOpen_openPart hrimH
    (half_inter_eq hoff).symm
  have hagree₃ : G₂ \ E'.openPart = (G₂ ∪ D.quarter.rim) \ E'.openPart := by
    refine Subset.antisymm (fun x hx => ⟨Or.inl hx.1, hx.2⟩) ?_
    rintro x ⟨h | h, hx⟩
    exacts [⟨h, hx⟩, absurd (hquart (D.quarter.rim_subset_carrier h)) hx]
  have hgap' : ((G₂ ∪ D.quarter.rim) ∩ E'.carrier ∩ E'.radial t).Subsingleton := by
    refine (subsingleton_rim_radial (D := D) (r := D.radius / 4) (by linarith) (by linarith)
      t).anti ?_
    rintro x ⟨⟨hxH, hxE⟩, hxt⟩
    rcases hxH with h | h
    · exact absurd (hin.subset ⟨h, hxE⟩).1
        (hnS x (D.carrier_shrink_subset h38 h38R.le hxE) hxt).2
    · exact ⟨h, hxt⟩
  have hfree' : Disjoint (G₂ ∩ E'.carrier) (E'.radial t) := disjoint_left.2 fun x hx hxt =>
    (hnS x (D.carrier_shrink_subset h38 h38R.le hx.2) hxt).2 (hin.subset hx).1
  have harc₃ : ∀ x ∈ (G₂ ∪ D.quarter.rim) ∩ E'.carrier ∩ E'.radial t,
      ∀ᶠ y in 𝓝 x, y ∈ G₂ ∪ D.quarter.rim ↔
        dist (E'.coord y) E'.centre = dist (E'.coord x) E'.centre := by
    intro x hx
    have hxD := D.carrier_shrink_subset h38 h38R.le hx.1.2
    obtain ⟨-, hnc⟩ := hnS x hxD hx.2
    have hxh : x ∈ D.half.openPart := hE'half hx.1.2
    have hxr : x ∈ D.quarter.rim := hx.1.1.resolve_left fun h =>
      hnc ((half_inter_eq hoff).subset ⟨h, hxh⟩).1
    filter_upwards [(D.half.isOpen_openPart.sdiff (D.isClosed_chord hoff le_rfl)).mem_nhds
      ⟨hxh, hnc⟩] with y hy
    rw [show dist (E'.coord x) E'.centre = D.radius / 4 from mem_sphere.1 hxr.2]
    refine ⟨fun h => mem_sphere.1 (h.resolve_left fun h' =>
      hy.2 ((half_inter_eq hoff).subset ⟨h', hy.1⟩).1).2, fun h => ?_⟩
    exact Or.inr ⟨hy.1.1, mem_sphere.2 h⟩
  have hc₄ : CutsCleanly M (G₂ ∪ D.quarter.rim) E' := by
    refine hc₃.congr D.quarter.isClosed_carrier.isOpen_compl
      (fun x hx h => (mem_ball.1 (hquart h).2).ne (mem_sphere.1 hx.2)) ?_
    refine Subset.antisymm (fun x hx => ⟨Or.inl hx.1, hx.2⟩) ?_
    rintro x ⟨h | h, hx⟩
    exacts [⟨h, hx⟩, absurd (D.quarter.rim_subset_carrier h) hx]
  obtain ⟨p', hp', hpr'⟩ := hsc.exists_mem_rim
  have step₂ : IsMarkMove Z M G₂ (G₂ ∪ D.quarter.rim) E' := IsMarkMove.of_linked hn₂ hn₃ hagree₃
    hE'M hM₂ (hM₂.trans subset_union_left) hc₃ hc₄ hcm hE'off
    ⟨hZ.1, hZ.2.1, h38R.trans hZ.2.2⟩ hl₃ hl₄
    ⟨p', (hin.symm.subset hp').1, hpr'⟩
    ⟨t, hfree', hgap', harc₃,
      key₄ _ (disjoint_left.2 fun x hx hxt =>
          (hnS x (D.carrier_shrink_subset h38 h38R.le hx.2) hxt).2 hx.1)
        (isPreconnected_rim_sdiff_radial hoff (by linarith) (by linarith) t)⟩
  rw [D.graft_eq]
  exact (Relation.EqvGen.rel _ _ ⟨E, Or.inr step₁⟩).trans _ _ _
    (Relation.EqvGen.rel _ _ ⟨E', Or.inr step₂⟩)

end graft

end

end DefectTQFT.Net
