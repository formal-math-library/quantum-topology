/-
A chart of a state surface at the seam of a band and a disc.
-/
import Canon.Knot.StateSurface.Proofs.FibreSeamMatch
import Canon.Knot.StateSurface.Proofs.FibreUnder

/-!
# Charts at the seams

At an inner point of an end of a band the state surface has a chart with convex image in which
the upper side is, next to the band, the negative side of its form.  In the plane this is the
side of the faces of two slots and below the plane, next to the disc, that of the lower region
under one of them; the other side belongs to the other two slots.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_seamChart`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- The slot of the face just inside an end of a band, under it. -/
def seamBelowSlot (σ : Bool) : Fin 4 := if σ then 1 else 3

/-- The slot of the face beyond an end of a band. -/
def seamOuterSlot (σ : Bool) : Fin 4 := if σ then 0 else 2

/-- The slot of the face just inside an end of a band, above it. -/
def seamAboveSlot (σ : Bool) : Fin 4 := if σ then 3 else 1

/-- The marked corners. -/
theorem cornerCoord_eq : cornerCoord 0 = (3 / 4, -(3 / 4)) ∧ cornerCoord 1 = (3 / 4, 3 / 4) ∧
    cornerCoord 2 = (-(3 / 4), 3 / 4) ∧ cornerCoord 3 = (-(3 / 4), -(3 / 4)) :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {d : Drawing L F V} {c : Fin C.numCrossings}

/-- A connected piece of a box whose points in the plane are off the surface and that holds a
marked corner lies in its face. -/
theorem mem_whiteFace_of_isPreconnected {R : Set (ℝ × ℝ)} (hR : IsPreconnected R)
    (hRF : ∀ w ∈ R, planeHeightHomeomorph (d.box c w, (0 : ℝ)) ∉ F) {k : Fin 4}
    (hk : cornerCoord k ∈ R) {w : ℝ × ℝ} (hw : w ∈ R) :
    planeHeightHomeomorph (d.box c w, (0 : ℝ)) ∈ d.whiteFace (c, k) := by
  have hc : Continuous fun w => planeHeightHomeomorph (d.box c w, (0 : ℝ)) := by
    have := d.continuous_box c
    fun_prop
  refine (hR.image _ hc.continuousOn).subset_connectedComponentIn ⟨_, hk, rfl⟩ ?_ ⟨w, hw, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(groundPoint_planeHeightHomeomorph _).2, hRF x hx⟩

/-- The point beyond an end is in the face beyond it. -/
theorem mem_whiteFace_outer {σ : Bool} {w : ℝ × ℝ} (hw : w ∈ openSquare)
    (h : 1 < endCoord σ * (w.1 - w.2)) :
    planeHeightHomeomorph (d.box c w, (0 : ℝ)) ∈ d.whiteFace (c, seamOuterSlot σ) := by
  refine mem_whiteFace_of_isPreconnected
    (R := openSquare ∩ {w | 1 < endCoord σ * (w.1 - w.2)}) ?_ ?_ ?_ ⟨hw, h⟩
  · exact (((convex_Ioo _ _).prod (convex_Ioo _ _)).inter (convex_halfSpace_gt
      ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩ 1)).isPreconnected
  · rintro x ⟨hx, hx1⟩ hF
    obtain ⟨s, hs, v, -, rfl, -⟩ := exists_zero_of_mem_surface hx hF
    simp only [mem_ofPred_eq, bandBase] at hx1
    rw [show (1 - v) * s - -(v * s) = s by ring] at hx1
    cases σ <;> simp [endCoord] at hx1 <;> linarith [hs.1, hs.2]
  · cases σ <;> norm_num [seamOuterSlot, cornerCoord_eq, endCoord]

/-- Sliding along a segment of a box away from the zero point of the band reaches a face. -/
theorem mem_whiteFace_inner {σ : Bool} {a : ℝ × ℝ} (hs0 : 0 < a.1) (hs1 : a.1 < 1)
    (hv : a.2 ∈ Ioo (0 : ℝ) 1) :
    (0 < d.seamHeight c σ a →
        d.seamPoint c σ (a, 0) ∈ d.whiteFace (c, seamBelowSlot σ)) ∧
      (d.seamHeight c σ a < 0 →
        d.seamPoint c σ (a, 0) ∈ d.whiteFace (c, seamAboveSlot σ)) := by
  obtain ⟨s, v⟩ := a
  simp only at hs0 hs1 hv
  set ε := endCoord σ
  obtain ⟨b1, b2⟩ := endCoord_mul_mem σ hs0 hs1
  have hhi : 0 < d.hi c (ε * s) := d.hi_pos c _ ⟨b1, b2⟩
  have hlo : d.lo c (-(ε * s)) < 0 := d.lo_neg c _ ⟨by linarith, by linarith⟩
  set k := (1 - s) / 2
  have hk : 0 < k := by simp only [k]; linarith
  have hks : (1 + k) * s < 1 := by simp only [k]; nlinarith
  have hεv : ε = 1 ∨ ε = -1 := by cases σ <;> simp [ε, endCoord]
  have hsq : ∀ t ∈ Icc (-k) (1 + k), bandBase (ε * s) t ∈ openSquare := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_right ht.1 hs0.le
    have h2 := mul_le_mul_of_nonneg_right ht.2 hs0.le
    rcases hεv with h | h <;> rw [h] <;> simp only [bandBase] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hoff : ∀ t ∈ Icc (-k) (1 + k),
      (t ∈ Icc (0 : ℝ) 1 → d.seamHeight c σ (s, t) ≠ 0) →
      planeHeightHomeomorph (d.box c (bandBase (ε * s) t), (0 : ℝ)) ∉ F := by
    intro t ht hne hF
    obtain ⟨s', -, v', hv', e, h0⟩ := exists_zero_of_mem_surface (hsq t ht) hF
    simp only [bandBase, Prod.mk.injEq] at e
    obtain rfl : s' = ε * s := by linarith [e.1, e.2]
    have hne' : ε * s ≠ 0 := mul_ne_zero (endCoord_mem σ).2 hs0.ne'
    obtain rfl : t = v' := mul_right_cancel₀ hne' (by linarith [e.2])
    exact hne hv' h0
  have hseg : ∀ (I : Set ℝ), IsPreconnected I → I ⊆ Icc (-k) (1 + k) →
      (∀ t ∈ I, t ∈ Icc (0 : ℝ) 1 → d.seamHeight c σ (s, t) ≠ 0) →
      ∀ (sl : Fin 4) (Q : Set (ℝ × ℝ)), IsPreconnected Q → Q ⊆ openSquare →
      (∀ w ∈ Q, planeHeightHomeomorph (d.box c w, (0 : ℝ)) ∉ F) → cornerCoord sl ∈ Q →
      ∀ t₀ ∈ I, bandBase (ε * s) t₀ ∈ Q → v ∈ I →
      d.seamPoint c σ ((s, v), 0) ∈ d.whiteFace (c, sl) := by
    intro I hI hIsub hI0 sl Q hQ _ hQF hsl t₀ ht₀ ht₀Q hvI
    refine mem_whiteFace_of_isPreconnected
      (R := Q ∪ (fun t => bandBase (ε * s) t) '' I) ?_ ?_ (Or.inl hsl) (Or.inr ⟨v, hvI, rfl⟩)
    · exact IsPreconnected.union (bandBase (ε * s) t₀) ht₀Q ⟨t₀, ht₀, rfl⟩ hQ
        (hI.image _ (by unfold bandBase; fun_prop))
    · rintro w (hw | ⟨t, ht, rfl⟩)
      · exact hQF w hw
      · exact hoff t (hIsub ht) (hI0 t ht)
  -- the quadrants
  have hQ : ∀ (p q : ℝ), 0 < p * q → IsPreconnected
      (openSquare ∩ ({w : ℝ × ℝ | 0 < p * w.1} ∩ {w | 0 < q * w.2})) ∧
      ∀ w ∈ openSquare ∩ ({w : ℝ × ℝ | 0 < p * w.1} ∩ {w | 0 < q * w.2}),
        planeHeightHomeomorph (d.box c w, (0 : ℝ)) ∉ F := by
    intro p q hpq
    refine ⟨(((convex_Ioo _ _).prod (convex_Ioo _ _)).inter (Convex.inter
      (convex_halfSpace_gt ((p • LinearMap.fst ℝ ℝ ℝ).isLinear) 0)
      (convex_halfSpace_gt ((q • LinearMap.snd ℝ ℝ ℝ).isLinear) 0))).isPreconnected, ?_⟩
    rintro w ⟨hw, hw1, hw2⟩ hF
    obtain ⟨s', -, v', hv', rfl, -⟩ := exists_zero_of_mem_surface hw hF
    have h3 := mul_pos (show 0 < p * ((1 - v') * s') from hw1) (show 0 < q * -(v' * s') from hw2)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
      nlinarith [mul_nonneg (mul_nonneg hpq.le (mul_nonneg (sub_nonneg.2 hv'.2) hv'.1))
        (mul_self_nonneg s')]
  constructor
  · intro hH
    obtain ⟨h1, h2⟩ := hQ ε ε (by rw [endCoord_mul_self]; norm_num)
    refine hseg (Icc (-k) v) isPreconnected_Icc (Icc_subset_Icc le_rfl (by linarith [hv.2]))
      (fun t ht ht' h0 => ?_) _ _ h1 inter_subset_left h2 ?_ (-k) ⟨le_rfl, by linarith [hv.1]⟩
      ⟨hsq _ ⟨le_rfl, by linarith⟩, ?_, ?_⟩ ⟨by linarith [hv.1], le_rfl⟩
    · simp only [seamHeight] at hH h0
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hlo.trans hhi).le)]
    · cases σ <;> norm_num [seamBelowSlot, cornerCoord_eq, ε, endCoord]
    · show 0 < ε * ((1 - -k) * (ε * s))
      rw [show ε * ((1 - -k) * (ε * s)) = ε * ε * ((1 + k) * s) by ring, endCoord_mul_self, one_mul]
      positivity
    · show 0 < ε * -(-k * (ε * s))
      rw [show ε * -(-k * (ε * s)) = ε * ε * (k * s) by ring, endCoord_mul_self, one_mul]
      positivity
  · intro hH
    obtain ⟨h1, h2⟩ := hQ (-ε) (-ε) (by rw [neg_mul_neg, endCoord_mul_self]; norm_num)
    refine hseg (Icc v (1 + k)) isPreconnected_Icc (Icc_subset_Icc (by linarith [hv.1]) le_rfl)
      (fun t ht ht' h0 => ?_) _ _ h1 inter_subset_left h2 ?_ (1 + k)
      ⟨by linarith [hv.2], le_rfl⟩ ⟨hsq _ ⟨by linarith, le_rfl⟩, ?_, ?_⟩
      ⟨le_rfl, by linarith [hv.2]⟩
    · simp only [seamHeight] at hH h0
      nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 (hlo.trans hhi).le)]
    · cases σ <;> norm_num [seamAboveSlot, cornerCoord_eq, ε, endCoord]
    · show 0 < -ε * ((1 - (1 + k)) * (ε * s))
      rw [show -ε * ((1 - (1 + k)) * (ε * s)) = ε * ε * (k * s) by ring, endCoord_mul_self, one_mul]
      positivity
    · show 0 < -ε * -((1 + k) * (ε * s))
      rw [show -ε * -((1 + k) * (ε * s)) = ε * ε * ((1 + k) * s) by ring, endCoord_mul_self,
        one_mul]
      positivity

/-- **The chart at a seam.** -/
theorem exists_seamChart (hF : D.IsAllAStateSurface L F) (d : Drawing L F V)
    (c : Fin C.numCrossings) (σ : Bool) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ),
      d.bandPoint c (endCoord σ, u) ∈ e.source ∧ Convex ℝ e.target ∧
      Disjoint e.source L.carrier ∧ (∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) ∧
      (∀ p ∈ e.source ∩ d.bandDomain c, p ∈ d.band c →
        ∀ᶠ q in 𝓝 p, q ∉ F → (0 < (e q).2 ↔ d.bandForm c q < 0)) ∧
      (∀ q ∈ e.source, q ∉ F → q 2 = 0 →
        (0 < (e q).2 → q ∈ d.whiteFace (c, 1) ∪ d.whiteFace (c, 2)) ∧
        ((e q).2 < 0 → q ∈ d.whiteFace (c, 0) ∪ d.whiteFace (c, 3))) ∧
      (∀ p ∈ e.source, p ∈ F → p 2 < 0 → p ∉ d.band c → ∀ᶠ q in 𝓝 p, q ∉ F →
        (0 < (e q).2 → d.IsUnder (c, if σ then 1 else 2) q) ∧
        ((e q).2 < 0 → d.IsUnder (c, if σ then 0 else 3) q)) ∧
      (∃ p ∈ e.source, p 2 < 0 ∧
        ∀ j, d.bandPoint c (endCoord σ, u) ∈ range (d.disc j) → p ∈ range (d.disc j)) ∧
      ∃ p ∈ e.source, p ∈ d.band c ∧ p ∈ d.bandDomain c := by
  set ε := endCoord σ with hεdef
  set r := d.bandPoint c (ε, u)
  obtain ⟨eD, heD⟩ := d.exists_isEndDisc
  set j := eD c σ
  have hr : r ∈ range (d.disc j) := heD c σ u (Ioo_subset_Icc_self hu)
  obtain ⟨e₁, δ, η, hW, heL⟩ := exists_isSeamWindow hF d c σ hu hr
  set W := Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ) with hWdef
  have hδ := hW.δ_pos
  have hη := hW.η_pos
  have hz0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have hu' : u ∈ Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  set a₂ : ℝ × ℝ := (1 + δ / 2, u)
  have ha₂ : a₂ ∈ W := ⟨⟨by simp [a₂]; linarith, by simp [a₂]; linarith⟩, hu'⟩
  have ha₂1 : 1 < a₂.1 := by simp [a₂]; linarith
  -- the side functions
  obtain ⟨f, hfloc, hfval, hcrit⟩ := d.lowerSystem.exists_sides
  rw [d.surface_lowerSystem] at hcrit
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < 0}
  have hlin : IsLinearMap ℝ fun w : ℝ × ℝ => ε * (w.1 - w.2) :=
    ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩
  have hsqc : Convex ℝ openSquare := (convex_Ioo _ _).prod (convex_Ioo _ _)
  set Rin : Set (ℝ × ℝ) :=
    openSquare ∩ ({w | ε * (w.1 - w.2) < 1} ∩ {w | -1 < ε * (w.1 - w.2)})
  set Rout : Set (ℝ × ℝ) := openSquare ∩ {w | 1 < ε * (w.1 - w.2)}
  set Rall : Set (ℝ × ℝ) := openSquare ∩ {w | -1 < ε * (w.1 - w.2)}
  have hplane : ∀ (i : Fin d.numDiscs) (R : Set (ℝ × ℝ)), Convex ℝ R → R ⊆ openSquare →
      (∀ w ∈ R, planeHeightHomeomorph (d.box c w, (0 : ℝ)) ∉ range (d.disc i)) →
      ∃ g, ∀ w ∈ R, ∀ᶠ q in 𝓝[H] planeHeightHomeomorph (d.box c w, (0 : ℝ)), f i q = g := by
    intro i R hRc _ hR0
    obtain ⟨g, hg⟩ := exists_planeValue (isCompact_range (d.isEmbedding_disc i).continuous).isClosed
      (hfloc i) (hRc.isPreconnected.image _ (d.continuous_box c).continuousOn)
      (by rintro _ ⟨w, hw, rfl⟩; exact hR0 w hw)
    exact ⟨g, fun w hw => hg _ (mem_image_of_mem _ hw)⟩
  have hend : ∀ {τ : Bool} {v : ℝ},
      ε * ((bandBase (endCoord τ) v).1 - (bandBase (endCoord τ) v).2) =
      ε * endCoord τ := fun {τ v} => by simp only [bandBase]; ring
  obtain ⟨gin, hgin'⟩ := hplane j Rin (hsqc.inter ((convex_halfSpace_lt hlin 1).inter
    (convex_halfSpace_gt hlin (-1)))) inter_subset_left fun w hw hmem => by
      obtain ⟨τ, v, -, rfl⟩ := exists_end_of_plane_mem_disc hw.1 hmem
      obtain ⟨h1, h2⟩ := hw.2
      simp only [mem_ofPred_eq, hend] at h1 h2
      cases σ <;> cases τ <;> simp [ε, endCoord] at h1 h2
  obtain ⟨gout, hgout'⟩ := hplane j Rout (hsqc.inter (convex_halfSpace_gt hlin 1))
    inter_subset_left fun w hw hmem => by
      obtain ⟨τ, v, -, rfl⟩ := exists_end_of_plane_mem_disc hw.1 hmem
      have h2 := hw.2
      simp only [mem_ofPred_eq, hend] at h2
      cases σ <;> cases τ <;> simp [ε, endCoord] at h2 <;> linarith
  have hcoordIn : ∀ a : ℝ × ℝ, a.1 ∈ Ioo (0 : ℝ) 1 → a.2 ∈ Icc (0 : ℝ) 1 →
      bandBase (ε * a.1) a.2 ∈ Rin := by
    rintro ⟨s, v⟩ ⟨h0, h1⟩ ⟨v0, v1⟩
    have h2 := mul_le_mul_of_nonneg_right v1 h0.le
    have h3 := mul_nonneg v0 h0.le
    have h4 : ε * ((bandBase (ε * s) v).1 - (bandBase (ε * s) v).2) = s := by
      simp only [bandBase]
      linear_combination s * endCoord_mul_self σ
    refine ⟨?_, show _ < (1 : ℝ) by rw [h4]; exact h1, show (-1 : ℝ) < _ by rw [h4]; linarith⟩
    cases σ <;> simp [ε, endCoord, bandBase] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hgin : ∀ a : ℝ × ℝ, a.1 ∈ Ioo (0 : ℝ) 1 → a.2 ∈ Icc (0 : ℝ) 1 →
      ∀ᶠ q in 𝓝[H] d.seamPoint c σ (a, 0), f j q = gin := fun a h1 h2 =>
    hgin' _ (hcoordIn a h1 h2)
  have hcoordOut : bandBase (ε * a₂.1) a₂.2 ∈ Rout := by
    refine ⟨hW.square_mem a₂ ha₂, show (1 : ℝ) < _ from ?_⟩
    simp only [bandBase]
    have := endCoord_mul_self σ
    calc (1 : ℝ) < a₂.1 := ha₂1
      _ = _ := by linear_combination -a₂.1 * this
  have hgout : ∀ᶠ q in 𝓝[H] d.seamPoint c σ (a₂, 0), f j q = gout := hgout' _ hcoordOut
  have hne := hW.outer_value_ne (hfloc j) hgin (hfval j) ha₂ ha₂1 hgout
  -- the other discs have one value there
  have hother : ∀ i ≠ j, ∃ g, (∀ w ∈ Rall, ∀ᶠ q in 𝓝[H] planeHeightHomeomorph (d.box c w, (0 : ℝ)),
      f i q = g) ∧ ∀ w ∈ W ×ˢ Ioo (-η) 0, f i (d.seamPoint c σ w) = g := by
    intro i hi
    obtain ⟨g, hg⟩ := hplane i Rall (hsqc.inter (convex_halfSpace_gt hlin (-1))) inter_subset_left
      fun w hw hmem => by
        obtain ⟨τ, v, hv, rfl⟩ := exists_end_of_plane_mem_disc hw.1 hmem
        have h2 := hw.2
        simp only [mem_ofPred_eq, hend] at h2
        obtain rfl : τ = σ := by cases σ <;> cases τ <;> simp [ε, endCoord] at h2 ⊢
        refine disjoint_left.1 (d.disjoint_disc hi) hmem ?_
        have h := heD c τ v hv
        rwa [bandPoint_end] at h
    refine ⟨g, hg, fun w hw => ?_⟩
    have hoff : ∀ x ∈ W ×ˢ Ioo (-η) 0, d.seamPoint c σ x ∈ H \ range (d.disc i) := fun x hx =>
      ⟨by show d.seamPoint c σ x 2 < 0; rw [seamPoint_height]; exact hx.2.2,
        fun h => hi (hW.eq_disc _ (hW.mem_source _ hx.1 _ ⟨hx.2.1, hx.2.2.trans hη⟩) i h)⟩
    have hlim : Tendsto (fun t : ℝ => d.seamPoint c σ (a₂, t)) (𝓝[<] 0)
        (𝓝[H] planeHeightHomeomorph (d.box c (bandBase (ε * a₂.1) a₂.2), (0 : ℝ))) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' ((d.continuous_seamPoint c σ).comp
        (by fun_prop : Continuous fun t : ℝ => (a₂, t))) 0 _ rfl).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < 0) => by
          show d.seamPoint c σ (a₂, t) 2 < 0
          rwa [seamPoint_height]⟩
    obtain ⟨t, ht, ht'⟩ := ((hlim.eventually (hg _ ⟨hcoordOut.1,
      show (-1 : ℝ) < _ by linarith [show (1 : ℝ) < _ from hcoordOut.2]⟩)).and
        (Ioo_mem_nhdsLT (show -η < 0 by linarith))).exists
    rw [← ht]
    exact (((convex_Ioo _ _).prod (convex_Ioo _ _)).prod (convex_Ioo _ _)).isPreconnected.constant
      (f := fun w => f i (d.seamPoint c σ w)) (fun x hx => (continuousAt_const.congr
        (EventuallyEq.symm ((d.continuous_seamPoint c σ).continuousAt.eventually
          (hfloc i _ (hoff x hx))))).continuousWithinAt) hw (y := (a₂, t)) ⟨ha₂, ht'⟩
  choose g hg hgw using hother
  -- the region under a corner
  have hcorner : ∀ k : Fin 4, cornerCoord k ∈ Rall → ∀ gj,
      (∀ᶠ q in 𝓝[H] d.cornerPoint (c, k), f j q = gj) →
      ∀ w ∈ W ×ˢ Ioo (-η) 0, d.seamPoint c σ w ∉ F → f j (d.seamPoint c σ w) = gj →
        d.IsUnder (c, k) (d.seamPoint c σ w) := by
    intro k hk gj hgj w hw hwF hfw
    have hwH : d.seamPoint c σ w 2 < 0 := by rw [seamPoint_height]; exact hw.2.2
    refine ⟨⟨hwH, hwF⟩, mem_closure_iff_nhds.2 fun U hU => ?_⟩
    have hall : ∀ i, ∀ᶠ q in 𝓝[H] d.cornerPoint (c, k), f i q = f i (d.seamPoint c σ w) := by
      intro i
      by_cases hi : i = j
      · subst hi
        rw [hfw]
        exact hgj
      · rw [hgw i hi w hw]
        exact hg i hi _ hk
    have hFc : IsClosed F := (isCompact_allAStateSurface hF).isClosed
    have := neBot_nhdsWithin_neg (p := d.cornerPoint (c, k)) (groundPoint_planeHeightHomeomorph _).2
    obtain ⟨q, hqU, hqH, hqF, hqf⟩ := ((show ∀ᶠ q in 𝓝[H] d.cornerPoint (c, k), q ∈ U from
      nhdsWithin_le_nhds hU).and (eventually_mem_nhdsWithin.and
        ((show ∀ᶠ q in 𝓝[H] d.cornerPoint (c, k), q ∉ F from
          nhdsWithin_le_nhds (hFc.isOpen_compl.mem_nhds (cornerPoint_notMem _))).and
            (eventually_all.2 hall)))).exists
    exact ⟨q, hqU, (hcrit _ ⟨hwH, hwF⟩ q ⟨hqH, hqF⟩).2 fun i => (hqf i).symm⟩
  have hBelow : ∀ w ∈ W ×ˢ Ioo (-η) 0, d.seamPoint c σ w ∉ F → f j (d.seamPoint c σ w) = gin →
      d.IsUnder (c, seamBelowSlot σ) (d.seamPoint c σ w) := by
    have hk : cornerCoord (seamBelowSlot σ) ∈ Rin := by
      cases σ <;> norm_num [Rin, seamBelowSlot, cornerCoord_eq, ε, endCoord]
    exact hcorner _ ⟨hk.1, hk.2.2⟩ gin (hgin' _ hk)
  have hOuter : ∀ w ∈ W ×ˢ Ioo (-η) 0, d.seamPoint c σ w ∉ F → f j (d.seamPoint c σ w) = gout →
      d.IsUnder (c, seamOuterSlot σ) (d.seamPoint c σ w) := by
    have hk : cornerCoord (seamOuterSlot σ) ∈ Rout := by
      cases σ <;> norm_num [Rout, seamOuterSlot, cornerCoord_eq, ε, endCoord]
    exact hcorner _ ⟨hk.1, show (-1 : ℝ) < _ by linarith [show (1 : ℝ) < _ from hk.2]⟩ gout
      (hgout' _ hk)
  -- near the end point the disc is connected and low
  obtain ⟨z₀, hz₀⟩ := hr
  set Γ := d.disc j
  have himg : d.seamPoint c σ '' (W ×ˢ Ioo (-η) η) ∈ 𝓝 r :=
    hW.isOpen_image.mem_nhds ⟨((1, u), 0), ⟨⟨⟨by linarith, by linarith⟩, hu'⟩, hz0⟩,
      seamPoint_end d c σ u⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1
    ((d.isEmbedding_disc j).continuous.continuousAt.preimage_mem_nhds (hz₀.symm ▸ himg))
  obtain ⟨N, hN, hNsub⟩ := Filter.mem_comap.1
    ((d.isEmbedding_disc j).isInducing.nhds_eq_comap z₀ ▸ Metric.ball_mem_nhds z₀ hρ)
  simp only [Γ] at hz₀
  rw [hz₀] at hN
  obtain ⟨δ', η', hδ', hη', hδ'1, himg', hwin'⟩ :=
    d.exists_seamWindow c σ hu (Filter.inter_mem himg hN)
  set W' := Ioo (1 - δ') (1 + δ') ×ˢ Ioo (u - δ') (u + δ')
  have hsub : ∀ a ∈ W', ∀ z ∈ Ioo (-η') η', a ∈ W ∧ z ∈ Ioo (-η) η := by
    intro a ha z hz
    obtain ⟨h1, -, -, h4⟩ := hwin' a ha
    obtain ⟨⟨a', z'⟩, ⟨ha', hz'⟩, e⟩ := (h4 z hz).1
    have h5 := congrArg (d.seamCoord c σ) e
    rw [seamCoord_seamPoint (hW.square_mem a' ha') (hW.fst_pos ha'),
      seamCoord_seamPoint h1 (by linarith [ha.1.1])] at h5
    simp only [Prod.mk.injEq] at h5
    obtain ⟨⟨e1, e2⟩, rfl⟩ := h5
    obtain rfl : a' = a := Prod.ext e1 e2
    exact ⟨ha', hz'⟩
  have hW' : d.IsSeamWindow c σ j e₁ u δ' η' := {
    δ_pos := hδ'
    η_pos := hη'
    δ_lt_one := hδ'1
    isOpen_image := himg'
    square_mem := fun a ha => (hwin' a ha).1
    unit_mem := fun a ha => (hwin' a ha).2.1
    height_lt := fun a ha => (hwin' a ha).2.2.1
    mem_source := fun a ha z hz => hW.mem_source a (hsub a ha z hz).1 z (hsub a ha z hz).2
    surface_iff := hW.surface_iff
    eq_disc := hW.eq_disc
    agree := fun a ha h1 => hW.agree a
      (hsub a ha (d.seamHeight c σ a) (by
        have := abs_lt.1 (hwin' a ha).2.2.1
        constructor <;> linarith [this.1, this.2])).1 h1 }
  set Low : Set ((ℝ × ℝ) × ℝ) := {w | 1 < w.1.1 ∨ w.2 < d.seamHeight c σ w.1}
  set Pocket : Set ((ℝ × ℝ) × ℝ) := {w | w.1.1 < 1 ∧ d.seamHeight c σ w.1 < w.2}
  have hHc : Continuous fun w : (ℝ × ℝ) × ℝ => d.seamHeight c σ w.1 :=
    (d.continuous_seamHeight c σ).comp continuous_fst
  have hlow : ∀ a ∈ W', ∀ z ∈ Ioo (-η') η', d.seamPoint c σ (a, z) ∈ range Γ → z < 0 →
      1 < a.1 ∨ z < d.seamHeight c σ a := by
    set K : Set (Metric.closedBall (0 : ℂ) 1) := {y | ‖(y : ℂ)‖ < 1 ∧ dist y z₀ < ρ}
    have hK : IsPreconnected K := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      rw [show Subtype.val '' K = Metric.ball (0 : ℂ) 1 ∩ Metric.ball (z₀ : ℂ) ρ from ?_]
      · exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      ext y
      refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨y, Metric.ball_subset_closedBall h1⟩,
        ⟨by simpa using h1, h2⟩, rfl⟩⟩
      rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h1, h2⟩
    have hmemK : ∀ a ∈ W', ∀ z ∈ Ioo (-η') η', z < 0 → ∀ y, Γ y = d.seamPoint c σ (a, z) →
        y ∈ K ∧ d.seamCoord c σ (Γ y) = (a, z) := by
      intro a ha z hz hz0' y hy
      obtain ⟨ha', hz'⟩ := hsub a ha z hz
      refine ⟨⟨(mem_closedBall_zero_iff.1 y.2).lt_of_ne fun h => ?_,
        hNsub (show Γ y ∈ N from hy.symm ▸ ((hwin' a ha).2.2.2 z hz).2)⟩, ?_⟩
      · have := (d.disc_height j y).2.2 h
        rw [show d.disc j y = Γ y from rfl, hy, seamPoint_height] at this
        exact hz0'.ne this
      · rw [hy, seamCoord_seamPoint (hW.square_mem a ha') (hW.fst_pos ha')]
    have hKw : ∀ y ∈ K, ∃ w ∈ W ×ˢ Ioo (-η) η, d.seamPoint c σ w = Γ y := fun y hy => hρsub hy.2
    have hKcoord : ContinuousOn (fun y => d.seamCoord c σ (Γ y)) K := by
      intro y hy
      obtain ⟨⟨⟨s, v⟩, z⟩, ⟨ha, hz⟩, e⟩ := hKw y hy
      have habove : Γ y ∈ d.aboveBox c := by
        rw [← e]
        exact seamPoint_mem_aboveBox (hW.square_mem _ ha)
      refine ((continuousAt_seamCoord habove ?_).comp
        (d.isEmbedding_disc j).continuous.continuousAt).continuousWithinAt
      show (d.coord c (Γ y)).1 - (d.coord c (Γ y)).2 ≠ 0
      rw [← e, coord_seamPoint (hW.square_mem _ ha)]
      simp only [bandBase]
      rw [show (1 - v) * (endCoord σ * s) - -(v * (endCoord σ * s)) = endCoord σ * s by ring]
      exact mul_ne_zero (endCoord_mem σ).2 (hW.fst_pos ha).ne'
    have hKsplit : (fun y => d.seamCoord c σ (Γ y)) '' K ⊆ Low ∪ Pocket := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨⟨a, z⟩, ⟨ha, hz⟩, e⟩ := hKw y hy
      have hb := disc_mem_below d j hy.1
      rw [show d.disc j y = d.seamPoint c σ (a, z) from e.symm] at hb
      have hz' : z < 0 := by simpa [seamPoint_height] using hb.1
      have hne : a.1 ≤ 1 → z ≠ d.seamHeight c σ a := fun h1 h2 => hb.2 c
        ((seamPoint_mem_band_iff (hW.square_mem a ha) (hW.fst_pos ha)
          (Ioo_subset_Icc_self (hW.unit_mem a ha))).2 ⟨h1, h2⟩)
      show d.seamCoord c σ (Γ y) ∈ Low ∪ Pocket
      rw [← e, seamCoord_seamPoint (hW.square_mem a ha) (hW.fst_pos ha)]
      rcases lt_trichotomy a.1 1 with h | h | h
      · exact (hne h.le).lt_or_gt.imp Or.inr fun h2 => ⟨h, h2⟩
      · refine Or.inl (Or.inr (hz'.trans_le ?_))
        rw [show a = (1, a.2) from Prod.ext h rfl, seamHeight_end]
      · exact Or.inl (Or.inl h)
    obtain ⟨⟨a₀, t₀⟩, ⟨⟨ha₀, ht₀⟩, ht₀0, ht₀L⟩, ⟨y₀, hy₀⟩⟩ :=
      hW'.exists_disc_low (hfloc j) hgin (hfval j)
        (a := ((1 + δ' / 2 : ℝ), u)) ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        (show (1 : ℝ) < 1 + δ' / 2 by linarith) (gout := gout) (hgout' _ ⟨
          (hwin' _ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩).1, show (1 : ℝ) < _ by
            simp only [bandBase]
            calc (1 : ℝ) < 1 + δ' / 2 := by linarith
              _ = _ := by linear_combination -(1 + δ' / 2) * endCoord_mul_self σ⟩)
    have hLowK : (fun y => d.seamCoord c σ (Γ y)) '' K ⊆ Low := by
      refine (hK.image _ hKcoord).subset_left_of_subset_union ?_ ?_ ?_ hKsplit ?_
      · exact (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).union
          (isOpen_lt continuous_snd hHc)
      · exact (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const).inter
          (isOpen_lt hHc continuous_snd)
      · exact disjoint_left.2 fun w hl hp =>
          hl.elim (fun h => lt_asymm h hp.1) fun h => lt_asymm h hp.2
      · obtain ⟨h1, h2⟩ := hmemK a₀ ha₀ t₀ ht₀ ht₀0 y₀ hy₀
        exact ⟨_, ⟨y₀, h1, rfl⟩, by show d.seamCoord c σ (Γ y₀) ∈ Low; rw [h2]; exact ht₀L⟩
    rintro a ha z hz ⟨y, hy⟩ hz'
    obtain ⟨h1, h2⟩ := hmemK a ha z hz hz' y hy
    have := hLowK ⟨y, h1, rfl⟩
    simp only [h2] at this
    exact this
  -- the chart
  have hru : ((1, u) : ℝ × ℝ) ∈ W' := ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hre : r ∈ e₁.source := by
    have h := hW.mem_source (1, u) ⟨⟨by linarith, by linarith⟩, hu'⟩ 0 hz0
    rwa [seamPoint_end] at h
  set O := d.seamPoint c σ '' (W' ×ˢ Ioo (-η') η')
  have hOsrc : O ⊆ e₁.source := by
    rintro _ ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩
    exact hW'.mem_source a ha z hz
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1
    ((e₁.isOpen_image_of_subset_source himg' hOsrc).mem_nhds
    ⟨r, ⟨((1, u), 0), ⟨hru, by linarith, hη'⟩, seamPoint_end d c σ u⟩, rfl⟩ : e₁ '' O ∈ 𝓝 (e₁ r))
  set e := (e₁.symm.restrOpen (Metric.ball (e₁ r) R) Metric.isOpen_ball).symm
  have hcoe : ∀ q, e q = e₁ q := fun q => rfl
  have hsrc : ∀ q, q ∈ e.source ↔ q ∈ e₁.source ∧ e₁ q ∈ Metric.ball (e₁ r) R := fun q => Iff.rfl
  have htgt : e.target = Metric.ball (e₁ r) R := by
    show e₁.target ∩ Metric.ball (e₁ r) R = _
    refine inter_eq_right.2 (hRsub.trans ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact e₁.map_source (hOsrc hq)
  have hsrcO : ∀ q ∈ e.source, ∃ a ∈ W', ∃ z ∈ Ioo (-η') η', d.seamPoint c σ (a, z) = q := by
    intro q hq
    obtain ⟨x, ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩, hx⟩ := hRsub ((hsrc q).1 hq).2
    exact ⟨a, ha, z, hz, e₁.injOn (hOsrc ⟨(a, z), ⟨ha, hz⟩, rfl⟩) ((hsrc q).1 hq).1 hx⟩
  have hre' : r ∈ e.source := (hsrc r).2 ⟨hre, Metric.mem_ball_self hR⟩
  refine ⟨e, hre', htgt ▸ convex_ball _ _, heL.mono_left fun q hq => ((hsrc q).1 hq).1,
    fun q hq => by rw [hcoe]; exact hW.surface_iff q ((hsrc q).1 hq).1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨hp, hpd⟩ hpb
    obtain ⟨a, ha, z, hz, rfl⟩ := hsrcO p hp
    obtain ⟨-, rfl⟩ := (seamPoint_mem_band_iff (hW'.square_mem a ha) (hW'.fst_pos ha)
      (Ioo_subset_Icc_self (hW'.unit_mem a ha))).1 hpb
    refine hW'.agree a ha ?_
    have h := hpd.2.1
    rw [coord_seamPoint (hW'.square_mem a ha)] at h
    simp only [bandBase] at h
    rw [show (1 - a.2) * (endCoord σ * a.1) - -(a.2 * (endCoord σ * a.1)) = endCoord σ * a.1
      by ring, abs_mul, abs_of_pos (hW'.fst_pos ha)] at h
    cases σ <;> simpa [endCoord] using h
  · intro q hq hqF hq2
    obtain ⟨a, ha, z, hz, rfl⟩ := hsrcO q hq
    rw [seamPoint_height] at hq2
    obtain rfl : z = 0 := hq2
    rw [hcoe]
    have hs := hW'.fst_pos ha
    have hne0 : (e₁ (d.seamPoint c σ (a, 0))).2 ≠ 0 := fun h =>
      hqF ((hW'.surface_iff _ (hW'.mem_source a ha 0 hz)).2 h)
    have hsn : a.1 ≠ 1 := fun h1 => hqF ((hW'.mem_surface_iff ha hz).2
      (Or.inl ⟨h1.le, by rw [show a = (1, a.2) from Prod.ext h1 rfl, seamHeight_end]⟩))
    rcases hsn.lt_or_gt with h1 | h1
    · rcases lt_trichotomy (d.seamHeight c σ a) 0 with hH | hH | hH
      · have hnb := fun h => hW'.not_below_upper (hfloc j) hgin (hfval j) ha
          ((hW'.below_plane_congr ha (Or.inr ⟨h1, hH⟩)).1 h)
        have hface := (mem_whiteFace_inner hs h1 (hW'.unit_mem a ha)).2 hH
        cases σ <;> simp [endCoord, seamAboveSlot] at hnb hface ⊢
        · exact ⟨fun _ => Or.inl hface, fun h => by linarith⟩
        · exact ⟨fun h => by linarith, fun _ => Or.inr hface⟩
      · exact absurd ((hW'.mem_surface_iff ha hz).2 (Or.inl ⟨h1.le, hH.symm⟩)) hqF
      · have hb := hW'.below_plane_of_pos ha h1 hH
        have hface := (mem_whiteFace_inner hs h1 (hW'.unit_mem a ha)).1 hH
        cases σ <;> simp [endCoord, seamBelowSlot] at hb hface ⊢
        · exact ⟨fun h => by linarith, fun _ => Or.inr hface⟩
        · exact ⟨fun _ => Or.inl hface, fun h => by linarith⟩
    · have hnb := fun h => hW'.not_below_upper (hfloc j) hgin (hfval j) ha
        ((hW'.below_plane_congr ha (Or.inl h1)).1 h)
      have hface : d.seamPoint c σ (a, 0) ∈ d.whiteFace (c, seamOuterSlot σ) :=
        mem_whiteFace_outer (hW'.square_mem a ha) (by
          simp only [bandBase]
          calc (1 : ℝ) < a.1 := h1
            _ = _ := by linear_combination -a.1 * endCoord_mul_self σ)
      cases σ <;> simp [endCoord, seamOuterSlot] at hnb hface ⊢
      · exact ⟨fun _ => Or.inr hface, fun h => by linarith⟩
      · exact ⟨fun h => by linarith, fun _ => Or.inl hface⟩
  · intro p hp hpF hp2 hpb
    obtain ⟨a, ha, z, hz, rfl⟩ := hsrcO p hp
    rw [seamPoint_height] at hp2
    have hdisc : d.seamPoint c σ (a, z) ∈ range Γ :=
      ((hW'.mem_surface_iff ha hz).1 hpF).resolve_left
      fun h => hpb ((seamPoint_mem_band_iff (hW'.square_mem a ha) (hW'.fst_pos ha)
        (Ioo_subset_Icc_self (hW'.unit_mem a ha))).2 h)
    have hmatch := hW'.eventually_match_of_low (hfloc j) hgin (hfval j) ha hz hp2
      (hlow a ha z hz hdisc hp2)
    have hz' : z ∈ Ioo (-η') 0 := ⟨hz.1, hp2⟩
    have hopen : d.seamPoint c σ '' (W' ×ˢ Ioo (-η') η') ∈ 𝓝 (d.seamPoint c σ (a, z)) :=
      himg'.mem_nhds ⟨(a, z), ⟨ha, hz⟩, rfl⟩
    filter_upwards [hopen, (isOpen_lt (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2) (by fun_prop)
      continuous_const).mem_nhds (show d.seamPoint c σ (a, z) 2 < 0 by
        rw [seamPoint_height]; exact hp2),
      hmatch] with q hqO hq2 hqm hqF
    obtain ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩ := hqO
    have ht0 : t < 0 := by simpa [seamPoint_height] using hq2
    have hw : (b, t) ∈ W ×ˢ Ioo (-η) 0 := ⟨(hsub b hb t ht).1, (hsub b hb t ht).2.1, ht0⟩
    have hm := hqm hqF
    rw [hcoe]
    have hne0 : (e₁ (d.seamPoint c σ (b, t))).2 ≠ 0 := fun h =>
      hqF ((hW'.surface_iff _ (hW'.mem_source b hb t ht)).2 h)
    have htwo : ∀ x y z : ℤˣ, y ≠ z → x ≠ z → x = y := by decide
    have hin := fun h : f j (d.seamPoint c σ (b, t)) = gin => hBelow _ hw hqF h
    have hout := fun h : f j (d.seamPoint c σ (b, t)) ≠ gin => hOuter _ hw hqF (htwo _ _ _ hne h)
    cases σ <;> simp [endCoord, seamBelowSlot, seamOuterSlot] at hm hin hout ⊢
    · exact ⟨fun h => hout fun he => lt_asymm h (hm.2 he), fun h => hin (hm.1 h)⟩
    · exact ⟨fun h => hin (hm.1 h), fun h => hout fun he => lt_asymm h (hm.2 he)⟩
  · have hz₀1 : ‖(z₀ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z₀.2
    let y : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t => ⟨((max 0 (min 1 t) : ℝ) : ℂ) * z₀, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_max_left _ _)]
      exact mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (norm_nonneg _) hz₀1⟩
    have hy : Continuous fun t => Γ (y t) := (d.isEmbedding_disc j).continuous.comp (by fun_prop)
    have hy1 : Γ (y 1) = r := by
      rw [← hz₀]
      congr 1
      exact Subtype.ext (by simp [y])
    obtain ⟨t, ht, ht'⟩ := ((((hy.tendsto 1).eventually (eventually_mem_set.2
      (e.open_source.mem_nhds (hy1.symm ▸ hre')))).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
    refine ⟨Γ (y t), ht, ?_, fun i hi => ?_⟩
    · refine (d.disc_height j (y t)).1.lt_of_ne fun h => ?_
      have h1 := (d.disc_height j (y t)).2.1 h
      simp only [y, norm_mul, Complex.norm_real, Real.norm_eq_abs, min_eq_right ht'.2.le,
        max_eq_right ht'.1.le, abs_of_pos ht'.1] at h1
      nlinarith [norm_nonneg (z₀ : ℂ)]
    · obtain rfl : i = j := hW.eq_disc r hre i hi
      exact mem_range_self _
  · have hg : Continuous fun s : ℝ => d.seamPoint c σ ((s, u), d.seamHeight c σ (s, u)) :=
      (d.continuous_seamPoint c σ).comp ((by fun_prop : Continuous fun s : ℝ => (s, u)).prodMk
        ((d.continuous_seamHeight c σ).comp (by fun_prop)))
    have hg1 : d.seamPoint c σ ((1, u), d.seamHeight c σ (1, u)) = r := by
      rw [seamHeight_end, seamPoint_end]
    obtain ⟨s, hs, hs'⟩ := ((((hg.tendsto 1).eventually (eventually_mem_set.2
      (e.open_source.mem_nhds (hg1.symm ▸ hre')))).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
    refine ⟨_, hs, ?_⟩
    rw [seamPoint_seamHeight]
    obtain ⟨b1, b2⟩ := endCoord_mul_mem σ hs'.1 hs'.2
    have hsI : ε * s ∈ Icc (-1 : ℝ) 1 := ⟨b1.le, b2.le⟩
    have huI := Ioo_subset_Icc_self hu
    refine ⟨⟨(ε * s, u), ⟨hsI, huI⟩, rfl⟩, ?_, ?_⟩
    · refine ⟨bandBase (ε * s) u, ?_, (groundPoint_bandPoint (d := d) (c := c) (ε * s, u)).symm⟩
      constructor <;> constructor <;> simp only [bandBase] <;> nlinarith [hu.1, hu.2, b1, b2]
    · rw [coord_eq (bandBase_mem_square hsI huI) (groundPoint_bandPoint _), bandPoint_height]
      simp only [bandBase]
      rw [show (1 - u) * (ε * s) - -(u * (ε * s)) = ε * s by ring,
        show -(u * (ε * s)) - (1 - u) * (ε * s) = -(ε * s) by ring]
      have h1 := d.hi_pos c _ ⟨b1, b2⟩
      have h2 := d.lo_neg c (-(ε * s)) ⟨by linarith, by linarith⟩
      exact ⟨abs_lt.2 ⟨b1, b2⟩, by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩

end SkeinStructure.StateSurface.Drawing
