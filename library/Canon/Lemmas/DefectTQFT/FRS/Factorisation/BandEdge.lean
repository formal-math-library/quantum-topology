/-
The band of a layout at a circle to cut along: an edge on the arc and what lies outside.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.InteriorPiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandLayout
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandLine
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.LineSite

/-!
# The arc of a band layout

On the arc of a band layout a further edge is put at the height `-1/2`.  Of the layout only the
segment across the band meets the part of the arc between the ends of this segment or the free
band, and in a disc of an old site this segment runs from one of its ends.

## Main definitions

* `DefectTQFT.FRS.BandLayout.Edge`, `DefectTQFT.FRS.BandLayout.edge`: the edge on the arc.

## Main results

* `DefectTQFT.FRS.BandLayout.cover_old`: what is not on the segment is covered by the rest.
* `DefectTQFT.FRS.BandLayout.tail_seg`: the segment in the disc of a site.
* `DefectTQFT.FRS.BandLayout.velocity_seg`: its velocities at the ends.
-/

open CategoryTheory RibbonGraphB Set Filter Real
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

namespace BandLayout

variable (B : BandLayout hf D)

/-- The arc of the band of a layout, by the height. -/
abbrev arc (a : ℝ) : X.carrier :=
  arcPoint f B.width a

/-- The open part of the sheet outside the band `|a| ≤ 1/4`. -/
abbrev outside : Set X.carrier :=
  (bandSet f B.width (1 / 4))ᶜ

omit [RightRigidCategory C] in
theorem isOpen_outside : IsOpen B.outside :=
  (hf.isCompact_bandSet B.width_pos (by linarith [B.width_mul, B.width_pos])).isClosed.isOpen_compl

omit [RightRigidCategory C] in
theorem notMem_bandSet_of_abs_lt {a s : ℝ} (hs : s < |a|) (ha : |a| ≤ 3) :
    B.arc a ∉ bandSet f B.width s := by
  rintro ⟨q, ⟨-, hq⟩, e⟩
  obtain ⟨e', -⟩ := (hf.bandMap_eq_iff B.width_pos (q' := (crossingAngle a, a))
    (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul ((hq.trans hs.le).trans ha))
    (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul ha)).1 e
  rw [show q.2 = a from e'] at hq
  exact not_le.2 hs hq

omit [RightRigidCategory C] in
theorem mem_outside_of_notMem {x : X.carrier} (h : x ∉ bandSet f B.width (13 / 16)) :
    x ∈ B.outside := fun ⟨q, hq, e⟩ =>
  h ⟨q, ⟨hq.1, hq.2.trans (by norm_num)⟩, e⟩

omit [RightRigidCategory C] in
theorem range_collar_subset : range B.collar.map ⊆ B.outside := fun _ hx =>
  B.mem_outside_of_notMem fun h => disjoint_left.1 B.collar_free hx h

omit [RightRigidCategory C] in
theorem disc_subset (i : B.layout.Site) : (B.layout.disc i).carrier ⊆ B.outside := fun _ hx =>
  B.mem_outside_of_notMem fun h => disjoint_left.1 (B.free i).2.1 hx h

omit [RightRigidCategory C] in
theorem region_subset (i : B.layout.Site) : B.layout.region i ⊆ B.outside := fun _ hx =>
  B.mem_outside_of_notMem fun h => disjoint_left.1 (B.free i).2.2 hx h

omit [RightRigidCategory C] in
theorem kept_subset {σ : B.layout.Seg} (h : σ ≠ B.seg) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    B.layout.curve σ s ∈ B.outside :=
  B.mem_outside_of_notMem (B.curve_notMem h hs)

/-- The parts of the arc which the segment across the band covers, and the free band. -/
def zone : Set X.carrier :=
  bandSet f B.width (13 / 16) ∪ B.arc '' Icc (B.height 0) (B.height 1)

omit [RightRigidCategory C] in
theorem arc_mem_zone {a : ℝ} (h0 : B.height 0 ≤ a) (h1 : a ≤ B.height 1) : B.arc a ∈ B.zone :=
  Or.inr (mem_image_of_mem _ ⟨h0, h1⟩)

omit [RightRigidCategory C] in
/-- The segment takes every height between those of its ends. -/
theorem exists_height_eq {a : ℝ} (h0 : B.height 0 ≤ a) (h1 : a ≤ B.height 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, B.height s = a :=
  intermediate_value_Icc zero_le_one B.height_smooth.continuousOn ⟨h0, h1⟩

omit [RightRigidCategory C] in
theorem point_notMem_zone (i : B.layout.Site) : B.layout.point i ∉ B.zone := by
  rintro (h | ⟨a, ha, e⟩)
  · exact (B.free i).1 h
  · obtain ⟨s, hs, rfl⟩ := B.exists_height_eq ha.1 ha.2
    exact (B.layout.curve_mem B.seg hs).2 ⟨i, e.symm.trans (B.curve_seg s hs).symm⟩

omit [RightRigidCategory C] in
theorem curve_notMem_zone {σ : B.layout.Seg} (h : σ ≠ B.seg) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    B.layout.curve σ s ∉ B.zone := by
  rintro (h' | ⟨a, ha, e⟩)
  · exact B.curve_notMem h hs h'
  · exact B.curve_other σ h s hs ⟨a, ⟨B.height_zero.1.trans_le ha.1,
      ha.2.trans_lt B.height_one.2⟩, e⟩

omit [RightRigidCategory C] in
/-- A point of the set off the segment across the band is covered by the rest. -/
theorem cover_old {x : X.carrier} (hx : x ∈ B.layout.carrier)
    (hn : x ∉ B.arc '' Icc (B.height 0) (B.height 1)) :
    (∃ i, x = B.layout.point i) ∨
      (∃ i j, ∃ ρ ∈ Ioo 0 ((B.layout.piece i).a j),
        x = (B.layout.disc i).rayCurve (B.layout.angle i) j ρ) ∨
      ∃ σ ≠ B.seg, ∃ s ∈ Icc (0 : ℝ) 1, B.layout.curve σ s = x := by
  rcases B.layout.cuts.cover x hx with ⟨i, rfl⟩ | h | ⟨σ, s, hs, rfl⟩
  · exact Or.inl ⟨i, B.layout.centre i⟩
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨σ, fun h => hn ?_, s, hs, rfl⟩)
    subst h
    exact ⟨B.height s, ⟨B.height_mono.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
      B.height_mono.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩, (B.curve_seg s hs).symm⟩

omit [RightRigidCategory C] in
/-- **The segment in the disc of a site**: it runs along a ray from one of its ends, which is on
the same side of the free band. -/
theorem tail_seg (i : B.layout.Site) {a : ℝ} (h0 : B.height 0 ≤ a) (h1 : a ≤ B.height 1)
    (hm : B.arc a ∈ (B.layout.disc i).carrier) :
    ∃ e j, B.layout.ray (B.seg, e) = ⟨i, j⟩ ∧ 13 / 16 < side e * a ∧
      ∃ ρ ∈ Icc ((B.layout.piece i).a j) (B.layout.disc i).radius,
        B.arc a = (B.layout.disc i).rayCurve (B.layout.angle i) j ρ ∧
        ∀ a' ∈ uIcc (B.height (level e)) a, ∃ ρ' ∈ Icc ((B.layout.piece i).a j) ρ,
          B.arc a' = (B.layout.disc i).rayCurve (B.layout.angle i) j ρ' := by
  obtain ⟨s, hs, rfl⟩ := B.exists_height_eq h0 h1
  obtain ⟨e, j, hslot, ρ, hρ, he, hall⟩ :=
    B.layout.cuts.tail i B.seg s hs ((B.curve_seg s hs).symm ▸ hm)
  rw [B.curve_seg s hs] at he
  have hrest : ∀ a' ∈ uIcc (B.height (level e)) (B.height s), ∃ ρ' ∈ Icc ((B.layout.piece i).a j) ρ,
      B.arc a' = (B.layout.disc i).rayCurve (B.layout.angle i) j ρ' := by
    intro a' ha'
    have hl := Layout.level_mem e
    have hsub : uIcc (level e) s ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hl hs
    obtain ⟨s', hs', rfl⟩ : ∃ s' ∈ uIcc (level e) s, B.height s' = a' :=
      intermediate_value_uIcc (B.height_smooth.continuousOn.mono hsub) ha'
    obtain ⟨ρ', hρ', he'⟩ := hall s' hs'
    exact ⟨ρ', hρ', (B.curve_seg s' (hsub hs')).symm.trans he'⟩
  refine ⟨e, j, hslot, not_le.1 fun hle => ?_, ρ, hρ, he, hrest⟩
  -- otherwise the ray would meet the free band
  obtain ⟨a', ha', hB⟩ : ∃ a' ∈ uIcc (B.height (level e)) (B.height s), |a'| ≤ 13 / 16 := by
    rcases le_or_gt |B.height s| (13 / 16) with h | h
    · exact ⟨_, right_mem_uIcc, h⟩
    · refine ⟨0, ?_, by norm_num⟩
      have hl := B.height_zero.2
      have hr := B.height_one.1
      rcases lt_abs.1 h with h' | h' <;> cases e <;> simp [level, side] at hle ⊢ <;>
        rw [mem_uIcc]
      all_goals first
        | linarith
        | (left; constructor <;> linarith)
        | (right; constructor <;> linarith)
  obtain ⟨ρ', hρ', e'⟩ := hrest a' ha'
  refine disjoint_left.1 (B.free i).2.1 (?_ : B.arc a' ∈ _)
    (bandMap_mem_bandSet f B.width (q := (crossingAngle a', a')) hB)
  rw [e']
  exact ((B.layout.star i).rayCurve_mem
    ⟨((B.layout.piece i).a_mem j).1.le.trans hρ'.1, hρ'.2.trans hρ.2⟩).2

omit [RightRigidCategory C] in
/-- The velocity of the segment at an end is that of the arc up to a positive factor. -/
theorem velocity_seg (e : Bool) : ∃ t > (0 : ℝ),
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (B.layout.curve B.seg) (Icc 0 1) (level e) 1 :
      EuclideanSpace ℝ (Fin 2)) =
    t • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) B.arc (B.height (level e)) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) := by
  have hl := Layout.level_mem e
  refine ⟨derivWithin B.height (Icc 0 1) (level e), B.height_deriv _ hl, ?_⟩
  have hb : |B.height (level e)| ≤ 3 := by
    have h0 := B.height_zero
    have h1 := B.height_one
    cases e <;> simp [level] <;> rw [abs_le] <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have he : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (B.layout.curve B.seg) (Icc 0 1) (level e) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (B.arc ∘ B.height) (Icc 0 1) (level e) :=
    mfderivWithin_congr (fun s hs => B.curve_seg s hs) (B.curve_seg _ hl)
  rw [he]
  refine (Net.mfderivWithin_comp_apply_one (J := univ)
    ((hf.contMDiffAt_arcPoint B.width_pos B.width_mul hb).mdifferentiableAt (by simp)
      ).mdifferentiableWithinAt
    ((B.height_smooth _ hl).differentiableWithinAt (by simp)).hasDerivWithinAt univ_mem
    (uniqueDiffOn_Icc zero_lt_one _ hl)).trans ?_
  rw [mfderivWithin_univ]

/-- An edge on the arc at the height `-1/2`. -/
structure Edge where
  /-- The disc. -/
  disc : Net.Disc X.carrier
  /-- The two rays, the first towards growing height. -/
  angle : Fin 2 → ℝ → ℝ
  /-- The piece. -/
  piece : Piece B.collar B.layout.carrier disc.openPart ∅ disc.centrePt disc angle
  radius_eq : disc.radius = 1 / 8
  centre : disc.centrePt = B.arc (-1 / 2)
  star : Net.IsStar B.layout.carrier disc angle
  carrier_subset : disc.carrier ⊆
    bandMap f B.width '' {q | |q.1 - π| ≤ 1 / 8 ∧ |q.2 - -1 / 2| ≤ 1 / 8}
  rayCurve_eq : ∀ j, ∀ ρ ∈ Icc (0 : ℝ) (1 / 8),
    disc.rayCurve angle j ρ = B.arc (-1 / 2 + (if j = 0 then ρ else -ρ))
  out_eq : ∀ j, piece.out j = false

omit [RightRigidCategory C] in
theorem nonempty_edge : Nonempty B.Edge := by
  have hne : ∀ {a : ℝ}, a ∈ Icc (-5 / 8 : ℝ) (-3 / 8) → crossingAngle a = π := fun h =>
    crossingAngle_of_le (by linarith [h.2])
  obtain ⟨W, θ, hR, hc, hstar, hsub, h0, h1⟩ := hf.exists_lineSite B.width_pos B.width_mul
    (G := B.layout.carrier) (φ₀ := π) (a₀ := -1 / 2) (R := 1 / 8) (by norm_num)
    ⟨by norm_num, le_rfl⟩ fun q hq => by
      obtain ⟨hl, hu⟩ := abs_le.1 hq
      have ha : |q.2| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [B.band q ha.le, hf.bandMap_mem_bandArc_iff B.width_pos B.width_mul
        (ha.le.trans (by norm_num)), hne ⟨by linarith, by linarith⟩]
      exact ⟨fun h => (h.resolve_left ha.ne).2, fun h => Or.inr ⟨ha.le, h⟩⟩
  have hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier := by
    rintro _ hx
    obtain ⟨q, hq, rfl⟩ := hsub hx
    obtain ⟨hl, hu⟩ := abs_le.1 (show |q.2 - -1 / 2| ≤ 1 / 8 from hq.2)
    exact hf.bandMap_mem_interior B.width_pos (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul
      (abs_le.2 ⟨by linarith, by linarith⟩))
  obtain ⟨P, hP⟩ := exists_piece_interior B.collar hstar hint true rfl
  refine ⟨⟨W, θ, P, hR, hc.trans ?_, hstar, hsub, fun j ρ hρ => ?_, fun j => (hP j).trans rfl⟩⟩
  · show bandMap f B.width (π, -1 / 2) = bandMap f B.width (crossingAngle (-1 / 2), -1 / 2)
    rw [hne ⟨by norm_num, by norm_num⟩]
  · fin_cases j
    · refine (h0 ρ hρ).trans ?_
      show _ = bandMap f B.width (crossingAngle (-1 / 2 + ρ), -1 / 2 + ρ)
      rw [hne ⟨by linarith [hρ.1], by linarith [hρ.2]⟩]
    · refine (h1 ρ hρ).trans ?_
      show _ = bandMap f B.width (crossingAngle (-1 / 2 + -ρ), -1 / 2 + -ρ)
      rw [hne ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, sub_eq_add_neg]

/-- The edge put on the arc of a band layout. -/
def edge : B.Edge :=
  B.nonempty_edge.some

end BandLayout

end DefectTQFT.FRS

end
