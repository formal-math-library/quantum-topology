/-
Moving a cylinder across the seam of a gluing is a slide.
-/
import Canon.Lemmas.Bordism.Unoriented.MappingCylinderSlide
import Canon.Lemmas.Bordism.Unoriented.CylinderSqueeze
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Bordism.Unoriented.Glue

/-!
# Moving a cylinder across a seam

Let `X` be a gluing of the bordisms `S` and `S'` along `N`.  A cylinder over `N` may be put into
`X` on either side of the seam: squeeze `S` along its outgoing collar and fill the room, or
squeeze `S'` along its incoming collar and fill the room.  A diffeomorphism of `X` which carries
the second picture to the first moves every line of the two-sided collar of the seam within
itself and fixes the rest of `X`: it is a slide, so its mapping cylinder is equivalent to the
cylinder (`Unoriented.BordismB.TwoBordism.Class.mk_mappingCylinder_of_slide`).  This is the
triangle identity of the bordism bicategory.

## Main results

* `Unoriented.BordismB.TwoBordism.Class.mk_mappingCylinder_seamSlide`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open _root_.BordismB (cylinderChartDown cylinderChartUp IsCylinderReparam)

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedManifold m}

section Bicollar

variable {S : BordismB M N} {S' : BordismB N P} {X : BordismB M P}
  {j₁ : S.carrier → X.carrier} {j₂ : S'.carrier → X.carrier}

/-- On the side `s ≤ 0` the two-sided collar of a seam is the outgoing collar of the first
piece. -/
private theorem bicollar_nonpos {s : ℝ} (hs : s ≤ 0) (y : N.carrier) :
    bicollar S S' j₁ j₂ (s, y) = j₁ (S.outCollar (halfLineMk (-s), y)) :=
  if_pos hs

/-- On the side `0 < s` the two-sided collar of a seam is the incoming collar of the second
piece. -/
private theorem bicollar_pos {s : ℝ} (hs : 0 < s) (y : N.carrier) :
    bicollar S S' j₁ j₂ (s, y) = j₂ (S'.inCollar (halfLineMk s, y)) :=
  if_neg (not_le.2 hs)

/-- The two-sided collar of the seam of a gluing is injective. -/
private theorem injective_bicollar_of_isGluing (hX : IsGluing S S' X j₁ j₂) :
    Injective (bicollar S S' j₁ j₂) := by
  have key : ∀ {s s' : ℝ} {y y' : N.carrier}, s ≤ 0 → 0 < s' →
      j₁ (S.outCollar (halfLineMk (-s), y)) ≠ j₂ (S'.inCollar (halfLineMk s', y')) := by
    intro s s' y y' _ hs' heq
    obtain ⟨y₀, -, h₂⟩ := (hX.eq_iff _ _).1 heq
    have h3 := congrArg (fun p => halfLineCoord p.1) (S'.injective_inCollar h₂)
    simp only [halfLineCoord_mk] at h3
    rw [max_eq_left hs'.le, max_self] at h3
    exact hs'.ne' h3
  rintro ⟨s, y⟩ ⟨s', y'⟩ heq
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt s' 0 with hs' | hs'
  · rw [bicollar_nonpos hs, bicollar_nonpos hs'] at heq
    have h1 := S.injective_outCollar (hX.injective_left heq)
    have h2 := congrArg (fun p => halfLineCoord p.1) h1
    simp only [halfLineCoord_mk] at h2
    rw [max_eq_left (neg_nonneg.2 hs), max_eq_left (neg_nonneg.2 hs')] at h2
    rw [neg_inj.1 h2, (Prod.mk.inj h1).2]
  · rw [bicollar_nonpos hs, bicollar_pos hs'] at heq
    exact (key hs hs' heq).elim
  · rw [bicollar_pos hs, bicollar_nonpos hs'] at heq
    exact (key hs' hs heq.symm).elim
  · rw [bicollar_pos hs, bicollar_pos hs'] at heq
    have h1 := S'.injective_inCollar (hX.injective_right heq)
    have h2 := congrArg (fun p => halfLineCoord p.1) h1
    simp only [halfLineCoord_mk] at h2
    rw [max_eq_left hs.le, max_eq_left hs'.le] at h2
    rw [h2, (Prod.mk.inj h1).2]

/-- The two-sided collar of the seam of a gluing is a local diffeomorphism at every point: it
is the two-sided collar of the glued bordism followed by the comparison map. -/
private theorem isLocalDiffeomorph_bicollar_of_isGluing (hX : IsGluing S S' X j₁ j₂) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar S S' j₁ j₂) := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := (isGluing_glue S S').exists_comparison hX
  have hψ := (isGluing_glue S S').isLocalDiffeomorph_comparison hX hψ₁ hψ₂
  have e : bicollar S S' j₁ j₂ = ψ ∘ bicollar S S' (glueInl S S') (glueInr S S') :=
    funext fun p => (IsGluing.comparison_bicollar (X := glue S S') (j₁ := glueInl S S')
      (j₂ := glueInr S S') hψ₁ hψ₂ p).symm
  intro p
  rw [e]
  exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
    (isLocalDiffeomorphAt_bicollar_glue S S' p) (g := ψ) (hψ _)

end Bicollar

/-- A collar cut down to the height `δ`, at the point with half-line coordinate `t ≥ 0`. -/
private theorem shrunkCollar_halfLineMk {W Y : Type*} (c : EuclideanHalfSpace 1 × Y → W) (δ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    shrunkCollar c δ (halfLineMk t, y) = c (halfLineMk (SmoothReparam.shrink δ t), y) := by
  change c (halfLineMk (SmoothReparam.shrink δ (halfLineCoord (halfLineMk t))), y) = _
  rw [halfLineCoord_mk_of_nonneg ht]

/-- A collar point whose height is not a value of the shrinking function on `[0, ∞)` lies
outside the collar cut down to the height `δ`. -/
private theorem notMem_range_shrunkCollar {W Y : Type*} {c : EuclideanHalfSpace 1 × Y → W}
    (hc : Injective c) {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s)
    (hex : ¬ ∃ t, 0 ≤ t ∧ SmoothReparam.shrink δ t = s) (y : Y) :
    c (halfLineMk s, y) ∉ range (shrunkCollar c δ) := by
  rintro ⟨q, hq⟩
  have h1 := congrArg (fun p => halfLineCoord p.1) (hc hq)
  change halfLineCoord (halfLineMk (SmoothReparam.shrink δ (halfLineCoord q.1))) =
    halfLineCoord (halfLineMk s) at h1
  rw [halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg hδ (halfLineCoord_nonneg q.1)),
    halfLineCoord_mk_of_nonneg hs] at h1
  exact hex ⟨halfLineCoord q.1, halfLineCoord_nonneg q.1, h1⟩

namespace TwoBordism

/-- **Moving a cylinder across a seam is a slide.**  Let `X` be a gluing of `S` and `S'` by
`j₁` and `j₂`, and let `φ` be a diffeomorphism of `X` which agrees with the collars of the ends
near the boundary, squeezes the copy of `S` along its outgoing collar, moves the cylinder which
fills the room of the squeeze of `S'` along its incoming collar into the room of the squeeze of
`S`, and undoes the squeeze of `S'`.  Then the class of the mapping cylinder of `φ` is the class
of the cylinder over `X`. -/
theorem Class.mk_mappingCylinder_seamSlide {S : BordismB M N} {S' : BordismB N P}
    {X : BordismB M P} {j₁ : S.carrier → X.carrier} {j₂ : S'.carrier → X.carrier}
    (hX : IsGluing S S' X j₁ j₂) {δ : ℝ} (hδ : 0 < δ) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (hmono : StrictMono Φ) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) {β : ℝ → ℝ}
    (hβ : IsCylinderReparam β)
    (φ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier)
    (h₁ : ∀ w, φ (j₁ w) = j₁ (collarTwist (shrunkCollar S.outCollar δ) Φ w))
    (h₂ : ∀ c : Icc (0 : ℝ) 1 × N.carrier,
      φ (j₂ (shrunkCollar S'.inCollar δ (cylinderChartUp β N.carrier c))) =
        j₁ (shrunkCollar S.outCollar δ (cylinderChartDown β N.carrier c)))
    (h₃ : ∀ w, φ (j₂ (collarTwist (shrunkCollar S'.inCollar δ) Φ w)) = j₂ w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (X.inCollar p) = X.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      φ (X.outCollar p) = X.outCollar p) :
    Class.mk (TwoBordism.mappingCylinder φ hin hout) = Class.id X := by
  have hS : Injective (shrunkCollar S.outCollar δ) :=
    injective_shrunkCollar S.injective_outCollar hδ
  have hS' : Injective (shrunkCollar S'.inCollar δ) :=
    injective_shrunkCollar S'.injective_inCollar hδ
  have hσmono : StrictMono (SmoothReparam.shrink δ) := SmoothReparam.strictMono_shrink hδ
  have hσ0 : SmoothReparam.shrink δ 0 = 0 := SmoothReparam.shrink_zero hδ
  have hσlt : ∀ t, SmoothReparam.shrink δ t < δ := SmoothReparam.shrink_lt hδ
  have hΦzero : Φ 0 = 1 := by rw [hΦ0 0 zero_le_one, zero_add]
  -- the diffeomorphism moves every line of the two-sided collar within itself
  have key : ∀ r : ℝ, ∃ r' : ℝ,
      (∀ y, φ (bicollar S S' j₁ j₂ (r, y)) = bicollar S S' j₁ j₂ (r', y)) ∧
        (r ≤ -δ ∨ δ ≤ r → r' = r) := by
    intro r
    rcases le_or_gt r 0 with hr | hr
    · -- a point of the first piece: it is squeezed
      by_cases hex : ∃ t, 0 ≤ t ∧ SmoothReparam.shrink δ t = -r
      · obtain ⟨t, ht, hts⟩ := hex
        have hΦt : 1 ≤ Φ t := hΦzero ▸ hmono.monotone ht
        have hσΦ : 0 ≤ SmoothReparam.shrink δ (Φ t) :=
          SmoothReparam.shrink_nonneg hδ (zero_le_one.trans hΦt)
        refine ⟨-SmoothReparam.shrink δ (Φ t), fun y => ?_, ?_⟩
        · rw [bicollar_nonpos hr, bicollar_nonpos (neg_nonpos.2 hσΦ), neg_neg, ← hts,
            ← shrunkCollar_halfLineMk S.outCollar δ ht, h₁, collarTwist_apply hS,
            ← shrunkCollar_halfLineMk S.outCollar δ (zero_le_one.trans hΦt)]
          change j₁ (shrunkCollar S.outCollar δ
            (halfLineMk (Φ (halfLineCoord (halfLineMk t))), y)) = _
          rw [halfLineCoord_mk_of_nonneg ht]
        · rintro (h | h)
          · linarith [hσlt t]
          · linarith
      · refine ⟨r, fun y => ?_, fun _ => rfl⟩
        rw [bicollar_nonpos hr, h₁, collarTwist_of_notMem_range
          (notMem_range_shrunkCollar S.injective_outCollar hδ (neg_nonneg.2 hr) hex y)]
    · -- a point of the second piece: in the filled room, or a squeezed point
      by_cases hex : ∃ t, 0 ≤ t ∧ SmoothReparam.shrink δ t = r
      · obtain ⟨t, ht, hts⟩ := hex
        rcases le_or_gt t 1 with ht1 | ht1
        · obtain ⟨u, hu, hβu⟩ := hβ.exists_eq ⟨ht, ht1⟩
          have hσ1 : 0 ≤ SmoothReparam.shrink δ (1 - t) :=
            SmoothReparam.shrink_nonneg hδ (sub_nonneg.2 ht1)
          refine ⟨-SmoothReparam.shrink δ (1 - t), fun y => ?_, ?_⟩
          · have e := h₂ (⟨u, hu⟩, y)
            have eup : cylinderChartUp β N.carrier ((⟨u, hu⟩ : Icc (0 : ℝ) 1), y) =
                (halfLineMk t, y) := by
              change (halfLineMk (β u), y) = _
              rw [hβu]
            have edown : cylinderChartDown β N.carrier ((⟨u, hu⟩ : Icc (0 : ℝ) 1), y) =
                (halfLineMk (1 - t), y) := by
              change (halfLineMk (1 - β u), y) = _
              rw [hβu]
            rw [eup, edown, shrunkCollar_halfLineMk S'.inCollar δ ht,
              shrunkCollar_halfLineMk S.outCollar δ (sub_nonneg.2 ht1), hts] at e
            rw [bicollar_pos hr, bicollar_nonpos (neg_nonpos.2 hσ1), neg_neg, e]
          · rintro (h | h)
            · linarith
            · linarith [hσlt t]
        · have ht' : 0 < Φ.symm t := by
            by_contra hcon
            have h4 : Φ (Φ.symm t) ≤ Φ 0 := hmono.monotone (not_lt.1 hcon)
            rw [Φ.apply_symm_apply, hΦzero] at h4
            linarith
          have hσ' : 0 < SmoothReparam.shrink δ (Φ.symm t) := hσ0 ▸ hσmono ht'
          refine ⟨SmoothReparam.shrink δ (Φ.symm t), fun y => ?_, ?_⟩
          · have e := h₃ (shrunkCollar S'.inCollar δ (halfLineMk (Φ.symm t), y))
            rw [collarTwist_apply hS'] at e
            change φ (j₂ (shrunkCollar S'.inCollar δ
              (halfLineMk (Φ (halfLineCoord (halfLineMk (Φ.symm t)))), y))) = _ at e
            rw [halfLineCoord_mk_of_nonneg ht'.le, Φ.apply_symm_apply,
              shrunkCollar_halfLineMk S'.inCollar δ ht,
              shrunkCollar_halfLineMk S'.inCollar δ ht'.le, hts] at e
            rw [bicollar_pos hr, bicollar_pos hσ', e]
          · rintro (h | h)
            · linarith
            · linarith [hσlt t]
      · refine ⟨r, fun y => ?_, fun _ => rfl⟩
        have e := h₃ (S'.inCollar (halfLineMk r, y))
        rw [collarTwist_of_notMem_range
          (notMem_range_shrunkCollar S'.injective_inCollar hδ hr.le hex y)] at e
        rw [bicollar_pos hr, e]
  choose L hL hL' using key
  -- off the two-sided collar nothing moves
  have hoff : ∀ w, w ∉ range (bicollar S S' j₁ j₂) → φ w = w := by
    intro w hw
    rcases hX.exists_eq w with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [h₁, collarTwist_of_notMem_range]
      rintro ⟨q, rfl⟩
      refine hw ⟨(-halfLineCoord (halfLineMap (SmoothReparam.shrink δ) q.1), q.2), ?_⟩
      rw [bicollar_nonpos (neg_nonpos.2 (halfLineCoord_nonneg _)), neg_neg, halfLineMk_coord]
      rfl
    · have e := h₃ v
      rw [collarTwist_of_notMem_range] at e
      · exact e
      · rintro ⟨q, rfl⟩
        by_cases hq : halfLineCoord (halfLineMap (SmoothReparam.shrink δ) q.1) = 0
        · refine hw ⟨(0, q.2), ?_⟩
          rw [bicollar_nonpos le_rfl, neg_zero]
          refine ((hX.eq_iff _ _).2 ⟨q.2, rfl, ?_⟩)
          change S'.inCollar (halfLineMap (SmoothReparam.shrink δ) q.1, q.2) = _
          rw [← halfLineMk_coord (halfLineMap (SmoothReparam.shrink δ) q.1), hq]
        · refine hw ⟨(halfLineCoord (halfLineMap (SmoothReparam.shrink δ) q.1), q.2), ?_⟩
          rw [bicollar_pos (lt_of_le_of_ne (halfLineCoord_nonneg _) (Ne.symm hq)),
            halfLineMk_coord]
          rfl
  exact Class.mk_mappingCylinder_of_slide (isLocalDiffeomorph_bicollar_of_isGluing hX)
    (injective_bicollar_of_isGluing hX) (L := L) (a := -δ) (b := δ)
    (fun r hr => hL' r (Or.inl hr)) (fun r hr => hL' r (Or.inr hr)) φ hL hoff hin hout

end TwoBordism

end BordismB

end

end Unoriented
