/-
The screens whose feet are in the flat part.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReference

/-!
# The feet in the flat part

The depth of a screen between `-1 / 2` and `19 / 50`, outwards of its layer, keeps the foot high
above the slots and away from the pole.  If besides each end keeps a weight `ρ` or lies opposite
a shared edge, then the foot is inside the quadrilateral, in a compact part of it, so for a large
exponent the profile is flat near its place in the disc with holes.

## Main results

* `FurtherProofs.Orbifold.abs_quad_lt_one`: where a straight point is inside.
* `FurtherProofs.Orbifold.eventually_flat_foot`: feet in the flat part.
-/

open Set Filter Topology RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open Canon.HandlebodyProfile (edge)

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- **Off the outer edges and off the corners a straight point is inside the quadrilateral**: the
weight of the pole is open, and an end without weight lies opposite a shared edge. -/
theorem abs_quad_lt_one (x : RegionIndex g) {q : stdSimplex ℝ (Fin 3)}
    (h₀ : 0 < q (poleIdx (regionAbove x))) (h₁ : q (poleIdx (regionAbove x)) < 1)
    (he : ∀ e, e ≠ poleIdx (regionAbove x) → 0 < q e ∨ (regionAcross x e).isSome) :
    |quadAcross g (referencePoint g x q)| + |quadUp g (referencePoint g x q)| < 1 := by
  have hsum := sum_simplex q
  by_cases h : ∀ l, 0 < q l
  · exact (referencePoint_mem_domain x h).1
  push Not at h
  obtain ⟨l, hl⟩ := h
  have hl₀ : q l = 0 := le_antisymm hl (stdSimplex.zero_le q l)
  have hlp : l ≠ poleIdx (regionAbove x) := fun e => by rw [e] at hl₀; linarith
  have hl₁ := (he l hlp).resolve_left hl.not_gt
  obtain ⟨⟨x', l'⟩, hx⟩ := Option.isSome_iff_exists.1 hl₁
  have hpos : ∀ m, m ≠ l → 0 < q m := fun m hm => by
    rcases eq_or_ne m (poleIdx (regionAbove x)) with rfl | hmp
    · exact h₀
    refine (stdSimplex.zero_le q m).lt_of_ne' fun hm₀ => ?_
    revert hlp hmp hm h₁
    cases regionAbove x <;> fin_cases l <;> fin_cases m <;> simp [poleIdx] at hl₀ hm₀ ⊢ <;>
      linarith
  have hin := regionPoint_mem_of_inner (reference_le g) hx hl₀ hpos
  rw [regionInside_reference, regionPoint_reference, mem_ofPred_eq, add_sub_cancel_right] at hin
  exact hin.1

/-- A straight point with weight at the pole is high over the slots or deep under them. -/
theorem le_abs_im_referencePoint (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3))
    (h : 31 / 100 ≤ q (poleIdx (regionAbove x))) :
    300 * ((g : ℝ) + 3) ≤ |(referencePoint g x q).im| := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hs := sum_simplex q
  have h0 := stdSimplex.zero_le q 0
  have h1 := stdSimplex.zero_le q 1
  have h2 := stdSimplex.zero_le q 2
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;>
    simp [poleIdx, regionAbove, referencePoint, referenceCorner, Fin.sum_univ_three, slitDir,
      quadHeight_eq, le_abs] at h ⊢ <;>
    first | (left; nlinarith) | (right; nlinarith)

/-- High above the slots and deep below them there is nothing to unfold. -/
theorem unfold_eq_of_high (b : Bool) {z : ℂ} (hz : z ∈ referenceQuad g)
    (h : 300 * ((g : ℝ) + 3) ≤ |z.im|) : unfold g b z = z := by
  have hfar : ∀ k : Fin g, 207 / 500 ≤ ‖z - k.val‖ := fun k => by
    have h' := Complex.abs_im_le_norm (z - k.val)
    simp at h' ⊢
    linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  obtain ⟨hu, e⟩ := unfold_spec b hz
  refine (bijOn_holeShrink_holedQuad g).injOn hu ⟨hz, fun k => by linarith [hfar k]⟩ ?_
  rw [e, holeShrink_far hfar]
  exact push_of_far _ fun k => by simp only [slots]; linarith [hfar k]

/-- **The feet are in the flat part** for a large exponent: the depth outwards is between
`-1 / 2` and `19 / 50`, and each end has a weight of at least `ρ` unless the edge opposite it is
shared. -/
theorem eventually_flat_foot (g : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ N in atTop, ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ)
      (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      -(1 / 2) ≤ outward (regionAbove x) * (layerScreen (regionAbove x) p).1 →
      outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50 →
      (∀ e, e ≠ poleIdx (regionAbove x) →
        ρ ≤ stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩ e ∨
          (regionAcross x e).isSome) →
      ∀ᶠ u in 𝓝 (referenceTriangle g N x
        (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)),
        planeProfile g u = edge := by
  set A : RegionIndex g → Set (stdSimplex ℝ (Fin 3)) := fun x =>
    {q | q (poleIdx (regionAbove x)) ∈ Icc (31 / 100) (3 / 4) ∧
      ∀ e, e ≠ poleIdx (regionAbove x) → ρ ≤ q e ∨ (regionAcross x e).isSome}
  have hc : ∀ e : Fin 3, Continuous fun q : stdSimplex ℝ (Fin 3) => q e := fun e =>
    (continuous_apply e).comp continuous_subtype_val
  have hA : ∀ x, IsCompact (A x) := fun x => by
    have e : A x = (fun q : stdSimplex ℝ (Fin 3) => q (poleIdx (regionAbove x))) ⁻¹'
        Icc (31 / 100) (3 / 4) ∩ ⋂ e, {q | e ≠ poleIdx (regionAbove x) →
          ρ ≤ q e ∨ (regionAcross x e).isSome} := by
      ext q
      simp [A]
    rw [e]
    refine ((isClosed_Icc.preimage (hc _)).inter (isClosed_iInter fun e => ?_)).isCompact
    exact isClosed_imp isOpen_const ((isClosed_le continuous_const (hc e)).union isClosed_const)
  have hflat := eventually_planeProfile_eq_edge
    (isCompact_iUnion (f := fun x => referencePoint g x '' A x)
      fun x => (hA x).image (continuous_referencePoint x)) fun z hz => by
        obtain ⟨x, q, ⟨hq, he⟩, rfl⟩ := mem_iUnion.1 hz
        exact ⟨abs_quad_lt_one x (lt_of_lt_of_le (by norm_num) hq.1)
            (hq.2.trans_lt (by norm_num)) fun e h => (he e h).imp_left hρ.trans_le,
          le_abs_im_referencePoint x q hq.1⟩
  filter_upwards [hflat] with N hN x p hp h₁ h₂ he
  set q := stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩
  have e := (collapse_layerScreen (regionAbove x) hp).1
  have hpole : q (poleIdx (regionAbove x)) ∈ Icc (31 / 100 : ℝ) (3 / 4) := by
    rw [e]; constructor <;> linarith
  have h := hN _ (mem_iUnion.2 ⟨x, mem_image_of_mem _ ⟨hpole, he⟩⟩)
  rw [← unfold_eq_of_high (regionUpper x) (referencePoint_mem x q)
    (le_abs_im_referencePoint x q hpole.1)] at h
  exact h

end FurtherProofs.Orbifold

end
