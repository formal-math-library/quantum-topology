/-
Pictures of tangle diagrams in a based disc.
-/
import Canon.Lemmas.Topology.Isotopy
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card

/-!
# Pictures of tangle diagrams

A tangle diagram in a based disc consists of strands that run off each other except for finitely
many crossings.  At each crossing one of the two strands passes over the other one.  Tangle diagrams
are considered up to planar isotopy.

## Main definitions

* `BarNatan.TanglePicture k`: the tangle diagrams with `k` ends in the closed unit disc.
* `BarNatan.TanglePicture.Isotopic`: planar isotopy.
-/

open Set Metric Topology
open TopManifold (HasFlatChartAt)

namespace BarNatan

/-- An unoriented tangle diagram in the closed unit disc with the base point `1`, with `k` ends on
the unit circle.  The strands are given by the set `curve` of their points.  In suitable coordinates
they are a line near every point of the open disc that is not a crossing, the two axes of the plane
near a crossing, and a half-line perpendicular to the boundary of a half-plane near an end.  At a
crossing the strand that passes over consists of points of the set `overpasses`.

See more: bar-natan-tangles-cobordisms p.22
Convention: strands and isotopies are topological; only the points of `overpasses` near the crossings matter. -/
structure TanglePicture (k : ℕ) where
  /-- The points of the strands. -/
  curve : Set ℂ
  /-- The points where two strands cross. -/
  crossings : Set ℂ
  /-- Near the crossings, the points of the strands that pass over. -/
  overpasses : Set ℂ
  isClosed_curve : IsClosed curve
  curve_subset : curve ⊆ closedBall 0 1
  encard_ends : (curve ∩ sphere 0 1).encard = k
  one_notMem_curve : 1 ∉ curve
  finite_crossings : crossings.Finite
  crossings_subset : crossings ⊆ ball 0 1
  hasFlatChartAt : ∀ p ∈ curve ∩ ball 0 1, p ∉ crossings → HasFlatChartAt 2 1 curve p
  exists_axes : ∀ p ∈ crossings, ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
    ∀ z ∈ e.source, (z ∈ curve ↔ (e z).im = 0 ∨ (e z).re = 0) ∧ (z ∈ overpasses ↔ (e z).im = 0)
  exists_halfAxis : ∀ p ∈ curve ∩ sphere 0 1, ∃ e : OpenPartialHomeomorph ℂ ℂ,
    p ∈ e.source ∧ e p = 0 ∧ ∀ z ∈ e.source,
      (z ∈ closedBall 0 1 ↔ 0 ≤ (e z).im) ∧ (z ∈ curve ↔ 0 ≤ (e z).im ∧ (e z).re = 0)

namespace TanglePicture

/-- The homeomorphism `h` is the end of a planar isotopy of tangle diagrams in the based disc: the
end of an isotopy of the plane that carries the disc, its base point, the strands and the crossings
of one diagram onto those of the other, and near the crossings the strands that pass over to such
strands. -/
def IsIsotopic {k : ℕ} (D D' : TanglePicture k) (h : ℂ ≃ₜ ℂ) : Prop :=
  (Homeomorph.refl ℂ).IsotopicB h ∧ h '' closedBall 0 1 = closedBall 0 1 ∧ h 1 = 1 ∧
    h '' D.curve = D'.curve ∧ h '' D.crossings = D'.crossings ∧
    ∀ p ∈ D.crossings, ∀ᶠ z in 𝓝 p, h z ∈ D'.overpasses ↔ z ∈ D.overpasses

/-- Planar isotopy of tangle diagrams in the based disc. -/
def Isotopic {k : ℕ} (D D' : TanglePicture k) : Prop := ∃ h, D.IsIsotopic D' h

variable {k : ℕ} {D D' D'' : TanglePicture k} {f g : ℂ ≃ₜ ℂ}

theorem IsIsotopic.refl (D : TanglePicture k) : D.IsIsotopic D (.refl ℂ) :=
  ⟨.refl _, image_id _, rfl, image_id _, image_id _, fun _ _ => .of_forall fun _ => .rfl⟩

theorem IsIsotopic.symm (h : D.IsIsotopic D' f) : D'.IsIsotopic D f.symm := by
  obtain ⟨hf, hB, h1, hC, hX, hO⟩ := h
  have key : ∀ {S S' : Set ℂ}, f '' S = S' → f.symm '' S' = S := fun h =>
    h ▸ f.toEquiv.symm_image_image _
  refine ⟨?_, key hB, f.symm_apply_eq.2 h1.symm, key hC, key hX, ?_⟩
  · have := hf.trans_homeomorph (Homeomorph.IsotopicB.refl f.symm)
    rw [f.self_trans_symm] at this
    exact this.symm
  · rw [← hX]
    rintro _ ⟨p, hp, rfl⟩
    have hf' := f.symm.continuous.tendsto (f p)
    rw [f.symm_apply_apply] at hf'
    filter_upwards [hf'.eventually (hO p hp)] with z hz
    rwa [f.apply_symm_apply, iff_comm] at hz

theorem IsIsotopic.trans (h : D.IsIsotopic D' f) (h' : D'.IsIsotopic D'' g) :
    D.IsIsotopic D'' (f.trans g) := by
  obtain ⟨hf, hB, h1, hC, hX, hO⟩ := h
  obtain ⟨hg, hB', h1', hC', hX', hO'⟩ := h'
  have key : ∀ S : Set ℂ, f.trans g '' S = g '' (f '' S) := image_comp g f
  refine ⟨hf.trans_homeomorph hg, ?_, ?_, ?_, ?_, fun p hp => ?_⟩
  · rw [key, hB, hB']
  · rw [Homeomorph.trans_apply, h1, h1']
  · rw [key, hC, hC']
  · rw [key, hX, hX']
  · filter_upwards [hO p hp, f.continuous.continuousAt.eventually
      (hO' (f p) (hX ▸ mem_image_of_mem f hp))] with z hz hz'
    exact hz'.trans hz

theorem Isotopic.refl (D : TanglePicture k) : D.Isotopic D := ⟨_, .refl D⟩

theorem Isotopic.symm : D.Isotopic D' → D'.Isotopic D := fun ⟨_, h⟩ => ⟨_, h.symm⟩

theorem Isotopic.trans : D.Isotopic D' → D'.Isotopic D'' → D.Isotopic D'' := fun ⟨_, h⟩ ⟨_, h'⟩ =>
  ⟨_, h.trans h'⟩

end TanglePicture

end BarNatan
