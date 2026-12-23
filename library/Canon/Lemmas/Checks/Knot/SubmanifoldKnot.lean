/-
Knots of space as submanifolds.
-/
import Canon.Lemmas.Checks.Knot.AmbientDiffeomorphism
import Canon.Lemmas.GordonLitherland.LineLink
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.FurtherProofs.ConormalTorus.CompactIsotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.LocalUnique

/-!
# Knots of space as submanifolds

An unoriented knot of `ℝ³` is a compact connected submanifold of dimension one, and two of them are
isotopic when a smooth isotopy of `ℝ³` carries one onto the other.  The library parametrises knots
and asks isotopies to have compact support.  We show that the knots and the isotopies are the same.
The image of a knot under any diffeomorphism that reverses the orientation is isotopic to the mirror
image.

## Main results

* `Checks.SubmanifoldKnot.exists_carrier_eq_iff`: the submanifolds.
* `Checks.SubmanifoldKnot.ambientIsotopic_iff_exists_isotopy`: the isotopies.
* `Checks.SubmanifoldKnot.ambientIsotopic_image_mirror`: the mirror images.
-/

open Knot Set
open scoped Manifold ContDiff

namespace Checks.SubmanifoldKnot

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **An unoriented knot is a compact connected submanifold of dimension one**: a subset of space is
the image of a parametrised knot exactly when it is compact and connected and near each of its
points the line `y₁ = y₂ = 0` in some chart. -/
theorem exists_carrier_eq_iff {K : Set E3} :
    (∃ L : Link (𝓡 3) E3 1, L.carrier = K) ↔ IsCompact K ∧ IsConnected K ∧
      ∀ p ∈ K, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, p ∈ φ.source ∧
        ∀ q ∈ φ.source, q ∈ K ↔ φ q 1 = 0 ∧ φ q 2 = 0 := by
  constructor
  · rintro ⟨L, rfl⟩
    have hc : L.carrier = range (L 0) := ciSup_unique
    refine ⟨L.isCompact_carrier, hc ▸ isConnected_range (L.contMDiff 0).continuous, fun p hp => ?_⟩
    obtain ⟨t, rfl⟩ := hc ▸ hp
    exact FurtherProofs.InstantonKnot.Model.exists_chart_link L 0 t
  · rintro ⟨hK, hc, h⟩
    let R : E3 ≃L[ℝ] E3 := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finRotate 3).symm).toContinuousLinearEquiv
    obtain ⟨m, L, hL⟩ := GordonLitherland.exists_link_of_lineCharts hK fun p hp => by
      obtain ⟨φ, hφ, hpφ, hiff⟩ := h p hp
      refine ⟨_, Manifold.trans_continuousLinearEquiv_mem_maximalAtlas hφ R, by simpa using hpφ,
        fun q hq => (hiff q (by simpa using hq)).trans Iff.rfl⟩
    have hconn : ConnectedSpace L.carrier := isConnected_iff_connectedSpace.1 (hL ▸ hc)
    obtain rfl : m = 1 := by
      rw [← L.card_connectedComponents_carrier]
      exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk
        ⟨_, (hL ▸ hc.nonempty).some_mem⟩⟩⟩
    exact ⟨L, hL⟩

variable {L L' : Link (𝓡 3) E3 1}

/-- An orientation-preserving diffeomorphism of space carries a knot onto an isotopic one. -/
theorem ambientIsotopic_image_of_det_pos (Φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
    (hΦ : ∀ x, 0 < (fderiv ℝ Φ x).det) :
    Skein.AmbientIsotopic (𝓡 3) L.carrier (Φ '' L.carrier) :=
  L.carrier_mapDiffeo Φ ▸ FurtherProofs.ConormalTorus.ambientIsotopic_carrier_of_isotopicB
    (Link.isotopic_mapDiffeo_of_det_pos L Φ hΦ).symm

/-- **Isotopies need no compact support**: two knots are ambient isotopic exactly when a smooth
isotopy of space carries the one onto the other. -/
theorem ambientIsotopic_iff_exists_isotopy :
    Skein.AmbientIsotopic (𝓡 3) L.carrier L'.carrier ↔
      ∃ ψ : ℝ → E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × E3 => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl (𝓡 3) E3 ∞ ∧ ψ 1 '' L.carrier = L'.carrier := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, h0, -, h1⟩ := h.exists_diffeomorph_family
    exact ⟨ψ, hψ, h0, h1⟩
  · rintro ⟨ψ, hψ, h0, h1⟩
    rw [← h1]
    have hs : ContDiff ℝ ∞ (Function.uncurry fun t x => ψ t x) := by
      rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hψ
    have hcont : Continuous fun t => (fderiv ℝ (ψ t) 0).det :=
      ContinuousLinearMap.continuous_det.comp
        (hs.fderiv (n := 0) contDiff_const (by simp)).continuous
    refine ambientIsotopic_image_of_det_pos _
      ((AmbientDiffeomorphism.det_fderiv_pos_or_neg (ψ 1)).resolve_right fun hneg => ?_)
    have hpos : 0 < (fderiv ℝ (ψ 0) 0).det := by
      rw [h0, show ⇑(Diffeomorph.refl (𝓡 3) E3 ∞) = id from rfl, fderiv_id]
      exact one_pos.trans_eq LinearMap.det_id.symm
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨1, (hneg 0).le⟩ ⟨0, hpos.le⟩
    rcases AmbientDiffeomorphism.det_fderiv_pos_or_neg (ψ t) with h | h
    exacts [(h 0).ne' ht, (h 0).ne ht]

/-- **Mirror images do not depend on the mirror**: a diffeomorphism of space that reverses the
orientation carries a knot onto one that is isotopic to the mirror image. -/
theorem ambientIsotopic_image_mirror (Φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {x₀ : E3}
    (hΦ : (fderiv ℝ Φ x₀).det < 0) :
    Skein.AmbientIsotopic (𝓡 3) (Φ '' L.carrier) L.mirror.carrier :=
  L.carrier_mapDiffeo Φ ▸ FurtherProofs.ConormalTorus.ambientIsotopic_carrier_of_isotopicB
    (AmbientDiffeomorphism.mapDiffeo_isotopicB_mirror L Φ hΦ)

end Checks.SubmanifoldKnot
