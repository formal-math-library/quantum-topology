/-
Existence, uniqueness and reversal invariance of `ζ` of links in the sphere.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Lescop.HasZeta
import Canon.Bridge.Proofs.Lescop.Invariance
import Canon.Bridge.Proofs.Lescop.Reorient
import Canon.Bridge.Proofs.Lescop.Zeta
import Canon.Lemmas.Knot.Sphere

/-!
# `ζ` of links in the sphere

Read on a link of space isotopic to a link of the sphere, `ζ` is that of the Alexander–Conway
function; so it exists, is unique and does not see the directions of the components.

## Main results

* `Lescop.existsUnique_isZeta`, `Lescop.IsZeta.reorient`,
  `Lescop.isZeta_sublink_of_hasZeta`.
-/

noncomputable section

open scoped Manifold
open Metric

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **Every link with a component has exactly one `ζ`.** -/
theorem existsUnique_isZeta {n : ℕ} (L : Knot.Link (𝓡 3) S3 n) (hn : 0 < n) :
    ∃! z, IsZeta L z := by
  obtain ⟨L₀, h⟩ := L.exists_isotopic_toSphere
  obtain ⟨z, hz, huniq⟩ := Canon.Link.existsUnique_hasZeta L₀.toPeriodOne hn.ne'
  exact ⟨z, (isZeta_iff hn L L₀ h z).2 hz, fun y hy => huniq y ((isZeta_iff hn L L₀ h y).1 hy)⟩

/-- **Reversing components keeps `ζ`.** -/
theorem IsZeta.reorient {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (ε : Fin n → Bool) {z : ℚ}
    (hz : IsZeta L z) : IsZeta (L.reorient ε) z := by
  have hn : 0 < n := by
    obtain ⟨-, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hz <;> omega
  obtain ⟨L₀, h⟩ := L.exists_isotopic_toSphere
  refine (isZeta_iff hn (L.reorient ε) (L₀.reorient ε) (h.reorient ε) z).2 ?_
  rw [Knot.Link.toPeriodOne_reorient]
  exact ((isZeta_iff hn L L₀ h z).1 hz).reverseComponents ε

/-- `ζ` of a sublink from the Alexander–Conway function of that sublink in space. -/
theorem isZeta_sublink_of_hasZeta {n : ℕ} {L : Knot.Link (𝓡 3) S3 n}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L₀.toSphere)
    {J : Finset (Fin n)} (hJ : J.Nonempty) {z : ℚ}
    (hz : (L₀.toPeriodOne.sublink J).HasZeta z) :
    IsZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding) z :=
  (isZeta_iff hJ.card_pos _ (L₀.sublink (J.orderEmbOfFin rfl).toEmbedding)
    (h.sublink (J.orderEmbOfFin rfl).toEmbedding) z).2 hz

end Lescop
