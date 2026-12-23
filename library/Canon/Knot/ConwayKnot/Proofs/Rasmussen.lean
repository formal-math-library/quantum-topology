/-
Rasmussen's invariant of the Conway knot, of its mirror image and of its reverse.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.RasmussenInvariantSum
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.Lee.ConwayCertificate

/-!
# Rasmussen's invariant of the Conway knot

A knot and its reversed mirror image have opposite invariants, and Lee cycles show that neither
the diagram of the Conway knot nor its mirror has a negative one.

* `Knot.rasmussenInvariant_sphereMirror`: the mirror image has the opposite invariant.
* `Knot.rasmussenInvariant_reverse`: the reversed knot has the same invariant.
* `Knot.IsConwayKnot.rasmussenInvariant_eq_zero`: the invariant is zero on the Conway knot, on
  its mirror image and on its reverse.
-/

open scoped Manifold

namespace Knot

open Diagram

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Rasmussen's number of a diagram of one component does not depend on its direction. -/
theorem rasmussenS_congr_orientation {D : PD} (h1 : D.numComponentsB = 1)
    (o o' : D.Orientation) : KhovanovB.rasmussenS D o = KhovanovB.rasmussenS D o' := by
  have h : KhovanovB.qFiltration D o = KhovanovB.qFiltration D o' := by
    funext n
    unfold KhovanovB.qFiltration
    rw [D.card_filter_sign_eq_of_numComponents_eq_one h1 o o' 1,
      D.card_filter_sign_eq_of_numComponents_eq_one h1 o o' (-1)]
  unfold KhovanovB.rasmussenS KhovanovB.sMax KhovanovB.leeFiltration
  rw [h]

/-- The reversed knot has the same invariant. -/
theorem rasmussenInvariant_reverse : rasmussenInvariant K.reverse = rasmussenInvariant K := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link K
  let o' : D.Orientation :=
    ⟨fun d => !o.out d, fun d => by rw [o.out_edge], fun d => by rw [o.out_opp], o.loopDir⟩
  rw [rasmussenInvariant_eq_of_isDiagramOfSphere hD,
    rasmussenInvariant_eq_of_isDiagramOfSphere (hD.reverse (o' := o') fun _ => rfl)]
  exact rasmussenS_congr_orientation hD.numComponents_eq o' o

/-- The mirror image has the opposite invariant. -/
theorem rasmussenInvariant_sphereMirror :
    rasmussenInvariant K.sphereMirror = -rasmussenInvariant K := by
  obtain ⟨D, o, L, hK, hL⟩ := PD.exists_isDiagramOfSphere_link K
  have hmirror : K.sphereMirror.IsotopicB L.mirror.toSphere := by
    rw [Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
    exact hK.mapDiffeo _
  obtain ⟨J, hJ⟩ := exists_isConnectedSum L L.mirror.reverse
  have h1 : rasmussenInvariant J.toSphere =
      rasmussenInvariant L.toSphere + rasmussenInvariant L.mirror.reverse.toSphere :=
    IsSphereConnectedSum.rasmussenInvariant_eq
      ⟨L, L.mirror.reverse, J, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
        Link.IsotopicB.refl _, hJ⟩
  rw [hJ.concordant_unknot_of_mirror_reverse.toSphere.rasmussenInvariant_eq,
    rasmussenInvariant_toSphere_unknot, Link.toSphere_reverse, rasmussenInvariant_reverse] at h1
  rw [hmirror.concordant.rasmussenInvariant_eq, hK.concordant.rasmussenInvariant_eq]
  linarith

namespace IsConwayKnot

/-- **The invariant of the Conway knot is zero**, and so are those of its mirror image and of
its reverse. -/
theorem rasmussenInvariant_eq_zero
    {C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hC : IsConwayKnot C) :
    rasmussenInvariant C = 0 ∧ rasmussenInvariant C.sphereMirror = 0 ∧
      rasmussenInvariant C.reverse = 0 := by
  obtain ⟨o, L, hK, hL⟩ := hC
  have hlow : 0 ≤ rasmussenInvariant C := by
    rw [rasmussenInvariant_eq_of_isDiagramOfSphere (D := conwayKnotDiagram) (o := o) ⟨L, hK, hL⟩]
    exact zero_le_rasmussenS_conwayKnotDiagram o
  have hhigh : 0 ≤ rasmussenInvariant C.sphereMirror := by
    rw [rasmussenInvariant_eq_of_isDiagramOfSphere (D := conwayKnotDiagram.mirror)
      (K := C.sphereMirror) (o := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩)
      ⟨L.mirror, by rw [Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
                    exact hK.mapDiffeo _, hL.mirror⟩]
    exact zero_le_rasmussenS_mirror_conwayKnotDiagram _
  rw [rasmussenInvariant_sphereMirror] at hhigh ⊢
  rw [rasmussenInvariant_reverse]
  omega

end IsConwayKnot

end Knot
