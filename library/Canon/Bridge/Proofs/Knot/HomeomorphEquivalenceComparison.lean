/-
The two equivalences of oriented knots of the 3-sphere agree.
-/
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Knot.Quandle.Proofs.SphereOrientation
import Canon.Lemmas.Knot.OrientedEquivalenceLink
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Topology.SphereDegree
import Canon.Lemmas.Topology.SphereIsotopyOrientation

/-!
# Orientation of the 3-sphere: differential and degree forms

A homeomorphism of the 3-sphere preserves the orientation in the manifold sense exactly when it
has local degree one everywhere, as either is being isotopic to the identity.  So the two
equivalences of oriented knots agree.

## Main results

* `Knot.homeomorphPreserves_iff_preservesSphereOrientation`
* `Knot.homeomorphEquivalent_iff_orientedLinkEquivalent`
-/

noncomputable section

open Metric Set
open scoped Manifold unitInterval

namespace Knot

open Manifold (sphereOrientation)

/-- The end of an isotopy of the sphere starting at the identity has local degree one. -/
theorem preservesSphereOrientation_of_isotopicB_refl
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).IsotopicB g) :
    PreservesSphereOrientation g := by
  obtain ⟨h, hc, h0, h1⟩ := Canon.exists_family_of_isotopicB hg
  exact Sphere.isOrientationPreserving_of_isotopy isOpen_univ (h := fun p => h p.2 p.1)
    (hc.comp continuous_swap) (fun t => (h t).injective) (fun x => by simp [h0])
    fun x => by simp [h1]

/-- A homeomorphism of the 3-sphere preserves its orientation exactly when it has local degree
one everywhere. -/
theorem homeomorphPreserves_iff_preservesSphereOrientation
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    (sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) g ↔
      PreservesSphereOrientation g := by
  refine ⟨fun hg => preservesSphereOrientation_of_isotopicB_refl
    (isotopicB_refl_of_homeomorphPreserves hg), fun hg => ?_⟩
  rcases Canon.areIsotopic_refl_or_trans_sphereFlip g with h | h
  · exact homeomorphPreserves_of_isotopicB_refl h.isotopicB
  · exfalso
    -- otherwise the flip, which is linear of determinant `-1`, would preserve
    have h2 := preservesSphereOrientation_of_isotopicB_refl h.isotopicB
    have hsymm : PreservesSphereOrientation g.symm :=
      Sphere.IsOrientationPreserving.symm (f := (Homeomorph.Set.univ _).trans
        (g.trans (Homeomorph.Set.univ _).symm)) isOpen_univ isOpen_univ hg
    have hf : PreservesSphereOrientation Canon.sphereFlip := by
      have h3 : PreservesSphereOrientation (g.symm.trans (g.trans Canon.sphereFlip)) :=
        Sphere.IsOrientationPreserving.comp isOpen_univ h2 hsymm
      have e : g.symm.trans (g.trans Canon.sphereFlip) = Canon.sphereFlip :=
        Homeomorph.ext fun x => congrArg (fun y => Canon.sphereFlip y) (g.apply_symm_apply x)
      rwa [e] at h3
    have hne : (interior (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).Nonempty :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
    have hd := Sphere.det_eq_one_of_isOrientationPreserving (SphereDegree.coordReflection 2) hne
      (fun p => ?_) hf
    · rw [SphereDegree.det_coordReflection] at hd
      norm_num at hd
    · refine PiLp.ext fun i => ?_
      rw [SphereDegree.coordReflection_apply]
      fin_cases i <;> simp [Canon.sphereFlip, Canon.SphereThree.mk']

/-- The two equivalences of oriented knots agree. -/
theorem homeomorphEquivalent_iff_orientedLinkEquivalent
    {k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ t, K 0 t = k (Circle.exp t)) (hK' : ∀ t, K' 0 t = k' (Circle.exp t)) :
    HomeomorphEquivalent k k' ↔ OrientedLinkEquivalent K K' := by
  rw [orientedLinkEquivalent_comp_exp_iff hK hK']
  exact exists_congr fun g => and_congr_left fun _ =>
    homeomorphPreserves_iff_preservesSphereOrientation

end Knot
