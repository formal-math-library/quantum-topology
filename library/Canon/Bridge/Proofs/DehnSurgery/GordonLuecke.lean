/-
The surgery theorem of Gordon and Luecke for oriented smooth surgery on knots of the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Surgery.OrientedDehnSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Other.Proofs.Knot.GordonLuecke.Proofs
import Canon.Other.Proofs.Lemmas.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingOfGluingMaps
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OrientedSphereHomeomorph

/-!
# Oriented surgery on a knot that gives back the 3-sphere

Among the oriented Dehn surgeries along a zero-framed tube of a non-trivial knot of the 3-sphere,
those homeomorphic to the 3-sphere are exactly those of slope `∞`.

## Main results

* `Manifold3.IsOrientedDehnSurgery.isotopicB_unknot_of_homeomorph_sphere`
* `Manifold3.IsOrientedDehnSurgery.nonempty_homeomorph_sphere_iff`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Manifold3

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q : Fin 1 → ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- If an oriented surgery along a zero-framed tube of a knot with coefficient `p / q`, `q ≠ 0`,
is homeomorphic to the 3-sphere, then the knot is isotopic to the unknot. -/
theorem IsOrientedDehnSurgery.isotopicB_unknot_of_homeomorph_sphere
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hT : T.IsZeroFramed)
    (hq : q 0 ≠ 0) (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    K.IsotopicB Knot.unknot.toSphere := by
  have : T2Space M := h.1
  have hp : p = ![p 0] := funext fun i => by fin_cases i; rfl
  have hq' : q = ![q 0] := funext fun i => by fin_cases i; rfl
  have hR := (IsOrientedDehnSurgery.isSmoothRationalSurgery hT (hp ▸ hq' ▸ h)).isRationalSurgery
  obtain ⟨τ, -, ⟨hτ, -⟩, hcore, hfam, j, g, hfill⟩ := hR
  rw [if_neg hq] at hfill
  refine Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2
    (Canon.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved hτ hcore ?_
      (⟨hfam, _, _, hfill.map_homeomorph e⟩ : Canon.IsDehnSurgery τ _ _)
      (Homeomorph.refl _)).isUnknotInSphere
  obtain ⟨_, _, _, r, s, -, -, -, -, -, -, hdet, -⟩ := h.2
  have hc : IsCoprime (p 0) (q 0) := ⟨s 0, -r 0, by linear_combination hdet 0⟩
  intro hm
  have h0 := Canon.Slope.ofRat_ite_eq_ofCoprime hc
  rw [if_neg hq, hm] at h0
  exact hq ((Canon.Slope.ofCoprime_eq_meridian_iff hc).1 h0.symm)

/-- A surgery of slope `∞` gives back the oriented 3-sphere. -/
theorem IsOrientedDehnSurgery.exists_diffeomorph_sphere_of_eq_zero
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hq : q 0 = 0) :
    ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      oM.Preserves (Manifold.sphereOrientation 3) φ := by
  obtain ⟨_, hTo, _, _, r, s, -, -, -, -, -, -, hdet, -⟩ := id h
  have hd := hdet 0
  rw [hq, zero_mul, sub_zero] at hd
  refine (h.neg_coefficients (p' := fun _ => 1) (q' := fun _ => 0) fun i => ?_).exists_diffeomorph
    (isOrientedDehnSurgery_one_zero _ T hTo)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp [h1, hq]

/-- Among the oriented surgeries along a zero-framed tube of a non-trivial knot of the 3-sphere,
those homeomorphic to the 3-sphere are exactly those of slope `∞`. -/
theorem IsOrientedDehnSurgery.nonempty_homeomorph_sphere_iff
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hT : T.IsZeroFramed)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ q 0 = 0 :=
  ⟨fun ⟨e⟩ => by_contra fun hq => hK (h.isotopicB_unknot_of_homeomorph_sphere hT hq e),
    fun hq => let ⟨φ, _⟩ := h.exists_diffeomorph_sphere_of_eq_zero hq; ⟨φ.toHomeomorph⟩⟩

end Manifold3
