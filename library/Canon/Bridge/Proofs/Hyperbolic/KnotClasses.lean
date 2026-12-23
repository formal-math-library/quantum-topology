import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood

/-!
# Hyperbolic knots as parametrized knots and as subsets of the sphere

A link of the 3-sphere is hyperbolic exactly when its complement has a hyperbolic volume in the
sense of fundamental domains, and the volume of the complement is then that number. For the link
of a knot of space this is `Canon.IsHyperbolicKnot` of the sphere image of its period-one form.

## Main results

* `Knot.Link.isHyperbolic_iff_exists_hasHyperbolicVolume`
* `Knot.Link.isHyperbolic_toSphere_iff_isHyperbolicKnot`
* `Knot.Link.IsHyperbolic.isHyperbolicKnot_and_hasHyperbolicVolume`
* `Canon.IsHyperbolicKnot.exists_toPeriodOneKnot_eq`
-/

noncomputable section

open scoped Manifold
open Metric

namespace Knot.Link

variable {n : ℕ} [NeZero n]
  {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

omit [NeZero n] in
/-- The complement of a hyperbolic link of the sphere has a hyperbolic volume in the sense of
fundamental domains. -/
theorem IsHyperbolic.exists_hasHyperbolicVolume (h : L.IsHyperbolic) :
    ∃ v : ℝ, Canon.HasHyperbolicVolume ↥L.complement v :=
  let ⟨S, _, hS⟩ := h
  ⟨_, S.hasHyperbolicVolume hS⟩

/-- A link of the sphere is hyperbolic exactly when its complement has a hyperbolic volume in the
sense of fundamental domains. -/
theorem isHyperbolic_iff_exists_hasHyperbolicVolume :
    L.IsHyperbolic ↔ ∃ v : ℝ, Canon.HasHyperbolicVolume ↥L.complement v :=
  ⟨IsHyperbolic.exists_hasHyperbolicVolume,
    fun ⟨_, hv⟩ => isHyperbolic_of_hasHyperbolicVolume hv⟩

/-- The volume of a hyperbolic link complement is a hyperbolic volume in the sense of fundamental
domains, and is finite. -/
theorem IsHyperbolic.hasHyperbolicVolume (h : L.IsHyperbolic) :
    Canon.HasHyperbolicVolume ↥L.complement (Hyperbolic.volume ↥L.complement).toReal ∧
      Hyperbolic.volume ↥L.complement ≠ ⊤ := by
  obtain ⟨v, hv⟩ := h.exists_hasHyperbolicVolume
  rw [Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume isOrientableManifold_complement hv,
    ENNReal.toReal_ofReal hv.1]
  exact ⟨hv, ENNReal.ofReal_ne_top⟩

/-- A link of the sphere isotopic to a hyperbolic one is hyperbolic, of the same volume. -/
theorem IsotopicB.isHyperbolic_and_volume_eq (hiso : L.IsotopicB L') (h : L.IsHyperbolic) :
    L'.IsHyperbolic ∧
      Hyperbolic.volume ↥L'.complement = Hyperbolic.volume ↥L.complement := by
  obtain ⟨v, hv⟩ := h.exists_hasHyperbolicVolume
  obtain ⟨e⟩ := hiso.nonempty_homeomorph_complement
  exact ⟨isHyperbolic_of_hasHyperbolicVolume (hv.congr e),
    (Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume isOrientableManifold_complement
      (hv.congr e)).trans (Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume
        isOrientableManifold_complement hv).symm⟩

omit [NeZero n] in
/-- A hyperbolic volume of the complement of the sphere image of a period-one form is one of the
complement of the link of the sphere, and conversely. -/
theorem hasHyperbolicVolume_toSphere_iff
    {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {v : ℝ} :
    Canon.HasHyperbolicVolume ↥L₀.toSphere.complement v ↔
      Canon.HasHyperbolicVolume ↥(L₀.toPeriodOne.sphereImage)ᶜ v := by
  obtain ⟨e⟩ := nonempty_homeomorph_complement_toSphere L₀
  exact ⟨fun h => h.congr e.symm, fun h => h.congr e⟩

/-- The link of the sphere of a knot of space is hyperbolic exactly when the sphere image of its
period-one form is a hyperbolic knot. -/
theorem isHyperbolic_toSphere_iff_isHyperbolicKnot
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K₀.toSphere.IsHyperbolic ↔ Canon.IsHyperbolicKnot K₀.toPeriodOne.sphereImage :=
  ⟨fun h => ⟨Canon.Link.IsKnot.isTameKnot_sphereImage (L := K₀.toPeriodOne) rfl,
      h.exists_hasHyperbolicVolume.imp fun _ => hasHyperbolicVolume_toSphere_iff.1⟩,
    fun h => isHyperbolic_iff_exists_hasHyperbolicVolume.2
      (h.2.imp fun _ => hasHyperbolicVolume_toSphere_iff.2)⟩

/-- A hyperbolic knot of the sphere, isotopic to the link of a knot of space, makes the sphere
image of the period-one form a hyperbolic knot with the volume of the given complement. -/
theorem IsHyperbolic.isHyperbolicKnot_and_hasHyperbolicVolume
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsHyperbolic) (hiso : K₀.toSphere.IsotopicB K) :
    Canon.IsHyperbolicKnot K₀.toPeriodOne.sphereImage ∧
      Canon.HasHyperbolicVolume ↥(K₀.toPeriodOne.sphereImage)ᶜ
        (Hyperbolic.volume ↥K.complement).toReal := by
  obtain ⟨h₀, hv⟩ := hiso.symm.isHyperbolic_and_volume_eq h
  exact ⟨isHyperbolic_toSphere_iff_isHyperbolicKnot.1 h₀,
    hasHyperbolicVolume_toSphere_iff.1 (hv ▸ h₀.hasHyperbolicVolume.1)⟩

end Knot.Link

namespace Canon

/-- A hyperbolic knot of period one of hyperbolic volume `v` is the period-one form of a knot of
space whose link in the sphere is hyperbolic of volume `v`. -/
theorem IsHyperbolicKnot.exists_toPeriodOneKnot_eq {K : Canon.Knot}
    (hK : IsHyperbolicKnot K.1.sphereImage) {v : ℝ}
    (hv : HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ v) :
    ∃ K₀ : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K₀.toPeriodOne = K.1 ∧
      K₀.toSphere.IsHyperbolic ∧
      Hyperbolic.volume ↥K₀.toSphere.complement = ENNReal.ofReal v := by
  obtain ⟨M, hM⟩ := K
  obtain ⟨m, c, h₁, h₂, h₃, h₄⟩ := M
  obtain rfl : m = 1 := hM
  let M : Canon.Link := ⟨1, c, h₁, h₂, h₃, h₄⟩
  have he := _root_.Knot.Link.toPeriodOne_ofPeriodOne M
  change HasHyperbolicVolume ↥(M.sphereImage)ᶜ v at hv
  change IsHyperbolicKnot M.sphereImage at hK
  rw [← he] at hK hv
  exact ⟨_, he, _root_.Knot.Link.isHyperbolic_toSphere_iff_isHyperbolicKnot.2 hK,
    Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume
      _root_.Knot.Link.isOrientableManifold_complement
      (_root_.Knot.Link.hasHyperbolicVolume_toSphere_iff.2 hv)⟩

end Canon

end
