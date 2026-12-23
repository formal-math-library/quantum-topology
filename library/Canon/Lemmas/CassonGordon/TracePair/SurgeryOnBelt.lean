/-
Surgeries on a knot read on a belt.
-/
import Canon.Lemmas.CassonGordon.TracePair.CoverMap
import Canon.Lemmas.CassonGordon.TracePair.SurgeryCoordinates
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# Surgeries on a knot read on a belt

A diffeomorphism from the exterior of a belt to the complement of a knot, which turns the punctured
plane of the belt into the punctured discs of a tube, makes every surgery on the knot a surgery on
the belt, with the orientation of the exterior coming from the sphere.

## Main results

* `Knot.CassonGordon.Belt.exists_exteriorMap`.
* `Knot.CassonGordon.Belt.exists_coordinates`.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace Knot.CassonGordon.Belt

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {β : Belt N}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

omit [IsManifold (𝓡 3) ∞ N] in
/-- **The exterior of the belt in the complement of the knot.** -/
theorem exists_exteriorMap {Ψ : ↥K.complement → N} (hΨ : IsOpenEmbedding Ψ)
    (hΨd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ) (hΨr : range Ψ = (β.exterior : Set N))
    (hΨb : ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → ∀ a u : Circle,
      Ψ ⟨discTube T 0 ((m : ℂ) * (u : ℂ), a), discTube_mem_complement T 0
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Circle.coe_ne_zero _)) _⟩ =
        β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u)) :
    ∃ Φ : ↥β.exterior ≃ₜ ↥K.complement, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ ∧
      ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → ∀ (a u : Circle)
        (h : β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u) ∈ β.exterior),
        Φ ⟨β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u), h⟩ =
          ⟨discTube T 0 ((m : ℂ) * (u : ℂ), a), discTube_mem_complement T 0
            (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Circle.coe_ne_zero _)) _⟩ := by
  let Φ : ↥β.exterior ≃ₜ ↥K.complement :=
    (hΨ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hΨr)).symm
  have hΦ : ∀ y : ↥β.exterior, Ψ (Φ y) = y := fun y =>
    congrArg Subtype.val ((hΨ.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hΨr)).apply_symm_apply y)
  refine ⟨Φ, fun y => ?_, fun m hm hm1 a u h => hΨ.injective ((hΦ _).trans ?_)⟩
  · exact Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (hΨd _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Manifold.isLocalDiffeomorph_subtype_val β.exterior y)
        (Eventually.of_forall fun z => (hΦ z).symm))
      Φ.continuous.continuousAt
  · exact (hΨb m hm hm1 a u).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] {oM : Manifold.Orientation (𝓡 3) M}
  {Φ : ↥β.exterior ≃ₜ ↥K.complement}

/-- The orientation of the exterior coming from the sphere. -/
def exteriorOrientation (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) :
    Manifold.Orientation (𝓡 3) ↥β.exterior :=
  ((Manifold.sphereOrientation 3).restrictOpens K.complement).comap Φ
    (hΦ.contMDiff.of_le (by simp)) fun y =>
      ((hΦ y).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- **A surgery on the knot is a surgery on the belt.** -/
theorem exists_coordinates (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ)
    (hΦb : ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → ∀ (a u : Circle)
      (h : β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u) ∈ β.exterior),
      Φ ⟨β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u), h⟩ =
        ⟨discTube T 0 ((m : ℂ) * (u : ℂ), a), discTube_mem_complement T 0
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Circle.coe_ne_zero _)) _⟩)
    {p : ℕ} {q : ℤ} (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (fun _ => (p : ℤ)) (fun _ => q) oM) :
    ∃ D : β.Coordinates p q M, (exteriorOrientation hΦ).Preserves oM D.outer := by
  obtain ⟨e, H, r, s, hdet, he, hed, ⟨oU, hoU, hoe⟩, hH, hHd, hcore, hcov, hglue⟩ :=
    exists_surgeryCoordinates hs
  have hout : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ Φ) := fun y =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M (g := e) (hΦ y) (hed _)
  have hr : range (e ∘ Φ) = range e := Φ.surjective.range_comp e
  refine ⟨{
    outer := e ∘ Φ
    solid := H
    r := r
    s := s
    det := hdet
    isOpenEmbedding_outer := he.comp Φ.isOpenEmbedding
    isLocalDiffeomorph_outer := hout
    isOpenEmbedding_solid := hH
    isLocalDiffeomorph_solid := hHd
    core_notMem := fun u => by rw [hr]; exact hcore u
    cover := by rw [hr]; exact hcov
    glue := fun m hm hm1 b δ =>
      (congrArg e (hΦb m hm hm1 _ _ _)).trans (hglue m hm b δ) }, ?_⟩
  rw [Orientation.eq_restrictOpens_of_preserves hoU] at hoe
  exact fun y => Orientation.PreservesAt.comp (g := e) (f := Φ) (hoe _)
    (Orientation.preserves_comap _ Φ _ _ y) ((hed _).contMDiffAt.mdifferentiableAt (by simp))
    ((hΦ y).contMDiffAt.mdifferentiableAt (by simp))

end Knot.CassonGordon.Belt
