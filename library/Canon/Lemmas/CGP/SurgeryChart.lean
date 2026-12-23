import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Manifold3.SurgeryMap

/-!
# The surgery map in the chart of the sphere

The surgery map of a framed link in the sphere, read through the inverse stereographic projection,
is smooth and preserves the orientation off the link.  Points of space on none of the annuli over
the link are read off the link.

## Main results

* `CGP.sphereChart_mem_complement_of_forall_ne`
* `CGP.contMDiffAt_comp_sphereChart`
-/

open scoped Manifold ContDiff
open RibbonGraphB CategoryTheory Metric Set

noncomputable section

namespace CGP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L}

/-- A point of space on none of the annuli over the link is read in the complement of the link. -/
theorem sphereChart_mem_complement_of_forall_ne
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    (hκ : ∀ i, IsAnnulusOf (fun x => Tb i x) Λ (κ i)) {q : ℝ × ℝ × ℝ}
    (hq : ∀ i s, q ≠ Λ.strand (κ i) s) :
    sphereChart q ∈ (L.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rw [SetLike.mem_coe, Knot.Link.mem_complement]
  intro i t ht
  obtain ⟨ε, hε, hA⟩ := hκ i
  have h1 := hA (t / (2 * Real.pi)) 0 ⟨le_rfl, zero_le_one⟩
  have h2 : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
  simp only [zero_mul, zero_smul, add_zero, Complex.ofReal_zero, h2] at h1
  rw [Tb.core' i, ht] at h1
  exact hq i _ (sphereChart_injective h1).symm

/-- The surgery map after the inverse stereographic projection is smooth and preserves
orientation at a point read in the complement of the link. -/
theorem contMDiffAt_comp_sphereChart {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ) {q : ℝ × ℝ × ℝ}
    (hq : sphereChart q ∈ L.complement) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (φ ∘ sphereChart) q ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
        (φ ∘ sphereChart) q := by
  obtain ⟨-, -, h, r', s', -, hgs, ⟨oU, hoU, hgo⟩, -⟩ := hφ
  let y : L.complement := ⟨sphereChart q, hq⟩
  have hsm : ContMDiffAt (𝓡 3) I ∞ φ (sphereChart q) := contMDiffAt_subtype_iff.1 (hgs y)
  have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ sphereChart q :=
    contMDiff_stereoInv_coords q
  refine ⟨hsm.comp q hc, Manifold.Orientation.PreservesAt.comp ?_ (preserves_stereoInv_coords q)
    (hsm.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))⟩
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (w := y) (hoU y) (hgo y)
    (hsm.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

end CGP

end
