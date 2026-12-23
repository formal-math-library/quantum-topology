/-
Open collars of two-sided spheres, and circle maps with such a sphere as fibre.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Export.Waldhausen.SphereFibreLift

/-!
# Two-sided spheres as images of open collars

An open bicollar of a set homeomorphic to the two-sphere gives an open embedding of the product
of the sphere with the line, so that such a set in an irreducible space is no fibre of a map to the
circle without continuous angle.

## Main results

* `Export.exists_sphereCollar`
* `Export.isEmpty_homeomorph_sphere_of_fibre`
-/

noncomputable section

open Set Topology Metric

namespace Export

variable {M : Type*} [TopologicalSpace M]

/-- An open bicollar of a set homeomorphic to the sphere is an open collar of the sphere. -/
theorem exists_sphereCollar {S : Set M} (h : Canon.IsTwoSided S)
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
      IsOpenEmbedding c ∧ S = range fun s => c (s, 0) := by
  obtain ⟨c₀, hc, hc₀⟩ := h
  let z : ℝ := (orderIsoIooNegOneOne ℝ).toHomeomorph.symm ⟨0, by simp⟩
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    (Homeomorph.addRight z).trans (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hφ : φ 0 = ⟨0, by simp⟩ := by simp [φ, z]
  refine ⟨_, hc.comp (e.symm.prodCongr φ).isOpenEmbedding, ?_⟩
  ext x
  simp only [Function.comp_apply, Homeomorph.coe_prodCongr, Prod.map, hφ, hc₀, mem_range]
  exact ⟨fun hx => ⟨e ⟨x, hx⟩, by simp⟩, fun ⟨s, hs⟩ => hs ▸ (e.symm s).2⟩

/-- In an irreducible space a two-sided fibre of a map to the circle without continuous angle is
not a sphere. -/
theorem isEmpty_homeomorph_sphere_of_fibre [T2Space M] (hM : Manifold3.IsIrreducible M)
    (f : C(M, Circle)) (hf : ¬ ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x)
    (h : Canon.IsTwoSided {x | f x = 1}) :
    IsEmpty (↥{x | f x = 1} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => hf ?_⟩
  obtain ⟨c, hc, hF⟩ := exists_sphereCollar h e
  exact exists_angle_of_isIrreducible hM f hc hF

end Export
