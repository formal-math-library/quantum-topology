/-
Irreducible 3-manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Irreducibility in the two parts of the library

A ball in a 3-manifold has open interior by invariance of domain, and spheres with open bicollars
are the two-sided ones, so the two notions of irreducibility agree on 3-manifolds.

## Main results

* `Manifold3.isIrreducible_iff_other`: the two notions agree on 3-manifolds.
-/

open Set Topology Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- An irreducible 3-manifold is irreducible in the other part of the library. -/
theorem IsIrreducible.toOther (h : IsIrreducible M) (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.IsIrreducible M := by
  refine ⟨hM.toOther, fun S ⟨e⟩ h2 => ?_⟩
  obtain ⟨f, hf, -, hfS⟩ := h.boundsBall_of_isTwoSided h2.toManifold3 e
  exact ⟨f, hf, hfS⟩

/-- A 3-manifold that is irreducible in the other part of the library is irreducible. -/
theorem _root_.Canon.IsIrreducible.toManifold3 (h : Canon.IsIrreducible M) : IsIrreducible M := by
  intro c hc
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let z : ℝ := φ.symm ⟨0, by simp⟩
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M := fun x => c (x, 0)
  have hg : IsEmbedding g := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ range g := hg.toHomeomorph
  have h2 : Canon.IsTwoSided (range g) := by
    refine ⟨fun p => c (e.symm p.1, φ.symm p.2 - z), hc.comp
      (e.symm.prodCongr (φ.symm.trans (Homeomorph.subRight z))).isOpenEmbedding, fun x => ?_⟩
    show c (e.symm x, z - z) = x
    rw [sub_self]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  obtain ⟨f, hf, hfS⟩ := h.2 _ ⟨e.symm⟩ h2
  refine ⟨f, hf, ?_, hfS⟩
  let x₀ : M := f ⟨0, mem_closedBall_self zero_le_one⟩
  classical
  let F : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    if hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨v, hv⟩ else x₀
  have hF : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F p = f p := fun p => dif_pos p.2
  have hball : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} =
      F '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, mem_ball_zero_iff.2 hp, hF p⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, (hF _).symm⟩
  rw [hball]
  refine (Canon.isOpen_image_and_subset_manifoldInterior h.1 isOpen_ball ?_ ?_).1
  · have hc : Continuous ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).domRestrict F) :=
      hf.continuous.congr fun p => (hF p).symm
    exact (continuousOn_iff_continuous_domRestrict.2 hc).mono ball_subset_closedBall
  · intro v hv w hw hvw
    rw [show F v = _ from hF ⟨v, ball_subset_closedBall hv⟩,
      show F w = _ from hF ⟨w, ball_subset_closedBall hw⟩] at hvw
    exact congrArg Subtype.val (hf.injective hvw)

/-- On 3-manifolds the two notions of irreducibility agree. -/
theorem isIrreducible_iff_other (hM : TopManifold.IsTopologicalManifold 3 M) :
    IsIrreducible M ↔ Canon.IsIrreducible M :=
  ⟨fun h => h.toOther hM, fun h => h.toManifold3⟩

end Manifold3
