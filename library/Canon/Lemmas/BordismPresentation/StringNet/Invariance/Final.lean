import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Concentrate
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Transition
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Disc invariance

A function of graphs that kills the null combinations of small discs kills those of every disc:
its small-move invariance concentrates the graphs of a null combination in a small parallelogram
of a plane chart, with the same values.

## Main results

* `BordismPresentation.StringNets.IsLocallyNull.killsNullGraphs`: disc invariance.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

variable {k : Type z} [Ring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type s}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {P : Set S} {h : ℂ → S} {M : Type w} [AddCommGroup M] [Module k M]
  {f : ColouredGraph C σ Pᶜ → M}

/-- **Disc invariance**: what kills the null combinations of small discs in a disc kills those of
the disc. -/
theorem IsLocallyNull.killsNullGraphs (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h)
    (hP : P.Finite) (hrim : ∀ z ∈ unitSquare, h z ∈ P → z ∈ openUnitSquare)
    (hf : IsLocallyNull k P h f) : KillsNullGraphs k f h := by
  intro n a G L y hagree hval hsum
  have hZ := finite_punctures hd hP
  -- a point of the square off `P` and a chart there
  obtain ⟨q, hq, hqZ⟩ : ∃ q ∈ openUnitSquare, q ∉ punctures h P :=
    ((infinite_of_mem_nhds squareCentre (isOpen_openUnitSquare.mem_nhds
      (interior_unitSquare ▸ squareCentre_mem_interior))).sdiff hZ).nonempty
  have hqP : h q ∉ P := fun hm => hqZ ⟨openUnitSquare_subset hq, hm⟩
  obtain ⟨Ψ, O, hΨ, hqO, -, hkill⟩ := hf.chart q (openUnitSquare_subset hq) hqP
  obtain ⟨T, hT, W, hW, hWo, hne, hWeq⟩ := exists_affine_chart hd hΨ hq hqO Filter.univ_mem
  obtain ⟨Δ, A, L', e, hA, hAW, hfΔ, hΔagree, hΔval⟩ := exists_concentrated hC hd hP hrim
    (isMoveInvariant_of_isLocallyNull hC hd hP hrim hf) G hagree hval hWo hne
    fun w hw => (hW hw).2
  have heq : EqOn (h ∘ A) (Ψ ∘ T.comp A) unitSquare := fun x hx =>
    (hWeq _ (hAW (mem_image_of_mem A hx))).2
  have hdet : 0 < LinearMap.det (T.comp A).linear := by
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    exact mul_pos hT hA
  have hsub : T.comp A '' unitSquare ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hWeq _ (hAW (mem_image_of_mem A hx))).1
  have himage : Ψ ∘ T.comp A '' unitSquare = h '' (A '' unitSquare) := by
    rw [← heq.image_eq, image_comp]
  have key := hkill _ hdet hsub a Δ L' (fun i => y i ≫ castLine e)
    (fun i j => himage ▸ hΔagree i j)
    (fun i => hasValue_congr_map (hΔval i) isPiece_unitSquare heq)
    (by simp only [← Linear.smul_comp, ← Preadditive.sum_comp, hsum, Limits.zero_comp])
  simpa only [hfΔ] using key

end BordismPresentation.StringNets
