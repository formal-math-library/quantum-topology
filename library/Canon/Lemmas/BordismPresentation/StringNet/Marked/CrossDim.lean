import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerStart
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniv

/-!
# A loop round an empty disc is its dimension

A loop along the rim of a disc that misses a graph can be added to the graph. A function that is
local off finitely many points, which are not in the disc, takes the graph with the loop to the
dimension of the colour of the loop times the value at the graph.

## Main result

* `BordismPresentation.StringNets.IsLocalIn.exists_rimLoop_eq_smul`: the graph with the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] [IsSpherical C] {S : Type s} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {P : Set S} {M : Type*} [AddCommGroup M] [Module k M]
  {f : ColouredGraph C σ univ → M} {h : ℂ → S} {s : ℝ}

/-- **A loop round an empty disc is its dimension**, wherever on the rim it starts. -/
theorem IsLocalIn.exists_rimLoop_eq_smul (hf : IsLocalIn k Pᶜ f) (hC : IsUnitCentral C)
    (hP : P.Finite) (hd : IsEmbeddedDisc σ univ h) (hdP : Disjoint (h '' unitSquare) P)
    {G : ColouredGraph C σ univ} (hG : Disjoint G.support (h '' unitSquare))
    (hs : s ∈ Ico (0 : ℝ) 1) (X : C) :
    ∃ L : ColouredGraph C σ univ,
      L.toGraphData = loopData G.toGraphData (shiftPath (h ∘ rim) s) X ∧
      f L = PivotalCategoryB.scalarDim k X • f G := by
  have hc : h squareCentre ∈ h '' unitSquare :=
    mem_image_of_mem h (openUnitSquare_subset squareCentre_mem)
  have hcP : h squareCentre ∉ P := disjoint_left.1 hdP hc
  have hpd : IsPunctureDisc σ (insert (h squareCentre) P) (h squareCentre) G.toGraphData h :=
    ⟨hd, rfl, by rw [inter_insert_of_mem hc, hdP.inter_eq, insert_empty_eq], hG⟩
  obtain ⟨L, hL, hfL⟩ := (hf.mono (compl_subset_compl.2 (subset_insert _ _))).exists_shiftedLoop
    hC isOpen_univ (hP.insert _) (subset_univ _) (mem_insert _ _) X hpd hs
  refine ⟨L, hL, hfL.symm.trans (IsLocalIn.roundValue_eq_smul ?_ hC isOpen_univ (hP.insert _)
    (subset_univ _) (mem_insert _ _) X fun hm => disjoint_left.1 hG hm hc)⟩
  rwa [insert_sdiff_self_of_notMem hcP]

end BordismPresentation.StringNets
