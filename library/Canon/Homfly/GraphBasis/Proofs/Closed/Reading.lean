/-
The graph invariant computed from any surgery that reads the graph.
-/
import Canon.Homfly.GraphBasis.Proofs.Closed.Invariant

/-!
# The graph invariant of a reading

Whenever surgery on a framed link in space gives a model of a closed manifold and carries a graph
in space beside the link onto a drawing of a graph there, the invariant of the latter is the
normalised value of the graph in space with loops of Kirby colour along the link.

## Main results

* `SkeinStructure.GraphBasis.kirbyValue_withLoops_of_forall_ne`.
* `SkeinStructure.GraphBasis.eq_valueWithLoops_of_reading`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

namespace SkeinStructure.GraphBasis

universe x w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)]

/-- Beside a graph without loops of colour `ρ` only the added loops are summed over. -/
theorem kirbyValue_withLoops_of_forall_ne {ρ : C} {G : ClosedGraph C}
    (hρ : ∀ i, G.1.loopColour i ≠ ρ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hd : Disjoint L.image G.1.image) :
    kirbyValue k ρ (withLoops G L (fun _ => ρ) hd) =
      valueWithLoops k G L (fun s : Canon.SimpleClass C => s.rep) (fun _ s => qdim k s.rep) := by
  classical
  have : IsEmpty {i // G.1.loopColour i = ρ} := ⟨fun i => hρ _ i.2⟩
  rw [kirbyValue_withLoops]
  refine (Fintype.sum_unique _).trans ?_
  rw [Fintype.prod_empty, one_mul]
  refine congrArg (fun G => valueWithLoops k G L _ _) ?_
  exact (congrArg (setLoopColours G) (funext fun i => dif_neg (hρ i))).trans (setLoopColours_self G)

variable [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}

open ReshetikhinTuraev (IsGraphInvariant) in
/-- **The invariant of a reading.**  If surgery on a framed link `L` gives a model of a closed
manifold and carries a graph `G` beside the link onto a drawing of `T` there, then every
invariant of `T` is the normalised value of `G` with `L` in the Kirby colour. -/
theorem eq_valueWithLoops_of_reading {M : Type x} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M}
    {T : RibbonGraphB.InManifold C o} {z : k}
    (hz : IsGraphInvariant k (TensorCat.otherTwist C) D T 0 z)
    (X : Canon.ClosedOrientedManifold 3) (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving X.orientation o.toOther e)
    (Q : RibbonGraphB.InManifold.Drawing C o) (hQ : Q.graph = T) (RQ : Q.diagram.Realisation)
    (L : Canon.SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Canon.SphereThree → X.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X.carrier}
    (G : ClosedGraph C) (hd : Disjoint L.toFramedLink.image G.1.image)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ)
    (hc : Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ Canon.toSphereThree) G.1
      (RQ.embedded Q.diagram.colourLabelling (Q.isEmbeddingOn_comp e.symm) Q.support_subset_nhd
        Q.diagram.not_isFree_empty).1) :
    z = (D ^ (L.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
      valueWithLoops k G L.toFramedLink (fun s : Canon.SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) := by
  classical
  obtain ⟨-, hD, -⟩ := id hz
  obtain ⟨hfin, n, Lk, Tb, φ, Λ, κ, F, h, hF, rfl⟩ := SkeinStructure.IsGraphInvariant.exists_presentation_zero hz
  rw [premodularDim_eq_gaussSum_mul] at hD
  obtain ⟨R⟩ := h.rest.exists_realisation
  have := infinite_obj_of_isFusionCategory k (C := C)
  obtain ⟨ρ, hρ⟩ := ((finite_range G.1.loopColour).union
    (finite_range (Lyubashenko.restGraph h R).1.loopColour)).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists] at hρ
  obtain ⟨τ₀, σ₀, hτ₀, hg₀⟩ := h.exists_gluing_copy he
  have hc₀ : Canon.EmbeddedRibbonGraph.IsCarriedBy ((e.symm ∘ φ) ∘ Canon.toSphereThree)
      (Lyubashenko.restGraph h R).1
      (RQ.embedded Q.diagram.colourLabelling (Q.isEmbeddingOn_comp e.symm)
        Q.support_subset_nhd Q.diagram.not_isFree_empty).1 :=
    h.isCarriedBy_embedded R Q hQ RQ e h.rest.colourLabelling Q.diagram.colourLabelling id
      (fun _ => rfl) (fun _ => rfl) fun c c' hl hb => Q.diagram.colourLabelling_lab_eq h.rest hl hb
  rw [surgeryFactor_eq hD, Lyubashenko.normalisation_eq h,
    sum_eq_kirbyValue h R hρ.2 F hF,
    ← kirbyValue_withLoops_of_forall_ne (ρ := ρ) hρ.1 L.toFramedLink hd]
  exact ((redLaws_kirbyValue k ρ).normalised_eq_of_gluings hτ hg hτ₀ hg₀ trivial hd
    (Lyubashenko.disjoint_framedLink_restGraph h R) hc hc₀ ((sq D).symm.trans hD)).symm

end SkeinStructure.GraphBasis

end
