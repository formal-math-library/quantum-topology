/-
The algebra of a product surface does not depend on the product coordinates, for factorization
homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContractibleEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscDescentProof
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.Independence
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.SameEnds
import Canon.FactorizationHomology.SurfaceHomologyFunctor
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.InteriorEquivalence

/-!
# Independence of the coordinates for factorization homology

Factorization homology inverts the inclusions of interiors and the embeddings of the plane in
contractible surfaces, and it has descent along discs.  So it gives equivalent algebras for two
product coordinates with the same ends of a surface without boundary, hence for any two product
coordinates of any surface, with the condition on the ends for framed surfaces only.

## Main results

* `FactorizationHomology.Bridge.areNaturallyEquivalentOver_preimage_coordinates`
-/

universe u

open CategoryTheory Set InfinityCat
open scoped Simplicial NNReal

noncomputable section

namespace FactorizationHomology.Bridge

/-- A curve whose product with the line is a surface and whose points lie in open lines is a
manifold with corners of dimension one. -/
private theorem isManifoldWithCorners_one_of_arcs {s : Bool} {N : Surface.{u} s} {Y : Type u}
    [TopologicalSpace Y] (h : N ≃ₜ Y × ℝ)
    (harc : ∀ y : Y, ∃ g : ℝ → Y, Topology.IsOpenEmbedding g ∧ y ∈ range g) :
    IsManifoldWithCorners 1 Y := by
  have : T2Space (Y × ℝ) := h.t2Space
  have : ParacompactSpace (Y × ℝ) := h.paracompactSpace_iff.1 inferInstance
  have hy : Topology.IsEmbedding fun y : Y => (y, (0 : ℝ)) := isEmbedding_prodMkLeft 0
  have : T2Space Y := hy.t2Space
  refine ⟨this, Topology.IsClosedEmbedding.paracompactSpace (e := fun y : Y => (y, (0 : ℝ)))
    ⟨hy, ?_⟩, fun y => ?_⟩
  · have h0 : range (fun y : Y => (y, (0 : ℝ))) = univ ×ˢ {0} := by
      ext ⟨y, t⟩; simp [eq_comm]
    exact h0 ▸ isClosed_univ.prod isClosed_singleton
  obtain ⟨g, hg, hgy⟩ := harc y
  exact ⟨0, 1, (hg.toOpenPartialHomeomorph g).symm.transHomeomorph
    ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (Homeomorph.uniqueProd (Fin 0 → ℝ≥0) (Fin 1 → ℝ)).symm), rfl, by simpa using hgy⟩

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V} {G : (Mfld2Op.{u} s).1 ⟶ V}

/-- **Independence of the product coordinates.**  For factorization homology, two
homeomorphisms of a surface onto the product of a curve and the line give equivalent
algebras, provided that, for framed surfaces, they tend to `+∞` at the same ends of the components
that are not contractible. -/
theorem areNaturallyEquivalentOver_preimage_coordinates
    (hG : IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A G)
    (M : Surface.{u} s) (Y : Type u) [TopologicalSpace Y] (hY : IsManifoldWithCorners 1 Y)
    (h h' : M ≃ₜ Y × ℝ)
    (hcond : s = false ∨ ∀ x₀ : M, ContractibleSpace (connectedComponent x₀) ∨
      ∃ t : ℝ, ∀ x ∈ connectedComponent x₀, (h' x).2 ≤ 0 → (h x).2 ≤ t) :
    AreNaturallyEquivalentOver q
      ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ G)
      ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h' : C(M, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ G) := by
  have : SSet.InnerFibration q :=
    (inferInstance : IsSymmetricMonoidal q).isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have : SSet.Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  refine Mfld2Op.areNaturallyEquivalentOver_preimage_of_two_coordinates hG.1
    (fun N _ Y' _ harc e e' hend => ?_) (fun a ha => ?_) M Y hY h h' hcond
  · have hN := hasDiscDescent_of_isLeftKanExtendedFromDisk2 hG.1.1 hG.2.1 N
    exact areNaturallyEquivalentOver_preimage_of_ends hG.1 hN
      (fun U _ g => Mfld2Op.isInvertibleEdge_map_edge_of_contractible q G hG.1.1 hG.2.1 g)
      (isManifoldWithCorners_one_of_arcs e harc) e e' harc hend
  · exact isInvertibleEdge_of_edge_eq
      (f := (SSet.Edge.mk (OperadicNerve.edge (Mfld2Op.singleHom a)) (OperadicNerve.δ_one_edge _)
        (OperadicNerve.δ_zero_edge _)).map G) rfl
      (Mfld2Op.isInvertibleEdge_map_edge_of_interior_subset q G hG.1.1 hG.2.1 a ha)

end FactorizationHomology.Bridge

end
