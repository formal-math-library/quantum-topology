/-
Products of curves covered by finitely many lines with contractible curves are built by
collar-gluings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Annulus
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Boundary
import Canon.Other.Proofs.Lemmas.Topology.FiniteArcs

/-!
# The collar of the boundary

A Hausdorff space covered by finitely many open lines is a finite clopen union of lines and
circles, so its product with a contractible curve is built by collar-gluings out of contractible
surfaces and annuli. Applied to the boundary of a surface, this leaves only the interior.

## Main results

* `FactorizationHomology.IsCollarBuilt.arcs_prod`
* `FactorizationHomology.IsCollarBuilt.of_interior`
-/

universe u v w

open Set TopologicalSpace Topology Canon
open scoped NNReal

noncomputable section

namespace FactorizationHomology

/-- The half-line is a curve with an end point. -/
theorem isManifoldWithCorners_one_nnreal : IsManifoldWithCorners 1 ℝ≥0 := by
  let L : ℝ≥0 ≃ₜ (Fin 1 → ℝ≥0) × (Fin 0 → ℝ) :=
    { toFun := fun t => (fun _ => t, fun i => i.elim0)
      invFun := fun p => p.1 0
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext (funext fun i => congrArg p.1 (Subsingleton.elim 0 i))
        (funext fun i => i.elim0)
      continuous_toFun := (continuous_pi fun _ => continuous_id).prodMk continuous_const
      continuous_invFun := (continuous_apply 0).comp continuous_fst }
  exact ⟨inferInstance, inferInstance, fun _ => ⟨1, 0, L.toOpenPartialHomeomorph, rfl, trivial⟩⟩

namespace IsCollarBuilt

variable {s : Bool} {X : Type v} [TopologicalSpace X]

/-- A product of a space covered by finitely many open lines with a contractible curve is built
by collar-gluings. -/
theorem arcs_prod [T2Space X] {ι : Type*} [Finite ι] {g : ι → ℝ → X}
    (hg : ∀ i, IsOpenEmbedding (g i)) (hcov : ⋃ i, range (g i) = univ) {C : Type w}
    [TopologicalSpace C] [ContractibleSpace C] (hC : IsManifoldWithCorners 1 C) :
    IsCollarBuilt.{u} s (X × C) := by
  have := finite_connectedComponents_of_arcs hg hcov
  have hX : HasArcs X := fun y => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
    exact ⟨g i, hg i, hi⟩
  have := hX.locallyConnectedSpace
  refine of_partition (fun q => (fun p : X × C => ConnectedComponents.mk p.1) ⁻¹' {q})
    (fun q => (isOpen_discrete _).preimage (ConnectedComponents.continuous_coe.comp continuous_fst))
    (fun q q' h => Set.disjoint_left.2 fun p hp hp' => h (hp.symm.trans hp'))
    (eq_univ_of_forall fun p => mem_iUnion.2 ⟨_, rfl⟩) fun q => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  let e : connectedComponent x × C ≃ₜ
      ((fun p : X × C => ConnectedComponents.mk p.1) ⁻¹' {ConnectedComponents.mk x} : Set _) :=
    { toFun := fun p => ⟨(p.1.1, p.2), ConnectedComponents.coe_eq_coe'.2 p.1.2⟩
      invFun := fun p => (⟨p.1.1, ConnectedComponents.coe_eq_coe'.1 p.2⟩, p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rcases nonempty_homeomorph_real_or_circle_of_arcs hg hcov x with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · exact (of_contractible (X := ℝ × C)).congr
      ((φ.prodCongr (Homeomorph.refl C)).symm.trans e)
  · exact (circle_prod hC).congr ((φ.prodCongr (Homeomorph.refl C)).symm.trans e)

/-- A surface in which finitely many charts onto the half-plane cover the boundary is built by
collar-gluings when its interior is. -/
theorem of_interior {M : Type v} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    (h : IsTopologicalManifoldWithBoundary 2 M) {ι : Type*} [Fintype ι]
    (e : ι → OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (he : ∀ i, (e i).target = univ)
    (hcov : Canon.manifoldBoundary 2 M ⊆ ⋃ i, (e i).source)
    (hint : IsCollarBuilt.{u} s (Canon.manifoldInterior 2 M)) :
    IsCollarBuilt.{u} s M := by
  let φ := fun i => (nonempty_homeomorph_boundary_inter (e i) (he i)).some
  let g : ι → ℝ → Canon.manifoldBoundary 2 M := fun i => Subtype.val ∘ (φ i).symm
  have hg : ∀ i, IsOpenEmbedding (g i) := fun i =>
    ((e i).open_source.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp
      (φ i).symm.isOpenEmbedding
  have hgcov : ⋃ i, range (g i) = univ := eq_univ_of_forall fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov x.2)
    exact mem_iUnion.2 ⟨i, φ i ⟨x, hi⟩, congrArg Subtype.val ((φ i).symm_apply_apply _)⟩
  have : ContractibleSpace ℝ≥0 := (convex_Ici (0 : ℝ)).contractibleSpace nonempty_Ici
  have := (Homeomorph.Set.univ ℝ).contractibleSpace
  have hline := (arcs_prod (s := s) hg hgcov
      (isManifoldWithCorners_one_of_isOpen isOpen_univ)).congr
    ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ ℝ))
  exact of_boundary h e he hcov hint hline (arcs_prod hg hgcov isManifoldWithCorners_one_nnreal)

end IsCollarBuilt

end FactorizationHomology
