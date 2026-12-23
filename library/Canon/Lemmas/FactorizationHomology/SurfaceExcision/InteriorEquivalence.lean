/-
Left Kan extensions from the disks do not see the boundary of a surface.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.FactorizationHomology.SingleHom
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Embeddings onto a neighbourhood of the interior

An embedding of a surface without boundary in a surface `M` has its image in the interior of `M`.
So composition with an embedding `j : N ⟶ M` whose image contains the interior of `M` is a
homeomorphism from the embeddings of such a surface in `N` to those in `M`.  The disjoint unions
of planes have no boundary, so the disks over `N` are the disks over `M`, and a left Kan
extension from the disks takes `j` to an equivalence.

* `FactorizationHomology.Surface.Hom.range_subset_interior`: the image of a surface without
  boundary.
* `FactorizationHomology.Surface.isHomeomorph_comp`: composition with `j` is a homeomorphism.
* `FactorizationHomology.Mfld2Op.isInvertibleEdge_map_edge_of_interior_subset`: left Kan
  extensions from the disks invert `j`.
-/

universe u v

open CategoryTheory SSet Simplicial Topology Opposite InfinityCat CoherentNerve SimplicialCategory

namespace FactorizationHomology

variable {s : Bool}

namespace Surface

/-- An embedding of a surface without boundary has its image in the interior. -/
theorem Hom.range_subset_interior {D M : Surface.{u} s}
    (hD : ∀ x : D, D.corners.IsInteriorPoint x) (f : D ⟶ M) :
    Set.range (Hom.toContinuousMap f) ⊆ M.corners.interior M := by
  rintro _ ⟨x, rfl⟩
  refine (M.corners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
  exact (D.corners.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hD x)
    ((Hom.isBoundaryPoint_iff f x).1 h)

/-- Every point of the plane is an interior point. -/
theorem isInteriorPoint_plane (x : Surface.plane.{u} s) :
    (Surface.plane.{u} s).corners.IsInteriorPoint x := by
  have : (Surface.plane.{u} s).corners.Boundaryless := ⟨by
    change Set.range (orthantCorners ∅) = Set.univ
    simp [range_orthantCorners]⟩
  exact BoundarylessManifold.isInteriorPoint (I := (Surface.plane.{u} s).corners)

/-- A disjoint union of planes has no boundary. -/
theorem isInteriorPoint_of_isDiskUnion {D : Surface.{u} s} (hD : IsDiskUnion false D) (x : D) :
    D.corners.IsInteriorPoint x := by
  obtain ⟨k, σ, φ, hσ, -, -, hcov⟩ := hD
  obtain ⟨a, y, rfl⟩ := Set.mem_iUnion.1 (hcov.ge (Set.mem_univ x))
  have hp : ∀ τ : Finset (Fin 2), τ = ∅ → ∀ z : disk.{u} s τ,
      (disk.{u} s τ).corners.IsInteriorPoint z := by
    rintro _ rfl z
    exact isInteriorPoint_plane z
  exact Hom.range_subset_interior (hp _ (by simpa [diskModels] using hσ a)) (φ a) ⟨y, rfl⟩

/-- A map of the plane into the invertible linear maps acts continuously on the pairs of a map
to its source and a homotopy of framings. -/
theorem continuous_mul_homotopy {D N : Surface.{u} true}
    (k : C(N × unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ)) :
    Continuous fun p : C(D, N) ×
        C(D × unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) =>
      (p.1, (k.comp (p.1.prodMap (ContinuousMap.id unitInterval))) * p.2) := by
  refine continuous_fst.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  have h₁ : Continuous fun q : (C(D, N) ×
      C(D × unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ)) ×
      (D × unitInterval) => k (q.1.1 q.2.1, q.2.2) :=
    k.continuous.comp ((continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  exact h₁.mul (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- Composition with a fixed embedding is a topological embedding of spaces of embeddings. -/
theorem isEmbedding_comp {N M : Surface.{u} s} (j : N ⟶ M) (D : Surface.{u} s) :
    Topology.IsEmbedding (fun f : D ⟶ N => f ≫ j) := by
  cases s with
  | false =>
    refine Topology.IsEmbedding.of_comp ((Surface.continuous_comp false D N M).comp
      (continuous_id.prodMk continuous_const)) continuous_subtype_val ?_
    exact (ContinuousMap.isEmbedding_postcomp _ (Hom.isOpenEmbedding j).isEmbedding).comp
      Topology.IsEmbedding.subtypeVal
  | true =>
    refine Topology.IsEmbedding.of_comp ((Surface.continuous_comp true D N M).comp
      (continuous_id.prodMk continuous_const)) continuous_subtype_val ?_
    let k : C(N × unitInterval,
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :=
      FramedEmbedding.homotopy j
    let k' : C(N × unitInterval,
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :=
      ⟨fun x => (k x)⁻¹, k.continuous.inv⟩
    let shear : (C(D, N) ×
        C(D × unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ)) ≃ₜ
      C(D, N) ×
        C(D × unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :=
      { toFun := fun p => (p.1, k.comp (p.1.prodMap (ContinuousMap.id unitInterval)) * p.2)
        invFun := fun p => (p.1, k'.comp (p.1.prodMap (ContinuousMap.id unitInterval)) * p.2)
        left_inv := fun p => Prod.ext rfl (ContinuousMap.ext fun q => inv_mul_cancel_left _ _)
        right_inv := fun p => Prod.ext rfl (ContinuousMap.ext fun q => mul_inv_cancel_left _ _)
        continuous_toFun := continuous_mul_homotopy k
        continuous_invFun := continuous_mul_homotopy k' }
    exact ((ContinuousMap.isEmbedding_postcomp (FramedEmbedding.toContinuousMap j)
      (Hom.isOpenEmbedding j).isEmbedding).prodMap Topology.IsEmbedding.id).comp
        (shear.isEmbedding.comp Topology.IsEmbedding.subtypeVal)

/-- Composition with an embedding whose image contains the interior is a homeomorphism on the
embeddings of a surface without boundary. -/
theorem isHomeomorph_comp {N M : Surface.{u} s} (j : N ⟶ M)
    (hj : M.corners.interior M ⊆ Set.range (Hom.toContinuousMap j)) {D : Surface.{u} s}
    (hD : ∀ x : D, D.corners.IsInteriorPoint x) : IsHomeomorph (fun f : D ⟶ N => f ≫ j) :=
  isHomeomorph_iff_isEmbedding_surjective.2 ⟨isEmbedding_comp j D, fun f =>
    exists_comp_eq_of_range_subset j f ((Hom.range_subset_interior hD f).trans hj)⟩

end Surface

namespace Mfld2Op

open OperadicNerve

/-- Composition with an embedding `j` on the components at the member `i` of morphisms into
one-member families. -/
noncomputable def componentComp {Z : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    {N M : Surface.{u} s} (j : N ⟶ M) (i : Fin Z.1) :
    Fam.Component Z (Fam.singleObj _ _ N) i → Fam.Component Z (Fam.singleObj _ _ M) i :=
  Sum.map id (Sigma.map id fun (_ : Fin 1) (f : Z.2 i ⟶ N) => f ≫ j)

/-- Composition with an embedding `j` of surfaces, applied to a morphism of families into the
one-member family at its source. -/
theorem comp_singleHom_apply {Z : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    {N M : Surface.{u} s} (j : N ⟶ M) (F : Z ⟶ Fam.singleObj _ _ N) (i : Fin Z.1) :
    (F ≫ singleHom j).1 i = componentComp j i (F.1 i) := by
  change Fam.compComponent (F.1 i) (singleHom j).1 = _
  rcases F.1 i with c | ⟨m, f⟩
  · rfl
  · obtain rfl : m = 0 := Subsingleton.elim _ _
    rfl

/-- Composition with an embedding whose image contains the interior is a homeomorphism on the
morphisms of families of surfaces without boundary into one-member families. -/
theorem isHomeomorph_comp_singleHom {N M : Surface.{u} s} (j : N ⟶ M)
    (hj : M.corners.interior M ⊆ Set.range (Surface.Hom.toContinuousMap j))
    {Z : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (hZ : ∀ i, ∀ x : Z.2 i, (Z.2 i).corners.IsInteriorPoint x) :
    IsHomeomorph (fun F : Z ⟶ Fam.singleObj _ _ N => F ≫ singleHom j) := by
  have hc : ∀ i, IsHomeomorph (componentComp j i) := fun i =>
    .sumMap (Homeomorph.refl _).isHomeomorph
      (.sigmaMap Function.bijective_id fun _ => Surface.isHomeomorph_comp j hj (hZ i))
  have hp : IsHomeomorph (fun (F : ∀ i, Fam.Component Z (Fam.singleObj _ _ N) i) i =>
      componentComp j i (F i)) :=
    (Homeomorph.piCongrRight fun i => (hc i).homeomorph _).isHomeomorph
  have hval : Subtype.val ∘ (fun F : Z ⟶ Fam.singleObj _ _ N => F ≫ singleHom j) =
      (fun (F : ∀ i, Fam.Component Z (Fam.singleObj _ _ N) i) i =>
        componentComp j i (F i)) ∘ Subtype.val :=
    funext fun F => funext fun i => comp_singleHom_apply j F i
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨?_, fun G => ?_⟩
  · refine Topology.IsEmbedding.of_comp ((Fam.continuous_comp_hom Z _ _).comp
      (continuous_id.prodMk continuous_const)) continuous_subtype_val ?_
    refine hval.symm ▸ ?_
    exact hp.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · obtain ⟨F, hF⟩ := hp.surjective G.1
    have hFi : ∀ i (m : Fin 1) (f : Z.2 i ⟶ N), F i = Sum.inr ⟨m, f⟩ →
        G.1 i = Sum.inr ⟨m, f ≫ j⟩ := fun i m f h => by
      rw [← hF]
      exact congrArg (componentComp j i) h
    refine ⟨⟨F, fun i m f _ => Surface.Hom.injective f, fun i i' m f f' hii' h h' => ?_⟩,
      Subtype.ext ((congrFun hval _).trans hF)⟩
    have hd := G.2.2 i i' m _ _ hii' (hFi i m f h) (hFi i' m f' h')
    rw [Fam.range_map_comp, Fam.range_map_comp] at hd
    exact Disjoint.of_image hd

/-- A functor on surfaces that is a left Kan extension from the disks takes an embedding whose
image contains the interior of its target to an equivalence. -/
theorem isInvertibleEdge_map_edge_of_interior_subset {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) (F : (Mfld2Op.{u} s).1 ⟶ V) (hF : F ≫ q = (Mfld2Op.{u} s).2)
    (hK : IsLeftKanExtendedFromDisk2.{u, v} s false q F) {N M : Surface.{u} s}
    [Small.{v} N] [Small.{v} M] (j : N ⟶ M)
    (hj : M.corners.interior M ⊆ Set.range (Surface.Hom.toContinuousMap j)) :
    IsInvertibleEdge ((Edge.mk (OperadicNerve.edge (singleHom j)) (OperadicNerve.δ_one_edge _)
      (OperadicNerve.δ_zero_edge _)).map F) := by
  refine OperadicNerve.isInvertibleEdge_map_edge_of_bijective F hF (Disk2Op.{u} s false)
    (singleHom j) (fun i => Option.some_ne_none _) (Mfld2Op.vertex N).2 (Mfld2Op.vertex M).2
    (fun Z hZ _ d => ?_) (hK N inferInstance) (hK M inferInstance)
  have hZi : ∀ i, ∀ x : Z.2 i, (Z.2 i).corners.IsInteriorPoint x := fun i x => by
    have h := hZ (𝟙 _)
    erw [Functor.map_id_apply] at h
    exact Surface.isInteriorPoint_of_isDiskUnion (h i) x
  let e := (isHomeomorph_comp_singleHom j hj hZi).homeomorph _
  have he : ∀ w t, Fam.simplexMap (sComp w (constSimplex (singleHom j) d)) t =
      e (Fam.simplexMap w t) := fun w t => by
    rw [Fam.simplexMap_sComp, Fam.simplexMap_constSimplex]
    rfl
  refine ⟨fun w w' h => Fam.simplexMap_injective (ContinuousMap.ext fun t => e.injective ?_),
    fun w => ?_⟩
  · rw [← he, ← he]
    exact congrArg (fun x => Fam.simplexMap x t) h
  · refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (Z ⟶ Fam.singleObj _ _ N)) d).symm
      ((e.symm : C(_, _)).comp (Fam.simplexMap w)), Fam.simplexMap_injective
        (ContinuousMap.ext fun t => ?_)⟩
    rw [he, Fam.simplexMap_toSSetObjEquiv_symm]
    exact e.apply_symm_apply _

end Mfld2Op

end FactorizationHomology
