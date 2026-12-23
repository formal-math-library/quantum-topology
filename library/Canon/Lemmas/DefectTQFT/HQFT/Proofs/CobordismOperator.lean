/-
The operator of the polytope decompositions of a triangulated cobordism is its state sum.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Completion
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.DefectTQFT.HQFT.OtherBases
import Canon.Lemmas.DefectTQFT.RenumberedEnds
import Canon.Lemmas.DefectTQFT.TuraevViro.SphericalFusion
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.Manifold
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.PairCobordism
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.PolytopeOperator

/-!
# The state sum of a triangulated cobordism and Balsam and Kirillov's operator

Balsam and Kirillov attach an operator to every polytope decomposition of a cobordism.  Here the
decompositions are triangulations and the operator is a matrix, the state sum.  It is the matrix of
the operator of the triangulation, and so of every polytope decomposition that their moves inside
the cobordism make of it.

## Main definitions

* `DefectTQFT.CobordismTriangulation.sortEnds`: the vertices of the ends in the order of those of
  the cobordism.
* `DefectTQFT.CobordismTriangulation.endColouring`: the colourings of an end with this order.

## Main results

* `DefectTQFT.CobordismTriangulation.exists_relativeComplex`: the cell decomposition of a
  triangulated cobordism.
* `DefectTQFT.CobordismTriangulation.exists_isOperator_iff_toMatrix_eq`: the state sum is the matrix
  of Balsam and Kirillov's operator.
-/

open HQFT HQFT.StateSum PreAbstractSimplicialComplex TuraevViro
open scoped Manifold

universe u v' w v₁ u₁

noncomputable section

namespace DefectTQFT.CobordismTriangulation

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
  (F : CobordismTriangulation W T₀ T₁) (hF : F.T.IsOfClass (𝓡∂ 3) 1) (h₀ : T₀.IsOfClass (𝓡 2) 1)
  (h₁ : T₁.IsOfClass (𝓡 2) 1)

/-- The triangulated cobordism over a point, as a filling between marked surfaces. -/
def toFilling : Filling (W.map (ContinuousMap.const X PUnit.unit.{1}) rfl)
    (⟨T₀, h₀, fun _ => .refl _⟩ : Mark PUnit.unit _) ⟨T₁, h₁, fun _ => .refl _⟩ where
  T := F.T
  isOfClass := hF
  sign := F.sign
  isFundamentalCycle := F.isFundamentalCycle
  ι₀ := F.ι₀
  ι₁ := F.ι₁
  injective₀ := F.isSubtriangulation₀.injective
  injective₁ := F.isSubtriangulation₁.injective
  lt₀ := F.isSubtriangulation₀.lt
  lt₁ := F.isSubtriangulation₁.lt
  mem₀ := F.isSubtriangulation₀.mem
  mem₁ := F.isSubtriangulation₁.mem
  apply₀ := F.isSubtriangulation₀.apply
  apply₁ := F.isSubtriangulation₁.apply
  path _ := .refl _
  path₀ _ := ⟨rfl, .refl _⟩
  path₁ _ := ⟨rfl, .refl _⟩

include hF h₀ h₁ in
/-- **A triangulated cobordism is a relative complex**: the two bases, oriented as its boundary, are
cell decompositions of closed surfaces without discs. -/
theorem exists_relativeComplex (hι₀ : StrictMono F.ι₀) (hι₁ : StrictMono F.ι₁) :
    ∃ (P₀ : Set (Fin 3 → Fin T₀.numVertices)) (P₁ : Set (Fin 3 → Fin T₁.numVertices))
      (S₀ : DiscClosure T₀.complex.toPreAbstractSimplicialComplex P₀ Empty.elim)
      (S₁ : DiscClosure T₁.complex.toPreAbstractSimplicialComplex P₁ Empty.elim)
      (R : RelativeComplex S₀ S₁ F.T.complex.toPreAbstractSimplicialComplex
        (F.T.signedOrderings F.sign)), R.source = F.ι₀ ∧ R.target = F.ι₁ := by
  let F' := F.toFilling hF h₀ h₁
  have hM := ShortProofs.TuraevViroExtended.isCombinatorialManifoldWithBoundary_onFinsupp
    (L := F.T.complex) (TriangulationB.isTopologicalManifoldWithBoundary_three.of_homeomorph
      F.T.toHomeomorph.symm)
  refine TuraevViro.exists_relativeComplex hι₀ hι₁ (fun a b => F'.ι₀_ne_ι₁ a b) ?_ ?_
    F'.isManifoldPair ?_ F.T.singleton_mem hM _ _
  · intro a
    obtain ⟨_, ⟨s, hs, rfl⟩ | ⟨s, -, rfl⟩, hvt, h3⟩ :=
      F'.exists_triangle_of_vertex_mem_boundary (F'.vertex_mem_boundary (.inl ⟨a, rfl⟩))
    · obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hvt
      rw [Finset.card_image_of_injective _ F'.injective₀] at h3
      exact T₀.isCircle_link_singleton hs h3 (F'.injective₀ hba ▸ hb)
    · obtain ⟨b, -, hba⟩ := Finset.mem_image.1 hvt
      exact absurd hba.symm (F'.ι₀_ne_ι₁ a b)
  · intro a
    obtain ⟨_, ⟨s, -, rfl⟩ | ⟨s, hs, rfl⟩, hvt, h3⟩ :=
      F'.exists_triangle_of_vertex_mem_boundary (F'.vertex_mem_boundary (.inr ⟨a, rfl⟩))
    · obtain ⟨b, -, hba⟩ := Finset.mem_image.1 hvt
      exact absurd hba (F'.ι₀_ne_ι₁ b a)
    · obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hvt
      rw [Finset.card_image_of_injective _ F'.injective₁] at h3
      exact T₁.isCircle_link_singleton hs h3 (F'.injective₁ hba ▸ hb)
  · exact TriangulationB.isOrientation_signedOrderings _
      (fun _ hs => F.T.card_le_four_of_chartedSpace hs) fun _ _ _ _ hne h => F'.sign_cancel hne h

/-- The matrix of a linear map in renumbered bases. -/
theorem toMatrix_reindex_apply {R M N I I' J J' : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [Fintype I] [DecidableEq I] [Finite J] [Fintype I']
    [DecidableEq I'] [Finite J'] (b : Module.Basis I R M) (b' : Module.Basis J R N) (ρ : I ≃ I')
    (ρ' : J ≃ J') (f : M →ₗ[R] N) (i : I) (j : J) :
    LinearMap.toMatrix (b.reindex ρ) (b'.reindex ρ') f (ρ' j) (ρ i) =
      LinearMap.toMatrix b b' f j i := by
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

section StateSum

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {N : ℕ} (σ : Fin N ≃ SimpleClass C)

/-- The representatives of the simple objects are colours without a grading. -/
theorem isGradedColours_label :
    FurtherTheory.IsGradedColours k (fun j => label k (σ j)) fun _ : Unit => Finset.univ := by
  have : IsSphericalFusion k C := { toIsFusion := ‹_›, toIsSpherical := ‹_› }
  refine FurtherTheory.isGradedColours_of_existsUnique Unit
    (IsSphericalFusion.isFiniteSemisimpleSpherical k).1 fun X hX => ?_
  obtain ⟨s, ⟨e⟩⟩ := TensorCat.SimpleClass.exists_nonempty_iso_out X
    ((isSimpleObject_iff_simple_of_isSemisimple k X).1 hX)
  obtain ⟨j, rfl⟩ := σ.surjective s
  exact ⟨j, ⟨e⟩, fun i ⟨e'⟩ => σ.injective
    (TensorCat.SimpleClass.eq_of_nonempty_out_iso ⟨e'.symm ≪≫ e⟩)⟩

/-- The state sum of a triangulated cobordism is the relative one. -/
theorem stateSum_eq_relativeStateSum : F.stateSum (fun j => label k (σ j)) =
    relativeStateSum k (fun j => label k (σ j)) Finset.univ
      F.T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
      (F.T.signedOrderings F.sign)ᶜ T₀.complex.toPreAbstractSimplicialComplex
      (fun _ => Finset.univ) F.ι₀ T₁.complex.toPreAbstractSimplicialComplex
      (fun _ => Finset.univ) F.ι₁ := by
  have hmem : ∀ τ : F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      τ.toFun ∈ (F.T.signedOrderings F.sign)ᶜ ↔
        τ.toFun ∈ F.T.signedOrderings fun s => -F.sign s := fun τ => by
    obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun τ
    rw [Set.mem_compl_iff, TriangulationB.toFun_mem_signedOrderings_iff _ τ s hs,
      TriangulationB.toFun_mem_signedOrderings_iff _ τ s hs]
    obtain h | h := Int.units_eq_one_or (F.sign s) <;> simp [h]
  rw [FurtherTheory.stateSum_eq_fusionStateSum,
    FurtherTheory.fusionStateSum_eq (isGradedColours_label k σ)]
  ext c₁ c₀
  classical
  refine congrArg _ (Finset.sum_congr rfl fun c _ => if_congr Iff.rfl (congrArg (· * _)
    (finprod_congr fun τ => ?_)) rfl)
  by_cases h : τ.toFun ∈ (F.T.signedOrderings F.sign)ᶜ
  · exact (if_pos ((hmem τ).1 h)).trans (if_pos h).symm
  · exact (if_neg fun h' => h ((hmem τ).2 h')).trans (if_neg h).symm

/-- The triangulated cobordism with the vertices of its ends in the order of the cobordism. -/
def sortEnds : CobordismTriangulation W (T₀.reindex (endOrder F.ι₀))
    (T₁.reindex (endOrder F.ι₁)) where
  T := F.T
  sign := F.sign
  isFundamentalCycle := F.isFundamentalCycle
  ι₀ := F.ι₀ ∘ (endOrder F.ι₀).symm
  ι₁ := F.ι₁ ∘ (endOrder F.ι₁).symm
  isSubtriangulation₀ :=
    ⟨F.isSubtriangulation₀.injective.comp (endOrder F.ι₀).symm.injective, fun _ _ h _ =>
      strictMono_comp_endOrder_symm F.isSubtriangulation₀.injective h, fun _ =>
      F.isSubtriangulation₀.image_mem_endOrder, F.isSubtriangulation₀.apply_endOrder⟩
  isSubtriangulation₁ :=
    ⟨F.isSubtriangulation₁.injective.comp (endOrder F.ι₁).symm.injective, fun _ _ h _ =>
      strictMono_comp_endOrder_symm F.isSubtriangulation₁.injective h, fun _ =>
      F.isSubtriangulation₁.image_mem_endOrder, F.isSubtriangulation₁.apply_endOrder⟩

/-- The colourings of an end do not depend on the numbering of its vertices. -/
def endColouring {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    {T' : TriangulationB Y} {T : TriangulationB Z} {ι : Fin T'.numVertices → Fin T.numVertices}
    (h : IsSubtriangulation f T' T ι) :
    ClassColouring k σ (T'.reindex (endOrder ι)).complex.toPreAbstractSimplicialComplex ≃
      ClassColouring k σ T'.complex.toPreAbstractSimplicialComplex :=
  Colouring.rename (π := endOrder ι) h.endOrder_lt (fun s => by
    rw [Finset.map_eq_image]
    exact TriangulationB.image_mem_reindex_faces_iff s) k (fun j => label k (σ j)) Finset.univ

theorem stateSum_endColouring (c₁ c₀) :
    F.stateSum (fun j => label k (σ j)) (endColouring k σ F.isSubtriangulation₁ c₁)
        (endColouring k σ F.isSubtriangulation₀ c₀) =
      F.sortEnds.stateSum (fun j => label k (σ j)) c₁ c₀ := by
  rw [stateSum_eq_relativeStateSum, stateSum_eq_relativeStateSum]
  exact relativeStateSum_rename k _ _ _ _ _ _ _ _ _
    (ι₀ := F.ι₀) (ι₀' := F.sortEnds.ι₀) (ι₁ := F.ι₁) (ι₁' := F.sortEnds.ι₁)
    (fun a => congrArg F.ι₀ ((endOrder F.ι₀).symm_apply_apply a))
    (fun a => congrArg F.ι₁ ((endOrder F.ι₁).symm_apply_apply a)) c₁ c₀

include hF h₀ h₁ in
/-- **The state sum of a triangulated cobordism is Balsam and Kirillov's operator.**  The
triangulation is a decomposition into cells between those of the two ends.  A linear map is the
operator of a polytope decomposition that the moves inside the cobordism make of it exactly when the
state sum is its matrix, in the bases of the state spaces that the colourings of the ends form. -/
theorem exists_isOperator_iff_toMatrix_eq [CharZero k]
    [DecidableEq (ClassColouring k σ T₀.complex.toPreAbstractSimplicialComplex)]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}) :
    ∃ (P₀ : Set (Fin 3 → Fin T₀.numVertices)) (P₁ : Set (Fin 3 → Fin T₁.numVertices))
      (S₀ : DiscClosure (T₀.reindex (endOrder F.ι₀)).complex.toPreAbstractSimplicialComplex P₀
        Empty.elim)
      (S₁ : DiscClosure (T₁.reindex (endOrder F.ι₁)).complex.toPreAbstractSimplicialComplex P₁
        Empty.elim)
      (R : RelativeComplex S₀ S₁ F.T.complex.toPreAbstractSimplicialComplex
        (F.T.signedOrderings F.sign)),
      R.source = F.ι₀ ∘ (endOrder F.ι₀).symm ∧ R.target = F.ι₁ ∘ (endOrder F.ι₁).symm ∧
        ∀ W' f, Relation.EqvGen (fun W W' => W.IsErasure W' ∨ W.IsRenaming W') R.toCobordism W' →
          (W'.IsOperator k ⟨r.1, r.2.1, r.2.2.1⟩ Dg f ↔
            LinearMap.toMatrix
              ((S₀.surfaceBasis k r Dg σ).reindex (endColouring k σ F.isSubtriangulation₀))
              ((S₁.surfaceBasis k r Dg σ).reindex (endColouring k σ F.isSubtriangulation₁)) f =
                F.stateSum fun j => label k (σ j)) := by
  obtain ⟨P₀, P₁, S₀, S₁, R, hs, ht⟩ := F.sortEnds.exists_relativeComplex hF (h₀.reindex _)
    (h₁.reindex _) (strictMono_comp_endOrder_symm F.isSubtriangulation₀.injective)
    (strictMono_comp_endOrder_symm F.isSubtriangulation₁.injective)
  classical
  refine ⟨P₀, P₁, S₀, S₁, R, hs, ht, fun W' f hW =>
    (R.isOperator_iff_toMatrix_eq k σ hW).trans ?_⟩
  have h := F.sortEnds.stateSum_eq_relativeStateSum k σ
  rw [← hs, ← ht] at h
  rw [← h, ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine (endColouring k σ F.isSubtriangulation₁).forall_congr fun c₁ =>
    (endColouring k σ F.isSubtriangulation₀).forall_congr fun c₀ => ?_
  rw [F.stateSum_endColouring k σ]
  exact Iff.of_eq (congrArg (· = _) (toMatrix_reindex_apply _ _ _ _ f c₀ c₁).symm)

end StateSum

end DefectTQFT.CobordismTriangulation
