/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours
import Canon.Lemmas.HQFT.DualSkeleton.Cobordism

/-!
# The state sum theory is the theory of state sums on skeletons

Turaev and Virelizier build the state sum HQFT of a spherical fusion category graded by a group from
state sums on skeletons of 3-manifolds.  On the skeletons dual to triangulations this is the theory
of `DefectTQFT.IsStateSumTheory`.

## Main definitions

* `DefectTQFT.skeletonSum`: the state sum on the skeleton dual to a triangulated cobordism.
* `DefectTQFT.IsTheoryOf`: the theory is made of given matrices of triangulated cobordisms.

## Main results

* `DefectTQFT.isStateSumTheory_iff_skeletonSum`: the two theories agree.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB HQFT HQFT.DualSkeleton
open ColouredRegions.ContractionVectors
open scoped Manifold TensorProduct

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : G → ℕ} (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y})

variable (X x) in
/-- Matrices of triangulated cobordisms with paths from the images of their vertices to `x`, between
the colourings of the two bases. -/
abbrev CobordismMatrices : Type _ :=
  ∀ ⦃W : XCobordism.{u} X x 2⦄ ⦃T₀ : TriangulationB W.xBase₀.M⦄ ⦃T₁ : TriangulationB W.xBase₁.M⦄
    (F : CobordismTriangulation W T₀ T₁) (_ : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (α₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (α₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G),
    Matrix (GradedColouring S T₁ α₁) (GradedColouring S T₀ α₀) k

open Classical in
/-- **The state sum on the skeleton dual to a triangulated cobordism** `F`, in the standard bases of
the multiplicity modules of the rims.  The skeleton has a ball round every vertex of `F`, a region
for every edge, a rim for every triangle and a vertex in every tetrahedron, and meets the bases in
their dual graphs.  A colouring `c` gives every region a simple object of the degree of the loop
that crosses it, and selects a vector on every rim; the graph on the sphere round a vertex has a
number at the vectors of its rims.  The two ends of a rim have dual bases, so the sum over `c`
contracts the graphs along the rims.  The balls and regions at the outgoing base have no weight. -/
def skeletonSum (hC : IsNonDegenerate C) (φ : FundamentalGroup.Concat X x ≃* G) :
    CobordismMatrices.{u} X x S := fun W _ T₁ F ε _ _ c₁ c₀ =>
  letI B (ℓ : F.T.complex.OrdEdge → Σ a, Fin (n a)) :
      ColouredRegions.ContractionVectors F.T.complex.1 k _ :=
    standard (colouredRegions (fun e => (S (ℓ e).1 (ℓ e).2 : C)) fun _ => false) F.T.complex.1 hC
  (categoryDim k fun i => (S 1 i : C))⁻¹ ^ (F.T.numVertices - T₁.numVertices) *
    ∑ᶠ (c : GradedColouring S F.T (edgeLabel (φ : _ →* G) F.T W.charMap ε))
      (_ : Restricts F.ι₀ c c₀ ∧ Restricts F.ι₁ c c₁)
      (m : F.T.complex.OrdTriangle → Fin (B fun e => c.1 e).card) (_ : ∀ t, (m t : ℕ) = c.2 t),
      (∏ᶠ (e) (_ : e ∉ Set.range F.isSubtriangulation₁.edge),
        scalarDim k (S (c.1 e).1.1 (c.1 e).1.2 : C)) *
        ∏ᶠ σ, (B fun e => c.1 e).linkGraphValue m σ
          (if σ.toFun ∈ F.T.signedOrderings F.sign then 1 else Equiv.swap 0 1)

variable {S}

/-- The theory `H` is **made of the matrices** `Z` of triangulated cobordisms, up to isomorphism.
The space of a triangulated surface is the image of the matrices of the cylinders over it, and the
map of a cobordism is the restriction of its matrix. -/
def IsTheoryOf (φ : FundamentalGroup.Concat X x ≃* G) (Z : CobordismMatrices.{u} X x S)
    (H : HQFT.{u} X x 2 k) : Prop :=
  ∃ e : ∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M), T.IsOfClass (𝓡 2) 1 →
      ∀ δ : ∀ v, Path (M.charMap (T.vertex v)) x, H.space M ≃ₗ[k]
        (⨆ (W : XCobordism.{u} X x 2) (Cy : M.Cylinder W)
          (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
            (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
          (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (_ : F.T.IsOfClass (𝓡∂ 3) 1)
          (_ : PathsExtend F.ι₀ δ ε) (_ : PathsExtend F.ι₁ δ ε),
          LinearMap.range (Z F ε (edgeLabel (φ : _ →* G) T M.charMap δ)
            (edgeLabel (φ : _ →* G) T M.charMap δ)).mulVecLin :
          Submodule k (GradedColouring S T (edgeLabel (φ : _ →* G) T M.charMap δ) → k)),
    (∀ (M N : XManifold.{u} X x 2) (f : M.XHomeomorph N) (T : TriangulationB M.M)
      (T' : TriangulationB N.M) (h : T.IsOfClass (𝓡 2) 1) (h' : T'.IsOfClass (𝓡 2) 1)
      (δ : ∀ v, Path (M.charMap (T.vertex v)) x) (δ' : ∀ v, Path (N.charMap (T'.vertex v)) x) (i),
      IsSubtriangulation f.toDiffeomorph T T' i → PathsExtend i δ δ' →
      ∀ a c, Restricts i c a → ∀ y : H.space M,
        (e N T' h' δ' (H.act f y)).1 c = (e M T h δ y).1 a) ∧
    (∀ (M N L : XManifold.{u} X x 2) (D : M.DisjointUnion N L) (T : TriangulationB M.M)
      (T' : TriangulationB N.M) (U : TriangulationB L.M) (h : T.IsOfClass (𝓡 2) 1)
      (h' : T'.IsOfClass (𝓡 2) 1) (hU : U.IsOfClass (𝓡 2) 1)
      (δ : ∀ v, Path (M.charMap (T.vertex v)) x) (δ' : ∀ v, Path (N.charMap (T'.vertex v)) x)
      (ε : ∀ v, Path (L.charMap (U.vertex v)) x) (i j),
      IsSubtriangulation D.i T U i → IsSubtriangulation D.j T' U j →
      PathsExtend i δ ε → PathsExtend j δ' ε →
      ∀ a b c, Restricts i c a → Restricts j c b → ∀ (y : H.space M) (z : H.space N),
        (e L U hU ε ((H.tensorIso D).symm (y ⊗ₜ z))).1 c =
          (e M T h δ y).1 a * (e N T' h' δ' z).1 b) ∧
    (∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M) (h : T.IsOfClass (𝓡 2) 1)
      (δ : ∀ v, Path (M.charMap (T.vertex v)) x) (hM : IsEmpty M.M) (y : H.space M) (c),
      (e M T h δ y).1 c = H.unitIso M hM y) ∧
    ∀ (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
      (T₁ : TriangulationB W.xBase₁.M) (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1)
      (δ₀ : ∀ v, Path (W.xBase₀.charMap (T₀.vertex v)) x)
      (δ₁ : ∀ v, Path (W.xBase₁.charMap (T₁.vertex v)) x)
      (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x),
      F.T.IsOfClass (𝓡∂ 3) 1 → PathsExtend F.ι₀ δ₀ ε → PathsExtend F.ι₁ δ₁ ε →
      ∀ y : H.space W.xBase₀,
        (e _ T₁ h₁ δ₁ (H.τ W y)).1 = (Z F ε _ _).mulVec (e _ T₀ h₀ δ₀ y).1

variable {γ : Grading G C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] in
variable (S) in
/-- The sum of the squared dimensions of the colours of degree one. -/
theorem colourDim_map_mk_one : colourDim k (fun j : Σ a, Fin (n a) => S j.1 j.2)
    ((Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩) =
      categoryDim k fun i => (S 1 i : C) := by
  let e (i : Fin (n 1)) : {j : Σ a, Fin (n a) //
      j ∈ (Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩} :=
    ⟨⟨1, i⟩, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  refine (finsum_eq_of_bijective e ⟨fun i j h => ?_, ?_⟩ fun i => rfl).symm
  · exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨j, hj⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    exact ⟨i, rfl⟩

/-- The state sum of a triangulated cobordism is that on the dual skeleton. -/
theorem gradedStateSum_eq_skeletonSum (hγ : γ.IsGFusion k)
    (hS : ∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C))
    (φ : FundamentalGroup.Concat X x ≃* G) {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (α₀ α₁) :
    F.gradedStateSum S φ ε α₀ α₁ = skeletonSum S hγ.isNonDegenerate φ F ε α₀ α₁ := by
  classical
  have hI := FurtherTheory.isGradedColours_of_isGFusion hγ hS
  ext c₁ c₀
  unfold CobordismTriangulation.gradedStateSum
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hπ : ∀ σ : F.T.complex.OrdTetrahedron,
        σ.toFun ∘ (if σ.toFun ∈ F.T.signedOrderings F.sign then 1 else Equiv.swap 0 1 :
          Equiv.Perm (Fin 4)) ∈ F.T.signedOrderings F.sign := fun σ => by
      split_ifs with hσ
      · exact hσ
      obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun σ
      have hv : σ.toFun = s.vertex := Finset.orderEmbOfFin_unique s.2.2 (fun i => by simp [hs])
        (Fin.strictMono_iff_lt_succ.2 fun i => by
          fin_cases i
          exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1])
      rw [TriangulationB.toFun_mem_signedOrderings_iff _ σ s hs] at hσ
      rw [hv, TriangulationB.vertex_comp_mem_signedOrderings_iff, Equiv.Perm.sign_swap (by decide)]
      exact ((Int.units_eq_one_or _).resolve_left hσ).symm
    have key := F.labelledStateSum_eq_skeletonSum (φ : FundamentalGroup.Concat X x →* G) ε
      (fun j : Σ a, Fin (n a) => S j.1 j.2)
      (fun a => (Finset.univ : Finset (Fin (n a))).map ⟨Sigma.mk a, sigma_mk_injective⟩) hI hπ c₁ c₀
    rw [colourDim_map_mk_one] at key
    exact key
  · refine (mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun c =>
      finsum_eq_if.trans (if_neg fun hc => h ⟨funext fun e => ?_, funext fun e => ?_⟩))).symm
    · exact inv_injective (FurtherNotions.label_eq_of_restricts hI hc.1 rfl)
    · exact inv_injective (FurtherNotions.label_eq_of_restricts hI hc.2 rfl)

/-- **The state sum theory is the theory of state sums on skeletons** of Turaev and Virelizier.

A surface with the dual graph of a triangulation has the sum, over the colourings of the graph by
simple objects, of the tensor products of the multiplicity modules of its vertices; these are the
functions on the colourings of `DefectTQFT.GradedColouring`, in the standard bases.  A cobordism
with a skeleton that ends in these graphs gives an operator, its state sum, and the theory gives the
surface the image of the operator of a cylinder and the cobordism the restriction of its operator.
The skeletons are those dual to `C¹` triangulations; that others give the same theory is a theorem
of the source.  As in `HQFT.isGradedStateSum_iff_skeletonSum` the spheres round the vertices are
oriented so that the source's sum is the one of the opposite orientation of the cobordism. -/
theorem isStateSumTheory_iff_skeletonSum (hγ : γ.IsGFusion k)
    (φ : FundamentalGroup.Concat X x ≃* G) (H : HQFT.{u} X x 2 k) :
    IsStateSumTheory S γ φ H ↔ IsEilenbergMacLaneOneB G X ∧
      categoryDim k (fun i => (S 1 i : C)) ≠ 0 ∧
      (∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C)) ∧
      IsTheoryOf φ (skeletonSum S hγ.isNonDegenerate φ) H := by
  have h : IsStateSumTheory S γ φ H ↔ IsEilenbergMacLaneOneB G X ∧ γ.IsGFusion k ∧
      categoryDim k (fun i => (S 1 i : C)) ≠ 0 ∧
      (∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C)) ∧
      IsTheoryOf φ (S := S) (fun _ _ _ F => F.gradedStateSum S φ) H := Iff.rfl
  rw [h, and_iff_right hγ]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hS => ?_
  rw [show (fun _ _ _ F => F.gradedStateSum S φ : CobordismMatrices.{u} X x S) =
    skeletonSum S hγ.isNonDegenerate φ from ?_]
  ext W T₀ T₁ F ε α₀ α₁ : 7
  exact gradedStateSum_eq_skeletonSum hγ hS φ F ε α₀ α₁

end DefectTQFT

end
