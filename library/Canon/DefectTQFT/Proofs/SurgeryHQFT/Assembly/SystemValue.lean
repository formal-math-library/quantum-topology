/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ClosedInvariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Value
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Invariance
import Canon.Lemmas.HQFT.StateSum.HolonomyLoops
import Canon.Lemmas.HQFT.StateSum.Transfer

/-!
# Fillings of closed cobordisms have the values of glued systems

In a cobordism with empty bases the linear map of a filling is the value of every glued system with
the degrees of paths under the characteristic map, or under any map homotopic to it: the value of
the system is that of some triangulation, and the value of triangulations is the same on all.

## Main results

* `DefectTQFT.SurgeryHQFT.mapDegree_onEdges`: the degrees on edges.
* `DefectTQFT.SurgeryHQFT.edgeProduct_eq_one_of_isEmpty`: no edges on an empty base.
* `DefectTQFT.SurgeryHQFT.IsFillingValue.eq_of_isSystemValue`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open AbstractSimplicialComplex
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The degrees of a map on the edges of a triangulation are the edge degrees of the chosen paths
at its vertices, read backwards. -/
theorem mapDegree_onEdges (δ : ∀ z, Path x z) {M : Type} [TopologicalSpace M] (g : C(M, X))
    (T : TriangulationB M) :
    (mapDegree φ δ g).onEdges T = edgeDegree φ T g fun a => (δ (g (T.vertex a))).symm := by
  funext u v
  unfold PathDegree.onEdges edgeDegree
  by_cases h : {u, v} ∈ T.complex.faces
  · rw [dif_pos h, dif_pos h]
    refine congrArg (·⁻¹) (congrArg φ (concatMk_congr ?_))
    rw [closeUp, Path.symm_symm]
    exact (Path.Homotopic.trans_assoc _ _ _).symm
  · rw [dif_neg h, dif_neg h]

omit [Group G] in
/-- The product over the edges of a triangulation without points is one. -/
theorem edgeProduct_eq_one_of_isEmpty {k : Type*} [CommMonoid k] (d : G → k) {M : Type}
    [TopologicalSpace M] [IsEmpty M] (T : TriangulationB M)
    (h : Fin T.numVertices → Fin T.numVertices → G) : edgeProduct d T h = 1 := by
  have : IsEmpty (Fin T.numVertices) := ⟨fun u => IsEmpty.false (T.vertex u)⟩
  have : IsEmpty (T.Simplex 1) := ⟨fun s => isEmptyElim (s.vertex 0)⟩
  exact Fintype.prod_empty _

variable {M : Type} [TopologicalSpace M] (g : C(M, X))

/-- The gauged degrees on the edges are edge degrees. -/
theorem exists_paths_gauge_onEdges (δ : ∀ z, Path x z) (l : M → G) (T : TriangulationB M) :
    ∃ γ : ∀ a, Path (g (T.vertex a)) x,
      edgeDegree φ T g γ = ((mapDegree φ δ g).gauge l).onEdges T := by
  choose q hq using fun a => Quotient.exists_rep (φ.symm (l (T.vertex a))).unop.toPath
  have hq' : ∀ a, φ (FundamentalGroup.Concat.mk (q a)) = l (T.vertex a) := fun a =>
    (congrArg φ (congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e)) (hq a))).trans
      (φ.apply_symm_apply _)
  refine ⟨fun a => ((δ (g (T.vertex a))).symm).trans (q a), funext fun u => funext fun v => ?_⟩
  by_cases h : {u, v} ∈ T.complex.faces
  · have e := congrFun₂ (mapDegree_onEdges φ δ g T) u v
    rw [PathDegree.onEdges, dif_pos h, edgeDegree_of_mem φ T g _ h] at e
    rw [edgeDegree_of_mem φ T g _ h, PathDegree.onEdges, dif_pos h, holonomy_trans_loops,
      hq', hq', PathDegree.gauge_deg, mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev, e]
  · rw [edgeDegree_of_notMem φ T g _ h, PathDegree.onEdges, dif_neg h]

variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory} {N : NeutralBraiding A}
  {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {hθ : TensorCat.IsModular k θ} {D₀ : k}

/-- **The linear map of a filling of a closed cobordism is the value of every glued system** with
the degrees of paths under a map homotopic to the characteristic map, changed by any gauge. -/
theorem IsFillingValue.eq_of_isSystemValue (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hpillow : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c N hN hθ σ g hg)
    (hball₀₁ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {0, 1} g hg)
    (hball₁₄ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {1, 4} g hg)
    (hball₃₄ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {3, 4} g hg)
    (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M) [Nonempty W.toXCobordism.W]
    {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}
    {F : Filling W.toXCobordism a b}
    {v : Z.obj (markSurface φ c W.base₀ a) →ₗ[k] Z.obj (markSurface φ c W.base₁ b)}
    (hv : IsFillingValue φ c N hN Z.map F v) (δ : ∀ z, Path x z) (l : W.toXCobordism.W → G)
    {g' : C(W.toXCobordism.W, X)}
    (hg' : W.toXCobordism.charMap.Homotopic g')
    {T : TetraSystem (cobordismBordism W.toXCobordism).carrier
      ((𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier)}
    {g : Z.obj (markSurface φ c W.base₀ a) ⟶ Z.obj (markSurface φ c W.base₁ b)}
    (hg : IsSystemValue (V := cobordismBordism W.toXCobordism) c N hN Z.map W.weight
      ((mapDegree φ δ g').gauge l) T g) :
    v = g.hom := by
  have e₀ : IsEmpty W.toXCobordism.base₀.M := h₀
  have e₁ : IsEmpty W.toXCobordism.base₁.M := h₁
  have hbd : (𝓡∂ (2 + 1)).boundary W.toXCobordism.W = ∅ := by
    rw [← W.toXCobordism.range_union, Set.range_eq_empty, Set.range_eq_empty, Set.union_empty]
  have hinv := isChangeInvariant_triangulationValue (S := markSurface φ c W.base₀ a)
    (S' := markSurface φ c W.base₁ b) (V := cobordismBordism W.toXCobordism) Z hD₀ hdim hpillow
    hball₀₁ hball₁₄ hball₃₄ W.weight
  obtain ⟨S, ε, hmem⟩ := exists_triangulationValue_of_balls (S₀ := markSurface φ c W.base₀ a)
    (S₁ := markSurface φ c W.base₁ b) (V := cobordismBordism W.toXCobordism) Z hD₀ hdim hbd
    hpillow hball₀₁ hball₁₄ hball₃₄ hg
  have hε := hmem
  obtain ⟨hε, -⟩ := hε
  have : Nonempty (cobordismBordism W.toXCobordism).carrier := ‹Nonempty W.toXCobordism.W›
  obtain ⟨H⟩ := hg'
  obtain ⟨γ₀, hγ₀⟩ := exists_paths_gauge_onEdges φ g' δ l S
  let γ' : ∀ u, Path (W.toXCobordism.charMap (S.vertex u)) x := fun u =>
    (H.evalAt (S.vertex u)).trans (γ₀ u)
  have hdeg : edgeDegree φ S W.toXCobordism.charMap γ' =
      ((mapDegree φ δ g').gauge l).onEdges S := by
    refine Eq.trans ?_ hγ₀
    funext u w
    exact edgeDegree_trans_paths φ (fun m => H.evalAt m)
      (fun _ _ p => Path.Homotopic.map_trans_evalAt H p) S γ₀ u w
  have hval : triangulationValue (S := markSurface φ c W.base₀ a)
      (S' := markSurface φ c W.base₁ b) c N hN (cobordismBordism W.toXCobordism) Z.map W.weight
      S ε (edgeDegree φ S W.toXCobordism.charMap γ') =
    triangulationValue (S := markSurface φ c W.base₀ a)
      (S' := markSurface φ c W.base₁ b) c N hN (cobordismBordism W.toXCobordism) Z.map W.weight
      F.T F.sign (F.deg φ) :=
    IsChangeInvariant.eq_of_closed φ hinv hbd F.isOfClass F.isFundamentalCycle hε
      W.toXCobordism.charMap F.path γ'
  have hfill := isFillingValue_of_mem φ c N hN F (hval ▸ hdeg.symm ▸ hmem)
  have : IsEmpty W.base₀.toXManifold.M := h₀
  rw [edgeProduct_eq_one_of_isEmpty, one_smul] at hfill
  exact hv.eq φ c N hN Z.isGraphTQFT.1 hfill

end DefectTQFT.SurgeryHQFT

end
