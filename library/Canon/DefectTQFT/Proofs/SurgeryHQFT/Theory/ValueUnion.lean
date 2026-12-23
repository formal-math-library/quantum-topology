/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.AmalgamEdges
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingPaste
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMapUnion
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Union
import Canon.Lemmas.HQFT.StateSum.Existence.UnionFilling

/-!
# Linear maps of disjoint unions of fillings

The system of a disjoint union of fillings consists of the systems of the pieces, and the factor
of its triangulation is the product of their factors; so its linear map is the tensor product of
theirs, read through the decompositions of the spaces of the ends.

## Main results

* `DefectTQFT.SurgeryHQFT.edgeProduct_disjoint`: products over the edges of two disjoint pieces.
* `DefectTQFT.SurgeryHQFT.exists_paste_union`: the system of a disjoint union of fillings.
* `DefectTQFT.SurgeryHQFT.IsFillingValue.union`: the linear map of a disjoint union.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open AbstractSimplicialComplex Function
open scoped Manifold ContDiff TensorProduct

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- **The edges of two disjoint pieces** are those of the pieces. -/
theorem edgeProduct_disjoint {G : Type w'} {k : Type w} [CommMonoid k] (d : G → k)
    {A A₀ A₁ : Type*} [TopologicalSpace A] [TopologicalSpace A₀] [TopologicalSpace A₁]
    {T : TriangulationB A} {T₀ : TriangulationB A₀} {T₁ : TriangulationB A₁}
    {g₀ : Fin T₀.numVertices → Fin T.numVertices} {g₁ : Fin T₁.numVertices → Fin T.numVertices}
    (hg₀ : StrictMono g₀) (hg₁ : StrictMono g₁) (hne : ∀ a b, g₀ a ≠ g₁ b)
    (hmem₀ : ∀ s ∈ T₀.faces, s.image g₀ ∈ T.faces) (hmem₁ : ∀ s ∈ T₁.faces, s.image g₁ ∈ T.faces)
    (hex : ∀ s ∈ T.faces,
      (∃ t ∈ T₀.faces, t.image g₀ = s) ∨ ∃ t ∈ T₁.faces, t.image g₁ = s)
    {D : Fin T.numVertices → Fin T.numVertices → G}
    {D₀ : Fin T₀.numVertices → Fin T₀.numVertices → G}
    {D₁ : Fin T₁.numVertices → Fin T₁.numVertices → G}
    (h₀ : ∀ u v, {u, v} ∈ T₀.faces → D (g₀ u) (g₀ v) = D₀ u v)
    (h₁ : ∀ u v, {u, v} ∈ T₁.faces → D (g₁ u) (g₁ v) = D₁ u v) :
    edgeProduct d T D = edgeProduct d T₀ D₀ * edgeProduct d T₁ D₁ := by
  choose e₀ he₀ hv₀ using exists_image_simplex (d := 1) hg₀.injective
    (fun u v huv _ => hg₀ huv) hmem₀
  choose e₁ he₁ hv₁ using exists_image_simplex (d := 1) hg₁.injective
    (fun u v huv _ => hg₁ huv) hmem₁
  let m : T₀.Simplex 1 ⊕ T₁.Simplex 1 → T.Simplex 1 := Sum.elim e₀ e₁
  have hm : Bijective m := by
    refine ⟨Injective.sumElim
        (fun s s' e => Subtype.ext (Finset.image_injective hg₀.injective
          ((he₀ s).symm.trans ((congrArg Subtype.val e).trans (he₀ s')))))
        (fun s s' e => Subtype.ext (Finset.image_injective hg₁.injective
          ((he₁ s).symm.trans ((congrArg Subtype.val e).trans (he₁ s'))))) fun s s' e => ?_,
      fun s => ?_⟩
    · exact hne (s.vertex 0) (s'.vertex 0) ((hv₀ s 0).symm.trans
        ((congrArg (fun z : T.Simplex 1 => z.vertex 0) e).trans (hv₁ s' 0)))
    · rcases hex _ s.2.1 with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
      · exact ⟨.inl ⟨t, ht, by
          rw [← Finset.card_image_of_injective _ hg₀.injective, e, s.2.2]⟩,
          Subtype.ext ((he₀ _).trans e)⟩
      · exact ⟨.inr ⟨t, ht, by
          rw [← Finset.card_image_of_injective _ hg₁.injective, e, s.2.2]⟩,
          Subtype.ext ((he₁ _).trans e)⟩
  refine (Fintype.prod_bijective m hm _ _ fun _ => rfl).symm.trans
    ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) ?_ ?_))
  · refine Finset.prod_congr rfl fun s _ => ?_
    show d (D ((e₀ s).vertex 1) ((e₀ s).vertex 0)) = _
    rw [hv₀, hv₀, h₀ _ _ (pair_vertex_mem s 1 0)]
  · refine Finset.prod_congr rfl fun s _ => ?_
    show d (D ((e₁ s).vertex 1) ((e₁ s).vertex 0)) = _
    rw [hv₁, hv₁, h₁ _ _ (pair_vertex_mem s 1 0)]

/-- A map that is a tensor product of two maps through two decompositions, and their scalar
multiples. -/
theorem comp_smul_eq_map_comp {k : Type w} [Field k] {P P₁ P₂ Q Q₁ Q₂ : Type*} [AddCommGroup P]
    [Module k P] [AddCommGroup P₁] [Module k P₁] [AddCommGroup P₂] [Module k P₂] [AddCommGroup Q]
    [Module k Q] [AddCommGroup Q₁] [Module k Q₁] [AddCommGroup Q₂] [Module k Q₂]
    (E₀ : P ≃ₗ[k] P₁ ⊗[k] P₂) (E₁ : Q ≃ₗ[k] Q₁ ⊗[k] Q₂) (f₁ : P₁ →ₗ[k] Q₁) (f₂ : P₂ →ₗ[k] Q₂)
    (g : P →ₗ[k] Q) {s s₁ s₂ : k} (hs : s = s₁ * s₂)
    (h : ∀ y, E₁.symm (TensorProduct.map f₁ f₂ y) = g (E₀.symm y)) :
    E₁.toLinearMap ∘ₗ (s • g) = TensorProduct.map (s₁ • f₁) (s₂ • f₂) ∘ₗ E₀.toLinearMap := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := E₀.symm.surjective z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, map_smul,
    LinearEquiv.apply_symm_apply, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    smul_smul, ← h, hs, mul_comm]

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

section Paste

variable {W₁ W₂ W : XCobordism.{0} X x 2} (D : W₁.DisjointUnion W₂ W)

/-- A piece of a disjoint union keeps the boundary points. -/
theorem mem_boundary_of_isLocalDiffeomorph {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) B] [IsManifold (𝓡∂ (2 + 1)) ∞ A]
    [IsManifold (𝓡∂ (2 + 1)) ∞ B] {f : A → B}
    (hf : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f) {p : A}
    (hp : f p ∈ (𝓡∂ (2 + 1)).boundary B) : p ∈ (𝓡∂ (2 + 1)).boundary A := by
  change (𝓡∂ (2 + 1)).IsBoundaryPoint _ at hp
  change (𝓡∂ (2 + 1)).IsBoundaryPoint p
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at hp ⊢
  exact fun h => hp (((hf p).isInteriorPoint_iff (by simp)).1 h)

variable {a₁ : Mark x W₁.xBase₀} {b₁ : Mark x W₁.xBase₁} {a₂ : Mark x W₂.xBase₀}
  {b₂ : Mark x W₂.xBase₁} (F₁ : Filling W₁ a₁ b₁) (F₂ : Filling W₂ a₂ b₂)

/-- **The system of a disjoint union of fillings** is made of the systems of the pieces. -/
theorem exists_paste_union :
    ∃ (h : TetraSystem.CanPaste (fillingSystem F₁) (fillingSystem F₂)
        ⟨D.i, D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous⟩
        ⟨D.j, D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous⟩ ((𝓡∂ 3).boundary W.W))
      (hL : (fillingLabelling φ F₁).AgreeAcross (fillingLabelling φ F₂) D.i D.j)
      (σ : Fin h.paste.card ≃ Fin (fillingSystem (F₁.union D F₂)).card),
      TetraSystem.IsReindex h.paste (fillingSystem (F₁.union D F₂)) σ ∧
        ∀ t, (fillingLabelling φ (F₁.union D F₂)).deg (σ t) =
          ((fillingLabelling φ F₁).paste h (fillingLabelling φ F₂) hL).deg t := by
  have hA : TriangulationB.IsAmalgam (F₁.union D F₂).T D.i D.j
      (fun v : Fin 0 => v.elim0) (fun v : Fin 0 => v.elim0)
      (Fin.castAdd F₂.T.numVertices) (Fin.natAdd F₁.T.numVertices) :=
    { strictMono₀ := Fin.strictMono_castAdd _
      strictMono₁ := Fin.strictMono_natAdd _
      comm := fun v => v.elim0
      cover := fun v => Fin.addCases (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) v
      inter := fun a b h => absurd h (TriangulationB.castAdd_ne_natAdd a b)
      card := rfl
      mem₀ := fun s hs => (F₁.T.mem_sum_faces F₂.T).2 (Or.inl ⟨s, hs, rfl⟩)
      mem₁ := fun s hs => (F₁.T.mem_sum_faces F₂.T).2 (Or.inr ⟨s, hs, rfl⟩)
      exists_mem := fun s hs => (F₁.T.mem_sum_faces F₂.T).1 hs
      apply₀ := F₁.unionT_apply_inl D F₂
      apply₁ := F₁.unionT_apply_inr D F₂ }
  refine exists_paste_fillingSystem φ (F := F₁.union D F₂)
    ⟨D.i, D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous⟩
    ⟨D.j, D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous⟩ hA D.injective_i D.injective_j
    (fun p q e => (Set.disjoint_left.1 D.isCompl_range.disjoint ⟨p, rfl⟩ ⟨q, e.symm⟩).elim)
    (fun _ => mem_boundary_of_isLocalDiffeomorph D.isLocalDiffeomorph_i)
    (fun _ => mem_boundary_of_isLocalDiffeomorph D.isLocalDiffeomorph_j)
    (fun s s' h => ?_) (fun s s' h => ?_)
    (fun _ _ h => F₁.deg_union_castAdd D F₂ φ h) fun _ _ h => F₁.deg_union_natAdd D F₂ φ h
  · obtain rfl : s' = s.sumInl (T₂ := F₂.T) :=
      Subtype.ext (h.trans (Finset.map_eq_image (Fin.castAddEmb F₂.T.numVertices) s.1).symm)
    exact F₁.union_sign_sumInl D F₂ s
  · obtain rfl : s' = s.sumInr (T₁ := F₁.T) :=
      Subtype.ext (h.trans (Finset.map_eq_image (Fin.natAddEmb F₁.T.numVertices) s.1).symm)
    exact F₁.union_sign_sumInr D F₂ s

end Paste

variable {φ} {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A]
  {γ : Grading G A} [RightRigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory}
  {N : NeutralBraiding A} {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ η) {W₁ W₂ W : WeightedXCobordism X x}
  {a₁ : Mark x W₁.base₀.toXManifold} {b₁ : Mark x W₁.base₁.toXManifold}
  {a₂ : Mark x W₂.base₀.toXManifold} {b₂ : Mark x W₂.base₁.toXManifold}

omit [MonoidalPreadditive A] [RightRigidCategory (γ.component 1).FullSubcategory] in
/-- The factor of a disjoint union of fillings is the product of their factors. -/
theorem valueScalar_union (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (F₁ : Filling W₁.toXCobordism a₁ b₁) (F₂ : Filling W₂.toXCobordism a₂ b₂) :
    valueScalar (k := k) φ c W (Mark.union (L := W.base₀.toXManifold) D.base₀ a₁ a₂)
        (F₁.union D F₂).T ((F₁.union D F₂).deg φ) =
      valueScalar (k := k) φ c W₁ a₁ F₁.T (F₁.deg φ) *
        valueScalar (k := k) φ c W₂ a₂ F₂.T (F₂.deg φ) := by
  have hT := edgeProduct_disjoint (colourDim (k := k) c) (T := (F₁.union D F₂).T)
    (g₀ := Fin.castAdd F₂.T.numVertices) (g₁ := Fin.natAdd F₁.T.numVertices)
    (Fin.strictMono_castAdd _) (Fin.strictMono_natAdd _) TriangulationB.castAdd_ne_natAdd
    (fun s hs => (F₁.T.mem_sum_faces F₂.T).2 (Or.inl ⟨s, hs, rfl⟩))
    (fun s hs => (F₁.T.mem_sum_faces F₂.T).2 (Or.inr ⟨s, hs, rfl⟩))
    (fun s hs => (F₁.T.mem_sum_faces F₂.T).1 hs)
    (fun _ _ h => F₁.deg_union_castAdd D F₂ φ h) fun _ _ h => F₁.deg_union_natAdd D F₂ φ h
  have ha := edgeProduct_disjoint (colourDim (k := k) c)
    (T := (Mark.union (L := W.base₀.toXManifold) D.base₀ a₁ a₂).T)
    (a₁.strictMono_unionInl D.base₀ a₂) (a₁.strictMono_unionInr D.base₀ a₂)
    (fun u v => TriangulationB.castAdd_ne_natAdd u v)
    (fun s hs => a₁.image_unionInl_mem D.base₀ a₂ hs)
    (fun s hs => a₁.image_unionInr_mem D.base₀ a₂ hs)
    (fun s hs => (a₁.mem_union_faces D.base₀ a₂).1 hs)
    (a₁.union_deg_inl D.base₀ a₂ φ) (a₁.union_deg_inr D.base₀ a₂ φ)
  unfold valueScalar
  erw [hT, ha, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

/-- **Disjoint union.**  The linear map of a disjoint union of fillings is the tensor product of
their linear maps. -/
theorem IsFillingValue.union
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (h₀ : IgnoresWeights map ∨ IsDirectSum W₁.base₀ W₂.base₀ W.base₀ D.base₀)
    (h₁ : IgnoresWeights map ∨ IsDirectSum W₁.base₁ W₂.base₁ W.base₁ D.base₁)
    (hw : IgnoresWeights map ∨ W.weight = W₁.weight + W₂.weight)
    {F₁ : Filling W₁.toXCobordism a₁ b₁} {F₂ : Filling W₂.toXCobordism a₂ b₂}
    {v₁ : obj (markSurface φ c W₁.base₀ a₁) →ₗ[k] obj (markSurface φ c W₁.base₁ b₁)}
    {v₂ : obj (markSurface φ c W₂.base₀ a₂) →ₗ[k] obj (markSurface φ c W₂.base₁ b₂)}
    {v : obj (markSurface φ c W.base₀ (Mark.union (L := W.base₀.toXManifold) D.base₀ a₁ a₂)) →ₗ[k]
      obj (markSurface φ c W.base₁ (Mark.union (L := W.base₁.toXManifold) D.base₁ b₁ b₂))}
    (hv₁ : IsFillingValue φ c N hN map F₁ v₁) (hv₂ : IsFillingValue φ c N hN map F₂ v₂)
    (hv : IsFillingValue φ c N hN map (F₁.union D F₂) v) :
    (markUnionEquiv (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ φ c b₁ b₂ hZ
        h₁).toLinearMap ∘ₗ v =
      TensorProduct.map v₁ v₂ ∘ₗ
        (markUnionEquiv (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ φ c a₁ a₂ hZ
          h₀).toLinearMap := by
  classical
  obtain ⟨g₁, hg₁, rfl⟩ := hv₁
  obtain ⟨g₂, hg₂, rfl⟩ := hv₂
  obtain ⟨g, hg, rfl⟩ := hv
  have hp := exists_paste_union φ D F₁ F₂
  have hscalar := valueScalar_union (k := k) (φ := φ) (c := c) D F₁ F₂
  generalize F₁.union D F₂ = F at hp hscalar hg ⊢
  obtain ⟨hP, hL, σ, hσ, hdeg⟩ := hp
  -- the maps of the systems
  have key := map_union hZ (S₁ := markSurface φ c W₁.base₀ a₁)
    (S₁' := markSurface φ c W₁.base₁ b₁) (S₂ := markSurface φ c W₂.base₀ a₂)
    (S₂' := markSurface φ c W₂.base₁ b₂)
    (S := markSurface φ c W.base₀ (Mark.union (L := W.base₀.toXManifold) D.base₀ a₁ a₂))
    (S' := markSurface φ c W.base₁ (Mark.union (L := W.base₁.toXManifold) D.base₁ b₁ b₂))
    (U₁ := cobordismBordism W₁.toXCobordism) (U₂ := cobordismBordism W₂.toXCobordism)
    (V := cobordismBordism W.toXCobordism)
    (isOriented_filling F₁) (fun e he => exists_germ_filling F₁ he)
    (marksMatch_fillingData φ c N hN W₁ F₁) (isOriented_filling F₂)
    (fun e he => exists_germ_filling F₂ he) (marksMatch_fillingData φ c N hN W₂ F₂)
    (unionDiffeo (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀)
    (preserves_unionDiffeo (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀)
    (image_marks_unionDiffeo (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ φ c a₁ a₂)
    (h₀.imp_right (keepsLagrangian_unionDiffeo (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀)
      D.base₀ φ c a₁ a₂))
    (unionDiffeo (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁)
    (preserves_unionDiffeo (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁)
    (image_marks_unionDiffeo (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ φ c b₁ b₂)
    (h₁.imp_right (keepsLagrangian_unionDiffeo (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁)
      D.base₁ φ c b₁ b₂)) hP
    (fun p q e => Set.disjoint_left.1 D.isCompl_range.disjoint ⟨p, rfl⟩ ⟨q, e.symm⟩)
    (fun m => (congrArg D.i (cobordismBordism_inCollar _ m)).trans
      ((D.incl₀_i m).trans ((cobordismBordism_inCollar W.toXCobordism _).symm.trans
        (congrArg _ (congrArg _ (unionDiffeo_inl (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀)
          D.base₀ m).symm)))))
    (fun m => (congrArg D.j (cobordismBordism_inCollar _ m)).trans
      ((D.incl₀_j m).trans ((cobordismBordism_inCollar W.toXCobordism _).symm.trans
        (congrArg _ (congrArg _ (unionDiffeo_inr (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀)
          D.base₀ m).symm)))))
    (fun m => (congrArg D.i (cobordismBordism_outCollar _ m)).trans
      ((D.incl₁_i m).trans ((cobordismBordism_outCollar W.toXCobordism _).symm.trans
        (congrArg _ (congrArg _ (unionDiffeo_inl (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁)
          D.base₁ m).symm)))))
    (fun m => (congrArg D.j (cobordismBordism_outCollar _ m)).trans
      ((D.incl₁_j m).trans ((cobordismBordism_outCollar W.toXCobordism _).symm.trans
        (congrArg _ (congrArg _ (unionDiffeo_inr (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁)
          D.base₁ m).symm)))))
    hσ (hL.obj_eq c N hN)
    (fun e => (Labelling.obj_data_eq c N hN hdeg e).trans
      (congrArg (fun d' => TetraSystem.DualData.obj d' e) (Labelling.data_paste c N hN hP _ _ hL)))
    (fun t => (Labelling.coupon_data_eq c N hN hσ hdeg t).trans
      (congrArg (fun d' => Arrow.mk (TetraSystem.DualData.coupon d' t))
        (Labelling.data_paste c N hN hP _ _ hL)))
    (n₁ := W₁.weight) (n₂ := W₂.weight) (n := W.weight) hw hg₁ hg₂ hg
  exact comp_smul_eq_map_comp _ _ _ _ _ hscalar fun y => LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom key) y

end DefectTQFT.SurgeryHQFT

end
