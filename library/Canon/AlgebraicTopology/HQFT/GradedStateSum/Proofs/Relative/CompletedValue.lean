/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.CompletedSum
import Canon.Lemmas.SimplicialComplex.CollarEmbedding
import Canon.Lemmas.StateSum.Graded.GhostCone

/-!
# The completed sum over the complex of a filling

For the complex of a filling at the top, carried by itself, the normalised sum on the completion
is the sum on the complex between the collars of the bases, with one inverse dimension of the
neutral component for the new vertex, for each vertex of the bases, for each vertex of the filling
and for each centre of a simplex of a base.

## Main results

* `HQFT.StateSum.ncard_vertices_collaredCompletion`: the vertices of a completion.
* `HQFT.StateSum.Filling.completedSum_eq`: the sum.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.CollarVertex
open StateSum (gaugeDeg)

universe u w w' v₁ u₁ v'

noncomputable section

namespace PreAbstractSimplicialComplex

variable {U V W : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq W]
  {L : PreAbstractSimplicialComplex U} {A : PreAbstractSimplicialComplex V}
  {car : V → Finset W} {ι : U → W}

/-- The vertices of a cone cylinder: those of the top, those of the bottom and the centres of the
simplices of the bottom. -/
theorem vertices_collared : (collared L A car ι).vertices =
    top '' A.vertices ∪ bottom '' L.vertices ∪ centre '' {σ | σ.1 ∈ L.faces} := by
  ext a
  have htp : ∀ v : V, topPart ({top v} : Finset (CollarVertex U V)) = {v} := fun v => by
    ext; simp
  have hbt : ∀ u : U, bottomPart ({bottom u} : Finset (CollarVertex U V)) = {u} := fun u => by
    ext; simp
  have hct : ∀ σ, centrePart ({centre σ} : Finset (CollarVertex U V)) = {σ} := fun σ => by
    ext; simp
  constructor
  · intro h
    obtain ⟨-, hT, ⟨hB, hC⟩ | ⟨hC, hB, -, -⟩⟩ := mem_collared.1 h
    · rcases a with v | u | σ
      · exact Or.inl (Or.inl ⟨v, show {v} ∈ A.faces by simpa [htp] using hT, rfl⟩)
      · simp [hbt] at hB
      · simp [hct] at hC
    · rcases a with v | u | σ
      · exact Or.inl (Or.inl ⟨v, show {v} ∈ A.faces by simpa [htp] using hT, rfl⟩)
      · exact Or.inl (Or.inr ⟨u, show {u} ∈ L.faces from (by simpa [hbt] using hB : _ ∧ _).2, rfl⟩)
      · exact Or.inr ⟨σ, (hC σ (by simp)).1, rfl⟩
  · rintro ((⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨σ, hσ, rfl⟩)
    · exact Or.inl ⟨{v}, hv, Finset.image_singleton _ _⟩
    · have h0 : topPart ({bottom u} : Finset (CollarVertex U V)) = ∅ := by ext; simp
      refine mem_collared.2 ⟨Finset.singleton_nonempty _, Or.inl h0, Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩,
        ?_, ?_⟩⟩
      · simp
      · simp [h0]
      · rw [hbt]
        exact hu
      · simp [h0]
      · simp
    · have h0 : topPart ({centre σ} : Finset (CollarVertex U V)) = ∅ := by ext; simp
      refine mem_collared.2 ⟨Finset.singleton_nonempty _, Or.inl h0, Or.inr ⟨?_, Or.inl ?_,
        ?_, ?_⟩⟩
      · rw [hct]
        simpa using hσ
      · ext; simp
      · simp [h0]
      · intro τ _
        exact ⟨fun u hu => by simp at hu, by simp [h0]⟩

/-- The number of vertices of a completion: the new vertex, the vertices of the top and of the
bottom and the simplices of the bottom. -/
theorem ncard_vertices_collaredCompletion [Finite U] [Finite V] :
    (collaredCompletion L A car ι).vertices.ncard =
      1 + A.vertices.ncard + L.vertices.ncard + L.faces.ncard := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have : Fintype V := Fintype.ofFinite V
  have hv : (collaredCompletion L A car ι).vertices =
      insert ⊤ (((↑) : CollarVertex U V → WithTop (CollarVertex U V)) ''
        (collared L A car ι).vertices) := by
    ext a
    induction a with
    | top =>
      simp only [Set.mem_insert_iff, true_or, iff_true]
      exact ⟨Finset.singleton_nonempty _, Or.inr ⟨∅, Or.inl rfl, by simp⟩⟩
    | coe a =>
      simp only [Set.mem_insert_iff, WithTop.coe_ne_top, false_or,
        WithTop.coe_injective.mem_set_image]
      have := mem_collaredCompletion_image (L := L) (A := A) (car := car) (ι := ι) (r := {a})
      rwa [Finset.image_singleton] at this
  have hc : (centre '' {σ : {σ : Finset U // σ.Nonempty} | σ.1 ∈ L.faces} :
      Set (CollarVertex U V)).ncard = L.faces.ncard := by
    rw [Set.ncard_image_of_injective _ centre_injective,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine congrArg Set.ncard (Set.ext fun s => ⟨?_, fun hs =>
      ⟨⟨s, (L.isRelLowerSet_faces hs).1⟩, hs, rfl⟩⟩)
    rintro ⟨σ, hσ, rfl⟩
    exact hσ
  rw [hv, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ WithTop.coe_injective, vertices_collared,
    Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ top_injective, Set.ncard_image_of_injective _ bottom_injective,
    hc]
  · omega
  · rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨u, -, hu⟩
    cases hu
  · rw [Set.disjoint_left]
    rintro _ (⟨v, -, rfl⟩ | ⟨u, -, rfl⟩) ⟨σ, -, hσ⟩ <;> cases hσ

end PreAbstractSimplicialComplex

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}

/-- An increasing code is a code of a completion. -/
theorem IsCollarCode.of_strictMono {U V : Type*} [LinearOrder U] [LinearOrder V]
    {κ : WithTop (CollarVertex U V) → ℕ} (hκ : StrictMono κ) : IsCollarCode κ where
  injective := hκ.injective
  bottom_lt _ _ h := hκ (WithTop.coe_lt_coe.2 (bottom_lt_bottom.2 h))
  lt_top _ := hκ (WithTop.coe_lt_top _)

section Bases

variable {M₀ M₁ : XManifold.{u} X x 2} (m₀ : Mark x M₀) (m₁ : Mark x M₁)

/-- The vertices of the union of two marks are all vertices of the two. -/
theorem vertices_baseUnion : (baseUnion m₀ m₁).vertices = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  obtain ⟨s, rfl⟩ := toLex.surjective a
  rcases s with u | u
  · exact Or.inl ⟨{u}, m₀.T.complex.singleton_mem u, Finset.image_singleton _ _⟩
  · exact Or.inr ⟨{u}, m₁.T.complex.singleton_mem u, Finset.image_singleton _ _⟩

/-- The simplices of the union of two marks are those of the one and those of the other. -/
theorem ncard_faces_baseUnion : (baseUnion m₀ m₁).faces.ncard =
    m₀.T.complex.faces.ncard + m₁.T.complex.faces.ncard := by
  classical
  have hl : Function.Injective fun u : Fin m₀.T.numVertices =>
      (toLex (Sum.inl u) : BaseVertex m₀ m₁) := toLex.injective.comp Sum.inl_injective
  have hr : Function.Injective fun u : Fin m₁.T.numVertices =>
      (toLex (Sum.inr u) : BaseVertex m₀ m₁) := toLex.injective.comp Sum.inr_injective
  rw [show (baseUnion m₀ m₁).faces =
      (Finset.image fun u : Fin m₀.T.numVertices => (toLex (Sum.inl u) : BaseVertex m₀ m₁)) ''
          m₀.T.complex.faces ∪
        (Finset.image fun u : Fin m₁.T.numVertices => (toLex (Sum.inr u) : BaseVertex m₀ m₁)) ''
          m₁.T.complex.faces from rfl,
    Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Finset.image_injective hl),
    Set.ncard_image_of_injective _ (Finset.image_injective hr)]
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, -, ht⟩
  obtain ⟨u, hu⟩ := m₀.T.nonempty_of_mem s hs
  have : (toLex (Sum.inl u) : BaseVertex m₀ m₁) ∈ t.image fun v => toLex (Sum.inr v) :=
    ht ▸ Finset.mem_image_of_mem _ hu
  simp at this

end Bases

namespace Filling

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) (F : Filling W m₀ m₁)

/-- **The completed sum over the complex of a filling**, carried by itself, is the sum on the
complex between the collars, for a gauge trivial on the bases and orderings that agree on it. -/
theorem completedSum_eq {κ : WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)) → ℕ}
    (hκ : StrictMono κ) (h : Fin F.T.numVertices → Fin F.T.numVertices → G)
    {l : Fin F.T.numVertices → G} (hl : ∀ u, l (F.baseMap u) = 1)
    {P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)))}
    {Pc : Set (Fin 4 → CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices))}
    (hP : ∀ v, Finset.univ.image v ∈ F.collaredComplex.faces → ((↑) ∘ v ∈ P ↔ v ∈ Pc))
    (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) :
    completedSum φ R F.baseMap h id singleton κ c₀ c₁
        F.T.complex.toPreAbstractSimplicialComplex l P =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ (1 + m₀.T.numVertices) *
        ((PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ (F.T.numVertices + m₁.T.numVertices +
            m₀.T.complex.faces.ncard + m₁.T.complex.faces.ncard) *
          _root_.StateSum.positionalSum R.gp R.gn ∅
            (fun a b => collaredEdgeWeight m₀ m₁ φ R c₀ c₁ a b
              (gaugeDeg l h (project F.baseMap a) (project F.baseMap b)))
            (collaredTriangleWeight m₀ m₁ φ R c₀ c₁) F.collaredComplex Pc) := by
  classical
  have hc : IsCollarCode κ := .of_strictMono hκ
  have hdeg : ∀ a b, liftDeg F.baseMap h id l a b =
      gaugeDeg l h (project F.baseMap a) (project F.baseMap b) := by
    have hg : ∀ a : CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices),
        topGauge l a = l (project F.baseMap a) := fun a => by
      cases a <;> simp [topGauge, project, hl]
    intro a b
    cases a <;> cases b <;> simp [liftDeg, gaugeDeg, hg, mapTop, project]
  have hn : (collaredCompletion (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex
      singleton F.baseMap).vertices.ncard = 1 + m₀.T.numVertices + (F.T.numVertices +
        m₁.T.numVertices + m₀.T.complex.faces.ncard + m₁.T.complex.faces.ncard) := by
    rw [ncard_vertices_collaredCompletion, vertices_baseUnion, ncard_faces_baseUnion,
      show F.T.complex.toPreAbstractSimplicialComplex.vertices = Set.univ from
        Set.eq_univ_of_forall fun v => F.T.complex.singleton_mem v]
    simp [Set.ncard_univ]
    omega
  let f : CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices) → ℕ := fun a => κ a
  have hf : IsOrdEmbedding f F.collaredComplex (F.collaredComplex.map f) :=
    { injective := fun a b e => WithTop.coe_injective (hκ.injective e)
      lt := fun a b e _ => hκ (WithTop.coe_lt_coe.2 e)
      mem := fun s hs => mem_faces_map.2 ⟨s, hs, rfl⟩ }
  have hfin : (F.collaredComplex.map f).faces.Finite :=
    ((Set.toFinite F.collaredComplex.faces).image (Finset.image f)).subset fun s hs => by
      obtain ⟨t, ht, rfl⟩ := mem_faces_map.1 hs
      exact ⟨t, ht, rfl⟩
  rw [completedSum, hn, pow_add, mul_assoc]
  rcases isEmpty_or_nonempty (Fin (R.n 1)) with h1 | ⟨⟨i₀⟩⟩
  · have h0 : PivotalCategoryB.categoryDim k (R.S 1) = 0 := by
      rw [R.categoryDim_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
    simp [h0]
  refine congrArg _ (congrArg _ ?_)
  refine (_root_.StateSum.positionalSum_congr (deletion_map_code hc) rfl).trans
    (_root_.StateSum.positionalSum_eq_of_isOrdEmbedding hf hfin (Q := ∅) (Q' := ∅) ?_ ?_ ?_ ?_ ?_
      ⟨1, i₀⟩ ?_ 0 ?_)
  · simp
  · intro σ
    refine Iff.trans ⟨?_, fun h' => ⟨_, h', rfl⟩⟩
      (hP σ.toFun (by rw [σ.image_toFun]; exact σ.verts_mem))
    rintro ⟨v, hv, he⟩
    obtain rfl : v = (↑) ∘ σ.toFun := funext fun i => hκ.injective (congrFun he i)
    exact hv
  · intro e
    rw [codeWeight_apply φ R hc, hdeg]
  · intro t
    exact codeTriangleWeight_apply φ R hc c₀ c₁ _ _ _
  · intro σ hσ
    obtain ⟨s, hs, he⟩ := mem_faces_map.1 σ.2.2.2.2
    obtain ⟨σ', h'⟩ := hf.exists_push_tetrahedron σ hs he
    exact absurd ⟨σ', h'⟩ hσ
  · intro e he
    obtain ⟨s, hs, hse⟩ := mem_faces_map.1 e.2.2
    obtain ⟨e', h'⟩ := hf.exists_push_edge e hs hse
    exact absurd ⟨e', h'⟩ he
  · intro t ht
    obtain ⟨s, hs, hse⟩ := mem_faces_map.1 t.2.2.2
    obtain ⟨t', h'⟩ := hf.exists_push_triangle t hs hse
    exact absurd ⟨t', h'⟩ ht

end Filling

end HQFT.StateSum

end
