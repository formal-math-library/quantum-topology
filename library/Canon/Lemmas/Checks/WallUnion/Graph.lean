/-
Dual graphs of the walls of a disjoint union of defect cobordisms.
-/
import Canon.Lemmas.Checks.WallUnion.Parametrisation
import Canon.Lemmas.DGGPR.Operations.Union

/-!
# Dual graphs in a disjoint union

The dual graphs of two triangulated surfaces, side by side, are the dual graph of the disjoint
union, and so are the ribbon graphs of an algebra on two thickened surfaces.

## Main results

* `Checks.WallUnion.isDualGraphDrawing_sum`: the dual graph of a disjoint union.
* `Checks.WallUnion.isWallGraph_sum`: the graphs of an algebra on two surfaces, side by side.
* `Checks.WallUnion.exists_graph_sumCobordism`: ribbon graphs in two defect cobordisms are one in
  their disjoint union.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory DGGPR DefectTQFT DefectTQFT.RTDefect Finset RibbonGraphB
open FurtherTheory.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsDualGraphDrawing IsWallGraph)

noncomputable section

universe v u w

namespace Checks.WallUnion

variable {F G : ClosedOrientedManifold 2} {T₁ : TriangulationB F.carrier}
  {T₂ : TriangulationB G.carrier}

section Triangles

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S₁ : TriangulationB X}
  {S₂ : TriangulationB Y}

/-- The open faces of the first triangulation in a disjoint union. -/
theorem inl_mem_openFace {s : Finset (Fin S₁.numVertices)} {x : X} (hx : x ∈ openFace S₁ s) :
    Sum.inl x ∈ openFace (S₁.sum S₂) (s.map (Fin.castAddEmb _)) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨S₁.sumRealizationMap S₂ (Sum.inl y), fun i => ?_, S₁.sum_toHomeomorph_inl S₂ y⟩
  induction i using Fin.addCases with
  | left i =>
    rw [show (S₁.sumRealizationMap S₂ (Sum.inl y)).1 (Fin.castAdd _ i) = y.1 i from
      Fin.append_left _ _ i, hy i]
    exact (Finset.mem_map' (Fin.castAddEmb _)).symm
  | right j =>
    rw [show (S₁.sumRealizationMap S₂ (Sum.inl y)).1 (Fin.natAdd _ j) = 0 from
      Fin.append_right _ _ j]
    refine iff_of_false (lt_irrefl _) fun h => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    exact TriangulationB.castAdd_ne_natAdd _ _ hi

/-- The open faces of the second triangulation in a disjoint union. -/
theorem inr_mem_openFace {s : Finset (Fin S₂.numVertices)} {x : Y} (hx : x ∈ openFace S₂ s) :
    Sum.inr x ∈ openFace (S₁.sum S₂) (s.map (Fin.natAddEmb _)) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨S₁.sumRealizationMap S₂ (Sum.inr y), fun i => ?_, S₁.sum_toHomeomorph_inr S₂ y⟩
  induction i using Fin.addCases with
  | left i =>
    rw [show (S₁.sumRealizationMap S₂ (Sum.inr y)).1 (Fin.castAdd _ i) = 0 from
      Fin.append_left _ _ i]
    refine iff_of_false (lt_irrefl _) fun h => ?_
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
    exact TriangulationB.castAdd_ne_natAdd _ _ hj.symm
  | right j =>
    rw [show (S₁.sumRealizationMap S₂ (Sum.inr y)).1 (Fin.natAdd _ j) = y.1 j from
      Fin.append_right _ _ j, hy j]
    exact (Finset.mem_map' (Fin.natAddEmb _)).symm

/-- An edge of a disjoint union lies in one of the two triangulations. -/
theorem pair_mem_sum_faces {i j : Fin (S₁.numVertices + S₂.numVertices)}
    (h : ({i, j} : Finset (Fin (S₁.numVertices + S₂.numVertices))) ∈ (S₁.sum S₂).faces) :
    (∃ a b, i = Fin.castAdd _ a ∧ j = Fin.castAdd _ b ∧ {a, b} ∈ S₁.faces) ∨
      ∃ a b, i = Fin.natAdd _ a ∧ j = Fin.natAdd _ b ∧ {a, b} ∈ S₂.faces := by
  rcases h with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
  · replace hst : s.map (Fin.castAddEmb S₂.numVertices) = {i, j} := hst
    obtain ⟨a, -, hia⟩ := Finset.mem_map.1 (show i ∈ s.map (Fin.castAddEmb _) by simp [hst])
    obtain ⟨b, -, hjb⟩ := Finset.mem_map.1 (show j ∈ s.map (Fin.castAddEmb _) by simp [hst])
    refine Or.inl ⟨a, b, hia.symm, hjb.symm, ?_⟩
    rwa [Finset.map_injective (Fin.castAddEmb S₂.numVertices) (show
      ({a, b} : Finset _).map (Fin.castAddEmb S₂.numVertices) = s.map _ by
        rw [hst, Finset.map_insert, Finset.map_singleton, hia, hjb])]
  · replace hst : s.map (Fin.natAddEmb S₁.numVertices) = {i, j} := hst
    obtain ⟨a, -, hia⟩ := Finset.mem_map.1 (show i ∈ s.map (Fin.natAddEmb _) by simp [hst])
    obtain ⟨b, -, hjb⟩ := Finset.mem_map.1 (show j ∈ s.map (Fin.natAddEmb _) by simp [hst])
    refine Or.inr ⟨a, b, hia.symm, hjb.symm, ?_⟩
    rwa [Finset.map_injective (Fin.natAddEmb S₁.numVertices) (show
      ({a, b} : Finset _).map (Fin.natAddEmb S₁.numVertices) = s.map _ by
        rw [hst, Finset.map_insert, Finset.map_singleton, hia, hjb])]

end Triangles

section Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X Y : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
  {S₁ : TriangulationB X} {S₂ : TriangulationB Y} {o : Manifold.Orientation I X}
  {o' : Manifold.Orientation I Y} {d : ℕ}

/-- A positive ordering of the disjoint union with vertices in the first triangulation is one of
this triangulation. -/
theorem isPositiveOrdering_of_sum_inl {a : Fin (d + 1) → Fin S₁.numVertices}
    (h : (S₁.sum S₂).IsPositiveOrdering (o.sum o') fun j => Fin.castAdd S₂.numVertices (a j)) :
    S₁.IsPositiveOrdering o a := by
  obtain ⟨hi, hf, K, hK, hKp⟩ := h
  have hf' : univ.image a ∈ S₁.faces := by
    rcases hf with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
    · rwa [Finset.map_injective (Fin.castAddEmb S₂.numVertices) (show
        (univ.image a).map (Fin.castAddEmb S₂.numVertices) = s.map _ from
          ((Finset.map_eq_image _ _).trans Finset.image_image).trans hst.symm)]
    · replace hst : s.map (Fin.natAddEmb S₁.numVertices) = _ := hst
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1
        (show Fin.castAdd _ (a 0) ∈ s.map (Fin.natAddEmb _) by
          rw [hst]; exact mem_image_of_mem _ (mem_univ 0))
      exact absurd hi.symm (TriangulationB.castAdd_ne_natAdd _ _)
  refine ⟨fun i j h => hi (congrArg _ h), hf', fun t => S₁.toHomeomorph ⟨_, _⟩, fun t => rfl,
    fun t => (Manifold.Orientation.preservesAt_inl_comp_iff o o' _ _ t).1 ?_⟩
  have e : K = Sum.inl ∘ fun t => S₁.toHomeomorph ⟨stdSimplex.map a (TriangulationB.barycentric t),
      S₁.complex.map_mem_realization a hf' (fun j => mem_image_of_mem a (mem_univ j)) _⟩ :=
    funext fun t => (hK t).trans ((congrArg (S₁.sum S₂).toHomeomorph (Subtype.ext
      (TriangulationB.coe_stdSimplex_map_castAdd a _ (fun _ => rfl) _))).trans
        (S₁.sum_toHomeomorph_inl S₂ _))
  exact e ▸ hKp t

/-- A positive ordering of the disjoint union with vertices in the second triangulation is one of
this triangulation. -/
theorem isPositiveOrdering_of_sum_inr {a : Fin (d + 1) → Fin S₂.numVertices}
    (h : (S₁.sum S₂).IsPositiveOrdering (o.sum o') fun j => Fin.natAdd S₁.numVertices (a j)) :
    S₂.IsPositiveOrdering o' a := by
  obtain ⟨hi, hf, K, hK, hKp⟩ := h
  have hf' : univ.image a ∈ S₂.faces := by
    rcases hf with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
    · replace hst : s.map (Fin.castAddEmb S₂.numVertices) = _ := hst
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1
        (show Fin.natAdd _ (a 0) ∈ s.map (Fin.castAddEmb _) by
          rw [hst]; exact mem_image_of_mem _ (mem_univ 0))
      exact absurd hi (TriangulationB.castAdd_ne_natAdd _ _)
    · rwa [Finset.map_injective (Fin.natAddEmb S₁.numVertices) (show
        (univ.image a).map (Fin.natAddEmb S₁.numVertices) = s.map _ from
          ((Finset.map_eq_image _ _).trans Finset.image_image).trans hst.symm)]
  refine ⟨fun i j h => hi (congrArg _ h), hf', fun t => S₂.toHomeomorph ⟨_, _⟩, fun t => rfl,
    fun t => (Manifold.Orientation.preservesAt_inr_comp_iff o o' _ _ t).1 ?_⟩
  have e : K = Sum.inr ∘ fun t => S₂.toHomeomorph ⟨stdSimplex.map a (TriangulationB.barycentric t),
      S₂.complex.map_mem_realization a hf' (fun j => mem_image_of_mem a (mem_univ j)) _⟩ :=
    funext fun t => (hK t).trans ((congrArg (S₁.sum S₂).toHomeomorph (Subtype.ext
      (TriangulationB.coe_stdSimplex_map_natAdd a _ (fun _ => rfl) _))).trans
        (S₁.sum_toHomeomorph_inr S₂ _))
  exact e ▸ hKp t

/-- A sign in the disjoint union is one in the first triangulation. -/
theorem hasSimplexSign_of_sum_inl {a : Fin (d + 1) → Fin S₁.numVertices} {ε : ℤˣ}
    (h : HasSimplexSign (S₁.sum S₂) (o.sum o') (fun j => Fin.castAdd S₂.numVertices (a j)) ε) :
    HasSimplexSign S₁ o a ε := by
  unfold HasSimplexSign at h ⊢
  split_ifs at h ⊢
  · exact isPositiveOrdering_of_sum_inl h
  · rw [Manifold.Orientation.neg_sum] at h
    exact isPositiveOrdering_of_sum_inl h

/-- A sign in the disjoint union is one in the second triangulation. -/
theorem hasSimplexSign_of_sum_inr {a : Fin (d + 1) → Fin S₂.numVertices} {ε : ℤˣ}
    (h : HasSimplexSign (S₁.sum S₂) (o.sum o') (fun j => Fin.natAdd S₁.numVertices (a j)) ε) :
    HasSimplexSign S₂ o' a ε := by
  unfold HasSimplexSign at h ⊢
  split_ifs at h ⊢
  · exact isPositiveOrdering_of_sum_inr h
  · rw [Manifold.Orientation.neg_sum] at h
    exact isPositiveOrdering_of_sum_inr h

end Signs

/-- A triangle of a disjoint union lies in one of the two triangulations, with its sign. -/
theorem hasTriangleSign_sum {a b c : Fin (T₁.numVertices + T₂.numVertices)} {σ : ℤˣ}
    (h : HasTriangleSign (F := F.sum G) (T₁.sum T₂) a b c σ) :
    (∃ i j l, a = Fin.castAdd _ i ∧ b = Fin.castAdd _ j ∧ c = Fin.castAdd _ l ∧
        HasTriangleSign T₁ i j l σ) ∨
      ∃ i j l, a = Fin.natAdd _ i ∧ b = Fin.natAdd _ j ∧ c = Fin.natAdd _ l ∧
        HasTriangleSign T₂ i j l σ := by
  obtain ⟨hab, hbc, h⟩ := h
  obtain ⟨-, hf, -⟩ := id h
  rcases hf with ⟨s, -, hst⟩ | ⟨s, -, hst⟩
  · replace hst : s.map (Fin.castAddEmb T₂.numVertices) = _ := hst
    have hmem : ∀ k : Fin 3, ![a, b, c] k ∈ s.map (Fin.castAddEmb T₂.numVertices) := fun k => by
      rw [hst]
      exact mem_image_of_mem _ (mem_univ k)
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hmem 0)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (hmem 1)
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 (hmem 2)
    have e : (fun k => Fin.castAdd T₂.numVertices (![i, j, l] k)) =
        ![Fin.castAddEmb _ i, Fin.castAddEmb _ j, Fin.castAddEmb _ l] := by
      funext k
      fin_cases k <;> rfl
    exact Or.inl ⟨i, j, l, rfl, rfl, rfl, hab, hbc, hasSimplexSign_of_sum_inl (S₂ := T₂)
      (o := F.orientation) (o' := G.orientation) (by rw [e]; exact h)⟩
  · replace hst : s.map (Fin.natAddEmb T₁.numVertices) = _ := hst
    have hmem : ∀ k : Fin 3, ![a, b, c] k ∈ s.map (Fin.natAddEmb T₁.numVertices) := fun k => by
      rw [hst]
      exact mem_image_of_mem _ (mem_univ k)
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hmem 0)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (hmem 1)
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 (hmem 2)
    have e : (fun k => Fin.natAdd T₁.numVertices (![i, j, l] k)) =
        ![Fin.natAddEmb _ i, Fin.natAddEmb _ j, Fin.natAddEmb _ l] := by
      funext k
      fin_cases k <;> rfl
    exact Or.inr ⟨i, j, l, rfl, rfl, rfl, (Fin.natAdd_lt_natAdd_iff _).1 hab,
      (Fin.natAdd_lt_natAdd_iff _).1 hbc, hasSimplexSign_of_sum_inr (S₁ := T₁)
        (o := F.orientation) (o' := G.orientation) (by rw [e]; exact h)⟩

/-- A triangle of the first surface is one of a disjoint union. -/
theorem hasTriangleSign_inl {a b c : Fin T₁.numVertices} {σ : ℤˣ} (h : HasTriangleSign T₁ a b c σ) :
    HasTriangleSign (F := F.sum G) (T₁.sum T₂) (Fin.castAdd _ a) (Fin.castAdd _ b)
      (Fin.castAdd _ c) σ := by
  refine ⟨h.1, h.2.1, ?_⟩
  have e : (fun k => Fin.castAdd T₂.numVertices (![a, b, c] k)) =
      ![Fin.castAdd _ a, Fin.castAdd _ b, Fin.castAdd _ c] := by
    funext k
    fin_cases k <;> rfl
  exact e ▸ hasSimplexSign_sum_inl h.2.2

/-- A triangle of the second surface is one of a disjoint union. -/
theorem hasTriangleSign_inr {a b c : Fin T₂.numVertices} {σ : ℤˣ} (h : HasTriangleSign T₂ a b c σ) :
    HasTriangleSign (F := F.sum G) (T₁.sum T₂) (Fin.natAdd _ a) (Fin.natAdd _ b)
      (Fin.natAdd _ c) σ := by
  refine ⟨(Fin.natAdd_lt_natAdd_iff _).2 h.1, (Fin.natAdd_lt_natAdd_iff _).2 h.2.1, ?_⟩
  have e : (fun k => Fin.natAdd T₁.numVertices (![a, b, c] k)) =
      ![Fin.natAdd _ a, Fin.natAdd _ b, Fin.natAdd _ c] := by
    funext k
    fin_cases k <;> rfl
  exact e ▸ hasSimplexSign_sum_inr h.2.2

section Drawings

/-- Values at the pairs of vertices of two triangulations, side by side. -/
def besidePairs {m m' : ℕ} {α : Type*} (f : Fin m → Fin m → α) (g : Fin m' → Fin m' → α)
    (i j : Fin (m + m')) : α :=
  Fin.addCases (fun i => Fin.addCases (f i) (fun _ => f i i) j)
    (fun i => Fin.addCases (fun _ => g i i) (g i) j) i

/-- Values at the triples of vertices of two triangulations, side by side. -/
def besideTriples {m m' : ℕ} {α : Type*} (f : Fin m → Fin m → Fin m → α)
    (g : Fin m' → Fin m' → Fin m' → α) (i j l : Fin (m + m')) : α :=
  Fin.addCases (fun i => besidePairs (f i) (fun _ _ => f i i i) j l)
    (fun i => besidePairs (fun _ _ => g i i i) (g i) j l) i

variable {m m' : ℕ} {α : Type*}

/-- On pairs of vertices of the first triangulation the values are those of the first family. -/
@[simp]
theorem besidePairs_castAdd (f : Fin m → Fin m → α) (g : Fin m' → Fin m' → α) (i j : Fin m) :
    besidePairs f g (Fin.castAdd m' i) (Fin.castAdd m' j) = f i j := by
  simp [besidePairs]

/-- On pairs of vertices of the second triangulation the values are those of the second family. -/
@[simp]
theorem besidePairs_natAdd (f : Fin m → Fin m → α) (g : Fin m' → Fin m' → α) (i j : Fin m') :
    besidePairs f g (Fin.natAdd m i) (Fin.natAdd m j) = g i j := by
  simp [besidePairs]

/-- On triples of vertices of the first triangulation the values are those of the first family. -/
@[simp]
theorem besideTriples_castAdd (f : Fin m → Fin m → Fin m → α) (g : Fin m' → Fin m' → Fin m' → α)
    (i j l : Fin m) :
    besideTriples f g (Fin.castAdd m' i) (Fin.castAdd m' j) (Fin.castAdd m' l) = f i j l := by
  simp [besideTriples]

/-- On triples of vertices of the second triangulation the values are those of the second family. -/
@[simp]
theorem besideTriples_natAdd (f : Fin m → Fin m → Fin m → α) (g : Fin m' → Fin m' → Fin m' → α)
    (i j l : Fin m') :
    besideTriples f g (Fin.natAdd m i) (Fin.natAdd m j) (Fin.natAdd m l) = g i j l := by
  simp [besideTriples]

/-- A curve attached to a square is attached to it in a disjoint union. -/
theorem isAttachedAt_inl {φ : ℝ → F.carrier} {κ : ℝ × ℝ → F.carrier} {s x : ℝ} {top : Bool}
    (h : IsAttachedAt φ κ s x top) :
    IsAttachedAt (F := F.sum G) (Sum.inl ∘ φ) (Sum.inl ∘ κ) s x top := by
  obtain ⟨he, a, b, hb, hd⟩ := h
  have h1 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ)) (M' := G.carrier) φ s
  have h2 := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ)) (M' := G.carrier) κ
    (x, level top)
  refine ⟨congrArg Sum.inl he, a, b, hb, (DFunLike.congr_fun h1 (1 : ℝ)).trans (hd.trans ?_)⟩
  exact (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 2) => a • v + b • w)
    (DFunLike.congr_fun h2 ((1, 0) : ℝ × ℝ)) (DFunLike.congr_fun h2 ((0, 1) : ℝ × ℝ))).symm

/-- A curve attached to a square is attached to it in a disjoint union. -/
theorem isAttachedAt_inr {φ : ℝ → G.carrier} {κ : ℝ × ℝ → G.carrier} {s x : ℝ} {top : Bool}
    (h : IsAttachedAt φ κ s x top) :
    IsAttachedAt (F := F.sum G) (Sum.inr ∘ φ) (Sum.inr ∘ κ) s x top := by
  obtain ⟨he, a, b, hb, hd⟩ := h
  have h1 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ)) (M := F.carrier) φ s
  have h2 := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ)) (M := F.carrier) κ
    (x, level top)
  refine ⟨congrArg Sum.inr he, a, b, hb, (DFunLike.congr_fun h1 (1 : ℝ)).trans (hd.trans ?_)⟩
  exact (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 2) => a • v + b • w)
    (DFunLike.congr_fun h2 ((1, 0) : ℝ × ℝ)) (DFunLike.congr_fun h2 ((0, 1) : ℝ × ℝ))).symm

/-- The image of a pair. -/
theorem map_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β) (a b : α) :
    ({a, b} : Finset α).map f = {f a, f b} := by
  rw [Finset.map_insert, Finset.map_singleton]

/-- The image of a triple. -/
theorem map_triple {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β) (a b c : α) :
    ({a, b, c} : Finset α).map f = {f a, f b, f c} := by
  rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]

/-- The dual graphs of two triangulated surfaces, side by side, are the dual graph of their
disjoint union. -/
theorem isDualGraphDrawing_sum
    {sq₁ : Fin T₁.numVertices → Fin T₁.numVertices → Fin T₁.numVertices → ℝ × ℝ → F.carrier}
    {co₁ : Fin T₁.numVertices → Fin T₁.numVertices → ℝ → F.carrier}
    {sq₂ : Fin T₂.numVertices → Fin T₂.numVertices → Fin T₂.numVertices → ℝ × ℝ → G.carrier}
    {co₂ : Fin T₂.numVertices → Fin T₂.numVertices → ℝ → G.carrier}
    (h₁ : IsDualGraphDrawing T₁ sq₁ co₁) (h₂ : IsDualGraphDrawing T₂ sq₂ co₂) :
    IsDualGraphDrawing (F := F.sum G) (T₁.sum T₂)
      (besideTriples (fun a b c => Sum.inl ∘ sq₁ a b c) fun a b c => Sum.inr ∘ sq₂ a b c)
      (besidePairs (fun i j => Sum.inl ∘ co₁ i j) fun i j => Sum.inr ∘ co₂ i j) := by
  obtain ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩ := h₂
  refine ⟨fun a b c σ h => ?_, fun i j hij h => ?_,
    fun i j i' j' hij hij' h h' s hs s' hs' he => ?_, fun i j a b c σ hij h h' s hs he => ?_,
    fun a b c h => ?_, fun a b c h => ?_⟩
  · rcases hasTriangleSign_sum h with ⟨i, j, l, rfl, rfl, rfl, h'⟩ | ⟨i, j, l, rfl, rfl, rfl, h'⟩
    · obtain ⟨hs, hi, hf, ho⟩ := a₁ i j l σ h'
      rw [besideTriples_castAdd]
      refine ⟨ContMDiff.inl.comp hs, Sum.inl_injective.comp_injOn hi, ?_, fun q hq =>
        (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ q).2 (ho q hq)⟩
      rintro _ ⟨q, hq, rfl⟩
      exact (congrArg (Sum.inl (sq₁ i j l q) ∈ openFace (T₁.sum T₂) ·)
        (map_triple (Fin.castAddEmb _) i j l)).mp (inl_mem_openFace (hf ⟨q, hq, rfl⟩))
    · obtain ⟨hs, hi, hf, ho⟩ := a₂ i j l σ h'
      rw [besideTriples_natAdd]
      refine ⟨ContMDiff.inr.comp hs, Sum.inr_injective.comp_injOn hi, ?_, fun q hq =>
        (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ q).2 (ho q hq)⟩
      rintro _ ⟨q, hq, rfl⟩
      exact (congrArg (Sum.inr (sq₂ i j l q) ∈ openFace (T₁.sum T₂) ·)
        (map_triple (Fin.natAddEmb _) i j l)).mp (inr_mem_openFace (hf ⟨q, hq, rfl⟩))
  · rcases pair_mem_sum_faces h with ⟨a, b, rfl, rfl, h'⟩ | ⟨a, b, rfl, rfl, h'⟩
    · obtain ⟨hs, hi, hd, hm, ht⟩ := b₁ a b hij h'
      rw [besidePairs_castAdd]
      refine ⟨ContMDiff.inl.comp hs, Sum.inl_injective.comp_injOn hi, fun s hs' h0 => hd s hs'
        ((DFunLike.congr_fun (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ))
          (M' := G.carrier) (co₁ a b) s) (1 : ℝ)).symm.trans h0),
        (congrArg (Sum.inl (co₁ a b (1 / 2)) ∈ openFace (T₁.sum T₂) ·)
          (map_pair (Fin.castAddEmb _) a b)).mp (inl_mem_openFace hm), fun s hs' hne => ?_⟩
      obtain ⟨t, htf, htc, hat, hbt, hst⟩ := ht s hs' hne
      exact ⟨t.map (Fin.castAddEmb _), Or.inl ⟨t, htf, rfl⟩, (Finset.card_map _).trans htc,
        Finset.mem_map_of_mem (Fin.castAddEmb _) hat, Finset.mem_map_of_mem (Fin.castAddEmb _) hbt,
        inl_mem_openFace hst⟩
    · obtain ⟨hs, hi, hd, hm, ht⟩ := b₂ a b ((Fin.natAdd_lt_natAdd_iff _).1 hij) h'
      rw [besidePairs_natAdd]
      refine ⟨ContMDiff.inr.comp hs, Sum.inr_injective.comp_injOn hi, fun s hs' h0 => hd s hs'
        ((DFunLike.congr_fun (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ))
          (M := F.carrier) (co₂ a b) s) (1 : ℝ)).symm.trans h0),
        (congrArg (Sum.inr (co₂ a b (1 / 2)) ∈ openFace (T₁.sum T₂) ·)
          (map_pair (Fin.natAddEmb _) a b)).mp (inr_mem_openFace hm), fun s hs' hne => ?_⟩
      obtain ⟨t, htf, htc, hat, hbt, hst⟩ := ht s hs' hne
      exact ⟨t.map (Fin.natAddEmb _), Or.inr ⟨t, htf, rfl⟩, (Finset.card_map _).trans htc,
        Finset.mem_map_of_mem (Fin.natAddEmb _) hat, Finset.mem_map_of_mem (Fin.natAddEmb _) hbt,
        inr_mem_openFace hst⟩
  · rcases pair_mem_sum_faces h with ⟨a, b, rfl, rfl, k⟩ | ⟨a, b, rfl, rfl, k⟩ <;>
      rcases pair_mem_sum_faces h' with ⟨a', b', rfl, rfl, k'⟩ | ⟨a', b', rfl, rfl, k'⟩
    · rw [besidePairs_castAdd, besidePairs_castAdd] at he
      obtain ⟨rfl, rfl⟩ := c₁ a b a' b' hij hij' k k' s hs s' hs' (Sum.inl_injective he)
      exact ⟨rfl, rfl⟩
    · rw [besidePairs_castAdd, besidePairs_natAdd] at he
      exact (Sum.inl_ne_inr he).elim
    · rw [besidePairs_castAdd, besidePairs_natAdd] at he
      exact (Sum.inr_ne_inl he).elim
    · rw [besidePairs_natAdd, besidePairs_natAdd] at he
      obtain ⟨rfl, rfl⟩ := c₂ a b a' b' ((Fin.natAdd_lt_natAdd_iff _).1 hij)
        ((Fin.natAdd_lt_natAdd_iff _).1 hij') k k' s hs s' hs' (Sum.inr_injective he)
      exact ⟨rfl, rfl⟩
  · rcases pair_mem_sum_faces h with ⟨i', j', rfl, rfl, k⟩ | ⟨i', j', rfl, rfl, k⟩ <;>
      rcases hasTriangleSign_sum h' with ⟨x, y, z, rfl, rfl, rfl, k'⟩ | ⟨x, y, z, rfl, rfl, rfl, k'⟩
    · rw [besidePairs_castAdd, besideTriples_castAdd] at he
      obtain ⟨q, hq, he⟩ := he
      exact d₁ i' j' x y z σ hij k k' s hs ⟨q, hq, Sum.inl_injective he⟩
    · rw [besidePairs_castAdd, besideTriples_natAdd] at he
      obtain ⟨q, hq, he⟩ := he
      exact (Sum.inr_ne_inl he).elim
    · rw [besidePairs_natAdd, besideTriples_castAdd] at he
      obtain ⟨q, hq, he⟩ := he
      exact (Sum.inl_ne_inr he).elim
    · rw [besidePairs_natAdd, besideTriples_natAdd] at he
      obtain ⟨q, hq, he⟩ := he
      exact d₂ i' j' x y z σ ((Fin.natAdd_lt_natAdd_iff _).1 hij) k k' s hs
        ⟨q, hq, Sum.inr_injective he⟩
  · rcases hasTriangleSign_sum h with ⟨i, j, l, rfl, rfl, rfl, h'⟩ | ⟨i, j, l, rfl, rfl, rfl, h'⟩
    · obtain ⟨x, y, z, hx, hy, hz, hyz, h1, h2, h3⟩ := e₁ i j l h'
      refine ⟨x, y, z, hx, hy, hz, hyz, ?_⟩
      rw [besidePairs_castAdd, besidePairs_castAdd, besidePairs_castAdd, besideTriples_castAdd]
      exact ⟨isAttachedAt_inl h1, isAttachedAt_inl h2, isAttachedAt_inl h3⟩
    · obtain ⟨x, y, z, hx, hy, hz, hyz, h1, h2, h3⟩ := e₂ i j l h'
      refine ⟨x, y, z, hx, hy, hz, hyz, ?_⟩
      rw [besidePairs_natAdd, besidePairs_natAdd, besidePairs_natAdd, besideTriples_natAdd]
      exact ⟨isAttachedAt_inr h1, isAttachedAt_inr h2, isAttachedAt_inr h3⟩
  · rcases hasTriangleSign_sum h with ⟨i, j, l, rfl, rfl, rfl, h'⟩ | ⟨i, j, l, rfl, rfl, rfl, h'⟩
    · obtain ⟨x, y, z, hx, hy, hz, hyz, h1, h2, h3⟩ := f₁ i j l h'
      refine ⟨x, y, z, hx, hy, hz, hyz, ?_⟩
      rw [besidePairs_castAdd, besidePairs_castAdd, besidePairs_castAdd, besideTriples_castAdd]
      exact ⟨isAttachedAt_inl h1, isAttachedAt_inl h2, isAttachedAt_inl h3⟩
    · obtain ⟨x, y, z, hx, hy, hz, hyz, h1, h2, h3⟩ := f₂ i j l h'
      refine ⟨x, y, z, hx, hy, hz, hyz, ?_⟩
      rw [besidePairs_natAdd, besidePairs_natAdd, besidePairs_natAdd, besideTriples_natAdd]
      exact ⟨isAttachedAt_inr h1, isAttachedAt_inr h2, isAttachedAt_inr h3⟩

end Drawings

section Figures

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {Φ : F.carrier × ℝ → X}
  {Ψ : G.carrier × ℝ → Y}

/-- The framed points of a curve on the first surface, in the disjoint union. -/
theorem framedPoint_inl {C : Type*} (A : C) (κ : ℝ → F.carrier) (s a b c : ℝ) :
    (⟨Sum.inl (Φ (κ s, 0)), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inl : X → X ⊕ Y) (Φ (κ s, 0))
        (a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (κ r, 0)) s 1),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inl : X → X ⊕ Y) (Φ (κ s, 0))
        (b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (κ s, r)) 0 1 +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (κ r, 0)) s 1), A⟩ :
      Σ x : X ⊕ Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
    ⟨sumThickening Φ Ψ (Sum.inl (κ s), 0),
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => sumThickening Φ Ψ (Sum.inl (κ r), 0)) s 1,
      b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => sumThickening Φ Ψ (Sum.inl (κ s), r)) 0 1 +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => sumThickening Φ Ψ (Sum.inl (κ r), 0)) s 1,
      A⟩ := by
  have h1 := DFunLike.congr_fun (Manifold.mfderiv_inl_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓘(ℝ, ℝ))
    (M' := Y) (fun r => Φ (κ r, 0)) s) (1 : ℝ)
  have h2 := DFunLike.congr_fun (Manifold.mfderiv_inl_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓘(ℝ, ℝ))
    (M' := Y) (fun r => Φ (κ s, r)) 0) (1 : ℝ)
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ((Manifold.mfderiv_sumInl_apply _ _).trans ?_)
    (Prod.ext ((Manifold.mfderiv_sumInl_apply _ _).trans ?_) rfl)))
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => a • v) h1).symm
  · exact (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin (2 + 1)) => b • v + c • w) h2 h1).symm

/-- The framed points of a curve on the second surface, in the disjoint union. -/
theorem framedPoint_inr {C : Type*} (A : C) (κ : ℝ → G.carrier) (s a b c : ℝ) :
    (⟨Sum.inr (Ψ (κ s, 0)), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : Y → X ⊕ Y) (Ψ (κ s, 0))
        (a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Ψ (κ r, 0)) s 1),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : Y → X ⊕ Y) (Ψ (κ s, 0))
        (b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Ψ (κ s, r)) 0 1 +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Ψ (κ r, 0)) s 1), A⟩ :
      Σ x : X ⊕ Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
    ⟨sumThickening Φ Ψ (Sum.inr (κ s), 0),
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => sumThickening Φ Ψ (Sum.inr (κ r), 0)) s 1,
      b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => sumThickening Φ Ψ (Sum.inr (κ s), r)) 0 1 +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => sumThickening Φ Ψ (Sum.inr (κ r), 0)) s 1,
      A⟩ := by
  have h1 := DFunLike.congr_fun (Manifold.mfderiv_inr_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓘(ℝ, ℝ))
    (M := X) (fun r => Ψ (κ r, 0)) s) (1 : ℝ)
  have h2 := DFunLike.congr_fun (Manifold.mfderiv_inr_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓘(ℝ, ℝ))
    (M := X) (fun r => Ψ (κ s, r)) 0) (1 : ℝ)
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ((Manifold.mfderiv_sumInr_apply _ _).trans ?_)
    (Prod.ext ((Manifold.mfderiv_sumInr_apply _ _).trans ?_) rfl)))
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => a • v) h1).symm
  · exact (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin (2 + 1)) => b • v + c • w) h2 h1).symm

variable [IsManifold (𝓡∂ (2 + 1)) ∞ X] [IsManifold (𝓡∂ (2 + 1)) ∞ Y] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] {A : C} [FrobeniusObj A]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {o' : Manifold.Orientation (𝓡∂ (2 + 1)) Y}
  {P : BordismFigure C X} {Q : BordismFigure C Y}

/-- The graphs of an algebra on two surfaces are one on their disjoint union. -/
theorem isWallGraph_sum (hP : IsWallGraph A o Φ T₁ P) (hQ : IsWallGraph A o' Ψ T₂ Q) :
    IsWallGraph (F := F.sum G) A (o.sum o') (sumThickening Φ Ψ) (T₁.sum T₂)
      (P.map Sum.inl ⊔ Q.map Sum.inr) := by
  obtain ⟨hΦ, sq₁, co₁, hd₁, hr₁, hc₁⟩ := hP
  obtain ⟨hΨ, sq₂, co₂, hd₂, hr₂, hc₂⟩ := hQ
  refine ⟨isThickening_sumThickening hΦ hΨ, _, _, isDualGraphDrawing_sum hd₁ hd₂, ?_, ?_⟩
  · ext z
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · rw [hr₁] at hz
        obtain ⟨i, j, hij, hf, s, hs, a, ha, b, hb, c, rfl⟩ := hz
        refine ⟨Fin.castAdd _ i, Fin.castAdd _ j, hij,
          Or.inl ⟨_, hf, map_pair (Fin.castAddEmb _) i j⟩, s, hs, a, ha, b, hb, c, ?_⟩
        rw [besidePairs_castAdd]
        exact framedPoint_inl A (co₁ i j) s a b c
      · rw [hr₂] at hz
        obtain ⟨i, j, hij, hf, s, hs, a, ha, b, hb, c, rfl⟩ := hz
        refine ⟨Fin.natAdd _ i, Fin.natAdd _ j, (Fin.natAdd_lt_natAdd_iff _).2 hij,
          Or.inr ⟨_, hf, map_pair (Fin.natAddEmb _) i j⟩, s, hs, a, ha, b, hb, c, ?_⟩
        rw [besidePairs_natAdd]
        exact framedPoint_inr A (co₂ i j) s a b c
    · rintro ⟨i, j, hij, hf, s, hs, a, ha, b, hb, c, rfl⟩
      rcases pair_mem_sum_faces hf with ⟨i, j, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩
      · rw [besidePairs_castAdd]
        exact Or.inl ⟨_, (Set.ext_iff.1 hr₁ _).2 ⟨i, j, hij, h, s, hs, a, ha, b, hb, c, rfl⟩,
          framedPoint_inl A (co₁ i j) s a b c⟩
      · rw [besidePairs_natAdd]
        exact Or.inr ⟨_, (Set.ext_iff.1 hr₂ _).2 ⟨i, j, (Fin.natAdd_lt_natAdd_iff _).1 hij, h, s,
          hs, a, ha, b, hb, c, rfl⟩, framedPoint_inr A (co₂ i j) s a b c⟩
  · ext w
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [hc₁] at hw
        obtain ⟨i, j, l, σ, h, ⟨ρ, hρ, hρ'⟩, hw⟩ := hw
        refine ⟨Fin.castAdd _ i, Fin.castAdd _ j, Fin.castAdd _ l, σ, hasTriangleSign_inl h, ?_, hw⟩
        rw [besideTriples_castAdd]
        exact ⟨ρ, fun q => congrArg Sum.inl (hρ q), hρ'⟩
      · rw [hc₂] at hw
        obtain ⟨i, j, l, σ, h, ⟨ρ, hρ, hρ'⟩, hw⟩ := hw
        refine ⟨Fin.natAdd _ i, Fin.natAdd _ j, Fin.natAdd _ l, σ, hasTriangleSign_inr h, ?_, hw⟩
        rw [besideTriples_natAdd]
        exact ⟨ρ, fun q => congrArg Sum.inr (hρ q), hρ'⟩
    · rintro ⟨i, j, l, σ, h, hs, hw⟩
      rcases hasTriangleSign_sum h with ⟨i, j, l, rfl, rfl, rfl, h'⟩ | ⟨i, j, l, rfl, rfl, rfl, h'⟩
      · rw [besideTriples_castAdd] at hs
        obtain ⟨ρ, hρ, hρ'⟩ := hs
        exact Or.inl ⟨(fun q => Φ (sq₁ i j l (ρ q), 0), w.2), (Set.ext_iff.1 hc₁ _).2
          ⟨i, j, l, σ, h', ⟨ρ, fun _ => rfl, hρ'⟩, hw⟩, Prod.ext (funext fun q => (hρ q).symm) rfl⟩
      · rw [besideTriples_natAdd] at hs
        obtain ⟨ρ, hρ, hρ'⟩ := hs
        exact Or.inr ⟨(fun q => Ψ (sq₂ i j l (ρ q), 0), w.2), (Set.ext_iff.1 hc₂ _).2
          ⟨i, j, l, σ, h', ⟨ρ, fun _ => rfl, hρ'⟩, hw⟩, Prod.ext (funext fun q => (hρ q).symm) rfl⟩

end Figures

section Cobordisms

variable {D : DefectData.{w} 3} {S S' T T' : DefectSurface D} {M : DefectCobordism S S'}
  {N : DefectCobordism T T'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- Ribbon graphs in two defect cobordisms are one in their disjoint union. -/
theorem exists_graph_sumCobordism
    (P : CobordismGraph (S := S.plain C) (S' := S'.plain C) M.toBordismB)
    (Q : CobordismGraph (S := T.plain C) (S' := T'.plain C) N.toBordismB) :
    ∃ K : CobordismGraph (S := (sumSurface S T).plain C) (S' := (sumSurface S' T').plain C)
      (sumCobordism M N).toBordismB, K.figure = P.figure.map Sum.inl ⊔ Q.figure.map Sum.inr := by
  have hδ : (1 / 8 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let K := P.juxtapose Q hδ
  refine ⟨{
    bottom := K.bottom
    top := K.top
    diagram := K.diagram
    nhd := K.nhd
    chart := K.chart
    isOpen_nhd := K.isOpen_nhd
    support_subset_nhd := K.support_subset_nhd
    contMDiffOn_chart := K.contMDiffOn_chart
    injOn_chart := K.injOn_chart
    preservesAt_chart := K.preservesAt_chart
    bottom_end := fun a ha => by
      obtain ⟨p, ⟨q, hq, -⟩ | ⟨q, hq, -⟩, -⟩ := K.bottom_end a ha <;> exact hq.elim
    marks_bottom := fun p hp => hp.elim
    top_end := fun a ha => by
      obtain ⟨p, ⟨q, hq, -⟩ | ⟨q, hq, -⟩, -⟩ := K.top_end a ha <;> exact hq.elim
    marks_top := fun p hp => hp.elim }, ?_⟩
  exact Prod.ext (P.figure_juxtapose_fst Q hδ) (P.figure_juxtapose_snd Q hδ)

end Cobordisms

end Checks.WallUnion

end
