import Canon.AlgebraicTopology.Quasicategory.CategoricalPattern.Anodyne
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet.CategoricalPatternAnodyneSanity

open SSet.CategoricalPattern

/-- The nondegenerate edge `0 → 1` of `Δ[1]`. -/
def ι₀₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)

/-- The unique vertex of `Δ[0]`. -/
def pt₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)

lemma ι₀₁_not_degenerate : ι₀₁ ∉ (Δ[1] : SSet.{0}).degenerate 1 := by
  rw [← mem_nonDegenerate_iff_notMem_degenerate]
  exact stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1

/-- The empty simplicial set. -/
def emptySSet : SSet.{0} := (Functor.const _).obj PEmpty

/-- The pattern marking every edge and 2-simplex, with no diagrams. -/
def full (S : SSet.{0}) : CategoricalPattern S where
  markedEdges := Set.univ
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := Set.subset_univ _
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := PEmpty
  diagramBase := PEmpty.elim
  diagram := fun α => α.elim
  diagram_edge_mem := fun α => α.elim
  diagram_triangle_mem := fun α => α.elim

/-- The pattern marking only degenerate edges and 2-simplices, with no diagrams. -/
def minimal (S : SSet.{0}) : CategoricalPattern S where
  markedEdges := S.degenerate 1
  markedTriangles := S.degenerate 2
  degenerate_subset_markedEdges := subset_rfl
  degenerate_subset_markedTriangles := subset_rfl
  Index := PEmpty
  diagramBase := PEmpty.elim
  diagram := fun α => α.elim
  diagram_edge_mem := fun α => α.elim
  diagram_triangle_mem := fun α => α.elim

/-- The pattern on `Δ[0]` marking everything, with one diagram `Δ[0]^◁ → Δ[0]`. -/
noncomputable def onePattern : CategoricalPattern (Δ[0] : SSet.{0}) where
  markedEdges := Set.univ
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := Set.subset_univ _
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := PUnit
  diagramBase _ := Δ[0]
  diagram _ := SSet.const pt₀
  diagram_edge_mem _ _ := trivial
  diagram_triangle_mem _ _ := trivial

/-- `S` marked by `M_S`, as an object of `(Set⁺_Δ)_{/P}`. -/
def selfObj {S : SSet.{0}} (P : CategoricalPattern S) : P.MarkedOver :=
  ⟨⟨S, 𝟙 S, fun _ => P.markedEdges, fun _ => P.degenerate_subset_markedEdges⟩, fun _ h => h⟩

/-- `∅` over `Δ[0]`. -/
def emptyObj : (full Δ[0]).MarkedOver :=
  ⟨⟨emptySSet, SSet.const pt₀, fun _ => Set.univ, fun _ => Set.subset_univ _⟩, fun _ _ => trivial⟩

/-- `Δ[0]♭` over `Δ[0]`. -/
def pointObj : (full Δ[0]).MarkedOver :=
  ⟨⟨Δ[0], 𝟙 _, fun _ => SSet.degenerate _ 1, fun _ => subset_rfl⟩, fun _ _ => trivial⟩

/-- `Δ[0]♯` over `Δ[0]`. -/
def topObj : (full Δ[0]).MarkedOver :=
  ⟨⟨Δ[0], 𝟙 _, fun _ => Set.univ, fun _ => Set.subset_univ _⟩, fun _ _ => trivial⟩

/-- The map `∅ → Δ[0]♭`. -/
def emptyToPoint : emptyObj ⟶ pointObj :=
  ⟨⟨SSet.const pt₀, Category.comp_id _, fun _ e _ => PEmpty.elim e⟩⟩

/-- The structure map `X → Δ[0]♯`. -/
def toTop (X : (full Δ[0]).MarkedOver) : X ⟶ topObj :=
  ⟨⟨X.obj.hom, Category.comp_id _, fun _ _ _ => trivial⟩⟩

lemma hom_ext_top {X : (full Δ[0]).MarkedOver} (f g : X ⟶ topObj) : f = g :=
  ObjectProperty.hom_ext _ (SSet.MarkedOver.Hom.ext
    (((Category.comp_id _).symm.trans (f.hom.w.trans g.hom.w.symm)).trans (Category.comp_id _)))

/-- The class of morphisms having the left lifting property with respect to every map out of
`∅`. -/
abbrev emptyLLP : MorphismProperty (full Δ[0]).MarkedOver :=
  MorphismProperty.llp fun X _ _ => X = emptyObj

lemma llp_of_vertex {A B : (full Δ[0]).MarkedOver} (f : A ⟶ B) (v : A.obj.obj _⦋0⦌) :
    emptyLLP f := by
  intro X Y g hX
  subst hX
  exact ⟨fun {top} {_} _ => PEmpty.elim (top.hom.hom.app _ v)⟩

lemma generators_le_anodyne {S : SSet.{0}} (P : CategoricalPattern S) :
    P.anodyneGenerators ≤ P.anodyne :=
  le_sInf fun _ hW => hW.1

lemma generators_le_emptyLLP : (full Δ[0]).anodyneGenerators ≤ emptyLLP := by
  refine sup_le (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;>
    rw [MorphismProperty.ofHoms_le_iff]
  · exact fun _ => llp_of_vertex _ (stdSimplex.const 2 0 _)
  · exact fun _ => llp_of_vertex _ ((pushout.inr _ _ : (Δ[0] : SSet.{0}) ⟶ anodyneQ).app _ pt₀)
  · exact fun _ => llp_of_vertex _ pt₀
  · exact fun α => PEmpty.elim α
  · exact fun σ => llp_of_vertex _ (horn.const σ.1 0 0 _)
  · rintro ⟨n, i, σ, h1, h2⟩
    rcases n with _ | _ | n
    · have h1' := Fin.lt_def.1 h1; have h2' := Fin.lt_def.1 h2
      simp only [Fin.val_zero, Fin.val_last] at h1' h2'; omega
    · have h1' := Fin.lt_def.1 h1; have h2' := Fin.lt_def.1 h2
      simp only [Fin.val_zero, Fin.val_last] at h1' h2'; omega
    · exact llp_of_vertex _ (horn.const n i 0 _)
  · exact fun f => PEmpty.elim f.1

/-- Over `S` itself (marked by `M_S`), `P_S` has the marked edges and 2-simplices of `P`. -/
theorem induced_self_marked {S : SSet.{0}} (P : CategoricalPattern S) :
    (P.induced (selfObj P)).markedEdges = P.markedEdges ∧
      (P.induced (selfObj P)).markedTriangles = P.markedTriangles :=
  ⟨rfl, Set.ext fun _ => Iff.rfl⟩

/-- Over `S` itself, every diagram `p_α` of `P` is a diagram of `P_S`. -/
theorem induced_self_diagram {S : SSet.{0}} (P : CategoricalPattern S) (α : P.Index) :
    ∃ β, HEq ((P.induced (selfObj P)).diagram β) (P.diagram α) :=
  ⟨⟨α, P.diagram α, Category.comp_id _, P.diagram_edge_mem α⟩, HEq.rfl⟩

/-- The edge `(0 → 1, id₀)` of `Δ[1] × Δ[0]` is not marked in `minimal × full`: a product edge is
marked only when both projections are. -/
theorem not_mem_prod_markedEdges :
    (lift (𝟙 Δ[1]) (SSet.const pt₀) : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[0]).app _ ι₀₁ ∉
      ((minimal Δ[1]).prod (full Δ[0])).markedEdges := by
  intro h
  have h1 := h.1
  change (lift (𝟙 Δ[1]) (SSet.const pt₀) ≫ fst _ _).app _ ι₀₁ ∈ SSet.degenerate _ 1 at h1
  rw [lift_fst] at h1
  exact ι₀₁_not_degenerate h1

/-- A product with the empty simplicial set has no diagrams (no vertex to place them over). -/
theorem isEmpty_prod_index_empty : IsEmpty (onePattern.prod (full emptySSet)).Index :=
  ⟨fun i => by rcases i with ⟨_, x⟩ | ⟨_, x⟩ <;> exact PEmpty.elim x⟩

/-- The diagram of the second factor, placed over the vertex of `Δ[0]`, is a diagram of
`full × onePattern`. -/
theorem nonempty_prod_index : Nonempty ((full Δ[0]).prod onePattern).Index :=
  ⟨Sum.inr (pt₀, PUnit.unit)⟩

/-- The identity is compatible with `P` and `P`. -/
theorem isCompatibleMap_id {S : SSet.{0}} (P : CategoricalPattern S) :
    IsCompatibleMap P P (𝟙 S) :=
  ⟨fun _ h => h, fun _ h => h, fun α => ⟨α,
    congrArg (Sigma.mk (P.diagramBase α)) (Category.comp_id (P.diagram α))⟩⟩

/-- The pattern on `Δ[n]` marking every edge and 2-simplex, with one cone diagram
`Δ[0]^◁ → Δ[n]`, constant at the vertex `i`, for each vertex `i`. -/
noncomputable def vertexPattern (n : ℕ) : CategoricalPattern (Δ[n] : SSet.{0}) where
  markedEdges := Set.univ
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := Set.subset_univ _
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := Fin (n + 1)
  diagramBase _ := Δ[0]
  diagram i := SSet.const (stdSimplex.obj₀Equiv.symm i)
  diagram_edge_mem _ _ := trivial
  diagram_triangle_mem _ _ := trivial

/-- The pattern on `Δ[2]` marking the degenerate edges and `1 → 2`, every 2-simplex, with one
cone diagram `Δ[0]^◁ → Δ[2]`, constant at the vertex `i + 1`, for `i : Fin 2` (the vertices `1`
and `2`; no cone at `0`). -/
noncomputable def facePattern : CategoricalPattern (Δ[2] : SSet.{0}) where
  markedEdges := SSet.degenerate _ 1 ∪ {stdSimplex.edge 2 1 2 (by decide)}
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := Set.subset_union_left
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := Fin 2
  diagramBase _ := Δ[0]
  diagram i := SSet.const (stdSimplex.obj₀Equiv.symm i.succ)
  diagram_edge_mem i _ := Or.inl ⟨0, Nat.one_pos, _, stdSimplex.obj₀Equiv.symm i.succ, rfl⟩
  diagram_triangle_mem _ _ := trivial

lemma mem_degenerate_or_eq_ι₀₁ (e : (Δ[1] : SSet.{0}) _⦋1⦌) :
    e ∈ SSet.degenerate _ 1 ∨ e = ι₀₁ := by
  by_cases h : e ∈ SSet.degenerate _ 1
  · exact Or.inl h
  · rw [← mem_nonDegenerate_iff_notMem_degenerate, stdSimplex.nonDegenerate_top_dim] at h
    exact Or.inr h

lemma face_zero_ι₀₁ :
    (stdSimplex.map (SimplexCategory.δ 0)).app _ ι₀₁ = stdSimplex.edge.{0} 2 1 2 (by decide) := by
  decide

lemma face_two_ι₀₁ :
    (stdSimplex.map (SimplexCategory.δ 2)).app _ ι₀₁ = stdSimplex.edge.{0} 2 0 1 (by decide) := by
  decide

lemma edge_zero_one_not_degenerate :
    stdSimplex.edge.{0} 2 0 1 (by decide) ∉ (Δ[2] : SSet.{0}).degenerate 1 := by
  rw [← mem_nonDegenerate_iff_notMem_degenerate, stdSimplex.mem_nonDegenerate_iff_mono,
    SimplexCategory.mono_iff_injective]
  decide

/-- The face `δ⁰ : Δ[1] → Δ[2]` is compatible with `vertexPattern 1` and `facePattern`: it carries
the edge `0 → 1` to the marked `1 → 2`, and the cone at the vertex `i` to the cone at `i + 1`.
A genuine instance of `IsCompatibleMap` (HA Definition B.2.8): for the same pair of patterns the
face `δ²` is not compatible (`not_isCompatibleMap_face_two`). -/
theorem isCompatibleMap_face_zero :
    IsCompatibleMap (vertexPattern 1) facePattern (stdSimplex.map (SimplexCategory.δ 0)) := by
  refine ⟨fun e _ => ?_, fun _ _ => trivial, fun i => ⟨i, congrArg (Sigma.mk Δ[0]) ?_⟩⟩
  · rcases mem_degenerate_or_eq_ι₀₁ e with h | rfl
    · exact Or.inl (degenerate_app_apply h _)
    · exact Or.inr face_zero_ι₀₁
  · exact Eq.symm (Eq.trans (by congr 1) (const_comp _ _).symm)

/-- The face `δ² : Δ[1] → Δ[2]` is not compatible with `vertexPattern 1` and `facePattern`: it
carries the marked edge `0 → 1` to the unmarked, nondegenerate edge `0 → 1` of `Δ[2]`. -/
theorem not_isCompatibleMap_face_two :
    ¬ IsCompatibleMap (vertexPattern 1) facePattern (stdSimplex.map (SimplexCategory.δ 2)) := by
  intro h
  rcases h.map_markedEdges ι₀₁ trivial with h' | h'
  · rw [face_two_ι₀₁] at h'
    exact edge_zero_one_not_degenerate h'
  · rw [face_two_ι₀₁] at h'
    exact absurd h' (by decide)

/-- The identity of `Δ[1]` is not compatible with `full` and `minimal`: the edge `0 → 1`. -/
theorem not_isCompatibleMap_full_minimal :
    ¬ IsCompatibleMap (full Δ[1]) (minimal Δ[1]) (𝟙 _) :=
  fun h => ι₀₁_not_degenerate (h.map_markedEdges ι₀₁ trivial)

/-- The identity of `Δ[0]` is not compatible with `onePattern` and `full`: the diagram of
`onePattern` is not a diagram of `full`. -/
theorem not_isCompatibleMap_one_full : ¬ IsCompatibleMap onePattern (full Δ[0]) (𝟙 _) :=
  fun h => by obtain ⟨β, -⟩ := h.map_diagram PUnit.unit; exact PEmpty.elim β

/-- The inner horn `(Λ[2, 1])♭ ⊆ (Δ[2])♭`, over any 2-simplex, is P-anodyne (type (C1)). -/
theorem innerHorn_mem_anodyne {S : SSet.{0}} (P : CategoricalPattern S) (τ : Δ[2] ⟶ S) :
    P.anodyne (P.homOfMarking (SSet.horn 2 1).ι τ (SSet.degenerate _ 1) (SSet.degenerate _ 1)
      subset_rfl subset_rfl (fun _ h => P.degenerate_subset_markedEdges (degenerate_app_apply h _))
      fun _ h => degenerate_app_apply h _) :=
  generators_le_anodyne P _
    (Or.inl (Or.inr (MorphismProperty.ofHoms.mk (⟨2, 1, τ, by decide, by decide⟩ :
      Σ (n : ℕ) (i : Fin (n + 1)), {σ : Δ[n] ⟶ S // 0 < i ∧ i < Fin.last n}))))

/-- For `full Δ[0]`, every P-anodyne map is in the weakly saturated class of maps lifting against
`∅ → Δ[0]♯`, so `∅` has the extension property against all P-anodyne maps (it is P-fibered). -/
theorem emptyObj_hasAnodyneExtensions : (full Δ[0]).HasAnodyneExtensions emptyObj := by
  intro A B i hi g
  have hw : MorphismProperty.IsWeaklySaturated.{0} emptyLLP :=
    { toIsStableUnderCobaseChange := MorphismProperty.llp_isStableUnderCobaseChange _
      toIsStableUnderRetracts := MorphismProperty.llp_isStableUnderRetracts _
      toIsStableUnderTransfiniteComposition :=
        ⟨fun J => MorphismProperty.isStableUnderTransfiniteCompositionOfShape_llp _ J⟩ }
  have hle : (full Δ[0]).anodyne ≤ emptyLLP := sInf_le ⟨generators_le_emptyLLP, hw⟩
  have hl : HasLiftingProperty i (toTop emptyObj) := hle i hi (toTop emptyObj) rfl
  obtain ⟨⟨l, hl₁, -⟩⟩ := (hl.sq_hasLift (CommSq.mk (hom_ext_top (g ≫ toTop _) (i ≫ toTop B)))).1
  exact ⟨l, hl₁⟩

/-- `∅ → Δ[0]♭` is not P-anodyne for `full Δ[0]` (generators have nonempty sources). -/
theorem not_anodyne_emptyToPoint : ¬ (full Δ[0]).anodyne emptyToPoint := by
  intro h
  obtain ⟨l, -⟩ := emptyObj_hasAnodyneExtensions emptyToPoint h (𝟙 _)
  exact PEmpty.elim (l.hom.hom.app _ pt₀)

/-- `∅ → Δ[0]♭` is not a P-equivalence for `full Δ[0]`: against the P-fibered `∅`,
`Map♯(∅, ∅)` has a vertex and `Map♯(Δ[0]♭, ∅)` is empty. -/
theorem not_isPEquivalence_emptyToPoint : ¬ (full Δ[0]).IsPEquivalence emptyToPoint := by
  intro h
  obtain ⟨g, -⟩ := h emptyObj emptyObj_hasAnodyneExtensions
  let l : pointObj.obj ⟶ emptyObj.obj := (SSet.MarkedOver.homEquivVertex pointObj.obj
    emptyObj.obj).symm (g.app (op ⦋0⦌) (SSet.MarkedOver.homEquivVertex emptyObj.obj emptyObj.obj
      (𝟙 _)))
  exact PEmpty.elim (l.hom.app _ pt₀)

/-- Every identity is a P-equivalence: precomposition with `𝟙 X` is the identity of
`Map♯(X, Z)`, which is its own inverse up to the reflexive homotopies. -/
theorem isPEquivalence_id {S : SSet.{0}} (P : CategoricalPattern S) (X : P.MarkedOver) :
    P.IsPEquivalence (𝟙 X) := by
  intro Z _
  have h : SSet.MarkedOver.mappingPrecomp (𝟙 X : X ⟶ X).hom Z.obj = 𝟙 (mapping X Z) := by
    ext n x
    rfl
  refine ⟨𝟙 _, ⟨RelativeMorphism.Homotopy.ofEq ?_⟩, ⟨RelativeMorphism.Homotopy.ofEq ?_⟩⟩
  · exact congrArg _ ((congrArg (· ≫ 𝟙 (mapping X Z)) h).trans (Category.comp_id _))
  · exact congrArg _ ((congrArg (𝟙 (mapping X Z) ≫ ·) h).trans (Category.comp_id _))

/-- A 2-simplex of `X` whose image in `S` is not in `T` is not marked in `P_X`: the marked
2-simplices of `P_X` are the preimage of `T`, not all of them. Catches a definition that marks every 2-simplex.
Catalogue: ht-con-induced-categorical-pattern-on-an-object-over-p. -/
theorem not_mem_induced_markedTriangles {S : SSet.{0}} (P : CategoricalPattern S)
    (X : P.MarkedOver) (t : X.obj.obj _⦋2⦌) (ht : X.obj.hom.app _ t ∉ P.markedTriangles) :
    t ∉ (P.induced X).markedTriangles :=
  ht

/-- An edge of `S × S'` whose first projection is not in `M_S` is not marked in `P × P'`.
Catches a definition that marks an edge when either projection is marked.
Catalogue: ht-def-product-of-two-categorical-patterns. -/
theorem not_mem_prod_markedEdges_of_fst {S S' : SSet.{0}} (P : CategoricalPattern S)
    (P' : CategoricalPattern S') (e : (S ⊗ S') _⦋1⦌) (he : (fst S S').app _ e ∉ P.markedEdges) :
    e ∉ (P.prod P').markedEdges :=
  fun h => he h.1

/-- A map carrying some marked edge to an unmarked edge is not compatible.
Catches a definition with the clause on marked edges dropped.
Catalogue: ht-def-map-of-simplicial-sets-compatible-with-categorical-patterns. -/
theorem not_isCompatibleMap_of_edge {S S' : SSet.{0}} (P : CategoricalPattern S)
    (P' : CategoricalPattern S') (f : S ⟶ S') (e : S _⦋1⦌) (he : e ∈ P.markedEdges)
    (hf : f.app _ e ∉ P'.markedEdges) : ¬ IsCompatibleMap P P' f :=
  fun h => hf (h.map_markedEdges e he)

/-- Over `Δ[0]`, some generating P-anodyne map has a flat target (only degenerate edges marked) and
misses a 2-simplex of it: the inner horn `Λ[2, 1]♭ ⊆ Δ[2]♭` (C1). The other generators are
identities (A0, A1) or have a nondegenerate marked edge in the target (B0, C0). Catches a definition that
omits inner horns from the generators.
Catalogue: ht-def-p-anodyne-morphism. -/
theorem exists_anodyneGenerators_flat_not_surjective (P : CategoricalPattern (Δ[0] : SSet.{0})) :
    ∃ (X Y : P.MarkedOver) (f : X ⟶ Y), P.anodyneGenerators f ∧
      Y.obj.marked () = Y.obj.obj.degenerate 1 ∧
        ∃ y : Y.obj.obj _⦋2⦌, ∀ x, f.hom.hom.app _ x ≠ y := by
  refine ⟨_, _, _, Or.inl (Or.inr (MorphismProperty.ofHoms.mk (⟨2, 1, SSet.const pt₀,
    by decide, by decide⟩ : Σ (n : ℕ) (i : Fin (n + 1)),
      {σ : Δ[n] ⟶ Δ[0] // 0 < i ∧ i < Fin.last n}))), rfl, stdSimplex.objEquiv.symm (𝟙 _), ?_⟩
  intro x hx
  apply objEquiv_symm_notMem_horn_of_isIso (1 : Fin 3) (𝟙 _)
  rw [← hx]
  exact x.2

/-- Without diagrams, every generating P-anodyne map has a vertex in its source: horns are taken
only for `0 < i < n` (C1), so `Λ[0, 0] = ∅ ⊆ Δ[0]` is not a generator. Catches a definition accepting every horn
`0 ≤ i ≤ n`.
Catalogue: ht-def-p-anodyne-morphism. -/
theorem nonempty_vertex_of_anodyneGenerators {S : SSet.{0}} (P : CategoricalPattern S)
    (hP : IsEmpty P.Index) {X Y : P.MarkedOver} (f : X ⟶ Y) (hf : P.anodyneGenerators f) :
    Nonempty (X.obj.obj _⦋0⦌) := by
  rcases hf with ((((((h | h) | h) | h) | h) | h) | h)
  · cases h with | mk => exact ⟨stdSimplex.const 2 0 _⟩
  · cases h with | mk => exact ⟨(pushout.inr _ _ : (Δ[0] : SSet.{0}) ⟶ anodyneQ).app _ pt₀⟩
  · cases h with | mk => exact ⟨pt₀⟩
  · cases h with | mk α => exact (hP.false α).elim
  · cases h with | mk σ => exact ⟨horn.const σ.1 0 0 _⟩
  · cases h with | mk σ => ?_
    obtain ⟨n, i, σ, h1, h2⟩ := σ
    rcases n with _ | _ | n
    · have h1' := Fin.lt_def.1 h1; have h2' := Fin.lt_def.1 h2
      simp only [Fin.val_zero, Fin.val_last] at h1' h2'; omega
    · have h1' := Fin.lt_def.1 h1; have h2' := Fin.lt_def.1 h2
      simp only [Fin.val_zero, Fin.val_last] at h1' h2'; omega
    · exact ⟨horn.const n i 0 _⟩
  · cases h with | mk g => exact (hP.false g.1).elim

/-- `∅ → Δ[0]♭` over `Δ[0]` (every edge and 2-simplex marked, no diagrams) is not a
P-equivalence; the pattern and both objects are written out. Catches a definition that accepts any map
`Map♯(Y, Z) → Map♯(X, Z)`, with no homotopy inverse to precomposition.
Catalogue: ht-def-p-equivalence. -/
theorem not_isPEquivalence_empty_to_point_explicit :
    ¬ CategoricalPattern.IsPEquivalence
      ({ markedEdges := Set.univ, markedTriangles := Set.univ,
         degenerate_subset_markedEdges := Set.subset_univ _,
         degenerate_subset_markedTriangles := Set.subset_univ _,
         Index := PEmpty, diagramBase := PEmpty.elim, diagram := fun α => α.elim,
         diagram_edge_mem := fun α => α.elim, diagram_triangle_mem := fun α => α.elim } :
        CategoricalPattern (Δ[0] : SSet.{0}))
      (X := ⟨⟨(Functor.const _).obj PEmpty, SSet.const (stdSimplex.objEquiv.symm (𝟙 _)),
        fun _ => Set.univ, fun _ => Set.subset_univ _⟩, fun _ _ => trivial⟩)
      (Y := ⟨⟨Δ[0], 𝟙 _, fun _ => SSet.degenerate _ 1, fun _ => subset_rfl⟩, fun _ _ => trivial⟩)
      ⟨⟨SSet.const (stdSimplex.objEquiv.symm (𝟙 _)), Category.comp_id _,
        fun _ e _ => PEmpty.elim e⟩⟩ :=
  not_isPEquivalence_emptyToPoint

section ConePlumbing

open AugmentedSimplexCategory MonoidalCategory.ExternalProduct TypeCat

/-- The map to the terminal object `⦋0⦌` of `Δ₊`. -/
def toPt : (a : AugmentedSimplexCategory) → (a ⟶ WithInitial.of ⦋0⦌)
  | .of p => (SimplexCategory.const p ⦋0⦌ 0 : p ⟶ ⦋0⦌)
  | .star => WithInitial.starInitial.to _

/-- Maps to `⦋0⦌` are unique. -/
lemma toPt_unique {a : AugmentedSimplexCategory} (f g : a ⟶ WithInitial.of ⦋0⦌) : f = g := by
  cases a with
  | of p => exact Subsingleton.elim (α := p ⟶ ⦋0⦌) f g
  | star => rfl

/-- `inr` out of the unit `⦋-1⦌` is the unitor. -/
lemma inr_star (b : AugmentedSimplexCategory) : inr WithInitial.star b = (λ_ b).inv := by
  rw [inr, show WithInitial.starInitial.to WithInitial.star = 𝟙 _ from rfl, id_whiskerRight]
  exact Category.comp_id _

/-- `inr'` is a monomorphism. -/
lemma inr'_cancel {n p q : SimplexCategory} (g g' : n ⟶ q) (h : g ≫ inr' p q = g' ≫ inr' p q) :
    g = g' := by
  ext i : 3
  have := congrArg (fun m : n ⟶ _ ↦ (m.toOrderHom i : ℕ)) h
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    inr'_eval, Fin.val_cast, Fin.val_natAdd] at this
  omega

/-- `inr` is injective on maps from a nonempty ordinal. -/
lemma inr_cancel {n : SimplexCategory} {a b : AugmentedSimplexCategory}
    (g g' : WithInitial.of n ⟶ b) (h : g ≫ inr a b = g' ≫ inr a b) : g = g' := by
  cases a with
  | star => rwa [inr_star, cancel_mono] at h
  | of p =>
    cases b with
    | star => exact (g : PEmpty).elim
    | of q =>
      exact inr'_cancel g g' h

/-- A map into `p ⊕ q` missing the first summand factors through `inr'`. -/
lemma exists_comp_inr' {n p q : SimplexCategory} (h : n ⟶ tensorObjOf p q)
    (hv : ∀ i, p.len + 1 ≤ (h.toOrderHom i : ℕ)) : ∃ g : n ⟶ q, g ≫ inr' p q = h := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (n.len + 1) →o Fin (q.len + 1),
      ∀ i, (f i : ℕ) = (h.toOrderHom i : ℕ) - (p.len + 1) := by
    refine ⟨⟨fun i ↦ ⟨(h.toOrderHom i : ℕ) - (p.len + 1), ?_⟩, fun i j hij ↦ ?_⟩, fun _ ↦ rfl⟩
    · have := (h.toOrderHom i).isLt
      simp only [SimplexCategory.len_mk] at this
      omega
    · have := h.toOrderHom.monotone hij
      simp only [Fin.le_def] at this ⊢
      omega
  refine ⟨SimplexCategory.mkHom f, ?_⟩
  ext i : 3
  rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inr'_eval,
    Fin.ext_iff]
  simp only [SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk, Fin.val_cast,
    Fin.val_natAdd]
  have := hv i
  have := hf i
  omega

/-- A map whose collapse to `⦋0⦌ ⊕ ⦋0⦌` is the last vertex misses the first summand. -/
lemma le_of_comp_tensorHomOf {n p q : SimplexCategory} (h : n ⟶ tensorObjOf p q) (w : n ⟶ ⦋0⦌)
    (hw : h ≫ tensorHomOf (SimplexCategory.const p ⦋0⦌ 0) (SimplexCategory.const q ⦋0⦌ 0) =
      w ≫ inr' ⦋0⦌ ⦋0⦌) (i : Fin (n.len + 1)) : p.len + 1 ≤ (h.toOrderHom i : ℕ) := by
  have := congrArg (fun m : n ⟶ _ ↦ (m.toOrderHom i : ℕ)) hw
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    inr'_eval, Fin.val_cast, Fin.val_natAdd] at this
  by_contra hlt
  dsimp [tensorHomOf] at this
  simp only [OrderHom.id_comp, SimplexCategory.eqToHom_toOrderHom, OrderHom.comp_coe,
    OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding, Function.comp_apply,
    Fin.castOrderIso_apply, Fin.val_eq_zero, add_zero] at this
  have hx : ∀ e, Fin.cast e (h.toOrderHom i) =
      Fin.castAdd (q.len + 1) (⟨h.toOrderHom i, by omega⟩ : Fin (p.len + 1)) :=
        fun _ ↦ Fin.ext rfl
  rw [hx] at this
  erw [OrderHom.coe_mk, Fin.addCases_left] at this
  exact absurd this (by decide)

/-- A map into `p ⊕ ⦋-1⦌ = p` does not collapse onto the last vertex of `⦋0⦌ ⊕ ⦋0⦌`. -/
lemma not_comp_castAdd {n p : SimplexCategory} (h : n ⟶ p) (w : n ⟶ ⦋0⦌)
    (e : ⦋(⦋0⦌ : SimplexCategory).len + 1⦌ = ⦋0 + 0 + 1⦌)
    (hw : h ≫ (SimplexCategory.const p ⦋0⦌ 0 ≫
      (SimplexCategory.mkHom (Fin.castAddOrderEmb (0 + 1)).toOrderHom ≫ eqToHom e)) =
      w ≫ inr' ⦋0⦌ ⦋0⦌) : False := by
  have := congrArg (fun m : n ⟶ _ ↦ (m.toOrderHom 0 : ℕ)) hw
  simp only [Nat.add_zero, Nat.reduceAdd, Fin.isValue, SimplexCategory.mkHom, eqToHom_refl,
    Category.comp_id, SimplexCategory.const_comp, SimplexCategory.Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, SimplexCategory.const_apply, inr'_eval, Nat.succ_eq_add_one,
    Fin.natAdd_eq_addNat, Fin.addNat_one, Fin.cast_eq_self, Fin.val_succ, Fin.val_eq_zero,
    zero_add] at this
  exact absurd this (by decide)

/-- A map into `a ⊕ b` whose collapse to `⦋0⦌ ⊕ ⦋0⦌` is the last vertex factors through
`inr`. -/
lemma exists_comp_inr {n : SimplexCategory} {a b : AugmentedSimplexCategory}
    (h : WithInitial.of n ⟶ a ⊗ b) (w : WithInitial.of n ⟶ WithInitial.of ⦋0⦌)
    (hw : h ≫ (toPt a ⊗ₘ toPt b) = w ≫ inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌)) :
    ∃ g, g ≫ inr a b = h := by
  cases a with
  | star =>
    refine ⟨h ≫ (λ_ b).hom, ?_⟩
    rw [inr_star]
    exact (Category.assoc _ _ _).trans ((congrArg _ (λ_ b).hom_inv_id).trans (Category.comp_id _))
  | of p =>
    cases b with
    | star => exact (not_comp_castAdd h w _ hw).elim
    | of q => exact exists_comp_inr' h (le_of_comp_tensorHomOf h w hw)

/-- A simplex of the join, as an object of the colimit diagram, lies in the right factor. -/
def InRight (n : SimplexCategory)
    (f : CostructuredArrow (tensor AugmentedSimplexCategoryᵒᵖ) (op (WithInitial.of n))) : Prop :=
  ∃ g : WithInitial.of n ⟶ f.left.2.unop, g ≫ inr f.left.1.unop f.left.2.unop = f.hom.unop

open scoped Classical in
/-- The cocone reading off the right-factor part of a simplex of the join. -/
noncomputable def rightPart (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type) (n : SimplexCategory) :
    Cocone (CostructuredArrow.proj (tensor AugmentedSimplexCategoryᵒᵖ) (op (WithInitial.of n)) ⋙
      (externalProductBifunctor _ _ Type).obj (X, Y)) where
  pt := Option (Y.obj (op (WithInitial.of n)))
  ι :=
    { app f := ↾fun (p : X.obj f.left.1 × Y.obj f.left.2) ↦
        if h : InRight n f then some (Y.map h.choose.op p.2) else none
      naturality f₁ f₂ φ := by
        ext p
        have hw : f₂.hom.unop ≫ (φ.left.1.unop ⊗ₘ φ.left.2.unop) = f₁.hom.unop :=
          congrArg Quiver.Hom.unop (CostructuredArrow.w φ)
        change (if h : InRight n f₂ then some (Y.map h.choose.op (Y.map φ.left.2 p.2)) else none) =
          (if h : InRight n f₁ then some (Y.map h.choose.op p.2) else none)
        by_cases h₂ : InRight n f₂
        · have h₁ : InRight n f₁ := ⟨h₂.choose ≫ φ.left.2.unop, by
            rw [Category.assoc, ← inr_comp_tensorHom φ.left.1.unop, ← Category.assoc,
              h₂.choose_spec, hw]⟩
          have e : h₁.choose = h₂.choose ≫ φ.left.2.unop := inr_cancel _ _ (by
            rw [h₁.choose_spec, Category.assoc, ← inr_comp_tensorHom φ.left.1.unop,
              ← Category.assoc, h₂.choose_spec, hw])
          rw [dif_pos h₂, dif_pos h₁, e, op_comp, Quiver.Hom.op_unop]
          erw [CategoryTheory.Functor.map_comp_apply]
        · have h₁ : ¬ InRight n f₁ := fun ⟨g, hg⟩ ↦ h₂ (exists_comp_inr f₂.hom.unop
            (g ≫ toPt _) (by
              rw [Category.assoc, ← inr_comp_tensorHom (toPt f₁.left.1.unop)
                (toPt f₁.left.2.unop), ← Category.assoc, hg, ← hw, Category.assoc,
                MonoidalCategory.tensorHom_comp_tensorHom,
                toPt_unique (φ.left.1.unop ≫ _) (toPt _),
                toPt_unique (φ.left.2.unop ≫ _) (toPt _)]))
          rw [dif_neg h₂, dif_neg h₁] }

/-- The right-factor part of a simplex of `X ⋆ Y`, read off through the colimit formula. -/
noncomputable def rightPartOf (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type) (n : SimplexCategory)
    (s : (Augmented.presheafJoin.obj (X, Y)).obj (op (WithInitial.of n))) :
    Option (Y.obj (op (WithInitial.of n))) :=
  colimit.desc _ (rightPart X Y n) ((Functor.leftKanExtensionObjIsoColimit (tensor _)
    ((externalProductBifunctor _ _ Type).obj (X, Y)) (op (WithInitial.of n))).hom s)

open scoped Classical in
/-- A simplex of the right factor is read off as itself. -/
lemma rightPartOf_inr (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type) (n : SimplexCategory)
    (x : X.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (y : Y.obj (op (WithInitial.of n))) :
    rightPartOf X Y n ((Augmented.presheafJoinInr X Y x).app _ y) = some y := by
  have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom
    (Functor.ι_leftKanExtensionObjIsoColimit_hom (tensor _)
      ((externalProductBifunctor _ _ Type).obj (X, Y)) (op (WithInitial.of n))
      (CostructuredArrow.mk (Y := ((𝟙_ _, op (WithInitial.of n))))
        (λ_ (op (WithInitial.of n))).hom)))
  dsimp at h
  unfold rightPartOf
  erw [h, colimit.ι_desc_apply]
  have hf : InRight n (CostructuredArrow.mk (Y := ((𝟙_ _, op (WithInitial.of n))))
      (λ_ (op (WithInitial.of n))).hom) :=
    ⟨𝟙 _, (Category.id_comp _).trans (inr_star (WithInitial.of n))⟩
  change (if h : InRight n (CostructuredArrow.mk (Y := ((𝟙_ _, op (WithInitial.of n))))
      (λ_ (op (WithInitial.of n))).hom) then some (Y.map h.choose.op y) else none) = some y
  rw [dif_pos hf, inr_cancel hf.choose (𝟙 _) (hf.choose_spec.trans
    ((Category.id_comp _).trans (inr_star (WithInitial.of n))).symm), op_id]
  erw [CategoryTheory.Functor.map_id_apply]

/-- The base inclusion `K ⟶ K^◁` is a monomorphism. -/
theorem leftConeIncl_app_mono (K : SSet.{0}) : Mono (leftConeIncl.app K) := by
  have (m : SimplexCategoryᵒᵖ) : Mono ((leftConeIncl.app K).app m) :=
    (mono_iff_injective _).2 fun y y' hy ↦ by
      have := congrArg (rightPartOf _ _ m.unop) hy
      erw [rightPartOf_inr, rightPartOf_inr] at this
      exact Option.some_injective _ this
  exact NatTrans.mono_of_mono_app _

end ConePlumbing

/-- Let `K` be two points, `S = S' = K^◁`, every edge and 2-simplex marked; `P` has the one
diagram `swap^◁` and `P'` the one diagram `id`. The identity of `K^◁` is not compatible: `swap^◁`
is not a member of the family `{id}`, though it is `id` reparametrised by the automorphism `swap`
of `K`.
Catalogue: ht-def-map-of-simplicial-sets-compatible-with-categorical-patterns. -/
theorem not_isCompatibleMap_cone_swap :
    ¬ IsCompatibleMap
      ({ markedEdges := Set.univ, markedTriangles := Set.univ,
         degenerate_subset_markedEdges := Set.subset_univ _,
         degenerate_subset_markedTriangles := Set.subset_univ _,
         Index := PUnit, diagramBase := fun _ => (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2),
         diagram := fun _ => leftConeFunctor.map
           ((Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom (Fin.rev : Fin 2 → Fin 2))),
         diagram_edge_mem := fun _ _ => trivial, diagram_triangle_mem := fun _ _ => trivial } :
        CategoricalPattern (leftCone ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)) : SSet.{0}))
      ({ markedEdges := Set.univ, markedTriangles := Set.univ,
         degenerate_subset_markedEdges := Set.subset_univ _,
         degenerate_subset_markedTriangles := Set.subset_univ _,
         Index := PUnit, diagramBase := fun _ => (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2),
         diagram := fun _ => 𝟙 _,
         diagram_edge_mem := fun _ _ => trivial, diagram_triangle_mem := fun _ _ => trivial } :
        CategoricalPattern (leftCone ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)) : SSet.{0}))
      (𝟙 _) := by
  rintro ⟨-, -, h⟩
  obtain ⟨_, hβ⟩ := h PUnit.unit
  have e : leftConeFunctor.map ((Functor.const SimplexCategoryᵒᵖ).map
      (TypeCat.ofHom (Fin.rev : Fin 2 → Fin 2))) = 𝟙 _ :=
    (Category.comp_id _).symm.trans (eq_of_heq (Sigma.mk.inj hβ).2)
  have hn := leftConeIncl.naturality ((Functor.const SimplexCategoryᵒᵖ).map
    (TypeCat.ofHom (Fin.rev : Fin 2 → Fin 2)))
  rw [e, Category.comp_id] at hn
  have := leftConeIncl_app_mono ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2))
  have hs := (cancel_mono (leftConeIncl.app _)).1 (hn.trans (Category.id_comp _).symm)
  have h0 := congrArg (fun g => g.app (op ⦋0⦌) (0 : Fin 2)) hs
  change Fin.rev (0 : Fin 2) = 0 at h0
  exact absurd h0 (by decide)

end SSet.CategoricalPatternAnodyneSanity
