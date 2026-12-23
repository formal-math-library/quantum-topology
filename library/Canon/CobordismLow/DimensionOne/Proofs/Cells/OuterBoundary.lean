import Canon.CobordismLow.DimensionOne.Proofs.Cells.OuterClass
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.OuterCell

/-!
# The old part of an outer cell

An element of an outer cell has an earlier family exactly when it kills the child or misses a
level below the apex, so the old part is the boundary.  At the last vertex before the apex the
cell is one of the two pairing data, seen by the collapse.

## Main results

* `CobordismLow.DimensionOne.Cells.mem_stageBelow_outerFamily_iff`: the old part.
* `CobordismLow.DimensionOne.Cells.outerFamily_collapse`: the part at the last vertex.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {α : Type} {k m n c K : ℕ} {d : Index}

/-- An image along maps which forget every label has no components. -/
theorem not_mem_lists_pull_of_none {m' k' : ℕ} {F : Family m k} {φ : Fin m → Option (Fin m')}
    (hφ : ∀ i, φ i = none) {θ : Fin (k' + 1) →o Fin (k + 1)} {i : Fin m'} {l : List (Pt k')} :
    l ∉ (F.pull φ θ).lists i := fun h ↦ by
  obtain ⟨j, hj, -⟩ := Family.mem_lists_pull.1 h
  exact Option.some_ne_none i (hj.symm.trans (hφ j))

/-- Levels which carry the turns of a core to those of a component with that core meet every
level. -/
theorem surjective_of_core {w : Bool × List ℕ} (hw : IsCoreWord K w)
    {θ : Fin (k + 1) →o Fin (K + 1)} {x : List (Crossing k α)} (hx : IsList x)
    (ht : turns x = w.2.map (slabMap θ)) (hc : core x = w) : Function.Surjective θ := by
  have hset : (turns x).toFinset = (Finset.Icc 1 K).image (slabMap θ) := by
    ext s
    simp [ht, ← hw.toFinset_eq]
  have hinj : Set.InjOn (slabMap θ) (Finset.Icc 1 K) := by
    refine Finset.injOn_of_card_image_eq ?_
    rw [← hset, show (turns x).toFinset.card = (core x).2.toFinset.card from
      (card_toFinset_map_rank (turns x)).symm, hc, hw.toFinset_eq]
  refine surjective_of_injOn_slabMap θ hinj fun s hs ↦ (shape_eq_word hx).1.mem_bounds ?_
  exact List.mem_toFinset.1 (hset ▸ Finset.mem_image_of_mem _ hs)

/-- An element kills the child exactly when it forgets the second label. -/
theorem killsChild_iff {l : SimplexCategoryᵒᵖ} {u : Index.mk 2 (c + 1) ⟶ d} :
    KillsChild (n := c) (d := d) (l := l) u ↔ homLabels u 1 = none :=
  ⟨fun h ↦ (congrArg (finSuccEquiv d.1) h).trans finSuccEquiv_zero,
    fun h ↦ (finSuccEquiv d.1).injective (h.trans finSuccEquiv_zero.symm)⟩

/-- An element which is not earlier meets every level below the apex and keeps the child. -/
theorem labels_span_of_not_mem (p : Parent n c (c + 1)) {l : SimplexCategoryᵒᵖ}
    {u : Index.mk 2 (c + 1) ⟶ d} (hu : IsOuterHom u)
    (h : ¬ (stageBelow (mkStage n (c + 1) (c + 1))).Mem
      (outerFamily p.outerTop p.outerBottom u)) :
    homLabels u 1 ≠ none ∧ elementSpan (n := c) (d := d) (l := l) u = Finset.univ := by
  rcases outer_cases p u h with ⟨⟨j, hj⟩, β, x, hT⟩ | ⟨θ, γ, x, s, hB⟩
  · refine ⟨fun e ↦ Option.some_ne_none β (hT.label.symm.trans ((hu j hj).trans e)),
      Finset.eq_univ_of_forall fun i ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩⟩
    exact surjective_of_core (θ := homLevels u) p.2.1
      ((outerFamily p.outerTop p.outerBottom u).isList β x hT.mem) hT.turns_eq hT.core_eq i.castSucc
  · refine ⟨fun e ↦ Option.some_ne_none γ (hB.label.symm.trans e),
      Finset.eq_univ_of_forall fun i ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩⟩
    obtain ⟨y, hy⟩ := surjective_of_core (θ := θ) (childWord_spec p.2.1 p.2.2.1).1
      ((outerFamily p.outerTop p.outerBottom u).isList γ x hB.mem) hB.turns_eq hB.core_eq i
    refine ⟨y, ?_⟩
    change homLevels u y = i.castSucc
    rw [hB.levels, ← Fin.succAbove_last_apply, ← hy]
    rfl

/-- An element which meets every level below the apex and keeps the child is not earlier. -/
theorem not_mem_of_labels_span (p : Parent n c (c + 1)) {l : SimplexCategoryᵒᵖ}
    {u : Index.mk 2 (c + 1) ⟶ d} (hu : IsOuterHom u) (hlab : homLabels u 1 ≠ none)
    (hspan : elementSpan (n := c) (d := d) (l := l) u = Finset.univ) :
    ¬ (stageBelow (mkStage n (c + 1) (c + 1))).Mem
      (outerFamily p.outerTop p.outerBottom u) := fun hmem ↦ by
  obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 hlab
  have hlevel : ∀ i : Fin (c + 1), ∃ x, homLevels u x = i.castSucc := fun i ↦
    (Finset.mem_filter.1 (hspan ▸ Finset.mem_univ i :
      i ∈ elementSpan (n := c) (d := d) (l := l) u)).2
  by_cases hmeet : ∃ x, homLevels u x = Fin.last (c + 1)
  · rw [outerFamily_of_meets hmeet] at hmem
    obtain ⟨s, hs⟩ := exists_section_orderHom (θ := homLevels u)
      (Fin.lastCases hmeet hlevel)
    obtain ⟨l₀, hl₀, hshape⟩ := p.exists_lists_outerTop
    have h' := (stageBelow (mkStage n (c + 1) (c + 1))).mem_pull (fun i ↦ some i) s hmem
    rw [Family.pull_pull, hs] at h'
    refine lt_irrefl (mkStage n (c + 1) (c + 1)) (LowerSet.mem_Iio_iff.1
      ((p.spec_of_shape hshape).1 ▸ h' γ l₀ (Family.mem_lists_pull.2 ⟨0, ?_, l₀,
        hl₀ ▸ Finset.mem_singleton_self l₀, ?_⟩)))
    · obtain ⟨x, hx⟩ := hmeet
      rw [hu x hx, hγ]
      rfl
    · rw [pieces_id (p.outerTop.isList 0 l₀ (hl₀ ▸ Finset.mem_singleton_self l₀))]
      exact List.mem_singleton_self l₀
  · obtain ⟨θ, hθ⟩ := exists_comp_faceMap (homLevels u) fun x hx ↦ hmeet ⟨x, hx⟩
    rw [outerFamily_of_eq hθ] at hmem
    obtain ⟨s, hs⟩ := exists_section_orderHom (θ := θ) fun i ↦ by
      obtain ⟨x, hx⟩ := hlevel i
      exact ⟨x, Fin.castSucc_injective _ (by rw [← hx, hθ, ← Fin.succAbove_last_apply]; rfl)⟩
    obtain ⟨-, x₀, -, hx₀, -, hshape⟩ := p.exists_lists_outerBottom
    have h' := (stageBelow (mkStage n (c + 1) (c + 1))).mem_pull (fun i ↦ some i) s hmem
    rw [Family.pull_pull, hs] at h'
    refine lt_irrefl (mkStage n (c + 1) (c + 1)) (LowerSet.mem_Iio_iff.1
      ((p.spec_child hshape).1 ▸ h' γ x₀ (Family.mem_lists_pull.2 ⟨1, ?_, x₀,
        hx₀ ▸ Finset.mem_singleton_self x₀, ?_⟩)))
    · rw [hγ]
      rfl
    · rw [pieces_id (p.outerBottom.isList 1 x₀ (hx₀ ▸ Finset.mem_singleton_self x₀))]
      exact List.mem_singleton_self x₀

/-- An element of an outer cell is old exactly on the boundary. -/
theorem mem_stageBelow_outerFamily_iff (p : Parent n c (c + 1)) {l : SimplexCategoryᵒᵖ}
    {u : Index.mk 2 (c + 1) ⟶ d} (hu : IsOuterHom u) :
    (stageBelow (mkStage n (c + 1) (c + 1))).Mem (outerFamily p.outerTop p.outerBottom u) ↔
      (outerBoundary c).Mem (d := d) (l := l) u := by
  refine Iff.trans ?_ mem_outerPart.symm
  rw [and_iff_right (isOuter_iff.2 hu), killsChild_iff]
  constructor
  · intro h
    by_cases hk : homLabels u 1 = none
    · exact Or.inl hk
    refine Or.inr (Or.inr (LowerSet.mem_Iio_iff.2 (lt_of_le_of_ne (Finset.subset_univ _) ?_)))
    exact fun e ↦ not_mem_of_labels_span p hu hk e h
  · intro h
    by_contra hb
    obtain ⟨hk, hspan⟩ := labels_span_of_not_mem (l := l) p hu hb
    rcases h with h | h | h
    · exact hk h
    · exact Finset.notMem_empty (0 : Fin (c + 1)) (h ▸ hspan ▸ Finset.mem_univ _)
    · exact (LowerSet.mem_Iio_iff.1 h).ne hspan

/-- At the last vertex before the apex an outer cell is a pairing datum seen by the collapse. -/
theorem outerFamily_collapse (p : Parent n c (c + 1)) {P₀ : Family 2 0} {E₀ : Family 1 1}
    (hP : p.outerBottom.pull some (OrderHom.const (Fin 1) (Fin.last c)) = P₀)
    (hE : p.outerTop.pull some (lastEdge c) = E₀) {l : SimplexCategoryᵒᵖ}
    {u : Index.mk 2 (c + 1) ⟶ d} (h : (outerBase c).Mem (d := d) (l := l) u) :
    outerFamily p.outerTop p.outerBottom u =
      outerFamily E₀ P₀ (((vertexPull (collapseVertices c)).app d).app l u :
        Index.mk 2 (0 + 1) ⟶ d) := by
  obtain ⟨hu, h⟩ := mem_outerPart.1 h
  set u' : Index.mk 2 (0 + 1) ⟶ d := ((vertexPull (collapseVertices c)).app d).app l u
  have hlevels : homLevels u' = (collapseVertices c).comp (homLevels u) := rfl
  have hlab : homLabels u' = homLabels u :=
    congrArg Lists.labelMap (Category.id_comp u.1)
  have hspan : ∀ x i, homLevels u x = Fin.castSucc i → homLabels u 1 ≠ none →
      i = Fin.last c := fun x i hx hne ↦ by
    have hi : i ∈ elementSpan (n := c) (d := d) (l := l) u :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, x, hx⟩
    rcases h with h | h | h
    · exact absurd (killsChild_iff.1 h) hne
    · exact absurd (h ▸ hi) (Finset.notMem_empty i)
    · exact Finset.mem_singleton.1 (LowerSet.mem_Iic_iff.1 h hi)
  by_cases hmeet : ∃ x, homLevels u x = Fin.last (c + 1)
  · obtain ⟨x₁, hx₁⟩ := hmeet
    have hx₁' : homLevels u' x₁ = Fin.last (0 + 1) := (if_pos hx₁).trans rfl
    rw [outerFamily_of_meets ⟨x₁, hx₁⟩, outerFamily_of_meets ⟨x₁, hx₁'⟩, ← hE, Family.pull_pull,
      hlab]
    change p.outerTop.pull _ _ = p.outerTop.pull (fun _ ↦ homLabels u 0) _
    by_cases hk : homLabels u 1 = none
    · have h0 : homLabels u 0 = none := (isOuter_iff.1 hu x₁ hx₁).trans hk
      exact Family.ext (funext fun i ↦ Finset.ext fun y ↦ iff_of_false
        (not_mem_lists_pull_of_none fun _ ↦ h0) (not_mem_lists_pull_of_none fun _ ↦ h0))
    · refine congrArg (p.outerTop.pull _) (OrderHom.ext _ _ (funext fun x ↦ ?_))
      change homLevels u x = lastEdge c (collapseVertices c (homLevels u x))
      refine Fin.lastCases (motive := fun y ↦ homLevels u x = y →
        y = lastEdge c (collapseVertices c y)) (fun _ ↦ ?_) (fun i hi ↦ ?_) (homLevels u x) rfl
      · rw [show collapseVertices c (Fin.last (c + 1)) = 1 from if_pos rfl]
        rfl
      · rw [hspan x i hi hk, show collapseVertices c (Fin.last c).castSucc = 0 from
          if_neg (Fin.castSucc_ne_last _)]
        rfl
  · obtain ⟨θ, hθ⟩ := exists_comp_faceMap (homLevels u) fun x hx ↦ hmeet ⟨x, hx⟩
    rw [outerFamily_of_eq hθ, outerFamily_of_eq (θ := toPoint _)
      (OrderHom.ext _ _ (funext fun x ↦ ?_)), hlab]
    · by_cases hk : homLabels u 1 = none
      · exact p.outerBottom_strand hP _ hk θ
      · rw [← hP, Family.pull_pull]
        refine congrArg (p.outerBottom.pull _) (OrderHom.ext _ _ (funext fun x ↦ ?_))
        refine hspan x (θ x) ?_ hk
        rw [hθ, ← Fin.succAbove_last_apply]
        rfl
    · exact (if_neg fun e ↦ hmeet ⟨x, e⟩).trans rfl

end CobordismLow.DimensionOne.Cells
