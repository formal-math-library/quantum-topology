import Canon.Bridge.Proofs.HigherCat.DeloopDense.Layers

/-!
# Separating marks into layers

A pointed map from `⟨n⟩` into the cells of a multi-index with a new entry `⦋1⦌` lifts uniquely to
the cells with the new entry `⦋n⦌`, so that the long edge gives the map back and the `j`-th edge of
the spine its restriction to the `j`-th point: the point `j` goes into the layer `j`.

## Main definitions and results

* `HigherCat.Bridge.layerFunctor`, `HigherCat.Bridge.layerEdge`: the functor that puts in the
  layers and the maps given by edges of the new entry.
* `HigherCat.Bridge.existsUnique_layerLift`: the lift.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open InfinityCat

variable (m k : ℕ)

/-- The index category of the pointed `E_m`-monoidal structures. -/
abbrev PointedIndex : Type := Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ

/-- The index functor of the pointed `E_m`-monoidal structures. -/
abbrev pointedIndex : PointedIndex m k ⥤ SegalGamma × (Fin k → SimplexCategory)ᵒᵖ :=
  arrowFunctor (deloopIndexUnit m k)

/-- The functor that puts the entry `a` in. -/
abbrev layerFunctor (a : SimplexCategory) : PointedIndex m k ⥤ PointedIndex (m + 1) k :=
  (𝟭 (Fin 2)).prod (layerIndex m k a).op

/-- An edge of the new entry gives a map from the layers to the insertion. -/
def layerEdge {a : SimplexCategory} (φ : ⦋1⦌ ⟶ a) :
    layerFunctor m k a ⟶ layerFunctor m k ⦋1⦌ :=
  NatTrans.prod (𝟙 (𝟭 (Fin 2))) (NatTrans.op (layerIndexMap m k φ))

/-- The long edge. -/
def longEdge (n : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.mkOfLe 0 (Fin.last n) (Fin.zero_le _)

/-- The pointed map of `⟨n⟩` that keeps the point `j` alone. -/
def keepPoint (n : ℕ) (j : Fin n) : @Quiver.Hom SegalGamma _ n n :=
  FinPtd.gammaHom fun i => if i = j then some i else none

/-- Morphisms of `Γ` agree when they agree away from the base point. -/
theorem gammaHom_ext {a b : SegalGamma} {f g : a ⟶ b}
    (h : ∀ i : Fin a, f.hom.toFun i.succ = g.hom.toFun i.succ) : f = g := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  exact funext (Fin.cases (f.hom.map_point.trans g.hom.map_point.symm) h)

/-- A composite of morphisms of `Γ` at a point. -/
theorem gamma_comp_apply {a b c : SegalGamma} (f : a ⟶ b) (g : b ⟶ c) (x) :
    (f ≫ g).hom.toFun x = g.hom.toFun (f.hom.toFun x) := rfl

variable {m k}

/-- The number of cells among the first `m` entries. -/
abbrev cellCount (K : Fin (m + k) → SimplexCategory) : ℕ := DeltaN.numCells (head K).shape

/-- The number of a cell among the pointed cells. -/
def cellMark {K : Fin (m + k) → SimplexCategory} (c : DeltaN.Cell (head K).shape) :
    Fin (cellCount K + 1) :=
  Fin.succ (DeltaN.cellEquiv (head K).shape c)

/-- A point is the base point or the number of a cell. -/
theorem eq_zero_or_exists_cellMark {K : Fin (m + k) → SimplexCategory}
    (x : Fin (cellCount K + 1)) :
    x = 0 ∨ ∃ c, cellMark c = x := by
  refine Fin.cases (motive := fun x => x = 0 ∨ ∃ c, cellMark c = x) (Or.inl rfl) (fun i => ?_) x
  exact Or.inr ⟨(DeltaN.cellEquiv (head K).shape).symm i,
    congrArg Fin.succ ((DeltaN.cellEquiv (head K).shape).apply_symm_apply i)⟩

/-- The map of pointed cells given by a map of multi-indices. -/
theorem pointedIndex_map_cellMark {K K' : Fin (m + k) → SimplexCategory} (g : K' ⟶ K)
    (c : DeltaN.Cell (head K).shape) :
    ((pointedIndex m k).map ((𝟙 (1 : Fin 2), g.op) :
        ((1 : Fin 2), op K) ⟶ ((1 : Fin 2), op K'))).1.hom.toFun (cellMark c) =
      (DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map g) c).elim 0 cellMark := by
  let f := (headIndex m k ⋙ DeltaN.lift.{0} m).map g
  have key : (Option.map (DeltaN.cellEquiv (head K').shape) (DeltaN.cutCell f
      ((DeltaN.cellEquiv (head K).shape).symm (DeltaN.cellEquiv (head K).shape c)))).elim 0
        Fin.succ = (DeltaN.cutCell f c).elim 0 cellMark := by
    rw [Equiv.symm_apply_apply]
    cases DeltaN.cutCell f c <;> rfl
  refine Eq.trans ?_ key
  rfl

variable {n : ℕ}

/-- Where the edge of the new entry sends a layered cell. -/
theorem layerEdge_cellMark {K : Fin (m + k) → SimplexCategory} (φ : ⦋1⦌ ⟶ ⦋n⦌)
    (c : DeltaN.Cell (head K).shape) (t : Fin n) :
    ((pointedIndex (m + 1) k).map ((layerEdge m k φ).app ((1 : Fin 2), op K))).1.hom.toFun
        (cellMark (layerCell m k ⦋n⦌ K c t)) =
      if φ.toOrderHom 0 ≤ t.castSucc ∧ t.succ ≤ φ.toOrderHom 1 then
        cellMark (layerCell m k ⦋1⦌ K c 0) else 0 := by
  refine (pointedIndex_map_cellMark ((layerIndexMap m k φ).app K) _).trans ?_
  split_ifs with h
  · exact congrArg (fun o => Option.elim o 0 cellMark)
      ((cutCell_layerIndexMap m k ⦋1⦌ K φ c c t 0).2 ⟨rfl, h⟩)
  · cases hc : DeltaN.cutCell ((headIndex (m + 1) k ⋙ DeltaN.lift.{0} (m + 1)).map
        ((layerIndexMap m k φ).app K)) (layerCell m k ⦋n⦌ K c t) with
    | none => rfl
    | some d =>
      obtain ⟨c', s, rfl⟩ := exists_layerCell_eq m k ⦋1⦌ K d
      obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact absurd ((cutCell_layerIndexMap m k ⦋1⦌ K φ c c' t 0).1 hc).2 h

/-- The long edge covers every layer. -/
theorem longEdge_covers (t : Fin n) :
    (longEdge n).toOrderHom 0 ≤ t.castSucc ∧ t.succ ≤ (longEdge n).toOrderHom 1 :=
  ⟨Fin.zero_le _, Fin.le_last _⟩

/-- An edge of the spine covers its own layer alone. -/
theorem spine_covers_iff (j t : Fin n) :
    ((SimplexCategory.mkOfSucc j).toOrderHom 0 ≤ t.castSucc ∧
      t.succ ≤ (SimplexCategory.mkOfSucc j).toOrderHom 1) ↔ t = j := by
  rw [SimplexCategory.mkOfSucc_homToOrderHom_zero, SimplexCategory.mkOfSucc_homToOrderHom_one]
  simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  omega

/-- A pointed map into the cells with the new entry `⦋1⦌` lifts uniquely into the layered cells. -/
theorem existsUnique_layerLift_cells (K : Fin (m + k) → SimplexCategory)
    (β : @Quiver.Hom SegalGamma _ n
      ((pointedIndex (m + 1) k).obj ((layerFunctor m k ⦋1⦌).obj ((1 : Fin 2), op K))).1) :
    ∃! y : @Quiver.Hom SegalGamma _ n
        ((pointedIndex (m + 1) k).obj ((layerFunctor m k ⦋n⦌).obj ((1 : Fin 2), op K))).1,
      y ≫ ((pointedIndex (m + 1) k).map ((layerEdge m k (longEdge n)).app _)).1 = β ∧
        ∀ j, y ≫ ((pointedIndex (m + 1) k).map
          ((layerEdge m k (SimplexCategory.mkOfSucc j)).app _)).1 = keepPoint n j ≫ β := by
  have hb : ∀ i : Fin n, β.hom.toFun i.succ = 0 ∨
      ∃ c, cellMark (layerCell m k ⦋1⦌ K c 0) = β.hom.toFun i.succ := fun i => by
    refine (eq_zero_or_exists_cellMark (β.hom.toFun i.succ)).imp id ?_
    rintro ⟨d, hd⟩
    obtain ⟨c, s, rfl⟩ := exists_layerCell_eq m k ⦋1⦌ K d
    obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨c, hd⟩
  have hk : ∀ j i : Fin n, (keepPoint n j ≫ β).hom.toFun i.succ =
      if i = j then β.hom.toFun i.succ else 0 := fun j i => by
    rw [gamma_comp_apply, keepPoint, FinPtd.gammaHom_succ]
    split_ifs with h
    · rfl
    · exact β.hom.map_point
  let L := (pointedIndex (m + 1) k).obj ((layerFunctor m k ⦋n⦌).obj ((1 : Fin 2), op K))
  have hy : ∀ i : Fin n, ∃ x : Fin (cellCount ((layerIndex m k ⦋n⦌).obj K) + 1),
      ((pointedIndex (m + 1) k).map
        ((layerEdge m k (longEdge n)).app ((1 : Fin 2), op K))).1.hom.toFun x =
          β.hom.toFun i.succ ∧
        ∀ j, ((pointedIndex (m + 1) k).map
          ((layerEdge m k (SimplexCategory.mkOfSucc j)).app ((1 : Fin 2), op K))).1.hom.toFun x =
            if i = j then β.hom.toFun i.succ else 0 := fun i => by
    rcases hb i with h | ⟨c, hc⟩
    · refine ⟨0, (Pointed.Hom.map_point _).trans h.symm, fun j => ?_⟩
      refine (Pointed.Hom.map_point _).trans ?_
      rw [h]
      exact (ite_self _).symm
    · refine ⟨cellMark (layerCell m k ⦋n⦌ K c i), ?_, fun j => ?_⟩
      · exact (layerEdge_cellMark _ c i).trans ((if_pos (longEdge_covers i)).trans hc)
      · refine (layerEdge_cellMark _ c i).trans ?_
        simp only [spine_covers_iff, hc]
        exact if_congr Iff.rfl rfl rfl
  choose x hx hxs using hy
  refine ⟨InducedCategory.homMk ⟨Fin.cases
      (motive := fun _ => Fin (cellCount ((layerIndex m k ⦋n⦌).obj K) + 1)) 0 x, rfl⟩,
    ⟨gammaHom_ext fun i => hx i,
    fun j => gammaHom_ext fun i => (hxs i j).trans (hk j i).symm⟩, ?_⟩
  rintro y ⟨hy₁, hy₂⟩
  refine gammaHom_ext fun i => ?_
  show y.hom.toFun i.succ = x i
  have hl := congrArg (fun f : @Quiver.Hom SegalGamma _ _ _ => f.hom.toFun i.succ) hy₁
  have hs := fun j =>
    (congrArg (fun f : @Quiver.Hom SegalGamma _ _ _ => f.hom.toFun i.succ) (hy₂ j)).trans
    (hk j i)
  have inj : ∀ u v : Fin (cellCount ((layerIndex m k ⦋n⦌).obj K) + 1),
      ((pointedIndex (m + 1) k).map
        ((layerEdge m k (longEdge n)).app ((1 : Fin 2), op K))).1.hom.toFun u =
        ((pointedIndex (m + 1) k).map
          ((layerEdge m k (longEdge n)).app ((1 : Fin 2), op K))).1.hom.toFun v →
      (∀ j, ((pointedIndex (m + 1) k).map
          ((layerEdge m k (SimplexCategory.mkOfSucc j)).app ((1 : Fin 2), op K))).1.hom.toFun u =
        ((pointedIndex (m + 1) k).map
          ((layerEdge m k (SimplexCategory.mkOfSucc j)).app ((1 : Fin 2), op K))).1.hom.toFun v) →
        u = v := by
    intro u v hl hs
    have hz : ∀ w : Fin (cellCount ((layerIndex m k ⦋n⦌).obj K) + 1),
        w = 0 ∨ ∃ c t, cellMark (layerCell m k ⦋n⦌ K c t) = w :=
      fun w => (eq_zero_or_exists_cellMark w).imp id fun ⟨d, hd⟩ => by
        obtain ⟨c, t, rfl⟩ := exists_layerCell_eq m k ⦋n⦌ K d
        exact ⟨c, t, hd⟩
    have hval : ∀ c (t : Fin n),
        ((pointedIndex (m + 1) k).map
          ((layerEdge m k (longEdge n)).app ((1 : Fin 2), op K))).1.hom.toFun
          (cellMark (layerCell m k ⦋n⦌ K c t)) = cellMark (layerCell m k ⦋1⦌ K c 0) :=
      fun c t => (layerEdge_cellMark _ c t).trans (if_pos (longEdge_covers t))
    rcases hz u with rfl | ⟨c, t, rfl⟩ <;> rcases hz v with rfl | ⟨c', t', rfl⟩
    · rfl
    · exact absurd ((hval c' t').symm.trans (hl.symm.trans (Pointed.Hom.map_point _)))
        (Fin.succ_ne_zero _)
    · exact absurd ((hval c t).symm.trans (hl.trans (Pointed.Hom.map_point _)))
        (Fin.succ_ne_zero _)
    · have hc : c = c' := by
        have e := (DeltaN.cellEquiv _).injective (Fin.succ_injective _
          ((hval c t).symm.trans (hl.trans (hval c' t'))))
        funext i
        have e' := congrArg Fin.val (congrFun e i.castSucc)
        rw [val_layerCell_castSucc, val_layerCell_castSucc] at e'
        exact Fin.ext e'
      subst hc
      have e := ((layerEdge_cellMark _ c t).symm.trans (hs t)).trans (layerEdge_cellMark _ c t')
      simp only [spine_covers_iff, if_pos] at e
      split_ifs at e with h
      · rw [h]
      · exact absurd e (Fin.succ_ne_zero _)
  exact inj _ _ (hl.trans (hx i).symm) fun j => (hs j).trans (hxs i j).symm

/-- The second component of the index functor over the unit. -/
theorem pointedIndex_map_snd_zero {K K' : (Fin (m + k) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    ((pointedIndex m k).map ((𝟙 (0 : Fin 2), g) : ((0 : Fin 2), K) ⟶ ((0 : Fin 2), K'))).2 =
      (tailIndex m k).op.map g :=
  Category.id_comp _

/-- The second component of the index functor over the cells. -/
theorem pointedIndex_map_snd_one {K K' : (Fin (m + k) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    ((pointedIndex m k).map ((𝟙 (1 : Fin 2), g) : ((1 : Fin 2), K) ⟶ ((1 : Fin 2), K'))).2 =
      (tailIndex m k).op.map g :=
  Category.id_comp _

/-- Edges of the new entry are isomorphisms on the last `k` entries. -/
theorem isIso_layerEdge_snd (φ : ⦋1⦌ ⟶ ⦋n⦌) (d : PointedIndex m k) :
    IsIso ((pointedIndex (m + 1) k).map ((layerEdge m k φ).app d)).2 := by
  have h : ∀ K, IsIso ((tailIndex (m + 1) k).map ((layerIndexMap m k φ).app K)) := fun K => by
    refine (isIso_pi_iff _).2 fun j => ?_
    have e : insertSlotIndex m k (Fin.natAdd (m + 1) j) = some (Fin.natAdd m j) := by
      simp [insertSlotIndex]
    show IsIso ((selectWithEntry φ (insertSlotIndex m k (Fin.natAdd (m + 1) j))).app K)
    generalize insertSlotIndex m k (Fin.natAdd (m + 1) j) = o at e ⊢
    subst e
    exact inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨ε, K⟩ := d
  have := h K.unop
  have hop : IsIso ((tailIndex (m + 1) k).op.map ((layerIndexMap m k φ).app K.unop).op) :=
    inferInstanceAs (IsIso ((tailIndex (m + 1) k).map ((layerIndexMap m k φ).app K.unop)).op)
  revert ε
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rwa [← pointedIndex_map_snd_zero] at hop
  · rwa [← pointedIndex_map_snd_one] at hop

/-- A morphism into the insertion lifts uniquely into the layers, along the long edge and the
edges of the spine. -/
theorem existsUnique_layerLift (x : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ)
    (d : PointedIndex m k)
    (β : x ⟶ (pointedIndex (m + 1) k).obj ((layerFunctor m k ⦋1⦌).obj d)) :
    ∃! y : x ⟶ (pointedIndex (m + 1) k).obj ((layerFunctor m k ⦋x.1⦌).obj d),
      y ≫ (pointedIndex (m + 1) k).map ((layerEdge m k (longEdge x.1)).app d) = β ∧
        ∀ j : Fin x.1, y ≫ (pointedIndex (m + 1) k).map
            ((layerEdge m k (SimplexCategory.mkOfSucc j)).app d) =
          (Prod.mkHom (keepPoint x.1 j) (𝟙 x.2) : x ⟶ x) ≫ β := by
  obtain ⟨n, K₀⟩ := x
  have hs := fun φ : ⦋1⦌ ⟶ ⦋n⦌ => isIso_layerEdge_snd φ d
  have hsnd : ∀ φ ψ : ⦋1⦌ ⟶ ⦋n⦌,
      ((pointedIndex (m + 1) k).map ((layerEdge m k φ).app d)).2 =
        ((pointedIndex (m + 1) k).map ((layerEdge m k ψ).app d)).2 := by
    intro φ ψ
    have h : ∀ K, (tailIndex (m + 1) k).map ((layerIndexMap m k φ).app K) =
        (tailIndex (m + 1) k).map ((layerIndexMap m k ψ).app K) := fun K => funext fun j => by
      have e : insertSlotIndex m k (Fin.natAdd (m + 1) j) = some (Fin.natAdd m j) := by
        simp [insertSlotIndex]
      show (selectWithEntry φ (insertSlotIndex m k (Fin.natAdd (m + 1) j))).app K =
        (selectWithEntry ψ (insertSlotIndex m k (Fin.natAdd (m + 1) j))).app K
      generalize insertSlotIndex m k (Fin.natAdd (m + 1) j) = o at e ⊢
      subst e
      rfl
    obtain ⟨ε, K⟩ := d
    have e := congrArg Quiver.Hom.op (h K.unop)
    clear hs β
    revert ε
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (pointedIndex_map_snd_zero _).trans (e.trans (pointedIndex_map_snd_zero _).symm)
    · exact (pointedIndex_map_snd_one _).trans (e.trans (pointedIndex_map_snd_one _).symm)
  have hfst : ∃! y₁, y₁ ≫ ((pointedIndex (m + 1) k).map
        ((layerEdge m k (longEdge n)).app d)).1 = β.1 ∧
      ∀ j : Fin n, y₁ ≫ ((pointedIndex (m + 1) k).map
        ((layerEdge m k (SimplexCategory.mkOfSucc j)).app d)).1 = keepPoint n j ≫ β.1 := by
    obtain ⟨ε, K⟩ := d
    fin_cases ε
    · have : ∀ (a : SegalGamma) (f g : a ⟶ (0 : ℕ)), f = g := fun a f g =>
        gammaHom_ext fun i => Subsingleton.elim (α := Fin 1) _ _
      exact ⟨InducedCategory.homMk ⟨fun _ => 0, rfl⟩, ⟨this _ _ _, fun j => this _ _ _⟩,
        fun _ _ => this _ _ _⟩
    · exact existsUnique_layerLift_cells K.unop β.1
  obtain ⟨y₁, ⟨h₁, h₂⟩, hu⟩ := hfst
  let e := @asIso _ _ _ _ _ (hs (longEdge n))
  refine ⟨Prod.mkHom y₁ (β.2 ≫ e.inv), ⟨?_, fun j => ?_⟩, ?_⟩
  · exact CategoryTheory.Prod.hom_ext h₁ ((Category.assoc _ _ _).trans
      ((congrArg (β.2 ≫ ·) e.inv_hom_id).trans (Category.comp_id _)))
  · refine CategoryTheory.Prod.hom_ext (h₂ j) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (β.2 ≫ ·) ?_).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    exact (congrArg (e.inv ≫ ·) (hsnd _ (longEdge n))).trans e.inv_hom_id
  · rintro y ⟨hy₁, hy₂⟩
    refine CategoryTheory.Prod.hom_ext (hu _ ⟨congrArg Prod.fst hy₁,
      fun j => congrArg Prod.fst (hy₂ j)⟩) ?_
    exact (Iso.eq_comp_inv e).2 (congrArg Prod.snd hy₁)

end HigherCat.Bridge
