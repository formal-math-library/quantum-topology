import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldGrid
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping

/-!
# The folded grids cut out by a lower set of vertices

For a pair of simplices `k` and a lower set `U` of its vertices, the maps into `k` give folded
grids: their cells are the pairs of edges whose lower corner goes into `U`, and a cell is on the
fold when its upper corner does not. This is functorial and commutes with changes of `k`.

## Main definitions

* `Canon.FoldGrid.ofLower`
* `Canon.FoldGrid.foldEdges`

## Main results

* `Canon.FoldGrid.ofLower_comp_map`
-/

open CategoryTheory Opposite

namespace Canon.FoldGrid

variable {k k' : MultiSimplex 2} (U : LowerSet (∀ i, Fin ((k i).len + 1)))

/-- The vertices whose images lie in a lower set form a lower set. -/
def pullLower (g : k' ⟶ k) : LowerSet (∀ i, Fin ((k' i).len + 1)) where
  carrier := {v | (fun i ↦ (g i).toOrderHom (v i)) ∈ U}
  lower' _ _ hle hv := U.lower (fun i ↦ (g i).toOrderHom.monotone (hle i)) hv

/-- The lower corner of a pair of edges, in `k`. -/
def low (c : Over k) (β : Fin (∏ i, (c.left i).len)) : ∀ i, Fin ((k i).len + 1) :=
  fun i ↦ (c.hom i).toOrderHom (finPiFinEquiv.symm β i).castSucc

/-- The upper corner of a pair of edges, in `k`. -/
def high (c : Over k) (β : Fin (∏ i, (c.left i).len)) : ∀ i, Fin ((k i).len + 1) :=
  fun i ↦ (c.hom i).toOrderHom (finPiFinEquiv.symm β i).succ

theorem low_le_high (c : Over k) (β : Fin (∏ i, (c.left i).len)) : low c β ≤ high c β :=
  fun i ↦ (c.hom i).toOrderHom.monotone (Fin.castSucc_le_succ _)

/-- A pair of edges as a cell of the quadrant. -/
def edgeCoord (v : MultiSimplex 2) : Fin (∏ i, (v i).len) ↪ ℕ × ℕ where
  toFun β := ((finPiFinEquiv.symm β 0).val, (finPiFinEquiv.symm β 1).val)
  inj' _ _ e := finPiFinEquiv.symm.injective (funext fun i ↦ by
    fin_cases i
    · exact Fin.ext (congrArg Prod.fst e)
    · exact Fin.ext (congrArg Prod.snd e))

variable {U}

theorem high_le_high {c : Over k} {β β' : Fin (∏ i, (c.left i).len)}
    (h : edgeCoord c.left β ≤ edgeCoord c.left β') : high c β ≤ high c β' := fun i ↦
  (c.hom i).toOrderHom.monotone (Fin.succ_le_succ_iff.2 (by
    fin_cases i
    · exact (Prod.le_def.1 h).1
    · exact (Prod.le_def.1 h).2))

theorem high_le_low {c : Over k} {β β' : Fin (∏ i, (c.left i).len)}
    (h : (edgeCoord c.left β).1 < (edgeCoord c.left β').1)
    (h' : (edgeCoord c.left β).2 < (edgeCoord c.left β').2) : high c β ≤ low c β' := fun i ↦
  (c.hom i).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 (by
    fin_cases i
    · exact h
    · exact h'))

variable (U)

open Classical in
/-- The folded grid over a map into `k`. -/
noncomputable def lowerGrid (c : Over k) : FoldGrid where
  cells := (Finset.univ.filter fun β ↦ low c β ∈ U).map (edgeCoord c.left)
  inner := (Finset.univ.filter fun β ↦ high c β ∈ U).map (edgeCoord c.left)
  inner_subset := Finset.map_subset_map.2 fun β h ↦ Finset.mem_filter.2
    ⟨Finset.mem_univ _, U.lower (low_le_high c β) (Finset.mem_filter.1 h).2⟩
  inner_mono _ hq _ hq' hle := by
    obtain ⟨β, -, rfl⟩ := Finset.mem_map.1 hq
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_map.1 hq'
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, U.lower (high_le_high hle) (Finset.mem_filter.1 hβ').2⟩)
  not_lt_lt _ hq _ hq' hn _ hlt := by
    obtain ⟨β, -, rfl⟩ := Finset.mem_map.1 hq
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_map.1 hq'
    by_contra hlt'
    exact hn (Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      U.lower (high_le_low hlt (not_le.1 hlt')) (Finset.mem_filter.1 hβ').2⟩))

variable {U}

theorem exists_edge {c : Over k} (q : (lowerGrid U c).Cell) :
    ∃ β, edgeCoord c.left β = q.1 ∧ low c β ∈ U := by
  classical
  obtain ⟨β, hβ, e⟩ := Finset.mem_map.1 q.2
  exact ⟨β, e, (Finset.mem_filter.1 hβ).2⟩

/-- The pair of edges of a cell. -/
noncomputable def cellEdge {c : Over k} (q : (lowerGrid U c).Cell) : Fin (∏ i, (c.left i).len) :=
  (exists_edge q).choose

theorem edgeCoord_cellEdge {c : Over k} (q : (lowerGrid U c).Cell) :
    edgeCoord c.left (cellEdge q) = q.1 :=
  (exists_edge q).choose_spec.1

theorem low_cellEdge_mem {c : Over k} (q : (lowerGrid U c).Cell) : low c (cellEdge q) ∈ U :=
  (exists_edge q).choose_spec.2

theorem cellEdge_injective (c : Over k) :
    Function.Injective (cellEdge : (lowerGrid U c).Cell → _) := fun q q' e ↦
  Subtype.ext (by rw [← edgeCoord_cellEdge q, ← edgeCoord_cellEdge q', e])

/-- The cell of a pair of edges whose lower corner lies in the lower set. -/
def edgeCell {c : Over k} (β : Fin (∏ i, (c.left i).len)) (h : low c β ∈ U) :
    (lowerGrid U c).Cell :=
  ⟨edgeCoord c.left β, by
    classical
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩

theorem cellEdge_edgeCell {c : Over k} (β : Fin (∏ i, (c.left i).len)) (h : low c β ∈ U) :
    cellEdge (edgeCell β h) = β :=
  (edgeCoord c.left).injective (edgeCoord_cellEdge _)

theorem mem_inner_iff {c : Over k} (q : (lowerGrid U c).Cell) :
    q.1 ∈ (lowerGrid U c).inner ↔ high c (cellEdge q) ∈ U := by
  classical
  rw [← edgeCoord_cellEdge q]
  exact (Finset.mem_map' _).trans ⟨fun h ↦ (Finset.mem_filter.1 h).2,
    fun h ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

variable {a b : (Over k)ᵒᵖ} (f : a ⟶ b)

theorem covers_of_map_eq {β : Fin (∏ i, (a.unop.left i).len)} {γ : Fin (∏ i, (b.unop.left i).len)}
    (h : ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun β = some γ) (i : Fin 2) :
    SegalGamma.Covers (f.unop.left i) (finPiFinEquiv.symm γ i) (finPiFinEquiv.symm β i) :=
  (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 h i

theorem comp_hom_apply (i : Fin 2) (x : Fin ((b.unop.left i).len + 1)) :
    (a.unop.hom i).toOrderHom ((f.unop.left i).toOrderHom x) = (b.unop.hom i).toOrderHom x :=
  congrArg (fun g : b.unop.left ⟶ k ↦ (g i).toOrderHom x) (Over.w f.unop)

theorem low_mem_of_map_eq {β : Fin (∏ i, (a.unop.left i).len)}
    {γ : Fin (∏ i, (b.unop.left i).len)}
    (h : ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun β = some γ)
    (hβ : low a.unop β ∈ U) : low b.unop γ ∈ U :=
  U.lower (fun i ↦ (comp_hom_apply f i _).symm.trans_le
    ((a.unop.hom i).toOrderHom.monotone (Fin.le_def.2 (covers_of_map_eq f h i).1))) hβ

theorem high_le_of_map_eq {β : Fin (∏ i, (a.unop.left i).len)}
    {γ : Fin (∏ i, (b.unop.left i).len)}
    (h : ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun β = some γ) :
    high a.unop β ≤ high b.unop γ := fun i ↦
  ((a.unop.hom i).toOrderHom.monotone (Fin.le_def.2 (Nat.succ_le_of_lt (covers_of_map_eq f h i).2))).trans_eq
    (comp_hom_apply f i _)

theorem le_of_map_eq {β β' : Fin (∏ i, (a.unop.left i).len)}
    {γ γ' : Fin (∏ i, (b.unop.left i).len)}
    (h : ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun β = some γ)
    (h' : ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun β' = some γ') (i : Fin 2)
    (hle : finPiFinEquiv.symm β i ≤ finPiFinEquiv.symm β' i) :
    finPiFinEquiv.symm γ i ≤ finPiFinEquiv.symm γ' i := by
  by_contra hlt
  have h₁ := (covers_of_map_eq f h i).1
  have h₂ := (covers_of_map_eq f h' i).2
  have h₃ := Fin.le_def.1 ((f.unop.left i).toOrderHom.monotone
    (Fin.succ_le_castSucc_iff.2 (not_le.1 hlt)))
  exact absurd (h₂.trans_le (h₃.trans (h₁.trans (Fin.le_def.1 hle)))) (lt_irrefl _)

variable (U)

open Classical in
/-- The cell to which a cell goes along a map over `k`: the pair of edges covering it. -/
noncomputable def lowerMap (q : (lowerGrid U a.unop).Cell) : Option (lowerGrid U b.unop).Cell :=
  (((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun (cellEdge q)).bind
    fun γ ↦ if h : low b.unop γ ∈ U then some (edgeCell γ h) else none

theorem map_lowerMap (q : (lowerGrid U a.unop).Cell) :
    (lowerMap U f q).map cellEdge =
      ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun (cellEdge q) := by
  unfold lowerMap
  rcases e : ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun (cellEdge q)
    with - | γ
  · rfl
  · rw [Option.bind_some, dif_pos (low_mem_of_map_eq f e (low_cellEdge_mem q)), Option.map_some]
    exact congrArg some (cellEdge_edgeCell _ _)

theorem map_eq_of_lowerMap {q : (lowerGrid U a.unop).Cell} {t : (lowerGrid U b.unop).Cell}
    (h : lowerMap U f q = some t) :
    ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun (cellEdge q) =
      some (cellEdge t) := by
  rw [← map_lowerMap U f q, h]
  rfl

/-- The folded grids cut out by a lower set, over all maps into `k`. -/
noncomputable def ofLower : (Over k)ᵒᵖ ⥤ FoldGrid where
  obj c := lowerGrid U c.unop
  map f :=
    { toFun := lowerMap U f
      mono_fst := fun q q' t t' h h' hle ↦ by
        have := le_of_map_eq f (map_eq_of_lowerMap U f h) (map_eq_of_lowerMap U f h') 0
          (by rw [← edgeCoord_cellEdge q, ← edgeCoord_cellEdge q'] at hle; exact hle)
        rw [← edgeCoord_cellEdge t, ← edgeCoord_cellEdge t']
        exact this
      mono_snd := fun q q' t t' h h' hle ↦ by
        have := le_of_map_eq f (map_eq_of_lowerMap U f h) (map_eq_of_lowerMap U f h') 1
          (by rw [← edgeCoord_cellEdge q, ← edgeCoord_cellEdge q'] at hle; exact hle)
        rw [← edgeCoord_cellEdge t, ← edgeCoord_cellEdge t']
        exact this
      fold := fun q t h ht ↦ (mem_inner_iff q).2
        (U.lower (high_le_of_map_eq f (map_eq_of_lowerMap U f h)) ((mem_inner_iff t).1 ht)) }
  map_id c := Hom.ext (funext fun q ↦ Option.map_injective (cellEdge_injective _) (by
    show (lowerMap U (𝟙 c) q).map cellEdge = some (cellEdge q)
    rw [map_lowerMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl))
  map_comp {x y z} f g := Hom.ext (funext fun q ↦ Option.map_injective (cellEdge_injective _) (by
    show (lowerMap U (f ≫ g) q).map cellEdge = ((lowerMap U f q).bind (lowerMap U g)).map cellEdge
    rw [map_lowerMap, Functor.map_comp, Functor.map_comp]
    show (((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun (cellEdge q)).bind
      ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map g)).toFun = _
    rw [← map_lowerMap U f q]
    cases lowerMap U f q with
    | none => rfl
    | some t => exact (map_lowerMap U g t).symm))

/-- **Folded grids commute with changes of `k`.** -/
theorem ofLower_comp_map (g : k' ⟶ k) :
    (Over.map g).op ⋙ ofLower U = ofLower (pullLower U g) :=
  rfl

theorem pointMap_cell {X Y : FoldGrid} (f : X ⟶ Y) (p : X.Point) :
    (pointMap f p).map (fun w : Y.Point ↦ w.1.1) = f.toFun p.1.1 := by
  rw [pointMap, Option.map_map]
  cases f.toFun p.1.1 with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Function.comp_apply]
    split_ifs <;> rfl

/-- A natural numbering of cells gives a natural map of points, forgetting the signs. -/
noncomputable def pointsTo {C : Type} [SmallCategory C] (K : C ⥤ FoldGrid) (G : C ⥤ SegalGamma)
    (e : ∀ c, (K.obj c).Cell → Fin (G.obj c).card)
    (h : ∀ {c d : C} (g : c ⟶ d) q, ((K.map g).toFun q).map (e d) = (G.map g).toFun (e c q)) :
    K ⋙ count ⟶ G where
  app c := ⟨fun i ↦ some (e c ((K.obj c).index.symm i).1.1)⟩
  naturality c d g := SegalGamma.Hom.ext (funext fun i ↦ by
    show ((pointMap (K.map g) ((K.obj c).index.symm i)).map (K.obj d).index).bind
        (fun j ↦ some (e d ((K.obj d).index.symm j).1.1)) =
      (some (e c ((K.obj c).index.symm i).1.1)).bind (G.map g).toFun
    rw [Option.bind_some, ← h, ← pointMap_cell]
    cases pointMap (K.map g) ((K.obj c).index.symm i) with
    | none => rfl
    | some w => simp)

/-- Both points over an inner cell go to its pair of edges, naturally. -/
noncomputable def foldEdges :
    ofLower U ⋙ count ⟶ (Over.forget k).op ⋙ SegalGamma.ofSimplices 2 :=
  pointsTo (ofLower U) _ (fun _ ↦ cellEdge) fun g q ↦ map_lowerMap U g q

end Canon.FoldGrid
