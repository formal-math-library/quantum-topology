import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldLine
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldShape
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsThirdsPart

/-!
# Folded cells on the lines of the fold

In one direction `d` with a map to `[1]`, the pairs of edges on the lines of the fold form cells in
thirds, the middle cell of the line being the middle row. The points of the folded grid over the
vertices sent to `0` are among them, the positive ones up to the middle and the negative ones
beyond it, compatibly with the maps.

## Main definitions

* `Canon.FoldGrid.edgeSet`
* `Canon.FoldGrid.fullThirds`, `Canon.FoldGrid.pointPart`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon.FoldGrid

open LittleDiscs Planar

variable {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌)

/-- The vertices sent to `0` in the direction `d`. -/
def edgeSet : LowerSet (∀ i, Fin ((k i).len + 1)) where
  carrier := {v | a.toOrderHom (v d) = 0}
  lower' _ _ hle hv := le_antisymm
    ((a.toOrderHom.monotone (hle d)).trans (le_of_eq hv)) (Fin.zero_le _)

theorem low_mem_edgeSet_iff {c : Over k} {γ : Fin (∏ i, (c.left i).len)} :
    low c γ ∈ edgeSet d a ↔ (finPiFinEquiv.symm γ d : ℕ) < foldSize (c.hom d ≫ a) :=
  apply_eq_zero_iff (c.hom d ≫ a) _

theorem high_mem_edgeSet_iff {c : Over k} {γ : Fin (∏ i, (c.left i).len)} :
    high c γ ∈ edgeSet d a ↔ (finPiFinEquiv.symm γ d : ℕ) + 1 < foldSize (c.hom d ≫ a) :=
  (apply_eq_zero_iff (c.hom d ≫ a) _).trans (by rw [Fin.val_succ])

/-- The pairs of simplices of the lines of the fold. -/
abbrev lines : (Over k)ᵒᵖ ⥤ (MultiSimplex 2)ᵒᵖ :=
  rideOver foldCurve r d a ⋙ (Over.forget k₀).op

theorem covers_sides {K K₀ : SimplexCategory} {a' : K ⟶ ⦋1⦌} {Φ : Over K ⥤ Over K₀}
    (hΦ : Φ = foldCurve.lineFunctor a') {g' g : Over K} (f : g' ⟶ g)
    {i : Fin (Φ.obj g').left.len} {j : Fin (Φ.obj g).left.len}
    (h : SegalGamma.Covers (Φ.map f).left i j) :
    ((j : ℕ) ≤ foldSize (g.hom ≫ a') → (i : ℕ) ≤ foldSize (g'.hom ≫ a')) ∧
      (foldSize (g.hom ≫ a') ≤ (j : ℕ) → foldSize (g'.hom ≫ a') ≤ (i : ℕ)) := by
  subst hΦ
  exact covers_lineMap_foldCurve f.left _ h

theorem len_line {K K₀ : SimplexCategory} {a' : K ⟶ ⦋1⦌} {Φ : Over K ⥤ Over K₀}
    (hΦ : Φ = foldCurve.lineFunctor a') (g : Over K) :
    (Φ.obj g).left.len = foldSize (g.hom ≫ a') + foldSize (g.hom ≫ a') + 1 := by
  subst hΦ
  exact congrArg (· + 1) (card_foldCurve (g.hom ≫ a'))

/-- The middle cell of each line. -/
def middleCut : RowCut (lines r d a) d where
  middle c := foldSize (c.unop.hom d ≫ a)
  le_middle := fun {x y} f {_ _} h ↦ (covers_sides (rideFamily_self foldCurve r d a)
    (Over.homMk (U := Over.mk (y.unop.hom d)) (V := Over.mk (x.unop.hom d))
      (f.unop.left d) (congrFun (Over.w f.unop) d)) h).1
  middle_le := fun {x y} f {_ _} h ↦ (covers_sides (rideFamily_self foldCurve r d a)
    (Over.homMk (U := Over.mk (y.unop.hom d)) (V := Over.mk (x.unop.hom d))
      (f.unop.left d) (congrFun (Over.w f.unop) d)) h).2

/-- The cells in thirds of all pairs of edges of the lines. -/
def fullThirds : (Over k)ᵒᵖ ⥤ ThirdsGrid := (middleCut r d a).functor

variable {r d a} {c c' : (Over k)ᵒᵖ}

/-- A cell of the lines stands for a point: it folds onto the edges of its cell, on the side of
its sign. -/
def StandsFor (j : MultiSimplex.Cell ((lines r d a).obj c).unop)
    (p : (lowerGrid (edgeSet d a) c.unop).Point) : Prop :=
  Folds foldCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), finPiFinEquiv.symm (cellEdge p.1.1)) ∧
    (p.1.2 = true ↔ (j d : ℕ) ≤ foldSize (c.unop.hom d ≫ a))

theorem exists_standsFor (p : (lowerGrid (edgeSet d a) c.unop).Point) :
    ∃ j : MultiSimplex.Cell ((lines r d a).obj c).unop, StandsFor j p := by
  let γ := finPiFinEquiv.symm (cellEdge p.1.1)
  have hlow := low_mem_edgeSet_iff d a |>.1 (low_cellEdge_mem p.1.1)
  let K := foldSize (c.unop.hom d ≫ a)
  let pick : ℕ := if p.1.2 = true then γ d + 1 else K + K - γ d - 1
  have hneg : ¬ p.1.2 = true → (γ d : ℕ) + 1 < K := fun h ↦
    (high_mem_edgeSet_iff d a).1 ((mem_inner_iff _).1 (p.2 (by simpa using h)))
  have h : ∀ i, ∃ ji : Fin (((lines r d a).obj c).unop i).len,
      (i = d → (ji : ℕ) = pick) ∧ (i ≠ d → (γ i : ℕ) = ji) := fun i ↦ by
    rcases eq_or_ne i d with rfl | hi
    · refine ⟨⟨pick, ?_⟩, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
      have := len_line (rideFamily_self foldCurve r i a) (Over.mk (c.unop.hom i))
      refine lt_of_lt_of_eq ?_ this.symm
      show pick < K + K + 1
      have : (γ i : ℕ) < K := hlow
      simp only [pick]
      split_ifs <;> omega
    · exact ⟨⟨γ i, (γ i).isLt.trans_eq (len_obj_of_map (rideFamily_of_ne foldCurve r d a hi)
        (Over.mk (c.unop.hom i))).symm⟩, fun h ↦ absurd h hi, fun _ ↦ rfl⟩
  choose j hj hj' using h
  have hd : (j d : ℕ) = pick := hj d rfl
  have h₁ : (γ d : ℕ) < K := hlow
  refine ⟨j, ⟨(afterValue_foldCurve_iff _ _ _ _ _).2 ?_, fun i hi ↦ hj' i hi⟩, ?_⟩
  · show ((γ d : ℕ) + 1 = j d ∧ (j d : ℕ) ≤ K) ∨ (K < (j d : ℕ) ∧ (j d : ℕ) + γ d + 1 = K + K)
    rw [hd]
    simp only [pick]
    split_ifs with hs
    · omega
    · have := hneg hs
      omega
  · show _ ↔ (j d : ℕ) ≤ K
    rw [hd]
    simp only [pick]
    split_ifs with hs
    · exact iff_of_true hs (by omega)
    · have := hneg hs
      exact iff_of_false hs (by omega)

theorem StandsFor.line_eq {j : MultiSimplex.Cell ((lines r d a).obj c).unop}
    {p : (lowerGrid (edgeSet d a) c.unop).Point} (h : StandsFor j p) :
    let K := foldSize (c.unop.hom d ≫ a)
    let e : ℕ := finPiFinEquiv.symm (cellEdge p.1.1) d
    (p.1.2 = true ∧ (j d : ℕ) = e + 1 ∧ (j d : ℕ) ≤ K) ∨
      (p.1.2 = false ∧ K < (j d : ℕ) ∧ (j d : ℕ) + e + 1 = K + K ∧ e + 1 < K) := by
  intro K e
  rcases (afterValue_foldCurve_iff _ _ _ _ _).1 h.1.1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨h.2.2 h₂, h₁.symm, h₂⟩
  · have hs : p.1.2 = false := by
      cases hp : p.1.2
      · rfl
      · exact absurd (h.2.1 hp) (not_le.2 h₁)
    exact .inr ⟨hs, h₁, h₂, (high_mem_edgeSet_iff d a).1 ((mem_inner_iff _).1 (p.2 hs))⟩

theorem StandsFor.unique {j j' : MultiSimplex.Cell ((lines r d a).obj c).unop}
    {p : (lowerGrid (edgeSet d a) c.unop).Point} (h : StandsFor j p) (h' : StandsFor j' p) :
    j = j' := funext fun i ↦ Fin.ext (by
  rcases eq_or_ne i d with rfl | hi
  · rcases h.line_eq with ⟨e, a₁, -⟩ | ⟨e, -, a₁, -⟩ <;>
      rcases h'.line_eq with ⟨e', b₁, -⟩ | ⟨e', -, b₁, -⟩
    · omega
    · exact Bool.noConfusion (e.symm.trans e')
    · exact Bool.noConfusion (e.symm.trans e')
    · omega
  · exact (h.1.2 i hi).symm.trans (h'.1.2 i hi))

/-- A point as a cell of the lines. -/
def lineCell (r : k ⟶ k₀) (p : (lowerGrid (edgeSet d a) c.unop).Point) :
    Fin ((fullThirds r d a).obj c).card :=
  finPiFinEquiv (exists_standsFor (r := r) p).choose

theorem standsFor_lineCell (p : (lowerGrid (edgeSet d a) c.unop).Point) :
    StandsFor (finPiFinEquiv.symm (lineCell r p)) p :=
  (finPiFinEquiv.symm_apply_apply (exists_standsFor (r := r) p).choose).symm ▸
    (exists_standsFor (r := r) p).choose_spec

theorem StandsFor.lineCell_eq {j : MultiSimplex.Cell ((lines r d a).obj c).unop}
    {p : (lowerGrid (edgeSet d a) c.unop).Point} (h : StandsFor j p) :
    lineCell r p = finPiFinEquiv j :=
  congrArg finPiFinEquiv ((exists_standsFor (r := r) p).choose_spec.unique h)

theorem lineCell_injective :
    Function.Injective (lineCell r : (lowerGrid (edgeSet d a) c.unop).Point → _) := by
  intro p p' e
  have h := standsFor_lineCell (r := r) p
  rw [e] at h
  have h' := standsFor_lineCell (r := r) p'
  have he := (Prod.ext_iff.1 (h.1.unique h'.1)).2
  have hc : p.1.1 = p'.1.1 := cellEdge_injective _ (finPiFinEquiv.symm.injective he)
  refine Subtype.ext (Prod.ext hc ?_)
  exact Bool.eq_iff_iff.2 (h.2.trans h'.2.symm)

/-- A cell of the lines which folds onto edges stands for a point. -/
theorem exists_lineCell_eq {j : MultiSimplex.Cell ((lines r d a).obj c).unop}
    {v : Fin 1 × MultiSimplex.Cell c.unop.left}
    (h : Folds foldCurve r d a c.unop (0 : Fin 1) j v) :
    ∃ p : (lowerGrid (edgeSet d a) c.unop).Point, lineCell r p = finPiFinEquiv j := by
  obtain ⟨v₀, t⟩ := v
  obtain rfl : v₀ = 0 := Subsingleton.elim _ _
  have hK : ((t d : ℕ) + 1 = j d ∧ (j d : ℕ) ≤ foldSize (c.unop.hom d ≫ a)) ∨
      (foldSize (c.unop.hom d ≫ a) < (j d : ℕ) ∧ (j d : ℕ) + t d + 1 =
        foldSize (c.unop.hom d ≫ a) + foldSize (c.unop.hom d ≫ a)) :=
    (afterValue_foldCurve_iff _ _ _ _ _).1 h.1
  have hlow : low c.unop (finPiFinEquiv t) ∈ edgeSet d a := by
    rw [low_mem_edgeSet_iff, Equiv.symm_apply_apply]
    rcases hK with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  let q := edgeCell (finPiFinEquiv t) hlow
  let s := decide ((j d : ℕ) ≤ foldSize (c.unop.hom d ≫ a))
  have hs : s = false → q.1 ∈ (lowerGrid (edgeSet d a) c.unop).inner := fun hs ↦ by
    rw [mem_inner_iff, cellEdge_edgeCell, high_mem_edgeSet_iff, Equiv.symm_apply_apply]
    have := of_decide_eq_false hs
    rcases hK with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  refine ⟨⟨(q, s), hs⟩, StandsFor.lineCell_eq ⟨?_, decide_eq_true_iff⟩⟩
  show Folds foldCurve r d a c.unop (0 : Fin 1) j
    ((0 : Fin 1), finPiFinEquiv.symm (cellEdge q))
  rw [cellEdge_edgeCell, Equiv.symm_apply_apply]
  exact h

/-- The point with a given number. -/
def pointAt (c : (Over k)ᵒᵖ) (i : Fin (count.obj ((ofLower (edgeSet d a)).obj c)).card) :
    (lowerGrid (edgeSet d a) c.unop).Point :=
  ((ofLower (edgeSet d a)).obj c).index.symm i

theorem pointMap_eq_of_count_map {X Y : FoldGrid} (g : X ⟶ Y) {i : Fin (count.obj X).card}
    {j : Fin (count.obj Y).card} (h : (count.map g).toFun i = some j) :
    pointMap g (X.index.symm i) = some (Y.index.symm j) := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Equiv.symm_apply_apply]
  exact hq

theorem pointAt_index (p : (lowerGrid (edgeSet d a) c.unop).Point) :
    pointAt c (((ofLower (edgeSet d a)).obj c).index p) = p :=
  Equiv.symm_apply_apply _ _

theorem count_map_eq_of_pointMap {X Y : FoldGrid} (g : X ⟶ Y) {p : X.Point}
    {j : Fin (count.obj Y).card} (h : pointMap g p = some (Y.index.symm j)) :
    (count.map g).toFun (X.index p) = some j := by
  rw [count_map_toFun, h, Option.map_some]
  exact congrArg some (Equiv.apply_symm_apply Y.index j)

variable (f : c ⟶ c')

theorem fullThirds_map_eq_some_iff {β : Fin ((fullThirds r d a).obj c).card}
    {β' : Fin ((fullThirds r d a).obj c').card} :
    ((fullThirds r d a).map f).toFun β = some β' ↔ ∀ i, SegalGamma.Covers
      (((piOver (rideFamily foldCurve r d a)).map f.unop).left i)
      (finPiFinEquiv.symm β' i) (finPiFinEquiv.symm β i) :=
  SegalGamma.ofSimplicesHom_eq_some_iff _ _ _

/-- A map sends the cell of a point to that of its image. -/
theorem map_lineCell {p : (lowerGrid (edgeSet d a) c.unop).Point}
    {q : (lowerGrid (edgeSet d a) c'.unop).Point}
    (h : pointMap ((ofLower (edgeSet d a)).map f) p = some q) :
    ((fullThirds r d a).map f).toFun (lineCell r p) = some (lineCell r q) := by
  have hp := standsFor_lineCell (r := r) p
  have hcell := exists_of_pointMap_eq_some h
  have hedge := covers_of_map_eq f (map_eq_of_lowerMap (edgeSet d a) f hcell)
  obtain ⟨j', hj', hf'⟩ := (folds_naturality isValid_foldCurve f.unop (0 : Fin 1)
    (finPiFinEquiv.symm (lineCell r p)) (0 : Fin 1)
    (finPiFinEquiv.symm (cellEdge q.1.1))).2 ⟨_, hp.1, hedge⟩
  suffices hq : StandsFor j' q by
    rw [hq.lineCell_eq]
    refine (fullThirds_map_eq_some_iff f).2 fun i ↦ ?_
    erw [Equiv.symm_apply_apply]
    exact hj' i
  refine ⟨hf', ?_⟩
  obtain ⟨t, ht, hq⟩ := Option.map_eq_some_iff.1 h
  have hsides := covers_sides (rideFamily_self foldCurve r d a)
    (Over.homMk (U := Over.mk (c'.unop.hom d)) (V := Over.mk (c.unop.hom d))
      (f.unop.left d) (congrFun (Over.w f.unop) d)) (hj' d)
  have hformula := (afterValue_foldCurve_iff _ _ _ _ _).1 hf'.1
  by_cases hin : t.1 ∈ ((ofLower (edgeSet d a)).obj c').inner
  · rw [dif_pos hin] at hq
    subst hq
    have hinner := (high_mem_edgeSet_iff d a).1 ((mem_inner_iff t).1 hin)
    show p.1.2 = true ↔ _
    rcases hp.line_eq with ⟨e, a₁, a₂⟩ | ⟨e, a₁, -, -⟩ <;> rw [e]
    · exact iff_of_true rfl (hsides.1 a₂)
    · refine iff_of_false Bool.false_ne_true fun hle ↦ ?_
      have hge := hsides.2 a₁.le
      rcases hformula with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · change (finPiFinEquiv.symm (cellEdge t) d : ℕ) + 1 = _ at h₁
        dsimp only [Over.mk_hom] at hge hle ⊢
        omega
      · omega
  · rw [dif_neg hin] at hq
    subst hq
    have hnot := mt ((mem_inner_iff t).2 ∘ (high_mem_edgeSet_iff d a).2) hin
    have hlow := (low_mem_edgeSet_iff d a).1 (low_cellEdge_mem t)
    refine iff_of_true rfl ?_
    rcases hformula with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h₂
    · change _ + (finPiFinEquiv.symm (cellEdge t) d : ℕ) + 1 = _ at h₂
      omega

/-- A map sends the cell of a point only to that of its image. -/
theorem pointMap_eq_of_map_lineCell {p : (lowerGrid (edgeSet d a) c.unop).Point}
    {q : (lowerGrid (edgeSet d a) c'.unop).Point}
    (h : ((fullThirds r d a).map f).toFun (lineCell r p) = some (lineCell r q)) :
    pointMap ((ofLower (edgeSet d a)).map f) p = some q := by
  obtain ⟨t, ht, htq⟩ := (folds_naturality isValid_foldCurve f.unop (0 : Fin 1)
    (finPiFinEquiv.symm (lineCell r p)) (0 : Fin 1)
    (finPiFinEquiv.symm (cellEdge q.1.1))).1
      ⟨_, (fullThirds_map_eq_some_iff f).1 h, (standsFor_lineCell (r := r) q).1⟩
  obtain rfl := (Prod.ext_iff.1 (ht.unique (standsFor_lineCell (r := r) p).1)).2
  have hmap : ((ofLower (edgeSet d a)).map f).toFun p.1.1 = some q.1.1 :=
    Option.map_injective (cellEdge_injective c'.unop) ((map_lowerMap (edgeSet d a) f p.1.1).trans
      ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 htq))
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (mt
    (pointMap_eq_none_iff ((ofLower (edgeSet d a)).map f) p).1
    (ne_of_eq_of_ne hmap (Option.some_ne_none _)))
  rw [hw]
  exact congrArg some (lineCell_injective (Option.some.inj ((map_lineCell f hw).symm.trans h)))

theorem map_lineCell_index {i : Fin (count.obj ((ofLower (edgeSet d a)).obj c)).card}
    {j : Fin (count.obj ((ofLower (edgeSet d a)).obj c')).card}
    (h : (count.map ((ofLower (edgeSet d a)).map f)).toFun i = some j) :
    ((fullThirds r d a).map f).toFun (lineCell r (pointAt c i)) =
      some (lineCell r (pointAt c' j)) :=
  map_lineCell f (pointMap_eq_of_count_map _ h)

variable (r d a)

/-- **The points of the folded grids are some of the cells of the lines**, compatibly with the
maps. -/
def pointPart : CellsPart (fullThirds r d a) (ofLower (edgeSet d a) ⋙ count) where
  cell c i := lineCell r (pointAt c i)
  injective _ := fun _ _ e ↦ Equiv.injective _ (lineCell_injective e)
  map_cell f := fun {_ _} h ↦ map_lineCell_index f h
  exists_of_map {c c'} f {β j} h := by
    obtain ⟨t, ht, -⟩ := (folds_naturality isValid_foldCurve f.unop (0 : Fin 1)
      (finPiFinEquiv.symm β) (0 : Fin 1) _).1
        ⟨_, (fullThirds_map_eq_some_iff f).1 h, (standsFor_lineCell (r := r) _).1⟩
    obtain ⟨p, hp⟩ := exists_lineCell_eq ht
    erw [Equiv.apply_symm_apply] at hp
    subst hp
    refine ⟨((ofLower (edgeSet d a)).obj c).index p, ?_, ?_⟩
    · show lineCell r (pointAt c _) = lineCell r p
      exact congrArg (lineCell r) (pointAt_index p)
    · exact count_map_eq_of_pointMap _ (pointMap_eq_of_map_lineCell f h)

end Canon.FoldGrid
