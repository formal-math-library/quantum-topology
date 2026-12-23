import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldEdge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldLineRev

/-!
# The reversed folded section of an edge is the cup of an algebra

Forgetting the cells of the lines of the cup which are no points and folding the points onto the
renumbered edges is the fold of those lines.

## Main results

* `Canon.FoldGrid.folds_cupCurve_iff`
* `Canon.FoldGrid.cupForget_comp_reversedEdges`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

namespace SegalGamma

/-- The renumbered tuple of reversed edges. -/
theorem revTuple_apply {n : ℕ} (v : MultiSimplex n)
    (j : MultiSimplex.Cell ((MultiSimplex.revAll n).obj v)) :
    revTuple v (finPiFinEquiv j) = finPiFinEquiv fun i ↦ (j i).rev := by
  refine finPiFinEquiv.symm.injective (funext fun i ↦ ?_)
  rw [symm_revTuple]
  exact (congrArg Fin.rev (congrFun (finPiFinEquiv.symm_apply_apply j) i)).trans
    (congrFun (finPiFinEquiv.symm_apply_apply fun i ↦ (j i).rev) i).symm

/-- Maps out of the cells of equal pairs of simplices, which are the same map, agree on cells with
the same coordinates. -/
theorem toFun_eq_of_heq {n : ℕ} {v w : MultiSimplex n} (e : v = w) {Y : SegalGamma}
    {f : (ofSimplices n).obj (op v) ⟶ Y} {g : (ofSimplices n).obj (op w) ⟶ Y} (h : f ≍ g)
    {j : MultiSimplex.Cell v} {j' : MultiSimplex.Cell w} (hj : ∀ i, (j i : ℕ) = j' i) :
    f.toFun (finPiFinEquiv j) = g.toFun (finPiFinEquiv j') := by
  subst e
  obtain rfl := eq_of_heq h
  obtain rfl : j = j' := funext fun i ↦ Fin.ext (hj i)
  rfl

end SegalGamma

namespace FoldGrid

/-- The existence of a point with given cell and value, point by point. -/
theorem exists_cell_value_iff {J : Type} [SmallCategory J] {Ψ : J ⥤ LittleDiscs.ThirdsGrid}
    {Φ : J ⥤ FoldGrid} (R : LittleDiscs.CellsPart Ψ (Φ ⋙ count)) {c : J}
    {β : Fin (Ψ.obj c).card} {Z : SegalGamma} {g : (Φ ⋙ count).obj c ⟶ Z} {v : Fin Z.card}
    {rel : Prop}
    (h₁ : ∀ p, R.cell c ((Φ.obj c).index p) = β → (g.toFun ((Φ.obj c).index p) = some v ↔ rel))
    (h₂ : rel → ∃ p, R.cell c ((Φ.obj c).index p) = β) :
    (∃ i, R.cell c i = β ∧ g.toFun i = some v) ↔ rel := by
  refine ⟨?_, fun hr ↦ (h₂ hr).elim fun p hp ↦ ⟨_, hp, (h₁ p hp).2 hr⟩⟩
  rintro ⟨i, hi, hv⟩
  obtain ⟨p, rfl⟩ := (Φ.obj c).index.surjective i
  exact (h₁ p hi).1 hv

/-- A point folds onto the edges given for its cell. -/
theorem toFun_pointsTo_index {J : Type} [SmallCategory J] {Φ : J ⥤ FoldGrid} {G : J ⥤ SegalGamma}
    {e : ∀ c, (Φ.obj c).Cell → Fin (G.obj c).card}
    {h : ∀ {c d : J} (g : c ⟶ d) q, ((Φ.map g).toFun q).map (e d) = (G.map g).toFun (e c q)}
    (c : J) (p : (Φ.obj c).Point) :
    ((pointsTo Φ G e h).app c).toFun ((Φ.obj c).index p) = some (e c p.1.1) :=
  congrArg some (congrArg (fun q ↦ e c q.1.1) ((Φ.obj c).index.symm_apply_apply p))

theorem toFun_reversedEdges_index {k : MultiSimplex 2}
    (U : LowerSet (∀ i, Fin (((MultiSimplex.revAll 2).obj k i).len + 1))) (c : (Over k)ᵒᵖ)
    (p : ((reversedGrids U).obj c).Point) :
    ((reversedEdges U).app c).toFun (((reversedGrids U).obj c).index p) =
      some (reversedEdge U c p.1.1) :=
  toFun_pointsTo_index (h := fun g q ↦
    map_reversedEdge U g ((Over.post (MultiSimplex.revAll 2)).op.map g) rfl q) c p

end FoldGrid

theorem FoldGrid.rev_add_self {N : ℕ} (x : Fin N) : (x.rev : ℕ) + x + 1 = N := by
  rw [Fin.val_rev]
  omega

/-- A cell goes, reversing the edges and forgetting the cells in thirds, to the points of the
cell in thirds with the reversed coordinates. -/
theorem LittleDiscs.CellsPart.exists_revEdges_forget_iff {J J' : Type} [SmallCategory J]
    [SmallCategory J'] {P : J' ⥤ (MultiSimplex 2)ᵒᵖ} {d : Fin 2} {M : LittleDiscs.RowCut P d}
    {G : J' ⥤ SegalGamma} (R : LittleDiscs.CellsPart M.functor G)
    {P₀ : J ⥤ (MultiSimplex 2)ᵒᵖ} {Q : J ⥤ J'}
    (e : Q ⋙ P = P₀ ⋙ (MultiSimplex.revAll 2).op) (c : J)
    {η : (SegalGamma.ofSimplices 2).obj ((MultiSimplex.revAll 2).op.obj (P₀.obj c)) ⟶
      G.obj (Q.obj c)}
    (h : η ≍ LittleDiscs.ThirdsGrid.cells.map (R.forget.app (Q.obj c)))
    (j : MultiSimplex.Cell (P₀.obj c).unop) :
    ∃ j' : MultiSimplex.Cell (P.obj (Q.obj c)).unop,
      (∀ i, (j' i : ℕ) + j i + 1 = ((P₀.obj c).unop i).len) ∧ ∀ i,
        ((SegalGamma.revEdgesIso 2).inv.app (P₀.obj c) ≫ η).toFun (finPiFinEquiv j) = some i ↔
          R.cell (Q.obj c) i = finPiFinEquiv j' := by
  let jr : MultiSimplex.Cell ((MultiSimplex.revAll 2).obj (P₀.obj c).unop) := fun i ↦ (j i).rev
  have ev : (MultiSimplex.revAll 2).obj (P₀.obj c).unop = (P.obj (Q.obj c)).unop :=
    congrArg (fun F : J ⥤ (MultiSimplex 2)ᵒᵖ ↦ (F.obj c).unop) e.symm
  let j' : MultiSimplex.Cell (P.obj (Q.obj c)).unop := fun i ↦
    ⟨jr i, (jr i).isLt.trans_eq (congrArg (fun v ↦ (v i).len) ev)⟩
  have hrev : (SegalGamma.revTuple (P₀.obj c).unop).symm (finPiFinEquiv j) = finPiFinEquiv jr := by
    rw [Equiv.symm_apply_eq, SegalGamma.revTuple_apply]
    exact congrArg finPiFinEquiv (funext fun i ↦ (Fin.rev_rev _).symm)
  refine ⟨j', fun i ↦ FoldGrid.rev_add_self (j i), fun i ↦ ?_⟩
  have hη : ((SegalGamma.revEdgesIso 2).inv.app (P₀.obj c) ≫ η).toFun (finPiFinEquiv j) =
      R.point (Q.obj c) (finPiFinEquiv j') := by
    show η.toFun ((SegalGamma.revTuple (P₀.obj c).unop).symm (finPiFinEquiv j)) = _
    rw [hrev]
    exact SegalGamma.toFun_eq_of_heq
      (g := LittleDiscs.ThirdsGrid.cells.map (R.forget.app (Q.obj c))) ev h fun i ↦ rfl
  exact (iff_of_eq (congrArg (· = some i) hη)).trans R.point_eq_some_iff

/-- Reversing the edges, forgetting the cells in thirds and folding is a composite, when it is so
cell by cell on the cells in thirds with the reversed coordinates. -/
theorem LittleDiscs.CellsPart.revEdges_forget_comp_eq {J J' : Type} [SmallCategory J]
    [SmallCategory J'] {P : J' ⥤ (MultiSimplex 2)ᵒᵖ} {d : Fin 2} {M : LittleDiscs.RowCut P d}
    {G : J' ⥤ SegalGamma} (R : LittleDiscs.CellsPart M.functor G)
    {P₀ : J ⥤ (MultiSimplex 2)ᵒᵖ} {Q : J ⥤ J'}
    (e : Q ⋙ P = P₀ ⋙ (MultiSimplex.revAll 2).op) (c : J)
    {η : (SegalGamma.ofSimplices 2).obj ((MultiSimplex.revAll 2).op.obj (P₀.obj c)) ⟶
      G.obj (Q.obj c)}
    (h : η ≍ LittleDiscs.ThirdsGrid.cells.map (R.forget.app (Q.obj c))) {Z : MultiSimplex 2}
    (g : G.obj (Q.obj c) ⟶ (SegalGamma.ofSimplices 2).obj (op Z))
    (F : SegalGamma.smash.obj (SegalGamma.mk 1, (SegalGamma.ofSimplices 2).obj (P₀.obj c)) ⟶
      SegalGamma.smash.obj (SegalGamma.mk 1, (SegalGamma.ofSimplices 2).obj (op Z)))
    (hF : ∀ (j : MultiSimplex.Cell (P₀.obj c).unop) (j' : MultiSimplex.Cell (P.obj (Q.obj c)).unop),
      (∀ i, (j' i : ℕ) + j i + 1 = ((P₀.obj c).unop i).len) → ∀ t : MultiSimplex.Cell Z,
      ((∃ i, R.cell (Q.obj c) i = finPiFinEquiv j' ∧ g.toFun i = some (finPiFinEquiv t)) ↔
        F.toFun (finProdFinEquiv ((0 : Fin 1), finPiFinEquiv j)) =
          some (finProdFinEquiv ((0 : Fin 1), finPiFinEquiv t)))) :
    SegalGamma.oneSmash _ ≫ ((SegalGamma.revEdgesIso 2).inv.app (P₀.obj c) ≫ η) ≫ g ≫
      SegalGamma.oneSmashInv _ = F := by
  refine SegalGamma.oneSmash_comp_eq_of_iff (X := (P₀.obj c).unop) _ _ _ fun j t ↦ ?_
  obtain ⟨j', hj, hη⟩ := R.exists_revEdges_forget_iff e c h j
  exact (exists_congr fun i ↦ and_congr_left' (hη i)).trans (hF j j' hj t)

namespace FoldGrid

open LittleDiscs MultiSimplex Planar

variable {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌) (c : (Over k)ᵒᵖ)

theorem len_cupLines_of_ne {i : Fin 2} (hi : i ≠ d) :
    (((cupLines r d a).obj c).unop i).len = (c.unop.left i).len :=
  len_obj_of_map (rideFamily_of_ne cupCurve r d a hi) (Over.mk (c.unop.hom i))

theorem len_cupLines_self : (((cupLines r d a).obj c).unop d).len =
    cupSize (c.unop.hom d ≫ a) + cupSize (c.unop.hom d ≫ a) + 1 := by
  have key : ∀ {K₀ : SimplexCategory} {Φ : Over (k d) ⥤ Over K₀},
      Φ = cupCurve.lineFunctor a → (Φ.obj (Over.mk (c.unop.hom d))).left.len =
        cupSize (c.unop.hom d ≫ a) + cupSize (c.unop.hom d ≫ a) + 1 := by
    rintro K₀ _ rfl
    exact congrArg (· + 1) (card_cupCurve (c.unop.hom d ≫ a))
  exact key (rideFamily_self cupCurve r d a)

/-- **The fold of the lines over the reversed map is that of the cup, read backwards.** -/
theorem folds_cupCurve_iff
    {j : MultiSimplex.Cell ((cupLines r d a).obj c).unop}
    {j' : MultiSimplex.Cell ((lines ((revAll 2).map r) d (revEdge d a)).obj
      ((Over.post (revAll 2)).op.obj c)).unop}
    (hj : ∀ i, (j' i : ℕ) + j i + 1 = (((cupLines r d a).obj c).unop i).len)
    {t : MultiSimplex.Cell c.unop.left} {t' : MultiSimplex.Cell ((revAll 2).obj c.unop.left)}
    (ht : ∀ i, (t' i : ℕ) + t i + 1 = (c.unop.left i).len) :
    Folds foldCurve ((revAll 2).map r) d (revEdge d a) ((Over.post (revAll 2)).op.obj c).unop
        (0 : Fin 1) j' ((0 : Fin 1), t') ↔
      Folds cupCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), t) := by
  refine and_congr ?_ (forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_)
  · refine (afterValue_foldCurve_iff _ _ _ _ _).trans
      (Iff.trans ?_ (afterValue_cupCurve_iff _ _ _ _ _).symm)
    have h₁ := (hj d).trans (len_cupLines_self r d a c)
    have h₂ := ht d
    have hK : foldSize (((Over.post (revAll 2)).op.obj c).unop.hom d ≫ revEdge d a) =
        cupSize (c.unop.hom d ≫ a) :=
      congrArg (fun z : SimplexCategory.rev.obj (c.unop.left d) ⟶ ⦋1⦌ ↦ foldSize z)
        (rev_map_apply_comp (c.unop.hom d) a)
    have := cupSize_le (c.unop.hom d ≫ a)
    show ((t' d : ℕ) + 1 = j' d ∧ (j' d : ℕ) ≤ _) ∨
        (_ < (j' d : ℕ) ∧ (j' d : ℕ) + t' d + 1 = _) ↔
      ((t d : ℕ) + j d = _ ∧ (j d : ℕ) ≤ _) ∨ (_ < (j d : ℕ) ∧ (t d : ℕ) + _ = _ + (j d : ℕ))
    rw [hK]
    omega
  · have h₁ := (hj i).trans (len_cupLines_of_ne r d a c hi)
    have h₂ := ht i
    show (t' i : ℕ) = j' i ↔ (t i : ℕ) = j i
    omega

variable {r d a c}

theorem reversedEdge_eq_iff_folds {j : MultiSimplex.Cell ((cupLines r d a).obj c).unop}
    {j' : MultiSimplex.Cell ((lines ((revAll 2).map r) d (revEdge d a)).obj
      ((Over.post (revAll 2)).op.obj c)).unop}
    (hj : ∀ i, (j' i : ℕ) + j i + 1 = (((cupLines r d a).obj c).unop i).len)
    {p : (lowerGrid (edgeSet d (revEdge d a)) ((Over.post (revAll 2)).op.obj c).unop).Point}
    (hp : lineCell ((revAll 2).map r) p = finPiFinEquiv j')
    (t : MultiSimplex.Cell c.unop.left) :
    reversedEdge (edgeSet d (revEdge d a)) c p.1.1 = finPiFinEquiv t ↔
      Folds cupCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), t) := by
  let t' : MultiSimplex.Cell ((revAll 2).obj c.unop.left) := fun i ↦ (t i).rev
  refine Iff.trans ?_
    ((cellEdge_eq_iff_folds ((revAll 2).map r) d (revEdge d a) _ hp t').trans
      (folds_cupCurve_iff r d a c hj fun i ↦ rev_add_self (t i)))
  have e : SegalGamma.revTuple c.unop.left (finPiFinEquiv t') = finPiFinEquiv t :=
    (SegalGamma.revTuple_apply c.unop.left t').trans
      (congrArg finPiFinEquiv (funext fun i ↦ Fin.rev_rev _))
  rw [← e]
  exact (SegalGamma.revTuple c.unop.left).apply_eq_iff_eq

theorem exists_cell_iff_folds {j : MultiSimplex.Cell ((cupLines r d a).obj c).unop}
    {j' : MultiSimplex.Cell ((lines ((revAll 2).map r) d (revEdge d a)).obj
      ((Over.post (revAll 2)).op.obj c)).unop}
    (hj : ∀ i, (j' i : ℕ) + j i + 1 = (((cupLines r d a).obj c).unop i).len)
    (t : MultiSimplex.Cell c.unop.left) :
    (∃ i, (pointPart ((revAll 2).map r) d (revEdge d a)).cell ((Over.post (revAll 2)).op.obj c) i =
        finPiFinEquiv j' ∧
      ((reversedEdges (edgeSet d (revEdge d a))).app c).toFun i = some (finPiFinEquiv t)) ↔
      Folds cupCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), t) := by
  refine exists_cell_value_iff (pointPart ((revAll 2).map r) d (revEdge d a))
    (fun p hp ↦ ?_) fun h ↦ ?_
  · refine (iff_of_eq (congrArg (· = some (finPiFinEquiv t))
      (toFun_reversedEdges_index _ c p))).trans ?_
    exact Option.some_inj.trans
      (reversedEdge_eq_iff_folds hj ((cell_index _ _ _ _ p).symm.trans hp) t)
  · obtain ⟨p, hp⟩ := exists_lineCell_eq
      ((folds_cupCurve_iff r d a c hj (t' := fun i ↦ (t i).rev) fun i ↦ rev_add_self (t i)).2 h)
    exact ⟨p, (cell_index _ _ _ _ p).trans hp⟩

variable (r d a c)

/-- **Folding the points onto the renumbered edges is the fold of the lines of the cup.** -/
theorem cupForget_comp_reversedEdges :
    SegalGamma.oneSmash _ ≫ (cupForget r d a).app c ≫
        (reversedEdges (edgeSet d (revEdge d a))).app c ≫ SegalGamma.oneSmashInv _ =
      (rideFold cupCurve r d a (Curve.isValid_cup _)).app c := by
  refine (pointPart ((revAll 2).map r) d (revEdge d a)).revEdges_forget_comp_eq (post_lines r d a)
    c (cupForgetRev_app_heq r d a c) _ _ fun j j' hj t ↦ ?_
  exact (exists_cell_iff_folds hj t).trans
    (rideFoldMap_eq_some_iff cupCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), t)).symm

end FoldGrid

namespace DiscAlgebra

open LittleDiscs FoldGrid Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}
  {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌)

end DiscAlgebra

end Canon
