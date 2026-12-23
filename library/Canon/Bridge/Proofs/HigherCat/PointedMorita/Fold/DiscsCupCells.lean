import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCupPair
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsEdgeCells

/-!
# The two sides of a cup from the cells of the lines

Over a map into the vertices sent to `1`, forgetting the cells of the lines of the cup which are no
points and sending the points to the copy of their sign is the fold of the two sides of the cup.

## Main results

* `Canon.FoldGrid.cupForget_comp_reversedPairLabelAlong`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon

/-- Reversing the edges, forgetting the cells in thirds and labelling the points is a map from
copies of equal cells, when it is so cell by cell. -/
theorem LittleDiscs.CellsPart.eqToHom_comp_eq_revEdges_forget {J J' : Type} [SmallCategory J]
    [SmallCategory J'] {P : J' ⥤ (MultiSimplex 2)ᵒᵖ} {d : Fin 2} {M : LittleDiscs.RowCut P d}
    {G : J' ⥤ SegalGamma} (R : LittleDiscs.CellsPart M.functor G)
    {P₀ : J ⥤ (MultiSimplex 2)ᵒᵖ} {Q : J ⥤ J'}
    (e : Q ⋙ P = P₀ ⋙ (MultiSimplex.revAll 2).op) (c : J)
    {η : (SegalGamma.ofSimplices 2).obj ((MultiSimplex.revAll 2).op.obj (P₀.obj c)) ⟶
      G.obj (Q.obj c)}
    (h : η ≍ LittleDiscs.ThirdsGrid.cells.map (R.forget.app (Q.obj c))) {X Z : MultiSimplex 2}
    {q : SegalGamma} (eX : (P₀.obj c).unop = X)
    (g : G.obj (Q.obj c) ⟶ (Planar.levelIndex q 2).obj (op Z))
    (F : (Planar.levelIndex (SegalGamma.mk 1) 2).obj (op X) ⟶
      (Planar.levelIndex q 2).obj (op Z))
    (hF : ∀ (j : MultiSimplex.Cell (P₀.obj c).unop) (j₀ : MultiSimplex.Cell X)
      (j' : MultiSimplex.Cell (P.obj (Q.obj c)).unop), (∀ i, (j₀ i : ℕ) = j i) →
      (∀ i, (j' i : ℕ) + j i + 1 = ((P₀.obj c).unop i).len) →
        ∀ (b : Fin q.card) (t : MultiSimplex.Cell Z),
          (∃ i, R.cell (Q.obj c) i = finPiFinEquiv j' ∧
              g.toFun i = some (finProdFinEquiv (b, finPiFinEquiv t))) ↔
            F.toFun (finProdFinEquiv ((0 : Fin 1), finPiFinEquiv j₀)) =
              some (finProdFinEquiv (b, finPiFinEquiv t))) :
    eqToHom (congrArg (fun l ↦ (Planar.levelIndex (SegalGamma.mk 1) 2).obj (op l)) eX) ≫ F =
      SegalGamma.oneSmash _ ≫ ((SegalGamma.revEdgesIso 2).inv.app (P₀.obj c) ≫ η) ≫ g := by
  refine Planar.eqToHom_comp_eq_of_iff eX _ _ _ fun j j₀ hj₀ b t ↦ ?_
  obtain ⟨j', hj, hη⟩ := R.exists_revEdges_forget_iff e c h j
  exact (exists_congr fun i ↦ and_congr_left' (hη i)).trans (hF j j₀ j' hj₀ hj b t)

namespace FoldGrid

open LittleDiscs MultiSimplex Planar

/-- A point goes to the copy of its sign and the edges given for its cell. -/
theorem toFun_signedPointsTo_index {J : Type} [SmallCategory J] {K : J ⥤ FoldGrid}
    {G : J ⥤ SegalGamma} {e : ∀ c, (K.obj c).Cell → Fin (G.obj c).card}
    {he : ∀ {c d : J} (g : c ⟶ d) q, ((K.map g).toFun q).map (e d) = (G.map g).toFun (e c q)}
    {hK : ∀ c (q : (K.obj c).Cell), q.1 ∈ (K.obj c).inner} (c : J) (p : (K.obj c).Point) :
    ((signedPointsTo K G e he hK).app c).toFun ((K.obj c).index p) =
      some (finProdFinEquiv (cond p.1.2 (0 : Fin 2) (1 : Fin 2), e c p.1.1)) :=
  congrArg (fun q : (K.obj c).Point ↦
    some (finProdFinEquiv (cond q.1.2 (0 : Fin 2) (1 : Fin 2), e c q.1.1)))
      ((K.obj c).index.symm_apply_apply p)

/-- The points over a cell go to given edges in a given copy when a point does, along two
functors. -/
theorem exists_cell_signedPointsTo_iff {J₁ J J' : Type} [SmallCategory J₁] [SmallCategory J]
    [SmallCategory J'] {Ψ : J₁ ⥤ ThirdsGrid} {Φ : J₁ ⥤ FoldGrid} (R : CellsPart Ψ (Φ ⋙ count))
    (T : J' ⥤ J) (Q : J ⥤ J₁) {G : J' ⥤ SegalGamma}
    {e : ∀ c, ((T ⋙ Q ⋙ Φ).obj c).Cell → Fin (G.obj c).card}
    {he : ∀ {c d : J'} (g : c ⟶ d) q,
      (((T ⋙ Q ⋙ Φ).map g).toFun q).map (e d) = (G.map g).toFun (e c q)}
    {hK : ∀ c (q : ((T ⋙ Q ⋙ Φ).obj c).Cell), q.1 ∈ ((T ⋙ Q ⋙ Φ).obj c).inner}
    {c : J'} {β : Fin (Ψ.obj (Q.obj (T.obj c))).card} {b : Fin 2} {v : Fin (G.obj c).card}
    {rel : Prop}
    (h₁ : ∀ p, R.cell (Q.obj (T.obj c)) ((Φ.obj (Q.obj (T.obj c))).index p) = β →
      (cond p.1.2 (0 : Fin 2) (1 : Fin 2) = b ∧ e c p.1.1 = v ↔ rel))
    (h₂ : rel → ∃ p, R.cell (Q.obj (T.obj c)) ((Φ.obj (Q.obj (T.obj c))).index p) = β) :
    (∃ i, R.cell (Q.obj (T.obj c)) i = β ∧
      ((signedPointsTo (T ⋙ Q ⋙ Φ) G e he hK).app c).toFun i =
        some (finProdFinEquiv (b, v))) ↔ rel :=
  exists_cell_value_iff R (fun p hp ↦ (iff_of_eq (congrArg (· = some (finProdFinEquiv (b, v)))
    (toFun_signedPointsTo_index (he := he) (hK := hK) c p))).trans
      ((Option.some_inj.trans (finProdFinEquiv.apply_eq_iff_eq.trans Prod.ext_iff)).trans
        (h₁ p hp))) h₂

variable {k k₀ k' : MultiSimplex 2} {r : k ⟶ k₀} {d : Fin 2} {a : k d ⟶ ⦋1⦌}

/-- Over the vertices sent to `1` a point has the side of its cell of the cup. -/
theorem cup_side_eq_iff {c : (Over k)ᵒᵖ}
    (hK : (c.unop.left d).len < cupSize (c.unop.hom d ≫ a))
    {j : MultiSimplex.Cell ((cupLines r d a).obj c).unop}
    {j' : MultiSimplex.Cell ((lines ((revAll 2).map r) d (revEdge d a)).obj
      ((Over.post (revAll 2)).op.obj c)).unop}
    (hj : ∀ i, (j' i : ℕ) + j i + 1 = (((cupLines r d a).obj c).unop i).len)
    {p : (lowerGrid (edgeSet d (revEdge d a)) ((Over.post (revAll 2)).op.obj c).unop).Point}
    (hp : lineCell ((revAll 2).map r) p = finPiFinEquiv j')
    (b : Fin 2) (t : MultiSimplex.Cell c.unop.left) :
    cond p.1.2 (0 : Fin 2) (1 : Fin 2) = b ∧
        reversedEdge (edgeSet d (revEdge d a)) c p.1.1 = finPiFinEquiv t ↔
      Folds cupCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), t) ∧
        b = if (j d : ℕ) ≤ cupSize (c.unop.hom d ≫ a) then 1 else 0 := by
  have hs := (standsFor_lineCell (r := (revAll 2).map r) p).2
  rw [hp, Equiv.symm_apply_apply] at hs
  rw [reversedEdge_eq_iff_folds hj hp t, and_comm]
  refine and_congr_right fun hfold ↦ ?_
  have hne : (j d : ℕ) ≠ cupSize (c.unop.hom d ≫ a) := fun e ↦ by
    rcases (afterValue_cupCurve_iff _ _ _ _ _).1 hfold.1 with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · change (t d : ℕ) + (j d : ℕ) = (c.unop.left d).len at h₁
      omega
    · change cupSize (c.unop.hom d ≫ a) < (j d : ℕ) at h₁
      omega
  have h₁ := (hj d).trans (len_cupLines_self r d a c)
  have hsize : foldSize (((Over.post (revAll 2)).op.obj c).unop.hom d ≫ revEdge d a) =
      cupSize (c.unop.hom d ≫ a) :=
    congrArg (fun z : SimplexCategory.rev.obj (c.unop.left d) ⟶ ⦋1⦌ ↦ foldSize z)
      (rev_map_apply_comp (c.unop.hom d) a)
  rw [hsize] at hs
  cases hb : p.1.2
  · rw [hb] at hs
    have : ¬ (j' d : ℕ) ≤ cupSize (c.unop.hom d ≫ a) := fun h ↦ Bool.false_ne_true (hs.2 h)
    rw [if_pos (by omega), cond_false]
    exact eq_comm
  · rw [hb] at hs
    have := hs.1 rfl
    rw [if_neg (by omega), cond_true]
    exact eq_comm

theorem exists_signed_iff_folds {g : k' ⟶ k}
    (hU : ∀ x, x ∈ pullLower (edgeSet d (revEdge d a)) ((revAll 2).map g)) (c : (Over k')ᵒᵖ)
    (hK : (c.unop.left d).len < cupSize (((Over.map g).op.obj c).unop.hom d ≫ a))
    {j : MultiSimplex.Cell ((cupLines r d a).obj ((Over.map g).op.obj c)).unop}
    {j' : MultiSimplex.Cell ((lines ((revAll 2).map r) d (revEdge d a)).obj
      ((Over.post (revAll 2)).op.obj ((Over.map g).op.obj c))).unop}
    (hj : ∀ i, (j' i : ℕ) + j i + 1 =
      (((cupLines r d a).obj ((Over.map g).op.obj c)).unop i).len)
    (b : Fin 2) (t : MultiSimplex.Cell c.unop.left) :
    (∃ i, (pointPart ((revAll 2).map r) d (revEdge d a)).cell
        ((Over.post (revAll 2)).op.obj ((Over.map g).op.obj c)) i = finPiFinEquiv j' ∧
      ((reversedPairLabelAlong (edgeSet d (revEdge d a)) g hU).app c).toFun i =
        some (finProdFinEquiv (b, finPiFinEquiv t))) ↔
      Folds cupCurve r d a ((Over.map g).op.obj c).unop (0 : Fin 1) j ((0 : Fin 1), t) ∧
        b = if (j d : ℕ) ≤ cupSize (((Over.map g).op.obj c).unop.hom d ≫ a) then 1 else 0 := by
  refine exists_cell_signedPointsTo_iff (pointPart ((revAll 2).map r) d (revEdge d a))
    (Over.map g).op (Over.post (revAll 2)).op
    (G := (Over.forget k').op ⋙ SegalGamma.ofSimplices 2)
    (e := fun c ↦ reversedEdge (edgeSet d (revEdge d a)) ((Over.map g).op.obj c))
    (he := fun f q ↦ map_reversedEdge (edgeSet d (revEdge d a)) ((Over.map g).op.map f)
      ((Over.post (revAll 2)).op.map ((Over.map g).op.map f)) rfl q)
    (fun p hp ↦ ?_) fun h ↦ ?_
  · exact cup_side_eq_iff (c := (Over.map g).op.obj c) hK hj
      ((cell_index ((revAll 2).map r) d (revEdge d a)
        ((Over.post (revAll 2)).op.obj ((Over.map g).op.obj c)) p).symm.trans hp) b t
  · obtain ⟨p, hp⟩ := exists_lineCell_eq ((folds_cupCurve_iff r d a _ hj
      (t' := fun i ↦ (t i).rev) fun i ↦ rev_add_self (t i)).2 h.1)
    exact ⟨p, (cell_index _ _ _ _ p).trans hp⟩

variable (r d a) {g : k' ⟶ k} {a' : k' d ⟶ ⦋0⦌}
  (hU : ∀ x, x ∈ pullLower (edgeSet d (revEdge d a)) ((revAll 2).map g))

/-- **Sending the reversed points to the copies of their signs is the fold of the two sides of the
cup.** -/
theorem cupForget_comp_reversedPairLabelAlong
    (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = g d ≫ a) (c : (Over k')ᵒᵖ)
    (e : ((piOver (rideFamily cupCurve r d a)).obj ((Over.map g).obj c.unop)).left =
      ((piOver (rideFamily cupSideCurve (g ≫ r) d a')).obj c.unop).left) :
    eqToHom (congrArg (fun l ↦ (levelIndex (SegalGamma.mk 1) 2).obj (op l)) e) ≫
        rideFoldMap cupSideCurve (g ≫ r) d a' c.unop =
      SegalGamma.oneSmash _ ≫ (cupForget r d a).app ((Over.map g).op.obj c) ≫
          (reversedPairLabelAlong (edgeSet d (revEdge d a)) g hU).app c := by
  refine (pointPart ((revAll 2).map r) d (revEdge d a)).eqToHom_comp_eq_revEdges_forget
    (post_lines r d a) ((Over.map g).op.obj c) (cupForgetRev_app_heq r d a _) e _ _
    fun j j₀ j' hj₀ hj b t ↦ ?_
  have hK : (c.unop.left d).len < cupSize (((Over.map g).op.obj c).unop.hom d ≫ a) := by
    have h := (apply_eq_one_iff (((Over.map g).op.obj c).unop.hom d ≫ a) (0 : Fin _)).1 (by
      show ((c.unop.hom d ≫ g d) ≫ a).toOrderHom 0 = 1
      rw [Category.assoc, ← sq]
      rfl)
    simpa using h
  exact (exists_signed_iff_folds hU c hK hj b t).trans
    ((rideFoldMap_eq_some_iff cupSideCurve (g ≫ r) d a' c.unop (0 : Fin 1) j₀ (b, t)).trans
      (folds_cupSideCurve_iff sq c.unop j₀ j hj₀ b t)).symm

end FoldGrid

end Canon
