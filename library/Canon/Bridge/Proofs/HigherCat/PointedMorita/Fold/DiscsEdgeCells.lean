import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsEdgeCurve

/-!
# The two sides of a cap from the cells of the lines

Over a map into the vertices sent to `0`, forgetting the cells of the lines which are no points
and sending the points to the copy of their sign is the fold of the two sides of the cap.

## Main results

* `Canon.FoldGrid.forget_comp_pairLabel`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon

/-- A map from copies of `X'` to copies of `Z`, read on the equal `X`, is a composite from one
copy of `X` when it is so cell by cell. -/
theorem Planar.eqToHom_comp_eq_of_iff {n : ℕ} {X X' Z : MultiSimplex n} {Y q : SegalGamma}
    (e : X = X') (f : (SegalGamma.ofSimplices n).obj (op X) ⟶ Y)
    (g : Y ⟶ (Planar.levelIndex q n).obj (op Z))
    (h : (Planar.levelIndex (SegalGamma.mk 1) n).obj (op X') ⟶ (Planar.levelIndex q n).obj (op Z))
    (hh : ∀ (j : MultiSimplex.Cell X) (j' : MultiSimplex.Cell X'), (∀ i, (j' i : ℕ) = j i) →
      ∀ (b : Fin q.card) (t : MultiSimplex.Cell Z),
        (∃ i, f.toFun (finPiFinEquiv j) = some i ∧
            g.toFun i = some (finProdFinEquiv (b, finPiFinEquiv t))) ↔
          h.toFun (finProdFinEquiv ((0 : Fin 1), finPiFinEquiv j')) =
            some (finProdFinEquiv (b, finPiFinEquiv t))) :
    eqToHom (congrArg (fun l ↦ (Planar.levelIndex (SegalGamma.mk 1) n).obj (op l)) e) ≫ h =
      SegalGamma.oneSmash _ ≫ f ≫ g := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  have cast₀ : ∀ {l : ℕ} (e : 1 * l = l) (i : Fin l),
      Fin.cast e (finProdFinEquiv ((0 : Fin 1), i)) = i := fun e i ↦ Fin.ext (by simp)
  refine SegalGamma.Hom.ext (funext fun x ↦ Option.ext fun z ↦ ?_)
  obtain ⟨⟨e, w⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨j, rfl⟩ := finPiFinEquiv.surjective w
  obtain ⟨⟨b, w'⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w'
  obtain rfl : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (hh j j (fun _ ↦ rfl) b t).symm.trans ?_
  show _ ↔ ((f.toFun (Fin.cast _ (finProdFinEquiv ((0 : Fin 1), finPiFinEquiv j)))).bind
    g.toFun) = _
  exact Option.bind_eq_some_iff.symm.trans
    (iff_of_eq (congrArg (fun u ↦ (f.toFun u).bind g.toFun = _) (cast₀ _ _).symm))

namespace FoldGrid

open LittleDiscs Planar

/-- The points over a cell go to given edges in a given copy when a point does. -/
theorem exists_forget_signedPointsTo_iff {J : Type} [SmallCategory J] {Ψ : J ⥤ ThirdsGrid}
    {Φ : J ⥤ FoldGrid} (P : CellsPart Ψ (Φ ⋙ count)) {J' : Type} [SmallCategory J']
    (T : J' ⥤ J) (G : J' ⥤ SegalGamma) (e : ∀ c, (Φ.obj (T.obj c)).Cell → Fin (G.obj c).card)
    (he : ∀ {c d : J'} (g : c ⟶ d) q,
      (((T ⋙ Φ).map g).toFun q).map (e d) = (G.map g).toFun (e c q))
    (hK : ∀ c (q : ((T ⋙ Φ).obj c).Cell), q.1 ∈ ((T ⋙ Φ).obj c).inner)
    {c : J'} {β : Fin (Ψ.obj (T.obj c)).card} {b : Fin 2} {v : Fin (G.obj c).card} {rel : Prop}
    (h₁ : ∀ p, P.cell (T.obj c) ((Φ.obj (T.obj c)).index p) = β →
      (cond p.1.2 (0 : Fin 2) (1 : Fin 2) = b ∧ e c p.1.1 = v ↔ rel))
    (h₂ : rel → ∃ p, P.cell (T.obj c) ((Φ.obj (T.obj c)).index p) = β) :
    (∃ i, (ThirdsGrid.cells.map (P.forget.app (T.obj c))).toFun β = some i ∧
      ((signedPointsTo (T ⋙ Φ) G e he hK).app c).toFun i =
        some (finProdFinEquiv (b, v))) ↔ rel := by
  have hs : ∀ p : (Φ.obj (T.obj c)).Point,
      ((signedPointsTo (T ⋙ Φ) G e he hK).app c).toFun ((Φ.obj (T.obj c)).index p) =
        some (finProdFinEquiv (cond p.1.2 (0 : Fin 2) (1 : Fin 2), e c p.1.1)) := fun p ↦
    congrArg (fun q : (Φ.obj (T.obj c)).Point ↦
      some (finProdFinEquiv (cond q.1.2 (0 : Fin 2) (1 : Fin 2), e c q.1.1)))
        ((Φ.obj (T.obj c)).index.symm_apply_apply p)
  constructor
  · rintro ⟨i, hi, hv⟩
    obtain ⟨p, rfl⟩ := (Φ.obj (T.obj c)).index.surjective i
    have hv' := Prod.ext_iff.1 (finProdFinEquiv.injective (Option.some.inj ((hs p).symm.trans hv)))
    exact (h₁ p (P.point_eq_some_iff.1 hi)).1 hv'
  · intro hr
    obtain ⟨p, hp⟩ := h₂ hr
    refine ⟨_, P.point_eq_some_iff.2 hp, (hs p).trans ?_⟩
    obtain ⟨hb, hv⟩ := (h₁ p hp).2 hr
    rw [hb, hv]

variable {k k₀ k' : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌) {g : k' ⟶ k}
  {a' : k' d ⟶ ⦋0⦌} (hU : ∀ x, x ∈ pullLower (edgeSet d a) g)

theorem side_eq_iff (c : (Over k)ᵒᵖ) {j : MultiSimplex.Cell ((lines r d a).obj c).unop}
    {p : (lowerGrid (edgeSet d a) c.unop).Point} (hp : lineCell r p = finPiFinEquiv j)
    (b : Fin 2) (t : MultiSimplex.Cell c.unop.left) :
    cond p.1.2 (0 : Fin 2) (1 : Fin 2) = b ∧ cellEdge p.1.1 = finPiFinEquiv t ↔
      Folds foldCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), t) ∧
        b = if (j d : ℕ) ≤ foldSize (c.unop.hom d ≫ a) then 0 else 1 := by
  have hs := (standsFor_lineCell (r := r) p).2
  rw [hp, Equiv.symm_apply_apply] at hs
  rw [cellEdge_eq_iff_folds r d a c hp t, and_comm]
  refine and_congr_right fun _ ↦ ?_
  cases hb : p.1.2
  · rw [hb] at hs
    rw [if_neg (fun h ↦ Bool.false_ne_true (hs.2 h)), cond_false]
    exact eq_comm
  · rw [hb] at hs
    rw [if_pos (hs.1 rfl), cond_true]
    exact eq_comm

/-- **Sending the points to the copies of their signs is the fold of the two sides.** -/
theorem forget_comp_pairLabel (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = g d ≫ a)
    (c : (Over k')ᵒᵖ)
    (e : ((piOver (rideFamily foldCurve r d a)).obj ((Over.map g).obj c.unop)).left =
      ((piOver (rideFamily sideCurve (g ≫ r) d a')).obj c.unop).left) :
    eqToHom (congrArg (fun l ↦ (levelIndex (SegalGamma.mk 1) 2).obj (op l)) e) ≫
        rideFoldMap sideCurve (g ≫ r) d a' c.unop =
      SegalGamma.oneSmash _ ≫
        ThirdsGrid.cells.map ((pointPart r d a).forget.app ((Over.map g).op.obj c)) ≫
          (pairLabel (pullLower (edgeSet d a) g) hU).app c := by
  refine eqToHom_comp_eq_of_iff e _ _ _ fun j j' hj b t ↦ ?_
  refine Iff.trans ?_ ((rideFoldMap_eq_some_iff sideCurve (g ≫ r) d a' c.unop (0 : Fin 1) j'
    (b, t)).trans (folds_sideCurve_iff sq c.unop j' j hj b t)).symm
  exact exists_forget_signedPointsTo_iff (pointPart r d a) (Over.map g).op
    ((Over.forget k').op ⋙ SegalGamma.ofSimplices 2) (fun _ ↦ cellEdge)
    (fun f q ↦ map_lowerMap (pullLower (edgeSet d a) g) f q)
    (mem_inner_of_forall (pullLower (edgeSet d a) g) hU)
    (fun p hp ↦ side_eq_iff r d a _ ((cell_index r d a _ p).symm.trans hp) b t)
    fun h ↦ (exists_lineCell_eq h.1).imp fun p hp ↦ (cell_index r d a _ p).trans hp

end FoldGrid

end Canon
