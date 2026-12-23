import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldInert
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldPlanar

/-!
# The folded section of an edge is the fold of an algebra

Forgetting the cells of the lines which are no points and folding the points onto their edges is
the fold of the lines.

## Main results

* `Canon.NerveSection.IsEquivalentTo.unlabel`
* `Canon.FoldGrid.forget_comp_foldEdges`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

/-- A map between single copies of pairs of edges is a composite when it is so cell by cell. -/
theorem SegalGamma.oneSmash_comp_eq_of_iff {n : ℕ} {X Z : MultiSimplex n} {Y : SegalGamma}
    (f : (SegalGamma.ofSimplices n).obj (op X) ⟶ Y)
    (g : Y ⟶ (SegalGamma.ofSimplices n).obj (op Z))
    (h : SegalGamma.smash.obj (SegalGamma.mk 1, (SegalGamma.ofSimplices n).obj (op X)) ⟶
      SegalGamma.smash.obj (SegalGamma.mk 1, (SegalGamma.ofSimplices n).obj (op Z)))
    (hh : ∀ (j : MultiSimplex.Cell X) (t : MultiSimplex.Cell Z),
      (∃ i, f.toFun (finPiFinEquiv j) = some i ∧ g.toFun i = some (finPiFinEquiv t)) ↔
        h.toFun (finProdFinEquiv ((0 : Fin 1), finPiFinEquiv j)) =
          some (finProdFinEquiv ((0 : Fin 1), finPiFinEquiv t))) :
    SegalGamma.oneSmash _ ≫ f ≫ g ≫ SegalGamma.oneSmashInv _ = h := by
  have cast₀ : ∀ {l : ℕ} (e : 1 * l = l) (i : Fin l),
      Fin.cast e (finProdFinEquiv ((0 : Fin 1), i)) = i := fun e i ↦ Fin.ext (by simp)
  refine SegalGamma.Hom.ext (funext fun x ↦ Option.ext fun z ↦ ?_)
  obtain ⟨⟨e, w⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨j, rfl⟩ := finPiFinEquiv.surjective w
  obtain ⟨⟨e', w'⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w'
  obtain rfl : e = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : e' = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine Iff.trans ?_ (hh j t)
  show ((f.toFun (Fin.cast _ (finProdFinEquiv ((0 : Fin 1), finPiFinEquiv j)))).bind
    fun i ↦ (g.toFun i).bind fun z ↦ some (Fin.cast _ z)) = _ ↔ _
  refine Iff.trans (iff_of_eq (congrArg (fun u ↦ ((f.toFun u).bind
    fun i ↦ (g.toFun i).bind fun z ↦ some (Fin.cast _ z)) = _) (cast₀ _ _))) ?_
  refine Option.bind_eq_some_iff.trans (exists_congr fun i ↦ and_congr_right fun _ ↦ ?_)
  refine Option.bind_eq_some_iff.trans ⟨?_, fun hi ↦ ⟨_, hi, congrArg some ?_⟩⟩
  · rintro ⟨z, hz, e⟩
    exact hz.trans (congrArg some ((cast₀ (Nat.one_mul _) z).symm.trans
      (Fin.ext (by simpa using congrArg Fin.val (Option.some.inj e)))))
  · refine Fin.ext ?_
    simp
    rfl

/-- A section pushed onto pairs of edges and read over one copy of them is equivalent to what a
value is carried to by the composed maps of indices. -/
theorem NerveSection.IsEquivalentTo.unlabel {S : SymmetricMonoidalQuasicategory.{u}} {n : ℕ}
    {C : Type} [SmallCategory C] {G : C ⥤ (MultiSimplex n)ᵒᵖ} {Γ : C ⥤ SegalGamma}
    {t : NerveSection (nerveMap Γ) S.diagram} {W W' : C → SegalGamma} {a : ∀ c, W c ⟶ W' c}
    {a' : ∀ c, W' c ⟶ Γ.obj c}
    {y : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve C).obj m),
      (S.diagram.obj (W (show ComposableArrows C m.unop.len from x).right)).obj m}
    (h : t.IsEquivalentTo fun {m} x ↦
      (S.diagram.map (a' (show ComposableArrows C m.unop.len from x).right)).app m
        ((S.diagram.map (a (show ComposableArrows C m.unop.len from x).right)).app m (y x)))
    (η : Γ ⟶ G ⋙ SegalGamma.ofSimplices n)
    {b : ∀ c, W c ⟶
      SegalGamma.smash.obj (SegalGamma.mk 1, (SegalGamma.ofSimplices n).obj (G.obj c))}
    (hb : ∀ c, a c ≫ a' c ≫ η.app c ≫ SegalGamma.oneSmashInv _ = b c) :
    ((NerveSection.toComp (q := nerveMap G) (G₀ := SegalGamma.ofSimplices n)
      (NerveSection.pushAlong (K := 𝟭 SegalGamma) t η)).push
        (inv (S.oneLabel n))).IsEquivalentTo fun {m} x ↦
      (S.diagram.map (b (show ComposableArrows C m.unop.len from x).right)).app m (y x) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h.pushAlong (K := 𝟭 SegalGamma) η
  let H' := NerveSection.toComp (G₀ := SegalGamma.ofSimplices n)
    (q := CartesianMonoidalCategory.fst _ (Δ[1] : SSet.{0}) ≫ nerveMap G) H
  refine ⟨H'.push (inv (S.oneLabel n)), fun x ↦ congrArg _ (h₀ x), fun {m} x ↦ ?_,
    fun x ↦ SSet.isEquivalenceEdge_mk'_app (hH x) _⟩
  refine (congrArg _ (h₁ x)).trans ?_
  let c := (show ComposableArrows C m.unop.len from x).right
  have hinv : (inv (S.oneLabel n)).app (G.obj c) =
      S.diagram.map (SegalGamma.oneSmashInv _) := by
    rw [NatIso.isIso_inv_app]
    refine IsIso.inv_eq_of_hom_inv_id ?_
    show S.diagram.map _ ≫ S.diagram.map _ = _
    rw [← S.diagram.map_comp, SegalGamma.oneSmash_inv]
    exact S.diagram.map_id _
  have e : S.diagram.map (a c) ≫ S.diagram.map (a' c) ≫
      S.diagram.map (η.app c) ≫ (inv (S.oneLabel n)).app (G.obj c) = S.diagram.map (b c) := by
    rw [hinv, ← hb c]
    simp only [Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) _

/-- The points over a cell fold onto given edges when a point does. -/
theorem FoldGrid.exists_forget_pointsTo_iff {J : Type} [SmallCategory J]
    {Ψ : J ⥤ LittleDiscs.ThirdsGrid} {Φ : J ⥤ FoldGrid}
    (P : LittleDiscs.CellsPart Ψ (Φ ⋙ FoldGrid.count)) {G : J ⥤ SegalGamma}
    (e : ∀ c, (Φ.obj c).Cell → Fin (G.obj c).card)
    (h : ∀ {c d : J} (g : c ⟶ d) q, ((Φ.map g).toFun q).map (e d) = (G.map g).toFun (e c q))
    {c : J} {β : Fin (Ψ.obj c).card} {v : Fin (G.obj c).card} {rel : Prop}
    (h₁ : ∀ p, P.cell c ((Φ.obj c).index p) = β → (e c p.1.1 = v ↔ rel))
    (h₂ : rel → ∃ p, P.cell c ((Φ.obj c).index p) = β) :
    (∃ i, (LittleDiscs.ThirdsGrid.cells.map (P.forget.app c)).toFun β = some i ∧
      ((FoldGrid.pointsTo Φ G e h).app c).toFun i = some v) ↔ rel := by
  constructor
  · rintro ⟨i, hi, hv⟩
    obtain ⟨p, rfl⟩ := (Φ.obj c).index.surjective i
    refine (h₁ p (P.point_eq_some_iff.1 hi)).1 (Eq.trans ?_ (Option.some.inj hv))
    exact congrArg (fun q ↦ e c q.1.1) ((Φ.obj c).index.symm_apply_apply p).symm
  · intro hr
    obtain ⟨p, hp⟩ := h₂ hr
    refine ⟨_, P.point_eq_some_iff.2 hp, congrArg some (Eq.trans ?_ ((h₁ p hp).2 hr))⟩
    exact congrArg (fun q ↦ e c q.1.1) ((Φ.obj c).index.symm_apply_apply p)

namespace FoldGrid

open LittleDiscs Planar

variable {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌) (c : (Over k)ᵒᵖ)

theorem cellEdge_eq_iff_folds {j : MultiSimplex.Cell ((lines r d a).obj c).unop}
    {p : (lowerGrid (edgeSet d a) c.unop).Point} (hp : lineCell r p = finPiFinEquiv j)
    (t : MultiSimplex.Cell c.unop.left) :
    cellEdge p.1.1 = finPiFinEquiv t ↔
      Folds foldCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), t) := by
  have hs := (standsFor_lineCell (r := r) p).1
  rw [hp, Equiv.symm_apply_apply] at hs
  refine ⟨fun ht ↦ ?_, fun h ↦ finPiFinEquiv.symm.injective ((Prod.ext_iff.1 (hs.unique h)).2.trans
    (Equiv.symm_apply_apply _ t).symm)⟩
  rw [ht, Equiv.symm_apply_apply] at hs
  exact hs

theorem cell_index (p : (lowerGrid (edgeSet d a) c.unop).Point) :
    (pointPart r d a).cell c (((ofLower (edgeSet d a)).obj c).index p) = lineCell r p :=
  congrArg (lineCell r) (pointAt_index p)

/-- **Folding the points onto their edges is the fold of the lines.** -/
theorem forget_comp_foldEdges :
    SegalGamma.oneSmash _ ≫ ThirdsGrid.cells.map ((pointPart r d a).forget.app c) ≫
        (foldEdges (edgeSet d a)).app c ≫ SegalGamma.oneSmashInv _ =
      (rideFold foldCurve r d a isValid_foldCurve).app c := by
  refine SegalGamma.oneSmash_comp_eq_of_iff _ _ _ fun j t ↦ ?_
  refine Iff.trans ?_
    (rideFoldMap_eq_some_iff foldCurve r d a c.unop (0 : Fin 1) j ((0 : Fin 1), t)).symm
  exact exists_forget_pointsTo_iff (G := (Over.forget k).op ⋙ SegalGamma.ofSimplices 2)
    (pointPart r d a) (fun _ ↦ cellEdge)
    (fun g q ↦ map_lowerMap (edgeSet d a) g q)
    (fun p hp ↦ cellEdge_eq_iff_folds r d a c ((cell_index r d a c p).symm.trans hp) t)
    fun h ↦ (exists_lineCell_eq h).imp fun p hp ↦ (cell_index r d a c p).trans hp

end FoldGrid

namespace DiscAlgebra

open LittleDiscs FoldGrid Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}
  {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌)

end DiscAlgebra

end Canon
