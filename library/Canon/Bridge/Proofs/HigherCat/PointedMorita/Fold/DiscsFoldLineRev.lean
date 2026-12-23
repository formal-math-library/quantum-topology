import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCupLine
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldPlanar
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsMovedRestrict

/-!
# Reversed folded discs along an edge are planar

Reversing all simplices carries the lines of the cup over a pair to the lines of the fold over the
reversed pair. So an algebra over little discs with negated coordinates, read through folded discs
over the reversed maps into a pair, is the iterated algebra to which the algebra itself restricts,
read along the lines of the cup and pushed to the points, before the points are folded.

## Main definitions

* `Canon.LittleDiscs.CellsPart.cellsForget`
* `Canon.FoldGrid.cupLines`, `Canon.FoldGrid.cupForget`

## Main results

* `Canon.FoldGrid.post_lines`
* `Canon.DiscAlgebra.exists_isEquivalentTo_reversed_along`
* `Canon.DiscAlgebra.isEquivalentTo_restrictAlong_reversedGrids_edgeSet`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

namespace MultiSimplex

/-- Two functors to multi-simplices with simplices of the same lengths and maps with the same
values are equal. -/
theorem functor_op_ext {n : ℕ} {J : Type} [SmallCategory J] {F G : J ⥤ (MultiSimplex n)ᵒᵖ}
    (hlen : ∀ c i, ((F.obj c).unop i).len = ((G.obj c).unop i).len)
    (hval : ∀ {c c' : J} (f : c ⟶ c') i (x : Fin (((F.obj c').unop i).len + 1))
      (y : Fin (((G.obj c').unop i).len + 1)), (x : ℕ) = y →
      (((F.map f).unop i).toOrderHom x : ℕ) = ((G.map f).unop i).toOrderHom y) : F = G := by
  refine CategoryTheory.Functor.hext
    (fun c ↦ Opposite.unop_injective (funext fun i ↦ SimplexCategory.ext (hlen c i)))
    fun c c' f ↦ ?_
  have key : ∀ {v w v' w' : MultiSimplex n} (φ : w ⟶ v) (ψ : w' ⟶ v'), v = v' → w = w' →
      (∀ i (x : Fin ((w i).len + 1)) (y : Fin ((w' i).len + 1)), (x : ℕ) = y →
        ((φ i).toOrderHom x : ℕ) = (ψ i).toOrderHom y) → φ.op ≍ ψ.op := by
    rintro v w _ _ φ ψ rfl rfl h
    exact heq_of_eq (congrArg Quiver.Hom.op (funext fun i ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (h i x x rfl)))))
  exact key (F.map f).unop (G.map f).unop
    (funext fun i ↦ SimplexCategory.ext (hlen c i))
    (funext fun i ↦ SimplexCategory.ext (hlen c' i)) (hval f)

theorem rev_map_apply_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    SimplexCategory.rev.map f ≫ SimplexCategory.rev.map g = SimplexCategory.rev.map (f ≫ g) :=
  (SimplexCategory.rev.map_comp f g).symm

end MultiSimplex

/-- A section restricted along a functor and equivalent to given values, restricted along a
composite with that functor, is equivalent to those values read along the other functor. -/
theorem NerveSection.isEquivalentTo_restrictAlong_comp {C D E I : Type} [SmallCategory C]
    [SmallCategory D] [SmallCategory E] [SmallCategory I] {G : E ⥤ I} {F : I ⥤ SSet.{u}}
    (s : NerveSection (nerveMap G) F) {Φ : D ⥤ E} (Q : C ⥤ D)
    {r : ∀ {m : SimplexCategoryᵒᵖ} (y : (CategoryTheory.nerve D).obj m),
      (F.obj (NerveSection.chain (nerveMap (Φ ⋙ G)) y).right).obj m}
    (h : (s.restrictAlong Φ rfl).IsEquivalentTo r)
    (t : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve C).obj m),
      (F.obj (NerveSection.chain (nerveMap ((Q ⋙ Φ) ⋙ G)) x).right).obj m)
    (ht : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve C).obj m),
      t x = r ((nerveMap Q).app m x)) :
    (s.restrictAlong (Q ⋙ Φ) rfl).IsEquivalentTo t := by
  obtain rfl : @t = fun {m} x ↦ r ((nerveMap Q).app m x) := funext fun m ↦ funext fun x ↦ ht x
  exact h.pullback (nerveMap Q)

namespace LittleDiscs.CellsPart

variable {J : Type} [SmallCategory J] {Ψ : J ⥤ ThirdsGrid} {G : J ⥤ SegalGamma}

/-- Forgetting the cells which are not embedded, on finite pointed sets. -/
def cellsForget (P : CellsPart Ψ G) : Ψ ⋙ ThirdsGrid.cells ⟶ G :=
  Functor.whiskerRight P.forget ThirdsGrid.cells

end LittleDiscs.CellsPart

namespace FoldGrid

open MultiSimplex Planar

variable {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌)

/-- A map of a simplex to `[1]`, reversed. -/
abbrev revEdge : (revAll 2).obj k d ⟶ ⦋1⦌ := SimplexCategory.rev.map a

/-- The pairs of simplices of the lines of the cup. -/
abbrev cupLines : (Over k)ᵒᵖ ⥤ (MultiSimplex 2)ᵒᵖ :=
  rideOver cupCurve r d a ⋙ (Over.forget k₀).op

section Direction

variable {K K₀ K₀' : SimplexCategory} {a' : K ⟶ ⦋1⦌}
  {Φ : Over (SimplexCategory.rev.obj K) ⥤ Over K₀'} {Φ' : Over K ⥤ Over K₀}
  (hΦ : Φ = foldCurve.lineFunctor (SimplexCategory.rev.map a'))
  (hΦ' : Φ' = cupCurve.lineFunctor a')

include hΦ hΦ'

theorem len_line_rev (g : Over K) :
    (Φ.obj (Over.mk (SimplexCategory.rev.map g.hom))).left.len =
      (SimplexCategory.rev.obj (Φ'.obj g).left).len := by
  subst hΦ hΦ'
  show foldCurve.card _ + 1 = cupCurve.card _ + 1
  rw [card_foldCurve, card_cupCurve]
  exact congrArg (fun z : SimplexCategory.rev.obj g.left ⟶ ⦋1⦌ ↦ foldSize z + foldSize z + 1)
    (rev_map_apply_comp g.hom a')

theorem val_line_rev {g g' : Over K} (f : g ⟶ g')
    (f' : Over.mk (SimplexCategory.rev.map g.hom) ⟶ Over.mk (SimplexCategory.rev.map g'.hom))
    (hf' : f'.left = SimplexCategory.rev.map f.left)
    (x : Fin ((Φ.obj (Over.mk (SimplexCategory.rev.map g.hom))).left.len + 1))
    (y : Fin ((SimplexCategory.rev.obj (Φ'.obj g).left).len + 1)) (hxy : (x : ℕ) = y) :
    ((Φ.map f').left.toOrderHom x : ℕ) =
      (SimplexCategory.rev.map (Φ'.map f).left).toOrderHom y := by
  subst hΦ hΦ'
  rw [rev_map_val]
  show foldCurve.linePos f'.left _ x = cupCurve.card (g'.hom ≫ a') + 1 -
    cupCurve.linePos f.left _ y.rev
  have hy : (y.rev : ℕ) = cupCurve.card (g.hom ≫ a') + 1 - y := by
    show cupCurve.card (g.hom ≫ a') + 1 + 1 - ((y : ℕ) + 1) = _
    omega
  have hylt : (y : ℕ) < cupCurve.card (g.hom ≫ a') + 1 + 1 := y.isLt
  have key : ∀ {η η' : _ ⟶ ⦋1⦌} {θ : _ ⟶ ⦋1⦌} (φ : SimplexCategory.rev.obj g.left ⟶
      SimplexCategory.rev.obj g'.left) (h : φ ≫ η' = η), θ = g'.hom ≫ a' →
      η = SimplexCategory.rev.map (g.hom ≫ a') → η' = SimplexCategory.rev.map θ →
      φ = SimplexCategory.rev.map f.left → ∀ (hf : f.left ≫ g'.hom ≫ a' = g.hom ≫ a'),
      foldCurve.linePos φ h x = cupCurve.card (g'.hom ≫ a') + 1 -
        cupCurve.linePos f.left hf y.rev := by
    rintro _ _ _ _ h rfl rfl rfl rfl hf
    have e := linePos_cupCurve f.left hf h (j := y.rev) (j' := x)
      (by rw [card_cupCurve] at hy hylt; omega)
    rw [card_cupCurve]
    omega
  exact key f'.left _ rfl (rev_map_apply_comp g.hom a') (rev_map_apply_comp g'.hom a') hf' _

end Direction

theorem len_ride_rev {K K₀ : SimplexCategory} {r' : K ⟶ K₀}
    {Φ : Over (SimplexCategory.rev.obj K) ⥤ Over (SimplexCategory.rev.obj K₀)}
    {Φ' : Over K ⥤ Over K₀} (hΦ : Φ = Over.map (SimplexCategory.rev.map r'))
    (hΦ' : Φ' = Over.map r') (g : Over K) :
    (Φ.obj (Over.mk (SimplexCategory.rev.map g.hom))).left.len =
      (SimplexCategory.rev.obj (Φ'.obj g).left).len := by
  subst hΦ hΦ'
  rfl

theorem val_ride_rev {K K₀ : SimplexCategory} {r' : K ⟶ K₀}
    {Φ : Over (SimplexCategory.rev.obj K) ⥤ Over (SimplexCategory.rev.obj K₀)}
    {Φ' : Over K ⥤ Over K₀} (hΦ : Φ = Over.map (SimplexCategory.rev.map r'))
    (hΦ' : Φ' = Over.map r') {g g' : Over K} (f : g ⟶ g')
    (f' : Over.mk (SimplexCategory.rev.map g.hom) ⟶ Over.mk (SimplexCategory.rev.map g'.hom))
    (hf' : f'.left = SimplexCategory.rev.map f.left)
    (x : Fin ((Φ.obj (Over.mk (SimplexCategory.rev.map g.hom))).left.len + 1))
    (y : Fin ((SimplexCategory.rev.obj (Φ'.obj g).left).len + 1)) (hxy : (x : ℕ) = y) :
    ((Φ.map f').left.toOrderHom x : ℕ) =
      (SimplexCategory.rev.map (Φ'.map f).left).toOrderHom y := by
  subst hΦ hΦ'
  obtain rfl : x = y := Fin.ext hxy
  show (f'.left.toOrderHom x : ℕ) = (SimplexCategory.rev.map f.left).toOrderHom x
  rw [hf']

/-- **The lines of the fold over the reversed pair are those of the cup, reversed.** -/
theorem post_lines :
    (Over.post (revAll 2)).op ⋙ lines ((revAll 2).map r) d (revEdge d a) =
      cupLines r d a ⋙ (revAll 2).op := by
  refine MultiSimplex.functor_op_ext (fun c i ↦ ?_) fun {c c'} f i x y hxy ↦ ?_
  · rcases eq_or_ne i d with rfl | hi
    · exact len_line_rev (rideFamily_self foldCurve ((revAll 2).map r) i (revEdge i a))
        (rideFamily_self cupCurve r i a) (Over.mk (c.unop.hom i))
    · exact len_ride_rev (rideFamily_of_ne foldCurve ((revAll 2).map r) d (revEdge d a) hi)
        (rideFamily_of_ne cupCurve r d a hi) (Over.mk (c.unop.hom i))
  · let fi : Over.mk (c'.unop.hom i) ⟶ Over.mk (c.unop.hom i) :=
      Over.homMk (f.unop.left i) (congrFun (Over.w f.unop) i)
    let fi' : Over.mk (SimplexCategory.rev.map (c'.unop.hom i)) ⟶
        Over.mk (SimplexCategory.rev.map (c.unop.hom i)) :=
      Over.homMk (SimplexCategory.rev.map (f.unop.left i))
        ((rev_map_apply_comp _ _).trans
          (congrArg SimplexCategory.rev.map (congrFun (Over.w f.unop) i)))
    rcases eq_or_ne i d with rfl | hi
    · exact val_line_rev (rideFamily_self foldCurve ((revAll 2).map r) i (revEdge i a))
        (rideFamily_self cupCurve r i a) fi fi' rfl x y hxy
    · exact val_ride_rev (rideFamily_of_ne foldCurve ((revAll 2).map r) d (revEdge d a) hi)
        (rideFamily_of_ne cupCurve r d a hi) fi fi' rfl x y hxy

/-- The cells of the reversed lines of the cup as cells in thirds of the lines of the fold, and
of those the points of the reversed folded grids. -/
def cupForgetRev : cupLines r d a ⋙ (revAll 2).op ⋙ SegalGamma.ofSimplices 2 ⟶
    reversedGrids (edgeSet d (revEdge d a)) ⋙ count :=
  eqToHom ((congrArg (· ⋙ SegalGamma.ofSimplices 2) (post_lines r d a).symm).trans
      (congrArg ((Over.post (revAll 2)).op ⋙ ·)
        (middleCut ((revAll 2).map r) d (revEdge d a)).functor_comp_cells.symm)) ≫
    Functor.whiskerLeft (Over.post (revAll 2)).op
      (pointPart ((revAll 2).map r) d (revEdge d a)).cellsForget

/-- The cells of the lines of the cup go to the points of the reversed folded grids. -/
def cupForget : cupLines r d a ⋙ SegalGamma.ofSimplices 2 ⟶
    reversedGrids (edgeSet d (revEdge d a)) ⋙ count :=
  Functor.whiskerLeft (cupLines r d a) (SegalGamma.revEdgesIso 2).inv ≫ cupForgetRev r d a

theorem cupForgetRev_app_heq (c : (Over k)ᵒᵖ) :
    (cupForgetRev r d a).app c ≍ LittleDiscs.ThirdsGrid.cells.map
      ((pointPart ((revAll 2).map r) d (revEdge d a)).forget.app
        ((Over.post (revAll 2)).op.obj c)) := by
  have key : ∀ {F F' G : (Over k)ᵒᵖ ⥤ SegalGamma} (e : F = F') (ν : F' ⟶ G),
      (eqToHom e ≫ ν).app c ≍ ν.app c := by
    rintro F _ G rfl ν
    simp
  exact key _ _

end FoldGrid

namespace DiscAlgebra

open LittleDiscs FoldGrid MultiSimplex

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra n S)
  {A A' : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))}
  {J : Type} [SmallCategory J] (P : J ⥤ (MultiSimplex n)ᵒᵖ) {G : J ⥤ SegalGamma}
  (η : P ⋙ (revAll n).op ⋙ SegalGamma.ofSimplices n ⟶ G)

/-- The iterated algebra of negated discs read along a functor over reversed multi-simplices is
that of the discs read along the functor and renumbered. -/
theorem exists_isEquivalentTo_reversed_along (hA : D.RestrictsTo A)
    (hA' : (D.moved (LinearIsometryEquiv.neg ℝ)).RestrictsTo A') :
    ∃ u : NerveSection (nerveMap G) S.diagram,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve J).obj m), u.app x =
        (S.diagram.map (η.app (show ComposableArrows J m.unop.len from x).right)).app m
          ((S.diagram.map (SegalGamma.oneSmash _)).app m
            (A'.1.app (m := m) ((nerveMap (P ⋙ (revAll n).op)).app m x)))) ∧
      u.IsEquivalentTo fun {m} x ↦
        (S.diagram.map ((SegalGamma.revEdgesIso n).inv.app
            (P.obj (show ComposableArrows J m.unop.len from x).right) ≫
          η.app (show ComposableArrows J m.unop.len from x).right)).app m
          ((S.diagram.map (SegalGamma.oneSmash _)).app m
            (A.1.app (m := m) ((nerveMap P).app m x))) := by
  obtain ⟨a₀, hn, hp⟩ := D.exists_isEquivalentTo_reversed hA hA'
  let c₀ : NerveSection (nerveMap (P ⋙ (revAll n).op ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    a₀.restrictAlong P rfl
  let b₁ : NerveSection (nerveMap (P ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    (NerveSection.pushAlong (K := 𝟭 SegalGamma)
      (G := (revAll n).op ⋙ SegalGamma.ofSimplices n) a₀
      (SegalGamma.revEdgesIso n).hom).restrictAlong P rfl
  let ε : P ⋙ SegalGamma.ofSimplices n ⟶ G :=
    Functor.whiskerLeft P (SegalGamma.revEdgesIso n).inv ≫ η
  let c₁ := NerveSection.pushAlong (K := 𝟭 SegalGamma)
    (G := P ⋙ (revAll n).op ⋙ SegalGamma.ofSimplices n) c₀ η
  have hc₁ := NerveSection.IsEquivalentTo.pushAlong (K := 𝟭 SegalGamma)
    (G₀ := P ⋙ (revAll n).op ⋙ SegalGamma.ofSimplices n) (s := c₀)
    (hn.pullback (nerveMap P)) η
  have hb₁ := NerveSection.IsEquivalentTo.pushAlong (K := 𝟭 SegalGamma)
    (G₀ := P ⋙ SegalGamma.ofSimplices n) (s := b₁) (hp.pullback (nerveMap P)) ε
  have hb : NerveSection.pushAlong (K := 𝟭 SegalGamma)
      (G := P ⋙ SegalGamma.ofSimplices n) b₁ ε = c₁ := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)
    let c := (show ComposableArrows J m.unop.len from x).right
    let e := (SegalGamma.revEdgesIso n).app (P.obj c)
    show (S.diagram.map (e.inv ≫ η.app c)).app m ((S.diagram.map e.hom).app m (c₀.app x)) =
      (S.diagram.map (η.app c)).app m (c₀.app x)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (S.diagram.map_comp e.hom (e.inv ≫ η.app c)) m) _).symm.trans ?_
    rw [Iso.hom_inv_id_assoc]
  obtain ⟨u, hu⟩ := hc₁.exists_eq
  have h₁ : c₁.IsEquivalentTo u.app := by
    refine Eq.mp (congrArg (fun r ↦ c₁.IsEquivalentTo r) ?_) hc₁
    exact funext fun m ↦ funext fun x ↦ (hu x).symm
  exact ⟨u, hu, NerveSection.IsEquivalentTo.trans S.isQuasicategory (t := c₁)
    (h₁.symm S.isQuasicategory) (hb ▸ hb₁)⟩

/-- A section which is, restricted along a functor, the iterated algebra of negated discs read
along reversed simplices is, restricted along the composite, that of the discs, renumbered. -/
theorem isEquivalentTo_restrictAlong_of_reversed {D₁ E : Type} [SmallCategory D₁]
    [SmallCategory E] {N : E ⥤ SegalGamma} (F : NerveSection (nerveMap N) S.diagram)
    {Φ : D₁ ⥤ E} {Q : J ⥤ D₁} {P' : D₁ ⥤ (MultiSimplex n)ᵒᵖ}
    (e : Q ⋙ P' = P ⋙ (revAll n).op)
    (θ : ∀ c, (SegalGamma.ofSimplices n).obj (P'.obj c) ⟶ N.obj (Φ.obj c))
    (η : P ⋙ (revAll n).op ⋙ SegalGamma.ofSimplices n ⟶ (Q ⋙ Φ) ⋙ N)
    (hη : ∀ c, η.app c ≍ θ (Q.obj c))
    (h : (F.restrictAlong Φ rfl).IsEquivalentTo fun {m} y ↦
      (S.diagram.map (θ (show ComposableArrows D₁ m.unop.len from y).right)).app m
        ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A'.1.app (m := m) ((nerveMap P').app m y))))
    (hA : D.RestrictsTo A) (hA' : (D.moved (LinearIsometryEquiv.neg ℝ)).RestrictsTo A') :
    (F.restrictAlong (Q ⋙ Φ) rfl).IsEquivalentTo fun {m} x ↦
      (S.diagram.map ((SegalGamma.revEdgesIso n).inv.app
          (P.obj (show ComposableArrows J m.unop.len from x).right) ≫
        η.app (show ComposableArrows J m.unop.len from x).right)).app m
        ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A.1.app (m := m) ((nerveMap P).app m x))) := by
  obtain ⟨u, hu, hU⟩ := D.exists_isEquivalentTo_reversed_along P η hA hA'
  refine NerveSection.IsEquivalentTo.trans S.isQuasicategory (t := u) ?_ hU
  refine F.isEquivalentTo_restrictAlong_comp Q h u.app fun {m} x ↦ (hu x).trans ?_
  have key : ∀ {P₁ P₂ : J ⥤ (MultiSimplex n)ᵒᵖ}, P₁ = P₂ → ∀ {Y : SegalGamma}
      (θ₁ : (SegalGamma.ofSimplices n).obj
        (P₁.obj (show ComposableArrows J m.unop.len from x).right) ⟶ Y)
      (θ₂ : (SegalGamma.ofSimplices n).obj
        (P₂.obj (show ComposableArrows J m.unop.len from x).right) ⟶ Y), θ₁ ≍ θ₂ →
      (S.diagram.map θ₁).app m ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A'.1.app (m := m) ((nerveMap P₁).app m x))) =
        (S.diagram.map θ₂).app m ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A'.1.app (m := m) ((nerveMap P₂).app m x))) := by
    rintro P₁ _ rfl Y θ₁ θ₂ hθ
    rw [eq_of_heq hθ]
  exact key e.symm _ _ (hη _)

/-- An equivalence with values pushed along forgetting cells in thirds, read with the forgetting
on finite pointed sets. -/
theorem isEquivalentTo_cellsForget {D₁ : Type} [SmallCategory D₁] {P' : D₁ ⥤ (MultiSimplex 2)ᵒᵖ}
    {S : SymmetricMonoidalQuasicategory.{u}}
    {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}
    {d : Fin 2} {M : RowCut P' d} {Φ : D₁ ⥤ FoldGrid}
    (R : CellsPart M.functor (Φ ⋙ FoldGrid.count))
    (F : NerveSection (nerveMap (Φ ⋙ FoldGrid.count)) S.diagram)
    (h : F.IsEquivalentTo fun {m} y ↦
      (S.diagram.map (ThirdsGrid.cells.map (R.forget.app
        (show ComposableArrows D₁ m.unop.len from y).right))).app m
        ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A.1.app (m := m) ((nerveMap P').app m y)))) :
    F.IsEquivalentTo fun {m} y ↦
      (S.diagram.map ((R.cellsForget.app (show ComposableArrows D₁ m.unop.len from y).right :
          (SegalGamma.ofSimplices 2).obj
            (P'.obj (show ComposableArrows D₁ m.unop.len from y).right) ⟶ _))).app m
        ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A.1.app (m := m) ((nerveMap P').app m y))) := h

section Edge

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}
  {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌)

/-- **Reversed folded discs along an edge are planar**: over the reversed maps, the algebra with
negated coordinates read through folded discs is the iterated algebra restricted along the lines of
the cup and pushed to the points. -/
theorem isEquivalentTo_restrictAlong_reversedGrids_edgeSet
    (s : CategoryTheory.nerve FoldGrid ⟶ (FoldGrid.foldRule.part : SSet.{0}))
    (hs : s ≫ FoldGrid.foldRule.partBase = 𝟙 _)
    (F : NerveSection (nerveMap FoldGrid.count) S.diagram)
    (hF : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve FoldGrid).obj m),
      F.app x ≍ (D.moved (LinearIsometryEquiv.neg ℝ)).toSection.app
        ((s ≫ FoldGrid.foldRule.partDiscs).app m x))
    (hA : D.RestrictsTo A) :
    (F.restrictAlong (reversedGrids (edgeSet d (revEdge d a))) rfl).IsEquivalentTo fun {m} x ↦
      (S.diagram.map ((cupForget r d a).app
        (show ComposableArrows (Over k)ᵒᵖ m.unop.len from x).right)).app m
        ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A.1.app (m := m) ((nerveMap (cupLines r d a)).app m x))) := by
  obtain ⟨A', hA'⟩ := DiscAlgebra.exists_restrictsTo (D.moved (LinearIsometryEquiv.neg ℝ))
  exact D.isEquivalentTo_restrictAlong_of_reversed (cupLines r d a) F (post_lines r d a)
    (pointPart ((revAll 2).map r) d (revEdge d a)).cellsForget.app
    (cupForgetRev r d a) (cupForgetRev_app_heq r d a)
    (isEquivalentTo_cellsForget (pointPart ((revAll 2).map r) d (revEdge d a)) _
      ((D.moved (LinearIsometryEquiv.neg ℝ)).isEquivalentTo_restrictAlong_ofLower_edgeSet
        ((revAll 2).map r) d (revEdge d a) s hs F hF hA')) hA hA'

end Edge

end DiscAlgebra

end Canon
