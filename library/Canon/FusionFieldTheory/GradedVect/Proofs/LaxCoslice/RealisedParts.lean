/-
The vertical and the horizontal part of the diagonal in the total simplicial space.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Realisation
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.VerticalArrows

/-!
# Parts of the realised arrows

The diagonal of the décalage at the unit goes to the total simplicial space. Its vertical line
goes through the vertical line there, and on its horizontal line the vertical sides are
degenerate. So the arrow of a lax triangle under the unit is an arrow with degenerate vertical
side followed by the image of a vertical arrow.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.coneVertical`, `verticalMap_diagonalTotal`: the vertical part.
* `FusionFieldTheory.Codiagonal.coneLevels`, `horizontalMap_diagonalTotal`: the horizontal one.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index levelMap corepMap vertexIndex part evalModel model)

noncomputable section

namespace FusionFieldTheory.Codiagonal

open MarkedDecalage PinnedDecalage
open Dualizable (zeroFunctor)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- A level map at a map of multi-indices, in a fixed label. -/
theorem map_levelMap (r : ℕ) {k k' : Fin 2 → SimplexCategory} (g : k' ⟶ k) :
    (C.obj (r : SegalGamma)).map g.op ≫ levelMap C (Index.mk r k') =
      levelMap C (Index.mk r k) ≫
        Canon.mapSpace.precomp (corepMap (vertexIndex r g)) (model C) := by
  refine Eq.trans (congrArg (· ≫ _) ?_)
    (CobordismLow.Local.levelMap_naturality (C := C) (vertexIndex r g)).symm
  change _ = (C.map (𝟙 _)).app _ ≫ _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact (Category.id_comp _).symm

variable (C) (r : ℕ) {T : SimplicialObject (SimplicialObject SSet.{0})}
  (ψ : T ⟶ (C.obj (r : SegalGamma)).cells 1)

/-- A map into the cells, in the replacement. -/
def intoLevels (a q : SimplexCategory) : (T.obj (op a)).obj (op q) ⟶ level C r a q :=
  (ψ.app (op a)).app (op q) ≫ (C.obj (r : SegalGamma)).map
      (entriesHom (k := pairIndex a q) (k' := cellPlace a q) (𝟙 _) (𝟙 _)).op ≫
    (toLevels C r).app (op (pairIndex a q))

/-- Maps of multi-indices in the cells after a map to the replacement. -/
theorem cells_toLevels {a a' q q' : SimplexCategory} (f : a' ⟶ a) (g : q' ⟶ q) :
    (C.obj (r : SegalGamma)).map (entriesHom (k := cellPlace a' q') (k' := cellPlace a q) f g).op ≫
        (C.obj (r : SegalGamma)).map
          (entriesHom (k := pairIndex a' q') (k' := cellPlace a' q') (𝟙 _) (𝟙 _)).op ≫
        (toLevels C r).app (op (pairIndex a' q')) =
      ((C.obj (r : SegalGamma)).map
          (entriesHom (k := pairIndex a q) (k' := cellPlace a q) (𝟙 _) (𝟙 _)).op ≫
        (toLevels C r).app (op (pairIndex a q))) ≫ levMap C r f g := by
  let X := C.obj (r : SegalGamma)
  refine Eq.trans ?_ ((congrArg (X.map _ ≫ ·) ((toLevels C r).naturality (pairHom f g).op)).trans
    (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  refine (X.map_comp _ _).symm.trans (Eq.trans (congrArg X.map
    (Quiver.Hom.unop_inj (entries_ext ?_ ?_))) (X.map_comp _ _))
  · exact (Category.id_comp (obj := SimplexCategory) f).trans
      (Category.comp_id (obj := SimplexCategory) f).symm
  · exact (Category.id_comp (obj := SimplexCategory) g).trans
      (Category.comp_id (obj := SimplexCategory) g).symm

/-- The maps of the cells are maps of multi-indices. -/
theorem cells_map_entries (X : NUpleSimplicialSpace.{0} 2) {a a' q q' : SimplexCategory}
    (f : a' ⟶ a) (g : q' ⟶ q) :
    ((X.cells 1).map f.op).app (op q) ≫ ((X.cells 1).obj (op a')).map g.op =
      X.map (entriesHom (k := cellPlace a' q') (k' := cellPlace a q) f g).op := by
  refine (X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj (entries_ext ?_ ?_)))
  · exact Category.id_comp (obj := SimplexCategory) f
  · exact Category.comp_id (obj := SimplexCategory) g

/-- A map into the cells is natural in the replacement. -/
theorem intoLevels_map {a a' q q' : SimplexCategory} (f : a' ⟶ a) (g : q' ⟶ q) :
    (T.map f.op).app (op q) ≫ (T.obj (op a')).map g.op ≫ intoLevels C r ψ a' q' =
      intoLevels C r ψ a q ≫ levMap C r f g := by
  let X := C.obj (r : SegalGamma)
  refine (congrArg (fun t ↦ (T.map f.op).app (op q) ≫ t) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((ψ.app (op a')).naturality g.op)).trans (Category.assoc _ _ _)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (congrArg (fun t ↦ t.app (op q)) (ψ.naturality f.op))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg ((ψ.app (op a)).app (op q) ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cells_map_entries X f g)).trans
    (cells_toLevels C r f g))

/-- The rectangles of a diagonal of squares. -/
theorem diagonalSquares_restrict {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (diagonalSpaceMap ψ ≫ diagonalSquares C r ≫
        Functor.whiskerLeft lineFunctor.op ((ofSquares C).app (r : SegalGamma))).app (op n) ≫
          restrict C r f g h =
      intoLevels C r ψ n n ≫ levMap C r f g := by
  let X := C.obj (r : SegalGamma)
  change ((ψ.app (op n)).app (op n) ≫ X.map _ ≫ ((ofSquares C).app (r : SegalGamma)).app
    (op (lineFunctor.obj n))) ≫ restrict C r f g h = _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (ofSquares_restrict C r f g h)))).trans ?_)
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (cells_toLevels C r f g)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  refine (X.map_comp _ _).symm.trans (Eq.trans (congrArg X.map
    (Quiver.Hom.unop_inj (entries_ext ?_ ?_))) (X.map_comp _ _))
  · exact (Category.comp_id (obj := SimplexCategory) f).trans
      (Category.id_comp (obj := SimplexCategory) f).symm
  · exact (Category.comp_id (obj := SimplexCategory) g).trans
      (Category.id_comp (obj := SimplexCategory) g).symm

/-- A map into the cells on the vertical lines. -/
def intoVertical : T.obj (op ⦋0⦌) ⟶ vertical C r where
  app q := intoLevels C r ψ ⦋0⦌ q.unop
  naturality := by
    rintro ⟨q⟩ ⟨q'⟩ ⟨g⟩
    refine Eq.trans ?_ (intoLevels_map C r ψ (𝟙 ⦋0⦌) g)
    rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl

/-- A diagonal of squares on the vertical line. -/
theorem verticalMap_diagonalSquares :
    verticalMap T ≫ diagonalSpaceMap ψ ≫ diagonalSquares C r ≫
        Functor.whiskerLeft lineFunctor.op ((ofSquares C).app (r : SegalGamma)) =
      intoVertical C r ψ ≫ verticalTotal C r := by
  let X := C.obj (r : SegalGamma)
  refine NatTrans.ext (funext ?_)
  rintro ⟨n⟩
  let u : plane n ⟶ pairIndex ⦋0⦌ n := verticalHom n
  let v : pairIndex ⦋0⦌ n ⟶ cellPlace ⦋0⦌ n := entriesHom (𝟙 _) (𝟙 _)
  let w : plane n ⟶ cellPlace n n := entriesHom (𝟙 _) (𝟙 _)
  let c : cellPlace n n ⟶ cellPlace ⦋0⦌ n := entriesHom (collapse n) (𝟙 _)
  let ι := Canon.mapSpace.precomp (part (triangle r n)).ι (model C)
  change (T.map (collapse n).op).app (op n) ≫ (ψ.app (op n)).app (op n) ≫ X.map w.op ≫
    levelMap C (Index.mk r (plane n)) ≫ ι = ((ψ.app (op ⦋0⦌)).app (op n) ≫ X.map v.op ≫
      (toLevels C r).app (op (pairIndex ⦋0⦌ n))) ≫
        (evalModel C (Index.mk r (pairIndex ⦋0⦌ n))).inv ≫ Canon.mapSpace.precomp
          ((part (triangle r n)).ι ≫ corepMap (vertexIndex r u)) (model C)
  have h₁ : (T.map (collapse n).op).app (op n) ≫ (ψ.app (op n)).app (op n) =
      (ψ.app (op ⦋0⦌)).app (op n) ≫ X.map c.op := by
    refine (congrArg (fun t ↦ t.app (op n)) (ψ.naturality (collapse n).op)).trans
      (congrArg ((ψ.app (op ⦋0⦌)).app (op n) ≫ ·) (congrArg X.map (Quiver.Hom.unop_inj
        (entries_ext ?_ ?_))))
    · rfl
    · rfl
  have h₂ : X.map c.op ≫ X.map w.op = X.map v.op ≫ X.map u.op := by
    refine (X.map_comp _ _).symm.trans (Eq.trans (congrArg X.map
      (Quiver.Hom.unop_inj (entries_ext ?_ ?_))) (X.map_comp _ _))
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg ((ψ.app (op ⦋0⦌)).app (op n) ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg (X.map v.op ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι) (map_levelMap r u)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (levelMap C _ ≫ ·)
    (Canon.mapSpace.precomp_comp _ _ _).symm).trans (Category.assoc _ _ _))

/-- A diagonal of squares on the horizontal line has degenerate vertical sides. -/
theorem horizontalMap_diagonalSquares {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (horizontalMap T).app (op n) ≫ (diagonalSpaceMap ψ ≫ diagonalSquares C r ≫
        Functor.whiskerLeft lineFunctor.op ((ofSquares C).app (r : SegalGamma))).app (op n) ≫
          restrict C r f g h =
      intoLevels C r ψ n ⦋0⦌ ≫ levMap C r f (g ≫ collapse n) := by
  refine (congrArg (_ ≫ ·) (diagonalSquares_restrict C r ψ f g h)).trans ?_
  have key := intoLevels_map C r ψ (𝟙 n) (collapse n)
  rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at key
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)
  rw [Category.assoc, levMap_comp, Category.comp_id]

section Decalage

variable {C} (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)

/-- The cells of the cone of the pinned cells at the unit, in the replacement. -/
abbrev coneLevels (a q : SimplexCategory) :
    ((space (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)).obj (op a)).obj
        (op q) ⟶ level (decalage C) r a q :=
  intoLevels (decalage C) r (toCone (unitPoint C e r) ≫ coneCells e r) a q

/-- The vertical line of the cone in the vertical line of the replacement. -/
abbrev coneVertical :
    (space (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)).obj (op ⦋0⦌) ⟶
      vertical (decalage C) r :=
  intoVertical (decalage C) r (toCone (unitPoint C e r) ≫ coneCells e r)

/-- **The vertical line of the diagonal goes through the vertical line.** -/
theorem verticalMap_diagonalTotal :
    verticalMap (space (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)) ≫
        diagonalTotal C e r =
      coneVertical r e ≫ verticalTotal (decalage C) r :=
  verticalMap_diagonalSquares (decalage C) r (toCone (unitPoint C e r) ≫ coneCells e r)

/-- **The vertical sides are degenerate on the horizontal line of the diagonal.** -/
theorem horizontalMap_diagonalTotal {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (horizontalMap (space (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r))).app
        (op n) ≫ (diagonalTotal C e r).app (op n) ≫ restrict (decalage C) r f g h =
      coneLevels r e n ⦋0⦌ ≫ levMap (decalage C) r f (g ≫ collapse n) :=
  horizontalMap_diagonalSquares (decalage C) r (toCone (unitPoint C e r) ≫ coneCells e r) f g h

/-- An arrow of a functor bijective on objects at the preimage is the arrow. -/
theorem arrow_map_strictInverse {A : Type} [Category A] {Z : SimplicialObject SSet.{0}}
    {hZ : IsSegalSpace Z} (F : A ⥤ HoPoint hZ) [F.Full] [F.Faithful]
    (hF : Function.Bijective F.obj) {p q : HoPoint hZ} (c : p ⟶ q) :
    HoPoint.arrow (F.map ((strictInverse F hF).map c)) = HoPoint.arrow c := by
  refine (congrArg HoPoint.arrow (Functor.map_preimage F _)).trans ?_
  exact HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _

/-- **Horizontal arrows are edges.** -/
theorem arrow_horizontalArrowOf {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {L : SimplicialObject SSet.{0}} {hY₀ : IsSegalSpace (Y.obj (op ⦋0⦌))}
    {hY₁ : IsSegalSpace (Y.obj (op ⦋1⦌))} {hL : IsSegalSpace L} (φ : diagonalSpace Y ⟶ L)
    (p : HoPoint hY₁) {a b : HoPoint hY₀} (ha : (endFunctor hY₀ hY₁ 0).obj p = a)
    (hb : (endFunctor hY₀ hY₁ 1).obj p = b) :
    HoPoint.arrow (horizontalArrowOf (φ := φ) hL p ha hb) = HoArrow.ofEdge
      ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) (((horizontalMap Y).app (op ⦋1⦌)).app (op ⦋0⦌) p.point)) := by
  rw [horizontalArrowOf_eq]
  exact HoArrow.mk_point_eq_ofEdge _ _ _

end Decalage

end FusionFieldTheory.Codiagonal
