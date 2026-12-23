/-
Surfaces of closed lines, natural in the length, with given closed cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineJoins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativeCylinders
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativeLift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.TotalFibrant
import Canon.Lemmas.FusionFieldTheory.ClosedCells.StrictModels

/-!
# Natural surfaces

Let a map carry the lines with ends at units of one functor out of `Γ` to those of a model of the
levels.  As surfaces are fibrant and equivalent to these lines, the lines map to surfaces
naturally in the length, with units at one point.  A map of closed cells below the given one has
strict surfaces which on the closed cells with strict ends are exactly those of their lines.  So
faces of surfaces cut at several values agree as soon as the lines do, and the long face is the
surface of the closed cell.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.lineDiagram`: the lines with ends at units, in all lengths.
* `FusionFieldTheory.CosliceTwo.exists_naturalSurfaces`: **natural surfaces.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit)
open CobordismLow.Local (IsTarget)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The lengths of lines as indices. -/
abbrev lineLevelFunctor : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (zeroIndex 0)) ⋙ consFunctor 0

section Diagrams

variable {U X U' X' U'' X'' : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X} {u' : U' ⟶ X'}
  {u'' : U'' ⟶ X''}

/-- **The lines with ends at units, in all lengths.** -/
abbrev lineDiagram (u : U ⟶ X) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  lineLevelFunctor.op ⋙ relHom u

/-- The units of lines, in all lengths. -/
abbrev unitLineDiagram (U : NUpleSimplicialSpace.{0} 2) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  lineLevelFunctor.op ⋙ U.curry _⦋1⦌

/-- A natural map to lines, given in each length. -/
def toLineDiagram {R : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (t : ∀ a, R.obj (op a) ⟶ (relHom u).obj (op (lineLevel a)))
    (h : ∀ {a b : SimplexCategory} (c : a ⟶ b),
      R.map c.op ≫ t a = t b ≫ (relHom u).map (lineHom c).op) : R ⟶ lineDiagram u where
  app a := t a.unop
  naturality _ _ c := h c.unop

/-- Units are lines. -/
abbrev unitLines (u : U ⟶ X) : unitLineDiagram U ⟶ lineDiagram u :=
  Functor.whiskerLeft _ (relUnit u)

/-- The map of lines of a square. -/
abbrev lineDiagramMap (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    lineDiagram u ⟶ lineDiagram u' :=
  Functor.whiskerLeft _ (relHomMap a b h)

/-- The map of units of a map. -/
abbrev unitLineMap (a : U ⟶ U') : unitLineDiagram U ⟶ unitLineDiagram U' :=
  Functor.whiskerLeft _ ((curryMap a).app (op ⦋1⦌))

/-- Maps of lines keep units. -/
theorem unitLines_map (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    unitLines u ≫ lineDiagramMap a b h = unitLineMap a ≫ unitLines u' :=
  NatTrans.ext (funext fun _ ↦ relUnit_app_map a b h _)

/-- Units form a part of the lines when they form a part of the cells. -/
theorem mono_unitLines [IsSplitMono u] : Mono (unitLines u) := by
  have : ∀ K, Mono ((relUnit u).app K) := fun K ↦ by
    have : IsSplitMono (((curryMap u).app (op ⦋1⦌)).app K) :=
      IsSplitMono.mk' ⟨((curryMap (retraction u)).app (op ⦋1⦌)).app K, by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← curryMap_comp, IsSplitMono.id]
        rfl⟩
    exact mono_of_mono_fac (hoPullback.lift_fst
      (NatTrans.congr_app (ends_comp_tensorHom u).symm K))
  have : ∀ a, Mono ((unitLines u).app a) := fun a ↦ this _
  exact NatTrans.mono_of_mono_app _

variable {R V : SimplexCategoryᵒᵖ ⥤ SSet.{0}}

/-- The two ends of a value of length one. -/
abbrev valueEnds (R : SimplexCategoryᵒᵖ ⥤ SSet.{0}) : R.obj (op ⦋1⦌) ⟶ R.obj (op ⦋0⦌) ⊗
    R.obj (op ⦋0⦌) :=
  lift (R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- Natural maps of lines commute with the ends. -/
theorem lineEnds_app (Λ : lineDiagram u ⟶ R) :
    lineEnds u ≫ (Λ.app (op ⦋0⦌) ⊗ₘ Λ.app (op ⦋0⦌)) = Λ.app (op ⦋1⦌) ≫ valueEnds R :=
  lift_comp_tensorHom (Λ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Λ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

variable {e : V ⟶ R}

/-- Lines of lines read along a map of lines and one of units. -/
def relTwoRead (Λ : lineDiagram u ⟶ R) (ι : unitLineDiagram U ⟶ V) (h : unitLines u ≫ Λ = ι ≫ e) :
    relTwo u ⟶ hoPullback (valueEnds R) (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌)) :=
  hoPullback.map (Λ.app (op ⦋1⦌)) (ι.app (op ⦋0⦌) ⊗ₘ ι.app (op ⦋0⦌))
    (Λ.app (op ⦋0⦌) ⊗ₘ Λ.app (op ⦋0⦌)) (lineEnds_app Λ)
    (tensorHom_comp_congr (NatTrans.congr_app h (op ⦋0⦌)))

/-- Closed cells of dimension two are lines of lines. -/
theorem isIso_toRelTwo (u : U ⟶ X) : IsIso (toRelTwo u) := by
  have hs : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + (k + 1))} (u : U ⟶ X),
      IsIso (loopingSucc k u) := fun k _ _ _ u ↦ by
    unfold loopingSucc
    exact IsIso.id _
  have hz : ∀ {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + 0)} (u : U ⟶ X),
      IsIso (loopingZero u) := fun u ↦ by
    unfold loopingZero
    exact IsIso.id _
  have hl : ∀ {W V : NUpleSimplicialSpace.{0} 1} (v : W ⟶ V), IsIso (toLineEnds v) := fun v ↦ by
    unfold toLineEnds
    exact IsIso.id _
  have := hs 1 (n := 0) u
  have := hs 0 (n := 0) (relUnit u)
  have := hz (n := 0) (relUnit (relUnit u))
  have := hl (relUnit u)
  have : IsIso (loopingTwo u) := by
    unfold loopingTwo
    exact IsIso.comp_isIso
  unfold toRelTwo
  exact IsIso.comp_isIso

/-- A natural map to lines is a weak equivalence where the given maps are. -/
theorem isWeakEquivalence_toLineDiagram_app
    {t : ∀ a, R.obj (op a) ⟶ (relHom u).obj (op (lineLevel a))}
    (h : ∀ {a b : SimplexCategory} (c : a ⟶ b),
      R.map c.op ≫ t a = t b ≫ (relHom u).map (lineHom c).op)
    (ht : ∀ a, HigherCat.IsWeakEquivalence (t a)) (n : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toLineDiagram t h).app n) :=
  ht n.unop

/-- Maps of lines of equivalences are equivalences. -/
theorem isWeakEquivalence_lineDiagramMap_app (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u')
    (kU : ∀ K, SSet.KanComplex (U.obj K)) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kU' : ∀ K, SSet.KanComplex (U'.obj K)) (kX' : ∀ K, SSet.KanComplex (X'.obj K))
    (ha : ∀ K, HigherCat.IsWeakEquivalence (a.app K))
    (hb : ∀ K, HigherCat.IsWeakEquivalence (b.app K)) (n : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence ((lineDiagramMap a b h).app n) :=
  isWeakEquivalence_relHomMap_app a b h kU kX kU' kX' ha hb _

/-- Maps of units of equivalences are equivalences. -/
theorem isWeakEquivalence_unitLineMap_app (a : U ⟶ U')
    (ha : ∀ K, HigherCat.IsWeakEquivalence (a.app K)) (n : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence ((unitLineMap a).app n) :=
  ha _

/-- A diagram equivalent to contractible units is contractible. -/
theorem isLevelwiseWeakEquivalence_toUnit_of (ι : unitLineDiagram U ⟶ V)
    (hι : ∀ n, HigherCat.IsWeakEquivalence (ι.app n))
    (hU : ∀ a, HigherCat.IsWeakEquivalence (toUnit ((U.curry _⦋1⦌).obj (op (lineLevel a))))) :
    Canon.IsLevelwiseWeakEquivalence (toUnit V) := fun n ↦ by
  refine (Bridge.isWeakEquivalence_iff _).2 (IsWeakEquivalence.of_comp_left (hι n) ?_)
  rw [← NatTrans.comp_app, CartesianMonoidalCategory.toUnit_unique (ι ≫ toUnit V) (toUnit _)]
  exact hU n.unop

end Diagrams

/-- The units of lines of a family are weakly contractible. -/
theorem isWeakEquivalence_toUnit_unitLevel
    {T : SimplexCategoryᵒᵖ ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hT : ∀ n, IsTarget (T.obj n)) (a : SimplexCategory) :
    HigherCat.IsWeakEquivalence
      (toUnit ((((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel a)))) :=
  isWeakEquivalence_toUnit_totalEval_zero (hT (op ⦋1⦌)) a

section Point

variable {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{0}}

/-- A vertex of the first value as a constant family. -/
def pointFromZero (x : (X.obj (op ⦋0⦌)) _⦋0⦌) : 𝟙_ _ ⟶ X where
  app n := SSet.const x ≫ X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
  naturality n n' u := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, show (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ u =
      (SimplexCategory.const n'.unop ⦋0⦌ 0).op from
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _))

/-- At length zero it is the vertex. -/
theorem pointFromZero_app (x : (X.obj (op ⦋0⦌)) _⦋0⦌) :
    (pointFromZero x).app (op ⦋0⦌) = SSet.const x := by
  change SSet.const x ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = _
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    X.map_id, Category.comp_id]

/-- Constant families move along maps. -/
theorem pointFromZero_comp (x : (X.obj (op ⦋0⦌)) _⦋0⦌) (f : X ⟶ Y) :
    pointFromZero x ≫ f = pointFromZero ((f.app (op ⦋0⦌)).app (op ⦋0⦌) x) := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (f.naturality _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _))))

end Point

/-- A point of the units of lines of length zero, in all lengths. -/
def unitPoint {U : NUpleSimplicialSpace.{0} 2}
    (w : ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌) : 𝟙_ _ ⟶ unitLineDiagram U :=
  pointFromZero (X := unitLineDiagram U) w

/-- A point on a unit, read along a map of lines and one of units. -/
theorem constant_read {U X : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X}
    {S R V A : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    {t : ∀ a, S.obj (op a) ⟶ (relHom u).obj (op (lineLevel a))}
    (h : ∀ {a b : SimplexCategory} (c : a ⟶ b),
      S.map c.op ≫ t a = t b ≫ (relHom u).map (lineHom c).op)
    (Λ : lineDiagram u ⟶ R) (ι : unitLineDiagram U ⟶ V) (e : V ⟶ R)
    (hΛ : unitLines u ≫ Λ = ι ≫ e) (p : (S.obj (op ⦋0⦌)) _⦋0⦌)
    (w : ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
    (hpw : (t ⦋0⦌).app (op ⦋0⦌) p = ((relUnit u).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
    (z : A ⟶ 𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})) :
    (z ≫ pointFromZero p) ≫ toLineDiagram t h ≫ Λ =
      (z ≫ unitPoint w ≫ ι) ≫ e := by
  have e₁ : pointFromZero p ≫ toLineDiagram t h = unitPoint w ≫ unitLines u :=
    (pointFromZero_comp p _).trans ((congrArg (pointFromZero (X := lineDiagram u)) hpw).trans
      (pointFromZero_comp (X := unitLineDiagram U) w (unitLines u)).symm)
  simp only [Category.assoc, ← hΛ]
  exact congrArg (z ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Λ) e₁).trans
    (Category.assoc _ _ _)))

/-- The units of lines of a functor out of `Γ`. -/
abbrev gammaUnit (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)) :
    A.obj ((0 : ℕ) : SegalGamma) ⟶ A.obj ((1 : ℕ) : SegalGamma) :=
  A.map (SegalGamma.unitHom (1 : ℕ))

/-- The unit of a functor out of `Γ` splits. -/
theorem isSplitMono_gammaUnit (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)) :
    IsSplitMono (gammaUnit A) :=
  IsSplitMono.mk' ⟨A.map (SegalGamma.zeroHom (1 : ℕ)), by
    rw [← Functor.map_comp, SegalGamma.unitHom_comp_zeroHom, CategoryTheory.Functor.map_id]⟩

/-- Readings of lines of lines along equivalences are equivalences. -/
theorem isWeakEquivalence_relTwoRead {U X : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X}
    {R V : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {e : V ⟶ R} (Λ : lineDiagram u ⟶ R)
    (ι : unitLineDiagram U ⟶ V) (h : unitLines u ≫ Λ = ι ≫ e)
    (kU : ∀ K, SSet.KanComplex (U.obj K)) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kR : ∀ a, SSet.KanComplex (R.obj a)) (kV : ∀ a, SSet.KanComplex (V.obj a))
    (hΛ : ∀ a, HigherCat.IsWeakEquivalence (Λ.app a))
    (hι : ∀ a, HigherCat.IsWeakEquivalence (ι.app a)) :
    HigherCat.IsWeakEquivalence (relTwoRead Λ ι h) := by
  have := kR (op ⦋1⦌)
  have := kR (op ⦋0⦌)
  have := kV (op ⦋0⦌)
  have : SSet.KanComplex ((lineDiagram u).obj (op ⦋1⦌)) := kanComplex_relHom_obj u kU kX _
  have : SSet.KanComplex ((lineDiagram u).obj (op ⦋0⦌)) := kanComplex_relHom_obj u kU kX _
  have : SSet.KanComplex ((unitLineDiagram U).obj (op ⦋0⦌)) := kU _
  have := kanComplex_tensor (R.obj (op ⦋0⦌)) (R.obj (op ⦋0⦌))
  have := kanComplex_tensor (V.obj (op ⦋0⦌)) (V.obj (op ⦋0⦌))
  have := kanComplex_tensor ((lineDiagram u).obj (op ⦋0⦌)) ((lineDiagram u).obj (op ⦋0⦌))
  have := kanComplex_tensor ((unitLineDiagram U).obj (op ⦋0⦌)) ((unitLineDiagram U).obj (op ⦋0⦌))
  have hp : ∀ {A B : SSet.{0}} {f : A ⟶ B}, HigherCat.IsWeakEquivalence f →
      HigherCat.IsWeakEquivalence (f ⊗ₘ f) := fun h ↦ (Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.tensorHom ((Bridge.isWeakEquivalence_iff _).2 h)
      ((Bridge.isWeakEquivalence_iff _).2 h))
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hΛ _) (hp (hι _)) (hp (hΛ _)) _ _

/-- Closed cells read along a map of functors are lines of lines read along it. -/
theorem closedCellsMap_relTwoRead {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (φ : A ⟶ B) {R V : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {e : V ⟶ R}
    (r : lineDiagram (gammaUnit B) ⟶ R) (r' : unitLineDiagram (B.obj (0 : ℕ)) ⟶ V)
    (hr : unitLines (gammaUnit B) ≫ r = r' ≫ e)
    (h : unitLines (gammaUnit A) ≫ lineDiagramMap (u := gammaUnit A) (u' := gammaUnit B)
        (φ.app ((0 : ℕ) : SegalGamma)) (φ.app ((1 : ℕ) : SegalGamma)) (φ.naturality _) ≫ r =
      (unitLineMap (φ.app ((0 : ℕ) : SegalGamma)) ≫ r') ≫ e) :
    (closedCellsMap 2 (n := 0) φ).app (op (zeroIndex 0)) ≫ toRelTwo (gammaUnit B) ≫
        relTwoRead r r' hr = toRelTwo (gammaUnit A) ≫ relTwoRead _ _ h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (closedCellsMap_app_toRelTwo φ
    (lineEnds_app (lineDiagramMap (u := gammaUnit A) (u' := gammaUnit B) _ _ (φ.naturality _)))
    (tensorHom_comp_congr (relUnit_app_map _ _ (φ.naturality _) _)))).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((hoPullback.map_comp _ _ _ _ _ _ _ _ _
      _).trans (hoPullback.map_congr _ _ rfl (tensorHom_comp_tensorHom _ _ _ _)
        (tensorHom_comp_tensorHom _ _ _ _))))))

/-- Closed cells with one image are read alike. -/
theorem mk_read_of_mk_eq {P L B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (ε : L ⟶ B)
    (α : P ⟶ B)
    {m : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) L).obj (op (zeroIndex 0))}
    (hm : HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0) ε).app (op (zeroIndex 0))) =
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) α).app (op (zeroIndex 0))))
    {R V : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {e : V ⟶ R}
    [SSet.KanComplex (hoPullback (valueEnds R) (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌)))]
    (r : lineDiagram (gammaUnit B) ⟶ R) (r' : unitLineDiagram (B.obj (0 : ℕ)) ⟶ V)
    (hr : unitLines (gammaUnit B) ≫ r = r' ≫ e)
    (hL : unitLines (gammaUnit L) ≫ lineDiagramMap (u := gammaUnit L) (u' := gammaUnit B)
        (ε.app ((0 : ℕ) : SegalGamma)) (ε.app ((1 : ℕ) : SegalGamma)) (ε.naturality _) ≫ r =
      (unitLineMap (ε.app ((0 : ℕ) : SegalGamma)) ≫ r') ≫ e)
    (hP : unitLines (gammaUnit P) ≫ lineDiagramMap (u := gammaUnit P) (u' := gammaUnit B)
        (α.app ((0 : ℕ) : SegalGamma)) (α.app ((1 : ℕ) : SegalGamma)) (α.naturality _) ≫ r =
      (unitLineMap (α.app ((0 : ℕ) : SegalGamma)) ≫ r') ≫ e) :
    HomotopyClass.mk ((m ≫ toRelTwo (gammaUnit L)) ≫ relTwoRead _ _ hL) =
      HomotopyClass.mk (toRelTwo (gammaUnit P) ≫ relTwoRead _ _ hP) := by
  have h := HomotopyClass.mk_comp_congr_left hm (toRelTwo (gammaUnit B) ≫ relTwoRead r r' hr)
  refine Eq.trans (congrArg HomotopyClass.mk ?_) (h.trans (congrArg HomotopyClass.mk
    (closedCellsMap_relTwoRead α r r' hr hP)))
  exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·)
    (closedCellsMap_relTwoRead ε r r' hr hL).symm).trans (Category.assoc _ _ _).symm)

section Values

variable {U X : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X} {S R V V' : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
  {e : V ⟶ R} {e' : V' ⟶ S}

/-- Values with ends at given units, read along a map. -/
def valueRead (Λ : S ⟶ R) (ι : V' ⟶ V) (h : e' ≫ Λ = ι ≫ e) :
    hoPullback (valueEnds S) (e'.app (op ⦋0⦌) ⊗ₘ e'.app (op ⦋0⦌)) ⟶
      hoPullback (valueEnds R) (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌)) :=
  hoPullback.map (Λ.app (op ⦋1⦌)) (ι.app (op ⦋0⦌) ⊗ₘ ι.app (op ⦋0⦌))
    (Λ.app (op ⦋0⦌) ⊗ₘ Λ.app (op ⦋0⦌))
    (lift_comp_tensorHom (Λ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Λ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (tensorHom_comp_congr (NatTrans.congr_app h (op ⦋0⦌)))

/-- Readings of lines of lines compose with readings of values. -/
theorem relTwoRead_valueRead (g : lineDiagram u ⟶ S) (a : unitLineDiagram U ⟶ V')
    (hg : unitLines u ≫ g = a ≫ e') (Λ : S ⟶ R) (ι : V' ⟶ V) (h : e' ≫ Λ = ι ≫ e)
    (h' : unitLines u ≫ g ≫ Λ = (a ≫ ι) ≫ e) :
    relTwoRead g a hg ≫ valueRead Λ ι h = relTwoRead (g ≫ Λ) (a ≫ ι) h' :=
  (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (hoPullback.map_congr _ _ rfl
    (tensorHom_comp_tensorHom _ _ _ _) (tensorHom_comp_tensorHom _ _ _ _))

/-- A homotopy of readings on the cylinder of the lines of lines. -/
def relTwoHomotopy (H : lineDiagram u ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
    (K : unitLineDiagram U ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ V)
    (h : Functor.whiskerRight (unitLines u) _ ≫ H = K ≫ e) :
    relTwo u ⊗ Δ[1] ⟶ hoPullback (valueEnds R) (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌)) :=
  hoPullbackCylinder _ _ Δ[1] ≫ hoPullback.map (H.app (op ⦋1⦌))
    (lift (fst _ _ ▷ Δ[1] ≫ K.app (op ⦋0⦌)) (snd _ _ ▷ Δ[1] ≫ K.app (op ⦋0⦌)))
    (lift (fst _ _ ▷ Δ[1] ≫ H.app (op ⦋0⦌)) (snd _ _ ▷ Δ[1] ≫ H.app (op ⦋0⦌)))
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          ← MonoidalCategory.comp_whiskerRight, CartesianMonoidalCategory.lift_fst,
          Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact H.naturality _
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          ← MonoidalCategory.comp_whiskerRight, CartesianMonoidalCategory.lift_snd,
          Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact H.naturality _)
    (by
      have hh : (unitLines u).app (op ⦋0⦌) ▷ Δ[1] ≫ H.app (op ⦋0⦌) =
          K.app (op ⦋0⦌) ≫ e.app (op ⦋0⦌) := NatTrans.congr_app h (op ⦋0⦌)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          ← MonoidalCategory.comp_whiskerRight, CartesianMonoidalCategory.tensorHom_fst,
          MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
          CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc,
          Category.assoc]
        exact congrArg (_ ≫ ·) hh
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          ← MonoidalCategory.comp_whiskerRight, CartesianMonoidalCategory.tensorHom_snd,
          MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
          CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc,
          Category.assoc]
        exact congrArg (_ ≫ ·) hh)

/-- At an end it is the reading of that end. -/
theorem lift_relTwoHomotopy (H : lineDiagram u ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
    (K : unitLineDiagram U ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ V)
    (h : Functor.whiskerRight (unitLines u) _ ≫ H = K ≫ e) (v : Fin 2)
    (Λ : lineDiagram u ⟶ R) (ι : unitLineDiagram U ⟶ V) (hΛ : unitLines u ≫ Λ = ι ≫ e)
    (hH : ∀ d, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ H.app d = Λ.app d)
    (hK : ∀ d, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ K.app d = ι.app d) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ relTwoHomotopy H K h =
      relTwoRead Λ ι hΛ := by
  let k : ∀ S : SSet.{0}, S ⟶ S ⊗ Δ[1] := fun S ↦
    lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
  have hk : ∀ {S T : SSet.{0}} (φ : S ⟶ T), k S ≫ φ ▷ Δ[1] = φ ≫ k T := fun φ ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simp [k]) (by simp [k, SSet.comp_const])
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (incl_cylinder (f := lineEnds u) k hk fun S ↦ ?_))).trans
      ((hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (hoPullback.map_congr _ _ (hH _) ?_ ?_))
  · ext : 2 <;> simp [k, SSet.comp_const]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, reassoc_of% (hk (S := _) (T := _))] <;>
      exact congrArg (_ ≫ ·) (hK _)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, reassoc_of% (hk (S := _) (T := _))] <;>
      exact congrArg (_ ≫ ·) (hH _)

/-- A vertex at both ends. -/
theorem comp_pointPair {W : SSet.{0}} (p : (S.obj (op ⦋0⦌)) _⦋0⦌)
    (k : W ⟶ (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
      (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌)) :
    k ≫ ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)) =
      SSet.const (p, p) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, pointFromZero_app,
      ← Category.assoc, SSet.comp_const]
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    rfl
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, pointFromZero_app,
      ← Category.assoc, SSet.comp_const]
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    rfl

/-- A strict value over a unit, read along a map of lines, is the strict line read along it. -/
theorem lift_valueRead {W : SSet.{0}} {p : (S.obj (op ⦋0⦌)) _⦋0⦌}
    {w : ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    {t : ∀ a, S.obj (op a) ⟶ (relHom u).obj (op (lineLevel a))}
    (h : ∀ {a b : SimplexCategory} (c : a ⟶ b),
      S.map c.op ≫ t a = t b ≫ (relHom u).map (lineHom c).op)
    (Λ : lineDiagram u ⟶ R) (ι : unitLineDiagram U ⟶ V) (hΛ : unitLines u ≫ Λ = ι ≫ e)
    (hp : pointFromZero p ≫ toLineDiagram t h ≫ Λ = (unitPoint w ≫ ι) ≫ e)
    {j : W ⟶ S.obj (op ⦋1⦌)} (k : W ⟶ (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
      (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌))
    (hj : j ≫ valueEnds S = k ≫
      ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
    (hx : (j ≫ t ⦋1⦌) ≫ lineEnds u = SSet.const (w, w) ≫
      ((relUnit u).app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit u).app (op (lineLevel ⦋0⦌)))) :
    hoPullback.lift hx ≫ relTwoRead Λ ι hΛ =
      hoPullback.lift hj ≫ valueRead (toLineDiagram t h ≫ Λ) (unitPoint w ≫ ι) hp := by
  refine (hoPullback.lift_map _ _ _ _ _ _).trans (Eq.trans (hoPullback.lift_congr _ ?_ ?_)
    (hoPullback.lift_map _ _ _ _ _ _).symm)
  · exact (Category.assoc _ _ _).trans rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, NatTrans.comp_app, unitPoint, pointFromZero_app,
        SSet.comp_const, SSet.const_comp] <;>
      exact SSet.const_comp _ _

/-- **Strict values moved by a lift**: values over a unit moved to readings of lines of lines
under a map of lines sending units to a point are read as those, up to the homotopies of the
lift. -/
theorem mk_moved_read {U' X' : NUpleSimplicialSpace.{0} 2} {u' : U' ⟶ X'}
    (Λ : lineDiagram u' ⟶ R) (ι : unitLineDiagram U' ⟶ V) (hΛ : unitLines u' ≫ Λ = ι ≫ e)
    (Λ' : lineDiagram u ⟶ R) (ι' : unitLineDiagram U ⟶ V) (hΛ' : unitLines u ≫ Λ' = ι' ≫ e)
    {p : (S.obj (op ⦋0⦌)) _⦋0⦌} {w : ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (g : lineDiagram u' ⟶ S) (hg : unitLines u' ≫ g = toUnit _ ≫ pointFromZero p)
    {t : ∀ a, S.obj (op a) ⟶ (relHom u).obj (op (lineLevel a))}
    (h : ∀ {a b : SimplexCategory} (c : a ⟶ b),
      S.map c.op ≫ t a = t b ≫ (relHom u).map (lineHom c).op)
    (hp : pointFromZero p ≫ toLineDiagram t h ≫ Λ' = (unitPoint w ≫ ι') ≫ e)
    (H : lineDiagram u' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
    (K : unitLineDiagram U' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ V)
    (hHK : Functor.whiskerRight (unitLines u') _ ≫ H = K ≫ e)
    (hH₀ : ∀ d, SSet.ι₀ ≫ H.app d = g.app d ≫ (toLineDiagram t h ≫ Λ').app d)
    (hH₁ : ∀ d, SSet.ι₁ ≫ H.app d = Λ.app d)
    (hK₀ : ∀ d, SSet.ι₀ ≫ K.app d = (toUnit _ ≫ unitPoint w ≫ ι').app d)
    (hK₁ : ∀ d, SSet.ι₁ ≫ K.app d = ι.app d) {W : SSet.{0}} (c : W ⟶ relTwo u')
    {j : W ⟶ S.obj (op ⦋1⦌)} {k : W ⟶ (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
      (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌)}
    (hj : j ≫ valueEnds S = k ≫
      ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
    (hx : (j ≫ t ⦋1⦌) ≫ lineEnds u = SSet.const (w, w) ≫
      ((relUnit u).app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit u).app (op (lineLevel ⦋0⦌))))
    (D : W ⊗ Δ[1] ⟶ hoPullback (valueEnds S)
      ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
    (hD₀ : SSet.ι₀ ≫ D = c ≫ relTwoRead g (toUnit _) hg) (hD₁ : SSet.ι₁ ≫ D = hoPullback.lift hj)
    [SSet.KanComplex (hoPullback (valueEnds R) (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌)))] :
    HomotopyClass.mk (hoPullback.lift hx ≫ relTwoRead Λ' ι' hΛ') =
      HomotopyClass.mk (c ≫ relTwoRead Λ ι hΛ) := by
  let v := valueRead (toLineDiagram t h ≫ Λ') (unitPoint w ≫ ι') hp
  have e₁ : HomotopyClass.mk (c ≫ relTwoRead g (toUnit _) hg ≫ v) =
      HomotopyClass.mk (hoPullback.lift hj ≫ v) :=
    HomotopyClass.mk_eq_of_homotopy
      { h := D ≫ v
        h₀ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hD₀).trans (Category.assoc _ _ _))
        h₁ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hD₁)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  have hgp : unitLines u' ≫ g ≫ toLineDiagram t h ≫ Λ' =
      (toUnit _ ≫ unitPoint w ≫ ι') ≫ e :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ((Category.assoc _ _ _).trans
      ((congrArg (toUnit _ ≫ ·) hp).trans (Category.assoc _ _ _).symm)))
  refine (congrArg HomotopyClass.mk (lift_valueRead h Λ' ι' hΛ' hp k hj hx)).trans (e₁.symm.trans
    ((congrArg (fun f ↦ HomotopyClass.mk (c ≫ f)) (relTwoRead_valueRead g _ hg _ _ hp
      hgp)).trans (HomotopyClass.mk_comp_congr_right c ?_)))
  refine HomotopyClass.mk_eq_of_homotopy
    { h := relTwoHomotopy H K hHK, h₀ := ?_, h₁ := ?_, rel := ?_ }
  · exact lift_relTwoHomotopy H K hHK 0 _ _ hgp hH₀ hK₀
  · exact lift_relTwoHomotopy H K hHK 1 _ _ hΛ hH₁ hK₁
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **Strict values of natural values of lines**: the readings of lines of lines along a natural
map sending units to a point move, relative to the strict lines of lines, to strict values. -/
theorem exists_strictValues [SSet.KanComplex (S.obj (op ⦋1⦌))]
    [SSet.KanComplex (S.obj (op ⦋0⦌))] [Fibration (valueEnds S)] {p : (S.obj (op ⦋0⦌)) _⦋0⦌}
    (g : lineDiagram u ⟶ S) (hg : unitLines u ≫ g = toUnit _ ≫ pointFromZero p) {C : SSet.{0}}
    (c₀ : C ⟶ relTwo u) :
    ∃ (j : C ⟶ S.obj (op ⦋1⦌))
      (k : C ⟶ (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
        (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌))
      (hk : j ≫ valueEnds S =
        k ≫ ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
      (D : C ⊗ Δ[1] ⟶ hoPullback (valueEnds S)
        ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌))),
      SSet.ι₀ ≫ D = c₀ ≫ relTwoRead g (toUnit _) hg ∧ SSet.ι₁ ≫ D = hoPullback.lift hk ∧
        ∀ {W : SSet.{0}} (c : W ⟶ C) (x : W ⟶ (relHom u).obj (op (lineLevel ⦋1⦌)))
          (a : W ⟶ (U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
            (U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
          (ha : x ≫ lineEnds u = a ≫ ((relUnit u).app (op (lineLevel ⦋0⦌)) ⊗ₘ
            (relUnit u).app (op (lineLevel ⦋0⦌)))),
          c ≫ c₀ = hoPullback.lift ha → c ≫ j = x ≫ g.app (op ⦋1⦌) ∧
            c ▷ Δ[1] ≫ D = fst _ _ ≫ c ≫ c₀ ≫ relTwoRead g (toUnit _) hg := by
  have := kanComplex_tensor (S.obj (op ⦋0⦌)) (S.obj (op ⦋0⦌))
  have : SSet.KanComplex ((𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
      (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌)) :=
    have h1 : SSet.KanComplex ((𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌)) :=
      Canon.IsInjectivelyFibrant.kanComplex_obj (fun _ B _ _ _ _ ↦
        ⟨toUnit B, CartesianMonoidalCategory.toUnit_unique _ _⟩) _
    kanComplex_tensor _ _
  let pt := (pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)
  obtain ⟨r, D, hr, hD₀, hD₁, hD⟩ := exists_strictRetraction (f := valueEnds S) pt
  let r₀ := c₀ ≫ relTwoRead g (toUnit _) hg
  let t := r₀ ≫ r
  have hjp : (t ≫ Limits.pullback.fst (valueEnds S) pt) ≫ valueEnds S =
      (t ≫ Limits.pullback.snd _ _) ≫ pt := by
    simp only [Category.assoc, Limits.pullback.condition]
  refine ⟨_, _, hjp, r₀ ▷ Δ[1] ≫ D, ?_, ?_, fun c x a ha hc ↦ ?_⟩
  · rw [SSet.ι₀_comp_assoc, hD₀, Category.comp_id]
  · rw [show hoPullback.lift hjp =
        t ≫ hoPullback.lift (Limits.pullback.condition (f := valueEnds S) (g := pt)) from
      (hoPullback.comp_lift _ _).symm, SSet.ι₁_comp_assoc, hD₁]
    simp only [t, Category.assoc]
  have h₀ : (x ≫ g.app (op ⦋1⦌)) ≫ valueEnds S =
      (a ≫ ((toUnit (unitLineDiagram U)).app (op ⦋0⦌) ⊗ₘ (toUnit (unitLineDiagram U)).app
        (op ⦋0⦌))) ≫ pt :=
    (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (lineEnds_app g).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans
        ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (tensorHom_comp_congr
          (NatTrans.congr_app hg (op ⦋0⦌)))).trans (Category.assoc _ _ _).symm)))))
  let t₀ := Limits.pullback.lift _ _ h₀
  have hct : c ≫ r₀ =
      t₀ ≫ hoPullback.lift (Limits.pullback.condition (f := valueEnds S) (g := pt)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans ?_)
    refine (hoPullback.lift_map _ _ _ _ _ _).trans ?_
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (Limits.pullback.lift_fst _ _ _).symm
      (Limits.pullback.lift_snd _ _ _).symm
  constructor
  · calc c ≫ t ≫ Limits.pullback.fst (valueEnds S) pt =
          ((c ≫ r₀) ≫ r) ≫ Limits.pullback.fst (valueEnds S) pt := by
          simp only [t, Category.assoc]
      _ = x ≫ g.app (op ⦋1⦌) := by
          rw [hct, Category.assoc t₀, hr, Category.comp_id, Limits.pullback.lift_fst]
  · change c ▷ Δ[1] ≫ r₀ ▷ Δ[1] ≫ D = fst _ _ ≫ c ≫ r₀
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hct, MonoidalCategory.comp_whiskerRight_assoc,
      hD, CartesianMonoidalCategory.whiskerRight_fst_assoc]

end Values

/-- Lines read along a weak equivalence as homotopic to given ones are homotopic to them. -/
theorem mk_lines_eq_of_homotopy {U X U' X' U'' X'' : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X}
    {u' : U' ⟶ X'} {u'' : U'' ⟶ X''} {S R : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (g : lineDiagram u ⟶ S) {t : ∀ a, S.obj (op a) ⟶ (relHom u').obj (op (lineLevel a))}
    (h : ∀ {a b : SimplexCategory} (c : a ⟶ b),
      S.map c.op ≫ t a = t b ≫ (relHom u').map (lineHom c).op)
    (εU : U' ⟶ U'') (εX : X' ⟶ X'') (hε : u' ≫ εX = εU ≫ u'')
    (αU : U ⟶ U'') (αX : X ⟶ X'') (hα : u ≫ αX = αU ≫ u'') (r : lineDiagram u'' ⟶ R)
    (hr : ∀ d, HigherCat.IsWeakEquivalence (r.app d))
    (H : lineDiagram u ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
    (h₀ : ∀ d, SSet.ι₀ ≫ H.app d =
      g.app d ≫ (toLineDiagram t h ≫ lineDiagramMap εU εX hε ≫ r).app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ H.app d = (lineDiagramMap αU αX hα ≫ r).app d)
    (a : SimplexCategory) [SSet.KanComplex ((lineDiagram u'').obj (op a))]
    [SSet.KanComplex (R.obj (op a))] {W : SSet.{0}}
    (x : W ⟶ (relHom u).obj (op (lineLevel a))) :
    HomotopyClass.mk (((x ≫ g.app (op a)) ≫ t a) ≫
        (relHomMap εU εX hε).app (op (lineLevel a))) =
      HomotopyClass.mk (x ≫ (relHomMap αU αX hα).app (op (lineLevel a))) := by
  let e := (lineDiagramMap εU εX hε).app (op a)
  let f := (lineDiagramMap αU αX hα).app (op a)
  have h' : HomotopyClass.mk ((g.app (op a) ≫ (toLineDiagram t h).app (op a) ≫ e) ≫
      r.app (op a)) = HomotopyClass.mk (f ≫ r.app (op a)) := by
    refine HomotopyClass.mk_eq_of_homotopy
      { h := H.app (op a), h₀ := ?_, h₁ := h₁ _, rel := ?_ }
    · exact (h₀ _).trans ((Category.assoc _ _ _).trans
        (congrArg (g.app _ ≫ ·) (Category.assoc _ _ _))).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  have h'' := HomotopyClass.mk_comp_congr_right x (eq_of_comp_isWeakEquivalence (hr _) h')
  refine Eq.trans (congrArg HomotopyClass.mk ?_) h''
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- **The lines of surfaces, in all lengths.** -/
def surfaceLines : surfaces Z 1 (totalUnitPoint z₀) ⟶ lineDiagram (familyObjUnit (levels Z)) :=
  toLineDiagram (lineOfSurface z₀) fun c ↦ lineOfPair_map (constantSimplex_unit z₀) c

-- the homotopy fibre products of the levels are large terms to compare
set_option maxHeartbeats 400000 in
/-- **Natural surfaces.**  Surfaces of the lines of `P`, natural in the length, constant at units
and above the lines of `α` up to homotopy, with strict surfaces of closed cells below the given
ones which on strict closed cells are those of their lines, and which are moved from their
readings relative to the strict closed cells. -/
theorem exists_naturalSurfaces (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    {P A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (ε : familyObj (levels Z) ⟶ A) (hε : ∀ m K, HigherCat.IsWeakEquivalence ((ε.app m).app K))
    (α : P ⟶ A)
    (m : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) (familyObj (levels Z))).obj (op (zeroIndex 0)))
    (hm : HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0) ε).app (op (zeroIndex 0))) =
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) α).app (op (zeroIndex 0)))) :
    ∃ (p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌)
      (w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
      (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
        ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
      (g : lineDiagram (gammaUnit P) ⟶ surfaces Z 1 (totalUnitPoint z₀))
      (j : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
        (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌))
      (hj : j ≫ surfaceVertices z₀ = SSet.const (p, p)),
      unitLines (gammaUnit P) ≫ g = toUnit _ ≫ pointFromZero p ∧
      (∀ {W : SSet.{0}} (a : SimplexCategory)
          (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel a))),
        HomotopyClass.mk (((x ≫ g.app (op a)) ≫ lineOfSurface z₀ a) ≫
            (relHomMap (u := familyObjUnit (levels Z)) (u' := gammaUnit A)
              (ε.app ((0 : ℕ) : SegalGamma)) (ε.app ((1 : ℕ) : SegalGamma))
              (ε.naturality _)).app (op (lineLevel a))) =
          HomotopyClass.mk (x ≫ (relHomMap (u := gammaUnit P) (u' := gammaUnit A)
            (α.app ((0 : ℕ) : SegalGamma)) (α.app ((1 : ℕ) : SegalGamma))
            (α.naturality _)).app (op (lineLevel a)))) ∧
      (∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (totalUnitPoint z₀)).map i.op = SSet.const p) ∧
      HomotopyClass.mk (strictRelTwo z₀ hpw hj) =
        HomotopyClass.mk (m ≫ closedRelTwo (levels Z)) ∧
      (∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
        (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
        (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
          ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
        (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
          (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
        c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha → c ≫ j = x ≫ g.app (op ⦋1⦌)) ∧
      SameClass (g ≫ surfaceLines z₀ ≫ lineDiagramMap (u := familyObjUnit (levels Z))
          (u' := gammaUnit A) (ε.app ((0 : ℕ) : SegalGamma)) (ε.app ((1 : ℕ) : SegalGamma))
          (ε.naturality _) ≫ Canon.InjectiveReplacement.unit _)
        (lineDiagramMap (u := gammaUnit P) (u' := gammaUnit A) (α.app ((0 : ℕ) : SegalGamma))
          (α.app ((1 : ℕ) : SegalGamma)) (α.naturality _) ≫ Canon.InjectiveReplacement.unit _) ∧
      ∃ (hgU : unitLines (gammaUnit P) ≫ g = toUnit _ ≫ pointFromZero p)
        (k : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
          (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
            (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌))
        (hk : j ≫ valueEnds (surfaces Z 1 (totalUnitPoint z₀)) =
          k ≫ ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
        (D : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶
          hoPullback (valueEnds (surfaces Z 1 (totalUnitPoint z₀)))
            ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌))),
        SSet.ι₀ ≫ D = toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU ∧
          SSet.ι₁ ≫ D = hoPullback.lift hk ∧
          ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
            (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
            (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
              ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
            (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
              (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
            c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
              c ▷ Δ[1] ≫ D =
                fst _ _ ≫ c ≫ toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU := by
  have hT : ∀ n, IsTarget ((levels Z).obj n) := fun n ↦ isTarget_levels hZ hZ' n
  have kL : ∀ (m : SegalGamma) K, SSet.KanComplex (((familyObj (levels Z)).obj m).obj K) :=
    fun m K ↦ Codiagonal.kanComplex_obj (hT _) _
  obtain ⟨p, w, hpw, -, -⟩ := exists_strictSurface z₀ hZ hZ'
  let S := surfaces Z 1 (totalUnitPoint z₀)
  have hS : Canon.IsInjectivelyFibrant S := isInjectivelyFibrant_surfaces hT _
  let uA := gammaUnit A
  have kRA : ∀ a, SSet.KanComplex ((lineDiagram uA).obj a) := fun a ↦
    kanComplex_relHom_obj uA (kA _) (kA _) _
  have kVA : ∀ a, SSet.KanComplex ((unitLineDiagram (A.obj ((0 : ℕ) : SegalGamma))).obj a) :=
    fun a ↦ kA _ _
  let R := Canon.InjectiveReplacement.obj (lineDiagram uA)
  let V := Canon.InjectiveReplacement.obj (unitLineDiagram (A.obj ((0 : ℕ) : SegalGamma)))
  let rR : lineDiagram uA ⟶ R := Canon.InjectiveReplacement.unit _
  let rV : unitLineDiagram (A.obj ((0 : ℕ) : SegalGamma)) ⟶ V := Canon.InjectiveReplacement.unit _
  have hR : Canon.IsInjectivelyFibrant R := Canon.InjectiveReplacement.isInjectivelyFibrant kRA
  have hV : Canon.IsInjectivelyFibrant V := Canon.InjectiveReplacement.isInjectivelyFibrant kVA
  have wR : ∀ a, HigherCat.IsWeakEquivalence (rR.app a) := fun a ↦
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ a)
  have wV : ∀ a, HigherCat.IsWeakEquivalence (rV.app a) := fun a ↦
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ a)
  obtain ⟨e, he⟩ := hR rV inferInstance
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) (unitLines uA ≫ rR)
  -- the readings of the levels and of the functor
  let uL := familyObjUnit (levels Z)
  let ΛL : lineDiagram uL ⟶ R := lineDiagramMap (u := uL) (u' := uA) (ε.app ((0 : ℕ) : SegalGamma))
    (ε.app ((1 : ℕ) : SegalGamma)) (ε.naturality _) ≫ rR
  let ιL : unitLineDiagram ((familyObj (levels Z)).obj ((0 : ℕ) : SegalGamma)) ⟶ V :=
    unitLineMap (ε.app ((0 : ℕ) : SegalGamma)) ≫ rV
  have hL : unitLines uL ≫ ΛL = ιL ≫ e := by
    simp only [ΛL, ιL, Category.assoc, he]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rR)
      (unitLines_map _ _ _)).trans (Category.assoc _ _ _))
  let uP := gammaUnit P
  let ΛP : lineDiagram uP ⟶ R := lineDiagramMap (u := uP) (u' := uA) (α.app ((0 : ℕ) : SegalGamma))
    (α.app ((1 : ℕ) : SegalGamma)) (α.naturality _) ≫ rR
  let ιP : unitLineDiagram (P.obj ((0 : ℕ) : SegalGamma)) ⟶ V :=
    unitLineMap (α.app ((0 : ℕ) : SegalGamma)) ≫ rV
  have hP : unitLines uP ≫ ΛP = ιP ≫ e := by
    simp only [ΛP, ιP, Category.assoc, he]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rR)
      (unitLines_map _ _ _)).trans (Category.assoc _ _ _))
  have wΛ : ∀ a, HigherCat.IsWeakEquivalence (ΛL.app a) := fun a ↦
    (isWeakEquivalence_lineDiagramMap_app _ _ _ (kL _) (kL _) (kA _) (kA _) (hε _) (hε _) a).comp
      (wR a)
  have wι : ∀ a, HigherCat.IsWeakEquivalence (ιL.app a) := fun a ↦
    (isWeakEquivalence_unitLineMap_app _ (hε _) a).comp (wV a)
  have wS : ∀ a, HigherCat.IsWeakEquivalence ((surfaceLines z₀).app a) := fun a ↦ by
    rw [surfaceLines]
    exact isWeakEquivalence_toLineDiagram_app
      (fun c ↦ lineOfPair_map (constantSimplex_unit z₀) c)
      (isWeakEquivalence_lineOfPair (constantSimplex_unit z₀) hT) a
  have hη : Canon.IsLevelwiseWeakEquivalence (surfaceLines z₀ ≫ ΛL) := fun a ↦
    (Bridge.isWeakEquivalence_iff _).2 ((wS a).comp (wΛ a))
  have hc : Canon.IsLevelwiseWeakEquivalence (toUnit V) :=
    isLevelwiseWeakEquivalence_toUnit_of ιL wι (isWeakEquivalence_toUnit_unitLevel hT)
  have := isSplitMono_gammaUnit P
  have := mono_unitLines (u := uP)
  have hs : (toUnit (unitLineDiagram (P.obj ((0 : ℕ) : SegalGamma))) ≫ pointFromZero (X := S) p) ≫
      surfaceLines z₀ ≫ ΛL =
      (toUnit _ ≫ unitPoint w ≫ ιL) ≫ e := by
    rw [surfaceLines]
    exact constant_read (fun c ↦ lineOfPair_map (constantSimplex_unit z₀) c) ΛL ιL e hL p w hpw _
  obtain ⟨g, hgU, H, K, hHK, hH₀, hH₁, hK₀, hK₁⟩ := exists_relative_lift hS hR hV hc (unitLines uP)
    (surfaceLines z₀ ≫ ΛL) hη e _ _ ιP hs ΛP hP
  -- their surfaces, moved to strict ones relative to the strict closed cells
  have := fun a ↦ hR.kanComplex_obj a
  have := fun a ↦ hV.kanComplex_obj a
  have := kanComplex_tensor (R.obj (op ⦋0⦌)) (R.obj (op ⦋0⦌))
  have := kanComplex_tensor (V.obj (op ⦋0⦌)) (V.obj (op ⦋0⦌))
  have : SSet.KanComplex (S.obj (op ⦋1⦌)) :=
    kanComplex_pairs (k := constantSimplex Z 1 (totalUnitPoint z₀)) hT ⦋1⦌
  have : SSet.KanComplex (S.obj (op ⦋0⦌)) :=
    kanComplex_pairs (k := constantSimplex Z 1 (totalUnitPoint z₀)) hT ⦋0⦌
  have := kanComplex_tensor (S.obj (op ⦋0⦌)) (S.obj (op ⦋0⦌))
  have : Fibration (valueEnds S) := fibration_lift_surfaces_vertices hT _
  obtain ⟨j, k, hjp, D₀, hD₀₀, hD₀₁, hstrict⟩ := exists_strictValues g hgU (toRelTwo uP)
  have hj : j ≫ surfaceVertices z₀ = SSet.const (p, p) := hjp.trans (comp_pointPair p k)
  have : SSet.KanComplex (hoPullback (valueEnds R) (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌))) :=
    kanComplex_hoPullback _ _
  have hp : pointFromZero (X := S) p ≫ surfaceLines z₀ ≫ ΛL = (unitPoint w ≫ ιL) ≫ e := by
    have h := constant_read (fun c ↦ lineOfPair_map (constantSimplex_unit z₀) c) ΛL ιL e hL p w
      hpw (𝟙 _)
    rw [Category.id_comp, Category.id_comp] at h
    rw [surfaceLines]
    exact h
  have kl := kanComplex_lines hT
  have := kl ⦋1⦌
  have := kl ⦋0⦌
  have := kanComplex_unitPairs (T := levels Z) hT
  have := kanComplex_tensor ((relHom uL).obj (op (lineLevel ⦋0⦌)))
    ((relHom uL).obj (op (lineLevel ⦋0⦌)))
  have : SSet.KanComplex (relTwo uL) := kanComplex_hoPullback _ _
  have hclass : HomotopyClass.mk (strictRelTwo z₀ hpw hj) =
      HomotopyClass.mk (m ≫ closedRelTwo (levels Z)) := by
    refine eq_of_comp_isWeakEquivalence
      (isWeakEquivalence_relTwoRead ΛL ιL hL (kL _) (kL _) inferInstance inferInstance wΛ wι) ?_
    refine Eq.trans ?_ (mk_read_of_mk_eq ε α hm rR rV he.symm hL hP).symm
    rw [surfaceLines] at hp hH₀
    exact mk_moved_read (u := uL) (u' := uP) ΛP ιP hP ΛL ιL hL g hgU
      (fun c ↦ lineOfPair_map (constantSimplex_unit z₀) c) hp H K hHK hH₀ hH₁ hK₀ hK₁
      (toRelTwo uP) hjp
      (const_comp_point (surfaceVertices_lineOfSurface z₀) (pair_lineOfSurface z₀ hpw) hj)
      D₀ hD₀₀ hD₀₁
  have hsame : SameClass (g ≫ surfaceLines z₀ ≫ ΛL) ΛP :=
    Canon.mapSpace.π₀_mk_ofHom_of_homotopy (u := g ≫ surfaceLines z₀ ≫ ΛL) (v := ΛP) H
      (fun d ↦ (hH₀ d).trans (NatTrans.comp_app _ _ d).symm) hH₁
  refine ⟨p, w, hpw, g, j, hj, hgU, fun {W} a x ↦ ?_, fun k ↦ ?_, hclass, ?_, ?_, ?_⟩
  rotate_left 2
  · exact fun c x a ha hc ↦ (hstrict c x a ha hc).1
  · exact hsame
  · exact ⟨hgU, k, hjp, D₀, hD₀₀, hD₀₁, fun c x a ha hc ↦ (hstrict c x a ha hc).2⟩
  · have := kRA (op a)
    have := hR.kanComplex_obj (op a)
    exact mk_lines_eq_of_homotopy (u := uP) (u' := uL) (u'' := uA) g
      (fun c ↦ lineOfPair_map (constantSimplex_unit z₀) c) _ _ _ _ _ _ rR wR H hH₀ hH₁ a x
  · obtain ⟨k, rfl⟩ : ∃ l, k = SimplexCategory.const ⦋0⦌ ⦋1⦌ l :=
      ⟨k.toOrderHom 0, SimplexCategory.eq_const_of_zero k⟩
    have h := hj
    fin_cases k
    · exact (congrArg (j ≫ ·) (CartesianMonoidalCategory.lift_fst _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h).trans
          (SSet.const_comp _ _)))
    · exact (congrArg (j ≫ ·) (CartesianMonoidalCategory.lift_snd _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans
          (SSet.const_comp _ _)))

end FusionFieldTheory.CosliceTwo
