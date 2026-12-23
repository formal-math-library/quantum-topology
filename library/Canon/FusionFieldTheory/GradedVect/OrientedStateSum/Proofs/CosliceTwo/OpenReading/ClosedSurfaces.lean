/-
The closed cells of the two-level lax coslice as surfaces at the unit.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilyRestrict
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceData
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.StepsEquivalences
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Straighten
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# Closed cells as surfaces

A closed cell of dimension two of a family of targets is an edge of closed edges whose ends are
units.  The units are weakly contractible, so the lines with both ends at one unit are, up to weak
equivalence, the lines with ends at units.  For the levels these are the surfaces at the unit: a
closed cell gives a surface with two vertices, both of them homotopic to one point.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.lineOfPair`: lines at one unit as lines with ends at units.
* `FusionFieldTheory.CosliceTwo.lineOfSurface`: surfaces at a unit as lines with ends at units.
* `FusionFieldTheory.CosliceTwo.exists_closedSurface`: **closed cells as surfaces.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit)
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex lineIndex lineFunctor)

noncomputable section

namespace HigherCat

universe u

variable {K X Y Z : SSet.{u}}

/-- The two composites of a homotopy fibre product to its base are homotopic. -/
theorem hoPullback.mk_fst_comp (f : X ⟶ Z) (g : Y ⟶ Z) :
    HomotopyClass.mk (hoPullback.fst f g ≫ f) = HomotopyClass.mk (hoPullback.snd f g ≫ g) := by
  refine HomotopyClass.mk_eq_of_homotopy
    { h := (β_ _ _).hom ≫ MonoidalClosed.uncurry (hoPullback.path f g), h₀ := ?_, h₁ := ?_,
      rel := ?_ }
  · rw [hoPullback.condition₀, pathSpace.comp_ev, ← Category.assoc]
    congr 1
  · rw [hoPullback.condition₁, pathSpace.comp_ev, ← Category.assoc]
    congr 1
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- An end of a pair with both ends among units is homotopic to a unit. -/
theorem exists_mk_fst_end {A W M : SSet.{u}} (a₀ a₁ : A ⟶ M) (v : W ⟶ M) (e : Fin 2) :
    ∃ d : hoPullback (lift a₀ a₁) (v ⊗ₘ v) ⟶ W,
      HomotopyClass.mk (hoPullback.fst _ _ ≫ ![a₀, a₁] e) = HomotopyClass.mk (d ≫ v) := by
  have h := hoPullback.mk_fst_comp (lift a₀ a₁) (v ⊗ₘ v)
  fin_cases e
  · refine ⟨hoPullback.snd _ _ ≫ fst _ _, ?_⟩
    have h₀ := HomotopyClass.mk_comp_congr_left h (fst M M)
    simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.tensorHom_fst] at h₀ ⊢
    exact h₀
  · refine ⟨hoPullback.snd _ _ ≫ snd _ _, ?_⟩
    have h₁ := HomotopyClass.mk_comp_congr_left h (snd M M)
    simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.tensorHom_snd] at h₁ ⊢
    exact h₁

/-- A map into the image of a weak equivalence lifts; when the two vertices of the image go
through a weakly contractible space, those of the lift are homotopic to one point. -/
theorem exists_lift_vertices {Q S₁ S₀ R₁ R₀ U : SSet.{u}} [SSet.KanComplex S₁]
    [SSet.KanComplex S₀] [SSet.KanComplex R₁] [SSet.KanComplex R₀] [SSet.KanComplex U]
    {s₁ : S₁ ⟶ R₁} (hs₁ : IsWeakEquivalence s₁) {s₀ : S₀ ⟶ R₀} (hs₀ : IsWeakEquivalence s₀)
    (x : Q ⟶ R₁) {q : Fin 2 → (S₁ ⟶ S₀)} {r : Fin 2 → (R₁ ⟶ R₀)}
    (hqr : ∀ e, q e ≫ s₀ = s₁ ≫ r e) (hU : IsWeakEquivalence (toUnit U)) (v : U ⟶ R₀)
    (hx : ∀ e, ∃ d : Q ⟶ U, HomotopyClass.mk (x ≫ r e) = HomotopyClass.mk (d ≫ v)) :
    ∃ j : Q ⟶ S₁, HomotopyClass.mk (j ≫ s₁) = HomotopyClass.mk x ∧
      ∃ p, ∀ e, HomotopyClass.mk (j ≫ q e) = HomotopyClass.mk (SSet.const p) := by
  have : SSet.KanComplex (𝟙_ SSet.{u}) :=
    kanComplex_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit
  obtain ⟨t, -, -⟩ := hU.exists_homotopyInverse
  obtain ⟨g₁, -, hg₁⟩ := hs₁.exists_homotopyInverse
  obtain ⟨g₀, hg₀, -⟩ := hs₀.exists_homotopyInverse
  have hj : HomotopyClass.mk ((x ≫ g₁) ≫ s₁) = HomotopyClass.mk x := by
    simpa only [Category.assoc, Category.comp_id] using HomotopyClass.mk_comp_congr_right x hg₁
  let u₁ := t.app (op ⦋0⦌) PUnit.unit
  refine ⟨x ≫ g₁, hj, g₀.app (op ⦋0⦌) (v.app (op ⦋0⦌) u₁), fun e ↦ ?_⟩
  obtain ⟨d, hd⟩ := hx e
  have e₁ := HomotopyClass.mk_comp_congr_right ((x ≫ g₁) ≫ q e) hg₀
  have e₂ := HomotopyClass.mk_comp_congr_left hj (r e ≫ g₀)
  have e₃ := HomotopyClass.mk_comp_congr_left hd g₀
  have e₄ := HomotopyClass.mk_comp_congr_left
    (FusionFieldTheory.mk_eq_of_isWeakEquivalence_toUnit hU d (SSet.const u₁)) (v ≫ g₀)
  simp only [Category.assoc, Category.comp_id, SSet.const_comp] at e₁ e₂ e₃ e₄ ⊢
  rw [reassoc_of% hqr e] at e₁
  exact e₁.symm.trans (e₂.trans (e₃.trans e₄))

end HigherCat

namespace FusionFieldTheory.CosliceTwo

section Family

variable (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))

/-- An end of the total spaces of a family. -/
abbrev familyTotalEnd (e : Fin 2) :
    Codiagonal.total (T.obj (op ⦋1⦌)) 1 ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 1 :=
  Functor.whiskerLeft lineFunctor.op
    ((Codiagonal.map (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op)).app ((1 : ℕ) : SegalGamma))

/-- The units among the total spaces of a family. -/
abbrev familyTotalUnit :
    Codiagonal.total (T.obj (op ⦋0⦌)) 0 ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 1 :=
  Functor.whiskerLeft lineFunctor.op
    ((Codiagonal.obj (T.obj (op ⦋0⦌))).map (SegalGamma.unitHom (1 : ℕ)))

/-- The pairs of ends of lines are those of the total spaces. -/
theorem ends_total (a : SimplexCategory) :
    ((familyObj T).obj (1 : ℕ)).ends.app (op (lineLevel a)) =
      (lift (familyTotalEnd T 0) (familyTotalEnd T 1)).app (op a) :=
  (ends_app _ _).trans (CartesianMonoidalCategory.hom_ext _ _
    ((CartesianMonoidalCategory.lift_fst _ _).trans
      ((familyObj_map_family T 1 _ (lineLevel a)).trans (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst (familyTotalEnd T 0) (familyTotalEnd T 1))
          (op a)).symm))
    ((CartesianMonoidalCategory.lift_snd _ _).trans
      ((familyObj_map_family T 1 _ (lineLevel a)).trans (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd (familyTotalEnd T 0) (familyTotalEnd T 1))
          (op a)).symm)))

variable {T} {k : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 1}
  {k₀ : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 0} (hk : k₀ ≫ familyTotalUnit T = k)

include hk in
/-- A pair at one unit is a pair of units. -/
theorem pair_unit (a : SimplexCategory) :
    lift (k₀.app (op a)) (k₀.app (op a)) ≫
        ((curryMap (familyObjUnit T)).app (op ⦋0⦌) ⊗ₘ
          (curryMap (familyObjUnit T)).app (op ⦋0⦌)).app (op (lineLevel a)) =
      (lift k k).app (op a) :=
  have h : k₀.app (op a) ≫
      ((curryMap (familyObjUnit T)).app (op ⦋0⦌)).app (op (lineLevel a)) = k.app (op a) :=
    (congrArg (_ ≫ ·) (familyObjUnit_app T ⦋0⦌ (lineLevel a))).trans (NatTrans.congr_app hk (op a))
  (CartesianMonoidalCategory.lift_map _ _ _ _).trans (congrArg₂ lift h h)

/-- The maps of the total spaces are those of the lines. -/
theorem total_map (m : ℕ) (n : SimplexCategory) {a b : SimplexCategory} (c : a ⟶ b) :
    (Codiagonal.total (T.obj (op n)) m).map c.op =
      (((familyObj T).obj (m : SegalGamma)).curry.obj (op n)).map (lineHom c).op :=
  (familyObj_map_lineLevel T m n (lineHom c)).symm

/-- Pairs of points are natural in the length. -/
theorem pair_map {M : SimplicialObject SSet.{0}} (k₀ : 𝟙_ _ ⟶ M) {a b : SimplexCategory}
    (c : a ⟶ b) :
    (𝟙_ (SimplicialObject SSet.{0})).map c.op ≫ lift (k₀.app (op a)) (k₀.app (op a)) =
      lift (k₀.app (op b)) (k₀.app (op b)) ≫ (M.map c.op ⊗ₘ M.map c.op) :=
  (CartesianMonoidalCategory.comp_lift _ _ _).trans ((congrArg₂ lift (k₀.naturality c.op)
    (k₀.naturality c.op)).trans (CartesianMonoidalCategory.lift_map _ _ _ _).symm)

/-- **The lines with both ends at one unit as lines with ends at units.** -/
def lineOfPair (a : SimplexCategory) :
    (hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1)) (lift k k)).obj (op a) ⟶
      (relHom (familyObjUnit T)).obj (op (lineLevel a)) :=
  hoPullback.map (𝟙 _) (lift (k₀.app (op a)) (k₀.app (op a))) (𝟙 _)
    ((Category.comp_id _).trans ((ends_total T a).symm.trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans (pair_unit hk a).symm)

/-- They are natural in the length. -/
theorem lineOfPair_map {a b : SimplexCategory} (c : a ⟶ b) :
    (hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1)) (lift k k)).map c.op ≫
        lineOfPair hk a =
      lineOfPair hk b ≫ (relHom (familyObjUnit T)).map (lineHom c).op := by
  refine (hoPullback.map_comp _ _ _
      ((lift (familyTotalEnd T 0) (familyTotalEnd T 1)).naturality c.op).symm
      ((lift k k).naturality c.op).symm _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _
      (((familyObj T).obj (1 : ℕ)).ends.naturality (lineHom c).op).symm
      (((curryMap (familyObjUnit T)).app (op ⦋0⦌) ⊗ₘ
        (curryMap (familyObjUnit T)).app (op ⦋0⦌)).naturality (lineHom c).op).symm).symm)
  exact hoPullback.map_congr _ _
    ((Category.comp_id _).trans ((total_map 1 ⦋1⦌ c).trans (Category.id_comp _).symm))
    ((pair_map k₀ c).trans (congrArg (_ ≫ ·)
      (congrArg₂ (· ⊗ₘ ·) (total_map 0 ⦋0⦌ c) (total_map 0 ⦋0⦌ c))))
    ((Category.comp_id _).trans ((congrArg₂ (· ⊗ₘ ·) (total_map 1 ⦋0⦌ c)
      (total_map 1 ⦋0⦌ c)).trans (Category.id_comp _).symm))

variable (hT : ∀ n, IsTarget (T.obj n))

include hT

/-- The pairs at a point of a family of targets are Kan complexes. -/
theorem kanComplex_pairs (a : SimplexCategory) :
    SSet.KanComplex ((hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1))
      (lift k k)).obj (op a)) :=
  have hM : ∀ (n : SimplexCategory) (r : ℕ),
      SSet.KanComplex ((Codiagonal.total (T.obj (op n)) r).obj (op a)) := fun n _ ↦
    Codiagonal.kanComplex_obj (hT (op n)) _
  have := hM ⦋1⦌ 1
  have := hM ⦋0⦌ 1
  have : SSet.KanComplex ((Codiagonal.total (T.obj (op ⦋0⦌)) 1 ⊗
    Codiagonal.total (T.obj (op ⦋0⦌)) 1).obj (op a)) := kanComplex_tensor _ _
  have : SSet.KanComplex ((𝟙_ (SimplicialObject SSet.{0})).obj (op a)) :=
    kanComplex_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit
  kanComplex_hoPullback _ _

/-- The lines with ends at units of a family of targets are Kan complexes. -/
theorem kanComplex_lines (a : SimplexCategory) :
    SSet.KanComplex ((relHom (familyObjUnit T)).obj (op (lineLevel a))) :=
  have hM : ∀ (n : SimplexCategory) (r : ℕ),
      SSet.KanComplex ((Codiagonal.total (T.obj (op n)) r).obj (op a)) := fun n _ ↦
    Codiagonal.kanComplex_obj (hT (op n)) _
  have : SSet.KanComplex (((familyObj T).obj (1 : ℕ)).curry _⦋1⦌ |>.obj (op (lineLevel a))) :=
    hM ⦋1⦌ 1
  have : SSet.KanComplex (((familyObj T).obj (1 : ℕ)).curry _⦋0⦌ |>.obj (op (lineLevel a))) :=
    hM ⦋0⦌ 1
  have : SSet.KanComplex (((familyObj T).obj (0 : ℕ)).curry _⦋0⦌ |>.obj (op (lineLevel a))) :=
    hM ⦋0⦌ 0
  have : SSet.KanComplex ((((familyObj T).obj (1 : ℕ)).curry _⦋0⦌ ⊗
    ((familyObj T).obj (1 : ℕ)).curry _⦋0⦌).obj (op (lineLevel a))) := kanComplex_tensor _ _
  have : SSet.KanComplex ((((familyObj T).obj (0 : ℕ)).curry _⦋0⦌ ⊗
    ((familyObj T).obj (0 : ℕ)).curry _⦋0⦌).obj (op (lineLevel a))) := kanComplex_tensor _ _
  kanComplex_hoPullback _ _

omit hT in
/-- An end of a closed cell is homotopic to a unit. -/
theorem exists_lineEnd {Q : SSet.{0}} (x : Q ⟶ relTwo (familyObjUnit T)) (e : Fin 2) :
    ∃ d : Q ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)),
      HomotopyClass.mk ((x ≫ hoPullback.fst _ _) ≫
        (relHom (familyObjUnit T)).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op) =
          HomotopyClass.mk (d ≫ (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))) := by
  obtain ⟨d, hd⟩ := exists_mk_fst_end
    ((relHom (familyObjUnit T)).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
    ((relHom (familyObjUnit T)).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op)
    ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))) e
  refine ⟨x ≫ d, ?_⟩
  rw [Category.assoc, Category.assoc]
  refine Eq.trans ?_ (HomotopyClass.mk_comp_congr_right x hd)
  fin_cases e <;> rfl

/-- They are weakly equivalent. -/
theorem isWeakEquivalence_lineOfPair (a : SimplexCategory) :
    HigherCat.IsWeakEquivalence (lineOfPair hk a) := by
  have hM : ∀ (n : SimplexCategory) (r : ℕ),
      SSet.KanComplex ((Codiagonal.total (T.obj (op n)) r).obj (op a)) := fun n _ ↦
    Codiagonal.kanComplex_obj (hT (op n)) _
  have := hM ⦋1⦌ 1
  have := hM ⦋0⦌ 1
  have := hM ⦋0⦌ 0
  have : SSet.KanComplex (((familyObj T).obj (1 : ℕ)).curry _⦋1⦌ |>.obj (op (lineLevel a))) :=
    hM ⦋1⦌ 1
  have : SSet.KanComplex (((familyObj T).obj (1 : ℕ)).curry _⦋0⦌ |>.obj (op (lineLevel a))) :=
    hM ⦋0⦌ 1
  have : SSet.KanComplex (((familyObj T).obj (0 : ℕ)).curry _⦋0⦌ |>.obj (op (lineLevel a))) :=
    hM ⦋0⦌ 0
  have : SSet.KanComplex (𝟙_ SSet.{0}) :=
    kanComplex_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit
  have : SSet.KanComplex ((𝟙_ (SimplicialObject SSet.{0})).obj (op a)) :=
    kanComplex_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit
  have : SSet.KanComplex ((Codiagonal.total (T.obj (op ⦋0⦌)) 1 ⊗
      Codiagonal.total (T.obj (op ⦋0⦌)) 1).obj (op a)) := kanComplex_tensor _ _
  have : SSet.KanComplex ((((familyObj T).obj (1 : ℕ)).curry _⦋0⦌ ⊗
      ((familyObj T).obj (1 : ℕ)).curry _⦋0⦌).obj (op (lineLevel a))) := kanComplex_tensor _ _
  have : SSet.KanComplex ((Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj (op a) ⊗
      (Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj (op a)) := kanComplex_tensor _ _
  have idW : ∀ X : SSet.{0}, HigherCat.IsWeakEquivalence (𝟙 X) := fun X ↦
    isWeakEquivalence_of_isIso _
  have hU := isWeakEquivalence_toUnit_totalEval_zero (hT (op ⦋0⦌)) a
  have hW : HigherCat.IsWeakEquivalence (lift (k₀.app (op a)) (k₀.app (op a))) := by
    have h₂ : HigherCat.IsWeakEquivalence (toUnit ((Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj
        (op a) ⊗ (Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj (op a))) := by
      rw [CartesianMonoidalCategory.toUnit_unique (toUnit _)
        ((toUnit _ ⊗ₘ toUnit _) ≫ (λ_ (𝟙_ SSet.{0})).hom)]
      exact ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.tensorHom
        ((Bridge.isWeakEquivalence_iff _).2 hU) ((Bridge.isWeakEquivalence_iff _).2 hU))).comp
        (isWeakEquivalence_of_isIso _)
    refine h₂.of_comp_right ?_
    rw [CartesianMonoidalCategory.toUnit_unique (lift (k₀.app (op a)) (k₀.app (op a)) ≫ toUnit _)
      (𝟙 _)]
    exact idW _
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (idW _) hW (idW _) _ _

/-- **Closed cells as pairs at one unit**: one map to the lines of length one at the unit has the
lines of the closed cells, and both its vertices are homotopic to one point. -/
theorem exists_closedPair :
    ∃ j : (closedCells 2 (n := 0) (familyObj T)).obj (op (zeroIndex 0)) ⟶
        (hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1)) (lift k k)).obj
          (op ⦋1⦌),
      HomotopyClass.mk (j ≫ lineOfPair hk ⦋1⦌) =
          HomotopyClass.mk (toRelTwo (familyObjUnit T) ≫ hoPullback.fst _ _) ∧
        ∃ p, ∀ e : Fin 2, HomotopyClass.mk (j ≫ (hoPullbackFunctor
            (lift (familyTotalEnd T 0) (familyTotalEnd T 1)) (lift k k)).map
              (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op) = HomotopyClass.mk (SSet.const p) := by
  have := kanComplex_pairs (k := k) hT ⦋1⦌
  have := kanComplex_pairs (k := k) hT ⦋0⦌
  have := kanComplex_lines hT ⦋1⦌
  have := kanComplex_lines hT ⦋0⦌
  have : SSet.KanComplex ((totalEval 0 ⦋0⦌).obj (T.obj (op ⦋1⦌))) :=
    Codiagonal.kanComplex_obj (hT (op ⦋1⦌)) (lineIndex 0 ⦋0⦌)
  exact exists_lift_vertices (isWeakEquivalence_lineOfPair hk hT ⦋1⦌)
    (isWeakEquivalence_lineOfPair hk hT ⦋0⦌) (toRelTwo (familyObjUnit T) ≫ hoPullback.fst _ _)
    (fun e ↦ lineOfPair_map hk (SimplexCategory.const ⦋0⦌ ⦋1⦌ e))
    (isWeakEquivalence_toUnit_totalEval_zero (hT (op ⦋1⦌)) ⦋0⦌)
    ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))) (exists_lineEnd _)

end Family

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

variable (Z) in
/-- The units among the points of the total spaces of the levels. -/
abbrev levelsTotalUnit : levelsTotal Z 0 ⦋0⦌ ⟶ levelsTotal Z 1 ⦋0⦌ :=
  familyTotalUnit (levels Z)

/-- The unit of a point at the unit label. -/
abbrev totalUnitPoint : ((levelsTotal Z 1 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌ :=
  ((levelsTotalUnit Z).app (op ⦋0⦌)).app (op ⦋0⦌) z₀

/-- The constant simplices on a unit are units. -/
theorem constantSimplex_unit :
    constantSimplex Z 0 z₀ ≫ levelsTotalUnit Z = constantSimplex Z 1 (totalUnitPoint z₀) := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (SSet.const z₀ ≫ ·)
    ((levelsTotalUnit Z).naturality (SimplexCategory.const a.unop ⦋0⦌ 0).op)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _))))

/-- **A surface at a unit as a line with ends at units.** -/
abbrev lineOfSurface (a : SimplexCategory) :
    (surfaces Z 1 (totalUnitPoint z₀)).obj (op a) ⟶
      (relHom (familyObjUnit (levels Z))).obj (op (lineLevel a)) :=
  lineOfPair (constantSimplex_unit z₀) a

/-- **Closed cells as surfaces with two vertices at the unit**: one map to the surfaces of
length one has the lines of the closed cells, and both its vertices are homotopic to one point. -/
theorem exists_closedSurface (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) :
    ∃ j : (closedCells 2 (n := 0) (familyObj (levels Z))).obj (op (zeroIndex 0)) ⟶
        (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌),
      HomotopyClass.mk (j ≫ lineOfSurface z₀ ⦋1⦌) =
          HomotopyClass.mk (toRelTwo (familyObjUnit (levels Z)) ≫ hoPullback.fst _ _) ∧
        ∃ p, ∀ e : Fin 2, HomotopyClass.mk (j ≫ (surfaces Z 1 (totalUnitPoint z₀)).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op) = HomotopyClass.mk (SSet.const p) :=
  exists_closedPair (constantSimplex_unit z₀) fun n ↦ isTarget_levels hZ hZ' n

end FusionFieldTheory.CosliceTwo
