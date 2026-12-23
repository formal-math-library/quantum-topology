/-
Lines of a family with strict ends at units, read at the rectangles.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.OuterLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictLines

/-!
# Lines of a family of targets

The lines of a family of targets fibre over the pairs of their ends, so two lines with ends at
units which agree as lines of lines are homotopic by lines with ends at units.  Restricted to the
rectangles of the interval the lines give natural values among the edges of the family, which are
units at the vertices when the ends of the lines are, and the lines of surfaces of the levels give
in this way the arrows of the surfaces, projected to the base family.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.fibration_lineEnds`: **lines fibre over pairs of ends.**
* `FusionFieldTheory.CosliceTwo.exists_lineHomotopy`: **homotopies with ends at units.**
* `FusionFieldTheory.CosliceTwo.lineMaps`: the values of lines, with their vertices.
* `FusionFieldTheory.CosliceTwo.surfaceRestrict_endsBase`: **surfaces as lines of the base.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd)
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex IsBelow restrict)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

namespace CosliceTwo

section Generic

variable {J : Type*} [Category J] {E M U : J ⥤ SSet.{0}} {e₀ e₁ d₀ d₁ : E ⟶ M} {v : U ⟶ M}
  {p : 𝟙_ (J ⥤ SSet.{0}) ⟶ M} {p₀ : 𝟙_ (J ⥤ SSet.{0}) ⟶ U}

/-- Points with both ends at the image of a point of the units, as points with ends among the
units. -/
def pointedToClosed (h₀ : d₀ = e₀) (h₁ : d₁ = e₁) (hp : p₀ ≫ v = p) :
    hoPullbackFunctor (lift d₀ d₁) (lift p p) ⟶ closedPoints e₀ e₁ v :=
  hoPullbackFunctor.map (𝟙 _) (lift p₀ p₀) (𝟙 _)
    ((Category.comp_id _).trans ((congrArg₂ lift h₀ h₁).trans (Category.id_comp _).symm))
    (by rw [Category.comp_id, CartesianMonoidalCategory.lift_map, hp])

/-- Comparisons with points with both ends at one commute with those of points with ends among the
units. -/
theorem map_pointedToClosed {P O L P' O' V : SSet.{0}} {j : J} {l : P ⟶ O} {k : L ⟶ O}
    {l' : P' ⟶ O'} {w' : V ⊗ V ⟶ O'} {k₀ : L ⟶ V} (hp : p₀ ≫ v = p) (R : P ⟶ E.obj j)
    (R' : O ⟶ (M ⊗ M).obj j) (N : L ⟶ (𝟙_ (J ⥤ SSet.{0})).obj j) (a : P ⟶ P') (c : O ⟶ O')
    (R₁ : P' ⟶ E.obj j) (R₂ : O' ⟶ (M ⊗ M).obj j) (S : V ⟶ U.obj j)
    (hd₀ : d₀ = e₀) (hd₁ : d₁ = e₁)
    (hl : l ≫ R' = R ≫ (lift d₀ d₁).app j) (hk : k ≫ R' = N ≫ (lift p p).app j)
    (ha : l ≫ c = a ≫ l') (hk₀ : k ≫ c = lift k₀ k₀ ≫ w')
    (hl' : l' ≫ R₂ = R₁ ≫ (lift e₀ e₁).app j) (hw : w' ≫ R₂ = (S ⊗ₘ S) ≫ (v ⊗ₘ v).app j)
    (h₁ : a ≫ R₁ = R) (h₂ : c ≫ R₂ = R') (hS : k₀ ≫ S = N ≫ p₀.app j) :
    hoPullback.map R N R' hl hk ≫ (pointedToClosed hd₀ hd₁ hp).app j =
      hoPullback.map a (lift k₀ k₀) c ha hk₀ ≫ hoPullback.map R₁ (S ⊗ₘ S) R₂ hl' hw := by
  subst hd₀ hd₁
  have h₀ : (lift d₀ d₁).app j ≫ (𝟙 (M ⊗ M) : M ⊗ M ⟶ M ⊗ M).app j =
      (𝟙 E : E ⟶ E).app j ≫ (lift d₀ d₁).app j :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have e : (lift p p).app j ≫ (𝟙 (M ⊗ M) : M ⊗ M ⟶ M ⊗ M).app j =
      (lift p₀ p₀).app j ≫ (v ⊗ₘ v).app j :=
    (Category.comp_id _).trans (NatTrans.congr_app
      (show lift p p = lift p₀ p₀ ≫ (v ⊗ₘ v) by rw [CartesianMonoidalCategory.lift_map, hp]) j)
  refine (hoPullback.map_comp R N R' hl hk _ _ _ h₀ e).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine hoPullback.map_congr _ _ ((Category.comp_id R).trans h₁.symm) ?_
    ((Category.comp_id R').trans h₂.symm)
  refine Eq.trans ?_ ((congrArg₂ lift hS hS).symm.trans
    (CartesianMonoidalCategory.lift_map _ _ _ _).symm)
  exact CartesianMonoidalCategory.comp_lift N (p₀.app j) (p₀.app j)

/-- The comparisons of a comparison of lines commute with both ends. -/
theorem IsLineComparison.ends_comp {U₂ X₂ : NUpleSimplicialSpace.{0} 2} {u : U₂ ⟶ X₂}
    {A M₁ W₁ : J ⥤ SSet.{0}} {d₀ d₁ : A ⟶ M₁} {v₁ : W₁ ⟶ M₁}
    {K : (Fin 1 → SimplexCategory)ᵒᵖ} {q : J} {t : (X₂.curry _⦋1⦌).obj K ⟶ A.obj q}
    {m : (X₂.curry _⦋0⦌).obj K ⟶ M₁.obj q} {w : (U₂.curry _⦋0⦌).obj K ⟶ W₁.obj q}
    (h : IsLineComparison u d₀ d₁ v₁ t m w) :
    X₂.ends.app K ≫ (m ⊗ₘ m) = t ≫ (lift d₀ d₁).app q :=
  lift_app_comp_tensorHom h.start h.finish

/-- A square at a point, moved along a map. -/
theorem map_apply_of_comp_eq {A B : J ⥤ SSet.{0}} (α : A ⟶ B) {j j' : J} (θ : j ⟶ j')
    {P Q : SSet.{0}} {u : P ⟶ Q} {R : Q ⟶ B.obj j} {R' : P ⟶ A.obj j}
    (h : u ≫ R = R' ≫ α.app j) (z : P _⦋0⦌) :
    (B.map θ).app (op ⦋0⦌) (R.app (op ⦋0⦌) (u.app (op ⦋0⦌) z)) =
      (α.app j').app (op ⦋0⦌) ((A.map θ).app (op ⦋0⦌) (R'.app (op ⦋0⦌) z)) :=
  (congrArg ((B.map θ).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality θ) (op ⦋0⦌)) _).symm

end Generic

section Family

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}

/-- **The lines of a family of targets fibre over the pairs of their ends.** -/
theorem fibration_lineEnds (hT : ∀ n, IsTarget (T.obj n)) :
    Fibration (lineEnds (familyObjUnit T)) :=
  have : ∀ e, IsSplitMono
      (![SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1] e) := fun e ↦ by
    fin_cases e <;>
      exact IsSplitMono.mk'
        ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, SimplexCategory.isTerminalZero.hom_ext _ _⟩
  fibration_lift_lines_maps hT
    ![SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1] (by simp)

/-- **Homotopies with ends at units**: lines with strict ends at units which agree as lines of
lines are homotopic by lines with strict ends at units. -/
theorem exists_lineHomotopy (hT : ∀ n, IsTarget (T.obj n)) {W : SSet.{0}}
    {x x' : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌))}
    {a a' : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
      (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (ha : x ≫ lineEnds (familyObjUnit T) =
      a ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))))
    (ha' : x' ≫ lineEnds (familyObjUnit T) =
      a' ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))))
    (h : HomotopyClass.mk (hoPullback.lift ha : W ⟶ relTwo (familyObjUnit T)) =
      HomotopyClass.mk (hoPullback.lift ha')) :
    ∃ (G : W ⊗ Δ[1] ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌)))
      (d : W ⊗ Δ[1] ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))),
      SSet.ι₀ ≫ G = x ∧ SSet.ι₁ ≫ G = x' ∧
        G ≫ lineEnds (familyObjUnit T) =
          d ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
            (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))) ∧
        SSet.ι₀ ≫ d = a ∧ SSet.ι₁ ≫ d = a' := by
  have := kanComplex_lines hT ⦋1⦌
  have := kanComplex_lines hT ⦋0⦌
  have := kanComplex_tensor ((relHom (familyObjUnit T)).obj (op (lineLevel ⦋0⦌)))
    ((relHom (familyObjUnit T)).obj (op (lineLevel ⦋0⦌)))
  have := kanComplex_unitPairs (T := T) hT
  have := fibration_lineEnds hT
  exact exists_strict_homotopy ha ha' h

variable {W : SSet.{0}}

/-- The values of a family of lines at the rectangles of their length. -/
def lineMaps {n : SimplexCategory} (x : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel n))) :
    RectangleMaps (familyEdges (modelFamily T)) W n where
  map f g h := x ≫ edgesRestrict T (K := lineLevel n) f g h
  map_map f g h s t := (Category.assoc _ _ _).trans
    (congrArg (x ≫ ·) (edgesRestrict_step (T := T) (K := lineLevel n) f g h s t))

variable {x : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌))}

/-- The values at a vertex are those of the end. -/
theorem lineMaps_self (i : ⦋0⦌ ⟶ ⦋1⦌) :
    (lineMaps x).map i i (isBelow_self i) =
      (x ≫ (relHom (familyObjUnit T)).map (lineHom i).op) ≫ pointRestrict T := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (x ≫ ·) (Eq.trans ?_ (map_edgesRestrict (T := T) (K := lineLevel ⦋0⦌)
    (K' := lineLevel ⦋1⦌) (lineHom i) _ _ _).symm)
  exact edgesRestrict_congr (Category.id_comp i).symm (Category.id_comp i).symm _

variable {a : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
  (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
  (ha : x ≫ lineEnds (familyObjUnit T) =
    a ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))))

include ha

/-- When the ends of the lines are units, so are the values at the vertices. -/
theorem exists_lineMaps_self (i : ⦋0⦌ ⟶ ⦋1⦌) :
    ∃ b : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)),
      (lineMaps x).map i i (isBelow_self i) =
        (b ≫ (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))) ≫ pointRestrict T := by
  obtain ⟨e, rfl⟩ : ∃ e, i = SimplexCategory.const ⦋0⦌ ⦋1⦌ e :=
    ⟨i.toOrderHom 0, SimplexCategory.eq_const_of_zero i⟩
  fin_cases e
  · refine ⟨a ≫ fst _ _, (lineMaps_self _).trans (congrArg (· ≫ _) ?_)⟩
    have h := congrArg (· ≫ fst _ _) ha
    simp only [Category.assoc, lift_fst, CartesianMonoidalCategory.tensorHom_fst] at h
    exact h.trans (Category.assoc _ _ _).symm
  · refine ⟨a ≫ snd _ _, (lineMaps_self _).trans (congrArg (· ≫ _) ?_)⟩
    have h := congrArg (· ≫ snd _ _) ha
    simp only [Category.assoc, lift_snd, CartesianMonoidalCategory.tensorHom_snd] at h
    exact h.trans (Category.assoc _ _ _).symm

/-- A reading which is constant on the units gives lines with ends at units constant vertices. -/
theorem hasVertices_lineMaps_postcomp {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (Φ : familyEdges (modelFamily T) ⟶ Y) {μ : levelPoint (stepSpace Y) 0}
    (hΦ : (familyUnit (modelFamily T)).app (op (pairIndex ⦋0⦌ ⦋0⦌)) ≫ Φ.app _ = SSet.const μ) :
    ((lineMaps x).postcomp Φ).HasVertices fun _ ↦ μ := by
  intro i
  obtain ⟨b, hb⟩ := exists_lineMaps_self ha i
  refine (congrArg (· ≫ _) hb).trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    (congrArg (b ≫ ·) relUnit_pointRestrict))).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hΦ).trans (SSet.comp_const _ _)))).trans (SSet.comp_const _ _))

omit ha

/-- Lines whose ends are one unit have constant vertices. -/
theorem hasVertices_lineMaps
    {w : ((((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hw : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, x ≫ (relHom (familyObjUnit T)).map (lineHom i).op =
      SSet.const w ≫ (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))) :
    (lineMaps x).HasVertices fun _ ↦
      ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ≫ pointRestrict T).app (op ⦋0⦌) w :=
  fun i ↦ (lineMaps_self i).trans ((congrArg (· ≫ pointRestrict T) (hw i)).trans
    ((Category.assoc _ _ _).trans (SSet.const_comp _ _)))

variable (T) in
/-- An end of the replaced arrows of a family. -/
abbrev modelEnd (e : Fin 2) :
    Codiagonal.levels (T.obj (op ⦋1⦌)) 1 ⟶ Codiagonal.levels (T.obj (op ⦋0⦌)) 1 :=
  (Functor.curry.map (modelFunctor.map (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op))).app
    ((1 : ℕ) : SegalGamma)

variable (T) in
/-- **The arrows of a family with ends at the image of a point, among its edges.** -/
def familyPointed {d : Fin 2 → (Codiagonal.levels (T.obj (op ⦋1⦌)) 1 ⟶
      Codiagonal.levels (T.obj (op ⦋0⦌)) 1)} (hd : ∀ e, d e = modelEnd T e)
    {x : ((Codiagonal.levels (T.obj (op ⦋0⦌)) 1).obj (op (zeroIndex 2))) _⦋0⦌}
    {x₀ : ((Codiagonal.levels (T.obj (op ⦋0⦌)) 0).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : ((familyLabel (modelFamily T) ⦋0⦌).app (op (zeroIndex 2))).app (op ⦋0⦌) x₀ = x) :
    hoPullbackFunctor (lift (d 0) (d 1)) (lift (pointMapOf _ x) (pointMapOf _ x)) ⟶
      familyEdges (modelFamily T) :=
  pointedToClosed (p₀ := pointMapOf _ x₀) (hd 0) (hd 1)
    ((pointMapOf_comp _ _).trans (congrArg (pointMapOf _) hx))

variable (T) in
/-- The point under the unit of a point is the unit of the point under it. -/
theorem familyLabel_restrictPoint (z : ((Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj (op ⦋0⦌)) _⦋0⦌) :
    ((familyLabel (modelFamily T) ⦋0⦌).app (op (zeroIndex 2))).app (op ⦋0⦌)
        (((Codiagonal.levels (T.obj (op ⦋0⦌)) 0).map zeroToPair.op).app (op ⦋0⦌)
          ((restrict (T.obj (op ⦋0⦌)) 0 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).app
            (op ⦋0⦌) z)) =
      ((Codiagonal.levels (T.obj (op ⦋0⦌)) 1).map zeroToPair.op).app (op ⦋0⦌)
        ((restrict (T.obj (op ⦋0⦌)) 1 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).app (op ⦋0⦌)
          (((familyTotalUnit T).app (op ⦋0⦌)).app (op ⦋0⦌) z)) :=
  (map_apply_of_comp_eq (familyLabel (modelFamily T) ⦋0⦌) zeroToPair.op
    (u := (familyTotalUnit T).app (op ⦋0⦌))
    (restrict_label (T.obj (op ⦋0⦌)) (r := 0) (r' := 1)
      (SegalGamma.unitHom (1 : ℕ)) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)) z).symm

/-- Lines with both ends at one unit, restricted to a rectangle, are the lines of pairs. -/
theorem lineOfPair_edgesRestrict {d : Fin 2 → (Codiagonal.levels (T.obj (op ⦋1⦌)) 1 ⟶
      Codiagonal.levels (T.obj (op ⦋0⦌)) 1)} (hd : ∀ e, d e = modelEnd T e)
    {k : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 1}
    {k₀ : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 0} (hk : k₀ ≫ familyTotalUnit T = k)
    {x : ((Codiagonal.levels (T.obj (op ⦋0⦌)) 1).obj (op (zeroIndex 2))) _⦋0⦌}
    {x₀ : ((Codiagonal.levels (T.obj (op ⦋0⦌)) 0).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : ((familyLabel (modelFamily T) ⦋0⦌).app (op (zeroIndex 2))).app (op ⦋0⦌) x₀ = x)
    {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g)
    (hl : (lift (familyTotalEnd T 0) (familyTotalEnd T 1)).app (op n) ≫
        (restrict (T.obj (op ⦋0⦌)) 1 f g h ⊗ₘ restrict (T.obj (op ⦋0⦌)) 1 f g h) =
      restrict (T.obj (op ⦋1⦌)) 1 f g h ≫ (lift (d 0) (d 1)).app (op (pairIndex a b)))
    (hkp : (lift k k).app (op n) ≫
        (restrict (T.obj (op ⦋0⦌)) 1 f g h ⊗ₘ restrict (T.obj (op ⦋0⦌)) 1 f g h) =
      𝟙 _ ≫ (lift (pointMapOf _ x) (pointMapOf _ x)).app (op (pairIndex a b)))
    (h₀ : k₀.app (op n) ≫ restrict (T.obj (op ⦋0⦌)) 0 f g h =
      (pointMapOf (Codiagonal.levels (T.obj (op ⦋0⦌)) 0) x₀).app (op (pairIndex a b))) :
    hoPullback.map (restrict (T.obj (op ⦋1⦌)) 1 f g h) (𝟙 _)
          (restrict (T.obj (op ⦋0⦌)) 1 f g h ⊗ₘ restrict (T.obj (op ⦋0⦌)) 1 f g h) hl hkp ≫
        (familyPointed T hd hx).app (op (pairIndex a b)) =
      lineOfPair hk n ≫ edgesRestrict T (K := lineLevel n) f g h := by
  have hc := isLineComparison_restrict (T := T) (K := lineLevel n) f g h
  have he := hc.ends_comp
  have hu : ((curryMap (familyObjUnit T)).app (op ⦋0⦌) ⊗ₘ
      (curryMap (familyObjUnit T)).app (op ⦋0⦌)).app (op (lineLevel n)) ≫
      (restrict (T.obj (op ⦋0⦌)) 1 f g h ⊗ₘ restrict (T.obj (op ⦋0⦌)) 1 f g h) =
    (restrict (T.obj (op ⦋0⦌)) 0 f g h ⊗ₘ restrict (T.obj (op ⦋0⦌)) 0 f g h) ≫
      (familyLabel (modelFamily T) ⦋0⦌ ⊗ₘ familyLabel (modelFamily T) ⦋0⦌).app
        (op (pairIndex a b)) :=
    tensorHom_comp_congr hc.unit
  unfold lineOfPair edgesRestrict linesToPoints familyPointed
  exact map_pointedToClosed (l' := ((familyObj T).obj (1 : ℕ)).ends.app (op (lineLevel n)))
    (w' := ((curryMap (familyObjUnit T)).app (op ⦋0⦌) ⊗ₘ
      (curryMap (familyObjUnit T)).app (op ⦋0⦌)).app (op (lineLevel n)))
    (k₀ := k₀.app (op n)) _ (restrict (T.obj (op ⦋1⦌)) 1 f g h) _ (𝟙 _) (𝟙 _) (𝟙 _)
    (restrict (T.obj (op ⦋1⦌)) 1 f g h)
    (restrict (T.obj (op ⦋0⦌)) 1 f g h ⊗ₘ restrict (T.obj (op ⦋0⦌)) 1 f g h)
    (restrict (T.obj (op ⦋0⦌)) 0 f g h) (hd 0) (hd 1) hl hkp
    ((Category.comp_id _).trans ((ends_total T n).symm.trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans (pair_unit hk n).symm)
    he hu
    (Category.id_comp _) (Category.id_comp _) (h₀.trans (Category.id_comp _).symm)

/-- A comparison with the lines of a family, moved along a map of families. -/
theorem comp_edgesRestrict_map {T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (φ : T ⟶ T') {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (e : F ⟶ familyEdges (modelFamily T)) {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) {P : SSet.{0}} {R : P ⟶ F.obj (op (pairIndex a b))}
    {y : P ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel n))}
    (he : R ≫ e.app _ = y ≫ edgesRestrict T (K := lineLevel n) f g h) :
    R ≫ (e ≫ familyEdgesMap (modelFamilyMap φ)).app _ =
      (y ≫ (relHomMap ((familyObjMap φ).app ((0 : ℕ) : SegalGamma))
        ((familyObjMap φ).app ((1 : ℕ) : SegalGamma))
        ((familyObjMap φ).naturality (SegalGamma.unitHom (1 : ℕ)))).app (op (lineLevel n))) ≫
        edgesRestrict T' (K := lineLevel n) f g h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans ((Category.assoc _ _ _).trans
    ((congrArg (y ≫ ·) (edgesRestrict_map φ (K := lineLevel n) f g h).symm).trans
      (Category.assoc _ _ _).symm)))

end Family

section Levels

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- **The arrows of the levels with ends at the unit of a point, among the edges of the levels.** -/
def endsEdges : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶
    familyEdges (modelFamily (levels Z)) :=
  familyPointed (levels Z) (d := vertexModel Z 1) (fun _ ↦ rfl)
    (x := totalPoint Z 1 (totalUnitPoint z₀)) (x₀ := totalPoint Z 0 z₀)
    (familyLabel_restrictPoint (levels Z) z₀)

/-- The arrows of surfaces are the lines of surfaces at the rectangles. -/
theorem surfaceRestrict_endsEdges {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    surfaceRestrict Z 1 (totalUnitPoint z₀) f g h ≫ (endsEdges z₀).app _ =
      lineOfSurface z₀ n ≫ edgesRestrict (levels Z) (K := lineLevel n) f g h := by
  unfold surfaceRestrict endsEdges
  exact lineOfPair_edgesRestrict (T := levels Z) (d := vertexModel Z 1)
    (fun _ ↦ rfl) (constantSimplex_unit z₀)
    (familyLabel_restrictPoint (levels Z) z₀) f g h _ _
    (constantSimplex_restrict Z 0 z₀ f g h)

/-- **The arrows of the levels with ends at the unit of a point, among the edges of the base
family.** -/
def endsBase : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶
    familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) :=
  endsEdges z₀ ≫ familyEdgesMap (modelFamilyMap (levelsBase Z))

/-- **Surfaces as lines of the base.** -/
theorem surfaceRestrict_endsBase {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    surfaceRestrict Z 1 (totalUnitPoint z₀) f g h ≫ (endsBase z₀).app _ =
      (lineOfSurface z₀ n ≫
        (relHomMap ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel n))) ≫
        edgesRestrict (baseFamily (firstTwo.obj Z)) (K := lineLevel n) f g h :=
  comp_edgesRestrict_map (levelsBase Z) (endsEdges z₀) f g h (surfaceRestrict_endsEdges z₀ f g h)

end Levels

end CosliceTwo

end FusionFieldTheory
