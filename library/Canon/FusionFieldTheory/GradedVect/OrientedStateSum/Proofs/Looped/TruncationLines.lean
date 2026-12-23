/-
Closed cells of a truncation with strict ends, as lines of lines of the diagram.
-/
import Canon.Lemmas.FusionFieldTheory.ClosedCells.Truncation
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilyRestrict

/-!
# Closed cells of a truncation on lines of lines

Closed cells of dimension two are lines of lines.  Restricting a diagram of multi-indices in the
directions behind the first two carries such lines of lines to lines of lines, their cell and
their units by the maps of indices, so a closed cell of a truncation with strict ends at one unit
is, in the diagram, the line of lines of the moved line with ends at the moved unit.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.loopingLines`: closed cells of dimension two as lines of lines.
* `FusionFieldTheory.CosliceTwo.restrictLine_eq_map`: moved lines are maps of indices.
* `FusionFieldTheory.CosliceTwo.exists_truncationCells_lift`: **closed cells of a truncation.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {n n' : ℕ} (F : (Fin n' → SimplexCategory) ⥤ (Fin n → SimplexCategory))

/-- Two composites that agree, between two maps. -/
theorem comp_reassoc {C : Type*} [Category* C] {A B P₁ P₂ Q₁ Q₂ D E : C} (s : A ⟶ B)
    {p : B ⟶ P₁} {q : P₁ ⟶ P₂} {r : P₂ ⟶ D} {x : B ⟶ Q₁} {y : Q₁ ⟶ Q₂} {z : Q₂ ⟶ D}
    (h : p ≫ q ≫ r = x ≫ y ≫ z) (w : D ⟶ E) :
    s ≫ p ≫ q ≫ r ≫ w = (s ≫ x ≫ y) ≫ z ≫ w := by
  rw [← Category.assoc q r, ← Category.assoc p, h]
  simp only [Category.assoc]

/-- A point of a homotopy fibre product after a map, with given projections. -/
theorem exists_lift_map {K A B C A₁ B₁ C₁ : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C}
    {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {a : K ⟶ A} {b : K ⟶ B} (w : a ≫ f = b ≫ g)
    (α : A ⟶ A₁) (β : B ⟶ B₁) (γ : C ⟶ C₁) (h : f ≫ γ = α ≫ f₁) (k : g ≫ γ = β ≫ g₁) :
    ∃ w' : (a ≫ α) ≫ f₁ = (b ≫ β) ≫ g₁,
      hoPullback.lift w ≫ hoPullback.map α β γ h k = hoPullback.lift w' := by
  refine ⟨?_, hoPullback.lift_map w _ _ _ _ _⟩
  rw [Category.assoc, ← h, ← Category.assoc, w, Category.assoc, k, Category.assoc]

/-- A line after a map of lines. -/
theorem exists_lift_relHomMap {m : ℕ} {U₁ X₁ U₂ X₂ : NUpleSimplicialSpace.{0} (m + 1)}
    {u₁ : U₁ ⟶ X₁} {u₂ : U₂ ⟶ X₂} (f : U₁ ⟶ U₂) (g : X₁ ⟶ X₂) (h : u₁ ≫ g = f ≫ u₂)
    (K : (Fin m → SimplexCategory)ᵒᵖ) {W : SSet.{0}} {j : W ⟶ (X₁.curry _⦋1⦌).obj K}
    {b : W ⟶ (U₁.curry _⦋0⦌ ⊗ U₁.curry _⦋0⦌).obj K}
    (hj : j ≫ X₁.ends.app K =
      b ≫ ((curryMap u₁).app (op ⦋0⦌) ⊗ₘ (curryMap u₁).app (op ⦋0⦌)).app K) :
    ∃ hj' : (j ≫ ((curryMap g).app (op ⦋1⦌)).app K) ≫ X₂.ends.app K =
        (b ≫ (((curryMap f).app (op ⦋0⦌)).app K ⊗ₘ ((curryMap f).app (op ⦋0⦌)).app K)) ≫
          ((curryMap u₂).app (op ⦋0⦌) ⊗ₘ (curryMap u₂).app (op ⦋0⦌)).app K,
      hoPullback.lift hj ≫ (relHomMap f g h).app K = hoPullback.lift hj' := by
  dsimp only [relHomMap, hoPullbackFunctor.map]
  exact exists_lift_map hj _ _ _ _ _

/-- The closed cells of dimension two, as lines of lines. -/
def loopingLines {m : ℕ} {U X : NUpleSimplicialSpace.{0} (m + ((0 + 1) + 1))} (u : U ⟶ X) :
    relLooping ((0 + 1) + 1) (n := m) u ⟶ relHom (n := m + 0) (relUnit (n := m + (0 + 1)) u) :=
  loopingSucc (0 + 1) u ≫ loopingSucc 0 (relUnit (n := m + (0 + 1)) u) ≫
    loopingZero (relUnit (n := m + 0) (relUnit (n := m + (0 + 1)) u))

/-- The restriction of closed cells, one step. -/
theorem restrictCells_loopingSucc (k : ℕ) {U X : NUpleSimplicialSpace.{0} (n + (k + 1))}
    (u : U ⟶ X) (K : Fin n' → SimplexCategory) :
    restrictCells F (k + 1) u K ≫ (loopingSucc k u).app (op (F.obj K)) =
      (loopingSucc k ((frontRestrict F (k + 1)).map u)).app (op K) ≫
        (relLoopingMap k (𝟙 _) (frontArrows F k u) (relUnit_comp_frontArrows F k u)).app (op K) ≫
          restrictCells F k (relUnit (n := n + k) u) K :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The restriction of closed cells, one step, followed by a map. -/
theorem restrictCells_loopingSucc_assoc (k : ℕ) {U X : NUpleSimplicialSpace.{0} (n + (k + 1))}
    (u : U ⟶ X) (K : Fin n' → SimplexCategory) {Q : SSet.{0}}
    {t : (relLooping k (relUnit (n := n + k) u)).obj (op (F.obj K)) ⟶ Q}
    {r : (relLooping k ((frontRestrict F k).map (relUnit (n := n + k) u))).obj (op K) ⟶ Q}
    (h : restrictCells F k (relUnit (n := n + k) u) K ≫ t = r) :
    restrictCells F (k + 1) u K ≫ (loopingSucc k u).app (op (F.obj K)) ≫ t =
      (loopingSucc k ((frontRestrict F (k + 1)).map u)).app (op K) ≫
        (relLoopingMap k (𝟙 _) (frontArrows F k u) (relUnit_comp_frontArrows F k u)).app (op K) ≫
          r := by
  subst h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t)
    (restrictCells_loopingSucc F k u K)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- The restriction of closed cells of dimension zero. -/
theorem restrictCells_loopingZero {U X : NUpleSimplicialSpace.{0} (n + 0)} (u : U ⟶ X)
    (K : Fin n' → SimplexCategory) :
    restrictCells F 0 u K ≫ (loopingZero u).app (op (F.obj K)) =
      (loopingZero ((frontRestrict F 0).map u)).app (op K) :=
  Category.comp_id _

/-- The arrows at the last step of the restriction. -/
def frontArrowsZero {V Y : NUpleSimplicialSpace.{0} (n + (0 + 1))} (v : V ⟶ Y)
    (K : Fin n' → SimplexCategory) :
    (relHom (n := n' + 0) ((frontRestrict F (0 + 1)).map v)).obj (op K) ⟶
      (relHom (n := n + 0) v).obj (op (F.obj K)) :=
  (frontArrows F 0 v).app (op K)

/-- Restriction of closed cells of dimension one is restriction of lines. -/
theorem restrictCells_one {V Y : NUpleSimplicialSpace.{0} (n + (0 + 1))} (v : V ⟶ Y)
    (K : Fin n' → SimplexCategory) :
    restrictCells F (0 + 1) v K ≫ (loopingSucc 0 v).app (op (F.obj K)) ≫
        (loopingZero (relUnit (n := n + 0) v)).app (op (F.obj K)) =
      (loopingSucc 0 ((frontRestrict F (0 + 1)).map v)).app (op K) ≫
        (loopingZero (relUnit (n := n' + 0) ((frontRestrict F (0 + 1)).map v))).app (op K) ≫
          frontArrowsZero F v K := by
  rw [← Category.assoc (restrictCells F (0 + 1) v K), restrictCells_loopingSucc]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (restrictCells_loopingZero F (relUnit (n := n + 0) v) K)).trans ?_)))
  have h := NatTrans.congr_app (loopingZero_map (n := n') (𝟙 _) (frontArrows F 0 v)
    (relUnit_comp_frontArrows F 0 v)) (op K)
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  refine h.trans ?_
  unfold frontArrowsZero
  rfl

/-- Maps of closed cells of dimension one are maps of lines. -/
theorem relLoopingMap_one_lines {m : ℕ} {U U' X X' : NUpleSimplicialSpace.{0} (m + (0 + 1))}
    {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    relLoopingMap (0 + 1) a b h ≫ loopingSucc 0 u' ≫ loopingZero (relUnit (n := m + 0) u') =
      loopingSucc 0 u ≫ loopingZero (relUnit (n := m + 0) u) ≫ relHomMap (n := m + 0) a b h := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (loopingSucc_map 0 a b h)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact loopingZero_map _ _ _

/-- **Restriction of closed cells of dimension two is restriction of lines of lines.** -/
theorem restrictCells_two {U X : NUpleSimplicialSpace.{0} (n + ((0 + 1) + 1))} (u : U ⟶ X)
    (K : Fin n' → SimplexCategory) :
    restrictCells F ((0 + 1) + 1) u K ≫ (loopingSucc (0 + 1) u).app (op (F.obj K)) ≫
        (loopingSucc 0 (relUnit (n := n + (0 + 1)) u)).app (op (F.obj K)) ≫
          (loopingZero (relUnit (n := n + 0) (relUnit (n := n + (0 + 1)) u))).app (op (F.obj K)) =
      (loopingSucc (0 + 1) ((frontRestrict F ((0 + 1) + 1)).map u)).app (op K) ≫
        (relLoopingMap (0 + 1) (𝟙 _) (frontArrows F (0 + 1) u) (relUnit_comp_frontArrows F (0 + 1)
            u)).app (op K) ≫
          (loopingSucc 0 ((frontRestrict F (0 + 1)).map (relUnit (n := n + (0 + 1)) u))).app
              (op K) ≫
            (loopingZero (relUnit (n := n' + 0)
              ((frontRestrict F (0 + 1)).map (relUnit (n := n + (0 + 1)) u)))).app (op K) ≫
              frontArrowsZero F (relUnit (n := n + (0 + 1)) u) K := by
  exact restrictCells_loopingSucc_assoc F (0 + 1) u K
    (restrictCells_one F (relUnit (n := n + (0 + 1)) u) K)

/-- The lines of lines of a restriction, as lines of lines at the values of the functor of
multi-indices. -/
def restrictLines {U X : NUpleSimplicialSpace.{0} (n + ((0 + 1) + 1))} (u : U ⟶ X)
    (K : Fin n' → SimplexCategory) :
    (relHom (n := n' + 0)
        (relUnit (n := n' + (0 + 1)) ((frontRestrict F ((0 + 1) + 1)).map u))).obj (op K) ⟶
      (relHom (n := n + 0) (relUnit (n := n + (0 + 1)) u)).obj (op (F.obj K)) :=
  (relHomMap (n := n' + 0) (u' := (frontRestrict F (0 + 1)).map (relUnit (n := n + (0 + 1)) u))
      (𝟙 _) (frontArrows F (0 + 1) u) (relUnit_comp_frontArrows F (0 + 1) u)).app (op K) ≫
    frontArrowsZero F (relUnit (n := n + (0 + 1)) u) K

set_option maxHeartbeats 800000 in
/-- **Closed cells of a restriction on lines of lines.** -/
theorem restrictCells_lines {U X : NUpleSimplicialSpace.{0} (n + ((0 + 1) + 1))} (u : U ⟶ X)
    (K : Fin n' → SimplexCategory) :
    restrictCells F ((0 + 1) + 1) u K ≫ (loopingLines (m := n) u).app (op (F.obj K)) =
      (loopingLines (m := n') ((frontRestrict F ((0 + 1) + 1)).map u)).app (op K) ≫
        restrictLines F u K := by
  have h := NatTrans.congr_app (relLoopingMap_one_lines (m := n')
    (u' := (frontRestrict F (0 + 1)).map (relUnit (n := n + (0 + 1)) u)) (𝟙 _)
    (frontArrows F (0 + 1) u) (relUnit_comp_frontArrows F (0 + 1) u)) (op K)
  simp only [NatTrans.comp_app] at h
  unfold loopingLines restrictLines
  simp only [NatTrans.comp_app]
  exact (restrictCells_two F u K).trans (comp_reassoc _ h _)

variable {G : (Fin (n' + ((0 + 1) + 1)) → SimplexCategory) ⥤
    (Fin (n + ((0 + 1) + 1)) → SimplexCategory)}
  (e : frontIndex F ((0 + 1) + 1) = G)
  {U X : NUpleSimplicialSpace.{0} (n + ((0 + 1) + 1))} (u : U ⟶ X)

/-- The lines of a restriction along a functor equal to a front restriction, as lines. -/
def restrictLine (L : Fin (n' + (0 + 1)) → SimplexCategory) :
    (relHom (n := n' + (0 + 1)) (Functor.whiskerLeft G.op u)).obj (op L) ⟶
      (relHom (n := n + (0 + 1)) u).obj (op ((frontIndex F (0 + 1)).obj L)) :=
  eqToHom (by subst e; rfl) ≫ (frontArrows F (0 + 1) u).app (op L)

include e in
/-- The cells of such a restriction are cells. -/
theorem source_obj_eq (a : SimplexCategory) (L : Fin (n' + (0 + 1)) → SimplexCategory) :
    (G.op ⋙ U).obj (op ((consFunctor (n' + (0 + 1))).obj (a, L))) =
      U.obj (op ((consFunctor (n + (0 + 1))).obj (a, (frontIndex F (0 + 1)).obj L))) := by
  subst e; rfl

/-- Lines of lines of a restriction along a functor equal to a front restriction. -/
def restrictLinesOfEq (K : Fin n' → SimplexCategory) :
    (relHom (n := n' + 0) (relUnit (n := n' + (0 + 1)) (Functor.whiskerLeft G.op u))).obj (op K) ⟶
      (relHom (n := n + 0) (relUnit (n := n + (0 + 1)) u)).obj (op (F.obj K)) :=
  eqToHom (by subst e; rfl) ≫ restrictLines F u K

set_option maxHeartbeats 800000 in
/-- **Closed cells of such a restriction on lines of lines.** -/
theorem restrictCellsOfEq_lines (K : Fin n' → SimplexCategory) :
    restrictCellsOfEq F e u K ≫ (loopingLines (m := n) u).app (op (F.obj K)) =
      (loopingLines (m := n') (Functor.whiskerLeft G.op u)).app (op K) ≫
        restrictLinesOfEq F e u K := by
  subst e
  refine ((Category.assoc _ _ _).trans ((Category.id_comp _).trans
    (restrictCells_lines F u K))).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)

set_option maxHeartbeats 800000 in
/-- A line of lines of a front restriction whose cell and units are given. -/
theorem exists_lift_restrictLines (K : Fin n' → SimplexCategory) {W : SSet.{0}}
    {j : W ⟶ (NUpleSimplicialSpace.curry (n := n' + 0)
      (relHom (n := n' + (0 + 1)) ((frontRestrict F ((0 + 1) + 1)).map u)) _⦋1⦌).obj (op K)}
    {b : W ⟶ (NUpleSimplicialSpace.curry (n := n' + 0)
        (NUpleSimplicialSpace.curry (n := n' + (0 + 1)) ((frontRestrict F ((0 + 1) + 1)).obj U)
            _⦋1⦌) _⦋0⦌ ⊗
      NUpleSimplicialSpace.curry (n := n' + 0)
        (NUpleSimplicialSpace.curry (n := n' + (0 + 1)) ((frontRestrict F ((0 + 1) + 1)).obj U)
            _⦋1⦌) _⦋0⦌).obj (op K)}
    (hj : j ≫ (ends (n := n' + 0)
        (relHom (n := n' + (0 + 1)) ((frontRestrict F ((0 + 1) + 1)).map u))).app (op K) =
      b ≫ (((curryMap (n := n' + 0)
        (relUnit (n := n' + (0 + 1)) ((frontRestrict F ((0 + 1) + 1)).map u))).app (op ⦋0⦌)) ⊗ₘ
        ((curryMap (n := n' + 0)
        (relUnit (n := n' + (0 + 1)) ((frontRestrict F ((0 + 1) + 1)).map u))).app (op ⦋0⦌))).app
          (op K)) :
    ∃ hj' : (j ≫ (frontArrows F (0 + 1) u).app (op ((consFunctor (n' + 0)).obj (⦋1⦌, K))) :
          W ⟶ (NUpleSimplicialSpace.curry (n := n + 0) (relHom (n := n + (0 + 1)) u) _⦋1⦌).obj
            (op (F.obj K))) ≫
          (ends (n := n + 0) (relHom (n := n + (0 + 1)) u)).app (op (F.obj K)) =
        b ≫ (((curryMap (n := n + 0) (relUnit (n := n + (0 + 1)) u)).app (op ⦋0⦌)) ⊗ₘ
          ((curryMap (n := n + 0) (relUnit (n := n + (0 + 1)) u)).app (op ⦋0⦌))).app
            (op (F.obj K)),
      hoPullback.lift hj ≫ restrictLines F u K = hoPullback.lift hj' := by
  obtain ⟨w₁, hw₁⟩ := exists_lift_relHomMap (m := n' + 0)
    (𝟙 _) (frontArrows F (0 + 1) u) (relUnit_comp_frontArrows F (0 + 1) u) (op K) hj
  have e₂ := frontRestrict_ends F 0 (relHom (n := n + (0 + 1)) u) K
  obtain ⟨w₂, hw₂⟩ := exists_lift_map w₁ (𝟙 _) (𝟙 _) (𝟙 _) e₂
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have ej : (j ≫ ((curryMap (n := n' + 0) (frontArrows F (0 + 1) u)).app (op ⦋1⦌)).app (op K)) ≫ 𝟙
      _ =
      j ≫ (frontArrows F (0 + 1) u).app (op ((consFunctor (n' + 0)).obj (⦋1⦌, K))) :=
    Category.comp_id _
  let B := (NUpleSimplicialSpace.curry (n := n' + 0) (NUpleSimplicialSpace.curry
    (n := n' + (0 + 1)) ((frontRestrict F ((0 + 1) + 1)).obj U) _⦋1⦌) _⦋0⦌).obj (op K)
  have eb : (b ≫ (𝟙 B ⊗ₘ 𝟙 B)) ≫ 𝟙 (B ⊗ B) = b :=
    (Category.comp_id _).trans ((congrArg (b ≫ ·) (id_tensorHom_id B B)).trans (Category.comp_id _))
  refine ⟨(congrArg (· ≫ _) ej).symm.trans (w₂.trans (congrArg (· ≫ _) eb)), ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ frontArrowsZero F _ K) hw₁).trans
    (hw₂.trans (hoPullback.lift_congr _ ej eb)))

set_option maxHeartbeats 800000 in
/-- A line of lines of such a restriction whose cell and units are given. -/
theorem exists_lift_restrictLinesOfEq (K : Fin n' → SimplexCategory) {W : SSet.{0}}
    {j : W ⟶ (relHom (n := n' + (0 + 1)) (Functor.whiskerLeft G.op u)).obj
      (op ((consFunctor (n' + 0)).obj (⦋1⦌, K)))}
    {b : W ⟶ ((NUpleSimplicialSpace.curry (n := n' + (0 + 1)) (G.op ⋙ U) _⦋1⦌).obj
        (op ((consFunctor (n' + 0)).obj (⦋0⦌, K)))) ⊗
      ((NUpleSimplicialSpace.curry (n := n' + (0 + 1)) (G.op ⋙ U) _⦋1⦌).obj
        (op ((consFunctor (n' + 0)).obj (⦋0⦌, K))))}
    (hj : j ≫ (ends (n := n' + 0) (relHom (n := n' + (0 + 1)) (Functor.whiskerLeft G.op u))).app
        (op K) =
      b ≫ (((curryMap (n := n' + 0) (relUnit (n := n' + (0 + 1)) (Functor.whiskerLeft G.op u))).app
        (op ⦋0⦌)) ⊗ₘ ((curryMap (n := n' + 0)
          (relUnit (n := n' + (0 + 1)) (Functor.whiskerLeft G.op u))).app (op ⦋0⦌))).app (op K)) :
    ∃ (b' : W ⟶ _) (hj' : (j ≫ restrictLine F e u ((consFunctor (n' + 0)).obj (⦋1⦌, K))) ≫
          (ends (n := n + 0) (relHom (n := n + (0 + 1)) u)).app (op (F.obj K)) =
        b' ≫ (((curryMap (n := n + 0) (relUnit (n := n + (0 + 1)) u)).app (op ⦋0⦌)) ⊗ₘ
          ((curryMap (n := n + 0) (relUnit (n := n + (0 + 1)) u)).app (op ⦋0⦌))).app
            (op (F.obj K))),
      b' = b ≫ (eqToHom (source_obj_eq F e ⦋1⦌ ((consFunctor (n' + 0)).obj (⦋0⦌, K))) ⊗ₘ
          eqToHom (source_obj_eq F e ⦋1⦌ ((consFunctor (n' + 0)).obj (⦋0⦌, K)))) ∧
        hoPullback.lift hj ≫ restrictLinesOfEq F e u K = hoPullback.lift hj' := by
  subst e
  let B₀ := (NUpleSimplicialSpace.curry (n := n' + (0 + 1)) ((frontIndex F ((0 + 1) + 1)).op ⋙ U)
      _⦋1⦌).obj
    (op ((consFunctor (n' + 0)).obj (⦋0⦌, K)))
  obtain ⟨w, hw⟩ := exists_lift_restrictLines F u K hj
  have ej : j ≫ (frontArrows F (0 + 1) u).app (op ((consFunctor (n' + 0)).obj (⦋1⦌, K))) =
      j ≫ restrictLine F rfl u ((consFunctor (n' + 0)).obj (⦋1⦌, K)) :=
    congrArg (j ≫ ·) (Category.id_comp _).symm
  have eb : b = b ≫ (𝟙 B₀ ⊗ₘ 𝟙 B₀) :=
    ((congrArg (b ≫ ·) (id_tensorHom_id B₀ B₀)).trans (Category.comp_id _)).symm
  refine ⟨_, (congrArg (· ≫ _) ej).symm.trans (w.trans (congrArg (· ≫ _) eb)), rfl, ?_⟩
  exact (congrArg (hoPullback.lift hj ≫ ·) (Category.id_comp _)).trans
    (hw.trans (hoPullback.lift_congr _ ej eb))

set_option maxHeartbeats 800000 in
/-- The lines of a restriction as lines are the maps of their indices. -/
theorem restrictLine_eq_map (L : Fin (n' + (0 + 1)) → SimplexCategory)
    (h : ∀ a, G.obj ((consFunctor (n' + (0 + 1))).obj (a, L)) =
      (consFunctor (n + (0 + 1))).obj (a, (frontIndex F (0 + 1)).obj L))
    (k₁ : (ends (n := n' + (0 + 1)) (G.op ⋙ X)).app (op L) ≫
        (X.map (eqToHom (congrArg op (h ⦋0⦌))) ⊗ₘ X.map (eqToHom (congrArg op (h ⦋0⦌)))) =
      X.map (eqToHom (congrArg op (h ⦋1⦌))) ≫
        (ends (n := n + (0 + 1)) X).app (op ((frontIndex F (0 + 1)).obj L)))
    (k₂ : (((curryMap (n := n' + (0 + 1)) (Functor.whiskerLeft G.op u)).app (op ⦋0⦌)) ⊗ₘ
        ((curryMap (n := n' + (0 + 1)) (Functor.whiskerLeft G.op u)).app (op ⦋0⦌))).app (op L) ≫
        (X.map (eqToHom (congrArg op (h ⦋0⦌))) ⊗ₘ X.map (eqToHom (congrArg op (h ⦋0⦌)))) =
      (U.map (eqToHom (congrArg op (h ⦋0⦌))) ⊗ₘ U.map (eqToHom (congrArg op (h ⦋0⦌)))) ≫
        (((curryMap (n := n + (0 + 1)) u).app (op ⦋0⦌)) ⊗ₘ
          ((curryMap (n := n + (0 + 1)) u).app (op ⦋0⦌))).app
            (op ((frontIndex F (0 + 1)).obj L))) :
    restrictLine F e u L = hoPullback.map (X.map (eqToHom (congrArg op (h ⦋1⦌))))
      (U.map (eqToHom (congrArg op (h ⦋0⦌))) ⊗ₘ U.map (eqToHom (congrArg op (h ⦋0⦌))))
      (X.map (eqToHom (congrArg op (h ⦋0⦌))) ⊗ₘ X.map (eqToHom (congrArg op (h ⦋0⦌)))) k₁ k₂ := by
  subst e
  refine (Category.id_comp _).trans (hoPullback.map_congr (frontRestrict_ends F (0 + 1) X L)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_ ?_)
  · exact (X.map_id _).symm
  · exact (id_tensorHom_id _ _).symm.trans (congrArg₂ (· ⊗ₘ ·) (U.map_id _).symm (U.map_id _).symm)
  · exact (id_tensorHom_id _ _).symm.trans (congrArg₂ (· ⊗ₘ ·) (X.map_id _).symm (X.map_id _).symm)

/-- Points of equal homotopy fibre products with equal projections. -/
theorem lift_heq_lift {K A B C : SSet.{0}} {f f' : A ⟶ C} {g g' : B ⟶ C} {a : K ⟶ A} {b : K ⟶ B}
    (w : a ≫ f = b ≫ g) (w' : a ≫ f' = b ≫ g') (hf : f = f') (hg : g = g') :
    HEq (hoPullback.lift w) (hoPullback.lift w') := by
  subst hf hg; rfl

/-- Three identities, composed up to equalities of their ends, do not move a map. -/
theorem comp_ids_app_heq {J : Type} [Category J] {F F₁ F₂ F₃ : J ⥤ SSet.{0}} (h₁ : F = F₁)
    (h₂ : F₁ = F₂) (h₃ : F₂ = F₃) {a : F ⟶ F₁} {b : F₁ ⟶ F₂} {d : F₂ ⟶ F₃} (ha : HEq a (𝟙 F))
    (hb : HEq b (𝟙 F₁)) (hd : HEq d (𝟙 F₂)) {j : J} {W : SSet.{0}} (c : W ⟶ F.obj j) :
    HEq (c ≫ (a ≫ b ≫ d).app j) c := by
  subst h₁ h₂ h₃; cases ha; cases hb; cases hd; simp

/-- An identity, up to an equality of its ends, does not move a map. -/
theorem comp_heq_of_eq_id {A B W : SSet.{0}} (h : A = B) {t : A ⟶ B} (ht : HEq t (𝟙 A))
    (c : W ⟶ A) : HEq (c ≫ t) c := by
  subst h; cases ht; simp

/-- The closed cells are those of lines, one dimension down. -/
theorem relLooping_succ_eq (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + (k + 1))} (u : U ⟶
    X) :
    relLooping (k + 1) (n := n) u = relLooping k (relUnit (n := n + k) u) := rfl

/-- One step of the looping is an identity. -/
theorem loopingSucc_heq (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + (k + 1))} (u : U ⟶ X) :
    HEq (loopingSucc k u) (𝟙 (relLooping (k + 1) (n := n) u)) := by
  unfold loopingSucc; rfl

/-- The last step of the looping is an identity. -/
theorem loopingZero_heq {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + 0)} (u : U ⟶ X) :
    HEq (loopingZero u) (𝟙 (relLooping 0 (n := n) u)) := by
  unfold loopingZero; rfl

/-- Closed cells of dimension two are their lines of lines. -/
theorem comp_loopingLines_heq {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + ((0 + 1) + 1))}
    (u : U ⟶ X) {K : (Fin n → SimplexCategory)ᵒᵖ} {W : SSet.{0}}
    (c : W ⟶ (relLooping ((0 + 1) + 1) (n := n) u).obj K) :
    HEq (c ≫ (loopingLines (m := n) u).app K) c := by
  have h := comp_ids_app_heq (F := relLooping ((0 + 1) + 1) (n := n) u)
    (F₁ := relLooping (0 + 1) (n := n) (relUnit (n := n + (0 + 1)) u))
    (F₂ := relLooping 0 (n := n) (relUnit (n := n + 0) (relUnit (n := n + (0 + 1)) u)))
    (F₃ := relHom (n := n + 0) (relUnit (n := n + (0 + 1)) u))
    (a := loopingSucc (0 + 1) u) (b := loopingSucc 0 (relUnit (n := n + (0 + 1)) u))
    (d := loopingZero (relUnit (n := n + 0) (relUnit (n := n + (0 + 1)) u)))
    (relLooping_succ_eq _ u) (relLooping_succ_eq _ _) rfl
    (loopingSucc_heq _ u) (loopingSucc_heq _ _) (loopingZero_heq _) (j := K) c
  unfold loopingLines
  exact h

section

variable {U X : NUpleSimplicialSpace.{0} 2} (u : U ⟶ X)

/-- Composites with equal maps of diagrams, up to equalities of their ends. -/
theorem heq_comp_app {J : Type} [Category J] {F F' G G' : J ⥤ SSet.{0}} {t : F ⟶ G} {t' : F' ⟶ G'}
    (hF : F = F') (hG : G = G') (h : HEq t t') {j : J} {W : SSet.{0}} (c : W ⟶ F.obj j)
    (c' : W ⟶ F'.obj j) (hc : HEq c c') : HEq (c ≫ t.app j) (c' ≫ t'.app j) := by
  subst hF hG; cases h; cases hc; rfl

/-- Both forms of lines of lines are the same. -/
theorem loopingLines_heq : HEq (loopingLines (m := 0) u) (loopingTwo u) := by
  unfold loopingLines loopingTwo
  rfl

/-- The closed cells of both forms are the same. -/
theorem source_lines_eq : relLooping 2 (n := 0) u = relLooping ((0 + 1) + 1) (n := 0) u := rfl

/-- The lines of lines of both forms are the same. -/
theorem target_lines_eq :
    relHom (relUnit u) = relHom (n := 0 + 0) (relUnit (n := 0 + (0 + 1)) (u : U ⟶ X)) := rfl

set_option maxHeartbeats 400000 in
/-- Both forms of lines of lines move cells alike. -/
theorem comp_loopingTwo_heq_loopingLines {W : SSet.{0}}
    (c : W ⟶ (relLooping 2 (n := 0) u).obj (op (zeroIndex 0))) :
    HEq (c ≫ (loopingTwo u).app (op (zeroIndex 0)))
      (c ≫ (loopingLines (m := 0) u).app (op (zeroIndex 0))) := by
  have h := heq_comp_app (source_lines_eq u) (target_lines_eq u) (loopingLines_heq u).symm
    (j := op (zeroIndex 0)) c
  exact h c (HEq.refl c)

end

/-- Closed cells of dimension two are their loops of loops. -/
theorem comp_loopingTwo_heq {U X : NUpleSimplicialSpace.{0} 2} (u : U ⟶ X) {W : SSet.{0}}
    (c : W ⟶ (relLooping 2 (n := 0) u).obj (op (zeroIndex 0))) :
    HEq (c ≫ (loopingTwo u).app (op (zeroIndex 0))) c :=
  (comp_loopingTwo_heq_loopingLines u c).trans (comp_loopingLines_heq (n := 0) u (K := op
      (zeroIndex 0)) c)

/-- Closed cells of dimension two are lines of lines with their ends. -/
theorem comp_toRelTwo_heq {U X : NUpleSimplicialSpace.{0} 2} (u : U ⟶ X) {W : SSet.{0}}
    (c : W ⟶ (relLooping 2 (n := 0) u).obj (op (zeroIndex 0))) :
    HEq (c ≫ toRelTwo u) c := by
  have h : c ≫ toRelTwo u = (c ≫ (loopingTwo u).app (op (zeroIndex 0))) ≫ toLineEnds (relUnit u) :=
    (Category.assoc _ _ _).symm
  refine (heq_of_eq h).trans ((comp_heq_of_eq_id ?_ ?_ _).trans (comp_loopingTwo_heq u c))
  · rfl
  · unfold toLineEnds; rfl

section

variable {n n' : ℕ} (F : (Fin n' → SimplexCategory) ⥤ (Fin n → SimplexCategory))
  {G : (Fin (n' + ((0 + 1) + 1)) → SimplexCategory) ⥤
    (Fin (n + ((0 + 1) + 1)) → SimplexCategory)}
  (e : frontIndex F ((0 + 1) + 1) = G)

set_option maxHeartbeats 800000 in
/-- **Closed cells of a restriction of a diagram with strict ends**, as lines of lines. -/
theorem exists_lift_restrictClosedCells
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + ((0 + 1) + 1))) (K : Fin n' → SimplexCategory)
    {W : SSet.{0}}
    (c : W ⟶ (closedCells ((0 + 1) + 1) (n := n')
      (A ⋙ (Functor.whiskeringLeft _ _ _).obj G.op)).obj (op K))
    {j : W ⟶ (relHom (n := n' + (0 + 1))
      (Functor.whiskerLeft G.op (A.map (SegalGamma.unitHom (1 : ℕ))))).obj
      (op ((consFunctor (n' + 0)).obj (⦋1⦌, K)))}
    {b : W ⟶ ((NUpleSimplicialSpace.curry (n := n' + (0 + 1)) (G.op ⋙ A.obj (0 : ℕ)) _⦋1⦌).obj
        (op ((consFunctor (n' + 0)).obj (⦋0⦌, K)))) ⊗
      ((NUpleSimplicialSpace.curry (n := n' + (0 + 1)) (G.op ⋙ A.obj (0 : ℕ)) _⦋1⦌).obj
        (op ((consFunctor (n' + 0)).obj (⦋0⦌, K))))}
    (hj : j ≫ (ends (n := n' + 0) (relHom (n := n' + (0 + 1))
        (Functor.whiskerLeft G.op (A.map (SegalGamma.unitHom (1 : ℕ)))))).app (op K) =
      b ≫ (((curryMap (n := n' + 0) (relUnit (n := n' + (0 + 1))
        (Functor.whiskerLeft G.op (A.map (SegalGamma.unitHom (1 : ℕ)))))).app (op ⦋0⦌)) ⊗ₘ
        ((curryMap (n := n' + 0) (relUnit (n := n' + (0 + 1))
          (Functor.whiskerLeft G.op (A.map (SegalGamma.unitHom (1 : ℕ)))))).app
            (op ⦋0⦌))).app (op K))
    (hc : HEq c (hoPullback.lift hj)) :
    ∃ (b' : W ⟶ _) (hj' : (j ≫ restrictLine F e (A.map (SegalGamma.unitHom (1 : ℕ)))
            ((consFunctor (n' + 0)).obj (⦋1⦌, K))) ≫
          (ends (n := n + 0) (relHom (n := n + (0 + 1))
            (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op (F.obj K)) =
        b' ≫ (((curryMap (n := n + 0) (relUnit (n := n + (0 + 1))
            (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)) ⊗ₘ
          ((curryMap (n := n + 0) (relUnit (n := n + (0 + 1))
            (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))).app (op (F.obj K))),
      b' = b ≫ (eqToHom (source_obj_eq F e (U := A.obj (0 : ℕ)) ⦋1⦌
          ((consFunctor (n' + 0)).obj (⦋0⦌, K))) ⊗ₘ
          eqToHom (source_obj_eq F e (U := A.obj (0 : ℕ)) ⦋1⦌
            ((consFunctor (n' + 0)).obj (⦋0⦌, K)))) ∧
        c ≫ restrictClosedCells F e A rfl K rfl ≫ (loopingLines (m := n)
            (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op (F.obj K)) =
          hoPullback.lift hj' := by
  obtain ⟨b', hj', hb, h⟩ := exists_lift_restrictLinesOfEq F e
    (A.map (SegalGamma.unitHom (1 : ℕ))) K hj
  refine ⟨b', hj', hb, Eq.trans ?_ ((congrArg (c ≫ ·) (restrictCellsOfEq_lines F e
    (A.map (SegalGamma.unitHom (1 : ℕ))) K)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (eq_of_heq ((comp_loopingLines_heq _ c).trans hc))).trans h)))⟩
  exact congrArg (fun t ↦ c ≫ t ≫ (loopingLines (m := n)
    (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op (F.obj K)))
    ((Category.id_comp _).trans (Category.comp_id _))

end

section Truncation

/-- Appending a zero, at the indices of closed cells of dimension two. -/
abbrev truncationIndex : (Fin (0 + ((0 + 1) + 1)) → SimplexCategory) ⥤
    (Fin (1 + ((0 + 1) + 1)) → SimplexCategory) :=
  appendZeroFunctor 2 1

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + ((0 + 1) + 1)))

/-- The lines of a truncation among the lines of the diagram. -/
def truncationLine (a : SimplexCategory) :
    (relHom (n := 0 + (0 + 1)) (Functor.whiskerLeft truncationIndex.op
        (A.map (SegalGamma.unitHom (1 : ℕ))))).obj (op ((consFunctor (0 + 0)).obj (a, zeroIndex
            0))) ⟶
      (relHom (n := 1 + (0 + 1)) (A.map (SegalGamma.unitHom (1 : ℕ)))).obj
        (op ((frontIndex ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1))
          (0 + 1)).obj ((consFunctor (0 + 0)).obj (a, zeroIndex 0)))) :=
  restrictLine (n := 1) (n' := 0) ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1))
    (G := truncationIndex) frontIndex_appendZero (A.map (SegalGamma.unitHom (1 : ℕ)))
    ((consFunctor (0 + 0)).obj (a, zeroIndex 0))

/-- The units of a truncation among those of the diagram. -/
def truncationUnit :
    (NUpleSimplicialSpace.curry (n := 0 + (0 + 1)) (truncationIndex.op ⋙ A.obj (0 : ℕ))
        _⦋1⦌).obj (op ((consFunctor (0 + 0)).obj (⦋0⦌, zeroIndex 0))) ⟶
      (NUpleSimplicialSpace.curry (n := 1 + 0) (NUpleSimplicialSpace.curry (n := 1 + (0 + 1))
        (A.obj (0 : ℕ)) _⦋1⦌) _⦋0⦌).obj (op (zeroIndex 1)) :=
  eqToHom (source_obj_eq (n := 1) (n' := 0)
    ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1))
    (G := truncationIndex) frontIndex_appendZero (U := A.obj (0 : ℕ)) ⦋1⦌
    ((consFunctor (0 + 0)).obj (⦋0⦌, zeroIndex 0)))

set_option maxHeartbeats 2000000 in
/-- The closed cells of a truncation with strict ends at one unit are lines of lines of the
diagram with ends at its image. -/
theorem exists_truncationLine {W : SSet.{0}}
    (c : W ⟶ (closedCells ((0 + 1) + 1) (n := 0)
      (A ⋙ (Functor.whiskeringLeft _ _ _).obj truncationIndex.op)).obj (op (zeroIndex 0)))
    {x : W ⟶ (relHom (n := 0 + (0 + 1)) (Functor.whiskerLeft truncationIndex.op
        (A.map (SegalGamma.unitHom (1 : ℕ))))).obj
          (op ((consFunctor (0 + 0)).obj (⦋1⦌, zeroIndex 0)))}
    {w : ((NUpleSimplicialSpace.curry (n := 0 + (0 + 1))
      (truncationIndex.op ⋙ A.obj (0 : ℕ)) _⦋1⦌).obj
        (op ((consFunctor (0 + 0)).obj (⦋0⦌, zeroIndex 0)))) _⦋0⦌}
    (hx : x ≫ (ends (n := 0 + 0) (relHom (n := 0 + (0 + 1))
        (Functor.whiskerLeft truncationIndex.op
          (A.map (SegalGamma.unitHom (1 : ℕ)))))).app (op (zeroIndex 0)) =
      SSet.const (w, w) ≫ (((curryMap (n := 0 + 0) (relUnit (n := 0 + (0 + 1))
        (Functor.whiskerLeft truncationIndex.op
          (A.map (SegalGamma.unitHom (1 : ℕ)))))).app (op ⦋0⦌)) ⊗ₘ
        ((curryMap (n := 0 + 0) (relUnit (n := 0 + (0 + 1))
          (Functor.whiskerLeft truncationIndex.op
            (A.map (SegalGamma.unitHom (1 : ℕ)))))).app (op ⦋0⦌))).app (op (zeroIndex 0)))
    (hc : HEq c (hoPullback.lift hx)) :
    ∃ hb : (x ≫ truncationLine A ⦋1⦌) ≫ (ends (n := 1 + 0) (relHom (n := 1 + (0 + 1))
          (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op (((Functor.const (Fin 0 →
              SimplexCategory)).obj (zeroIndex 1)).obj (zeroIndex 0))) =
        SSet.const ((truncationUnit A).app (op ⦋0⦌) w, (truncationUnit A).app (op ⦋0⦌) w) ≫
          (((curryMap (n := 1 + 0) (relUnit (n := 1 + (0 + 1))
            (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)) ⊗ₘ
          ((curryMap (n := 1 + 0) (relUnit (n := 1 + (0 + 1))
            (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))).app (op (((Functor.const (Fin 0 →
                SimplexCategory)).obj (zeroIndex 1)).obj (zeroIndex 0))),
      c ≫ restrictClosedCells (k := (0 + 1) + 1) (n := 1) (n' := 0)
          ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1))
          (G := truncationIndex) frontIndex_appendZero A rfl (zeroIndex 0) rfl ≫
          (loopingLines (m := 1) (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op (((Functor.const
              (Fin 0 → SimplexCategory)).obj (zeroIndex 1)).obj (zeroIndex 0))) =
        hoPullback.lift hb := by
  obtain ⟨b, hb, rfl, h⟩ := exists_lift_restrictClosedCells (n := 1) (n' := 0)
    ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1)) (G := truncationIndex)
    frontIndex_appendZero A (zeroIndex 0) c hx hc
  exact ⟨hb.trans (congrArg (· ≫ _) (SSet.const_comp _ _)),
    h.trans (hoPullback.lift_congr _ rfl (SSet.const_comp _ _))⟩

set_option maxHeartbeats 6000000 in
/-- **Closed cells of a truncation with strict ends at one unit are lines of lines of the
diagram.** -/
theorem exists_truncationCells_lift {W : SSet.{0}}
    (c : W ⟶ (closedCells 2 (n := 0) (A ⋙ truncation 2 1)).obj (op (zeroIndex 0)))
    {x : W ⟶ (relHom ((A ⋙ truncation 2 1).map (SegalGamma.unitHom (1 : ℕ)))).obj
      (op (lineLevel ⦋1⦌))}
    {w : ((((A ⋙ truncation 2 1).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hx : x ≫ lineEnds ((A ⋙ truncation 2 1).map (SegalGamma.unitHom (1 : ℕ))) =
      SSet.const (w, w) ≫ ((relUnit ((A ⋙ truncation 2 1).map (SegalGamma.unitHom (1 : ℕ)))).app
          (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit ((A ⋙ truncation 2 1).map (SegalGamma.unitHom (1 : ℕ)))).app
          (op (lineLevel ⦋0⦌))))
    (hc : c ≫ toRelTwo ((A ⋙ truncation 2 1).map (SegalGamma.unitHom (1 : ℕ))) =
      hoPullback.lift hx) :
    ∃ hb : (x ≫ truncationLine A ⦋1⦌) ≫ (ends (n := 1 + 0) (relHom (n := 1 + (0 + 1))
          (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op (zeroIndex 1)) =
        SSet.const ((truncationUnit A).app (op ⦋0⦌) w, (truncationUnit A).app (op ⦋0⦌) w) ≫
          (((curryMap (n := 1 + 0) (relUnit (n := 1 + (0 + 1))
            (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)) ⊗ₘ
          ((curryMap (n := 1 + 0) (relUnit (n := 1 + (0 + 1))
            (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))).app (op (zeroIndex 1)),
      c ≫ truncationCells A rfl ≫
          (loopingLines (m := 1) (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op (zeroIndex 1)) =
        (hoPullback.lift hb : W ⟶ (relHom (n := 1 + 0) (relUnit (n := 1 + (0 + 1))
          (A.map (SegalGamma.unitHom (1 : ℕ))))).obj (op (zeroIndex 1))) := by
  have hx' : x ≫ (ends (n := 0 + 0) (relHom (n := 0 + (0 + 1))
        (Functor.whiskerLeft truncationIndex.op
          (A.map (SegalGamma.unitHom (1 : ℕ)))))).app (op (zeroIndex 0)) =
      SSet.const (w, w) ≫ (((curryMap (n := 0 + 0) (relUnit (n := 0 + (0 + 1))
        (Functor.whiskerLeft truncationIndex.op
          (A.map (SegalGamma.unitHom (1 : ℕ)))))).app (op ⦋0⦌)) ⊗ₘ
        ((curryMap (n := 0 + 0) (relUnit (n := 0 + (0 + 1))
          (Functor.whiskerLeft truncationIndex.op
            (A.map (SegalGamma.unitHom (1 : ℕ)))))).app (op ⦋0⦌))).app (op (zeroIndex 0)) := hx
  have p₁ := (comp_toRelTwo_heq ((A ⋙ truncation 2 1).map (SegalGamma.unitHom (1 : ℕ)))
      c).symm.trans
    (heq_of_eq hc)
  have p₂ := lift_heq_lift hx hx' rfl rfl
  have p₃ := p₁.trans p₂
  obtain ⟨hb, h⟩ := exists_truncationLine A c hx' p₃
  exact ⟨hb, h⟩

end Truncation

end FusionFieldTheory.CosliceTwo
