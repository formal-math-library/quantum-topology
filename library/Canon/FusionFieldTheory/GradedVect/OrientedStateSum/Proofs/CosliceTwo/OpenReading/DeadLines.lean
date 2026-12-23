/-
Lines whose cells factor through a zero object.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.InvertibleMoves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.TotalFibrant
import Canon.FusionFieldTheory.Framed.Proofs.Converse.FibreReflect

/-!
# Dead lines

A surface of length one is dead when its cell in the closed cells is null.  Two surfaces in one
component are the edges `1 2` and `0 3` of one surface of length three, lifted along the fibration
of these two edges from a degenerate one, so by the triangles they are dead together, whatever
their vertices.  So being dead is a property of the component of a line: a composite with a dead
part is dead, a degenerate line is dead only at a zero circle, and a change of label carries the
cell.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.IsDeadLine`: **dead surfaces of length one.**
* `FusionFieldTheory.CosliceTwo.SquareValues.isDeadLine_iff_of_π₀_eq`: **components.**
* `FusionFieldTheory.CosliceTwo.SquareValues.isDeadLine_degenerate_iff`: degenerate lines.
* `FusionFieldTheory.CosliceTwo.SquareValues.isDeadLine_label_iff`: **changes of label.**
* `FusionFieldTheory.CosliceTwo.SquareValues.IsDeadLine.of_triangle_line`: **composite lines.**
-/

open CategoryTheory CategoryTheory.Limits Bicategory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HigherCat.Bridge HomotopicalAlgebra
open CobordismLow.DimensionTwo.DualPart CobordismLow.Local
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open scoped CategoryTheory.Bicategory SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

open FusionFieldTheory.Handles (IsNullHom)

variable {Z : Canon.GammaSpace.{0} 3}

/-- A change of label on the arrows with ends at the images of one object carries values and
heads when the families of values and of heads do. -/
theorem isCarried_endsLabel {x₀ : ((levelsModel Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    {V : ∀ m : ℕ, SquareValues (endsDomain Z m (unitObject x₀ m))
      (closedSteps (Z := Z) m (unitStep y m))}
    {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    (hx : (((levelsFamily Z ⦋0⦌).map f).app (op (zeroIndex 2))).app (op ⦋0⦌) (unitObject x₀ m) =
      unitObject x₀ m')
    (h : chainsInto ◁ (endsFamily x₀).map f ≫ (V m').value =
        (V m).value ≫ (closedFamily y).map f ∧
      Functor.whiskerRight (Functor.whiskerLeft HigherCat.shiftUp.op
          (Functor.whiskerLeft firstLine.op ((closedFamily y).map f)))
        (tensorRight (Δ[1] : SSet.{0})) ≫ (V m').head =
        (V m).head ≫ Functor.whiskerLeft firstLine.op ((closedFamily y).map f)) :
    SquareValues.IsCarried (V m) (V m') (endsLabel f hx) (closedLabel f y) :=
  ⟨h.1, fun a ↦ NatTrans.congr_app h.2 a⟩

/-- The lines with both ends at one unit follow the changes of length. -/
theorem lineOfPairAt_map {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    {k₀ : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 0}
    {k : ∀ m : ℕ, 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) m}
    (hk : ∀ m : ℕ, k₀ ≫ familyTotalLabel T (SegalGamma.unitHom (m : ℕ)) ⦋0⦌ = k m) (m : ℕ)
    {a b : SimplexCategory} (c : a ⟶ b) :
    (pairsAt k m).map c.op ≫ lineOfPairAt hk m a =
      lineOfPairAt hk m b ≫ (relHom (familyLineUnit T m)).map (lineHom c).op := by
  refine (hoPullback.map_comp _ _ _
      ((lift (familyTotalEndAt T m 0) (familyTotalEndAt T m 1)).naturality c.op).symm
      ((lift (k m) (k m)).naturality c.op).symm _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _
      (((familyObj T).obj (m : SegalGamma)).ends.naturality (lineHom c).op).symm
      (((curryMap (familyLineUnit T m)).app (op ⦋0⦌) ⊗ₘ
        (curryMap (familyLineUnit T m)).app (op ⦋0⦌)).naturality (lineHom c).op).symm).symm)
  exact hoPullback.map_congr _ _
    ((Category.comp_id _).trans ((total_map m ⦋1⦌ c).trans (Category.id_comp _).symm))
    ((pair_map k₀ c).trans (congrArg (_ ≫ ·)
      (congrArg₂ (· ⊗ₘ ·) (total_map 0 ⦋0⦌ c) (total_map 0 ⦋0⦌ c))))
    ((Category.comp_id _).trans ((congrArg₂ (· ⊗ₘ ·) (total_map m ⦋0⦌ c)
      (total_map m ⦋0⦌ c)).trans (Category.id_comp _).symm))

/-- The lines of surfaces at a label follow the changes of length. -/
theorem surfaces_map_lineOfSurfaceAt (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) (m : ℕ)
    {a b : SimplexCategory} (c : a ⟶ b) :
    (surfaces Z m (unitPointAt z₀ m)).map c.op ≫ lineOfSurfaceAt z₀ m a =
      lineOfSurfaceAt z₀ m b ≫ (relHom (familyLineUnit (levels Z) m)).map (lineHom c).op :=
  lineOfPairAt_map (constantSimplex_unitPointAt z₀) m c

namespace SquareValues

variable {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) (closedSteps (Z := Z) m o))
  (hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) m o))))

/-- **Dead surfaces of length one.** -/
def IsDeadLine (φ : ((surfaces Z m z).obj (op ⦋1⦌)) _⦋0⦌) : Prop :=
  V.IsDead hW (surfaceData φ) 0 1 (by decide)

variable {V hW}

/-- An edge of a surface is dead exactly when the surface is at its vertices. -/
theorem isDeadLine_face_iff {N : ℕ} (θ : ⦋1⦌ ⟶ ⦋N⦌)
    (φ : ((surfaces Z m z).obj (op ⦋N⦌)) _⦋0⦌) :
    V.IsDeadLine hW (((surfaces Z m z).map θ.op).app (op ⦋0⦌) φ) ↔
      V.IsDead hW (surfaceData φ) (θ.toOrderHom 0) (θ.toOrderHom 1)
        (θ.toOrderHom.monotone (by decide)) := by
  unfold IsDeadLine
  rw [surfaceData_map]
  exact V.isDead_comap_iff θ 0 1 _

/-- **A degenerate line is dead exactly at a zero circle.** -/
theorem isDeadLine_degenerate_iff (p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌) :
    V.IsDeadLine hW (((surfaces Z m z).map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) p) ↔
      IsZero (V.circleHom (surfaceData p) hW 0) :=
  (isDeadLine_face_iff (SimplexCategory.σ (0 : Fin 1)) p).trans (V.isDead_self_iff 0)

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hV : MovesAtStart V)
  (hp : WhiskersNull (MarkedBicat hW))

include hZ hV hp in
/-- **A surface with a dead short edge has a dead long one.** -/
theorem isDead_trans {N : ℕ} {D : RectangleData (endsDomain Z m (totalPoint Z m z)) ⦋N⦌}
    {i j l : Fin (N + 1)} {hij : i ≤ j} {hjl : j ≤ l}
    (h : V.IsDead hW D i j hij ∨ V.IsDead hW D j l hjl) :
    V.IsDead hW D i l (hij.trans hjl) :=
  have := V.isIso_moveSide hZ hV hW D j l i j hjl hij le_rfl
  IsDead.triangle V hp h

variable (hT : ∀ n, IsTarget ((levels Z).obj n))

include hZ hV hp hT in
/-- The surfaces at the two ends of a path: the second is dead when the first is. -/
theorem IsDeadLine.of_path (γ : Δ[1] ⟶ (surfaces Z m z).obj (op ⦋1⦌))
    {x y : ((surfaces Z m z).obj (op ⦋1⦌)) _⦋0⦌} (i j : Fin 2)
    (hx : intervalVertex i ≫ γ = SSet.const x) (hy : intervalVertex j ≫ γ = SSet.const y)
    (h : V.IsDeadLine hW x) : V.IsDeadLine hW y := by
  let S := surfaces Z m z
  let c : Fin 2 → (⦋1⦌ ⟶ ⦋3⦌) :=
    ![SimplexCategory.mkOfLe 1 2 (by decide), SimplexCategory.mkOfLe 0 3 (by decide)]
  let r : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨![0, 0, 1, 1], by decide⟩
  have hr : ∀ e, c e ≫ r = 𝟙 ⦋1⦌ := fun e ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun v ↦ by fin_cases e <;> fin_cases v <;> rfl))
  have : ∀ e, IsSplitMono (c e) := fun e ↦ IsSplitMono.mk' ⟨r, hr e⟩
  have : Fibration (lift (S.map (c 0).op) (S.map (c 1).op)) :=
    fibration_lift_surfaces_maps hT z c (by decide)
  let T₀ := (S.map r.op).app (op ⦋0⦌) x
  have hT₀ : ∀ e, (S.map (c e).op).app (op ⦋0⦌) T₀ = x := fun e ↦ by
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌) x) (S.map_comp r.op (c e).op)).symm.trans ?_
    rw [← op_comp, hr e, op_id, S.map_id]
    rfl
  have hstart : intervalVertex i ≫ lift (SSet.const x) γ =
      SSet.const ((lift (S.map (c 0).op) (S.map (c 1).op)).app (op ⦋0⦌) T₀) := by
    rw [CartesianMonoidalCategory.comp_lift, SSet.comp_const, hx, ← SSet.const_comp,
      CartesianMonoidalCategory.comp_lift, SSet.const_comp, SSet.const_comp, hT₀, hT₀]
  obtain ⟨ρ, hρ, -⟩ := Converse.exists_path_lift (lift (S.map (c 0).op) (S.map (c 1).op)) i
    (lift (SSet.const x) γ) T₀ hstart
  let T := SSet.yonedaEquiv (intervalVertex j ≫ ρ)
  have hTe : SSet.const T = intervalVertex j ≫ ρ := (eq_const_yonedaEquiv _).symm
  have hend : SSet.const ((lift (S.map (c 0).op) (S.map (c 1).op)).app (op ⦋0⦌) T) =
      lift (SSet.const x) (SSet.const y : Δ[0] ⟶ S.obj (op ⦋1⦌)) := by
    rw [← SSet.const_comp, hTe, Category.assoc, hρ, CartesianMonoidalCategory.comp_lift,
      SSet.comp_const, hy]
  have h₀ := eq_of_const_eq ((SSet.const_comp _ _).symm.trans
    ((congrArg (· ≫ CartesianMonoidalCategory.fst _ _) hend).trans
      (CartesianMonoidalCategory.lift_fst _ _)))
  have h₁ := eq_of_const_eq ((SSet.const_comp _ _).symm.trans
    ((congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hend).trans
      (CartesianMonoidalCategory.lift_snd _ _)))
  have d₁₂ : V.IsDead hW (surfaceData T) 1 2 (by decide) :=
    (isDeadLine_face_iff (c 0) T).1 ((congrArg (V.IsDeadLine hW) h₀).mpr h)
  have d₁₃ : V.IsDead hW (surfaceData T) 1 3 (by decide) :=
    isDead_trans hZ hV hp (hjl := (by decide : (2 : Fin 4) ≤ 3)) (Or.inl d₁₂)
  have d₀₃ : V.IsDead hW (surfaceData T) 0 3 (by decide) :=
    isDead_trans hZ hV hp (hij := (by decide : (0 : Fin 4) ≤ 1)) (Or.inr d₁₃)
  exact (congrArg (V.IsDeadLine hW) h₁).mp ((isDeadLine_face_iff (c 1) T).2 d₀₃)

include hZ hV hp hT in
/-- **Surfaces of one component are dead together**, whatever their vertices. -/
theorem isDeadLine_iff_of_π₀_eq {x y : ((surfaces Z m z).obj (op ⦋1⦌)) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : V.IsDeadLine hW x ↔ V.IsDeadLine hW y := by
  replace h := (SSet.π₀.mk_eq_mk_iff x y).1 h
  induction h with
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y w _ _ ih ih' => exact ih.trans ih'
  | rel x y hxy =>
    obtain ⟨e⟩ := hxy
    exact ⟨IsDeadLine.of_path hZ hV hp hT (SSet.yonedaEquiv.symm e.edge) 0 1
        (intervalVertex_zero_comp_edge e) (intervalVertex_one_comp_edge e),
      IsDeadLine.of_path hZ hV hp hT (SSet.yonedaEquiv.symm e.edge) 1 0
        (intervalVertex_one_comp_edge e) (intervalVertex_zero_comp_edge e)⟩

include hZ hV hp hT in
/-- **Circles of one component are zero together.** -/
theorem isZero_circleHom_iff_of_π₀_eq {p q : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    IsZero (V.circleHom (surfaceData p) hW 0) ↔ IsZero (V.circleHom (surfaceData q) hW 0) := by
  rw [← isDeadLine_degenerate_iff, ← isDeadLine_degenerate_iff]
  exact isDeadLine_iff_of_π₀_eq hZ hV hp hT (π₀_mk_app_eq _ h)

omit hV hp

/-- **A change of label carries dead lines**: the image of a surface is dead exactly when the
image of its cell is null. -/
theorem isDeadLine_label_iff {m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    {z' : ((levelsTotal Z m' ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    (hz : ((levelsTotalLabel f ⦋0⦌).app (op ⦋0⦌)).app (op ⦋0⦌) z = z')
    {o' : ((stepCells Z m' ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    {V' : SquareValues (endsDomain Z m' (totalPoint Z m' z')) (closedSteps (Z := Z) m' o')}
    {ψ : closedSteps (Z := Z) m o ⟶ closedSteps m' o'}
    {hr : ∀ a, IsSegalSpace ((stepSpace (closedSteps (Z := Z) m o)).obj a)}
    {hc : ∀ b, IsSegalSpace (stepSpace (closedSteps (Z := Z) m o) ⋙ (evaluation _ _).obj b)}
    {hr' : ∀ a, IsSegalSpace ((stepSpace (closedSteps (Z := Z) m' o')).obj a)}
    {hc' : ∀ b, IsSegalSpace (stepSpace (closedSteps (Z := Z) m' o') ⋙ (evaluation _ _).obj b)}
    (h : IsCarried V V' (endsLabel f (levelsFamily_map_totalPoint f hz)) ψ)
    (φ : ((surfaces Z m z).obj (op ⦋1⦌)) _⦋0⦌) :
    V'.IsDeadLine (isMarked_pinned hr' hc')
        (((surfacesLabel f hz).app (op ⦋1⦌)).app (op ⦋0⦌) φ) ↔
      IsNullHom ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map₂
        (V.surfaceHom (surfaceData φ) (isMarked_pinned hr hc) 0 1 (by decide))) := by
  unfold IsDeadLine
  rw [surfaceData_surfacesLabel f hz φ]
  exact V.isDead_map_iff h _ 0 1 _

section Lines

variable {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {U : SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m o)}

/-- Surfaces with lines in one component are in one component. -/
theorem π₀_mk_eq_of_line (a : SimplexCategory)
    {φ φ' : ((surfaces Z m (unitPointAt z₀ m)).obj (op a)) _⦋0⦌}
    (hT : ∀ n, IsTarget ((levels Z).obj n))
    (h : SSet.π₀.mk ((lineOfSurfaceAt z₀ m a).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((lineOfSurfaceAt z₀ m a).app (op ⦋0⦌) φ')) :
    SSet.π₀.mk φ = SSet.π₀.mk φ' :=
  (isWeakEquivalence_lineOfPairAt (constantSimplex_unitPointAt z₀) hT m a).bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm))

/-- The line of a face of a surface is the face of a line in the component of its line. -/
theorem π₀_mk_line_face {a b : SimplexCategory} (θ : b ⟶ a)
    {Φ : ((surfaces Z m (unitPointAt z₀ m)).obj (op a)) _⦋0⦌}
    {ℓ : ((relHom (familyLineUnit (levels Z) m)).obj (op (lineLevel a))) _⦋0⦌}
    (h : SSet.π₀.mk ((lineOfSurfaceAt z₀ m a).app (op ⦋0⦌) Φ) = SSet.π₀.mk ℓ) :
    SSet.π₀.mk (((relHom (familyLineUnit (levels Z) m)).map (lineHom θ).op).app (op ⦋0⦌) ℓ) =
      SSet.π₀.mk ((lineOfSurfaceAt z₀ m b).app (op ⦋0⦌)
        (((surfaces Z m (unitPointAt z₀ m)).map θ.op).app (op ⦋0⦌) Φ)) :=
  by
  let L := (relHom (familyLineUnit (levels Z) m)).map (lineHom θ).op
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (surfaces_map_lineOfSurfaceAt z₀ m θ) (op ⦋0⦌)) Φ
  exact (π₀_mk_app_eq L h.symm).trans (congrArg SSet.π₀.mk e.symm)

/-- A line has a surface in its component. -/
theorem exists_π₀_mk_line (a : SimplexCategory) (hT : ∀ n, IsTarget ((levels Z).obj n))
    (ℓ : ((relHom (familyLineUnit (levels Z) m)).obj (op (lineLevel a))) _⦋0⦌) :
    ∃ Φ : ((surfaces Z m (unitPointAt z₀ m)).obj (op a)) _⦋0⦌,
      SSet.π₀.mk ((lineOfSurfaceAt z₀ m a).app (op ⦋0⦌) Φ) = SSet.π₀.mk ℓ := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_lineOfPairAt (constantSimplex_unitPointAt z₀) hT m
    a).bijective_mapπ₀.2 (SSet.π₀.mk ℓ)
  obtain ⟨Φ, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨Φ, (SSet.mapπ₀_mk _ _).symm.trans hc⟩

variable (hU : MovesAtStart U)

include hZ hU hp hT in
/-- **A composite line with a dead part is dead.** -/
theorem IsDeadLine.of_triangle_line
    (ℓ : ((relHom (familyLineUnit (levels Z) m)).obj (op (lineLevel ⦋2⦌))) _⦋0⦌)
    (φ : Fin 3 → ((surfaces Z m (unitPointAt z₀ m)).obj (op ⦋1⦌)) _⦋0⦌)
    (hφ : ∀ e : Fin 3, SSet.π₀.mk ((lineOfSurfaceAt z₀ m ⦋1⦌).app (op ⦋0⦌) (φ e)) =
      SSet.π₀.mk (((relHom (familyLineUnit (levels Z) m)).map
        (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ e)).op).app (op ⦋0⦌) ℓ))
    (h : U.IsDeadLine hW (φ 2) ∨ U.IsDeadLine hW (φ 0)) : U.IsDeadLine hW (φ 1) := by
  obtain ⟨Φ, hΦ⟩ := exists_π₀_mk_line (z₀ := z₀) ⦋2⦌ hT ℓ
  let θ : Fin 3 → (⦋1⦌ ⟶ ⦋2⦌) := fun e ↦ SimplexCategory.δ e
  have key : ∀ e : Fin 3, U.IsDeadLine hW (φ e) ↔ U.IsDead hW (surfaceData Φ)
      ((θ e).toOrderHom 0) ((θ e).toOrderHom 1) ((θ e).toOrderHom.monotone (by decide)) := fun e ↦
    (isDeadLine_iff_of_π₀_eq (hW := hW) hZ hU hp hT (π₀_mk_eq_of_line ⦋1⦌ hT
      ((hφ e).trans (π₀_mk_line_face (a := ⦋2⦌) (θ e) hΦ)))).trans (isDeadLine_face_iff (θ e) Φ)
  refine (key 1).2 (isDead_trans hZ hU hp (i := (0 : Fin 3)) (j := (1 : Fin 3))
    (l := (2 : Fin 3)) (hij := by decide) (hjl := by decide) ?_)
  exact h.imp (key 2).1 (key 0).1

end Lines

end SquareValues

end FusionFieldTheory.CosliceTwo
