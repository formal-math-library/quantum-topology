/-
The lines of surfaces in the base, as moved lines of the part of the target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ColourlessLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineCells
import Canon.Lemmas.HigherCat.EvaluationArrows

/-!
# Values of the lines of surfaces in the base

A part `D` of a target `A` maps by a weak equivalence to the first two directions of `GZ`, and the
base of `GZ` maps back to the model of the truncation of `D`.  When a theory in the two-level lax
coslice lies below, in the model of the truncation of `A`, over a theory in that truncation, the
line in the base of the surface of a cell is, up to homotopy, a moved line of `D` whose cell lies
in `A` in the component of the value of the second theory at the cell.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.gammaLineEdge`: the cell of a line.
* `FusionFieldTheory.CosliceTwo.exists_baseLineValue`: **lines of surfaces in the base.**
* `FusionFieldTheory.CosliceTwo.exists_baseLineValue_forget`: the same for a theory which forgets
  a structure.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Extension (modelUnit modelHom)
open FusionFieldTheory.Stabilise
open CobordismLow.Local (IsTarget model)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The cell of a line with ends at units. -/
abbrev gammaLineEdge (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)) (a : SimplexCategory) :
    (relHom (gammaUnit A)).obj (op (lineLevel a)) ⟶ lengthCells A a :=
  hoPullback.fst _ _

/-- The cell of the line of a cell is the cell. -/
theorem gammaLineEdge_lineCell {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    {a : SimplexCategory}
    (q : (lengthCells A a) _⦋0⦌) (h : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q) :
    (gammaLineEdge A a).app (op ⦋0⦌) (lineCell A q h) = q :=
  hoPullback.fst_app_vertex _ _ (h.ends_app_eq_tensorHom _)

/-- Homotopic maps to a Kan complex send a point to one component. -/
theorem π₀_mk_app_eq_of_homotopic {W K : SSet.{0}} [SSet.KanComplex K] {f g : W ⟶ K}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) (x : W _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) x) = SSet.π₀.mk (g.app (op ⦋0⦌) x) := by
  obtain ⟨G⟩ := nonempty_homotopy_of_homotopyClass_mk_eq h
  exact ((congrArg (fun t ↦ SSet.π₀.mk (t.app (op ⦋0⦌) x)) G.h₀).symm.trans
    (π₀_mk_app_ι₀_eq_ι₁ G.h x)).trans (congrArg (fun t ↦ SSet.π₀.mk (t.app (op ⦋0⦌) x)) G.h₁)

/-- The values of a theory restricted along a composite are those of its restriction at images. -/
theorem evalAt_truncationPrecomp_comp {n : ℕ} {P Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {P₃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (p : P ⟶ Q)
    (s : Q ⟶ P₃ ⋙ truncation n 1) (Z : (symmMonoidalFun P₃ A).Obj)
    (L : (Fin n → SimplexCategory)ᵒᵖ) (q : ((P.obj (1 : ℕ)).obj L) _⦋0⦌) :
    (symmMonoidalFun.evalAt (A ⋙ truncation n 1) L q).app (op ⦋0⦌)
        ((truncationPrecomp (p ≫ s) A).app (op ⦋0⦌) Z) =
      (symmMonoidalFun.evalAt (A ⋙ truncation n 1) L
        (((p.app (1 : ℕ)).app L).app (op ⦋0⦌) q)).app (op ⦋0⦌)
          ((truncationPrecomp s A).app (op ⦋0⦌) Z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
      (truncationPrecomp_evalAt (p ≫ s) A L q) (op ⦋0⦌)) Z).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (truncationPrecomp_evalAt s A L
      (((p.app (1 : ℕ)).app L).app (op ⦋0⦌) q)) (op ⦋0⦌)) Z).symm

/-- The cell of an image of a line is the image of its cell. -/
theorem gammaLineEdge_gammaLinesMap {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (φ : A ⟶ A') (a : SimplexCategory)
    (y : ((relHom (gammaUnit A)).obj (op (lineLevel a))) _⦋0⦌) :
    (gammaLineEdge A' a).app (op ⦋0⦌) ((gammaLinesMap φ (op (lineLevel a))).app (op ⦋0⦌) y) =
      ((φ.app ((1 : ℕ) : SegalGamma)).app (op (loopIndex 1 (n := 1) (lineLevel a)))).app (op ⦋0⦌)
        ((gammaLineEdge A a).app (op ⦋0⦌) y) := by
  have h : gammaLinesMap φ (op (lineLevel a)) ≫ gammaLineEdge A' a =
      gammaLineEdge A a ≫
        (φ.app ((1 : ℕ) : SegalGamma)).app (op (loopIndex 1 (n := 1) (lineLevel a))) := by
    unfold gammaLinesMap gammaLineEdge
    dsimp only [relHomMap, hoPullbackFunctor.map]
    exact hoPullback.map_fst _ _ _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y

section Chase

variable {P L Bse M Dt At : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}

/-- A line below the line of a value, moved from a part by an equivalence, has its cell in the
component of the value below. -/
theorem exists_line_of_below (kD : ∀ (m : SegalGamma) K, SSet.KanComplex ((Dt.obj m).obj K))
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((Bse.obj m).obj K)) (p : L ⟶ Bse) {ψ : Dt ⟶ Bse}
    (hψ : ∀ m K, HigherCat.IsWeakEquivalence ((ψ.app m).app K)) {r : Bse ⟶ M} {η : Dt ⟶ At}
    {μ : At ⟶ M} (hμ : ∀ m K, HigherCat.IsWeakEquivalence ((μ.app m).app K))
    (hsq : ψ ≫ r = η ≫ μ) (T : (symmMonoidalFun P L).Obj) (Zp : (symmMonoidalFun P At).Obj)
    (hT : SSet.π₀.mk (X := (symmMonoidalFun P M).core)
        (symmMonoidalFun.postcompObj (p ≫ r) T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj μ Zp))
    {a : SimplexCategory} (q : (lengthCells P a) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) P (lineLevel a) q)
    (v : ((relHom (gammaUnit L)).obj (op (lineLevel a))) _⦋0⦌)
    (hv : SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.resolutionUnit (n := 0 + 2) L)
        (op (lineLevel a))).app (op ⦋0⦌) v) =
      SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel a))).app (op ⦋0⦌)
        (lineCell P q h))) :
    ∃ y : ((relHom (gammaUnit Dt)).obj (op (lineLevel a))) _⦋0⦌,
      SSet.π₀.mk ((gammaLinesMap p (op (lineLevel a))).app (op ⦋0⦌) v) =
        SSet.π₀.mk ((gammaLinesMap ψ (op (lineLevel a))).app (op ⦋0⦌) y) ∧
      SSet.π₀.mk (((η.app ((1 : ℕ) : SegalGamma)).app
          (op (loopIndex 1 (n := 1) (lineLevel a)))).app (op ⦋0⦌)
            ((gammaLineEdge Dt a).app (op ⦋0⦌) y)) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt At (op (loopIndex 1 (n := 1) (lineLevel a))) q).app
          (op ⦋0⦌) Zp) := by
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op (lineLevel a)
  let L' : (Fin (0 + 2) → SimplexCategory)ᵒᵖ := op (loopIndex 1 (n := 1) (lineLevel a))
  let R := symmMonoidalFun.resolutionUnit (n := 0 + 2) M
  obtain ⟨c, hc⟩ := (isWeakEquivalence_gammaLinesMap ψ kD kB hψ K).bijective_mapπ₀.2
    (SSet.π₀.mk ((gammaLinesMap p K).app (op ⦋0⦌) v))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨y, hc.symm, ?_⟩
  have e₁ : p ≫ r ≫ R = symmMonoidalFun.resolutionUnit L ≫ resolutionMap (p ≫ r) := by
    rw [resolutionUnit_comp_resolutionMap, Category.assoc]
  have e₂ : ψ ≫ r ≫ R = η ≫ μ ≫ R := by rw [reassoc_of% hsq]
  have hl : SSet.π₀.mk ((gammaLinesMap (η ≫ μ ≫ R) K).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.strictify (symmMonoidalFun.postcompObj μ Zp))
        K).app (op ⦋0⦌) (lineCell P q h)) := by
    rw [← e₂, gammaLinesMap_comp]
    refine (π₀_mk_app_eq (gammaLinesMap (r ≫ R) K) hc).trans ?_
    refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((gammaLinesMap_comp _ _ K).symm.trans ((congrArg (gammaLinesMap · K) e₁).trans
        (gammaLinesMap_comp _ _ K))) (op ⦋0⦌)) v)).trans ?_
    refine (π₀_mk_app_eq (gammaLinesMap (resolutionMap (p ≫ r)) K) hv).trans ?_
    refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((gammaLinesMap_comp _ _ K).symm.trans (congrArg (gammaLinesMap · K)
        (strictify_postcompObj (p ≫ r) T).symm)) (op ⦋0⦌)) (lineCell P q h))).trans ?_
    have := kanComplex_gammaLines
      (fun m K' ↦ symmMonoidalFun.kanComplex_resolution_obj_obj M m K') K
    exact π₀_mk_app_eq_of_homotopic (mk_gammaLinesMap_strictify_eq hT K) _
  have hl' := π₀_mk_app_eq
    (gammaLineEdge (symmMonoidalFun.resolution (n := 0 + 2) M) a) hl
  rw [gammaLineEdge_gammaLinesMap, gammaLineEdge_gammaLinesMap, gammaLineEdge_lineCell] at hl'
  refine ((hμ _ _).comp
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app M _ L')).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine (hl'.trans (symmMonoidalFun.π₀_mk_strictify _ _ L' q)).trans ?_
  exact congrArg (fun t ↦ SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit (n := 0 + 2) M).app
    ((1 : ℕ) : SegalGamma)).app L').app (op ⦋0⦌) t))
      (symmMonoidalFun.evalAt_postcompObj (g := μ) (Z := Zp) (k := L') (p := q))

end Chase

variable {GZ : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal GZ 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  (hB : ∀ n, IsTarget ((baseFamily (firstTwo.obj GZ)).obj n))
  (hF : IsTarget (firstTwo.obj GZ))
  {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (kD : ∀ (m : SegalGamma) K, SSet.KanComplex (((D ⋙ truncation 2 1).obj m).obj K))
  {ι : D ⟶ A} (Φ : D ⟶ ofGammaSpace GZ)
  (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
  {r : doubleBase (firstTwo.obj GZ) ⟶ Functor.curry.obj (model (D ⋙ truncation 2 1))}
  (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj GZ) ≫ r =
    modelUnit (D ⋙ truncation 2 1))
  {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  (T : (symmMonoidalFun P (familyObj (levels GZ))).Obj)
  (g : lineDiagram (gammaUnit P) ⟶ surfaces GZ 1 (totalUnitPoint z₀))
  (hg : ∀ {W : SSet.{0}} (a : SimplexCategory)
      (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel a))),
    HomotopyClass.mk (((x ≫ g.app (op a)) ≫ lineOfSurface z₀ a) ≫
        (relHomMap (u := familyObjUnit (levels GZ))
          (u' := gammaUnit (symmMonoidalFun.resolution (n := 0 + 2) (familyObj (levels GZ))))
          ((symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels GZ))).app
            ((0 : ℕ) : SegalGamma))
          ((symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels GZ))).app
            ((1 : ℕ) : SegalGamma))
          ((symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels GZ))).naturality
            _)).app (op (lineLevel a))) =
      HomotopyClass.mk (x ≫ gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel a))))

include hB hF kD hΦ hr hg in
/-- **Lines of surfaces in the base**: the line in the base of the surface of a cell is homotopic
to a moved line of the part, whose cell lies in the component of the value at the cell. -/
theorem exists_baseLineValue (Zp : (symmMonoidalFun P (A ⋙ truncation 2 1)).Obj)
    (hT : SSet.π₀.mk (X := (symmMonoidalFun P
          (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
        (symmMonoidalFun.postcompObj
          ((forget GZ ≫ r) ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1)) Zp))
    {a : SimplexCategory} (q : (lengthCells P a) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) P (lineLevel a) q) :
    ∃ y : ((relHom (gammaUnit (D ⋙ truncation 2 1))).obj (op (lineLevel a))) _⦋0⦌,
      SSet.π₀.mk ((lineOfSurface z₀ a ≫
          (relHomMap ((familyObjMap (levelsBase GZ)).app ((0 : ℕ) : SegalGamma))
            ((familyObjMap (levelsBase GZ)).app ((1 : ℕ) : SegalGamma))
            ((familyObjMap (levelsBase GZ)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
              (op (lineLevel a))).app (op ⦋0⦌)
            ((g.app (op a)).app (op ⦋0⦌) (lineCell P q h))) =
        SSet.π₀.mk (((relHomMap ((doubleUnit (firstTwo.obj GZ)).app ((0 : ℕ) : SegalGamma))
          ((doubleUnit (firstTwo.obj GZ)).app ((1 : ℕ) : SegalGamma))
          ((doubleUnit (firstTwo.obj GZ)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel a))).app (op ⦋0⦌)
              ((gammaLinesMap (Functor.whiskerRight Φ (truncation 2 1))
                (op (lineLevel a))).app (op ⦋0⦌) y)) ∧
      SSet.π₀.mk ((((Functor.whiskerRight ι (truncation 2 1)).app ((1 : ℕ) : SegalGamma)).app
          (op (loopIndex 1 (n := 1) (lineLevel a)))).app (op ⦋0⦌)
            ((gammaLineEdge (D ⋙ truncation 2 1) a).app (op ⦋0⦌) y)) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
          (op (loopIndex 1 (n := 1) (lineLevel a))) q).app (op ⦋0⦌) Zp) := by
  let v := (lineOfSurface z₀ a).app (op ⦋0⦌) ((g.app (op a)).app (op ⦋0⦌) (lineCell P q h))
  have hv : SSet.π₀.mk ((gammaLinesMap
        (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels GZ)))
          (op (lineLevel a))).app (op ⦋0⦌) v) =
      SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel a))).app (op ⦋0⦌)
        (lineCell P q h)) :=
    by
    have := kanComplex_gammaLines (fun m K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj
      (n := 0 + 2) (familyObj (levels GZ)) m K) (op (lineLevel a))
    have hℓ := π₀_mk_app_eq_of_homotopic (hg a (SSet.const (lineCell P q h) : Δ[0] ⟶ _))
      (SSet.yonedaEquiv (𝟙 Δ[0]))
    rw [SSet.const_comp, SSet.const_comp, SSet.const_comp, SSet.const_comp, const_app_vertex,
      const_app_vertex] at hℓ
    exact hℓ
  obtain ⟨y, hy, hy'⟩ := exists_line_of_below kD
    (fun _ _ ↦ Codiagonal.kanComplex_obj (hB _) _) (forget GZ)
    (ψ := Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj GZ))
    (fun m K ↦ (hΦ m _).comp (isWeakEquivalence_doubleUnit hF m K))
    (r := r ≫ modelHom (Functor.whiskerRight ι (truncation 2 1)))
    (η := Functor.whiskerRight ι (truncation 2 1)) (μ := modelUnit (A ⋙ truncation 2 1))
    (fun m K ↦ Extension.isWeakEquivalence_modelUnit _ m K)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans
        (Extension.modelUnit_naturality _)))))
    T Zp ((congrArg (fun t ↦ SSet.π₀.mk (symmMonoidalFun.postcompObj t T))
      (Category.assoc _ _ _)).symm.trans hT) q h v hv
  exact ⟨y, hy.trans (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (gammaLinesMap_comp _ _ _) (op ⦋0⦌)) y)), hy'⟩

include hB hF kD hΦ hr hg in
/-- Lines of surfaces of a theory which forgets a structure take the values of the theory
without it. -/
theorem exists_baseLineValue_forget {Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    {P₃ : SegalGamma ⥤ NUpleSimplicialSpace.{0} (2 + 1)} {p : P ⟶ Q}
    {s : Q ⟶ P₃ ⋙ truncation 2 1} {T₃ : P ⟶ P₃ ⋙ truncation 2 1} (hp : p ≫ s = T₃)
    (Z : (symmMonoidalFun P₃ A).Obj)
    (hT : SSet.π₀.mk (X := (symmMonoidalFun P
          (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
        (symmMonoidalFun.postcompObj
          ((forget GZ ≫ r) ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
        ((Stabilise.truncationPrecomp T₃ A).app (op ⦋0⦌) Z)))
    {a : SimplexCategory} (q : (lengthCells P a) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) P (lineLevel a) q) :
    ∃ y : ((relHom (gammaUnit (D ⋙ truncation 2 1))).obj (op (lineLevel a))) _⦋0⦌,
      SSet.π₀.mk ((lineOfSurface z₀ a ≫
          (relHomMap ((familyObjMap (levelsBase GZ)).app ((0 : ℕ) : SegalGamma))
            ((familyObjMap (levelsBase GZ)).app ((1 : ℕ) : SegalGamma))
            ((familyObjMap (levelsBase GZ)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
              (op (lineLevel a))).app (op ⦋0⦌)
            ((g.app (op a)).app (op ⦋0⦌) (lineCell P q h))) =
        SSet.π₀.mk (((relHomMap ((doubleUnit (firstTwo.obj GZ)).app ((0 : ℕ) : SegalGamma))
          ((doubleUnit (firstTwo.obj GZ)).app ((1 : ℕ) : SegalGamma))
          ((doubleUnit (firstTwo.obj GZ)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel a))).app (op ⦋0⦌)
              ((gammaLinesMap (Functor.whiskerRight Φ (truncation 2 1))
                (op (lineLevel a))).app (op ⦋0⦌) y)) ∧
      SSet.π₀.mk ((((Functor.whiskerRight ι (truncation 2 1)).app ((1 : ℕ) : SegalGamma)).app
          (op (loopIndex 1 (n := 1) (lineLevel a)))).app (op ⦋0⦌)
            ((gammaLineEdge (D ⋙ truncation 2 1) a).app (op ⦋0⦌) y)) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
          (op (loopIndex 1 (n := 1) (lineLevel a)))
          (((p.app ((1 : ℕ) : SegalGamma)).app (op (loopIndex 1 (n := 1) (lineLevel a)))).app
            (op ⦋0⦌) q)).app (op ⦋0⦌) ((Stabilise.truncationPrecomp s A).app (op ⦋0⦌) Z)) := by
  obtain ⟨y, hy, hy'⟩ := exists_baseLineValue hB hF kD Φ hΦ hr T g hg _ hT q h
  refine ⟨y, hy, hy'.trans (congrArg SSet.π₀.mk ?_)⟩
  subst hp
  exact evalAt_truncationPrecomp_comp p s Z _ q

end FusionFieldTheory.CosliceTwo
