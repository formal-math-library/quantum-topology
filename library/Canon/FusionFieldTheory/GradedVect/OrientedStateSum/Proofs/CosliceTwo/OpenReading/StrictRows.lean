/-
Closed cells of a truncation as strict lines of rows.
-/
import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilyRestrict
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.HorizontalEnd
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceFibration
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Bridge.Proofs.HigherCat.Spaces

/-!
# Strict rows

Two maps of indices whose images never meet give a Kan fibration on the values of an injectively
fibrant diagram.  So in the truncation of an injectively fibrant target the vertices of lines form
a fibration: a closed cell is homotopic to a line whose vertices are exactly one unit, with
constant paths.

## Main results

* `FusionFieldTheory.fibration_lift_map_of_isInjectivelyFibrant`: **values over disjoint maps.**
* `FusionFieldTheory.CosliceTwo.fibration_lineEnds_truncation`: **lines of a truncation.**
* `FusionFieldTheory.CosliceTwo.exists_strict_relTwo`,
  `FusionFieldTheory.CosliceTwo.exists_strict_relTwo_truncation`: **strict vertices.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit lift_fst lift_snd)
open CobordismLow.Local (IsTarget)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

/-- **The values of an injectively fibrant diagram over two disjoint maps form a fibration.** -/
theorem fibration_lift_map_of_isInjectivelyFibrant {J : Type} [SmallCategory J]
    {Z : J ⥤ SSet.{0}} (hZ : Canon.IsInjectivelyFibrant Z) {d d₀ : J} (a : Fin 2 → (d ⟶ d₀))
    (h : ∀ {e : J} (g g' : d₀ ⟶ e) (v v' : Fin 2), a v ≫ g = a v' ≫ g' → v = v' ∧ g = g') :
    Fibration (lift (Z.map (a 0)) (Z.map (a 1))) := by
  let e := Canon.mapSpace.evalCorep d Z
  let e₀ := Canon.mapSpace.evalCorep d₀ Z
  have := fibration_lift_precomp hZ (Canon.mapSpace.corepMap (a 0))
    (Canon.mapSpace.corepMap (a 1)) fun j l ↦ by
      rintro ⟨v, g⟩ ⟨v', g'⟩ hg
      have hv : ∀ v : Fin 2, ![Canon.mapSpace.corepMap (a 0), Canon.mapSpace.corepMap (a 1)] v =
          Canon.mapSpace.corepMap (a v) := fun v ↦ by fin_cases v <;> rfl
      simp only [hv] at hg
      obtain ⟨rfl, rfl⟩ := h g g' v v' hg
      rfl
  have he : lift (Z.map (a 0)) (Z.map (a 1)) = e.inv ≫
      lift (Canon.mapSpace.precomp (Canon.mapSpace.corepMap (a 0)) Z)
        (Canon.mapSpace.precomp (Canon.mapSpace.corepMap (a 1)) Z) ≫ (e₀.hom ⊗ₘ e₀.hom) := by
    rw [CartesianMonoidalCategory.lift_map, Canon.mapSpace.precomp_corepMap,
      Canon.mapSpace.precomp_corepMap, CartesianMonoidalCategory.comp_lift,
      ← Category.assoc, e.inv_hom_id, Category.id_comp, ← Category.assoc, e.inv_hom_id,
      Category.id_comp]
  rw [he]
  infer_instance

namespace CosliceTwo

/-- **Strict vertices**: where the vertices of lines form a fibration and the units of length
zero are weakly contractible, a map into lines of lines is homotopic to a line whose vertices are
exactly one unit, with that unit as ends and constant paths. -/
theorem exists_strict_relTwo {U X : NUpleSimplicialSpace.{0} 2} (u : U ⟶ X)
    [Fibration (lineEnds u)] (kU : ∀ M, SSet.KanComplex (U.obj M))
    (kX : ∀ M, SSet.KanComplex (X.obj M))
    (cU : HigherCat.IsWeakEquivalence (toUnit ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))))
    (w : ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌) {W : SSet.{0}} (x : W ⟶ relTwo u) :
    ∃ (j : W ⟶ (relHom u).obj (op (lineLevel ⦋1⦌)))
      (hj : j ≫ lineEnds u = (SSet.const (w, w) : W ⟶ (U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
          (U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) ≫
        ((relUnit u).app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit u).app (op (lineLevel ⦋0⦌)))),
      (∀ e : Fin 2, j ≫ (relHom u).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op =
        SSet.const (((relUnit u).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)) ∧
      HomotopyClass.mk (hoPullback.lift hj) = HomotopyClass.mk x := by
  have : SSet.KanComplex ((relHom u).obj (op (lineLevel ⦋1⦌))) := kanComplex_relHom_obj u kU kX _
  have : SSet.KanComplex ((relHom u).obj (op (lineLevel ⦋0⦌))) := kanComplex_relHom_obj u kU kX _
  have := kanComplex_tensor ((relHom u).obj (op (lineLevel ⦋0⦌)))
    ((relHom u).obj (op (lineLevel ⦋0⦌)))
  have : SSet.KanComplex ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) := kU _
  have := kanComplex_tensor ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
    ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
  have hU : HigherCat.IsWeakEquivalence (toUnit ((U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
      (U.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))) := by
    rw [CartesianMonoidalCategory.toUnit_unique (toUnit _)
      ((toUnit _ ⊗ₘ toUnit _) ≫ (λ_ (𝟙_ SSet.{0})).hom)]
    exact ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.tensorHom
      ((Bridge.isWeakEquivalence_iff _).2 cU) ((Bridge.isWeakEquivalence_iff _).2 cU))).comp
        (isWeakEquivalence_of_isIso _)
  obtain ⟨j, hj, hx⟩ := exists_fibre_lift (q := lineEnds u) (Φ := 𝟙 _) (Φ₀ := 𝟙 _)
    (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) hU (w := (w, w)) rfl x
  refine ⟨j, Eq.trans hj (SSet.const_comp (X := W) (w, w)
    ((relUnit u).app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit u).app (op (lineLevel ⦋0⦌)))).symm,
    fun e ↦ ?_,
    Eq.trans (congrArg HomotopyClass.mk (hoPullback.lift_congr _ (Category.comp_id j).symm rfl))
      hx⟩
  fin_cases e
  · exact (congrArg (j ≫ ·) (lift_fst _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst _ _) hj).trans (SSet.const_comp _ _)))
  · exact (congrArg (j ≫ ·) (lift_snd _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) hj).trans (SSet.const_comp _ _)))

variable {Z : Canon.GammaSpace.{0} 3}

/-- The cells of a truncation over the vertices of a line. -/
theorem fibration_lift_truncation_vertices (hZ' : Canon.IsInjectivelyFibrant Z) (m : ℕ)
    (n : SimplexCategory) :
    Fibration (lift
      ((((HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1).obj (m : SegalGamma)).curry.obj
        (op n)).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
      ((((HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1).obj (m : SegalGamma)).curry.obj
        (op n)).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op)) := by
  refine fibration_lift_map_of_isInjectivelyFibrant hZ'
    (d := (HigherCat.Bridge.toCanonGamma.obj (m : SegalGamma),
      op ((appendZeroFunctor 2 1).obj ((consFunctor 1).obj (n, lineLevel ⦋1⦌)))))
    (d₀ := (HigherCat.Bridge.toCanonGamma.obj (m : SegalGamma),
      op ((appendZeroFunctor 2 1).obj ((consFunctor 1).obj (n, lineLevel ⦋0⦌)))))
    (fun v ↦ (𝟙 _, ((appendZeroFunctor 2 1).map ((consFunctor 1).map
      ((𝟙 n, lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) :
        (n, lineLevel ⦋0⦌) ⟶ (n, lineLevel ⦋1⦌)))).op)) fun {e} g g' v v' he ↦ ?_
  have e₁ := congrArg (fun t ↦ t.1) he
  have e₂ := fun i ↦ congrArg (fun t ↦ t.2.unop i) he
  have h₁ := e₂ 1
  obtain rfl : v = v' := by
    have hx := congrArg (fun t ↦ t.toOrderHom 0) h₁
    exact hx
  refine ⟨rfl, Prod.ext ((Category.id_comp _).symm.trans (e₁.trans (Category.id_comp _))) ?_⟩
  refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
  fin_cases i
  · exact ((Category.comp_id (g.2.unop 0)).symm.trans
      ((e₂ 0).trans (Category.comp_id (g'.2.unop 0))) : _)
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- **The vertices of lines of a truncation form a fibration.** -/
theorem fibration_lineEnds_truncation (hZ' : Canon.IsInjectivelyFibrant Z) :
    Fibration (lineEnds ((HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1).map
      (SegalGamma.unitHom (1 : ℕ)))) := by
  let C := HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1
  let v := fun e : Fin 2 ↦ (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op
  let A := (C.obj (1 : ℕ)).curry _⦋0⦌
  let B := (C.obj (0 : ℕ)).curry _⦋0⦌
  have := fibration_lift_truncation_vertices hZ' 1 ⦋1⦌
  have : Fibration (lift (A.map (v 0)) (A.map (v 1))) :=
    fibration_lift_truncation_vertices hZ' 1 ⦋0⦌
  have : Fibration (lift (B.map (v 0)) (B.map (v 1))) :=
    fibration_lift_truncation_vertices hZ' 0 ⦋0⦌
  have : Fibration (lift ((A ⊗ A).map (v 0)) ((A ⊗ A).map (v 1))) :=
    fibration_lift_tensor_map A (v 0) (v 1)
  have : Fibration (lift ((B ⊗ B).map (v 0)) ((B ⊗ B).map (v 1))) :=
    fibration_lift_tensor_map B (v 0) (v 1)
  exact fibration_lift_hoPullback_map _ _ _ _ _ _
    ((C.obj (1 : ℕ)).ends.naturality (v 0)).symm
    (((curryMap (C.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
      (curryMap (C.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)).naturality (v 0)).symm
    ((C.obj (1 : ℕ)).ends.naturality (v 1)).symm
    (((curryMap (C.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
      (curryMap (C.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)).naturality (v 1)).symm

/-- **Strict vertices in a truncation.** -/
theorem exists_strict_relTwo_truncation (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (w : ((((HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1).obj (0 : ℕ)).curry _⦋1⦌).obj
      (op (lineLevel ⦋0⦌))) _⦋0⦌)
    {W : SSet.{0}} (x : W ⟶ relTwo ((HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1).map
      (SegalGamma.unitHom (1 : ℕ)))) :
    let u := (HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1).map
      (SegalGamma.unitHom (1 : ℕ))
    ∃ (j : W ⟶ (relHom u).obj (op (lineLevel ⦋1⦌)))
      (hj : j ≫ lineEnds u = SSet.const (w, w) ≫
        ((relUnit u).app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit u).app (op (lineLevel ⦋0⦌)))),
      (∀ e : Fin 2, j ≫ (relHom u).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op =
        SSet.const (((relUnit u).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)) ∧
      HomotopyClass.mk (hoPullback.lift hj) = HomotopyClass.mk x :=
  have hC : IsTarget (HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
  have := fibration_lineEnds_truncation hZ'
  exists_strict_relTwo ((HigherCat.Bridge.ofGammaSpace Z ⋙ truncation 2 1).map
      (SegalGamma.unitHom (1 : ℕ))) (fun M ↦ hC.kan ((0 : ℕ), M)) (fun M ↦ hC.kan ((1 : ℕ), M))
    (isWeakEquivalence_toUnit_zeroCells hC (op ((consFunctor 1).obj (⦋1⦌, lineLevel ⦋0⦌)))) w x

end CosliceTwo

end FusionFieldTheory
