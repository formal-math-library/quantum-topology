/-
Paths with ends on the leg of units of a hub are homotopic relative to their ends.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.VectUnitLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.CarriedHomotopies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CircleHubs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PathLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinClasses

/-!
# Loops at the leg of units

Where the loops of a Kan complex at a point are connected, two paths with the same ends in its
component are homotopic relative to their ends.  The values of a hub at the rectangles of a point
are its objects, a unit line has the unit on the leg of units as its value, and in the hub of a
model of a presentation the loops at the objects of that leg are those at vector spaces, which
are connected.  So paths of values between unit lines are homotopic relative to their ends.

## Main results

* `FusionFieldTheory.exists_homotopy_of_loopsConnected`: **paths with the same ends.**
* `FusionFieldTheory.CosliceTwo.isIso_valueVertex`: values at a point are objects.
* `FusionFieldTheory.CosliceTwo.exists_legLoopsHomotopy`: **paths between values of unit lines.**
* `FusionFieldTheory.CosliceTwo.loopsConnected_emptyLeg`: **the leg of units of a model.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Converse (LoopsConnected loopsConnected_iff_of_isWeakEquivalence)
open FusionFieldTheory.Codiagonal (IsBelow)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory

variable {T : SSet.{0}} [SSet.KanComplex T]

/-- **Paths with the same ends are homotopic relative to their ends** where the loops at the
component of their start are connected. -/
theorem exists_homotopy_of_loopsConnected (p q : Δ[1] ⟶ T)
    (h : endsInclusion ≫ p = endsInclusion ≫ q) (hL : LoopsConnected T (pathEnd p 0)) :
    ∃ M : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ T, pathSpace.incl _ 0 ≫ M = p ∧
      pathSpace.incl _ 1 ≫ M = q ∧
        (Δ[1] : SSet.{0}) ◁ endsInclusion ≫ M = snd _ _ ≫ endsInclusion ≫ p := by
  let x := pathEnd p 0
  let y := pathEnd p 1
  have hp : ∀ i, intervalVertex i ≫ p = SSet.const (pathEnd p i) := fun i ↦ eq_const_yonedaEquiv _
  have hq : ∀ i, intervalVertex i ≫ q = SSet.const (pathEnd p i) := fun i ↦ by
    obtain ⟨c, hc⟩ := exists_comp_endsInclusion i
    rw [← hp i, ← hc, Category.assoc, ← h, Category.assoc]
  let a : SSet.Edge x y := (edgeOfEndpoints p (hp 0) (hp 1)).ofEq (SSet.yonedaEquiv_const _)
    (SSet.yonedaEquiv_const _)
  let b : SSet.Edge x y := (edgeOfEndpoints q (hq 0) (hq 1)).ofEq (SSet.yonedaEquiv_const _)
    (SSet.yonedaEquiv_const _)
  -- the loop of the two paths is null homotopic
  obtain ⟨l, hl⟩ := Canon.PathGroupoid.cls_surjective
    (Canon.PathGroupoid.cls a ≫ inv (Canon.PathGroupoid.cls b))
  obtain ⟨u, hu₂, hu₀, hu₁⟩ := Colour.exists_triangle_of_loopsConnected hL
    (SSet.yonedaEquiv.symm l.edge) fun i ↦ by
      fin_cases i
      exacts [intervalVertex_zero_comp_edge l, intervalVertex_one_comp_edge l]
  have hid : Canon.PathGroupoid.cls l = Canon.PathGroupoid.cls (SSet.Edge.id x) := by
    rw [← pathArrow_eq_iff_cls_eq, yonedaEquiv_symm_id]
    exact ((pathArrow_eq_of_triangle u hu₀).symm.trans (congrArg pathArrow hu₁)).symm.trans
      (congrArg pathArrow hu₂) |>.symm
  rw [hl, Canon.PathGroupoid.cls_id, comp_inv_eq_id] at hid
  obtain ⟨t⟩ := Canon.PathGroupoid.nonempty_compStruct (a := a) (b := SSet.Edge.id y) (c := b)
    (by simp [hid])
  let W := SSet.yonedaEquiv.symm t.simplex
  have W₂ : SSet.stdSimplex.δ 2 ≫ W = p := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
    exact Equiv.symm_apply_apply _ _
  have W₁ : SSet.stdSimplex.δ 1 ≫ W = q := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
    exact Equiv.symm_apply_apply _ _
  have W₀ : SSet.stdSimplex.δ 0 ≫ W = SSet.const y := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, yonedaEquiv_symm_id]
  have he : pathArrow p = pathArrow q := by
    rw [← W₂, ← W₁]
    exact (pathArrow_eq_of_triangle W W₀).symm
  -- the square of the two paths, turned
  obtain ⟨F, hF₀, hF₁, hFp, hFq⟩ :=
    exists_square_of_pathArrow_eq p q (hp 0) (hp 1) (hq 0) (hq 1) he
  have hβ : ∀ i : Fin 2, pathSpace.incl (Δ[1] : SSet.{0}) i ≫ (β_ _ _).hom ≫ F =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ F := fun i ↦ by
    rw [← Category.assoc]
    refine congrArg (· ≫ F) ?_
    ext n s <;> rfl
  have hside : ∀ (i : Fin 2) (R : Δ[1] ⟶ T), Δ[1] ◁ intervalVertex i ≫ F = fst _ _ ≫ R →
      pathSpace.incl _ i ≫ (β_ _ _).hom ≫ F = R := fun i R hR ↦ by
    rw [hβ, ← Category.id_comp R]
    have := congrArg (lift (𝟙 (Δ[1] : SSet.{0})) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·) hR
    simp only [CartesianMonoidalCategory.lift_whiskerLeft_assoc,
      CartesianMonoidalCategory.lift_fst_assoc, intervalVertex, SSet.comp_const] at this
    exact this
  refine ⟨(β_ _ _).hom ≫ F, hside 0 p hFp, hside 1 q hFq, ?_⟩
  -- both are constant on the ends of the paths
  rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc]
  have hsnd : (snd (Δ[1] : SSet.{0}) (∂Δ[1] : SSet.{0}) ≫ endsInclusion ≫ p) =
      (β_ _ _).hom ≫ endsInclusion ▷ (Δ[1] : SSet.{0}) ≫ fst _ _ ≫ p := by
    simp
  rw [hsnd, boundary_ι_whiskerRight_comp, boundary_ι_whiskerRight_comp, hF₀, hF₁]
  refine congrArg ((β_ _ _).hom ≫ ·) ?_
  have hc : ∀ i, pathSpace.incl (Δ[1] : SSet.{0}) i ≫ fst _ _ ≫ p = SSet.const (pathEnd p i) :=
    fun i ↦ incl_fst_comp i p (hp i)
  rw [hc, hc]

end FusionFieldTheory

namespace FusionFieldTheory.CosliceTwo

section Values

variable (Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})

/-- **The values at a point are those at the least pair.** -/
theorem isIso_valueRect_zero :
    IsIso (valueRect Y (n := ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)) := by
  let E := valueRect Y (n := ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)
  let S : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
    (Functor.const _).obj (Y.obj (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)))
  let toPoint : ∀ K : Fin 2 → SimplexCategory, K ⟶ Codiagonal.pairIndex ⦋0⦌ ⦋0⦌ :=
    fun K i ↦ match i with
    | 0 => SimplexCategory.const (K 0) ⦋0⦌ 0
    | 1 => SimplexCategory.const (K 1) ⦋0⦌ 0
  have hpoint : ∀ {K} (f g : K ⟶ Codiagonal.pairIndex ⦋0⦌ ⦋0⦌), f = g := fun f g ↦ funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  let φ : rectangles S ⟶ Y :=
    { app := fun K ↦ Y.map (toPoint K.unop).op
      naturality := fun K K' u ↦ by
        refine (Category.id_comp _).trans (Eq.trans ?_ (Y.map_comp _ _))
        exact congrArg Y.map (Quiver.Hom.unop_inj (hpoint _ _)) }
  let c : (Functor.const _).obj ((values Y).obj (op ⦋0⦌)) ⟶ values Y :=
    { app := fun n ↦ (values Y).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      naturality := fun n n' u ↦ by
        refine (Category.id_comp _).trans (Eq.trans ?_ ((values Y).map_comp _ _))
        exact congrArg (values Y).map
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
  let g : (Functor.const _).obj ((values Y).obj (op ⦋0⦌)) ⟶ S :=
    (Functor.const _).map E
  have hc : c.app (op ⦋0⦌) = 𝟙 _ :=
    (congrArg (values Y).map (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)))).trans ((values Y).map_id _)
  have key : c = g ≫ toValues φ := by
    refine values_hom_ext ?_
    rw [comp_toValues, rectanglesMap_toValues]
    refine NatTrans.ext (funext fun K ↦ ?_)
    change (values Y).map _ ≫ (valuesEval Y).app K = E ≫ Y.map (toPoint K.unop).op
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((valuesEval Y).naturality (toPoint K.unop).op))
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
    refine Eq.trans ?_ ((values Y).map_comp _ _)
    exact congrArg (values Y).map (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  let E' : Y.obj (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)) ⟶ (values Y).obj (op ⦋0⦌) :=
    (toValues φ).app (op ⦋0⦌)
  refine ⟨E', ?_, ?_⟩
  · exact (NatTrans.congr_app key (op ⦋0⦌)).symm.trans hc
  · have h := rectangleValues_toValues φ (𝟙 (S.obj (op ⦋0⦌))) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)
    rw [← comp_valueRect, Category.id_comp, Category.id_comp] at h
    refine h.trans ((Category.id_comp _).trans ?_)
    exact (congrArg Y.map (Quiver.Hom.unop_inj (hpoint _ (𝟙 _)))).trans (Y.map_id _)

end Values

variable {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)

/-- **The values at a point of the hub are its objects.** -/
theorem isIso_valueVertex : IsIso (valueVertex u) := by
  have := isIso_valueRect_zero (hubPairs u)
  let ψ : hubPlace.obj (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) :=
    fun i ↦ match i with
      | 0 => 𝟙 ⦋0⦌
      | 1 => 𝟙 ⦋0⦌
  have : IsIso (hubCellIndex ⦋0⦌) := ⟨ψ,
    funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _,
    funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _⟩
  have : IsIso (hubCell u ⦋0⦌) := inferInstanceAs (IsIso ((relHom u).map (hubCellIndex ⦋0⦌).op))
  rw [valueVertex]
  infer_instance

variable (kU : ∀ K, SSet.KanComplex (U.obj K)) (kX : ∀ K, SSet.KanComplex (X.obj K))

include kU kX in
/-- **Paths between values of unit lines are homotopic relative to their ends**, where the loops
of objects of the hub at the leg of units are connected. -/
theorem exists_legLoopsHomotopy (hY : Canon.IsInjectivelyFibrant (hubPairs u))
    (hL : ∀ w : (U.curry _⦋1⦌).Obj, LoopsConnected (relHom u).core (objMap (relUnit u) w))
    (p q : Δ[1] ⟶ (values (hubPairs u)).obj (op ⦋0⦌))
    (hv : ∀ v : Fin 2, ∃ z : ((unitLineDiagram (truncated U)).obj (op ⦋0⦌)) _⦋0⦌,
      intervalVertex v ≫ p = SSet.const
        (((unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌)).app (op ⦋0⦌) z))
    (hpq : endsInclusion ≫ p = endsInclusion ≫ q) :
    ∃ M : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (values (hubPairs u)).obj (op ⦋0⦌),
      pathSpace.incl _ 0 ≫ M = p ∧ pathSpace.incl _ 1 ≫ M = q ∧
        (Δ[1] : SSet.{0}) ◁ endsInclusion ≫ M = snd _ _ ≫ endsInclusion ≫ p := by
  have : SSet.KanComplex ((values (hubPairs u)).obj (op ⦋0⦌)) :=
    (isInjectivelyFibrant_values hY).kanComplex_obj _
  refine exists_homotopy_of_loopsConnected p q hpq ?_
  obtain ⟨z, hz⟩ := hv 0
  rw [pathEnd_eq_of_comp_eq hz]
  -- the value of a unit line is a unit on the leg
  let t : (relHom u).obj (op (zeroIndex 2)) ⟶
      ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) :=
    (relHom u).map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op
  let t' : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) :=
    fun i ↦ SimplexCategory.const _ _ 0
  have ht : toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) ≫ t' = 𝟙 _ :=
    funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  have : IsIso t := Converse.isIso_core_to_zeroSlice (X := relHom u)
  have : SSet.KanComplex ((relHom u).obj (op (zeroIndex 2))) := kanComplex_relHom_obj u kU kX _
  have : SSet.KanComplex (((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1))) :=
    kanComplex_relHom_obj u kU kX _
  have := isIso_valueVertex u
  let w : (U.curry _⦋1⦌).Obj :=
    ((U.curry _⦋1⦌).map t'.op).app (op ⦋0⦌) ((unitLeg U).app (op ⦋0⦌) z)
  refine (loopsConnected_iff_of_isWeakEquivalence (valueVertex u) (isWeakEquivalence_of_isIso _)
    (e' := t.app (op ⦋0⦌) (objMap (relUnit u) w)) ?_).2
      ((loopsConnected_iff_of_isWeakEquivalence t (isWeakEquivalence_of_isIso t) rfl).1 (hL w))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (unitLines_valueVertex u) (op ⦋0⦌))
    z).trans ?_
  have hnat : (U.curry _⦋1⦌).map t'.op ≫ (relUnit u).app (op (zeroIndex 2)) ≫ t =
      hubLegAt u := by
    rw [← Category.assoc, (relUnit u).naturality t'.op, Category.assoc]
    refine Eq.trans (congrArg (_ ≫ ·) (((relHom u).map_comp _ _).symm.trans
      ((congrArg (relHom u).map (congrArg Quiver.Hom.op ht)).trans ((relHom u).map_id _)))) ?_
    exact Category.comp_id _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌))
    ((unitLeg U).app (op ⦋0⦌) z)).symm

section Model

/-- The identity of an object, read among the arrows at the units of a square, is the unit of its
degenerate arrow. -/
theorem objMap_relHomMap_idHom {U' X' : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {u' : U' ⟶ X'}
    (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (e : U.Obj) :
    objMap (homSpaceToRelHom u e e ≫ relHomMap a b h) (X.idHom (objMap u e)) =
      objMap (relUnit u') (objMap ((curryMap a).app (op ⦋1⦌)) (U.idArrow e)) :=
  (congrArg (objMap (relHomMap a b h)) (objMap_homSpaceToRelHom_idHom u e)).trans
    (congrArg (fun t ↦ objMap t (U.idArrow e)) (relUnit_comp_relHomMap a b h))

variable {k : Type} [Field k] [PerfectField k] {A F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The loops at the leg of units of a model of a presentation are connected.** -/
theorem loopsConnected_emptyLeg (P : TensorCat.TCPresentation k A)
    (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K))
    (α : symmMonoidalFun.resolution A ⟶ F) (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))
    (w : ((F.obj (0 : ℕ)).curry _⦋1⦌).Obj) :
    LoopsConnected (relHom (F.map (SegalGamma.unitHom (1 : ℕ)))).core
      (objMap (relUnit (F.map (SegalGamma.unitHom (1 : ℕ)))) w) := by
  obtain ⟨-, e, -⟩ := P.obj_vect
  obtain ⟨hR, Θ, hΘeq, hΘ, -⟩ :=
    Handles.exists_circleHubs P.monoidal.1 P.monoidal.2 e kF α hα
  have hL := Extension.loopsConnected_idHom_unit P (ι := 𝟙 A)
    (fun _ _ ↦ IsComponentInclusion.of_isIso (𝟙 _)) e
  let φ := (symmMonoidalFun.resolutionUnit A).app ((0 : ℕ) : SegalGamma) ≫
    α.app ((0 : ℕ) : SegalGamma)
  let w₀ := objMap ((curryMap φ).app (op ⦋1⦌)) ((A.obj (0 : ℕ)).idArrow e)
  have hw₀ : objMap (Θ (1 : ℕ))
      ((A.obj (1 : ℕ)).idHom (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e)) =
      objMap (relUnit (F.map (SegalGamma.unitHom (1 : ℕ)))) w₀ :=
    (congrArg (fun t ↦ objMap t _) (hΘeq (1 : ℕ))).trans (objMap_relHomMap_idHom _ _ _ e)
  have : SSet.KanComplex (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ))
      (gammaBase A e (1 : ℕ))).obj (op (zeroIndex 2))) :=
    (isCompleteNFoldSegal_homSpace (P.monoidal.2 _) _ _).2.1 _
  have : SSet.KanComplex ((relHom (F.map (SegalGamma.unitHom (1 : ℕ)))).obj (op (zeroIndex 2))) :=
    (hR _).2.1 _
  refine ((loopsConnected_iff_of_isWeakEquivalence _ (hΘ (1 : ℕ) _) hw₀).1 hL).congr ?_
  refine (SSet.mapπ₀_mk _ _).symm.trans (Eq.trans (congrArg _ ?_) (SSet.mapπ₀_mk _ _))
  -- the levels over the empty label are connected
  let K : (Fin 3 → SimplexCategory)ᵒᵖ := op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))
  have hφ : IsWeakEquivalence (φ.app K) :=
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _).comp (hα _ _)
  have := Dualizable.subsingleton_π₀_gammaZero P.monoidal K
  exact @Subsingleton.elim _ (Function.Surjective.subsingleton hφ.bijective_mapπ₀.2) _ _

end Model

end FusionFieldTheory.CosliceTwo
