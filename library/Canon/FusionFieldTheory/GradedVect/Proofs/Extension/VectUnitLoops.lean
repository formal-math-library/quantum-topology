/-
The loops at the unit of a part of a presentation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.VectDoubleLoops
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Closure
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RimLoops
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion

/-!
# The loops at the unit of a part of a presentation

Connectedness of the loops of arrows at the identity of an object depends only on the component
of the object and is not changed by inclusions of components. So in a union of components of a
presentation of the 3-category of finite tensor categories it holds at the unit, as the unit lies
in the component of the object of vector spaces.

* `FusionFieldTheory.Extension.loopsConnected_idHom_of_π₀_eq`: dependence on the component.
* `FusionFieldTheory.Extension.loopsConnected_idHom_unit`: the statement at the unit.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace (objMap homSpaceMap objMap_homSpaceMap_idHom)
open FusionFieldTheory.Converse (LoopsConnected loopsMap loopsMap_constLoop
  loopsConnected_iff_of_isWeakEquivalence)

noncomputable section

namespace FusionFieldTheory.Extension

/-- Inclusions of components do not change the loops. -/
theorem loopsConnected_iff_of_isComponentInclusion {K K' : SSet.{0}} {φ : K ⟶ K'}
    (hφ : IsComponentInclusion φ) {e : K _⦋0⦌} {e' : K' _⦋0⦌} (he : φ.app (op ⦋0⦌) e = e') :
    LoopsConnected K e ↔ LoopsConnected K' e' := by
  have hpt : ∀ y : (Δ[0] : SSet.{0}) _⦋0⦌,
      y ∈ Set.range (NatTrans.app (𝟙 (Δ[0] : SSet.{0})) (op ⦋0⦌)) :=
    fun y ↦ ⟨y, rfl⟩
  have : IsIso (loopsMap φ he) :=
    (IsComponentInclusion.of_isIso (𝟙 _)).isIso_hoPullback_map (.of_isIso (𝟙 _)) hφ _ _ hpt
      fun x _ ↦ hpt x
  exact (Equiv.ofBijective _
    (isWeakEquivalence_of_isIso (loopsMap φ he)).bijective_mapπ₀).subsingleton_congr

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}

/-- The ends of an edge of the first direction. -/
abbrev arrowEnds (X : NUpleSimplicialSpace.{0} (n + 1)) :
    (X.curry _⦋1⦌).obj (op (zeroIndex n)) ⟶
      (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op (zeroIndex n)) :=
  (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n))

/-- The degenerate edge on an object. -/
abbrev constEdge (x : X.Obj) : ((X.curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌ :=
  ((X.curry.σ 0).app (op (zeroIndex n))).app (op ⦋0⦌)
    ((X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) x)

/-- The identity in the space of arrows is the point of the homotopy fibre at the degenerate
edge. -/
theorem loopsConnected_idHom_iff (hX : ∀ K, SSet.KanComplex (X.obj K)) (x : X.Obj) :
    LoopsConnected (X.homSpace x x).core (X.idHom x) ↔
      LoopsConnected _ (fibrePoint (arrowEnds X) (constEdge x)) := by
  let g : (Δ[0] : SSet.{0}) ⟶ _ := (lift (X.objPoint x) (X.objPoint x)).app (op (zeroIndex n))
  let σ : (Δ[0] : SSet.{0}) ⟶ _ :=
    (X.objPoint x).app (op (zeroIndex n)) ≫ (X.curry.σ 0).app (op (zeroIndex n))
  have hσ : σ = SSet.const (constEdge x) := SSet.const_comp _ _
  have hg : g = SSet.const ((arrowEnds X).app (op ⦋0⦌) (constEdge x)) := by
    refine Eq.trans (Eq.symm ?_) ((congrArg (· ≫ arrowEnds X) hσ).trans (SSet.const_comp _ _))
    have h : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
      fun j => Subsingleton.elim _ _
    have h' : X.objPoint x ≫ X.curry.σ 0 ≫
        lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
        lift (X.objPoint x) (X.objPoint x) := by
      ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h]
    exact (Category.assoc _ _ _).trans (congrArg (fun t => t.app (op (zeroIndex n))) h')
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op (zeroIndex n))) := hX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op (zeroIndex n))) := hX _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj (op (zeroIndex n)))
    ((X.curry _⦋0⦌).obj (op (zeroIndex n)))
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op (zeroIndex n))) := this
  have := kanComplex_hoPullback (arrowEnds X) g
  have : SSet.KanComplex (X.homSpace x x).core := this
  have := kanComplex_hoPullback (arrowEnds X)
    (SSet.const ((arrowEnds X).app (op ⦋0⦌) (constEdge x)) : Δ[0] ⟶ _)
  refine loopsConnected_iff_of_isWeakEquivalence
    (hoPullback.map (f := arrowEnds X) (g := g) (f' := arrowEnds X)
      (g' := SSet.const ((arrowEnds X).app (op ⦋0⦌) (constEdge x))) (𝟙 _) (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by
        rw [Category.comp_id, Category.id_comp]; exact hg) :
        (X.homSpace x x).core ⟶ _)
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _) ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  exact (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _
    ((Category.comp_id _).trans hσ) (Category.comp_id _))

/-- **The loops at an identity depend only on the component of the object.** -/
theorem loopsConnected_idHom_of_π₀_eq (hX : ∀ K, SSet.KanComplex (X.obj K)) {x y : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) (hL : LoopsConnected (X.homSpace x x).core (X.idHom x)) :
    LoopsConnected (X.homSpace y y).core (X.idHom y) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op (zeroIndex n))) := hX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op (zeroIndex n))) := hX _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj (op (zeroIndex n)))
    ((X.curry _⦋0⦌).obj (op (zeroIndex n)))
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op (zeroIndex n))) := this
  refine (loopsConnected_idHom_iff hX y).2 (loopsConnected_fibrePoint_of_π₀_eq (arrowEnds X) ?_
    ((loopsConnected_idHom_iff hX x).1 hL))
  refine (SSet.mapπ₀_mk _ _).symm.trans (Eq.trans (congrArg _ ?_) (SSet.mapπ₀_mk _ _))
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ h).trans (SSet.mapπ₀_mk _ _))

variable {k : Type} [Field k] [PerfectField k] {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The unit of a part of a presentation has no higher loops.** In a union of components of a
presentation the loops of arrows at the identity of the image of an object over the empty label
are connected. -/
theorem loopsConnected_idHom_unit (P : TensorCat.TCPresentation k A) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (p : (D.obj (0 : ℕ)).Obj) :
    LoopsConnected
      ((D.obj (1 : ℕ)).homSpace (objMap (D.map (SegalGamma.unitHom (1 : ℕ))) p)
        (objMap (D.map (SegalGamma.unitHom (1 : ℕ))) p)).core
      ((D.obj (1 : ℕ)).idHom (objMap (D.map (SegalGamma.unitHom (1 : ℕ))) p)) := by
  let x := objMap (D.map (SegalGamma.unitHom (1 : ℕ))) p
  have hX := P.monoidal.2 (1 : ℕ)
  have hcomp : IsComponentInclusion
      ((homSpaceMap (ι.app (1 : ℕ)) x x).app (op (zeroIndex 2))) := by
    dsimp only [homSpaceMap, hoPullbackFunctor.map]
    exact (hι _ _).hoPullback_map (IsComponentInclusion.of_isIso (𝟙 _))
      ((hι _ _).tensorHom (hι _ _)) _ _
  refine (loopsConnected_iff_of_isComponentInclusion hcomp
    (objMap_homSpaceMap_idHom (ι.app (1 : ℕ)) x)).2 ?_
  refine loopsConnected_idHom_of_π₀_eq (fun K ↦ hX.2.1 K.unop) ?_
    (Converse.loopsConnected_idHom_vect P)
  obtain ⟨-, e, he⟩ := P.obj_vect
  refine ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 he).symm.trans ?_
  have hn : objMap (ι.app (1 : ℕ)) x =
      objMap (A.map (SegalGamma.unitHom (1 : ℕ))) (objMap (ι.app (0 : ℕ)) p) :=
    congrArg (fun φ ↦ (φ.app (op (zeroIndex 3))).app (op ⦋0⦌) p)
      (ι.naturality (SegalGamma.unitHom (1 : ℕ)))
  rw [hn]
  refine (SSet.mapπ₀_mk _ _).symm.trans (Eq.trans (congrArg _ ?_) (SSet.mapπ₀_mk _ _))
  exact (Dualizable.subsingleton_π₀_gammaZero P.monoidal _).elim _ _

end FusionFieldTheory.Extension
