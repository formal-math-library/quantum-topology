/-
The unit leg of the bimodule functors of vector spaces.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLegs
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.Strictification
import Canon.TensorCat.TC.ScalarValue
import Canon.TensorCat.TC.StrictUnit

/-!
# The unit leg

For a presentation strict at the unit and a map `ρ` of diagrams to one with Kan levels, the space
of 1-morphisms from vector spaces to themselves is mapped by a weak equivalence to the arrows of
the target with both ends in the unit part, and the regular bimodule category to the objects of
the unit part.  These are the data for the cuts of `FusionFieldTheory.Handles.exists_cutIso` at
slices without points; their arrows between unit legs are the closed cells of dimension two.

## Main results

* `FusionFieldTheory.Handles.exists_unitLeg`: the comparison and the point of the leg.
* `FusionFieldTheory.Handles.isWeakEquivalence_toUnit_resolution`: the resolution keeps the unit
  part weakly contractible.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace FusionFieldTheory.Handles

/-- The leg of the arrows between the images of an object, mapped along a square. -/
theorem exists_unitLeg_of_eq {U X U' X' : NUpleSimplicialSpace.{w} 3} (u : U ⟶ X) (u' : U' ⟶ X')
    (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (e : U.Obj) {x : X.Obj}
    (hx : x = objMap u e) {φ : (X.homSpace x x).Obj} (hφ : φ = X.idHom x)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (kU' : ∀ M, SSet.KanComplex (U'.obj M))
    (kX' : ∀ M, SSet.KanComplex (X'.obj M)) (ha : ∀ M, IsWeakEquivalence (a.app M))
    (hb : ∀ M, IsWeakEquivalence (b.app M)) :
    ∃ (Φ : X.homSpace x x ⟶ relHom u')
      (c : (Functor.const _).obj Δ[0] ⟶ (U'.curry _⦋1⦌).curry _⦋0⦌),
      c ≫ (curryMap (relUnit u')).app (op ⦋0⦌) =
          (X.homSpace x x).objPoint φ ≫ (curryMap Φ).app (op ⦋0⦌) ∧
        ∀ K, IsWeakEquivalence (Φ.app K) := by
  subst hx hφ
  refine ⟨homSpaceToRelHom u e e ≫ relHomMap a b h,
    (U'.curry _⦋1⦌).objPoint (objMap ((curryMap a).app (op ⦋1⦌)) (U.idArrow e)), ?_, fun K => ?_⟩
  · rw [objPoint_comp_curryMap, objPoint_comp_curryMap]
    refine congrArg _ ?_
    have hcomp : ∀ {n : ℕ} {X Y W : NUpleSimplicialSpace n} (f : X ⟶ Y) (g : Y ⟶ W) (z : X.Obj),
        objMap (f ≫ g) z = objMap g (objMap f z) := fun _ _ _ => rfl
    refine (hcomp _ _ _).symm.trans ?_
    rw [← relUnit_comp_relHomMap a b h, hcomp, hcomp,
      objMap_homSpaceToRelHom_idHom]
  · exact (isWeakEquivalence_homSpaceToRelHom_app u e e kU kX cU K).comp
      (isWeakEquivalence_relHomMap_app a b h kU kX kU' kX' ha hb K)

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {e : (A.obj (0 : ℕ)).Obj}

/-- **The unit leg**: the comparison of the 1-morphisms of vector spaces with the arrows of the
target with both ends in the unit part, and the point of the regular bimodule category. -/
theorem exists_unitLeg (P : TCPresentation k A) (hP : P.IsStrictAtUnit e)
    {R : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (ρ : A ⟶ R)
    (kR : ∀ (m : SegalGamma) M, SSet.KanComplex ((R.obj m).obj M))
    (h₀ : ∀ M, IsWeakEquivalence ((ρ.app (0 : ℕ)).app M))
    (h₁ : ∀ M, IsWeakEquivalence ((ρ.app (1 : ℕ)).app M)) :
    ∃ (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶
        relHom (R.map (SegalGamma.unitHom (1 : ℕ))))
      (c : (Functor.const _).obj Δ[0] ⟶ ((R.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌),
      c ≫ (curryMap (relUnit (R.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌) =
          (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
              (P.obj (FinTensorCat.vect k))).objPoint
            (P.one (FinBimodCat.regular (FinTensorCat.vect k))) ≫ (curryMap Φ).app (op ⦋0⦌) ∧
        ∀ K, IsWeakEquivalence (Φ.app K) :=
  exists_unitLeg_of_eq (A.map (SegalGamma.unitHom (1 : ℕ))) _ (ρ.app (0 : ℕ)) (ρ.app (1 : ℕ))
    (ρ.naturality _) e hP.1 hP.2.1 (fun M => (P.monoidal.1.1 _).1.kanComplex_obj 0 M.unop)
    (fun M => (P.monoidal.1.1 _).1.kanComplex_obj 0 M.unop)
    P.monoidal.1.isWeakEquivalence_toUnit_obj_zero (kR _) (kR _) h₀ h₁

/-- The resolution of a symmetric monoidal diagram keeps the unit part weakly contractible. -/
theorem isWeakEquivalence_toUnit_resolution (P : TCPresentation k A)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((symmMonoidalFun.resolution A).obj (0 : ℕ)).obj K)) := by
  have h : ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)).app K ≫ toUnit _ = toUnit _ :=
    toUnit_unique _ _
  exact IsWeakEquivalence.of_comp_left
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _)
    (h ▸ P.monoidal.1.isWeakEquivalence_toUnit_obj_zero K)

end FusionFieldTheory.Handles
