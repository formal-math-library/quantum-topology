import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The simplices over a scheme as a base change

In a family over schemes and pointed finite sets the simplices over a scheme `X` are the base
change of the family along `n ↦ (X, n)`, so their fibre over `n` points is the fibre over `(X, n)`.

## Main results

* `AlgebraicGeometry.Scheme.isPullback_schemeFibreProj`: the base change.
* `AlgebraicGeometry.Scheme.exists_isIso_toPointsFibre`: the fibres.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

variable {E : SSet.{u + 1}} (q : E ⟶ operatorBase P)

/-- The slice of the base over a scheme. -/
def operatorSlice (X : P.FullSubcategory) : NFin.{u + 1} ⟶ operatorBase P where
  app _ := ↾fun x => Functor.prod' ((CategoryTheory.Functor.const _).obj (op X)) x
  naturality _ _ _ := rfl

/-- The simplices over a scheme are the base change of the family to its slice. -/
theorem isPullback_schemeFibreProj (X : P.FullSubcategory) :
    IsPullback (schemeFibre q X).ι (schemeFibreProj q X) q (operatorSlice X) := by
  have hs : ∀ d (x : E.obj d), x ∈ (schemeFibre q X).obj d →
      q.app d x = (operatorSlice X).app d (operatorBase.toFinPointed.app d (q.app d x)) := by
    intro d x hx
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibre_ι_comp (q ≫ operatorBase.toSchemes (P := P)) (nerveEquiv.symm (op X))) d) ⟨x, hx⟩
    refine Eq.trans (b := Functor.prod' (operatorBase.toSchemes.app d (q.app d x))
      (operatorBase.toFinPointed.app d (q.app d x))) ?_ ?_
    · exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
    · exact congrArg (fun z => Functor.prod' z (operatorBase.toFinPointed.app d (q.app d x))) h
  refine IsPullback.of_forall_isPullback_app fun d => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, fun a b hab => Subtype.ext hab.1, fun e z he => ?_⟩
  · ext x
    exact hs d x.1 x.2
  · refine ⟨⟨e, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩⟩, rfl,
      (congrArg (operatorBase.toFinPointed.app d) he).trans rfl⟩
    exact ((congrArg (operatorBase.toSchemes.app d) he).trans rfl).symm

/-- The fibre over a scheme and `n` points is that of the simplices over the scheme over `n`
points. -/
theorem exists_isIso_toPointsFibre (X : P.FullSubcategory) (n : ℕ) :
    ∃ c : (fibre q (operatorBase.pt X n) : SSet.{u + 1}) ⟶
        fibre (schemeFibreProj q X) (NFin.pt n),
      IsIso c ∧ c ≫ (fibre (schemeFibreProj q X) (NFin.pt n)).ι ≫ (schemeFibre q X).ι =
        (fibre q (operatorBase.pt X n)).ι := by
  let c₁ : (fibre q (operatorBase.pt X n) : SSet.{u + 1}) ⟶ schemeFibre q X :=
    Subcomplex.lift (fibre q (operatorBase.pt X n)).ι (range_le_fibre _ _ _ (by
      rw [← Category.assoc, fibre_ι_comp, SSet.const_comp]
      rfl))
  let c : (fibre q (operatorBase.pt X n) : SSet.{u + 1}) ⟶
      fibre (schemeFibreProj q X) (NFin.pt n) :=
    Subcomplex.lift c₁ (range_le_fibre _ _ _ (by
      change c₁ ≫ (schemeFibre q X).ι ≫ q ≫ operatorBase.toFinPointed = _
      rw [← Category.assoc c₁, Subcomplex.lift_ι, ← Category.assoc, fibre_ι_comp, SSet.const_comp]
      rfl))
  have h : ((fibre (schemeFibreProj q X) (NFin.pt n)).ι ≫ (schemeFibre q X).ι) ≫ q =
      SSet.const (operatorBase.pt X n) := by
    rw [Category.assoc, (isPullback_schemeFibreProj q X).w, ← Category.assoc, fibre_ι_comp,
      SSet.const_comp]
    congr 1
  refine ⟨c, ⟨Subcomplex.lift _ (range_le_fibre _ _ _ h), ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (fibre q (operatorBase.pt X n)).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc]
    simp only [c, c₁, Subcomplex.lift_ι, Category.id_comp]
  · rw [← cancel_mono (fibre (schemeFibreProj q X) (NFin.pt n)).ι,
      ← cancel_mono (schemeFibre q X).ι]
    simp only [c, c₁, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
  · simp only [c, c₁, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

end AlgebraicGeometry.Scheme
