/-
Strict models of theories that have one restriction.
-/
import Canon.HigherCat.PicardCompletion
import Canon.Lemmas.CircleCore.CommonModels

/-!
# Strict models of theories with one restriction

Let two symmetric monoidal functors agree, up to equivalence, on a part of their source. Then every
strict model of the first one belongs to a strict model of the second one with the same target that
agrees with it on this part on the nose: in an injectively fibrant target homotopies extend.

## Main results

* `AdditionalLemmas.CircleCore.exists_pathGamma_extension`: homotopies extend.
* `AdditionalLemmas.CircleCore.IsStrictModel.exists_agree`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits HomotopicalAlgebra HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {A' A D R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The paths in a diagram as those in a functor from Segal's category. -/
def ofPaths (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    pathDiagram (Functor.uncurry.obj R) ⟶ Functor.uncurry.obj (pathGamma R) where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans
    (((ihom Δ[1]).map_comp _ _).trans (Category.id_comp _).symm)

/-- Nothing changes when one goes to the diagram and back. -/
theorem toPaths_comp_ofPaths : toPaths R ≫ ofPaths R = 𝟙 _ := by
  ext d : 2
  exact Category.comp_id _

/-- **Homotopies extend** along levelwise injections, for functors with values in an injectively
fibrant one. -/
theorem exists_pathGamma_extension (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (ι : A' ⟶ A)
    (hι : ∀ m K, Mono ((ι.app m).app K)) (g : A ⟶ R) (β : A' ⟶ pathGamma R)
    (h : β ≫ pathGamma.ev R 0 = ι ≫ g) :
    ∃ β' : A ⟶ pathGamma R, β' ≫ pathGamma.ev R 0 = g ∧ ι ≫ β' = β := by
  let X := Functor.uncurry.obj R
  let i := Functor.uncurry.map ι
  have (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) : Mono (i.app d) := hι d.1 d.2
  have hi : Mono i := NatTrans.mono_of_mono_app _
  let b := Functor.uncurry.map β ≫ toPaths R
  let v := Functor.uncurry.map g
  have hb : (i ≫ v) ≫ 𝟙 X = b ≫ pathEnd X 0 := by
    ext d : 2
    exact (Category.comp_id _).trans ((congrArg (fun t => (t.app d.1).app d.2) h).symm.trans
      (congrArg (· ≫ pathSpace.ev _ 0) (Category.comp_id _)).symm)
  have sq : CommSq (pullback.lift (i ≫ v) b hb) i (pullback.fst (𝟙 X) (pathEnd X 0)) v :=
    ⟨pullback.lift_fst _ _ _⟩
  have := rlp_pathsFrom_fst (k := 𝟙 X) hR i hi
  let w := sq.lift ≫ pullback.snd (𝟙 X) (pathEnd X 0)
  have hw₀ : w ≫ pathEnd X 0 = v := by
    rw [Category.assoc, ← pullback.condition, Category.comp_id, sq.fac_right]
  have hw : i ≫ w = b := by
    rw [← Category.assoc, sq.fac_left, pullback.lift_snd]
  refine ⟨Functor.currying.functor.preimage (w ≫ ofPaths R), ?_, ?_⟩
  · refine Functor.currying.functor.map_injective ?_
    rw [Functor.map_comp, Functor.map_preimage]
    refine Eq.trans ?_ hw₀
    ext d : 2
    exact congrArg (· ≫ pathSpace.ev _ 0) (Category.comp_id _)
  · refine Functor.currying.functor.map_injective ?_
    rw [Functor.map_comp, Functor.map_preimage]
    change i ≫ w ≫ ofPaths R = _
    rw [← Category.assoc, hw, Category.assoc, toPaths_comp_ofPaths, Category.comp_id]
    rfl

/-- A symmetric monoidal functor to an injectively fibrant target is equivalent to a strict one. -/
theorem exists_π₀_mk_ofNatTrans (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (T : (symmMonoidalFun A R).Obj) : ∃ g : A ⟶ R,
      SSet.π₀.mk (X := (symmMonoidalFun A R).core) T =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans g) := by
  obtain ⟨r, hr⟩ := exists_resolution_retraction hR
  refine ⟨symmMonoidalFun.strictify T ≫ r, ?_⟩
  have h := congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp A r))
    (FurtherTheory.π₀_mk_postcompObj_resolutionUnit T)
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (h.trans (congrArg SSet.π₀.mk
    (FurtherTheory.postcompObj_ofNatTrans (symmMonoidalFun.strictify T) r)))
  refine Eq.symm ((postcomp_postcomp T (symmMonoidalFun.resolutionUnit R) r).trans ?_)
  rw [hr]
  exact Subtype.ext (funext fun _ => funext fun _ => Category.comp_id _)

/-- The restriction of a strict functor. -/
theorem restrictAlong_ofNatTrans (ι : A' ⟶ A) (f : A ⟶ R) :
    (symmMonoidalFun.restrictAlong ι R).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans f) =
      symmMonoidalFun.ofNatTrans (ι ≫ f) := by
  refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  rw [Functor.map_comp, whiskerRight_fst_assoc]

/-- Restriction commutes with functors out of the target. -/
theorem restrictAlong_postcomp (ι : A' ⟶ A) (j : D ⟶ R) (T : (symmMonoidalFun A D).Obj) :
    (symmMonoidalFun.restrictAlong ι R).app (op ⦋0⦌)
        ((symmMonoidalFun.postcomp A j).app (op ⦋0⦌) T) =
      (symmMonoidalFun.postcomp A' j).app (op ⦋0⦌)
        ((symmMonoidalFun.restrictAlong ι D).app (op ⦋0⦌) T) := by
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext L x
  rfl

/-- **Theories with one restriction have strict models with one restriction.** -/
theorem IsStrictModel.exists_agree {T T' : (symmMonoidalFun A D).Obj} {j : D ⟶ R} {f : A ⟶ R}
    (h : IsStrictModel T j f) (ι : A' ⟶ A) (hι : ∀ m K, Mono ((ι.app m).app K))
    (hT : SSet.π₀.mk ((symmMonoidalFun.restrictAlong ι D).app (op ⦋0⦌) T) =
      SSet.π₀.mk ((symmMonoidalFun.restrictAlong ι D).app (op ⦋0⦌) T')) :
    ∃ f' : A ⟶ R, IsStrictModel T' j f' ∧ ι ≫ f' = ι ≫ f := by
  obtain ⟨g, hg⟩ := exists_π₀_mk_ofNatTrans h.fibrant
    ((symmMonoidalFun.postcomp A j).app (op ⦋0⦌) T')
  have e : SSet.π₀.mk (X := (symmMonoidalFun A' R).core) (symmMonoidalFun.ofNatTrans (ι ≫ g)) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (ι ≫ f)) := by
    have h₁ := congrArg (SSet.mapπ₀ (symmMonoidalFun.restrictAlong ι R)) hg
    have h₂ := congrArg (SSet.mapπ₀ (symmMonoidalFun.restrictAlong ι R)) h.component
    have h₃ := congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp A' j)) hT
    exact (congrArg SSet.π₀.mk (restrictAlong_ofNatTrans ι g)).symm.trans (h₁.symm.trans
      ((congrArg SSet.π₀.mk (restrictAlong_postcomp ι j T')).trans (h₃.symm.trans
        ((congrArg SSet.π₀.mk (restrictAlong_postcomp ι j T)).symm.trans
          (h₂.trans (congrArg SSet.π₀.mk (restrictAlong_ofNatTrans ι f)))))))
  obtain ⟨β, h₀, h₁⟩ := exists_strict_homotopy h.fibrant e
  obtain ⟨β', h₀', h₁'⟩ := exists_pathGamma_extension h.fibrant ι hι g β h₀
  refine ⟨β' ≫ pathGamma.ev R 1, ⟨h.fibrant, h.point, h.weakEquivalence, ?_⟩, ?_⟩
  · have k := π₀_mk_postcomp_ev h.kanComplex (symmMonoidalFun.ofNatTrans β')
    have k₀ := congrArg SSet.π₀.mk (FurtherTheory.postcompObj_ofNatTrans β' (pathGamma.ev R 0))
    have k₁ := congrArg SSet.π₀.mk (FurtherTheory.postcompObj_ofNatTrans β' (pathGamma.ev R 1))
    exact hg.trans ((congrArg (fun t => SSet.π₀.mk (symmMonoidalFun.ofNatTrans t)) h₀').symm.trans
      (k₀.symm.trans (k.trans k₁)))
  · rw [← Category.assoc, h₁', h₁]

end AdditionalLemmas.CircleCore

end
