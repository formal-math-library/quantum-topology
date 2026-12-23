import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Translation
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.InfinityCat.UnderObjectsPullback

/-!
# Coproducts with a point preserve colimits under a vertex

The endomorphism of a quasicategory formed by coproducts with a fixed point `s` carries colimits
in the objects under a vertex to colimits in the objects under its image: wide pushouts go to
wide pushouts.

## Main results

* `InfinityCat.LeftLocalization.pointTriples.isColimitCocone_postcompTo`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

namespace InfinityCat.LeftLocalization.pointTriples

open mappingFibration
open SSet (ι₀ ι₁ ι₀_comp_assoc)

variable {S : SSet.{u}} [SSet.Quasicategory S]

/-- Over every vertex lies an arrow that is final over the ends of arrows: the constant one. -/
theorem exists_isFinalOver_end (d : S _⦋0⦌) :
    ∃ v, ((outgoingArrows S).obj (Over.mk (𝟙 S))).hom.app _ v = d ∧
      IsFinalOver ((outgoingArrows S).obj (Over.mk (𝟙 S))).hom v := by
  let q : pullback (𝟙 S) (arrowSource S) ⟶ S := pullback.snd _ _ ≫ arrowTarget S
  let v₀ : (Δ[0] : SSet.{u}) ⟶ pullback (𝟙 S) (arrowSource S) :=
    pullback.lift (SSet.const d) (SSet.const d ≫ constantArrows S) (by
      rw [Category.assoc, constantArrows_arrowSource, Category.comp_id])
  have hv₀ : v₀ ≫ q = SSet.const d := by
    rw [pullback.lift_snd_assoc, Category.assoc, constantArrows_arrowTarget, Category.comp_id]
  refine ⟨SSet.yonedaEquiv v₀, ?_, ?_⟩
  · change q.app _ _ = d
    rw [← SSet.yonedaEquiv_comp, hv₀, SSet.yonedaEquiv_const]
  change IsFinalOver q _
  intro n σ τ hστ hσ
  let swap : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (snd _ _) (fst _ _)
  let H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ S := swap ≫ uncurry (σ ≫ pullback.snd _ _)
  have hcurry : curry (lift (snd _ _) (fst _ _) ≫ H) = σ ≫ pullback.snd _ _ := by
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp,
      curry_uncurry]
  have hH₁ : ι₁ ≫ H = ∂Δ[n + 1].ι ≫ τ := by
    refine (arrowsFrom.comp_arrowEnd H 1).symm.trans ?_
    rw [hcurry, Category.assoc]
    exact hστ
  let L : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  obtain ⟨H', hH', hH'₁⟩ := exists_cylinder_extension ∂Δ[n + 1]
    (fun x => by simp [SSet.boundary_obj_eq_univ]) H τ hH₁ fun k b _ hb => by
    refine nonempty_invStruct_of_eq (z := d) ?_
    have hb' : b (Fin.last (k + 1)) = Fin.last (n + 1) := by
      have hsurj : Function.Surjective (SSet.stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨j, hj⟩ := hsurj (Fin.last (n + 1))
      exact le_antisymm (Fin.le_last _)
        (hj.symm.le.trans ((SSet.stdSimplex.asOrderHom b).monotone (Fin.le_last j)))
    have e : SSet.const L ≫ σ = v₀ := by
      rw [SSet.const_comp, hσ]
      exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    have key : (lift (SSet.const L) (𝟙 Δ[1]) : (Δ[1] : SSet.{u}) ⟶ _) ≫ H = SSet.const d := by
      have e' : uncurry ((SSet.const L : (Δ[0] : SSet.{u}) ⟶ _) ≫ σ ≫ pullback.snd _ _) =
          snd Δ[1] Δ[0] ≫ SSet.const d := by
        rw [← Category.assoc, e, pullback.lift_snd, constantArrows, uncurry_natural_left,
          uncurry_curry, whiskerLeft_snd]
      rw [uncurry_natural_left] at e'
      refine Eq.trans ?_ ((congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·) e').trans
        (by rw [lift_snd_assoc, SSet.comp_const]))
      rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, SSet.comp_const,
        comp_lift, lift_fst, lift_snd]
    refine Eq.trans (congrArg SSet.yonedaEquiv (Eq.trans ?_ key)) ?_
    · congr 3
      exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hb')
    · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op d) (Subsingleton.elim _ _)
  let l₀ : (Δ[n + 1] : SSet.{u}) ⟶ pullback (𝟙 S) (arrowSource S) :=
    pullback.lift (ι₀ ≫ H') (curry (lift (snd _ _) (fst _ _) ≫ H'))
      ((Category.comp_id _).trans (arrowsFrom.comp_arrowEnd H' 0).symm)
  have hi : ∂Δ[n + 1].ι ≫ l₀ = σ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← ι₀_comp_assoc, hH']
      refine (arrowsFrom.comp_arrowEnd H 0).symm.trans ?_
      rw [hcurry, Category.assoc]
      exact (congrArg (σ ≫ ·) (pullback.condition.symm.trans (Category.comp_id _)))
    · rw [Category.assoc, pullback.lift_snd, ← curry_natural_left, ← hcurry, ← hH',
        ← Category.assoc, ← Category.assoc]
      congr 2
  refine ⟨l₀, hi, ?_⟩
  rw [pullback.lift_snd_assoc]
  exact (arrowsFrom.comp_arrowEnd H' 1).trans hH'₁

/-- **Coproducts with a point preserve colimits under a vertex.** -/
theorem isColimitCocone_postcompTo (s : S _⦋0⦌) (τ : S ⟶ pointTriples s (Over.mk (𝟙 S)))
    (hτ : τ ≫ base s (Over.mk (𝟙 S)) = 𝟙 S)
    (hinit : ∀ a, IsInitialOver (base s (Over.mk (𝟙 S))) (τ.app _ a)) (a : S _⦋0⦌)
    {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ underObjects (𝟙 S) a} {x : (underObjects (𝟙 S) a) _⦋0⦌}
    (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ underObjects.postcompTo (τ ≫ hom s (Over.mk (𝟙 S)))
        (c := (τ ≫ hom s (Over.mk (𝟙 S))).app _ a) rfl)
      ((underObjects.postcompTo (τ ≫ hom s (Over.mk (𝟙 S)))
        (c := (τ ≫ hom s (Over.mk (𝟙 S))).app _ a) rfl).app _ x) :=
  hh.map_underObjects (base s (Over.mk (𝟙 S))) (hom s (Over.mk (𝟙 S))) τ hτ rfl hinit a fun y =>
    underObjects.exists_isFinalOver_of_isPullback (IsPullback.of_hasPullback _ _)
      (leftFibrations_sliceEnd s) exists_isFinalOver_end _ y

end InfinityCat.LeftLocalization.pointTriples
