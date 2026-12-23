import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsIso
import Canon.PrTensor.Bimodule

/-!
# Isomorphisms of cocontinuous balanced functors on generators

Two cocontinuous `W`-balanced functors on `M × N` are compared on generators: functors
`V : Y ⥤ M` and `V' : Y' ⥤ N` that are dense for cocontinuous functors and commute with the
actions through a dense monoidal functor `U : X ⥤ W`.

* `BraidedDualizability.TensDual.exists_iso_of_restrictData`: an isomorphism between the
  restrictions of the two balanced functors to the generators is the restriction of an
  isomorphism of balanced functors.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensDual

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalRightAction X Y]
  {Y' : Type (u + 1)} [Category.{u} Y'] [MonoidalLeftAction X Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- Two cocontinuous balanced functors on `M × N` whose restrictions to generators are
isomorphic are isomorphic, by an isomorphism that restricts to the given one: the generators
are the objects in the images of dense functors `V : Y ⥤ M` and `V' : Y' ⥤ N` that commute
with the actions through a dense monoidal functor `U : X ⥤ W`. Beyond cocontinuity of the
two functors, the actions of `W` on `M` and on `N` are assumed cocontinuous linear in each
variable. -/
theorem exists_iso_of_restrictData
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V')
    (G₁ G₂ : TensorCat.BalancedFunctor k W M N L)
    (h₁ : IsCocontinuousBilinear k G₁.functor) (h₂ : IsCocontinuousBilinear k G₂.functor)
    (e : (G₁.restrictData r l).Iso (G₂.restrictData r l)) :
    ∃ φ : G₁ ≅ G₂, ∀ (y : Y) (y' : Y'),
      (φ.hom.natTrans.app (V.obj y)).app (V'.obj y') = (e.iso y y').hom := by
  obtain ⟨γ, hγ⟩ := hV.exists_natIso₂ hV' h₁ h₂ (fun y y' => e.iso y y')
    (fun f y' => e.naturality_left f y') (fun y _ _ g => e.naturality_right y g)
  have hγ' : ∀ (y : Y) (y' : Y'),
      (e.iso y y').hom = (γ.hom.app (V.obj y)).app (V'.obj y') := fun y y' => (hγ y y').symm
  have hM' : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M).flip :=
    ⟨hM.2, hM.1⟩
  have key : G₁.balancingNatTrans ≫
        (bifunctorComp₂₃Functor.map γ.hom).app (MonoidalLeftAction.curriedAction W N) =
      (bifunctorComp₁₂Functor.obj (MonoidalRightAction.curriedAction W M).flip).map γ.hom ≫
        G₂.balancingNatTrans := by
    refine hV.natTrans_ext₃ hU hV' (isCocontinuousTrilinear_bifunctorComp₁₂ hM' h₁)
      (isCocontinuousTrilinear_bifunctorComp₂₃ h₂ hN) fun y x y' => ?_
    change (G₁.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
        (γ.hom.app (V.obj y)).app (U.obj x ⊙ₗ V'.obj y') =
      (γ.hom.app (V.obj y ⊙ᵣ U.obj x)).app (V'.obj y') ≫
        (G₂.balancing (V.obj y) (U.obj x) (V'.obj y')).hom
    have h := e.comm y x y'
    rw [BalancedFunctor.restrictData_balancing_hom, BalancedFunctor.restrictData_balancing_hom,
      hγ', hγ'] at h
    dsimp only [BalancedFunctor.restrictData_functor_obj_obj] at h
    have n₁ : (G₁.functor.obj (V.obj y)).map (l.iso x y').inv ≫
          (γ.hom.app (V.obj y)).app (V'.obj (x ⊙ₗ y')) =
        (γ.hom.app (V.obj y)).app (U.obj x ⊙ₗ V'.obj y') ≫
          (G₂.functor.obj (V.obj y)).map (l.iso x y').inv :=
      (γ.hom.app (V.obj y)).naturality (l.iso x y').inv
    have n₂ : (G₁.functor.map (r.iso y x).hom).app (V'.obj y') ≫
          (γ.hom.app (V.obj y ⊙ᵣ U.obj x)).app (V'.obj y') =
        (γ.hom.app (V.obj (y ⊙ᵣ x))).app (V'.obj y') ≫
          (G₂.functor.map (r.iso y x).hom).app (V'.obj y') :=
      congrArg (fun t => t.app (V'.obj y')) (γ.hom.naturality (r.iso y x).hom)
    rw [← cancel_epi ((G₁.functor.mapIso (r.iso y x)).app (V'.obj y')).hom,
      ← cancel_mono ((G₂.functor.obj (V.obj y)).mapIso (l.iso x y').symm).hom]
    simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc] at h ⊢
    rw [← n₁, reassoc_of% n₂, h]
  refine ⟨BalancedFunctor.isoMk γ fun m w n => ?_, fun y y' => hγ y y'⟩
  exact congrArg (fun t => ((t.app m).app w).app n) key

end BraidedDualizability.TensDual
