import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.UnitBimodules
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.UnitFunctors

/-!
# Functors and transformations over the vector spaces

Between bimodule categories over the vector spaces every cocontinuous linear functor is the functor
of a centred bimodule functor, and every natural transformation is one of bimodule functors.

## Main results

* `FurtherNotions.CentredLoops.exists_three`: functors that preserve compact objects are 3-morphisms of
  `BrFus`.
* `FurtherNotions.CentredLoops.fourOf`: natural transformations are 4-morphisms.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability FurtherProofs.WittPowers

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe u

noncomputable section

namespace FurtherNotions.CentredLoops

variable {k : Type u} [Field k]

/-- A natural transformation of bimodule functors commutes with the right action of vector
spaces. -/
theorem rightLineator_comp_app {D : TensCat k} {M N : BimodCatB D (BrTensCat.vect k).toTensCat}
    (F G : M ⟶ N) (t : F.toBimoduleFunctor.toFunctor ⟶ G.toBimoduleFunctor.toFunctor)
    (m : M.carrier) (c : (BrTensCat.vect k).toTensCat.carrier) :
    δᵣ F.toBimoduleFunctor.toFunctor m c ≫ t.app m ⊵ᵣ c =
      t.app (m ⊙ᵣ c) ≫ δᵣ G.toBimoduleFunctor.toFunctor m c := by
  have hF : PrTensor.IsCocontinuousLinear k F.toBimoduleFunctor.toFunctor :=
    ⟨F.toBimoduleFunctor.isRightExactLinear.1, F.toBimoduleFunctor.isRightExactLinear.2.1,
      F.preservesColimits⟩
  refine Canon.CocontinuousModule.hom_ext_of_points
    (isCocontinuousLinear_iff.1 ((M.rightAction_bilinear.2 m).comp k hF)) (V := c)
    fun (s : 𝟙_ (BrTensCat.vect k).toTensCat.carrier ⟶ c) => ?_
  change F.toBimoduleFunctor.toFunctor.map (m ⊴ᵣ s) ≫ _ =
    F.toBimoduleFunctor.toFunctor.map (m ⊴ᵣ s) ≫ _
  rw [δᵣ_naturality_right_assoc, t.naturality_assoc, δᵣ_naturality_right,
    MonoidalRightAction.action_exchange]
  have h (H : M ⟶ N) : δᵣ H.toBimoduleFunctor.toFunctor m
      (𝟙_ (BrTensCat.vect k).toTensCat.carrier) =
        H.toBimoduleFunctor.toFunctor.map (ρᵣ m).hom ≫
          (ρᵣ (H.toBimoduleFunctor.toFunctor.obj m)).inv := by
    rw [Iso.eq_comp_inv, δᵣ_unitality_hom]
  rw [h, h, Category.assoc, Category.assoc, ← t.naturality_assoc,
    MonoidalRightAction.actionUnitIso_inv_naturality_assoc]

variable {S : SubBrTens k} {M N : S.Two (unitOne S) (unitOne S)}

/-- The functor of a 3-morphism. -/
abbrev functorOf (F : S.Three M N) : M.1.carrier ⥤ N.1.carrier :=
  F.1.toHom.toBimoduleFunctor.toFunctor

/-- The functor of a 3-morphism is cocontinuous and linear. -/
theorem isCocontinuousLinear_functorOf (F : S.Three M N) :
    PrTensor.IsCocontinuousLinear k (functorOf F) :=
  ⟨F.1.toHom.toBimoduleFunctor.isRightExactLinear.1,
    F.1.toHom.toBimoduleFunctor.isRightExactLinear.2.1, F.1.toHom.preservesColimits⟩

/-- The functor of a 3-morphism of `BrFus` preserves compact objects. -/
theorem preservesCompactObjects_functorOf (hS : S.IsBrFus) (F : S.Three M N) :
    PreservesCompactObjects (functorOf F) :=
  (hS.2.2.2.2 F.1).1 F.2

/-- A cocontinuous linear functor that preserves compact objects is that of a 3-morphism of
`BrFus`. -/
theorem exists_three (hS : S.IsBrFus) {Φ : M.1.carrier ⥤ N.1.carrier}
    (hΦ : PrTensor.IsCocontinuousLinear k Φ) (hc : PreservesCompactObjects Φ) :
    ∃ F : S.Three M N, functorOf F = Φ := by
  obtain ⟨G, rfl⟩ := exists_bimodHom_vect (M := M.1.toBimodCatB) (N := N.1.toBimodCatB) Φ hΦ
  exact ⟨⟨⟨G, LevelOne.centering_comm_of_vect G⟩, (hS.2.2.2.2 _).2 hc⟩, rfl⟩

/-- A natural transformation is a 4-morphism. -/
def fourOf {F G : S.Three M N} (t : functorOf F ⟶ functorOf G) : F.1 ⟶ G.1 :=
  ⟨t, leftLineator_comp_app F.1.toHom G.1.toHom t, rightLineator_comp_app F.1.toHom G.1.toHom t⟩

end FurtherNotions.CentredLoops
