/-
The endomorphisms of the unit as semisimple linear categories.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.VectorLoops
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Inclusion
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.LoopGammaMonoidal

/-!
# The endomorphisms of the unit as semisimple linear categories

Let the 1-morphisms from each unit of a symmetric monoidal 3-category to itself be semisimple linear
categories. Then so are the objects of every complete model of the endomorphisms of the unit, the
unit being the vector spaces.

## Main results

* `FurtherProofs.CatC.hasVectorObjects_loops`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherFusion FurtherNotions

noncomputable section

namespace FurtherProofs.CatC

/-- Two objects of the value at `⟨0⟩` of a symmetric monoidal object lie in one component. -/
theorem π₀_mk_eq_of_isSymmetricMonoidal {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hA : IsSymmetricMonoidal A) (e e' : (A.obj (0 : ℕ)).Obj) : SSet.π₀.mk e = SSet.π₀.mk e' :=
  π₀_mk_eq_of_isWeakEquivalence_toUnit (hA.isWeakEquivalence_toUnit_obj_zero _) e e'

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {hA : IsSymmetricMonoidalComplete A}
  (hT : HasVectorLoops hA)
include hT

/-- The endomorphisms of the unit in a space levelwise equivalent to `A`. -/
theorem hasVectorObjects_loops_of_resolution {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hR : IsSymmetricMonoidal R) (hR₁ : IsCompleteNFoldSegal (R.obj (1 : ℕ))) {ρ : A ⟶ R}
    (hρ : ∀ m K, IsWeakEquivalence ((ρ.app m).app K)) (e : (R.obj (0 : ℕ)).Obj)
    {L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hL : ∀ m, IsCompleteNFoldSegal (L.obj m))
    {r : loopGamma 1 R e ⟶ L} (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K))
    (b : (L.obj (0 : ℕ)).Obj) : HasVectorObjects (hL (1 : ℕ)) (gammaBase L b (1 : ℕ)) := by
  obtain ⟨e₀⟩ := nonempty_obj_zero hA
  have hg : IsEquivalentObj (R.obj (1 : ℕ)) (objMap (ρ.app (1 : ℕ)) (gammaBase A e₀ (1 : ℕ)))
      (gammaBase R e (1 : ℕ)) := by
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hR₁ _ _).2 ?_
    rw [objMap_app_gammaBase]
    exact congrArg (SSet.mapπ₀ ((R.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3))))
      (π₀_mk_eq_of_isSymmetricMonoidal hR _ _)
  have hb : IsEquivalentObj (L.obj (1 : ℕ)) (objMap (r.app (1 : ℕ))
      ((R.obj (1 : ℕ)).idHom (gammaBase R e (1 : ℕ)))) (gammaBase L b (1 : ℕ)) := by
    let b₀ : ((loopGamma 1 R e).obj (0 : ℕ)).Obj := (R.obj (0 : ℕ)).idHom (gammaBase R e (0 : ℕ))
    have h₀ : gammaBase (loopGamma 1 R e) b₀ (1 : ℕ) =
        (R.obj (1 : ℕ)).idHom (gammaBase R e (1 : ℕ)) :=
      objMap_homSpaceMapOfEq_idHom _ (objMap_map_gammaBase R e (SegalGamma.unitHom (1 : ℕ)))
    obtain ⟨c, hc⟩ := (hr (0 : ℕ) (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk b)
    obtain ⟨b', rfl⟩ := SSet.π₀.mk_surjective c
    have h₁ := π₀_mk_eq_of_isSymmetricMonoidal (hR.loopGamma (k := 1) e) b₀ b'
    have h₂ : SSet.π₀.mk (objMap (r.app (0 : ℕ)) b₀) = SSet.π₀.mk b :=
      (congrArg (SSet.mapπ₀ ((r.app (0 : ℕ)).app (op (zeroIndex 2)))) h₁).trans hc
    rw [← h₀, objMap_app_gammaBase]
    exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (hL (1 : ℕ)) _ _).2
      (congrArg (SSet.mapπ₀ ((L.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 2)))) h₂)
  have h := (hasVectorObjects_homSpace_iff (hA.2 (1 : ℕ)) hR₁ (ρ.app (1 : ℕ)) rfl
    (isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl (fun M => (hA.2 (1 : ℕ)).2.1 M.unop)
      (fun M => hR₁.2.1 M.unop) (hρ (1 : ℕ)))).1 (hT ⟨hA.1, e₀, IsEquivalentObj.refl _ _⟩)
  exact (hasVectorObjects_iff (isCompleteNFoldSegal_homSpace hR₁ _ _) (hL (1 : ℕ)) (r.app (1 : ℕ))
    (hr (1 : ℕ)) hb).1 (h.of_isEquivalentObj hR₁ hg)

/-- **The endomorphisms of the unit** are, in any complete model, semisimple linear categories; the
unit is the category of vector spaces. -/
theorem hasVectorObjects_loops
    (e : ((symmMonoidalFun.resolution A).obj (0 : ℕ)).Obj)
    {L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hL : ∀ m, IsCompleteNFoldSegal (L.obj m))
    {r : loopGamma 1 (symmMonoidalFun.resolution A) e ⟶ L}
    (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K)) (b : (L.obj (0 : ℕ)).Obj) :
    HasVectorObjects (hL (1 : ℕ)) (gammaBase L b (1 : ℕ)) :=
  have hρ := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A
  hasVectorObjects_loops_of_resolution hT ((isSymmetricMonoidal_iff_of_levelwise
    (symmMonoidalFun.resolutionUnit A) (fun m k => (hA.2 m).2.1 k.unop)
      (fun _ _ => inferInstance) hρ).1 hA.1)
    (FurtherProofs.TVRT.isCompleteNFoldSegal_resolution (hA.2 (1 : ℕ))) hρ e hL hr b

end FurtherProofs.CatC
