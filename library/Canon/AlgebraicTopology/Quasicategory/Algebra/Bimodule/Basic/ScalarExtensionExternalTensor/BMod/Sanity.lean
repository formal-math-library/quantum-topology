import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic.ScalarExtensionExternalTensor.BMod

universe u

noncomputable section

namespace SSet.BModTensorSanity

open CategoryTheory Limits MonoidalCategory Simplicial

/-- The bifunctor multiplies: it carries `(⟨2⟩, a₋(⟨3⟩))` to `⟨2⟩ ∧ ⟨3⟩ = ⟨6⟩`; fails if the
`N(Fin∗)` coordinate were dropped (`(⟨k⟩, X) ↦ p(X)`, which gives `⟨3⟩`).
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
theorem bmodTensorBifunctor_two_three :
    bmodTensorBifunctor.{u}.app _ (finStarVertex 2, (bmAlgColour 0).app _ (assVertex 3)) =
      finStarVertex 6 :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- `N ⊠ N'` in `BMod(C)^⊗` lies over `⟨1⟩`.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
theorem bmodExternalTensor_tensorObj_over {C : SSet.{u}} {q : C ⟶ finPointedNerve.{u}}
    {N N' : (algebraTensorOperad bmProj bmodTensorBifunctor (𝟙 _) q : SSet.{u}) _⦋0⦌}
    (T : BModExternalTensorProduct q N N') :
    (algebraTensorProj bmProj bmodTensorBifunctor (𝟙 _) q).app _ T.tensorObj = finStarVertex 1 :=
  T.tensor_active.2

/-- `N ⊠ N'` in `BMod(C)^⊗` is not the pair `(N, N')` (over `⟨1⟩`, not `⟨2⟩`).
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
theorem bmodExternalTensor_tensorObj_ne_pair {C : SSet.{u}} {q : C ⟶ finPointedNerve.{u}}
    {N N' : (algebraTensorOperad bmProj bmodTensorBifunctor (𝟙 _) q : SSet.{u}) _⦋0⦌}
    (T : BModExternalTensorProduct q N N') : T.tensorObj ≠ T.pair := by
  intro h
  have h1 := bmodExternalTensor_tensorObj_over T
  have h2 : (algebraTensorProj bmProj bmodTensorBifunctor (𝟙 _) q).app _ T.pair =
      finStarVertex 2 := by
    have h : (algebraTensorProj bmProj bmodTensorBifunctor (𝟙 _) q).app _
        ((algebraTensorOperad bmProj bmodTensorBifunctor (𝟙 _) q : SSet.{u}).δ 1 (T.proj 0)) =
        finPointedNerve.{u}.δ 1
          ((algebraTensorProj bmProj bmodTensorBifunctor (𝟙 _) q).app _ (T.proj 0)) :=
      ConcreteCategory.congr_hom ((algebraTensorProj bmProj bmodTensorBifunctor (𝟙 _) q).naturality
        (SimplexCategory.δ 1).op) (T.proj 0)
    rw [← T.proj_src 0, h, (T.proj_inert 0).1]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  rw [h, h2] at h1
  have h3 : (2 : ℕ) = 1 := congrArg (fun v => v.down.obj 0) h1
  omega

end SSet.BModTensorSanity
