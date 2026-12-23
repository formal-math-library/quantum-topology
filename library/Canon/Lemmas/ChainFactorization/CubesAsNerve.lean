/-
The operadic nerve of unions of cubes as a symmetric monoidal ∞-category.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal

/-!
# Composites of symmetric monoidal functors from unions of cubes

The families of unions of cubes inside the framed manifolds and their operadic nerve agree as
symmetric monoidal ∞-categories, and composites of symmetric monoidal functors are symmetric
monoidal.

## Main results

* `ChainFactorization.isSymMonFunctor_cubesAsNerve`
* `ChainFactorization.isSymMonFunctor_trans`
-/

open CategoryTheory InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

/-- The identification of the families of unions of cubes with an operadic nerve is symmetric
monoidal. -/
theorem isSymMonFunctor_cubesAsNerve (n : ℕ) :
    IsSymMonFunctor (cubeFamilies.proj n)
      (OperadicNerve.proj (CubeObj.points n) CubeObj.continuous_comp) (cubesAsNerve n).hom := by
  refine isSymMonFunctor_iso_over _ ?_
  rw [cubesAsNerve, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, ← CubeObj.nerveIso_hom_comp_proj, Iso.inv_hom_id_assoc,
    ← RectFam.nerveIso_hom_comp_proj, Iso.inv_hom_id_assoc]

/-- A composite of symmetric monoidal maps is one. -/
theorem isSymMonFunctor_trans {C D E : SSet.{1}} {p : C ⟶ NFin.{1}} {q : D ⟶ NFin.{1}}
    {r : E ⟶ NFin.{1}} {F : C ⟶ D} {G : D ⟶ E} (hF : IsSymMonFunctor p q F)
    (hG : IsSymMonFunctor q r G) : IsSymMonFunctor p r (F ≫ G) :=
  ⟨by rw [Category.assoc, hG.1, hF.1], fun e he => hG.2 _ (hF.2 e he)⟩

end ChainFactorization
