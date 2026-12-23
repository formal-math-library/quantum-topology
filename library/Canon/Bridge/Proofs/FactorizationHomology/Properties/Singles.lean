import Canon.Bridge.Proofs.FactorizationHomology.Properties.TransportUnique
import Canon.FactorizationHomology.CubeFamilies
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.SingleCubes
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Symmetric monoidal maps are determined on families of single cubes

Two symmetric monoidal maps on the families of unions of cubes that are naturally equivalent
over the base on the families of single cubes are naturally equivalent over it, as soon as every
family of unions receives a coCartesian edge, natural in it, from a family of single cubes.

## Main results

* `FactorizationHomology.areNaturallyEquivalentOver_of_singleCubes`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

variable {V : SSet.{w}} {q : V ⟶ NFin.{w}} {A B : (cubeFamilies.{w} n : SSet.{w}) ⟶ V}

/-- Two symmetric monoidal maps on the families of unions of cubes that agree up to natural
equivalence over the base on the families of single cubes agree up to natural equivalence over
the base. -/
theorem areNaturallyEquivalentOver_of_singleCubes (hq : IsCoCartesianFibration q)
    (hA : IsSymMonFunctor (cubeFamilies.proj n) q A)
    (hB : IsSymMonFunctor (cubeFamilies.proj n) q B)
    (H : (cubeFamilies.{w} n : SSet.{w}) ⊗ Δ[1] ⟶ (cubeFamilies.{w} n : SSet.{w}))
    (h₁ : ι₁ ≫ H = 𝟙 _)
    (hs : ∀ v i, (FrOp.family ((ι₀ ≫ H).app _ v).1).piece i = Sum.inl 1)
    (hH : ∀ v, IsCoCartesianEdge (cubeFamilies.proj.{w} n)
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H)))
    (h : AreNaturallyEquivalentOver q ((singleCubes n).ι ≫ A) ((singleCubes n).ι ≫ B)) :
    AreNaturallyEquivalentOver q A B := by
  have := hq.1
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let S : (cubeFamilies.{w} n : SSet.{w}) ⟶ (singleCubes.{w} n : SSet.{w}) :=
    Subcomplex.lift (ι₀ ≫ H) (range_le_fullSubcomplex _ fun v => hs v)
  have hS : S ≫ (singleCubes n).ι = ι₀ ≫ H := Subcomplex.lift_ι _ _
  have key : ∀ (F : (cubeFamilies.{w} n : SSet.{w}) ⟶ V),
      IsSymMonFunctor (cubeFamilies.proj n) q F → ∀ v,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H ≫ F)) :=
    fun F hF v => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hF.2 _ (hH v)
  have e := InfinityCat.IsCoCartesianFibration.areNaturallyEquivalentOver_of_transformations hq
    (G := H ≫ A) (G' := H ≫ B)
    ((Category.assoc _ _ _).trans ((congrArg (H ≫ ·) (hB.1.trans hA.1.symm)).trans
      (Category.assoc _ _ _).symm)) (key A hA) (key B hB)
    (by
      have e₁ : ∀ F : (cubeFamilies.{w} n : SSet.{w}) ⟶ V,
          S ≫ (singleCubes n).ι ≫ F = ι₀ ≫ H ≫ F := fun F => by
        rw [← Category.assoc, hS, Category.assoc]
      have e₂ := h.precomp_of_quasicategory S
      rwa [e₁ A, e₁ B] at e₂)
  rwa [← Category.assoc, ← Category.assoc, h₁, Category.id_comp, Category.id_comp] at e

end FactorizationHomology
