import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.FreeBimodules

/-!
# There are bimodules

The free bimodules on the objects underlying an algebra lie over all objects of `Δᵐ`.

## Main results

* `Checks.MoritaMapping.nonempty_deltaUnderlying_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}

/-- **There is a bimodule** between two algebras: the free one on the first of them. -/
theorem nonempty_deltaUnderlying_proj (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B) :
    Nonempty ((deltaUnderlying m (deltaBimodules.proj p A B) : SSet.{u}) _⦋0⦌) := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} m) := inferInstanceAs (Quasicategory (nerve _))
  have := (isCoCartesianFibration_middlePart hp.isCoCartesianFibration).1
  have hV := quasicategory_of_innerFibration (middlePart.proj p)
  have := innerFibration_proj hA.1 hB.1
  have hD := quasicategory_of_innerFibration (deltaBimodules.proj p A B)
  obtain ⟨F, -, hF, -⟩ := exists_isRelativeLeftAdjoint_bimoduleValue hp hA hB hV hD
  let s : NDelta.{u} m ⟶ middlePart p := pullback.lift (middleBase.{u} m ≫ A) (𝟙 _) (by
    rw [Category.assoc, hA.1, Category.comp_id, Category.id_comp])
  have hs : s ≫ F.hom ≫ deltaBimodules.proj p A B = 𝟙 _ := by rw [hF, pullback.lift_snd]
  let t := NDelta.corolla.{u} m
  exact ⟨⟨F.hom.app _ (s.app _ t), (vertex_mem_fibre_iff _ _ _).2
    (congrArg (fun φ : NDelta.{u} m ⟶ NDelta.{u} m => φ.app _ t) hs)⟩⟩

end Checks.MoritaMapping

end
