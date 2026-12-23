import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

/-- A full sub-simplicial set of a quasi-category is a quasi-category: a horn in it has all its
vertices there, hence so has any filler.
See more: ours (auxiliary: a fact on full sub-simplicial sets, used for `S_*`).
Catalogue: ht-def-category-of-pointed-spaces. -/
theorem fullSubcomplex_isQuasicategory {X : SSet.{u}} [X.Quasicategory] (S : X _⦋0⦌ → Prop) :
    (fullSubcomplex X S : SSet.{u}).Quasicategory where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (fullSubcomplex X S).ι) h0 hn
    have hr : Subcomplex.range σ ≤ fullSubcomplex X S := by
      rintro m _ ⟨y, rfl⟩ f
      have hv : (Δ[n + 2] : SSet.{u}).map f.op y ∈ (Λ[n + 2, i]).obj (Opposite.op ⦋0⦌) := by
        simp only [horn_obj_zero, Set.top_eq_univ, Set.mem_univ]
      have e : σ.app _ ((Δ[n + 2] : SSet.{u}).map f.op y) = (σ₀.app _ ⟨_, hv⟩).1 :=
        (congrArg (fun g => g.app _ (⟨_, hv⟩ : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌)) hσ).symm
      rw [← NatTrans.naturality_apply, e]
      simpa only [op_id, Functor.map_id_apply] using (σ₀.app _ ⟨_, hv⟩).2 (𝟙 _)
    exact ⟨Subcomplex.lift σ hr, by rw [← cancel_mono (fullSubcomplex X S).ι]; exact hσ⟩

/-- The ∞-category `S_*` of pointed spaces is a quasi-category: a full sub-simplicial set of the
quasi-category `Fun(Δ¹, S)`.
See more: Groth, A short course on ∞-categories, Examples 5.2(i), special case.
See more: Lurie, Higher Topos Theory, Definition 7.2.2.1 (the model of `S_*`).
Catalogue: ht-def-category-of-pointed-spaces. -/
theorem quasicategory_infinityCategoryOfPointedSpaces :
    infinityCategoryOfPointedSpaces.{u}.Quasicategory :=
  haveI := quasicategory_infinityCategoryOfSpaces.{u}
  fullSubcomplex_isQuasicategory _

attribute [local instance] quasicategory_infinityCategoryOfSpaces
  quasicategory_infinityCategoryOfPointedSpaces

end SSet
