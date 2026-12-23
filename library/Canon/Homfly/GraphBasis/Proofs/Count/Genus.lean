/-
The dimension of the fillings with loops round the holes.
-/
import Canon.Homfly.GraphBasis.Proofs.Count.RingPairing
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.Contraction
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.FusionWeight

/-!
# Fillings with loops counted by the genus weight

The morphisms from the unit into a row and `n` pairs of loop feet, summed over the colours of the
loops, are counted by the weight of the row in genus `n`.

## Main results

* `SkeinStructure.GraphBasis.sum_finrank_lowerLoops`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Module

universe w v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {ι : Type*} [Fintype ι]
  {V : ι → C} {dual : ι → ι}

/-- **The fillings with `n` loops are as many as the weight of their row in genus `n`.** -/
theorem sum_finrank_lowerLoops (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) :
    ∀ (n : ℕ) (R : C) (l : List ι), Nonempty (R ≅ tensorList (l.map V)) →
      ∑ a : Fin n → ι, finrank k (𝟙_ C ⟶ R ⊗ lowerLoops n fun i => V (a i)) =
        genusWeight dual (fusionWeight k V) n l
  | 0, R, l, ⟨u⟩ => by
    rw [Fintype.sum_unique, genusWeight, fusionWeight_coe]
    exact (Linear.homCongr k (Iso.refl _) (ρ_ R ≪≫ u)).finrank_eq
  | n + 1, R, l, ⟨u⟩ => by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => ι), Fintype.sum_prod_type, genusWeight]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨w⟩ := hdual i
    rw [Multiset.cons_coe, Multiset.cons_coe,
      ← sum_finrank_lowerLoops hdual n (R ⊗ (((V i)ᘁ : C) ⊗ V i)) (i :: dual i :: l)
        ⟨β_ R _ ≪≫ whiskerRightIso (β_ _ (V i)) R ≪≫ α_ (V i) _ R ≪≫
          whiskerLeftIso (V i) (whiskerRightIso w R ≪≫ whiskerLeftIso _ u ≪≫
            (tensorListCons (V (dual i)) _).symm) ≪≫ (tensorListCons (V i) _).symm⟩]
    exact Finset.sum_congr rfl fun a _ =>
      (Linear.homCongr k (Iso.refl _) (α_ R (((V i)ᘁ : C) ⊗ V i) _).symm).finrank_eq

end SkeinStructure.GraphBasis

end
