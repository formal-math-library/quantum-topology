import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedPairs
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius

/-!
# Algebras of a region label surfaces inside it

A Δ-separable symmetric Frobenius algebra of the category of one region, paired with the unit,
labels a wall from the region to itself.

## Main results

* `DefectTQFT.RTDefect.exists_wallLabel_of_regionAlgebra`
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat
open scoped CategoryTheory.Obj

noncomputable section

universe v

namespace DefectTQFT.RTDefect

attribute [local instance] FrobeniusObj.instTensorUnit Functor.obj.instComonObj FrobeniusObj.map

/-- A Δ-separable symmetric algebra of the category of one region labels a wall from the region
to itself, through its pairing with the unit. -/
theorem exists_wallLabel_of_regionAlgebra {k : Type v} [Field k] {ι : Type (v + 1)}
    {C : ι → Type (v + 1)} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
    [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    (P : ∀ i j, FoldedProduct k (θ i) (θ j)) (i : ι) (hθ : IsRibbon (θ i))
    (hP : IsRibbon (P i i).twist) (A : C i) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ i) hθ.1; IsDeltaSeparableSymmetric A) :
    ∃ x : WallLabel P, x.source = i ∧ x.target = i ∧
      HEq x.surface.obj ((P i i).pairing.obj (A, 𝟙_ (C i))) := by
  rw [isDeltaSeparableSymmetric_iff hθ] at hA
  let _ : BraidedCategory (C i × RevBraided (C i)) :=
    { braiding := fun p q => (β_ p.1 q.1).prod (β_ p.2 q.2)
      braiding_naturality_right := fun p _ _ f =>
        Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
          (BraidedCategory.braiding_naturality_right p.2 f.2)
      braiding_naturality_left := fun f r =>
        Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
          (BraidedCategory.braiding_naturality_left f.2 r.2)
      hexagon_forward := fun p q r =>
        Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
          (BraidedCategory.hexagon_forward p.2 q.2 r.2)
      hexagon_reverse := fun p q r =>
        Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
          (BraidedCategory.hexagon_reverse p.2 q.2 r.2) }
  let F : C i × RevBraided (C i) ⥤ (P i i).carrier := (P i i).pairing
  let _ : F.Monoidal := (P i i).pairingMonoidal
  let _ : F.Braided :=
    { toMonoidal := (P i i).pairingMonoidal
      braided := fun p q => (P i i).isProdBraided p.1 q.1 p.2 q.2 }
  let a : C i × RevBraided (C i) := (A, 𝟙_ (RevBraided (C i)))
  let _ : FrobeniusObj a := prodFrobenius A (𝟙_ (RevBraided (C i)))
  let τ : 𝟭 (C i × RevBraided (C i)) ≅ 𝟭 (C i × RevBraided (C i)) :=
    NatIso.ofComponents (fun p => ((θ i).app p.1).prod ((RevBraided.twist (θ i)).app p.2))
      fun f => Prod.ext ((θ i).hom.naturality f.1) ((RevBraided.twist (θ i)).hom.naturality f.2)
  refine ⟨⟨i, i,
    { obj := F.obj a
      frobenius := FrobeniusObj.map F a
      isDeltaSeparableSymmetric :=
        isDeltaSeparableSymmetric_image F τ hP a ((P i i).isProdTwist A (𝟙_ (C i)))
          (Prod.ext hA.1 (λ_ (𝟙_ (RevBraided (C i)))).inv_hom_id)
          (Prod.ext hA.2 (unit_pairing_symm (C := RevBraided (C i))
            ((RevBraided.isRibbon_twist_iff (θ := θ i)).2 hθ))) }⟩, rfl, rfl, HEq.rfl⟩

end DefectTQFT.RTDefect

end
