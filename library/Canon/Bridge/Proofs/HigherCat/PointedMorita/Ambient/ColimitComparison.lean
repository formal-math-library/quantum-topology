import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitPreservation

/-!
# Comparing cylinders with a colimit cylinder

A colimit cylinder maps to every cylinder under the same diagram which is constant at the end, by
a homotopy constant on the diagram.

## Main results

* `SSet.IsColimitCylinder.exists_comparison`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K X : SSet.{u}} {k k' : K ⊗ Δ[1] ⟶ X} {z z' : X _⦋0⦌}

/-- A colimit cylinder has a homotopy to every cylinder under the same diagram with constant end,
constant on the diagram and an edge at the end. -/
theorem IsColimitCylinder.exists_comparison (hk : IsColimitCylinder k z)
    (hk' : ι₁ ≫ k' = const z') (h₀ : ι₀ ≫ k = ι₀ ≫ k') :
    ∃ (L : Homotopy k k') (a : Edge z z'), ι₀ ▷ Δ[1] ≫ L.h = fst _ _ ≫ ι₀ ≫ k ∧
      ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm a.edge := by
  obtain ⟨H, hH, hη⟩ := hk.exists_homotopy
  let H' : Homotopy (ι₀ ≫ k) (const z') := Homotopy.ofCylinder k' h₀.symm hk'
  let F := ι₀ ≫ k
  obtain ⟨e⟩ := NerveCocone.edge_of_isInitialVertex hη (coconeSpace_o.ofHomotopy H')
  let Φ : Δ[1] ⟶ coconeSpace_o F := yonedaEquiv.symm e.edge
  let G := coconeSpace_o.cylinderOf Φ
  let S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let t : K ⟶ K ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have face : ∀ {w : X _⦋0⦌} (K₁ : Homotopy F (const w)) (j : Δ[0] ⟶ (Δ[1] : SSet.{u})),
      j ≫ Φ = yonedaEquiv.symm (coconeSpace_o.ofHomotopy K₁) →
        (t ≫ K ◁ j) ▷ Δ[1] ≫ G = K₁.h := fun K₁ j hj ↦ by
    rw [comp_whiskerRight_assoc,
      show (K ◁ j) ▷ Δ[1] ≫ G = coconeSpace_o.cylinderOf (j ≫ Φ) from rfl, hj]
    refine (congrArg (t ▷ Δ[1] ≫ ·) (coconeSpace_o.cylinderOf_yonedaEquiv_symm _)).trans ?_
    show t ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ K₁.h = K₁.h
    rw [← comp_whiskerRight_assoc, CartesianMonoidalCategory.lift_fst, id_whiskerRight,
      Category.id_comp]
  have e₀ : ι₀ ≫ S = (t ≫ K ◁ stdSimplex.δ (1 : Fin 2)) ▷ Δ[1] := by
    refine SSet.hom_ext fun m ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Prod.ext (Prod.ext rfl (stdSimplex.objEquiv.injective (by ext i; rfl))) rfl
  have e₁ : ι₁ ≫ S = (t ≫ K ◁ stdSimplex.δ (0 : Fin 2)) ▷ Δ[1] := by
    refine SSet.hom_ext fun m ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Prod.ext (Prod.ext rfl (stdSimplex.objEquiv.injective (by ext i; rfl))) rfl
  let L : Homotopy k k' := Homotopy.ofCylinder (S ≫ G)
    (by rw [← Category.assoc, e₀, face H _ ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      (congrArg yonedaEquiv.symm e.src_eq)), hH])
    (show ι₁ ≫ S ≫ G = H'.h by
      rw [← Category.assoc, e₁, face H' _ ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      (congrArg yonedaEquiv.symm e.tgt_eq))])
  refine ⟨L, e.map (coconeSpace_o.apex F), ?_, ?_⟩
  · show ι₀ ▷ Δ[1] ≫ S ≫ G = _
    rw [← Category.assoc, show ι₀ ▷ Δ[1] ≫ S = ι₀ (X := K ⊗ Δ[1]) from
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, coconeSpace_o.ι₀_cylinderOf]
  · show ι₁ ▷ Δ[1] ≫ S ≫ G = _
    rw [← Category.assoc, show ι₁ ▷ Δ[1] ≫ S = ι₁ (X := K ⊗ Δ[1]) from
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, coconeSpace_o.ι₁_cylinderOf]
    exact congrArg (snd _ _ ≫ ·) (yonedaEquiv_symm_comp _ _)

end SSet
