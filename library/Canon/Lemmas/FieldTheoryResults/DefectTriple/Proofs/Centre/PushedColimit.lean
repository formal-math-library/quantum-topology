/-
Colimits of cylinders pushed to their end.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.CoCartesianTransformationColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Colimits of cylinders pushed along coCartesian edges

Let a cylinder in the total space of an inner fibration be pushed along coCartesian edges, keeping
its end fixed, to a cylinder that is equivalent, keeping the end, to a colimit cylinder.  Then it
is a colimit cylinder as soon as its image in the base is one (compare Lurie, *Higher topos
theory*, 4.3.1.9).

## Main results

* `FieldTheoryResults.DefectTriple.isColimitCylinder_of_pushed`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {K V S : SSet.{u}} [Quasicategory V] [Quasicategory S]

/-- **A pushed cylinder is a colimit cylinder with its end.** -/
theorem isColimitCylinder_of_pushed (q : V ⟶ S) [InnerFibration q] {g : K ⊗ Δ[1] ⟶ V}
    {z : V _⦋0⦌} (G L : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ V) (hG₀ : ι₀ ≫ G = g)
    (hG₁ : ι₁ ▷ Δ[1] ≫ G = SSet.const z)
    (hGc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] ≫ G)))
    (hbase : SSet.IsColimitCylinder (g ≫ q) (q.app _ z))
    (hL₀ : ι₀ ≫ L = ι₁ ≫ G) (hL₁ : ι₁ ▷ Δ[1] ≫ L = SSet.const z)
    (hLi : ∀ y, V.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ L)))
    (hk : SSet.IsColimitCylinder (ι₁ ≫ L) z) : SSet.IsColimitCylinder g z := by
  let swap : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have hF : SSet.IsColimitCylinder (ι₁ ≫ G) z := by
    rw [← hL₀]
    refine (IsColimitCylinder.iff_of_homotopy (Homotopy.ofCylinder L rfl rfl)
      ((isInvertibleTransformation_iff_isInvertible (Homotopy.ofCylinder L rfl rfl)).1
        fun y => (isInvertibleEdge_iff_edge _).2 (hLi y))
      (Edge.id z) ⟨(Edge.InvStruct.invStructId z).ofEq rfl⟩ (hL₁.trans ?_)).2 hk
    rw [SSet.Edge.id_edge, ← SSet.yonedaEquiv_const_one, Equiv.symm_apply_apply, comp_const]
  have h₁ : ι₁ ≫ swap = (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have h₀ : ι₀ ≫ swap = (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have hF' : (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ swap = ι₁ :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have hD' : (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ swap = ι₀ :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have := isColimitCocone_of_coCartesian_components q (G := swap ≫ G) (z := z)
    (by rw [reassoc_of% h₁, hG₁]) (fun k => by rw [reassoc_of% h₀]; exact hGc k)
    (by rw [reassoc_of% hF']; exact isColimitCocone_iff_isColimitCylinder.2 hF)
    (by
      rw [Category.assoc, ← Category.assoc _ swap, hD', ← Category.assoc, hG₀]
      exact isColimitCocone_iff_isColimitCylinder.2 hbase)
  rw [reassoc_of% hD', hG₀] at this
  exact isColimitCocone_iff_isColimitCylinder.1 this

end FieldTheoryResults.DefectTriple

end
