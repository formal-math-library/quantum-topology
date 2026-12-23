/-
Colimits along maps with the same image under a trivial fibration.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.RightFibrationConservative
import Canon.Lemmas.Export.Higher.TrivialFibration

/-!
# Colimits along maps with the same image under a trivial fibration

Two maps into the source of a trivial fibration with the same image are joined by a homotopy
whose tracks lie over degenerate edges, hence are invertible: a cocone has a colimit restricted
along one exactly if it has one restricted along the other.

## Main results

* `SSet.IsColimitCylinder.precomp_iff_of_comp_trivialFibration_eq`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace SSet

/-- A trivial fibration is a right fibration. -/
theorem isRightFibration_of_trivialFibrations {E B : SSet.{u}} {p : E ⟶ B}
    (hp : trivialFibrations p) : IsRightFibration_o p :=
  fun n i _ ↦ hp Λ[n + 1, i].ι (MorphismProperty.monomorphisms.infer_property _)

/-- A cocone restricted along two maps with the same image under a trivial fibration has a colimit
for one exactly if for the other. -/
theorem IsColimitCylinder.precomp_iff_of_comp_trivialFibration_eq {K E B X : SSet.{u}}
    [Quasicategory X] [Quasicategory E] {p : E ⟶ B} (hp : trivialFibrations p) (f g : K ⟶ E)
    (h : f ≫ p = g ≫ p) {k : E ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = SSet.const z) :
    IsColimitCylinder (f ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder (g ▷ Δ[1] ≫ k) z := by
  have hv : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) ≠
      stdSimplex.obj₀Equiv.symm 1 := fun e ↦
    absurd (stdSimplex.obj₀Equiv.symm.injective e) (by decide)
  obtain ⟨H, h₀, h₁, hH⟩ := Export.exists_interval_homotopy hp hv f g h
  let H' : K ⊗ Δ[1] ⟶ E := lift (snd _ _) (fst _ _) ≫ H
  have e₀ : ι₀ ≫ H' = f := by
    rw [← h₀]
    exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have e₁ : ι₁ ≫ H' = g := by
    rw [← h₁]
    exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [← e₀, ← e₁]
  refine precomp_iff_of_homotopy hk H' fun x ↦ ?_
  let e : Edge _ _ := Edge.mk' (H'.app (op ⦋1⦌) (K.σ 0 x, stdSimplex.objMk₁ 1))
  have he : p.app _ e.edge = B.σ 0 (p.app _ (f.app _ x)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋1⦌))
      ((stdSimplex.objMk₁ 1, K.σ 0 x) : (Δ[1] ⊗ K : SSet.{u}).obj (op ⦋1⦌))).trans ?_
    show p.app _ (f.app _ (K.σ 0 x)) = _
    exact (congrArg (p.app _) (NatTrans.naturality_apply f (SimplexCategory.σ 0).op x)).trans
      (NatTrans.naturality_apply p (SimplexCategory.σ 0).op _)
  have hE : IsEquivalenceEdge_o e :=
    (isRightFibration_of_trivialFibrations hp).isEquivalenceEdge_of_map e
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' (B.σ 0 (p.app _ (f.app _ x)))) he.symm
        (isEquivalenceEdge_σ _))
  obtain ⟨I⟩ := hE
  exact isEquivalenceEdge_of_edge_eq (e := e.map (ι₀ ≫ k)) rfl ⟨I.map (ι₀ ≫ k)⟩

end SSet

end
