import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones

/-!
# Cocones along a cylinder

A cocone with constant end on the target of a cylinder restricts to homotopic cocones on the two
ends of the cylinder.

## Main results

* `SSet.isColimitCylinder_ends_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace SSet

variable {A B X : SSet.{u}}

/-- The cocones restricted to the two ends of a cylinder, as a homotopy. -/
def restrictHomotopy (H : A ⊗ Δ[1] ⟶ B) (k : B ⊗ Δ[1] ⟶ X) :
    Homotopy ((ι₀ ≫ H) ▷ Δ[1] ≫ k) ((ι₁ ≫ H) ▷ Δ[1] ≫ k) :=
  Homotopy.ofCylinder
    ((lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) :
      (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ (A ⊗ Δ[1]) ⊗ Δ[1]) ≫ H ▷ Δ[1] ≫ k)
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- A cocone with constant end whose edges along a cylinder at the start are equivalences is a
colimit cocone along one end of the cylinder exactly when it is one along the other. -/
theorem isColimitCylinder_ends_iff [Quasicategory X] (H : A ⊗ Δ[1] ⟶ B) (k : B ⊗ Δ[1] ⟶ X)
    {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z)
    (hinv : ∀ a : A _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' (k.app _
      (H.app _ (A.σ 0 a, stdSimplex.objMk₁ 1),
        (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))))) :
    IsColimitCylinder ((ι₀ ≫ H) ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder ((ι₁ ≫ H) ▷ Δ[1] ≫ k) z := by
  have hconst : ∀ (m : SimplexCategoryᵒᵖ) (w : B.obj m),
      k.app m (w, stdSimplex.const 1 1 _) = (const z).app m w :=
    fun m w => ConcreteCategory.congr_hom (NatTrans.congr_app hk m) w
  refine IsColimitCylinder.iff_of_homotopy (restrictHomotopy H k) ?_ (Edge.id z)
    ⟨Edge.InvStruct.invStructId _⟩ ?_
  · rintro ⟨a, b⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl (hinv a)
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.id z) ?_
        ⟨Edge.InvStruct.invStructId _⟩
      refine Eq.trans ?_ (hconst (op ⦋1⦌) (H.app _ (A.σ 0 a, stdSimplex.objMk₁ 1))).symm
      exact congrArg (fun g => X.map g z)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    refine (hconst m (H.app m (w.1, w.2))).trans ?_
    refine Eq.trans ?_ (X.map_comp_apply (SimplexCategory.σ 0).op (stdSimplex.objEquiv w.2).op z)
    exact congrArg (fun g => X.map g z)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

end SSet
