/-
The nerve of the groupoid of families of bordisms does not depend on the degree.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Moves
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Nerve
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherFusion.Ribbon.Clock

/-!
# The chains of isomorphisms of bordisms

All members of a chain of isomorphisms of families of bordisms can be moved at the same time, along
isotopies of their reembeddings, to the first member of the chain.  So the space of chains is weakly
equivalent to the space of families.

## Main results

* `HigherBord.FamilyKind.isWeakEquivalence_nerve_map`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherFusion (clock clock_nonneg clock_le_one contDiff_clock clock_map clock_const_zero
  clock_const_one retractToSimplex retractToSimplex_val)

noncomputable section

namespace HigherBord

variable {n d l N : ℕ} {k : Fin d → ℕ} {ν Y : Type}

namespace FamilyKind

/-- The members of a chain, moved towards their spread coordinates. -/
def Operation.move (n : ℕ) (k : Fin d → ℕ) (N : ℕ) {l : ℕ} (β : (Δ[1] : SSet.{0}) _⦋l⦌) :
    Operation n k N N l where
  toFun s p j := PointInf.move 1 (clock β s) (p j)
  deriv s p v j := PointInf.moveDeriv 1 (clock β s) (p j) (v j)
  isReembedding h j := by
    simpa only [retractToSimplex_val] using (h j).move 1 one_pos (contDiff_clock β)
      (fun _ => clock_nonneg β _) fun _ => clock_le_one β _

/-- The members of a chain, moved from their spread coordinates to those of the first member. -/
def Operation.blend (n : ℕ) (k : Fin d → ℕ) (N : ℕ) {l : ℕ} (β : (Δ[1] : SSet.{0}) _⦋l⦌) :
    Operation n k N N l where
  toFun s p j := PointInf.blend (clock β s) (p j) (p 0)
  deriv s p v j := PointInf.blendDeriv (clock β s) (p j) (v j) (p 0) (v 0)
  isReembedding h j := by
    simpa only [retractToSimplex_val] using (h j).blend (h 0) (contDiff_clock β)
      (fun _ => clock_nonneg β _) fun _ => clock_le_one β _

/-- Copies of the first member of a chain, moved towards their spread coordinates. -/
def Operation.copies (n : ℕ) (k : Fin d → ℕ) (N : ℕ) {l : ℕ} (β : (Δ[1] : SSet.{0}) _⦋l⦌) :
    Operation n k N N l where
  toFun s p _ := PointInf.move 2 (clock β s) (p 0)
  deriv s p v _ := PointInf.moveDeriv 2 (clock β s) (p 0) (v 0)
  isReembedding h j := by
    simpa only [retractToSimplex_val] using (h 0).move 2 two_pos (contDiff_clock β)
      (fun _ => clock_nonneg β _) fun _ => clock_le_one β _

variable (L : FamilyKind n d k ν Y)

/-- A map of the cylinder on the space of chains, from operations that are natural in the
simplex. -/
def cylinder (o : ∀ l, (Δ[1] : SSet.{0}) _⦋l⦌ → Operation n k N N l)
    (h : ∀ l m (e : ⦋m⦌ ⟶ ⦋l⦌) β s, (o m ((Δ[1] : SSet.{0}).map e.op β)).toFun s =
      (o l β).toFun (ExtSimplex.map e.toOrderHom s))
    (h' : ∀ l m (e : ⦋m⦌ ⟶ ⦋l⦌) β s, (o m ((Δ[1] : SSet.{0}).map e.op β)).deriv s =
      (o l β).deriv (ExtSimplex.map e.toOrderHom s)) : L.chains N ⊗ Δ[1] ⟶ L.chains N where
  app l := TypeCat.ofHom fun z => Chain.map (o l.unop.len z.2) z.1
  naturality l m e := by
    ext z : 3
    exact (Chain.spatial_map (h _ _ e.unop z.2) (h' _ _ e.unop z.2) z.1).symm

/-- **The nerve of the groupoid of families of bordisms does not depend on the degree**, up to weak
equivalence. -/
theorem isWeakEquivalence_nerve_map (N : ℕ) :
    HigherCat.IsWeakEquivalence (L.nerve.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ 0).op) := by
  have hc : ∀ l m (e : ⦋m⦌ ⟶ ⦋l⦌) (β : (Δ[1] : SSet.{0}) _⦋l⦌) s,
      clock ((Δ[1] : SSet.{0}).map e.op β) s = clock β (ExtSimplex.map e.toOrderHom s) :=
    fun l m e β s => clock_map e.toOrderHom β s
  let H₁ := L.cylinder (fun l => Operation.move n k N (l := l))
    (fun l m e β s => by simp only [Operation.move, hc]) fun l m e β s => by
      simp only [Operation.move, hc]
  let H₂ := L.cylinder (fun l => Operation.blend n k N (l := l))
    (fun l m e β s => by simp only [Operation.blend, hc]) fun l m e β s => by
      simp only [Operation.blend, hc]
  let H₃ := L.cylinder (fun l => Operation.copies n k N (l := l))
    (fun l m e β s => by simp only [Operation.copies, hc]) fun l m e β s => by
      simp only [Operation.copies, hc]
  have h0 : ∀ (l : SimplexCategoryᵒᵖ) s, clock (SSet.stdSimplex.const 1 0 l) s = 0 := fun l s =>
    clock_const_zero s
  have h1 : ∀ (l : SimplexCategoryᵒᵖ) s, clock (SSet.stdSimplex.const 1 1 l) s = 1 := fun l s =>
    clock_const_one s
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (L.nerve.map (SimplexCategory.const ⦋N⦌ ⦋0⦌ 0).op) ?_ ?_
  · have h₁ : SSet.ι₀ ≫ H₁ = 𝟙 (L.chains N) := by
      ext l p : 4
      exact Chain.map_eq_self
        (o := Operation.move n k N (SSet.stdSimplex.const 1 0 (op ⦋l.unop.len⦌)))
        (fun s q => by simp [Operation.move, PointInf.move, h0])
        (fun s q v => by simp [Operation.move, PointInf.moveDeriv, h0]) p
    have h₂ : SSet.ι₁ ≫ H₁ = SSet.ι₀ ≫ H₂ := by
      ext l p : 4
      exact Chain.map_congr
        (o := Operation.move n k N (SSet.stdSimplex.const 1 1 (op ⦋l.unop.len⦌)))
        (o' := Operation.blend n k N (SSet.stdSimplex.const 1 0 (op ⦋l.unop.len⦌)))
        (fun s q => by
          simp [Operation.move, Operation.blend, PointInf.move, PointInf.blend, h0,
            h1])
        (fun s q v => by
          simp [Operation.move, Operation.blend, PointInf.moveDeriv, PointInf.blendDeriv,
            h0, h1]) p
    have h₃ : SSet.ι₁ ≫ H₂ = SSet.ι₁ ≫ H₃ := by
      ext l p : 4
      exact Chain.map_congr
        (o := Operation.blend n k N (SSet.stdSimplex.const 1 1 (op ⦋l.unop.len⦌)))
        (o' := Operation.copies n k N (SSet.stdSimplex.const 1 1 (op ⦋l.unop.len⦌)))
        (fun s q => by
          simp [Operation.copies, Operation.blend, PointInf.move, PointInf.blend, h1])
        (fun s q v => by
          simp [Operation.copies, Operation.blend, PointInf.moveDeriv, PointInf.blendDeriv,
            h1]) p
    have h₄ : SSet.ι₀ ≫ H₃ = L.nerve.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ 0).op ≫
        L.nerve.map (SimplexCategory.const ⦋N⦌ ⦋0⦌ 0).op := by
      ext l p : 4
      exact ((Chain.map_map (o'' := Operation.copies n k N
        (SSet.stdSimplex.const 1 0 (op ⦋l.unop.len⦌)))
        (fun s q => by simp [Operation.copies, Operation.reindex, PointInf.move, h0])
        (fun s q v => by
          simp [Operation.copies, Operation.reindex, PointInf.moveDeriv, h0])
        p)).symm
    refine Eq.symm ((HigherCat.HomotopyClass.mk_eq_of_homotopy
      (HigherCat.homotopyOfEnds H₁ h₁ h₂)).trans ((HigherCat.HomotopyClass.mk_eq_of_homotopy
        (HigherCat.homotopyOfEnds H₂ rfl h₃)).trans (HigherCat.HomotopyClass.mk_eq_of_homotopy
          (HigherCat.homotopyOfEnds H₃ h₄ rfl)).symm))
  · rw [← Functor.map_comp, ← op_comp, SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 _),
      op_id, CategoryTheory.Functor.map_id]

end FamilyKind

end HigherBord

end
