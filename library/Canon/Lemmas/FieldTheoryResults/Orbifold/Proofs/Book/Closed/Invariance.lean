/-
The numbers of books on pipes depend on the manifold alone.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookNumber
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.GaussSum

/-!
# The numbers of books on pipes

Where the weighted operator of every book, summed over the colours, reduces to the braid on pipes
with the weights of the vertices, the number of a book on pipes is the value of the glued system
of the book, so it depends on the manifold alone.

## Main results

* `FieldTheoryResults.Orbifold.exists_pipeNumber`: the numbers of the books of a manifold are one.
-/

open Set CategoryTheory MonoidalCategory TensorCat DGGPR
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering)
open ReshetikhinTuraev (Component)
open scoped Manifold

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- The components of a book are numbered by their bases. -/
theorem componentEquiv_eq {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {base : Fin m → Fin n}
    {ec : Fin m ≃ Component w}
    (hec : ∀ i, (Braid.strandPerm w).SameCycle (base (ec.symm (Component.mk w i))) i) (j : Fin m) :
    ec j = Component.mk w (base j) := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep (ec j)
  have h : ec.symm (Component.mk w a) = j := (congrArg ec.symm ha).trans (ec.symm_apply_apply j)
  have := hec a
  rw [h] at this
  exact ha.symm.trans (Quotient.sound this : Component.mk w (base j) = Component.mk w a).symm

/-- **The numbers of the books of a manifold are one**, where weighted operators of books reduce
to braids on pipes, summed over the colours. -/
theorem exists_pipeNumber (hC : IsModular k θ) {r : k} (hr : r ^ 2 = premodularDim k θ)
    (Z : RTTheory k θ r) [Fintype (TensorCat.SimpleClass C)]
    (p : TensorCat.SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ p a) ≃ₗ[k] (X.X ⟶ a.out))
    (hbookOp : ∀ (W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
        (BordismB.ClosedOrientedManifold.empty 2)) [ConnectedSpace W.carrier]
      (hB : (𝓡∂ (2 + 1)).boundary W.carrier = ∅) (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
        W.orientation (ContinuousMap.const W.carrier PUnit.unit)), 2 ≤ n →
      ∀ (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
        (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
        (ec : Fin P.m ≃ Component w),
        (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) →
        ∃ u, IsCentreWeighting (P.system hh hB) u ∧
          systemFactor D (P.system hh hB) *
              ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
                endScalar k (ribbonTrace θ (bookOp θ D.T
                  (fun i => (col (ec.symm (Component.mk w i))).out)
                  (fun i => congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i))
                  fun j => datumCoupon D ((P.system hh hB).positive j) (u j))) =
            ((D.phi ^ 4 : kˣ) : k) ^ (P.m + 1) *
              ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
                slotTrace (Braid.strandPerm w).symm (slotsFunctor (C := D.CrossingObject) n)
                  (fun W => slotBraid w W ≫ 𝟙 (slotsObj W))
                  (fun X f => endScalar k (ribbonTrace θ (f.1 ≫ X.weightSq)))
                  (fun i => ec.symm (Component.mk w i)) P.base
                  (fun i => congrArg ec.symm (mk_strandPerm_symm w i))
                  fun j => ⟨p (col j), weightEndo (φ (col j))⟩) :
    ∀ (W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)) [ConnectedSpace W.carrier], ∃ c : k,
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
        (P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
          W.orientation (ContinuousMap.const W.carrier PUnit.unit)), 2 ≤ n →
        ∀ ec : Fin P.m ≃ Component w,
          (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) →
          pipeNumber r p φ P ec = c := by
  intro W _
  have hB : (𝓡∂ (2 + 1)).boundary W.carrier = ∅ := by
    rw [W.boundary_eq, eq_empty_of_isEmpty {p : _ | _}, image_empty, image_empty, union_empty]
  obtain ⟨c, hc⟩ := exists_bookNumber (D := D) hC hr Z W hB
  refine ⟨c, fun n w P hn ec hec => ?_⟩
  obtain ⟨Cs, h, hh, hnum⟩ := hc n w P
  obtain ⟨u, hu, hu'⟩ := hbookOp W hB n w P hn Cs h hh ec hec
  obtain ⟨ec', hec', heq⟩ := hnum u hu
  obtain rfl : ec' = ec := Equiv.ext fun j =>
    (componentEquiv_eq hec' j).trans (componentEquiv_eq hec j).symm
  rw [← heq, pipeNumber]
  linear_combination -(ReshetikhinTuraev.surgeryFactor k θ r
    (ReshetikhinTuraev.braidClosureValue.signature w) P.m) * hu'

end FieldTheoryResults.Orbifold

end
