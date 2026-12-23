/-
The relation of the Gauss sums from the traces of books on pipes.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Categorical
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Invariance

/-!
# The Gauss sums from books on pipes

With the pipes as the representing objects, both categories have theories, so the numbers of the
books of a manifold are one and the Gauss sum of `C` is that of `C_A` times `φ⁴ tr ψ⁴`, as soon as
the weighted operators of books reduce to braids on pipes.

## Main results

* `FieldTheoryResults.Orbifold.gaussSum_relation_of_bookOp`: the relation of the Gauss sums.
-/

open Set CategoryTheory MonoidalCategory TensorCat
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

/-- **The relation of the Gauss sums**: for a simple datum in a modular category, where the
weighted operators of books reduce to braids on pipes, the Gauss sum of `C` is that of `C_A` times
`φ⁴ tr ψ⁴`. -/
theorem gaussSum_relation_of_bookOp (hC : IsModular k θ) {r : k}
    (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple) [Fintype (TensorCat.SimpleClass C)]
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
                  fun j => ⟨pipeObject D (col j).out,
                    weightEndo (pipeHomEquiv D (col j).out)⟩) :
    gaussSum k (orbifoldTwist D) (-1) *
        (((D.phi ^ 4 : kˣ) : k) *
          endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1) := by
  have := hC.1.1
  obtain ⟨-, hA, -, hdim, ⟨Z⟩, ⟨Z'⟩⟩ := exists_structure (D := D) hC hr hD
  have : Finite (TensorCat.SimpleClass D.CrossingObject) := hA.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass D.CrossingObject)
  exact gaussSum_orbifoldTwist_mul_eq hC hD hA hdim Z' (fun a => pipeObject D a.out)
    (fun a => pipeHomEquiv D a.out) (fun a _ _ u f => pipeHomEquiv_naturality u f)
    (exists_pipeNumber hC hr Z (fun a => pipeObject D a.out) (fun a => pipeHomEquiv D a.out)
      hbookOp)

end FieldTheoryResults.Orbifold

end
