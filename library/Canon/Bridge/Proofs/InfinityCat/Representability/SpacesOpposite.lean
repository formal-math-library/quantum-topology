import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The opposite of the infinity-category of spaces has small fillers

In a simplicial set in which prescribed vertices leave only a small set of simplices, all fillers
of a boundary form a small set.  This holds in the infinity-category of spaces, and so in its
opposite.

## Main results

* `InfinityCat.hasSmallFillers_of_hasSmallSimplices`
* `InfinityCat.hasSmallFillers_op_spaces`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- Prescribed vertices leave few simplices in the opposite when they do so in `X`. -/
theorem HasSmallSimplices.op (hX : HasSmallSimplices.{w} X) :
    HasSmallSimplices.{w} X.op := by
  intro n v
  have := hX n fun i => opObjEquiv (v i.rev)
  refine small_of_injective (β := {σ : X.obj n //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = opObjEquiv (v i.rev)})
    (f := fun σ => ⟨opObjEquiv σ.1, fun i => ?_⟩) fun σ τ h =>
      Subtype.ext (opObjEquiv.injective (congrArg (fun z => z.1) h :))
  rw [← σ.2 i.rev]
  refine congrArg (fun θ => X.map θ (opObjEquiv σ.1)) ?_
  refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ ?_)
  ext j
  simp

/-- All fillers of a boundary form a small set when prescribed vertices leave few simplices. -/
theorem hasSmallFillers_of_hasSmallSimplices (hX : HasSmallSimplices.{w} X) :
    HasSmallFillers.{w} X := by
  intro n σ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  refine ⟨{f | A.ι ≫ f = σ}, ?_, fun r hr => hr, fun f hf =>
    ⟨f, hf, fst _ _ ≫ f, by rw [ι₀_fst_assoc], by rw [ι₁_fst_assoc],
      whiskerRight_fst_assoc _ _ _⟩⟩
  let T : Type u := {τ : X _⦋n + 1⦌ // ∀ i,
      X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op τ = σ.app _
        ⟨stdSimplex.obj₀Equiv.symm i, by simp [boundary_obj_eq_univ]⟩}
  have : Small.{w} T := hX (Opposite.op ⦋n + 1⦌) _
  refine small_of_injective (β := T)
    (f := fun f => ⟨SSet.yonedaEquiv f.1, fun i => ?_⟩) fun f g h =>
      Subtype.ext (SSet.yonedaEquiv.injective (congrArg Subtype.val h))
  refine Eq.trans ?_ (congrArg (fun φ : (A : SSet.{u}) ⟶ X => φ.app _
    ⟨stdSimplex.obj₀Equiv.symm i, by simp [A, boundary_obj_eq_univ]⟩) f.2)
  refine (NatTrans.naturality_apply f.1 _ _).symm.trans ?_
  exact congrArg (f.1.app _) (SSet.stdSimplex.ext _ _ fun j => rfl)

/-- The opposite of the infinity-category of spaces has small fillers. -/
theorem hasSmallFillers_op_spaces :
    HasSmallFillers.{w} SSet.infinityCategoryOfSpaces.{w}.op :=
  hasSmallFillers_of_hasSmallSimplices (hasSmallSimplices_simplicialNerve _).op

end InfinityCat
