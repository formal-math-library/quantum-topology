/-
The truncated quantum group as a graded algebra.
-/
import Canon.Bridge.Proofs.HenningsSmall.Grading
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# `U_q(sl₂) / (E^ℓ, F^ℓ)` as an algebra graded by the integers

The homogeneous elements of each degree form a submodule, and the algebra is their internal direct
sum.  Nothing is asked of `q` or of `ℓ`: the sum is direct by the grading map, and it is everything
because the generators are homogeneous.

## Main results

* `UqSl2.TruncU.piece`: the submodule of degree `d`.
* `UqSl2.TruncU.gradedAlgebra`: the graded algebra.
* `UqSl2.TruncU.induction_on_hom`: induction on homogeneous elements.
-/

noncomputable section

open DirectSum

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

namespace TruncU

variable (q ℓ) in
/-- The elements of degree `d`. -/
def piece (d : ℤ) : Submodule k (TruncU q ℓ) where
  carrier := {x | IsHom d x}
  add_mem' := IsHom.add
  zero_mem' := isHom_zero d
  smul_mem' c _ hx := hx.smul c

/-- An element lies in the piece of degree `d` exactly when it is homogeneous of degree `d`. -/
theorem mem_piece {d : ℤ} {x : TruncU q ℓ} : x ∈ piece q ℓ d ↔ IsHom d x := Iff.rfl

/-- The pieces multiply by adding degrees. -/
instance gradedMonoid_piece : SetLike.GradedMonoid (piece q ℓ) where
  one_mem := isHom_one
  mul_mem _ _ _ _ hx hy := IsHom.mul hx hy

/-- Every element is a sum of homogeneous ones. -/
theorem iSup_piece : iSup (piece q ℓ) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := toTrunc_surjective (q := q) (ℓ := ℓ) x
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel q) y
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 isHom_one)
  | grade1 g => exact Submodule.mem_iSup_of_mem (genDeg g) (isHom_gen g)
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    refine Submodule.iSup_induction (piece q ℓ)
      (motive := fun u => u * toTrunc q ℓ (RingQuot.mkAlgHom k (Rel q) b) ∈ iSup (piece q ℓ))
      ha (fun i u hu => ?_) (by simp) fun u v hu hv => by
        simpa only [add_mul] using add_mem hu hv
    refine Submodule.iSup_induction (piece q ℓ) (motive := fun v => u * v ∈ iSup (piece q ℓ))
      hb (fun j v hv => Submodule.mem_iSup_of_mem (i + j) (IsHom.mul hu hv)) (by simp)
      fun v w hv hw => by simpa only [mul_add] using add_mem hv hw
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

/-- The sum of the pieces is direct and is the whole algebra. -/
theorem isInternal_piece : DirectSum.IsInternal (piece q ℓ) := by
  refine ⟨fun f g h => ?_, fun x => ?_⟩
  · have key : ∀ (f : ⨁ d, piece q ℓ d) (d : ℤ),
        (grade q ℓ (DirectSum.coeAddMonoidHom (piece q ℓ) f)).coeff d =
          (f d : TruncU q ℓ) := fun f d => by
      induction f using DirectSum.induction_on with
      | zero => simp
      | of i x =>
        rw [DirectSum.coeAddMonoidHom_of, (x.2 : IsHom i (x : TruncU q ℓ)),
          AddMonoidAlgebra.coeff_single, DirectSum.coe_of_apply, Finsupp.single_apply]
        split_ifs <;> rfl
      | add u v hu hv => simp [hu, hv]
    exact DFinsupp.ext fun d => Subtype.ext (by rw [← key f d, ← key g d, h])
  · have hx : x ∈ iSup (piece q ℓ) := (iSup_piece (q := q) (ℓ := ℓ)).symm ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem i y hy => exact ⟨DirectSum.of (fun d => piece q ℓ d) i ⟨y, hy⟩, coeAddMonoidHom_of _ _ _⟩
    | zero => exact ⟨0, map_zero _⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩

/-- The decomposition of an element into its homogeneous parts. -/
instance decomposition_piece : DirectSum.Decomposition (piece q ℓ) :=
  isInternal_piece.chooseDecomposition _

/-- `U'` is an algebra graded by the integers. -/
instance gradedAlgebra : GradedAlgebra (piece q ℓ) where

/-- A property closed under sums holds for all elements as soon as it holds for the homogeneous
ones. -/
theorem induction_on_hom {p : TruncU q ℓ → Prop} (x : TruncU q ℓ) (zero : p 0)
    (hom : ∀ d y, IsHom d y → p y) (add : ∀ y z, p y → p z → p (y + z)) : p x :=
  Submodule.iSup_induction (piece q ℓ) (motive := p)
    ((iSup_piece (q := q) (ℓ := ℓ)).symm ▸ Submodule.mem_top)
    (fun d y hy => hom d y hy) zero add

end TruncU

end UqSl2

end
