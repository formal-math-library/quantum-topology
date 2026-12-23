/-
The curves in the character variety are its irreducible closed subsets of dimension one.
-/
import Canon.Lemmas.CharacterVariety.Cyclic

/-!
# Curves in the character variety

A curve in a set with an algebra of regular functions is closed, irreducible and of dimension one,
and its coordinate ring makes it an affine variety.  The last condition holds for every closed
subset when the set itself is an affine variety.  So it does for the representations and for the
characters of a finitely generated group in `SL₂(ℂ)`.

## Main results

* `AlgebraicSet.exists_curve_iff`: the curves in an affine variety.
* `CharacterVariety.exists_curve_characterSet_iff`,
  `CharacterVariety.exists_curve_representations_iff`: the curves of characters and of
  representations.
-/

open AlgebraicSet Matrix Topology

/-- **The curves in an affine variety** are its irreducible Zariski closed subsets of dimension one.
A set with a finitely generated algebra of functions is an affine variety when every homomorphism
from the algebra to the field is the evaluation at exactly one point. -/
theorem AlgebraicSet.exists_curve_iff {k V : Type*} [Field k] [IsAlgClosed k]
    (A : Subalgebra k (V → k)) [Algebra.FiniteType k A]
    (hA : ∀ φ : A →ₐ[k] k, ∃! x : V, ∀ f : A, φ f = (f : V → k) x) (Z : Set V) :
    (∃ C : Curve A, C.carrier = Z) ↔ IsClosed[zariskiTopology A] Z ∧
      @IsIrreducible V (zariskiTopology A) Z ∧ dim A Z = 1 := by
  refine ⟨?_, fun ⟨h₁, h₂, h₃⟩ => ⟨⟨Z, h₁, h₃, h₂, finiteType_quotient _ _,
    existsUnique_eval_of_isClosed _ (fun x y h => ?_) (fun φ => (hA φ).exists) h₁⟩, rfl⟩⟩
  · rintro ⟨C, rfl⟩
    exact ⟨C.isClosed, C.isIrreducible, C.dim_eq_one⟩
  · exact (hA ((Pi.evalAlgHom k (fun _ => k) x).comp A.val)).unique (fun _ => rfl) h

namespace CharacterVariety

variable {G : Type*} [Group G] [Group.FG G]

/-- **The curves in the character variety** of a finitely generated group are its irreducible
Zariski closed subsets of dimension one. -/
theorem exists_curve_characterSet_iff (Z : Set (characterSet G)) :
    (∃ C : Curve (characterCoordinateRing G), C.carrier = Z) ↔
      IsClosed[zariskiTopology (characterCoordinateRing G)] Z ∧
        @IsIrreducible _ (zariskiTopology (characterCoordinateRing G)) Z ∧
          dim (characterCoordinateRing G) Z = 1 :=
  exists_curve_iff _ (fun φ => existsUnique_of_exists_of_unique
    (characterCoordinateRing.exists_forall_eq_apply φ) fun _ _ h h' =>
      characterCoordinateRing.eq_of_forall_apply_eq _ _ fun f => (h f).symm.trans (h' f)) Z

/-- **The curves in the representation variety** of a finitely generated group are its irreducible
Zariski closed subsets of dimension one. -/
theorem exists_curve_representations_iff (Z : Set (G →* SpecialLinearGroup (Fin 2) ℂ)) :
    (∃ D : Curve (coordinateRing G), D.carrier = Z) ↔
      IsClosed[zariskiTopology (coordinateRing G)] Z ∧
        @IsIrreducible _ (zariskiTopology (coordinateRing G)) Z ∧ dim (coordinateRing G) Z = 1 :=
  exists_curve_iff _ (fun φ => existsUnique_of_exists_of_unique
    (coordinateRing.exists_forall_eq_apply φ) fun _ _ h h' =>
      coordinateRing.eq_of_forall_apply_eq _ _ fun f => (h f).symm.trans (h' f)) Z

end CharacterVariety
