/-
The standard projective modules of a Khovanov–Lauda–Rouquier algebra.
-/
import Canon.KLR.Grading
import Canon.GradedModule.Opposite
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.GradedModule.Restriction

/-!
# The standard projective modules `P_i` and `ⱼP`

The ring `R(ν)` is the direct sum of the subgroups `ⱼR(ν)ᵢ = 1_j R(ν) 1_i` of the diagrams with
bottom sequence `i` and top sequence `j`. For a sequence `i`, the left module `P_i = R(ν) 1_i`
is the part of `R(ν)` with bottom sequence `i`, and for a sequence `j` the right module
`ⱼP = 1_j R(ν)` is the part with top sequence `j`. Both are graded by the degrees of `R(ν)`.

## Main definitions

* `KLRAlgebra.leftIdealModule c Q e he`, `KLRAlgebra.rightIdealModule c Q e he`: the graded
  left module `R(ν) e` and the graded right module `e R(ν)` of an element `e` of degree `0`.
* `KLRAlgebra.stdProjective c Q i`: the graded left module `P_i`.
* `KLRAlgebra.stdProjectiveRight c Q j`: the graded right module `ⱼP`.
-/

universe u v

open MulOpposite

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- The additive subgroup of the elements `x` of `R(ν)` with `x e = x`, for an element `e` of
`R(ν)`; it is the left ideal `R(ν) e` when `e` is an idempotent. -/
def leftPart (e : KLRAlgebra Q ν) : AddSubgroup (KLRAlgebra Q ν) where
  carrier := {x | x * e = x}
  add_mem' {x y} hx hy := by
    show (x + y) * e = x + y
    rw [add_mul, hx, hy]
  zero_mem' := zero_mul _
  neg_mem' {x} hx := by
    show -x * e = -x
    rw [neg_mul, hx]

/-- The additive subgroup of the elements `x` of `R(ν)` with `e x = x`, for an element `e` of
`R(ν)`; it is the right ideal `e R(ν)` when `e` is an idempotent. -/
def rightPart (e : KLRAlgebra Q ν) : AddSubgroup (KLRAlgebra Q ν) where
  carrier := {x | e * x = x}
  add_mem' {x y} hx hy := by
    show e * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := mul_zero _
  neg_mem' {x} hx := by
    show e * -x = -x
    rw [mul_neg, hx]

/-- The action of `R(ν)` on `R(ν) e` by multiplication on the left. -/
@[reducible]
def leftPartModule (e : KLRAlgebra Q ν) : Module (KLRAlgebra Q ν) (leftPart Q e) where
  smul a x := ⟨a * (x : KLRAlgebra Q ν), by
    show a * (x : KLRAlgebra Q ν) * e = a * (x : KLRAlgebra Q ν)
    rw [mul_assoc, x.2]⟩
  one_smul x := Subtype.ext (one_mul _)
  mul_smul a b x := Subtype.ext (mul_assoc _ _ _)
  smul_zero a := Subtype.ext (mul_zero _)
  smul_add a x y := Subtype.ext (mul_add _ _ _)
  add_smul a b x := Subtype.ext (add_mul _ _ _)
  zero_smul x := Subtype.ext (zero_mul _)

/-- The action of `R(ν)` on `e R(ν)` by multiplication on the right, as an action of the
opposite ring: `op a` sends `x` to `x a`. -/
@[reducible]
def rightPartModule (e : KLRAlgebra Q ν) : Module (KLRAlgebra Q ν)ᵐᵒᵖ (rightPart Q e) where
  smul a x := ⟨(x : KLRAlgebra Q ν) * unop a, by
    show e * ((x : KLRAlgebra Q ν) * unop a) = (x : KLRAlgebra Q ν) * unop a
    rw [← mul_assoc, x.2]⟩
  one_smul x := Subtype.ext (mul_one _)
  mul_smul a b x := Subtype.ext (mul_assoc _ _ _).symm
  smul_zero a := Subtype.ext (zero_mul _)
  smul_add a x y := Subtype.ext (add_mul _ _ _)
  add_smul a b x := Subtype.ext (mul_add _ _ _)
  zero_smul x := Subtype.ext (mul_zero _)

variable [Fact (IsHomogeneous c Q)]

/-- The graded left module `R(ν) e`, for an element `e` of degree `0` of `R(ν)`: the elements
`x` with `x e = x`, on which `R(ν)` acts by multiplication on the left, the component of
degree `n` consisting of the elements that have degree `n` in `R(ν)`. -/
noncomputable def leftIdealModule (e : KLRAlgebra Q ν) (he : e ∈ grading c Q ν 0) :
    GradedModuleCatB (grading c Q ν) where
  carrier := leftPart Q e
  isModule := leftPartModule Q e
  deg n := (AddSubgroup.ofClass (grading c Q ν n)).comap (leftPart Q e).subtype
  isInternal := GradedModule.isInternal_comap_fixed
    (GradedModule.isInternal_of_coe_eq (fun _ => rfl)
      (DirectSum.Decomposition.isInternal (grading c Q ν)))
    (AddMonoidHom.mulRight e)
    (fun n x hx => by
      have h := SetLike.mul_mem_graded (A := grading c Q ν) hx he
      rwa [add_zero] at h)
    (leftPart Q e) (fun _ => Iff.rfl)
  smul_mem ha hm := SetLike.mul_mem_graded (A := grading c Q ν) ha hm

/-- The graded right module `e R(ν)`, for an element `e` of degree `0` of `R(ν)`: the elements
`x` with `e x = x`, on which `R(ν)` acts by multiplication on the right, the component of
degree `n` consisting of the elements that have degree `n` in `R(ν)`. It is a graded left
module over the opposite ring with the grading `GradedModuleCatB.opGrading`. -/
noncomputable def rightIdealModule (e : KLRAlgebra Q ν) (he : e ∈ grading c Q ν 0) :
    GradedModuleCatB (GradedModuleCatB.opGrading (grading c Q ν)) where
  carrier := rightPart Q e
  isModule := rightPartModule Q e
  deg n := (AddSubgroup.ofClass (grading c Q ν n)).comap (rightPart Q e).subtype
  isInternal := GradedModule.isInternal_comap_fixed
    (GradedModule.isInternal_of_coe_eq (fun _ => rfl)
      (DirectSum.Decomposition.isInternal (grading c Q ν)))
    (AddMonoidHom.mulLeft e)
    (fun n x hx => by
      have h := SetLike.mul_mem_graded (A := grading c Q ν) he hx
      rwa [zero_add] at h)
    (rightPart Q e) (fun _ => Iff.rfl)
  smul_mem {i n a m} ha hm := by
    have h : (m : KLRAlgebra Q ν) * unop a ∈ grading c Q ν (n + i) :=
      SetLike.mul_mem_graded (A := grading c Q ν) hm ha
    rw [add_comm] at h
    exact h

/-- The standard projective left module `P_i = R(ν) 1_i` of the Khovanov–Lauda–Rouquier
algebra `R(ν)`, for a sequence `i` in `Seq ν`: the part of `R(ν)` with bottom sequence `i`,
the direct sum of the subgroups `ⱼR(ν)ᵢ = 1_j R(ν) 1_i` over all sequences `j`. The ring
`R(ν)` acts by multiplication on the left, and the component of degree `n` consists of the
elements of `P_i` that have degree `n` in `R(ν)`.

See more: khovanov-lauda-i p.9
See more: khovanov-lauda-i p.8
See more: khovanov-lauda-i p.9
Convention: the product `a b` of two diagrams is `a` on top of `b`, so the diagrams with bottom sequence `i` are those with `x 1_i = x`; the ground ring is any commutative ring and `Q` any homogeneous matrix, which is wider than the source. -/
noncomputable def stdProjective (i : Seq ν) : GradedModuleCatB (grading c Q ν) :=
  leftIdealModule c Q (idem Q i) (idem_mem_grading c Q ν i)

/-- The standard projective right module `ⱼP = 1_j R(ν)` of the Khovanov–Lauda–Rouquier
algebra `R(ν)`, for a sequence `j` in `Seq ν`: the part of `R(ν)` with top sequence `j`, the
direct sum of the subgroups `ⱼR(ν)ᵢ = 1_j R(ν) 1_i` over all sequences `i`. The ring `R(ν)`
acts by multiplication on the right, and the component of degree `n` consists of the elements
of `ⱼP` that have degree `n` in `R(ν)`.

See more: khovanov-lauda-i p.9
See more: khovanov-lauda-i p.8
See more: khovanov-lauda-i p.9
Convention: a graded right module over `R(ν)` is a graded left module over the opposite ring with the grading `GradedModuleCatB.opGrading`, the element `op a` acting as the multiplication by `a` on the right; the product `a b` of two diagrams is `a` on top of `b`, so the diagrams with top sequence `j` are those with `1_j x = x`. -/
noncomputable def stdProjectiveRight (j : Seq ν) :
    GradedModuleCatB (GradedModuleCatB.opGrading (grading c Q ν)) :=
  rightIdealModule c Q (idem Q j) (idem_mem_grading c Q ν j)

end KLRAlgebra
