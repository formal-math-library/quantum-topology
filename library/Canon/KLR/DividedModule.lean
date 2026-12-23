import Canon.KLR.GrothendieckRing

/-!
# The projective module of a divided power sequence, as an object of `R`-pmod

For a divided power sequence `i = i₁^(n₁) ⋯ i_r^(n_r)` of content `ν = n₁ i₁ + ⋯ + n_r i_r`,
Khovanov and Lauda define the graded projective left module `P_i = R(ν) ψ(1_i) {-⟨i⟩}` over the
algebra `R(ν)`. The categories of modules over the algebras `R(ν)` are summed over `ν`, so `P_i` is
an object of the sum: its weight `ν` together with a finitely generated graded projective module
over `R(ν)`.

## Main definitions

* `KLRAlgebra.divModule c Q w`: the module `P_i` of the sequence `w`, with its weight.
-/

universe u v

open GradedModuleCatB

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)]

/-- The graded projective left module `P_i = R(ν) ψ(1_i) {-⟨i⟩}` of a divided power sequence
`i = i₁^(n₁) ⋯ i_r^(n_r)`, for a form with `i · i = 2` for every vertex `i`, as the form of a
graph: the weight `ν = n₁ i₁ + ⋯ + n_r i_r` of the sequence together with the finitely generated
graded projective module over `R(ν)` that is the left ideal `R(ν) ψ(1_i)`, where
`1_i = e_{i₁,n₁} ⊗ ⋯ ⊗ e_{i_r,n_r}`, with the grading shifted by `-⟨i⟩`,
`⟨i⟩ = ∑_k n_k (n_k - 1) / 2`: the generator `ψ(1_i)` has degree `-⟨i⟩`. For a sequence without
repetitions, all `n_k = 1`, this is `R(ν) 1_i`, and for a single vertex `i` it is `R(i)`.

See more: khovanov-lauda-i p.28
Convention: the sequence is a list of pairs `(i_k, n_k)`; the module comes with its weight `ν`, as an object of the sum over `ν` of the categories of finitely generated graded projective modules over `R(ν)`; the left ideal is given as the row vectors `(v)` of length one with `v ψ(1_i) = v`, and `i · i = 2`. -/
noncomputable def divModule [Fact (∀ i, c i i = 2)] (w : List (I × ℕ)) :
    (ν : Multiset I) × (isFGProjective (grading c Q ν)).FullSubcategory :=
  ⟨divContent w,
    ⟨IdemModule.gradedModule (grading c Q (divContent w)) (fun _ : Unit => -divShift w)
      (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w))
      (divMatrix_isHomog c Q w (-divShift w)),
    ⟨IdemModule.finite (divMatrix_mul_self Q w), IdemModule.projective (divMatrix_mul_self Q w)⟩⟩⟩

end KLRAlgebra
