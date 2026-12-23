/-
Rouquier's divided powers `E_s^(n)` and `F_s^(n)`.
-/
import Canon.KacMoody.HalfDividedPower
import Canon.KacMoody.RightDual
import Canon.Lemmas.KacMoody.DividedPowerOrder
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The divided powers `E_s^(n)` and `F_s^(n)`

On the power `E_s^n` of a generating object of Rouquier's category `B` of quiver Hecke algebras
the dots and the crossings give an action of the nil affine Hecke algebra of rank `n`, and the
divided power `E_s^(n)` is the image of its idempotent
`b_n = T_{w[1,n]} X_1^{n-1} X_2^{n-2} ⋯ X_{n-1}` (`KacMoody.B.dividedPowerE`). Where `E_s` has a
right adjoint `F_s`, the power `F_s^n` is right adjoint to `E_s^n`, and taking mates carries the
endomorphisms of `E_s^n` to those of `F_s^n` and reverses composition: the opposite of the nil
affine Hecke algebra acts on `F_s^n`. The divided power `F_s^(n)` is the image of the idempotent
`T_{w[1,n]} X_1^{n-1} X_2^{n-2} ⋯ X_{n-1}` of the opposite algebra, which is the element
`b'_n = X_1^{n-1} X_2^{n-2} ⋯ X_{n-1} T_{w[1,n]}` of the algebra itself: the image of the mate of
the endomorphism `b'_n` of `E_s^n`.

The right adjoints are adjoined to `B` in Rouquier's 2-category `KacMoody.A1`, so an ambient
2-category containing `B` in which every `E_s` has a right adjoint, with chosen unit and counit,
is given here by a pseudofunctor `Φ` from `A₁`: the 2-category `A₁` itself, the 2-Kac–Moody
algebra, a 2-representation.

* `KacMoody.powerIdemDiagram`: the diagram of `b'_n` on `n` strands `E_s`, the crossing of all
  the strands followed by the staircase of dots.
* `KacMoody.A1.powerAdjunction`: the dual pair `(E_s^n, F_s^n)` of `A₁`, the composite
  adjunction between the words `E_s^n 1_λ` (`KacMoody.Eb`) and `F_s^n` (`KacMoody.Fb`).
* `KacMoody.A1.dividedPowers`: the pair of the divided powers `E_s^(n)` and `F_s^(n)`.
-/

universe u v w w' u₁ v₁ w₁

open CategoryTheory PresentedBicategory

namespace KacMoody

section Presented

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  {Ex : Type w'}

/-- The diagram of `b'_n = X_1^{n-1} X_2^{n-2} ⋯ X_{n-1} T_{w[1,n]}` on `n` strands `E_s` over
the base weight `λ`: first the crossing of all the strands, in which every two strands cross
once, the product of the `T 0 * T 1 * ⋯ * T (j - 1)` for `j = n - 1, …, 1` where `T r` crosses
the strands number `r` and `r + 1`, then the staircase of dots, the strand number `r`, counted
from the left starting at `0`, carrying `n - 1 - r` dots. -/
def powerIdemDiagram (lam : X) (s : I) (n : ℕ) : PreCell k (Letter I) (Gen I X Ex) :=
  ((List.range n).reverse.map fun j =>
      ((List.range j).map fun r =>
        gen k α lam (List.replicate r (1, s)) (Gen.cross s s)
          (List.replicate (n - 2 - r) (1, s))).prod).prod *
    ((List.range n).map fun r =>
      gen k α lam (List.replicate r (1, s)) (Gen.dot s) (List.replicate (n - 1 - r) (1, s)) ^
        (n - 1 - r)).prod

variable {k α} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The diagram of `b'_n` is the crossing of all the strands `KacMoody.longCross` followed by
the staircase of dots `KacMoody.stairDots`, on upward strands. -/
theorem powerIdemDiagram_eq (lam : X) (s : I) (n : ℕ) :
    (powerIdemDiagram k α lam s n : PreCell k (Letter I) (Gen I X Ex)) =
      longCross k α lam 1 s n [] [] * stairDots k α lam 1 s n [] [] := by
  simp [powerIdemDiagram, stairDots, longCross, strandDot, strandCross]

/-- The diagram of `b'_n` is a span of diagrams from the word of `n` letters `E_s` to itself. -/
theorem powerIdemDiagram_mem_cells (s : I) (lam : X) (n : ℕ) :
    powerIdemDiagram k α lam s n ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (Eb α regEx domEx codEx R s lam n).1 (Eb α regEx domEx codEx R s lam n).1 := by
  rw [Eb_val', powerIdemDiagram_eq]
  exact mul_mem_cells (longCross_mem_cells _ _ _ _ _ _) (stairDots_mem_cells _ _ _ _ _ _)

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include hR in
/-- On `n` strands of a colour `s` with `Q_ss = 0`, the class of the diagram of `b'_n` is an
idempotent, in any 2-category whose relations contain the common ones. -/
theorem powerIdemDiagram_comp_self (s : I) (hQ0 : Q s s = 0) (lam : X) (n : ℕ) :
    cell (Eb α regEx domEx codEx R s lam n) (Eb α regEx domEx codEx R s lam n) _
          (powerIdemDiagram_mem_cells s lam n) ≫
        cell (Eb α regEx domEx codEx R s lam n) (Eb α regEx domEx codEx R s lam n) _
          (powerIdemDiagram_mem_cells s lam n) =
      cell (Eb α regEx domEx codEx R s lam n) (Eb α regEx domEx codEx R s lam n) _
        (powerIdemDiagram_mem_cells s lam n) := by
  have hf := Eb_val' (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) (α := α) s lam n
  have hS : stairDots k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (Eb α regEx domEx codEx R s lam n).1
      (Eb α regEx domEx codEx R s lam n).1 := by
    rw [hf]; exact stairDots_mem_cells _ _ _ _ _ _
  have hL : longCross k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (Eb α regEx domEx codEx R s lam n).1
      (Eb α regEx domEx codEx R s lam n).1 := by
    rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
  have h := toEnd_long_mul_stair_mul_long_up Q hR (Eb α regEx domEx codEx R s lam n) s hQ0 n hf
  have e : cell (Eb α regEx domEx codEx R s lam n) (Eb α regEx domEx codEx R s lam n) _
      (powerIdemDiagram_mem_cells s lam n) =
      toEnd (Eb α regEx domEx codEx R s lam n)
        (longCross k α lam 1 s n [] [] * stairDots k α lam 1 s n [] []) :=
    (cell_congr (powerIdemDiagram_eq lam s n)).trans
      (toEnd_of_mem (Eb α regEx domEx codEx R s lam n) (mul_mem_cells hL hS)).symm
  rw [e]
  show toEnd _ _ * toEnd _ _ = toEnd _ _
  rw [toEnd_mul (Eb α regEx domEx codEx R s lam n) hL hS, mul_assoc,
    ← mul_assoc (toEnd (Eb α regEx domEx codEx R s lam n) (longCross k α lam 1 s n [] [])), h]

end Presented

namespace A1

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- Rouquier's dual pair `(E_s^n, F_s^n)` in the 2-category `A₁`: the adjunction in which the
power `F_s^n`, the word of `n` letters `F_s` from the weight `λ + n α_s` to the weight `λ`, is
right adjoint to the power `E_s^n 1_λ`, the word of `n` letters `E_s` from `λ` to `λ + n α_s`.
It is provided by the dual pairs `(E_s, F_s)`: for `n = 0` it is the identity adjunction of the
identity 1-morphism of `λ`, and the adjunction for `n + 1` is the composite of the adjunction
for `n` with the adjunction between the letters `E_s 1_{λ + n α_s}` and `F_s`, whose unit and
counit are the generating 2-morphisms `η_s` and `ε_s` of `A₁`.

See more: rouquier-2-kac-moody p.34
Convention: the dual pair is given as a `CategoryTheory.Bicategory.Adjunction` of 1-morphisms of `KacMoody.A1`, left adjoint `E_s^n 1_λ`, with the weight `λ` of the region on the right as a parameter; its unit goes from `1_λ` to `F_s^n E_s^n 1_λ`. -/
noncomputable def powerAdjunction (s : I) (lam : X) (n : ℕ) :
    Bicategory.Adjunction (a := obj k α Q lam) (b := obj k α Q (wtUp α s lam n))
      (Eb α _ _ _ _ s lam n) (Fb α _ _ _ _ s lam n) :=
  adjB Q (fun _ _ _ => subset_rfl) s lam n

/-- Rouquier's divided powers `E_s^(n)` and `F_s^(n)`, for an index `s` with `Q_ss = 0` and a
natural number `n`, as a pair. The first is `KacMoody.B.dividedPowerE`: the image of the
idempotent `b_n = T_{w[1,n]} X_1^{n-1} X_2^{n-2} ⋯ X_{n-1}` of the nil affine Hecke algebra of
rank `n`, acting on the object `E_s^n` of the category `B` of quiver Hecke algebras, in the
idempotent completion of `B`. The second lives in a 2-category `𝒜` that contains `B` and in
which every `E_s` has a right adjoint `F_s` with chosen unit and counit, that is `𝒜` with a
pseudofunctor `Φ` from Rouquier's 2-category `KacMoody.A1`, which adjoins the `F_s` to `B`; the
weight `λ` is the region on the right. There `F_s^n` is right adjoint to `E_s^n` through the
composite adjunction (`KacMoody.A1.powerAdjunction`), and taking mates carries the endomorphisms
of `E_s^n` to those of `F_s^n`, reversing composition, so that the opposite of the nil affine
Hecke algebra acts on `F_s^n`. `F_s^(n)` is the image of the idempotent
`T_{w[1,n]} X_1^{n-1} X_2^{n-2} ⋯ X_{n-1}` of the opposite algebra, that is of the element
`b'_n = X_1^{n-1} X_2^{n-2} ⋯ X_{n-1} T_{w[1,n]}` of the algebra itself: the object
`(Φ(F_s^n), Φ(mate of b'_n))` of the idempotent completion of the category of 1-morphisms of `𝒜`
from `Φ(λ + n α_s)` to `Φ(λ)`, where `b'_n` is the class of `KacMoody.powerIdemDiagram` on the
word `E_s^n 1_λ` of `A₁`, the crossing of all the strands followed by the staircase of dots.

See more: rouquier-2-kac-moody p.32
See more: rouquier-2-kac-moody p.32
Convention: the ambient 2-category with right adjoints `F_s`, units and counits is a pseudofunctor `Φ` out of `KacMoody.A1`, which adjoins them to `B` (objects: weights; the identity gives `A₁`); an image of an idempotent is an object of `Idempotents.Karoubi`; `Q_ss = 0` as in the source. -/
noncomputable def dividedPowers {𝒜 : Type u₁} [Bicategory.{w₁, v₁} 𝒜]
    (Φ : Pseudofunctor (A1 k α Q) 𝒜) (s : I) (hQ : Q s s = 0) (lam : X) (n : ℕ) :
    Idempotents.Karoubi (B.obj k Q ⟶ B.obj k Q) ×
      Idempotents.Karoubi (Φ.obj (obj k α Q (wtUp α s lam n)) ⟶ Φ.obj (obj k α Q lam)) :=
  (B.dividedPowerE k Q s n,
    ⟨Φ.map (Fb α _ _ _ _ s lam n),
      Φ.map₂ (Bicategory.conjugateEquiv (powerAdjunction k α Q s lam n)
        (powerAdjunction k α Q s lam n)
        (cell (Eb α _ _ _ _ s lam n) (Eb α _ _ _ _ s lam n) (powerIdemDiagram k α lam s n)
          (powerIdemDiagram_mem_cells s lam n))),
      (Φ.map₂_comp _ _).symm.trans (congrArg Φ.map₂
        ((Bicategory.conjugateEquiv_comp _ _ _ _ _).trans
          (congrArg _ (powerIdemDiagram_comp_self Q (fun _ _ _ => subset_rfl) s hQ lam n))))⟩)

end A1

end KacMoody
