/-
The sideways crossings of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.TwoCategory

/-!
# Sideways crossings

In the 2-category `U` of Khovanov and Lauda the generating 1-morphisms `E_i` and `F_i` are
biadjoint: there are cups `1 ⇒ F_i E_i`, `1 ⇒ E_i F_i` and caps `E_i F_i ⇒ 1`, `F_i E_i ⇒ 1`.
Bending the strand `E_i` of the crossing of two upward strands `E_i` and `E_j` around with a cup
and a cap gives two 2-morphisms between `E_j F_i 1_λ` and `F_i E_j 1_λ`, the sideways crossings.

* `KacMoody.U.sidewaysCrossings`: the pair of the sideways crossing from `E_j F_i 1_λ` to
  `F_i E_j 1_λ` and the sideways crossing from `F_i E_j 1_λ` to `E_j F_i 1_λ`.

The two diagrams are written out in any 2-category presented with the generators of Khovanov
and Lauda (`KacMoody.sidewaysPair`). In `U` they are the diagrams `σ` and `σ'` of the relations
`KacMoody.extendedRel`, which make them inverse to each other for `i ≠ j`; this is proved with the
other tests in `Canon/KacMoody/Sideways/Sanity.lean`.
-/

universe u v w

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Presented

variable {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The two sideways crossings between the words `E_j F_i` and `F_i E_j` at the weight `lam`, in
any 2-category presented with the generators `KacMoody.Gen` and the cups and caps of the second
duality. The first goes from `E_j F_i 1_λ` to `F_i E_j 1_λ`: the cup `1 ⇒ F_i E_i` on the left
of `E_j F_i`, then the crossing `E_i E_j ⇒ E_j E_i` in the middle of `F_i E_i E_j F_i`, then the
cap `E_i F_i ⇒ 1` on the right of `F_i E_j E_i F_i`. The second goes from `F_i E_j 1_λ` to
`E_j F_i 1_λ`: the cup `1 ⇒ E_i F_i` on the right of `F_i E_j`, then the crossing
`E_j E_i ⇒ E_i E_j` in the middle of `F_i E_j E_i F_i`, then the cap `F_i E_i ⇒ 1` on the left
of `F_i E_i E_j F_i`. -/
def sidewaysPair (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
    ((homMk [(1, j), (-1, i)] (by simp [wordAct, act, ← hν, sub_eq_add_neg]) :
        (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk nu) ⟶
      homMk [(-1, i), (1, j)] (by simp [wordAct, act, ← hν, sub_eq_add_neg, add_right_comm])) ×
    ((homMk [(-1, i), (1, j)] (by simp [wordAct, act, ← hν, sub_eq_add_neg, add_right_comm]) :
        (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk nu) ⟶
      homMk [(1, j), (-1, i)] (by simp [wordAct, act, ← hν, sub_eq_add_neg])) :=
  (cell _ _ (gen k α lam [] (Gen.unit i) [(1, j), (-1, i)] *
        gen k α lam [(-1, i)] (Gen.cross i j) [(-1, i)] *
        gen k α lam [(-1, i), (1, j)] (Gen.counit i) [])
      (id (mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [(1, j), (-1, i)])
        (gen_cross_mem_cells lam [(-1, i)] i j [(-1, i)]))
        (gen_counit_mem_cells lam [(-1, i), (1, j)] i []))),
    cell _ _ (gen k α lam [(-1, i), (1, j)] (Gen.lunit i) [] *
        gen k α lam [(-1, i)] (Gen.cross j i) [(-1, i)] *
        gen k α lam [] (Gen.lcounit i) [(1, j), (-1, i)])
      (id (mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [(-1, i), (1, j)] i [])
        (gen_cross_mem_cells lam [(-1, i)] j i [(-1, i)]))
        (gen_lcounit_mem_cells lam [] i [(1, j), (-1, i)]))))

end Presented

namespace U

open Bicategory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The sideways crossings of the 2-category `U` of Khovanov and Lauda, for two colours `i` and
`j`, possibly equal, and a weight `lam`: the pair of 2-morphisms between the 1-morphisms
`E_j F_i 1_λ` and `F_i E_j 1_λ`, both from `lam` to `nu = lam - α_i + α_j`, obtained from the
crossing of two upward strands by bending its strand of colour `i` around with a cup and a cap.

The first component is the sideways crossing from `E_j F_i 1_λ` to `F_i E_j 1_λ`, the composite
`E_j F_i 1_λ ⇒ F_i E_i E_j F_i 1_λ ⇒ F_i E_j E_i F_i 1_λ ⇒ F_i E_j 1_λ` of the cup `1 ⇒ F_i E_i`
on the left, the crossing `E_i E_j ⇒ E_j E_i` in the middle and the cap `E_i F_i ⇒ 1` on the
right. The second component is the sideways crossing from `F_i E_j 1_λ` to `E_j F_i 1_λ`, the
composite `F_i E_j 1_λ ⇒ F_i E_j E_i F_i 1_λ ⇒ F_i E_i E_j F_i 1_λ ⇒ E_j F_i 1_λ` of the cup
`1 ⇒ E_i F_i` on the right, the crossing `E_j E_i ⇒ E_i E_j` in the middle and the cap
`F_i E_i ⇒ 1` on the left.

See more: khovanov-lauda-iii p.24
See more: khovanov-lauda-iii p.24
Convention: `U` is `KacMoody.U` with any compatible bubble parameters; a composite of 1-morphisms is written with the factor applied first on the right, so `E_j F_i 1_λ` is `F_i 1_λ` followed by `E_j 1_{λ - α_i}`; the cups and caps are the generating units and counits of the two dualities of `E_i` and `F_i`. -/
def sidewaysCrossings (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
    (F k α h Q c i lam (lam - α i) rfl ≫ E k α h Q c j (lam - α i) nu hν ⟶
      E k α h Q c j lam (lam + α j) rfl ≫
        F k α h Q c i (lam + α j) nu (by rw [← hν]; abel)) ×
    (E k α h Q c j lam (lam + α j) rfl ≫ F k α h Q c i (lam + α j) nu (by rw [← hν]; abel) ⟶
      F k α h Q c i lam (lam - α i) rfl ≫ E k α h Q c j (lam - α i) nu hν) :=
  KacMoody.sidewaysPair i j lam nu hν

end U

end KacMoody
