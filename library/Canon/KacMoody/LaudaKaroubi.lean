/-
The idempotents `e_{w₀}`, `e'_{w₀}` and the idempotent completion `U̇` of the 2-category of Lauda
for quantum `sl₂`.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.KacMoody.DividedPower.Letter
import Canon.KacMoody.LaudaTwoCategory
import Canon.Lemmas.KacMoody.GrothendieckFree

/-!
# Idempotents and idempotent completion of Lauda's 2-category

* `KacMoody.Lauda.eW0 n a`: the 2-endomorphism of `E^a 1_n` by which the idempotent
  `x₁^{a-1} ⋯ x_{a-1} ∂_{w₀}` of the nil Hecke ring acts, in the 2-category of diagrams of `U*`.
* `KacMoody.Lauda.eW0F n a`: the 2-endomorphism of `F^a 1_n` given by the diagram of
  `KacMoody.Lauda.eW0` turned by 180 degrees.
* `KacMoody.Lauda.UDot k`: the 2-category `U̇` over a field `k`, the completion by images of
  idempotents of each category of 1-morphisms of `U`, with the comparison from `U`, the grading
  shifts and the graded homs.
-/

open CategoryTheory Bicategory

universe w

namespace KacMoody.Lauda

/-- The idempotent `e_{w₀}` of `E^a 1_n`: in the calculus of diagrams of `U*`, the 2-endomorphism
of the `a`-th power of `E` at the weight `n` that the element `x^δ ∂_{w₀}` of the nil Hecke ring
gives, where `x_r` acts by the dot on the strand number `r`, `∂_r` by the crossing of the strands
`r` and `r + 1`, and `δ = (a - 1, …, 1, 0)`. Its degree is zero, so it is a 2-morphism of `U`.

See more: lauda-categorification-quantum-sl2 p.74
See more: lauda-categorification-quantum-sl2 p.74
Convention: `U*` is `KacMoody.Lauda.Diagrams`, over `ℤ`; the nil Hecke ring acts by dots and crossings, strands counted from the left; for `a = 0` the value is the identity of `1_n`. -/
noncomputable def eW0 (n : ℤ) (a : ℕ) :
    KacMoody.U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) [(1, (), a)] n
        (n + 2 * a) (sl2_add_wtDiv_E n a) ⟶
      KacMoody.U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) [(1, (), a)] n
        (n + 2 * a) (sl2_add_wtDiv_E n a) :=
  KacMoody.U.letterIdem ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) 1 () a n
    (n + 2 * a) (sl2_add_wtDiv_E n a)

/-- The idempotent `e'_{w₀}` of `F^a 1_n`: in the calculus of diagrams of `U*`, the diagram of
`e_{w₀}` turned by 180 degrees. So the strand number `r` of `F^a 1_n`, counted from the right
starting at `0`, carries `a - 1 - r` dots, and these dots are followed by the crossing of all the
strands, written as the product of `T₀ (T₁ T₀) ⋯ (T_{a-2} ⋯ T₀)` for the crossings `T_r` of
neighbouring downward strands numbered in the same way. Its degree is zero.

See more: lauda-categorification-quantum-sl2 p.74
See more: lauda-categorification-quantum-sl2 p.72
See more: lauda-categorification-quantum-sl2 p.74
Convention: `U*` is `KacMoody.Lauda.Diagrams`, over `ℤ`; as in the proof of Theorem 8.5, `β′` turns the diagram given by `β` by 180°: strands count from the right, crossings keep their sign, vertical order is reversed; for `a = 0` it is `𝟙`. -/
noncomputable def eW0F (n : ℤ) (a : ℕ) :
    KacMoody.U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) [(-1, (), a)] n
        (n - 2 * a) (sl2_add_wtDiv_F n a) ⟶
      KacMoody.U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) [(-1, (), a)] n
        (n - 2 * a) (sl2_add_wtDiv_F n a) :=
  let f : (PresentedBicategory.mk n : PresentedBicategory ℤ (act RankOne.root) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y)) ⟶
        PresentedBicategory.mk (n - 2 * a) :=
    KacMoody.U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) [(-1, (), a)] n
      (n - 2 * a) (sl2_add_wtDiv_F n a)
  (KLRAlgebra.nilLong (fun r => blockCross f (-1) () [] [] a (a - 2 - r)) a *
    KLRAlgebra.nilStair (fun r => blockDot f (-1) () [] [] a (a - 1 - r)) a : End f)

/-- The diagrams of Lauda's calculus over a field `k`: the 2-category `KacMoody.U` over `k` for
`sl₂`, with bubbles of degree zero equal to `1`. -/
abbrev DiagramsOver (k : Type w) [Field k] : Type :=
  KacMoody.U k RankOne.root RankOne.coroot (fun _ _ => 0) fun _ _ => 1

/-- The grading of the diagrams over `k` by the degree of a diagram. -/
@[instance_reducible]
noncomputable def diagramsOverGrading (k : Type w) [Field k] : Grading (DiagramsOver k) :=
  KacMoody.U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) sl2CartanDatum
    (fun _ _ => rfl) (fun _ => rfl) fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The 2-category `U̇` of Lauda for quantum `sl₂` over a field `k`. Here `U` over `k` has as
1-morphisms the formal finite direct sums of shifted words `x{t}` in `E` and `F` and as
2-morphisms the matrices of `k`-linear combinations of diagrams whose entry from `x{t}` to
`y{t'}` has degree `t - t'`. The bicategory `U̇` has the objects of `U`, the Karoubi envelopes of
its categories of 1-morphisms and the induced composition. The value consists of the comparison
pseudofunctor `U → U̇`, the shifts `x ↦ x{s}` of `U̇` and the graded homs
`⨁ s : ℤ, Hom(x{s}, y)`, `k`-vector spaces.

See more: lauda-categorification-quantum-sl2 p.73
See more: lauda-categorification-quantum-sl2 p.73
Convention: `U*` tensored with `k` is presented over `k` by the same diagrams and relations (`KacMoody.U` for `sl₂`); `U` is `FormalSums (Shifted _)` of it; composition is in diagrammatic order. -/
noncomputable def UDot (k : Type w) [Field k] :
    letI := diagramsOverGrading k
    Pseudofunctor (FormalSums (Shifted (DiagramsOver k)))
        (LocalIdempotentCompletion (FormalSums (Shifted (DiagramsOver k)))) ×
      (∀ a b : LocalIdempotentCompletion (FormalSums (Shifted (DiagramsOver k))),
        ℤ → (a ⟶ b) ⥤ (a ⟶ b)) ×
      (∀ {a b : LocalIdempotentCompletion (FormalSums (Shifted (DiagramsOver k)))},
        (a ⟶ b) → (a ⟶ b) → ModuleCat.{w} k) :=
  letI := diagramsOverGrading k
  Shifted.completeIdempotents k (DiagramsOver k) fun r _ hx =>
    KacMoody.U.smul_mem_grading_deg sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) r hx

end KacMoody.Lauda
