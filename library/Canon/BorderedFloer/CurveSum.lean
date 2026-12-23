/-
The direct sum of the local systems of parallel decorated curves.
-/
import Canon.BorderedFloer.DecoratedCurve

/-!
# Sums of parallel decorated curves

## Main definitions

* `BorderedFloer.DecoratedCurve.IsDirectSum`: one curve carries the direct sum of the local systems
  of a family of curves parallel to it.
-/

namespace BorderedFloer

/-- The local system of `c` has the automorphism `A` once round `γ`: the curve of `c` is regularly
homotopic to `γ` in the punctured torus and `A` is its automorphism, or it is regularly homotopic to
the reverse of `γ` and `A` is the inverse of its automorphism. -/
def DecoratedCurve.HasMonodromyAlong (c : DecoratedCurve) (γ : ℝ → ℝ × ℝ)
    (A : GL (Fin c.rank) (ZMod 2)) : Prop :=
  (IsRegularlyHomotopic c.curve γ ∧ A = c.monodromy) ∨
    (IsRegularlyHomotopic c.curve (fun t => γ (-t)) ∧ A = c.monodromy⁻¹)

/-- The decorated curve `c` is the sum of the parallel decorated curves `C i`: up to regular
homotopy in the punctured torus, all of them run along one immersed closed curve `γ` or its reverse,
and an isomorphism from the direct sum of the local systems of the `C i` to that of `c` carries the
automorphism of `C i` once round `γ`, on its summand, to that of `c` once round `γ`.

See more: hrw-bordered-floer-homology p.51
Convention: parallel means equal up to regular homotopy in the punctured torus (all lifts avoid the lattice of punctures), reversal allowed; the curves form any family (with a local system of positive dimension on `c`, a finite nonempty one); where a curve is parallel both ways either automorphism is allowed. -/
def DecoratedCurve.IsDirectSum {ι : Type*} [DecidableEq ι] (C : ι → DecoratedCurve)
    (c : DecoratedCurve) : Prop :=
  ∃ γ, IsImmersedCurve γ ∧
    ∃ (A : (i : ι) → GL (Fin (C i).rank) (ZMod 2)) (B : GL (Fin c.rank) (ZMod 2))
      (e : ((i : ι) → Fin (C i).rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c.rank → ZMod 2)),
      (∀ i, (C i).HasMonodromyAlong γ (A i)) ∧ c.HasMonodromyAlong γ B ∧
        ∀ i v, e (Pi.single i ((A i).val.mulVec v)) = B.val.mulVec (e (Pi.single i v))

end BorderedFloer
