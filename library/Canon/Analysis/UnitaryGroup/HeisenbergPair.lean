/-
Heisenberg pairs in Weyl form.
-/
import Canon.Analysis.UnitaryGroup

/-!
# Heisenberg pairs

## Main definitions

* `IsHeisenbergPair P X`: the groups `exp (i s P)` and `exp (i t X)` satisfy the relation of
  Weyl of `[P, X] = 1 / (2 π i)`.
-/

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Heisenberg pair with `[P, X] = 1/(2πi)`, in Weyl form: the self-adjoint operators are given
by their unitary groups `P s = exp (i s P)` and `X t = exp (i t X)`, and these satisfy
`P s X t = exp (i s t / 2π) X t P s` for all real `s` and `t`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.15
See more: standard textbooks
Convention: a self-adjoint operator is given by the strongly continuous unitary group that it generates, which determines it by Stone's theorem. -/
structure IsHeisenbergPair (P X : ℝ → H →L[ℂ] H) : Prop where
  /-- The first member is a unitary group. -/
  fst : UnitaryGroup P
  /-- The second member is a unitary group. -/
  snd : UnitaryGroup X
  /-- The relation of Weyl. -/
  weyl : ∀ s t : ℝ, P s * X t =
    Complex.exp (((s * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) • (X t * P s)
