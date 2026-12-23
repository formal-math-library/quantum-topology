import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace

universe u

open EInfinityRingSpace

namespace RingSpaceSanity

/-- A map of `E∞` ring spaces sends `0 = θ₀(∗)` to `0`. -/
theorem hom_apply_zero {Q : Operad.EInfinityPair.{u}} {A B : EInfinityRingSpace Q}
    (f : Hom A B) : f.toContinuousMap A.zero = B.zero :=
  (f.isHom_add (default : Q.add.ops 0) Fin.elim0).trans
    (congrArg (B.addAct.act (default : Q.add.ops 0)) (funext fun i => i.elim0))

/-- An essentially discrete `E∞` ring space, in the sense defined here, has `πₙ(A, 0) = 0` for
`n ≥ 1` (the source's condition). -/
theorem isEssentiallyDiscrete_homotopyGroup {Q : Operad.EInfinityPair.{u}}
    (A : EInfinityRingSpace Q) (h : A.IsEssentiallyDiscrete) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (A.homotopyGroup n) :=
  h n hn A.zero

end RingSpaceSanity
