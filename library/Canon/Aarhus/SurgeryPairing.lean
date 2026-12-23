/-
The pairings in the rational surgery formula of Bar-Natan and Lawrence.
-/
import Canon.Aarhus.SeriesPairing
import Canon.Bordism.Basic
import Canon.Jacobi.ChordSpace
import Canon.Knot.Framing
import Canon.Knot.KeyChain
import Canon.Kontsevich.FramedLink
import Canon.Jacobi.CompletedDiffOp
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.FullOpenOfOpen
import Canon.Lemmas.Jacobi.InverseWheels
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery

/-!
# The pairings of the rational surgery formula

The rational surgery formula of Bar-Natan and Lawrence pairs the Kontsevich integral of a knot,
moved to open diagrams, against wheels and the exponential of a strut. For a Seifert fibred
space over the sphere the knot is replaced by a product of wheels.

## Main definitions

* `Aarhus.knotOpenIntegral K`: the integral `σ Z(K⁰)` of a knot among open diagrams.
* `Aarhus.surgeryPairing C p q`: the Gaussian integral of the surgery formula, a multiple of
  `⟨C, Ω_x⁻¹ Ω_{x/p} exp (-q x²/2p)⟩`.
* `Aarhus.seifertPairing p e`: the pairing `⟨Ω_x^(2-n) ∏ Ω_{x/p_i}, exp (-x²/2e)⟩` divided by
  `⟨Ω_x, Ω_x⟩`.
* `Aarhus.IsSeifertSurgery b p q M`: `M` is `S³(b; p₁/q₁, …, p_n/q_n)`.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi

/-- The Kontsevich integral of a knot `K` in `ℝ³` with framing zero, read in the space `B` of open
diagrams with legs of one colour: the series `σ Z(K⁰)` whose symmetrisation is `Z(K⁰)`. It is the
only series of open diagrams with a leg on every component that has this symmetrisation:
`Aarhus.map_eq_knotOpenIntegral_iff`. It is the wheels element for the unknot
(`Published2.WheeledKontsevich.knotOpenIntegral_unknot`).

See more: bar-natan-le-thurston-wheels p.5
See more: bar-natan-le-thurston-wheels p.4
See more: bar-natan-lawrence-rational-surgery-formula p.41
Convention: `σ = χ⁻¹`, `χ` the average over orders of legs, applied to `Z(K⁰)` itself, with neither the factor `ν` of the checked integral of links nor a wheeling map, so it is `Ω` at the unknot; read among all open diagrams; complex coefficients. -/
def knotOpenIntegral (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    FullOpenSpace.Completed ℂ :=
  GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ) (fun _ _ h => FullOpenSpace.ofOpen_mem_degreePart h)
    ((LinearEquiv.ofBijective (completedSymmetrization ℂ)
      (completedSymmetrization_bijective ℂ)).symm
        (ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral ⟨K, fun _ => 0⟩)))

/-- The formal Gaussian integral `∫ Ž(K⁰) ⊔ exp (p x² / 2q) ⊔ Ω_{x/q} dx` of the rational surgery
formula, for one component with coefficient `p / q`. The argument is `C = σ Z(K⁰)` and
`Ž = Ω̂⁻¹ C` is its wheeled form, the operator of `Ω⁻¹` applied to it. As the integral of
`exp (l x² / 2) ⊔ P` over `x` is `⟨P, exp (-x² / 2l)⟩`, it is the pairing of `Ω̂⁻¹ C ⊔ Ω_{x/q}`
with `exp (-q x² / 2p)`. For every `C` without struts its value is `exp (-θ / 48pq)` times the
pairing `⟨C, Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)⟩` of the surgery formula
(`Aarhus.surgeryPairing_eq_thetaExp_mul_seriesPairing`). For a surgery on the knot `K` with
coefficient `p / q` this formal Gaussian integral is the value of the Århus integral, up to an
exponential of `θ` that depends on `p / q` alone:
`Aarhus.isValue_iff_eq_thetaExp_mul_surgeryPairing`.

See more: bar-natan-lawrence-rational-surgery-formula p.49
See more: bar-natan-lawrence-rational-surgery-formula p.11
See more: bar-natan-lawrence-rational-surgery-formula p.10
Convention: one component (p. 10, 11); `C` is `σZ(K⁰)` (`knotOpenIntegral K`), so `Ω̂⁻¹C` is p. 46's `Zw(K⁰)`; the integral alone, without p. 49's exponential of `θ`; `Ω_{x/q}` is `Ω_{x/|q|}` (legs even); domain: `C` strut-free, `p ≥ 1`, `q ≠ 0`, else infinite sums and `0⁻¹` are zero; complex coefficients. -/
def surgeryPairing (C : FullOpenSpace.Completed ℂ) (p : ℕ) (q : ℤ) : Space.Completed ℂ :=
  seriesPairing
    (FullOpenSpace.completedDiffOp ℂ ⟨GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ),
        FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries ℂ⟩ C *
      scaledWheels q.natAbs)
    (strutExponential (-(q : ℂ) / (2 * p)))

/-- The normalised pairing `⟨Ω_x, Ω_x⟩⁻¹ ⟨Ω_x^(2-n) ∏ Ω_{x/p_i}, exp (-x² / 2e)⟩` in the value
of a Seifert fibred space over the sphere with exceptional fibres of orders `p_i` and rational
Euler number `e`. Times an exponential of the theta graph it is the value of the invariant on the
Seifert fibred space: `Aarhus.seifertSurgery_spec`. Every value of the invariant on such a space is
it times an exponential of the theta graph: `Aarhus.IsValue.eq_seifertPairing_mul`.

See more: bar-natan-lawrence-rational-surgery-formula p.11
Convention: only the pairing factor of the value on p. 11, without its factor `exp (θ/48 (e₀ - 3 sign e₀ - ∑ S(q_i/p_i)))`; `e = -e₀` for the source's `e₀ = b + ∑ q_i/p_i`; domain: `p_i ≥ 1` and `e ≠ 0`, outside it `0⁻¹` counts as zero; complex coefficients. -/
def seifertPairing {n : ℕ} (p : Fin n → ℕ) (e : ℚ) : Space.Completed ℂ :=
  Ring.inverse (seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ)) *
    seriesPairing
      (GradedCompletion.exp ((2 - (n : ℂ)) • FullOpenSpace.wheelSeries ℂ) *
        ∏ i, scaledWheels (p i))
      (strutExponential (-1 / (2 * (e : ℂ))))

/-- `M` is the Seifert fibred space `S³(b; p₁/q₁, …, p_n/q_n)` over the sphere, with orbit
invariants `(p_i, q_i)` and bundle invariant `b`: the oriented Dehn surgery on the key chain in
the 3-sphere with coefficient `-b` on the circle and `p_i / q_i` on its meridians. For
`0 < q_i < p_i` these are the manifolds with a Seifert fibration over the sphere with these
invariants, by `Checks.KeyChainSeifert.isSeifertSurgery_iff`.

See more: bar-natan-lawrence-rational-surgery-formula p.11
Convention: the space is given by its key-chain surgery, as on the page, with `-b` on the circle and `p_i / q_i` on the rings (so `e = -b - ∑ q_i/p_i`), relative to a zero-framed tube; `p_i ≥ 1` and coprime `p_i`, `q_i` are part of the notion; `q_i` outside `0 < q_i < p_i` are allowed, which changes only `b`. -/
def IsSeifertSurgery {n : ℕ} (b : ℤ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (M : BordismB.ClosedOrientedManifold 3) : Prop :=
  (∀ i, 1 ≤ p i ∧ IsCoprime (p i : ℤ) (q i)) ∧
  ∃ T : Knot.Tube (Knot.keyChain n).toSphere, T.IsZeroFramed ∧
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (Fin.cons (-b) fun i => (p i : ℤ) : Fin (n + 1) → ℤ) (Fin.cons 1 q : Fin (n + 1) → ℤ)
      M.orientation

end Aarhus

end
