/-
The exponential series at the critical points of the state integral and at the Galois conjugates
of a solution.
-/
import Canon.KnotResurgence.ComplexVolume
import Canon.KnotResurgence.CriticalPoint
import Canon.KnotResurgence.Stokes

/-!
# The exponential series at critical points and at Galois conjugates

With `ħ = 2 π i τ` the state integral has at a critical point `σ` the expansion
`Φ_σ(τ) = exp (V_σ / ħ) c_σ φ_σ(ħ)`: `V_σ` is the value `S₀`, `φ_σ` is the series of
Dimofte–Garoufalidis and `c_σ² δ_σ` is one fourth root of unity for all `σ`, where `δ` is twice
the one-loop invariant.  Along the Galois orbit of a solution these series are Galois conjugate.
The series at the trivial connection, which the gluing equations do not give, is adjoined.

## Main definitions

* `NeumannZagierDatum.IsSolutionFamily`: the family of expansions at the critical points.
* `NeumannZagierDatum.galoisOrbit`: the conjugates of the shapes of a datum.
* `NeumannZagierDatum.IsGaloisFamily`: the family at a set of critical points that contains the
  conjugates.
* `Resurgence.ExponentialFamily.adjoinTrivial`: a family with one more series of exponent `0`.
-/

noncomputable section

open Complex

open scoped Real

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The series `φ(ħ) = exp (n ħ / 24) A(ħ)`, `A` the perturbative series of the datum. -/
def normalisedSeries (n : ℤ) : PowerSeries ℂ :=
  PowerSeries.rescale ((n : ℂ) / 24) (PowerSeries.exp ℂ) * D.perturbativeSeries

/-- `F` is **the family of asymptotic expansions of the state integral at its critical points**,
indexed by all the non-degenerate ones.  They are the expansions of its integrand by formal Gaussian
integration at these points: `NeumannZagierDatum.isSolutionFamily_iff_gaussian`.  With
`ħ = 2 π i τ`, integers `m`, `n` and one fourth root of unity `ω` for all of them, the member at a
point `σ` is `exp (V / ħ) c φ(ħ)`, where `V`, its exponent, is `m π² / 6` more than the leading
exponent at a lift of the point, `c` a square root of `ω / δ`, `δ` twice the one-loop invariant
there, and `φ(ħ) = exp (n ħ / 24) A(ħ)`.  The translates `Φ_{σ,μ} = q̃^μ Φ_σ` are carried by the
integer of a singular point.  At the figure-eight shapes `e^(π i/3)` the printed `S₀` is `-i Vol`,
so the growing series `3^(-1/4) (1 + 11 ħ/(72 √-3) + ⋯)` is that of `e^(-π i/3)`.

See more: ggm-resurgent-structure-quantum p.3 ; dimofte-garoufalidis-quantum-content-gluing p.26
See more: ggm-resurgent-structure-quantum p.5
Convention: `ħ = 2 π i τ`, so `V / (2 π i τ)` is the source's `V / (2 π τ)` with `i` times its `V`; GGM's growing `σ₁` of the figure-eight is `e^(-π i/3)`; `n`, `ω`, signs, one shift by `π²/6·ℤ` are DG's ambiguity, left free, as is each point's lift; `δ = 2 τ_DG`; domain `det B ≠ 0`, `δ ≠ 0`. -/
def IsSolutionFamily (F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints) : Prop :=
  D.B.det ≠ 0 ∧ ∃ (m n : ℤ) (ω : ℂ), ω ^ 4 = 1 ∧
    ∀ p : D.nondegenerateCriticalPoints,
      (D.atCriticalPoint p.2.1).IsLeadingValue m (F.action p) ∧
        ∃ c : ℂ, c ^ 2 * (2 * (D.atCriticalPoint p.2.1).oneLoop) = ω ∧
          F.series p =
            c • PowerSeries.rescale (2 * π * I) ((D.atCriticalPoint p.2.1).normalisedSeries n)

/-- The **Galois orbit** of the shapes of a datum: the families `σ ∘ z` of their images under the
embeddings `σ` of the field that they generate (theorem
`NeumannZagierDatum.mem_galoisOrbit_iff_exists_embedding`). Each of them is the family of shapes of
exactly one conjugate datum (`NeumannZagierDatum.existsUnique_conjugate`), so it solves the same
equations.

See more: standard textbooks
Convention: `σ` runs over the ring endomorphisms of `ℂ`, every embedding of a number field in `ℂ` being the restriction of one; so the orbit is finite for algebraic shapes, as those of the gluing equations' isolated solutions are. -/
def galoisOrbit : Set (ι → ℂ) :=
  {z | ∃ σ : ℂ →+* ℂ, ∀ t, z t = σ (D.z t)}

/-- `F` is **the family of asymptotic expansions of the state integral at the critical points in
`P`**, a set of non-degenerate critical points that contains all Galois conjugates of the solution
of the datum: the members of `F` are those at the points of `P` of one family of expansions at the
critical points.  They are the expansions of the integrand of the state integral at these points by
formal Gaussian integration, and the other critical points put no condition on them (theorem
`NeumannZagierDatum.isGaloisFamily_iff_gaussian`).  With all non-degenerate critical points for `P`,
where the conjugates are among them, this is the family of Garoufalidis, Gu and Mariño,
`NeumannZagierDatum.IsSolutionFamily` (theorem
`NeumannZagierDatum.isGaloisFamily_iff_isSolutionFamily`); with the Galois orbit for `P` it has the
members at the conjugates of the solution alone.  Up to constant factors the series at the
conjugates are Galois conjugate (theorem `NeumannZagierDatum.IsGaloisFamily.exists_series_eq_map`).

See more: ggm-resurgent-structure-quantum p.6 ; ggm-resurgent-structure-quantum p.5
See more: dimofte-garoufalidis-quantum-content-gluing p.28
Convention: `P`: any set of non-degenerate critical points with the Galois orbit in it, GGM's has all points; `μ`-translates unlabelled; `ħ = 2 π i τ`, `V`: `i` times the source's; `δ = 2 τ_DG`; roots share one `ω`; `n`, `ω`, signs, a common shift in `π²/6·ℤ`, lifts: DG's, free; domain `det B ≠ 0`, `δ ≠ 0`. -/
def IsGaloisFamily {P : Set (ι → ℂ)} (F : Resurgence.ExponentialFamily P) : Prop :=
  D.galoisOrbit ⊆ P ∧ ∃ G, D.IsSolutionFamily G ∧ ∀ p : P,
    ∃ h : (p : ι → ℂ) ∈ D.nondegenerateCriticalPoints,
      F.action p = G.action ⟨p, h⟩ ∧ F.series p = G.series ⟨p, h⟩

end NeumannZagierDatum

namespace Resurgence.ExponentialFamily

/-- The family with **the series at the trivial connection adjoined**: one more index `none`, at
which stands the series `φ₀` with exponent `0`; the other members are those of `F`. With the series
`1` of a knot this adds no Stokes constants: those of `F` remain, with zeros at the new index
(`Resurgence.ExponentialFamily.isStokesData_iff_adjoinTrivial_one`).

See more: standard textbooks -/
def adjoinTrivial {J : Type*} (F : ExponentialFamily J) (φ₀ : PowerSeries ℂ) :
    ExponentialFamily (Option J) where
  action o := o.elim 0 F.action
  series o := o.elim φ₀ F.series

end Resurgence.ExponentialFamily

end
