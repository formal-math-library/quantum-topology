import Canon.Homfly.OcneanuTrace.Statements
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Homfly.ClosureTrace
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.LinkPoly.HomflyExistence

/-!
# The HOMFLY-PT polynomial through the Ocneanu trace: proof

The HOMFLY-PT polynomial of links is obtained from a function on oriented diagrams with the
HOMFLY-PT relations (`LinkPoly.exists_isHomflyPT`,
`Homfly.exists_isHomflyPolynomial_of_isHomflyPT`).  A closure of a braid has the closure diagram
of a word of the braid as a diagram (`Braid.IsClosure.exists_isDiagramOfSphere`), and on closure
diagrams a function with the HOMFLY-PT relations is the normalised Ocneanu trace
(`LinkPoly.IsHomflyPT.apply_closureDiagram_zpow`, `LinkPoly.IsHomflyPT.apply_closureDiagram_pow`).
The two statements on the trace are consequences of the properties of an Ocneanu trace.
-/

open scoped Manifold

attribute [local instance 100000] chartedSpaceSelf

namespace Homfly

/-- The HOMFLY-PT polynomial of the closure of a braid is a normalised Ocneanu trace of the braid,
over the field `ℚ(v, z)` and with the trace of parameter `τ = z / (1 - v ^ 2)` on the Hecke
algebras with quadratic relation `T ^ 2 = z T + 1`; the trace of the image of a braid is invariant
under conjugation, and the two ways of adding a strand to a braid multiply the trace of the
rescaled braid by the same factor `v τ`.

Route: the source (Birman and Brendle, Section 4.2, after Jones) cites Ocneanu's Theorem 12, the
trace on the tower of Hecke algebras: it is `HeckeAlgebraB.exists_isOcneanuTrace`, through
`HeckeAlgebraB.ocneanuTrace`. The remark that the second property of the trace makes it invariant
on conjugacy classes is the second part, from the trace law of `HeckeAlgebraB.IsOcneanuTrace`; the
rescaling after which both stabilisations have the same effect on the trace is the third part,
from `HeckeAlgebraB.IsOcneanuTrace.markov_right`, the compatibility of the trace with the tower and
`HeckeAlgebraB.braidHom_σ_inv`. The skein relation of the resulting invariant, which the source
quotes from Proposition 6.2 of Jones, holds here because the invariant is a HOMFLY polynomial from
the start. The formulas are proved for every function with the three properties of the HOMFLY
polynomial, since there is only one, `Homfly.IsHomflyPolynomial.ext`. Departures: the source gets
an invariant of links from the rescaled trace by Markov's theorem and then finds the skein
relation; here the invariant of links is the HOMFLY-PT polynomial built on diagrams,
`LinkPoly.exists_isHomflyPT`, carried to links by Reidemeister's theorem in
`Homfly.exists_isHomflyPolynomial_of_isHomflyPT`; a closure of a braid has the closure diagram of
a word of the braid as a diagram by `Braid.IsClosure.exists_isDiagramOfSphere`; and the value on
closure diagrams is identified with the normalised trace in
`LinkPoly.IsHomflyPT.apply_closureDiagram_zpow` and
`LinkPoly.IsHomflyPT.apply_closureDiagram_pow`, which use the elementary half of Markov's theorem
only (Markov moves of braids are Reidemeister moves of closure diagrams,
`Braid.apply_closure_eq_of_markovEquiv`) and the descent
`HeckeAlgebraB.eq_ocneanuTrace_of_skein_of_markovEquiv` of a Markov-invariant function with the
skein relation to the Hecke algebras. -/
theorem exists_isHomflyPolynomial_eq_ocneanuTrace_proved {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (v : Kˣ) (z τ : K)
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hz : z = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    (hτ : τ = z / (1 - (v : K) ^ 2)) :
    ((∃ P : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ → K,
        IsHomflyPolynomial v⁻¹ z P) ∧
      ∀ P : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ → K,
      IsHomflyPolynomial v⁻¹ z P →
      ∀ (n : ℕ), 1 ≤ n → ∀ (β : Braid.BraidGroup n) (k : ℕ)
        (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k.succ),
        Braid.IsClosure β L →
        P k L.toSphere =
            (v : K) ^ (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) - (n : ℤ) + 1) *
              τ ^ (1 - (n : ℤ)) *
              HeckeAlgebraB.ocneanuTrace z 1 τ n
                (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n β) ∧
          P k L.toSphere =
            (((v : K)⁻¹ - (v : K)) / z) ^ (n - 1) *
              (v : K) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) *
              HeckeAlgebraB.ocneanuTrace z 1 τ n
                (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n β)) ∧
    (∀ (n : ℕ) (α β : Braid.BraidGroup n),
      HeckeAlgebraB.ocneanuTrace z 1 τ n
          (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n (α * β * α⁻¹)) =
        HeckeAlgebraB.ocneanuTrace z 1 τ n (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n β)) ∧
    ∀ (n : ℕ) (w : Braid.BraidGroup n) (i : Fin (n + 1 - 1)), i.val + 1 = n →
      HeckeAlgebraB.ocneanuTrace z 1 τ (n + 1)
          (HeckeAlgebraB.incl z 1 (Nat.le_succ n)
            (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n w) *
            (v : K) • @HeckeAlgebraB.braidHom K _ z 1 invertibleOne (n + 1)
              (Braid.BraidGroup.σ i)) =
        (v : K) * τ *
          HeckeAlgebraB.ocneanuTrace z 1 τ n (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n w) ∧
      HeckeAlgebraB.ocneanuTrace z 1 τ (n + 1)
          (HeckeAlgebraB.incl z 1 (Nat.le_succ n)
            (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n w) *
            (v : K)⁻¹ •
              @HeckeAlgebraB.braidHom K _ z 1 invertibleOne (n + 1) (Braid.BraidGroup.σ i)⁻¹) =
        (v : K) * τ *
          HeckeAlgebraB.ocneanuTrace z 1 τ n
            (@HeckeAlgebraB.braidHom K _ z 1 invertibleOne n w) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact (map_ne_zero_iff _ hinj).2 (MvPolynomial.X_ne_zero 1)
  have h1 : 1 - (v : K) ^ 2 ≠ 0 := by
    have e : 1 - (v : K) ^ 2 =
        algebraMap (MvPolynomial (Fin 2) ℚ) K (1 - MvPolynomial.X 0 ^ 2) := by
      rw [hv, map_sub, map_one, map_pow]
    rw [e]
    refine (map_ne_zero_iff _ hinj).2 fun h0 => ?_
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) h0
    simp at this
  have hτ' : τ * (1 - (v : K) ^ 2) = z := by rw [hτ, div_mul_cancel₀ _ h1]
  have htr : HeckeAlgebraB.IsOcneanuTrace z 1 τ (HeckeAlgebraB.ocneanuTrace z 1 τ) :=
    Classical.choose_spec (HeckeAlgebraB.exists_isOcneanuTrace z 1 τ)
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT v⁻¹ z (((v : K)⁻¹ - (v : K)) / z) (by
    rw [mul_div_cancel₀ _ hz0, inv_inv, Units.val_inv_eq_inv_val])
  obtain ⟨P₀, hP₀, hPF⟩ := exists_isHomflyPolynomial_of_isHomflyPT
    (IsRegular.of_ne_zero hz0).left hF
  refine ⟨⟨⟨P₀, hP₀⟩, fun P hP n hn β k L hL => ?_⟩, fun n α β => ?_, fun n w i hi => ?_⟩
  · obtain rfl : P = P₀ := IsHomflyPolynomial.ext hP hP₀
    obtain ⟨w, rfl, hw⟩ := hL.exists_isDiagramOfSphere
    rw [hPF k L.toSphere ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ hw]
    exact ⟨@LinkPoly.IsHomflyPT.apply_closureDiagram_zpow K _ v z F invertibleOne hF hz0 τ hτ' _
        htr n hn w,
      @LinkPoly.IsHomflyPT.apply_closureDiagram_pow K _ v z F invertibleOne hF hz0 τ hτ' _
        htr n hn w⟩
  · rw [map_mul, htr.map_mul_comm, ← map_mul, inv_mul_cancel_left]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨i.val, hi.symm⟩
    have hi' : i = Fin.last m := Fin.ext (by simpa using hi)
    subst hi'
    constructor
    · rw [mul_smul_comm, map_smul, @HeckeAlgebraB.braidHom_σ K _ z 1 invertibleOne,
        htr.markov_right, smul_eq_mul]
      ring
    · rw [mul_smul_comm, map_smul, @HeckeAlgebraB.braidHom_σ_inv K _ z 1 invertibleOne,
        @invOf_one K _ invertibleOne, one_smul, mul_sub, mul_smul_comm, mul_one, map_sub,
        map_smul, htr.markov_right, htr.map_incl, smul_eq_mul, smul_eq_mul]
      field_simp
      linear_combination (HeckeAlgebraB.ocneanuTrace z 1 τ (m + 1)
        ((@HeckeAlgebraB.braidHom K _ z 1 invertibleOne (m + 1)) w)) * hτ'

end Homfly
