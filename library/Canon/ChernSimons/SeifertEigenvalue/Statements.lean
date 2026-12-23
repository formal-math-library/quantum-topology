/-
The eigenvalue-integral form of the U(N) invariant of a Seifert homology sphere.
-/
import Canon.ChernSimons.SeifertEigenvalue
import Canon.ChernSimons.UnitaryMatrixModel
import Canon.ChernSimons.UnitaryPlumbing
import Canon.ChernSimons.UnitaryPlumbing.Forest

/-!
# Mariño's eigenvalue integral for Seifert homology spheres

The surgery formula for `U(N)` on a Seifert homology sphere is a signed sum of surgery sums, which
is an integral term less residue terms, and the integral term is the eigenvalue integral.
-/

open Finset MeasureTheory
open scoped Real

namespace ChernSimons

/-- There are roots of unity `ε_{N, s}`, `s = ±1`, such that for `n ≥ 3`, pairwise coprime
`p_j ≥ 2`, `q_j` coprime to `p_j` with `H = P ∑ q_j / p_j = ±1`, `N ≥ 1` and a level `k ≥ 0`, with
`l = k + N`, `g_s = 2πi / l`, `ĝ = P g_s / H` and `C` the line of direction
`ω = exp (iπ sign (H) / 4)`: the Gaussian decays on `C^N`; the denominator vanishes there only on
the diagonals, across which the integrand is continuous; it converges absolutely, and so does the
integral term; the coefficients have surgery chains.  The star of each choice of chains presents a
homology sphere, as its linking matrix is invertible over `ℤ`, and has a spin structure, a
characteristic sublink.  For each of these the partition function `Z = S_{ρρ} τ` of the surgery
formula is a constant `K` times the signed sum, over the Weyl group elements `w_1, …, w_n` of the
fibres, of the surgery sums of `f (β, x)` at `x = ∑ (w_m(ρ) - q_m δ) / p_m`, where `δ`, `0` or
`1/2`, moves the weights as the spin structure needs.  Gaussian integration, in one coordinate after
another, splits `Z` into the contribution `T` of the trivial connection, over the line of direction
`ω⁻¹`, and finitely many residue terms, taken away: in the coordinate `β_j`, with those before it at
weights off the walls and those after it integrated over the line through `-1/2`, they are the
residues at the points of the walls between that line and the same line moved by `H l P`; for
`N = 1` there are none.  The contribution `T` is `ε_{N, sign H} (N! P^(N/2))⁻¹ exp (g_s Φ)` times
`∫_{C^N} ∏ (dβ_i / 2π)` of the integrand, `Φ = -N (N² - 1) φ / 24`.

Catalogue: qt-thm-w-eigenvalue-integral-form-of-the-u-n-chernsimons
Convention: `T` is the page's integral times `H^N`: for `H = -1` the page turns the arrow of the surgery contour with its line, which gives `(-1)^N` times the integral term of `Z`; here the arrow keeps to increasing real part, and `T` is that term.
First proved or stated (we believe): Rozansky (1994), A contribution of the trivial connection to Jones polynomial and Witten's invariant of 3d manifolds I [SU(2) trivial-connection integral]; Lawrence, Rozansky (1999), Witten–Reshetikhin–Turaev invariants of Seifert manifolds [exact SU(2) formula with residues]; Mariño (2002), Chern-Simons theory, matrix integrals, and perturbative three-manifold invariants [simply-laced groups, U(N) integral]. -/
theorem seifertTrivialContribution_eq_eigenvalueIntegral :
    ∃ ε : ℕ → ℤ → ℂ,
      (∀ N : ℕ, 1 ≤ N → ∀ s : ℤ, (s = 1 ∨ s = -1) → IsOfFinOrder (ε N s)) ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℕ) (q : Fin n → ℤ),
        (∀ j, 2 ≤ p j) → (Pairwise fun i j => Nat.Coprime (p i) (p j)) →
        (∀ j, IsCoprime (q j) (p j : ℤ)) → (seifertH p q = 1 ∨ seifertH p q = -1) →
        ∀ (N k : ℕ), 1 ≤ N →
          let l : ℕ := k + N
          let gs : ℂ := 2 * π * Complex.I / (l : ℂ)
          let P : ℕ := ∏ m, p m
          let H : ℤ := seifertH p q
          let ghat : ℂ := (P : ℂ) * gs / (H : ℂ)
          let ω : ℂ := Complex.exp (π * Complex.I * (H.sign : ℂ) / 4)
          let x : ℂ → (Fin n → Equiv.Perm (Fin N)) → Fin N → ℂ := fun δ w i =>
            ∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ) - (q m : ℂ) * δ) / (p m : ℂ)
          let F : ℂ → (Fin N → ℂ) → ℂ := fun δ β => ∑ w : Fin n → Equiv.Perm (Fin N),
            (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) * seifertWeightFunction k p q β (x δ w)
          let δ : ℂ := (((N + 1 + (k + 1) * P) % 2 : ℕ) : ℂ) / 2
          let K : ℂ := seifertSurgeryPrefactor N k p q * gs ^ N *
            Complex.exp (-(π * Complex.I * (H : ℂ) * (N : ℂ) * δ ^ 2) / ((l * P : ℕ) : ℂ))
          let W : Finset ℤ := Ico (min 0 (H * ((l * P : ℕ) : ℤ))) (max 0 (H * ((l * P : ℕ) : ℤ)))
          let T : ℂ := seifertTrivialContribution N k p q ω⁻¹
          (∀ u : ℝ, ((ω * (u : ℂ)) ^ 2 / ghat).im = 0 ∧ 0 ≤ ((ω * (u : ℂ)) ^ 2 / ghat).re) ∧
          (∀ u v : ℝ, 2 * Complex.sinh ((ω * (u : ℂ) - ω * (v : ℂ)) / 2) = 0 → u = v) ∧
          (∃ G : (Fin N → ℝ) → ℂ, Continuous G ∧ ∀ u : Fin N → ℝ, Function.Injective u →
            G u = seifertEigenvalueIntegrand p ghat l 0 fun i => ω * (u i : ℂ)) ∧
          Integrable (fun u : Fin N → ℝ =>
            seifertEigenvalueIntegrand p ghat l 0 fun i => ω * (u i : ℂ)) ∧
          Integrable (fun u : Fin N → ℝ => F 0 fun i => ω⁻¹ * (u i : ℂ)) ∧
          (∃ a : Fin n → List ℤ, ∀ j, IsSurgeryChain (p j) (q j) (a j)) ∧
          (∀ (a : Fin n → List ℤ) (ha : ∀ j, IsSurgeryChain (p j) (q j) (a j)),
            IsUnit (seifertStar 0 ha).linkingMatrix.det ∧
            (∃ c, ∀ v, (seifertStar 0 ha).linkingMatrix.mulVec c v ≡
              (seifertStar 0 ha).weight v [ZMOD 2]) ∧
            ∀ (hdet : (seifertStar 0 ha).linkingMatrix.det ≠ 0) c
              (hc : ∀ v, (seifertStar 0 ha).linkingMatrix.mulVec c v ≡
                (seifertStar 0 ha).weight v [ZMOD 2]),
              let Z : ℂ := (unitaryVacuumEntry N k : ℂ) * unitaryPlumbingValue N k
                (seifertStar 0 ha) (seifertStar_isAcyclic 0 ha) hdet c hc
              (Z = K * ∑ w : Fin n → Equiv.Perm (Fin N),
                  (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) * seifertSurgerySum k p q (x δ w)) ∧
              (Z = T - K * ∑ j : Fin N,
                  ∑ m ∈ (Fintype.piFinset fun _ : Fin j => W).filter fun m =>
                      ∀ i i', i ≠ i' → ¬ (l : ℤ) ∣ m i - m i',
                    rotatedContourIntegral ω⁻¹ fun u : Fin (N - (j + 1)) → ℂ =>
                      let β : Fin N → ℂ := fun i =>
                        if h : i < j then (m ⟨i, h⟩ : ℂ)
                        else if h : j < i then u ⟨i - (j + 1), by omega⟩ - 1 / 2 else 0
                      seifertResidueTerms (fun z : Fin 1 → ℂ => F δ (Function.update β j (z 0)))
                        ((W.filter fun z => ∃ i, (l : ℤ) ∣ z - m i).image
                            (fun (z : ℤ) _ => (z : ℂ)) ∪
                          (Ioi j ×ˢ Ioo 0 P).image
                            fun y _ => β y.1 + (H : ℂ) * (l : ℂ) * (y.2 : ℂ))) ∧
              (N = 1 → Z = T)) ∧
          T =
            ε N H.sign *
              (1 / ((N.factorial : ℂ) * ((Real.sqrt (P : ℝ) : ℂ)) ^ N)) *
              Complex.exp (gs * (-((N : ℂ) * ((N : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) *
              rotatedContourIntegral ω fun β : Fin N → ℂ =>
                (1 / (2 * π : ℂ)) ^ N * seifertEigenvalueIntegrand p ghat l 0 β := sorry

end ChernSimons
