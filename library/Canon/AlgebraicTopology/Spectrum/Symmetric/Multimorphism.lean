import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence

/-!
# Multimorphisms of symmetric spectra of spaces

A multimorphism `(X¹, …, Xʳ) → Z` consists of maps `X¹_{d₁} ∧ ⋯ ∧ Xʳ_{dᵣ} → Z_{d₁ + ⋯ + dᵣ}` that
respect the symmetric groups and the structure maps in each variable.
-/

open CategoryTheory OnePoint Topology

noncomputable section

universe u

namespace ComplementaryLemmas

/-- The places `d₁ + ⋯ + dᵣ = n`, in `r` blocks. -/
def blocks {r : ℕ} (d : Fin r → ℕ) {n : ℕ} (h : ∑ i, d i = n) : (Σ i, Fin (d i)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr h)

/-- The permutation that takes the last `mᵢ` of the places `(d₁ + ⋯ + dᵣ) + (m₁ + ⋯ + mᵣ)` behind
the `i`-th block of the first ones, for all `i`. -/
def blockInsert {r : ℕ} (d m : Fin r → ℕ) {n k : ℕ} (h : ∑ i, d i = n) (h' : ∑ i, m i = k) :
    Equiv.Perm (Fin (n + k)) :=
  finSumFinEquiv.symm.trans (((blocks d h).symm.sumCongr (blocks m h').symm).trans
    ((Equiv.sigmaSumDistrib _ _).symm.trans ((Equiv.sigmaCongrRight fun _ => finSumFinEquiv).trans
      (blocks (fun i => d i + m i) (by rw [Finset.sum_add_distrib, h, h'])))))

/-- A multimorphism `b : (X¹, …, Xʳ) → Z` of symmetric spectra of spaces: based maps
`b : X¹_{d₁} ∧ ⋯ ∧ Xʳ_{dᵣ} → Z_n` for `n = d₁ + ⋯ + dᵣ`, equivariant for `Σ_{d₁} × ⋯ × Σ_{dᵣ}`, such
that `b(x₁v₁, …, xᵣvᵣ)` is `b(x₁, …, xᵣ)v₁⋯vᵣ` up to the order of the coordinates, where `xv` for
`v ∈ Sᵐ` is the value of the `m`-fold structure map. -/
structure Multimorphism {r : ℕ} (X : Fin r → SymmetricSpectrum.{u})
    (Z : SymmetricSpectrum.{u}) where
  /-- The maps `X¹_{d₁} ∧ ⋯ ∧ Xʳ_{dᵣ} → Z_n`. -/
  map (d : Fin r → ℕ) (n : ℕ) (h : ∑ i, d i = n) : (∀ i, (X i).X (d i)) → Z.X n
  kcont_map (d n h) : KContinuous.{u} (map d n h)
  map_base (d n h x i) : x i = (X i).base (d i) → map d n h x = Z.base n
  map_act (d n h x) (γ : ∀ i, Equiv.Perm (Fin (d i))) :
    map d n h (fun i => (X i).act (d i) (γ i) (x i)) =
      Z.act n ((blocks d h).permCongr (Equiv.sigmaCongrRight γ)) (map d n h x)
  map_σ (d m : Fin r → ℕ) (n k : ℕ) (h : ∑ i, d i = n) (h' : ∑ i, m i = k) (x)
    (v : Fin k → ℝ) :
    map (fun i => d i + m i) (n + k) (by rw [Finset.sum_add_distrib, h, h'])
      (fun i => SymmetricSpectrum.iterStructureMap (X i).base (X i).σ (d i) (m i) (x i)
        ((fun a => v (blocks m h' ⟨i, a⟩) : Fin (m i) → ℝ) : sphere (m i))) =
      Z.act (n + k) (blockInsert d m h h')
        (SymmetricSpectrum.iterStructureMap Z.base Z.σ n k (map d n h x) (v : sphere k))

end ComplementaryLemmas
