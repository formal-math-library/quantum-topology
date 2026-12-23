import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence

open CategoryTheory OnePoint

noncomputable section

universe u

namespace MatrixGroupSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- `γ_n : F_nSⁿ → F_0S⁰`, adjoint to the identity `Sⁿ → Sⁿ = (F_0S⁰)ₙ`, i.e. to
`v ↦ σ(η(1), v)`, `η : S⁰ → (F_0S⁰)₀` the unit and `1 ∈ S⁰` the non-base point.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Lemma 10.3
(p. 33).
Catalogue: ht-con-canonical-comparison-map-n-f-n-s-n-f-0-s-0-s. -/
def gamma {n : ℕ} (P : FreeOnSphere.{u} G n n) (Q : FreeOnSphere.{u} G 0 0) :
    P.obj ⟶ Q.obj :=
  P.lift ⟨fun v => Q.obj.σ 0 n n (Nat.zero_add n)
      (Q.unit ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) v,
    (Q.obj.continuous_σ 0 n n _).comp (continuous_const.prodMk continuous_id)⟩
    (Q.obj.σ_infty 0 n n _ _)

end MatrixGroupSpectrum
