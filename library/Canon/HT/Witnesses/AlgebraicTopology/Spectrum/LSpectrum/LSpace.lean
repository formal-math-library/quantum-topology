import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace.Sanity
import Mathlib.Analysis.InnerProductSpace.l2Space

open CategoryTheory CoordinateFree

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.LSpace

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors of `ℓ²(ℕ)` are orthonormal. -/
theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `ℝ^∞` has countably infinite dimension: it is a universe. -/
instance isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- The universe `ℝ^∞` as an object of the category `𝒥` of universes.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, `ℝ^∞` the
standard universe; Schwede, Global homotopy theory, arXiv:1802.09382, Definition 1.1.12;
Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1. -/
def realInftyUniverse : UniverseCat.{0} := ⟨realInfty⟩

/-- The first standard basis vector `e₀ ∈ ℝ^∞`. -/
def e₀ : realInfty := ⟨lp.single 2 0 (1 : ℝ), Submodule.subset_span ⟨0, rfl⟩⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.LSpace
