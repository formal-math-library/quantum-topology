import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Canon.AlgebraicTopology.Spectrum.SModule.Basic
import Canon.AlgebraicTopology.Spectrum.Thom.Units
import Canon.AlgebraicTopology.Spectrum.Diagram.DayConvolution
import Canon.Lemmas.LSpace.StarModule
import Canon.Lemmas.LSpace.ZeroSpace

universe u v w

open CategoryTheory Opposite Simplicial WithLp unitInterval SimplicialObject AdditionalLemmas
noncomputable section

namespace CoordinateFree.LSpace

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒯 : SpaceSetting}

set_option hygiene false in
local notation "ℒ(" n ")" => (linearIsometriesOperad U).ops n

/-- The point `|x, t| ∈ |X|` represented by `x ∈ X_k` and `t ∈ Δ^k`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, §3.1, prose.
Catalogue: ht-con-bar-construction. -/
def realizationMk (X : SimplicialObject TopCat.{w}) (k : ℕ) (x : X _⦋k⦌)
    (t : SimplexCategory.toTop.{w}.obj ⦋k⦌) : geometricRealization.obj X :=
  (Limits.coend.ι ((SimplexCategory.realizationBifunctor (𝟭 _)).obj X) ⦋k⦌).hom (x, t)

/-- The inclusion `U → U²`, `u ↦ (u, 0)`, of the first summand.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, §3.1, prose.
Catalogue: ht-con-bar-construction. -/
def inl : U →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U where
  toFun x := toLp 2 ![x, 0]
  map_add' x y := PiLp.ext fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.add_apply, add_zero]
  map_smul' c x := PiLp.ext fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RingHom.id_apply, PiLp.smul_apply, smul_zero]
  norm_map' x := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_eq_of_L2, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero,
      norm_nonneg, Real.sqrt_sq]

end CoordinateFree.LSpace

namespace CoordinateFree

open LSpace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- The zero subspace `0 ∈ 𝕌`, indexing the zeroth space `E(0)` of a spectrum.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, §3.2, prose [21, 7.4].
Catalogue: ht-def-the-rigid-zero-space-functor-s-on-s-modules. -/
def zeroIndex : 𝕌 := ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ U) from inferInstance⟩

variable {𝕃 : LinearIsometriesMonad.{u, v} U}

variable [IsUniverse U] (L : LSmashStructure 𝕃.toMonad)

end CoordinateFree
