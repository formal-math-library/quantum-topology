/-
Fusion multiplicities of the objects of a realisation of multiplicity-free fusion rules.
-/
import Canon.TensorCat.Simples
import Canon.Lemmas.FSymbol.Fusion

namespace FSymbol.Realization

open CategoryTheory MonoidalCategory Limits

universe w v u uS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop} (R : Realization k C N)

/-- The basis vector of an admissible channel is not zero. -/
theorem v_ne_zero {s t u : S} (h : N s t u) : R.v s t u ≠ 0 := by
  intro h0
  have h1 := R.coeff_id u
  rw [← R.v_w s t u h, h0, zero_comp, R.coeff_zero] at h1
  exact zero_ne_one h1

/-- The fusion multiplicity of `X u` in `X s ⊗ X t` is one when the channel `u` of `s ⊗ t` is
admissible and zero otherwise. -/
theorem fusionCoeff_eq [∀ s t u, Decidable (N s t u)] (s t u : S) :
    TensorCat.fusionCoeff k (R.X s) (R.X t) (R.X u) = if N s t u then 1 else 0 := by
  rw [TensorCat.fusionCoeff]
  split_ifs with h
  · exact finrank_eq_one (R.v s t u) (R.v_ne_zero h)
      fun f => ⟨R.coeff u (f ≫ R.w s t u), (R.eq_coeff_smul_v f).symm⟩
  · have : Subsingleton (R.X u ⟶ R.X s ⊗ R.X t) :=
      ⟨fun f g => by
        rw [R.eq_coeff_smul_v f, R.eq_coeff_smul_v g, R.v_eq_zero s t u h, smul_zero, smul_zero]⟩
    exact Module.finrank_zero_of_subsingleton

/-- Objects of a realisation with different labels are not isomorphic. -/
theorem eq_of_nonempty_iso {s t : S} (h : Nonempty (R.X s ≅ R.X t)) : s = t := by
  obtain ⟨e⟩ := h
  by_contra hne
  have h1 := R.coeff_id s
  rw [← e.hom_inv_id, R.hom_eq_zero s t hne e.hom, zero_comp, R.coeff_zero] at h1
  exact zero_ne_one h1

end FSymbol.Realization
