/-
Restriction of representations along a homomorphism.
-/
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.Comodule.Abelian

/-!
# Restriction of representations

Restriction of finite-dimensional comodules along a map of coalgebras is functorial, keeps the
spaces and the linear maps, and so preserves short exact sequences. Restricting twice is
restricting along the composite.

## Main definitions

* `FDComod.restrictHom`: the restriction of a map of representations.

## Main results

* `FDComod.shortExact_map_restrict`, `FDComod.restrict_restrict`.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u v

namespace FDComod

variable {k : Type u} [Field k] {A B C : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [AddCommMonoid B] [Module k B] [Coalgebra k B] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  (φ : A →ₗc[k] B)

/-- A map of representations, as a map of their restrictions. -/
def restrictHom {M N : FDComod k A} (f : M ⟶ N) : M.restrict φ ⟶ N.restrict φ :=
  ofHom (M := M.restrict φ) (N := N.restrict φ) (Hom.toLinearMap (M := M) (N := N) f) <| LinearMap.ext fun v => by
    show φ.toLinearMap.lTensor N (N.coact (Hom.toLinearMap f v)) =
      (Hom.toLinearMap f).rTensor B (φ.toLinearMap.lTensor M (M.coact v))
    exact (congrArg _ (Hom.comm_apply (M := M) (N := N) f v)).trans
      (rTensor_lTensor_apply A (Hom.toLinearMap (M := M) (N := N) f) φ.toLinearMap _).symm

/-- Restriction of a short complex of representations. -/
abbrev restrictComplex (S : ShortComplex (FDComod k A)) : ShortComplex (FDComod k B) :=
  .mk (restrictHom φ S.f) (restrictHom φ S.g)
    (hom_ext (M := S.X₁.restrict φ) (N := S.X₃.restrict φ)
      (congrArg (Hom.toLinearMap (M := S.X₁) (N := S.X₃)) S.zero))

/-- Restriction preserves short exact sequences. -/
theorem shortExact_map_restrict {S : ShortComplex (FDComod k A)} (hS : S.ShortExact) :
    (restrictComplex φ S).ShortExact :=
  have := hS.mono_f
  have := hS.epi_g
  shortExact_of_range_eq_ker _ _ _ (injective_of_mono S.f) (surjective_of_epi S.g)
    (range_eq_ker_of_shortExact hS)

/-- Restricting twice is restricting along the composite. -/
theorem restrict_restrict (ψ : B →ₗc[k] C) (M : FDComod k A) :
    (M.restrict φ).restrict ψ = M.restrict (ψ.comp φ) := by
  have h : ψ.toLinearMap.lTensor M ∘ₗ φ.toLinearMap.lTensor M ∘ₗ M.coact =
      (ψ.comp φ).toLinearMap.lTensor M ∘ₗ M.coact :=
    LinearMap.ext fun v => ((ψ.toLinearMap.lTensor_comp_apply M φ.toLinearMap _)).symm
  unfold restrict
  congr 2

end FDComod
