/-
Composites of oriented maps with normal homomorphisms.
-/
import Canon.Lemmas.ConformalNet.ElementMap
import Canon.Lemmas.ConformalNet.TensorDefect

/-!
# Composites of oriented maps with normal homomorphisms

An oriented map before or after a normal homomorphism is an oriented map, so two such composites
agree when they do on the factors of a tensor product. Two normal isomorphisms onto one algebra
differ by a normal isomorphism.

## Main results

* `ConformalNet.exists_isOrientedHom_comp`, `ConformalNet.exists_comp_isOrientedHom`: composites.
* `ConformalNet.elementMap_eq_of_factors`, `ConformalNet.elementMap_natural_of_factors`: equality
  on the factors of a tensor product.
* `ConformalNet.exists_comparison`: isomorphisms onto one algebra.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {M M' N N' P L R : VonNeumannAlgCat.{0}} {p : Prop}

/-- An oriented map followed by a normal homomorphism is an oriented map. -/
theorem exists_isOrientedHom_comp (φ : NormalStarAlgHom N.alg P.alg)
    {m : M.Elements →ₗ[ℂ] N.Elements} (hm : IsOrientedHom p m) :
    ∃ f : M.Elements →ₗ[ℂ] P.Elements, IsOrientedHom p f ∧ ∀ x, elementMap φ (m x) = f x := by
  obtain ⟨g, hg, h⟩ := exists_isOrientedHom_eq φ
  exact ⟨g ∘ₗ m, hg.comp hm ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩,
    fun x => h (m x)⟩

/-- A normal homomorphism followed by an oriented map is an oriented map. -/
theorem exists_comp_isOrientedHom {m : N.Elements →ₗ[ℂ] P.Elements} (hm : IsOrientedHom p m)
    (φ : NormalStarAlgHom M.alg N.alg) :
    ∃ f : M.Elements →ₗ[ℂ] P.Elements, IsOrientedHom p f ∧ ∀ x, m (elementMap φ x) = f x := by
  obtain ⟨g, hg, h⟩ := exists_isOrientedHom_eq φ
  exact ⟨m ∘ₗ g, hm.comp hg ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩,
    fun x => congrArg m (h x)⟩

/-- Oriented maps followed by normal homomorphisms agree when they do on the two factors of a
tensor product. -/
theorem elementMap_eq_of_factors {m : M.Elements →ₗ[ℂ] N.Elements} (hm : IsOrientedHom p m)
    {m' : M.Elements →ₗ[ℂ] N'.Elements} (hm' : IsOrientedHom p m')
    (φ : NormalStarAlgHom N.alg P.alg) (ψ : NormalStarAlgHom N'.alg P.alg)
    {e : NormalStarAlgHom M.alg (tensorAlg L R).alg} (he : Function.Bijective (elementMap e))
    (hl : ∀ z x, elementMap e z = leftFactor R.alg x → elementMap φ (m z) = elementMap ψ (m' z))
    (hr : ∀ z y, elementMap e z = rightFactor L.alg y → elementMap φ (m z) = elementMap ψ (m' z))
    (z : M.Elements) : elementMap φ (m z) = elementMap ψ (m' z) := by
  obtain ⟨f, hf, h⟩ := exists_isOrientedHom_comp φ hm
  obtain ⟨g, hg, h'⟩ := exists_isOrientedHom_comp ψ hm'
  exact (h z).trans ((LinearMap.congr_fun (hf.ext_of_tensor hg e he
    (fun z x hz => (h z).symm.trans ((hl z x hz).trans (h' z)))
    fun z y hz => (h z).symm.trans ((hr z y hz).trans (h' z))) z).trans (h' z).symm)

/-- A square of oriented maps commutes when it does on the two factors of a tensor product. -/
theorem elementMap_natural_of_factors {m : M.Elements →ₗ[ℂ] N.Elements} (hm : IsOrientedHom p m)
    {m' : M'.Elements →ₗ[ℂ] N'.Elements} (hm' : IsOrientedHom p m')
    (φ : NormalStarAlgHom M.alg M'.alg) (ψ : NormalStarAlgHom N.alg N'.alg)
    {e : NormalStarAlgHom M.alg (tensorAlg L R).alg} (he : Function.Bijective (elementMap e))
    (hl : ∀ z x, elementMap e z = leftFactor R.alg x → elementMap ψ (m z) = m' (elementMap φ z))
    (hr : ∀ z y, elementMap e z = rightFactor L.alg y → elementMap ψ (m z) = m' (elementMap φ z))
    (z : M.Elements) : elementMap ψ (m z) = m' (elementMap φ z) := by
  obtain ⟨f, hf, h⟩ := exists_isOrientedHom_comp ψ hm
  obtain ⟨g, hg, h'⟩ := exists_comp_isOrientedHom hm' φ
  exact (h z).trans ((LinearMap.congr_fun (hf.ext_of_tensor hg e he
    (fun z x hz => (h z).symm.trans ((hl z x hz).trans (h' z)))
    fun z y hz => (h z).symm.trans ((hr z y hz).trans (h' z))) z).trans (h' z).symm)

/-- A normal isomorphism has an inverse. -/
theorem exists_elementMap_inverse {e : NormalStarAlgHom M.alg N.alg}
    (he : Function.Bijective (elementMap e)) :
    ∃ σ : NormalStarAlgHom N.alg M.alg,
      (∀ x, elementMap σ (elementMap e x) = x) ∧ ∀ y, elementMap e (elementMap σ y) = y :=
  (e.exists_inverse he).imp fun _ hσ => ⟨fun x => congrArg (fun f => elementMap f x) hσ.1,
    fun y => congrArg (fun f => elementMap f y) hσ.2⟩

/-- Two normal isomorphisms onto one algebra differ by a normal isomorphism of their sources. -/
theorem exists_comparison {e : NormalStarAlgHom M.alg N.alg}
    (he : Function.Bijective (elementMap e))
    {e' : NormalStarAlgHom M'.alg N.alg} (he' : Function.Bijective (elementMap e')) :
    ∃ φ : NormalStarAlgHom M.alg M'.alg,
      Function.Bijective (elementMap φ) ∧ ∀ z, elementMap e' (elementMap φ z) = elementMap e z := by
  obtain ⟨σ, h₁, h₂⟩ := exists_elementMap_inverse he'
  refine ⟨σ.comp e, ⟨fun z z' h => he.1 (((h₂ _).symm.trans
    (congrArg (elementMap e') h)).trans (h₂ _)), fun w => ?_⟩, fun z => h₂ _⟩
  obtain ⟨z, hz⟩ := he.2 (elementMap e' w)
  exact ⟨z, (congrArg (elementMap σ) hz).trans (h₁ w)⟩

end ConformalNet
