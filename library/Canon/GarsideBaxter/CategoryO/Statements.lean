/-
Theorems on category O of a Borel algebra.
-/
import Canon.GarsideBaxter.CharacterLimit
import Canon.GarsideBaxter.GrothendieckRing
import Canon.QuantumGroup.CartanSlTwo
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.GroupTheory.OrderOfElement

/-!
# Category `O`: simple objects, q-characters, prefundamental modules

Throughout, `C` is the Cartan datum of a simple Lie algebra with coprime symmetrisers and `q` is
not a root of unity.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace Borel

/-- **Simple objects of category `O` (Hernandez–Jimbo).** For every rational `Ψ` there is a
simple module of highest ℓ-weight `Ψ` in `O`; two simple modules of highest ℓ-weight `Ψ` are
isomorphic; every simple object of `O` is `L(Ψ)` for exactly one rational `Ψ`.

Catalogue: qt-thm-w-step-simples-of-category-o -/
theorem simples_of_categoryO {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) :
    (∀ Ψ : I → PowerSeries ℂ, IsRationalLWeight Ψ →
      ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ) ∧
    (∀ (Ψ : I → PowerSeries ℂ) (L L' : ModuleCat.{0} (borel C q)),
      IsSimpleOfLWeight C q L Ψ → IsSimpleOfLWeight C q L' Ψ →
        Nonempty (L ≃ₗ[borel C q] L')) ∧
    ∀ L : ModuleCat.{0} (borel C q), IsCategoryO C q L → IsSimpleModule (borel C q) L →
      ∃! Ψ : I → PowerSeries ℂ, IsRationalLWeight Ψ ∧ IsSimpleOfLWeight C q L Ψ :=
  sorry

/-- **The q-character is an injective ring morphism (Hernandez–Jimbo).** The ℓ-weight spaces of
an object of `O` are finite-dimensional and span it, and `χ_q` lands in `ℰ_ℓ`; `χ_q` and classes
are additive on short exact sequences; tensor products exist in `O`, and both `χ_q` and classes
send them to products; the trivial module has q-character `[1]` and its class is the unit; and
`[V] ↦ χ_q(V)` is an injective additive map from the Grothendieck ring to `ℰ_ℓ` that takes
products to products, both sets being closed under their products.

Catalogue: qt-thm-w-step-q-character-injective-ring-map -/
theorem qCharacter_injective_ringHom {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) :
    (∀ V : ModuleCat.{0} (borel C q), IsCategoryO C q V →
      (∀ Ψ, Module.Finite ℂ (lWeightSpace C q V Ψ)) ∧ (⨆ Ψ, lWeightSpace C q V Ψ) = ⊤ ∧
        qCharacter C q V ∈ lCharacterGroup C q) ∧
    (∀ (N M P : ModuleCat.{0} (borel C q)), IsCategoryO C q N → IsCategoryO C q M →
      IsCategoryO C q P → ∀ (f : N →ₗ[borel C q] M) (g : M →ₗ[borel C q] P),
        Function.Injective f → Function.Surjective g → Function.Exact f g →
          qCharacter C q M = qCharacter C q N + qCharacter C q P ∧
            grothendieckClass C q M = grothendieckClass C q N + grothendieckClass C q P) ∧
    (∀ M N : ModuleCat.{0} (borel C q), IsCategoryO C q M → IsCategoryO C q N →
      (∃ T, QuantumAffine.Borel.IsTensorProduct C q ![M, N] T ∧ IsCategoryO C q T) ∧
        ∀ T, QuantumAffine.Borel.IsTensorProduct C q ![M, N] T →
          qCharacter C q T = lCharacterMul (qCharacter C q M) (qCharacter C q N) ∧
            grothendieckClass C q T = grothendieckMul C q (grothendieckClass C q M)
                (grothendieckClass C q N)) ∧
    (∃ V : ModuleCat.{0} (borel C q), IsCategoryO C q V ∧ IsSimpleOfLWeight C q V 1) ∧
    (∀ V : ModuleCat.{0} (borel C q), IsSimpleOfLWeight C q V 1 →
      qCharacter C q V = lClass 1 ∧
        ∀ x ∈ grothendieckGroup C q, grothendieckMul C q (grothendieckClass C q V) x = x) ∧
    (∀ x ∈ lCharacterGroup C q, ∀ y ∈ lCharacterGroup C q,
      lCharacterMul x y ∈ lCharacterGroup C q) ∧
    (∀ x ∈ grothendieckGroup C q, ∀ y ∈ grothendieckGroup C q,
      grothendieckMul C q x y ∈ grothendieckGroup C q) ∧
    ∃ φ : grothendieckGroup C q →+ lCharacterGroup C q, Function.Injective φ ∧
      (∀ V : ModuleCat.{0} (borel C q), IsCategoryO C q V →
        ∀ h : grothendieckClass C q V ∈ grothendieckGroup C q,
          (φ ⟨_, h⟩ : (I → PowerSeries ℂ) → ℤ) = qCharacter C q V) ∧
      ∀ (x y : grothendieckGroup C q)
        (h : grothendieckMul C q x y ∈ grothendieckGroup C q),
          (φ ⟨_, h⟩ : (I → PowerSeries ℂ) → ℤ) =
            lCharacterMul (φ x : (I → PowerSeries ℂ) → ℤ) (φ y : (I → PowerSeries ℂ) → ℤ) :=
  sorry

/-- **q-characters of positive prefundamental modules (Hernandez–Jimbo, Frenkel–Hernandez).**
`L^+_{i,a}` exists in `O`; each of its ℓ-weights is `Ψ_{i,a}` times a constant one, so
`χ_q(L^+_{i,a}) = [Ψ_{i,a}] χ(L^+_{i,a})`; `χ(L^+_{i,a})` does not depend on `a`, is supported
on the weight lattice, and is the limit as `k → ∞` of the normalised characters
`[-kω_i] χ(W^{(i)}_{k,b})` of the Kirillov–Reshetikhin modules, which exist.

Catalogue: qt-thm-w-step-q-character-of-prefundamental-modules -/
theorem qCharacter_prefundamental {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (i : I) (a : ℂˣ) :
    (∃ L : ModuleCat.{0} (borel C q),
      IsCategoryO C q L ∧ IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1)) ∧
    (∀ (k : ℕ) (b : ℂˣ), ∃ W : TypeOneModule C q, IsKirillovReshetikhin C q W i k b) ∧
    ∀ L : ModuleCat.{0} (borel C q), IsCategoryO C q L →
      IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1) →
      (∀ Φ, lWeightSpace C q L Φ ≠ ⊥ →
        ∃ ω : I → ℂˣ, Φ = prefundamentalLWeight i a 1 * constantLWeight ω) ∧
      qCharacter C q L =
        lCharacterMul (lClass (prefundamentalLWeight i a 1)) (ofCharacter (character C q L)) ∧
      (∀ (b : ℂˣ) (L' : ModuleCat.{0} (borel C q)), IsCategoryO C q L' →
        IsSimpleOfLWeight C q L' (prefundamentalLWeight i b 1) →
          character C q L' = character C q L) ∧
      (∀ ω : I → ℂˣ, character C q L ω ≠ 0 → ∃ y : I → ℤ, ω = weightCharacter C q y) ∧
      ∀ (b : ℂˣ) (W : ℕ → TypeOneModule C q),
        (∀ k, IsKirillovReshetikhin C q (W k) i k b) →
        IsLimitOfNormalizedCharacters C q (fun k => restrict C q (W k))
          (fun k => weightCharacter C q (Pi.single i (k : ℤ))) (character C q L) :=
  sorry

/-- **Baxter's TQ relation for `sl₂`.** Let `V_a` be the two-dimensional simple module with
highest ℓ-weight `q (1 - a q⁻² z) / (1 - a z)`. It exists, as do `L^+_a` and the `[±ω]`, in `O`,
and `[V_a][L^+_a] = [ω][L^+_{aq⁻²}] + [-ω][L^+_{aq²}]` in the Grothendieck ring.

Catalogue: qt-thm-w-step-baxter-tq-relation-sl2 -/
theorem baxterTQ_slTwo (q : ℂˣ) (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    (∃ V : TypeOneModule CartanDatum.slTwo q,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo q) V ∧ Module.finrank ℂ V = 2 ∧
        IsHighestLWeight CartanDatum.slTwo q (restrict CartanDatum.slTwo q V)
          (constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
            prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1))) ∧
    (∀ b : ℂˣ, ∃ L : ModuleCat.{0} (borel CartanDatum.slTwo q),
      IsCategoryO CartanDatum.slTwo q L ∧
        IsSimpleOfLWeight CartanDatum.slTwo q L (prefundamentalLWeight 0 b 1)) ∧
    (∀ y : Fin 1 → ℤ, ∃ M : ModuleCat.{0} (borel CartanDatum.slTwo q),
      IsCategoryO CartanDatum.slTwo q M ∧ Module.finrank ℂ M = 1 ∧
        IsSimpleOfLWeight CartanDatum.slTwo q M
          (constantLWeight (weightCharacter CartanDatum.slTwo q y))) ∧
    ∀ V : TypeOneModule CartanDatum.slTwo q,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo q) V → Module.finrank ℂ V = 2 →
      IsHighestLWeight CartanDatum.slTwo q (restrict CartanDatum.slTwo q V)
        (constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
          prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1)) →
      IsCategoryO CartanDatum.slTwo q (restrict CartanDatum.slTwo q V) ∧
      ∀ L L₁ L₂ P N : ModuleCat.{0} (borel CartanDatum.slTwo q),
        IsSimpleOfLWeight CartanDatum.slTwo q L (prefundamentalLWeight 0 a 1) →
        IsSimpleOfLWeight CartanDatum.slTwo q L₁ (prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1) →
        IsSimpleOfLWeight CartanDatum.slTwo q L₂ (prefundamentalLWeight 0 (a * q ^ 2) 1) →
        IsSimpleOfLWeight CartanDatum.slTwo q P
          (constantLWeight (weightCharacter CartanDatum.slTwo q 1)) →
        IsSimpleOfLWeight CartanDatum.slTwo q N
          (constantLWeight (weightCharacter CartanDatum.slTwo q (-1))) →
        grothendieckMul CartanDatum.slTwo q
            (grothendieckClass CartanDatum.slTwo q (restrict CartanDatum.slTwo q V))
            (grothendieckClass CartanDatum.slTwo q L) =
          grothendieckMul CartanDatum.slTwo q (grothendieckClass CartanDatum.slTwo q P)
              (grothendieckClass CartanDatum.slTwo q L₁) +
            grothendieckMul CartanDatum.slTwo q (grothendieckClass CartanDatum.slTwo q N)
              (grothendieckClass CartanDatum.slTwo q L₂) :=
  sorry

end Borel

end GarsideBaxter
