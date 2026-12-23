/-
The q-character of category O is an injective ring morphism.
-/
import Canon.GarsideBaxter.CategoryO.Statements
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.QChar.TrivialModule

/-!
# The q-character on the Grothendieck ring of category `O`

## Main results

* `GarsideBaxter.Borel.qCharacter_injective_ringHom_proved`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace Borel

/-- **The q-character is an injective ring morphism (Hernandez–Jimbo).** The ℓ-weight spaces of
an object of `O` are finite-dimensional and span it, and `χ_q` lands in `ℰ_ℓ`; `χ_q` and classes
are additive on short exact sequences; tensor products exist in `O`, and both `χ_q` and classes
send them to products; the trivial module has q-character `[1]` and its class is the unit; and
`[V] ↦ χ_q(V)` is an injective additive map from the Grothendieck ring to `ℰ_ℓ` that takes
products to products, both sets being closed under their products.

Route: the ℓ-weight spaces decompose the finite-dimensional weight spaces
(`QChar.iSup_lWeightSpace_eq_top`), which gives additivity (`QChar.qCharacter_add_of_exact`); the
ℓ-weights that occur are rational (`QChar.isRationalLWeight_of_lWeightSpace_ne_bot`).
Multiplicativity comes from the triangularity of `Δ(φ^+_{i,n})` for a height on weights
(`QChar.exists_triangular_phi`, by induction on the degree from the shapes of `Δ x^-_{i,1}` and
`Δ h_{i,1}`) and the joint spectrum on each weight space (`QChar.qCharacter_of_isTensorProduct`);
injectivity from local composition series (`QChar.exists_series_multiplicity`) and the
unitriangular q-characters of the simple modules (`QChar.eq_of_expansion_eq`); the product of
classes from `QChar.expansion_grothendieckMul`; tensor products from the coproduct of the Borel
algebra (`exists_coproduct`), which the finite-dimensional type 1 modules separate
(`typeOneSeparates`). -/
theorem qCharacter_injective_ringHom_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (_hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) :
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
            lCharacterMul (φ x : (I → PowerSeries ℂ) → ℤ) (φ y : (I → PowerSeries ℂ) → ℤ) := by
  have hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => phi_mem_borel hfin hsimple hq i m
  have hex := fun M N : ModuleCat.{0} (borel C q) =>
    exists_tensorProduct hfin hsimple hq ![M, N]
  have hadm := QChar.grothendieckGroup_le_admissible hfin hsimple hq
  have hℰ := QChar.grothendieckGroup_le_lCharacterGroup hfin hsimple hq
  refine ⟨fun V hV => ⟨QChar.finite_lWeightSpace hφ hV, QChar.iSup_lWeightSpace_eq_top hφ hV,
      QChar.qCharacter_mem hfin hsimple hq hV⟩,
    fun N M P _ hM _ f g hf hg he => ⟨QChar.qCharacter_add_of_exact hφ hM f g hf hg he,
      QChar.grothendieckClass_add_of_exact hfin hsimple hq hM f g hf hg he⟩,
    fun M N hM hN => ⟨?_, fun T hT =>
      ⟨QChar.qCharacter_of_isTensorProduct hfin hsimple hq hM hN hT,
        QChar.grothendieckClass_tensorProduct hfin hsimple hq hex hM hN hT⟩⟩,
    ?_, fun V hV => ?_, fun x hx y hy => Baxter.lCharacterMul_mem hfin hq hx hy,
    fun x hx y hy => QChar.grothendieckMul_mem_grothendieckGroup hfin hsimple hq hex hx hy,
    QChar.qCharacterHom hfin hsimple hq, QChar.qCharacterHom_injective hfin hsimple hq,
    fun V hV h => QChar.qCharacterHom_grothendieckClass hfin hsimple hq hV h, fun x y _ =>
      QChar.expansion_grothendieckMul hfin hsimple hq hex (hadm x.2) (hℰ x.2) (hadm y.2) (hℰ y.2)⟩
  · obtain ⟨T, hT⟩ := hex M N
    exact ⟨T, hT, QChar.isCategoryO_tensorProduct hfin hq hM hN hT⟩
  · obtain ⟨V, hV, hVs, -⟩ := QChar.exists_isCategoryO_isSimpleOfLWeight_one hfin hsimple hq
    exact ⟨V, hV, hVs⟩
  · exact ⟨QChar.qCharacter_of_isSimpleOfLWeight_one hfin hsimple hq hV,
      fun x hx => QChar.grothendieckMul_one hfin hsimple hq hex hV hx⟩

end Borel

end GarsideBaxter
