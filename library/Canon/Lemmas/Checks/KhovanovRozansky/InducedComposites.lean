import Canon.Lemmas.KhovanovRozansky.DiscComposition
import Canon.Lemmas.KhovanovRozansky.InducedMap

/-!
# Link homology is a functor on marked complexes

Morphisms of the complexes of marked link diagrams, of any three shifts, compose, the shifts adding
up, and the map of homology that a composite induces is the composite of the two induced maps.

## Main results

* `Checks.KhovanovRozansky.isChainMap_comp`: composites of morphisms of complexes.
* `Checks.KhovanovRozansky.induces_comp`: composites of induced maps.
* `Checks.KhovanovRozansky.induces_id`: the identity induces the identity.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky
open scoped DirectSum

namespace Checks.KhovanovRozansky

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m : LinkMarking X}
  {m' : LinkMarking Y} {m'' : LinkMarking Z} {p p' : ZMod 2} {h h' q q' : ℤ}
  {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}

/-- A signed multiple of a chain has the degrees of the chain. -/
theorem hasTridegree_zsmul {ε : ZMod 2} {i j : ℤ} {v : m.Chain n} (c : ℤ)
    (hv : m.HasTridegree n ε i j v) : m.HasTridegree n ε i j (c • v) :=
  fun γ a ha => hv γ a (MvPolynomial.support_smul (by rwa [Finsupp.smul_apply] at ha))

/-- A sum of chains of one parity and degree has it. -/
theorem hasTridegree_add {ε : ZMod 2} {i j : ℤ} {v w : m.Chain n}
    (hv : m.HasTridegree n ε i j v) (hw : m.HasTridegree n ε i j w) :
    m.HasTridegree n ε i j (v + w) := by
  have := DiscMatching.hasTridegree_sub_smul hv hw (-1)
  rwa [neg_one_smul, sub_neg_eq_add] at this

/-- Morphisms of the complexes of marked diagrams compose, all three shifts adding up. -/
theorem isChainMap_comp (hf : m.IsChainMap n m' p h q f) (hg : m'.IsChainMap n m'' p' h' q' g) :
    m.IsChainMap n m'' (p + p') (h + h') (q + q') (g ∘ₗ f) := by
  obtain ⟨K, f₁, f₂, f₃, f₄⟩ := hf
  obtain ⟨J, g₁, g₂, g₃, g₄⟩ := hg
  refine ⟨J ∘ₗ f + ((h'.negOnePow : ℤ) * paritySign p') • (g ∘ₗ K), fun ε i j v hv => ?_,
    fun ε i j v hv => ?_, fun v => ?_, fun v => ?_⟩
  · rw [← add_assoc, ← add_assoc, ← add_assoc]
    exact g₁ _ _ _ _ (f₁ ε i j v hv)
  · refine hasTridegree_add ?_ (hasTridegree_zsmul _ ?_)
    · rw [show ε + (p + p' + 1) = ε + p + (p' + 1) by ring,
        show i + (h + h' + 1) = i + h + (h' + 1) by ring,
        show j + (q + q' - (n + 1)) = j + q + (q' - (n + 1)) by ring]
      exact g₂ _ _ _ _ (f₁ ε i j v hv)
    · rw [show ε + (p + p' + 1) = ε + (p + 1) + p' by ring,
        show i + (h + h' + 1) = i + (h + 1) + h' by ring,
        show j + (q + q' - (n + 1)) = j + (q - (n + 1)) + q' by ring]
      exact g₁ _ _ _ _ (f₂ ε i j v hv)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, g₃, f₃, map_zsmul, smul_smul,
      DiscMatching.paritySign_add, mul_comm]
  · have e₁ := g₄ (f v)
    have e₂ := congrArg g (f₄ v)
    have e₃ := g₃ (K v)
    rw [map_sub, map_add, map_zsmul, map_zsmul] at e₂
    rw [f₃, map_zsmul] at e₁
    rw [sub_eq_iff_eq_add] at e₁ e₂
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul,
      e₁, e₂, e₃, Int.negOnePow_add, Units.val_mul, DiscMatching.paritySign_add]
    rcases DiscMatching.paritySign_eq_one_or p' with ht | ht <;> rw [ht] <;> module

/-- **Link homology is functorial**: the composite of two morphisms of marked complexes induces the
composite of the maps that they induce, whatever the three diagrams have in common. -/
theorem induces_comp {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar}
    {P' : m'.Position ≃. m''.Position} {M' : m'.MarkVar ≃. m''.MarkVar}
    {P'' : m.Position ≃. m''.Position} {M'' : m.MarkVar ≃. m''.MarkVar}
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    {ψ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Z.1 Z.2 a.1 a.2)}
    (hφ : DiscMatching.Induces (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q f φ)
    (hψ : DiscMatching.Induces (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' h' q' g ψ) :
    DiscMatching.Induces (X := X) (Y := Z) ⟨m, m'', P'', M''⟩ n (p + p') (h + h') (q + q')
      (g ∘ₗ f) (ψ ∘ₗ φ) := by
  refine ⟨isChainMap_comp hφ.1 hψ.1, fun ε i j v z hv => ?_⟩
  obtain ⟨z', e, r⟩ := hφ.2 ε i j v z hv
  obtain ⟨c₁, c₂, c₃⟩ := DiscMatching.isCycle_map_shift hφ.1 ⟨hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨z'', e', r'⟩ := hψ.2 _ _ _ (f v) z' ⟨c₁, c₂, c₃, r⟩
  rw [← add_assoc i, ← add_assoc j, ← add_assoc ε]
  exact ⟨z'', by rw [LinearMap.comp_apply, e, e'], r'⟩

/-- The identity of a marked complex induces the identity of link homology. -/
theorem induces_id {P : m.Position ≃. m.Position} {M : m.MarkVar ≃. m.MarkVar} :
    DiscMatching.Induces (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 LinearMap.id LinearMap.id := by
  refine DiscMatching.induces_zero_iff.2 ⟨LinkMarking.isChainMap_zero_iff.2
    ⟨fun ε i j v hv => by simpa using hv, fun v => by simp [paritySign], 0,
      fun ε i j v hv γ a ha => by simp at ha, fun v => by simp⟩, fun ε i j v z hv => ?_⟩
  rw [add_zero, add_zero]
  exact ⟨z, rfl, hv.2.2.2⟩

end Checks.KhovanovRozansky
