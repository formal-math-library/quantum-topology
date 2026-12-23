/-
Regrouping gluings of four extended bordisms.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.ExtendedGluingAssociative
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Bordism.Glue

/-!
# Regrouping gluings of four extended bordisms

Four extended bordisms `W`, `D`, `C`, `N` in a row can be glued in the middle first or in pairs:
a gluing of `W`, a gluing of `D` and `C`, and `N` is diffeomorphic to a gluing of one of `W` and
`D` with one of `C` and `N`, with the weight kept and each piece going to itself.

## Main results

* `BordismB.ExtendedBordismB.IsGluing.exists_regroup`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace BordismB.ExtendedBordismB

/-- Every two composable extended bordisms have a gluing. -/
theorem exists_extendedGluing {R S T : ExtendedSurface} (W : ExtendedBordismB R S)
    (M : ExtendedBordismB S T) :
    ∃ (X : ExtendedBordismB R T) (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing M X j₁ j₂ := by
  obtain ⟨Y, j₁, j₂, hg⟩ := BordismB.exists_isGluing W.toBordismB M.toBordismB
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  exact ⟨⟨Y, W.weight + M.weight - β.maslovIndexB (W.toBordismB.pushLagrangian R.lagrangian)
    S.lagrangian (M.toBordismB.pullLagrangian T.lagrangian)⟩, j₁, j₂, hg, β, hβ, rfl⟩

variable {R S T U V : ExtendedSurface} {W : ExtendedBordismB R S} {D : ExtendedBordismB S T}
  {C : ExtendedBordismB T U} {N : ExtendedBordismB U V} {Z : ExtendedBordismB S U}
  {WZ : ExtendedBordismB R U} {X : ExtendedBordismB R V} {WD : ExtendedBordismB R T}
  {CN : ExtendedBordismB T V} {X' : ExtendedBordismB R V}
  {i₁ : D.toBordismB.carrier → Z.toBordismB.carrier}
  {i₂ : C.toBordismB.carrier → Z.toBordismB.carrier}
  {j₁ : W.toBordismB.carrier → WZ.toBordismB.carrier}
  {j₂ : Z.toBordismB.carrier → WZ.toBordismB.carrier}
  {k₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
  {k₂ : N.toBordismB.carrier → X.toBordismB.carrier}
  {e₁ : W.toBordismB.carrier → WD.toBordismB.carrier}
  {e₂ : D.toBordismB.carrier → WD.toBordismB.carrier}
  {l₁ : C.toBordismB.carrier → CN.toBordismB.carrier}
  {l₂ : N.toBordismB.carrier → CN.toBordismB.carrier}
  {a₁ : WD.toBordismB.carrier → X'.toBordismB.carrier}
  {a₂ : CN.toBordismB.carrier → X'.toBordismB.carrier}

/-- **Regrouping.**  `(W ∪ (D ∪ C)) ∪ N` is diffeomorphic to `(W ∪ D) ∪ (C ∪ N)`, piece by piece,
orientation and weight kept. -/
theorem IsGluing.exists_regroup (hDC : D.IsGluing C Z i₁ i₂) (hWZ : W.IsGluing Z WZ j₁ j₂)
    (hX : WZ.IsGluing N X k₁ k₂) (hWD : W.IsGluing D WD e₁ e₂) (hCN : C.IsGluing N CN l₁ l₂)
    (hX' : WD.IsGluing CN X' a₁ a₂) :
    X'.weight = X.weight ∧
      ∃ ψ : X'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier,
        X'.toBordismB.orientation.Preserves X.toBordismB.orientation ψ ∧
        (∀ w, ψ (a₁ (e₁ w)) = k₁ (j₁ w)) ∧ (∀ d, ψ (a₁ (e₂ d)) = k₁ (j₂ (i₁ d))) ∧
        (∀ c, ψ (a₂ (l₁ c)) = k₁ (j₂ (i₂ c))) ∧ ∀ x, ψ (a₂ (l₂ x)) = k₂ x := by
  obtain ⟨ZN, n₁, n₂, hZN⟩ := exists_extendedGluing Z N
  have hDY := hDC.assoc hCN hZN
  have h := hWZ.assoc hZN hX
  have h' := hWD.assoc hDY hX'
  obtain ⟨hg, β, hβ, hw⟩ := h
  obtain ⟨hg', β', hβ', hw'⟩ := h'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg'.exists_comparison hg
  refine ⟨by rw [hw, hw', hβ.eq (k := 1) hβ'],
    (hg'.isLocalDiffeomorph_comparison hg hψ₁ hψ₂).diffeomorphOfBijective
      (hg'.bijective_comparison hg hψ₁ hψ₂), hg'.preserves_comparison hg hψ₁ hψ₂, hψ₁,
    fun d => ?_, fun c => ?_, fun x => ?_⟩
  · have h₁ := hψ₂ (n₁ (i₁ d))
    rw [BordismB.IsGluing.desc_left] at h₁
    refine Eq.trans ?_ h₁
    exact congrArg ψ (hDY.1.desc_left (a₁ ∘ e₂) a₂ d).symm
  · have h₂ := hψ₂ (n₁ (i₂ c))
    rw [BordismB.IsGluing.desc_left] at h₂
    refine Eq.trans ?_ h₂
    refine congrArg ψ ?_
    have e : hCN.1.desc (n₁ ∘ i₂) n₂ (l₁ c) = n₁ (i₂ c) := hCN.1.desc_left _ _ c
    rw [← e]
    exact (hDY.1.desc_right (BordismB.IsGluing.assoc_compat hWD.1 hX'.1) _).symm
  · have h₃ := hψ₂ (n₂ x)
    rw [hZN.1.desc_right (BordismB.IsGluing.assoc_compat hWZ.1 hX.1)] at h₃
    refine Eq.trans ?_ h₃
    refine congrArg ψ ?_
    have e : hCN.1.desc (n₁ ∘ i₂) n₂ (l₂ x) = n₂ x :=
      hCN.1.desc_right (BordismB.IsGluing.assoc_compat hDC.1 hZN.1) _
    rw [← e]
    exact (hDY.1.desc_right (BordismB.IsGluing.assoc_compat hWD.1 hX'.1) _).symm

end BordismB.ExtendedBordismB

end
