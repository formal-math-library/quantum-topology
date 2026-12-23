import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily

/-!
# Translations of walls over points of links

Where the walls in a link and the walls into which they are put both move with a radial coordinate
at a corner, the walls over the point of the link move with it.

## Main results

* `CobordismSingularities.Structured.Excision.IsTranslated.mono`: translated below a smaller width.
* `CobordismSingularities.Structured.Excision.IsTranslated.of_isOver`: the walls over a point.
-/

open Set Canon Canon.Bordism

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} {X : ConfigShape n k}

/-- Translated walls are translated below a smaller width. -/
theorem IsTranslated.mono {i : Fin k} {i' : Fin (i : ℕ)} {c c' : ℝ} {β : StratumRep X i.succ}
    (h : IsTranslated i i' c β) (hle : c' ≤ c) : IsTranslated i i' c' β :=
  fun j hj e U pt V hm he a b ha hac ↦ h j hj e U pt V hm he a b ha (hac.trans_le hle)

variable {I : Fin k} {w : StratumRep X I.succ} {i : Fin (I : ℕ)} {e pt : ℕ → ℝ}
  {r : StratumRep (X.cutLength I) i.succ} {r₁ : StratumRep X (i.castLE I.isLt.le).succ}

/-- **The walls over a point of a link are translated** at the corners where both walls are. -/
theorem IsTranslated.of_isOver (hL : IsLinkFamily X) (hr : (e, r) ∈ X.link I w.frame i.succ)
    (h : IsOver w e r pt r₁) {i' : Fin (i : ℕ)} {c : ℝ} (hrt : IsTranslated i i' c r)
    (hwt : IsTranslated I (i'.castLE i.isLt.le) c w) :
    IsTranslated (i.castLE I.isLt.le) i' c r₁ := by
  intro j hj e'' U q V hm he a b ha hac
  rw [h.walls] at hm ⊢
  obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hpu, h₀, h₁, hq⟩ := hm
  have hp : p (radialCoord (I : ℕ) i') = 0 :=
    hL.corner I w.frame i e r hr i' j hj _ hpu he
  have hep : (e + p) (radialCoord (I : ℕ) i') = 0 := by
    rw [Pi.add_apply, hL.corner_zero I w.frame i e r hr i', hp, add_zero]
  have h₁' := hwt j hj (e + p) _ pt₁ V₁ h₁ hep a b ha hac
  refine ⟨Pi.single (radialCoord (I : ℕ) i') a + p, Pi.single (radialCoord (I : ℕ) i') b + u, pt₀,
    V₀, Pi.single (radialCoord k i') a + pt₁, Pi.single (radialCoord k i') b + V₁,
    ?_, ?_, ?_, ?_⟩
  · exact hrt j hj e'' U p u hpu he a b ha hac
  · dsimp only
    rw [Prod.snd_add, zero_add]
    exact h₀
  · dsimp only
    rw [Prod.snd_add, zero_add, add_left_comm e,
      show ((Pi.single (radialCoord (I : ℕ) i') b + u, 0) : Ambient n) =
        (Pi.single (radialCoord (I : ℕ) i') b, 0) + (u, 0) from Prod.ext rfl (add_zero _).symm,
      add_assoc]
    exact h₁'
  · obtain ⟨hq₁, hq₂⟩ := Prod.ext_iff.1 hq
    dsimp only at hq₁ hq₂ ⊢
    rw [hq₁, hq₂]
    exact Prod.ext (add_sub_assoc _ _ _).symm (add_sub_assoc _ _ _).symm

end CobordismSingularities.Structured.Excision
