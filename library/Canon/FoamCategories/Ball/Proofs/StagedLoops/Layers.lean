/-
Three layered arcs that meet pairwise once, and diagrams changed inside a disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.MoveArcs
import Canon.Lemmas.Diagram.OfLink

/-!
# Layers of arcs

Three arcs without double points that meet pairwise once, one over the two others and a second
over the third, have three crossings.  The diagrams of two links that agree outside a disc have the
same overcrossings there.

## Main results

* `FloerLinks.Sweep.arcCrossings_of_layers`: the three crossings.
* `FloerLinks.Sweep.isOver_congr_of_fixed`: the overcrossings outside.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open Diagram (SameParam PlaneDiagram vertProj)

namespace FloerLinks.Sweep

variable {n : ℕ}

/-- **Three layers have three crossings.** -/
theorem arcCrossings_of_layers {D : PlaneDiagram n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
    {T M B : Fin 3} (hTM : T ≠ M) (hTB : T ≠ B) (hMB : M ≠ B) {X Y Z : ℝ × ℝ}
    (hinj : ∀ q, InjOn (D (I q)) (Icc (lo q) (hi q)))
    (hX : ∀ s ∈ Icc (lo T) (hi T), ∀ t ∈ Icc (lo M) (hi M),
      D (I T) s = D (I M) t ↔ s = X.1 ∧ t = X.2)
    (hY : ∀ s ∈ Icc (lo T) (hi T), ∀ t ∈ Icc (lo B) (hi B),
      D (I T) s = D (I B) t ↔ s = Y.1 ∧ t = Y.2)
    (hZ : ∀ s ∈ Icc (lo M) (hi M), ∀ t ∈ Icc (lo B) (hi B),
      D (I M) s = D (I B) t ↔ s = Z.1 ∧ t = Z.2)
    (mX : X.1 ∈ Icc (lo T) (hi T) ∧ X.2 ∈ Icc (lo M) (hi M))
    (mY : Y.1 ∈ Icc (lo T) (hi T) ∧ Y.2 ∈ Icc (lo B) (hi B))
    (mZ : Z.1 ∈ Icc (lo M) (hi M) ∧ Z.2 ∈ Icc (lo B) (hi B))
    (nX : ¬ SameParam (I T) (I M) X.1 X.2) (nY : ¬ SameParam (I T) (I B) Y.1 Y.2)
    (nZ : ¬ SameParam (I M) (I B) Z.1 Z.2)
    (oX : D.IsOver (I T) X.1) (oY : D.IsOver (I T) Y.1) (oZ : D.IsOver (I M) Z.1) :
    MoveStep.arcCrossings D I lo hi = {((T, X.1), M, X.2), ((T, Y.1), B, Y.2),
      ((M, Z.1), B, Z.2)} := by
  have eX := (hX _ mX.1 _ mX.2).2 ⟨rfl, rfl⟩
  have eY := (hY _ mY.1 _ mY.2).2 ⟨rfl, rfl⟩
  have eZ := (hZ _ mZ.1 _ mZ.2).2 ⟨rfl, rfl⟩
  ext ⟨⟨q, s⟩, q', t⟩
  constructor
  · rintro ⟨hs, ht, he, hne, ho⟩
    dsimp only at hs ht he hne ho
    have hall : ∀ p : Fin 3, p = T ∨ p = M ∨ p = B := fun p => by omega
    have same : q ≠ q' := by
      rintro rfl
      exact hne (by rw [hinj q hs ht he]; exact ⟨rfl, 0, by simp⟩)
    rcases hall q with hq | hq | hq <;> rcases hall q' with hq' | hq' | hq' <;>
      rw [hq] at hs he hne ho same ⊢ <;> rw [hq'] at ht he hne same ⊢
    · exact absurd rfl same
    · obtain ⟨rfl, rfl⟩ := (hX s hs t ht).1 he
      simp
    · obtain ⟨rfl, rfl⟩ := (hY s hs t ht).1 he
      simp
    · obtain ⟨rfl, rfl⟩ := (hX t ht s hs).1 he.symm
      exact absurd ho ((D.isOver_xor eX nX).1 oX)
    · exact absurd rfl same
    · obtain ⟨rfl, rfl⟩ := (hZ s hs t ht).1 he
      simp
    · obtain ⟨rfl, rfl⟩ := (hY t ht s hs).1 he.symm
      exact absurd ho ((D.isOver_xor eY nY).1 oY)
    · obtain ⟨rfl, rfl⟩ := (hZ t ht s hs).1 he.symm
      exact absurd ho ((D.isOver_xor eZ nZ).1 oZ)
    · exact absurd rfl same
  · rintro (h | h | h) <;> simp only [mem_singleton_iff, Prod.mk.injEq] at h <;>
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    exacts [⟨mX.1, mX.2, eX, nX, oX⟩, ⟨mY.1, mY.2, eY, nY, oY⟩, ⟨mZ.1, mZ.2, eZ, nZ, oZ⟩]

/-- **Where two links agree so do their overcrossings**, if a double point of the one outside a
disc keeps its branches. -/
theorem isOver_congr_of_fixed
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D D' : PlaneDiagram n}
    (hD : D.IsProjectionOf K) (hD' : D'.IsProjectionOf K')
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hfix : ∀ l τ, vertProj (K l τ) ∉ S ∨ vertProj (K' l τ) ∉ S → K' l τ = K l τ)
    {l : Fin n} {τ : ℝ} (hl : vertProj (K l τ) ∉ S) : D'.IsOver l τ ↔ D.IsOver l τ := by
  have key : ∀ {A A' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {E E' : PlaneDiagram n},
      E.IsProjectionOf A → E'.IsProjectionOf A' →
      (∀ l τ, vertProj (A l τ) ∉ S → A' l τ = A l τ) →
      vertProj (A l τ) ∉ S → E.IsOver l τ → E'.IsOver l τ := fun {A A' E E'} hE hE' hf hA ho => by
    obtain ⟨m, t, he, hne⟩ := E.isOver_crossing ho
    have hm : vertProj (A m t) ∉ S := by rwa [← hE.1, ← he, hE.1]
    refine (hE'.2 l m τ t ?_ hne).2 ?_
    · rw [hE'.1, hE'.1, hf l τ hA, hf m t hm, ← hE.1, he, hE.1]
    · rw [hf l τ hA, hf m t hm]
      exact (hE.2 l m τ t he hne).1 ho
  refine ⟨key hD' hD (fun l τ h => (hfix l τ (.inr h)).symm) ?_,
    key hD hD' (fun l τ h => hfix l τ (.inl h)) hl⟩
  rwa [hfix l τ (.inl hl)]

end FloerLinks.Sweep

end
