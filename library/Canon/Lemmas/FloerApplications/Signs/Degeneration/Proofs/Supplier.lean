/-
The degeneration count of two cut systems from its realisations on Riemann surfaces.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.Descent
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Supplier

/-!
# The degeneration count of two cut systems

A natural number `V C a b J x` at every generator of two families on a Riemann surface gives a
number to every realisation of a pair of cut systems through a tuple.  When the realisations of
one pair have one number, every small product triangle has realisations whose numbers cancel for
some signs, and realisations of graphs with two zeros have the number zero, every realisation of a
transverse pair has the number zero.

## Main results

* `FarFloer.Signs.Degeneration.value_eq_zero_of_realisations`
-/

noncomputable section

open Set Function Canon FloerAnalysis FloerAnalysis.MinusParity
open scoped Manifold ContDiff

namespace FarFloer.Signs.Degeneration

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}
  {Good : ∀ C : Target, (Fin n → Circle → C.Surface) → (Fin n → Circle → C.Surface) →
    C.Path n → Prop} {o : ManifoldOrientation (𝓡 2) F}

/-- **The count of a transverse pair vanishes** at every realisation, from its independence of
the realisation, its cancellation along small product triangles and its value on graphs. -/
theorem value_eq_zero_of_realisations [T2Space F] [PreconnectedSpace F]
    (V : ∀ (C : Target) (a b : Fin n → Circle → C.Surface), C.Path n →
      FloerAnalysis.Degeneration.Gen a b → ℕ)
    (hwd : ∀ (α β : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F)
      (R R' : Realisation Good o α β Z),
      V R.target R.a R.b R.J R.x = V R'.target R'.a R'.b R'.J R'.x)
    (htri : ∀ (α β γ : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F),
      IsTransversePair α β Z → IsTransversePair β γ Z → IsTransversePair α γ Z →
      (∀ i j k, (α i).range ∩ (β j).range ∩ (γ k).range ⊆ range Z) → HasOneTurn o α β γ Z →
      ∃ (R : Realisation Good o α β Z) (R₁ : Realisation Good o β γ Z)
        (R₂ : Realisation Good o α γ Z) (e f : ℤ), IsUnit e ∧ IsUnit f ∧
        (V R₂.target R₂.a R₂.b R₂.J R₂.x : ℤ) = e * V R.target R.a R.b R.J R.x +
          f * V R₁.target R₁.a R₁.b R₁.J R₁.x)
    (hgraph : ∀ (β γ : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F),
      IsTransversePair β γ Z → IsGraphOver β γ Z →
      ∀ R : Realisation Good o β γ Z, V R.target R.a R.b R.J R.x = 0)
    {α β : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F} (hp : IsTransversePair α β Z)
    (R : Realisation Good o α β Z) : V R.target R.a R.b R.J R.x = 0 := by
  classical
  let c : (Fin n → SimpleClosedCurve (𝓡 2) F) → (Fin n → SimpleClosedCurve (𝓡 2) F) →
      (Fin n → F) → ℕ := fun α β Z =>
    if h : Nonempty (Realisation Good o α β Z) then
      V h.some.target h.some.a h.some.b h.some.J h.some.x
    else 0
  have hval : ∀ {α β : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F}
      (R : Realisation Good o α β Z), c α β Z = V R.target R.a R.b R.J R.x :=
    fun {α β Z} R => by
      simp only [c, dif_pos (show Nonempty (Realisation Good o α β Z) from ⟨R⟩)]
      exact hwd _ _ _ _ R
  -- an orientation preserving diffeomorphism carries the count
  have hmove : ∀ {α α' β β' : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F}
      (g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F), IsOrientationPreserving o o g →
      (∀ i, (α' i).range = g '' (α i).range) → (∀ i, (β' i).range = g '' (β i).range) →
      c α' β' (g ∘ Z) = c α β Z := by
    intro α α' β β' Z g hg hα hβ
    by_cases h : Nonempty (Realisation Good o α' β' (g ∘ Z))
    · obtain ⟨R⟩ := h
      rw [hval R, hval (R.pullback hg hα hβ)]
      rfl
    have h' : ¬ Nonempty (Realisation Good o α β Z) := by
      rintro ⟨R⟩
      have e : ⇑g.symm ∘ (⇑g ∘ Z) = Z := funext fun i => g.symm_apply_apply _
      exact h ⟨Realisation.pullback (g := g.symm) (Z := g ∘ Z) (e.symm ▸ R)
        hg.symm_diffeomorph (fun i => by rw [hα, ← image_comp]; simp)
        fun i => by rw [hβ, ← image_comp]; simp⟩
    simp only [c, dif_neg h, dif_neg h']
  rw [← hval R]
  refine count_eq_zero_of_laws (o := o) (fun α α' β β' Z hα hβ => ?_)
    (fun h α α' β β' Z hh _ hα hβ => ?_) (fun α β γ Z hab hbc hac hpts hturn => ?_)
    (fun β γ Z hp hg => ?_) hp
  · exact hmove (Z := Z) (Diffeomorph.refl (𝓡 2) F ∞) (isOrientationPreserving_id o)
      (fun i => by rw [hα, Diffeomorph.coe_refl, image_id])
      fun i => by rw [hβ, Diffeomorph.coe_refl, image_id]
  · obtain ⟨g, rfl, hg⟩ := exists_diffeomorph_of_isTwistGenerated o hh
    exact hmove g hg hα hβ
  · obtain ⟨R, R₁, R₂, e, f, he, hf, h⟩ := htri α β γ Z hab hbc hac hpts hturn
    exact ⟨e, f, he, hf, by rw [hval R, hval R₁, hval R₂]; exact h⟩
  · by_cases h : Nonempty (Realisation Good o β γ Z)
    · obtain ⟨R⟩ := h
      exact (hval R).trans (hgraph β γ Z hp hg R)
    · simp only [c, dif_neg h]

end FarFloer.Signs.Degeneration

end
