import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveExtend
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreStrata
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveSmooth
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveFaces
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveSmoothing

/-!
# Filling smoothings

Graphs of smooth moves given compatibly on some faces of an extended simplex come from a
smoothing over all of it, along the frames composed with a retraction onto these faces, or onto
the simplex and its hyperplanes when the faces are all given.  A single frame has a smoothing.

## Main results

* `exists_isSmoothing_fill`: the smoothing.
* `exists_isSmoothing_zero`: a smoothing of a single frame.
-/

open Set HigherBord HigherBord.ExtSimplex Bundle
open scoped ContDiff

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} {X : StructuredSingularityDatum n (k + 1)}

/-- No parameter, no condition: a move over nothing. -/
theorem isMove_empty (u : ExtSimplex l → X.topBundle.Base) :
    IsMove X u ∅ k fun _ _ _ ↦ 0 where
  le := le_rfl
  smooth _ _ h := h.elim
  injOn _ _ h := h.elim
  support _ _ h := h.elim
  bounded := ⟨0, fun _ _ h ↦ h.elim⟩
  flip _ _ h := h.elim
  sign _ _ h := h.elim
  bands := ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ one_pos, fun _ h ↦ h.elim⟩

/-- A single point has no hyperplanes and is the simplex. -/
theorem hyperplanes_zero :
    hyperplanes 0 = (∅ : Set (ExtSimplex 0)) ∧
      simplexAndHyperplanes 0 = (univ : Set (ExtSimplex 0)) := by
  have h1 : ∀ (s : ExtSimplex 0) (j : Fin 1), s.1 j = 1 := fun s j ↦ by
    have h := s.2
    rw [Fin.sum_univ_one] at h
    rwa [Subsingleton.elim j 0]
  refine ⟨eq_empty_iff_forall_notMem.2 fun s ↦ ?_,
    eq_univ_iff_forall.2 fun s ↦ Or.inl fun j ↦ (h1 s j).symm ▸ zero_le_one⟩
  rintro ⟨j, hj⟩
  rw [h1 s j] at hj
  exact one_ne_zero hj

/-- **A single frame has a smoothing.** -/
theorem exists_isSmoothing_zero (β : C(ExtSimplex 0, X.TopFrame)) :
    ∃ S, X.IsSmoothing β S := by
  set u : ExtSimplex 0 → X.topBundle.Base := fun s ↦ (β s).proj
  have hu : Continuous u := OrthonormalFrameB.continuous_proj.comp β.continuous
  obtain ⟨hH, hS⟩ := hyperplanes_zero
  obtain ⟨N, σ, hσ, -⟩ := (hH.symm ▸ isMove_empty u).exists_extend hu (hasBandedDoubles hu)
  rw [hS] at hσ
  obtain ⟨σ', hσ', -⟩ := hσ.exists_isSmoothMove (hasBandedDoubles hu) ∅ fun a ha ↦
    absurd ha (Finset.notMem_empty a)
  exact ⟨_, hσ'.isSmoothing⟩

/-- **Smoothings on faces are filled.**  Compatible graphs of smooth moves on some faces are the
restrictions of a smoothing along the frames composed with a retraction. -/
theorem exists_isSmoothing_fill (β : C(ExtSimplex (l + 1), X.TopFrame))
    (F : Finset (Fin (l + 2))) (r : C(ExtSimplex (l + 1), ExtSimplex (l + 1)))
    (hr : ∀ a ∈ F, ∀ s : ExtSimplex (l + 1), s.1 a = 0 → r s = s)
    (hrF : (∀ s, ∃ a ∈ F, (r s).1 a = 0) ∨
      (F = Finset.univ ∧ ∀ s, r s ∈ simplexAndHyperplanes (l + 1)))
    (S : Fin (l + 2) → SmoothingGraph k l)
    (hS : ∀ a ∈ F, ∃ N σ, IsSmoothMove X (fun t ↦ (β (ExtSimplex.map a.succAbove t)).proj) N σ ∧
      S a = moveGraph X (fun t ↦ (β (ExtSimplex.map a.succAbove t)).proj) N σ)
    (hcompat : ∀ a ∈ F, ∀ b ∈ F, ∀ m (f g : Fin (m + 1) → Fin (l + 1)),
      a.succAbove ∘ f = b.succAbove ∘ g → (S a).spatial f = (S b).spatial g) :
    ∃ S', X.IsSmoothing (β.comp r) S' ∧ ∀ a ∈ F, S'.spatial a.succAbove = S a := by
  classical
  set u : ExtSimplex (l + 1) → X.topBundle.Base := fun s ↦ (β s).proj
  have hu : Continuous u := OrthonormalFrameB.continuous_proj.comp β.continuous
  choose! Na σa hσa hSa using hS
  obtain ⟨N, σ, hσ, hNa, hval, -⟩ := exists_isMove_faces hu (hasBandedDoubles hu) F Na σa hσa
      fun a ha b hb m f g hfg ↦ by
    have h := hcompat a ha b hb m f g hfg
    rw [hSa a ha, hSa b hb] at h
    exact h
  -- over all parameters, after the retraction
  obtain ⟨N₁, σ₁, hσ₁, hN₁, heq₁⟩ : ∃ N₁ σ₁, IsMove X (u ∘ r) univ N₁ σ₁ ∧ N ≤ N₁ ∧
      ∀ a ∈ F, ∀ s : ExtSimplex (l + 1), s.1 a = 0 → ∀ j, ∀ e ∈ doublePoints X j (u s),
        σ₁ j s e = σ j s e := by
    rcases hrF with hrF | ⟨rfl, hrF⟩
    · refine ⟨N, fun j s ↦ σ j (r s), ?_, le_rfl, fun a ha s hs j e _ ↦ ?_⟩
      · have h' := hσ.comp r
        rwa [show r ⁻¹' {s | ∃ a ∈ F, s.1 a = 0} = univ from eq_univ_of_forall hrF] at h'
      · show σ j (r s) e = σ j s e
        rw [hr a ha s hs]
    · have hH : {s : ExtSimplex (l + 1) | ∃ a ∈ Finset.univ, s.1 a = 0} = hyperplanes (l + 1) := by
        simp [hyperplanes]
      rw [hH] at hσ
      obtain ⟨N₂, σ₂, hσ₂, hext⟩ := hσ.exists_extend hu (hasBandedDoubles hu)
      refine ⟨max N N₂, fun j s ↦ σ₂ j (r s), ?_, le_max_left _ _, fun a ha s hs j e he ↦ ?_⟩
      · have h' := (hσ₂.mono_dim (le_max_right N N₂)).comp r
        rwa [show r ⁻¹' simplexAndHyperplanes (l + 1) = univ from eq_univ_of_forall hrF] at h'
      · show σ₂ j (r s) e = σ j s e
        rw [hr a ha s hs]
        exact hext j s ⟨a, hs⟩ e he
  have hur : Continuous (u ∘ r) := hu.comp r.continuous
  have hface : ∀ a ∈ F, ∀ s : ExtSimplex (l + 1), s.1 a = 0 → (u ∘ r) s = u s :=
    fun a ha s hs ↦ congrArg u (hr a ha s hs)
  obtain ⟨σ', hσ', heq'⟩ := hσ₁.exists_isSmoothMove (hasBandedDoubles hur) F
    fun a ha γ hγ hγ0 ↦ (hσa a ha).isImageSmoothAlong ((hNa a ha).trans hN₁)
      (fun t ↦ hface a ha _ (ExtSimplex.map_succAbove_val_self a t))
      (fun j t e he ↦ (heq₁ a ha _ (ExtSimplex.map_succAbove_val_self a t) j e he).trans
        (hval a ha j t he)) hγ hγ0
  refine ⟨moveGraph X (u ∘ r) N₁ σ', IsSmoothMove.isSmoothing (β := β.comp r) hσ', fun a ha ↦ ?_⟩
  have hmem := fun t : ExtSimplex l ↦ ExtSimplex.map_succAbove_val_self a t
  rw [← moveGraph_spatial, hSa a ha,
    show (u ∘ r) ∘ ExtSimplex.map a.succAbove = u ∘ ExtSimplex.map a.succAbove from
      funext fun t ↦ hface a ha _ (hmem t)]
  refine (hσa a ha).toIsMove.moveGraph_eq ((hNa a ha).trans hN₁) fun j t e he ↦ ?_
  rw [heq' a ha _ (hmem t) j e ((hface a ha _ (hmem t)).symm ▸ he),
    heq₁ a ha _ (hmem t) j e he]
  exact hval a ha j t he

end CobordismSingularities.StrataSmoothing
