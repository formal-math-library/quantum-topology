/-
Functions of classes which change by the labels inside pieces.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.LetterFlips

/-!
# Pieces where labels are differences

A function of classes of standard markings *fits* the labels in a piece of a marking, if it changes by
the labels along walks inside this piece.  A function which changes by the labels along half twists,
twists and rotations fits them in the nodes of two neighbouring holes and inside the circles around
three neighbouring holes.

## Main definitions

* `AdditionalLemmas.Lego.Fits`

## Main results

* `AdditionalLemmas.Lego.IsPotential.fits_pair`, `AdditionalLemmas.Lego.IsPotential.fits_block`
-/

open scoped Manifold ContDiff Topology
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  BordismPresentation.FlagWalks Surface
open FreeGroup (of)

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k s g n i : ℕ} {Ψ : ℂ → S} {t t' : Bracketing Unit} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {f : StandardMarkingClass X → Γ}
  {V W : Set S} {N N' : StandardMarking X}

/-- The function `f` of classes changes by the labels inside the piece `W` of the marking `N`. -/
def Fits (θ : StandardMarkingClass X → StandardMarkingClass X → Γ) (f : StandardMarkingClass X → Γ)
    (W : Set S) (N : StandardMarking X) : Prop :=
  ∀ N' : StandardMarking X, Marking.AgreeOutside W N.1 N'.1 →
    Joins θ W N N' ((f (cls N))⁻¹ * f (cls N'))

/-- This depends on the marking outside the piece only. -/
theorem Fits.congr (h : Fits θ f W N) (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S g n 0)
    (hW : Marking.IsMovePiece W) (hN : Marking.AgreeOutside W N.1 N'.1) : Fits θ f W N' :=
  fun P hP => by
    simpa [mul_assoc] using ((h N' hN).symm hm hθ hS hW hN.1).trans (h P (agreeOutside_trans hN hP))

/-- Smaller pieces. -/
theorem Fits.mono (h : Fits θ f W N) (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S g n 0)
    (hV : Marking.IsMovePiece V) (hW : Marking.IsMovePiece W) (hVW : V ⊆ W) (hN : N.1.IsAdapted W) :
    Fits θ f V N := fun P hP => by
  obtain ⟨γ, hγ⟩ := Joins.exists_of_agreeOutside θ hS hV hP
  have hP' := agreeOutside_mono hN hVW hP
  rwa [(h P hP').unique hm hθ hS hW hP' (hγ.mono hVW)]

variable {hΨ : IsParam X k Ψ} {hk : 2 ≤ k}

/-- Isotopic homeomorphisms of the model stay so after a further one. -/
theorem modelIsotopic_mul_right {a b c : ℂ ≃ₜ ℂ} (h : ModelIsotopic k a b) (hc : IsModelHomeo k c) :
    ModelIsotopic k (a * c) (b * c) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => c.symm (F (p.1, c p.2)), by fun_prop⟩,
    fun z => ?_, fun z => ?_, fun u => ?_⟩
  · show c.symm (F (0, c z)) = _
    rw [h0]
    rfl
  · show c.symm (F (1, c z)) = _
    rw [h1]
    exact c.symm_apply_apply z
  · obtain ⟨m, hm, hmF⟩ := hF u
    refine ⟨c⁻¹ * m * c, fun z hz => ?_, fun z => congrArg c.symm (hmF (c z))⟩
    have := hm (c z) fun h => hz ((hc.mem_modelRegion_iff z).1 h)
    exact (congrArg c.symm this).trans (c.symm_apply_apply z)

omit [FiniteDimensional ℝ E] in
/-- **Other parametrisations.** -/
theorem IsPotential.comp (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht)))
    {a : ℂ ≃ₜ ℂ} (ha : IsModelHomeo k a) :
    IsPotential (hΨ.comp_modelHomeo ha) hk θ
      fun v _ ht => f (cls (wordStd (hΨ.comp_modelHomeo ha) hk v ht)) := by
  obtain ⟨w, hw⟩ := exists_modelIsotopic_wordHomeo hk ha
  have e (v) {t} (ht : size t = k) :
      cls (wordStd (hΨ.comp_modelHomeo ha) hk v ht) = cls (wordStd hΨ hk (w * v) ht) := by
    refine Subtype.ext (toClass_eq_of_modelIsotopic hΨ (isModelHomeo_wordHomeo hk (w * v)) (g := a *
      wordHomeo k v) ?_ ht (isTreeMarking_treeStd _ hk ht) (isTreeMarking_treeStd _ hk ht))
    rw [map_mul]
    exact modelIsotopic_mul_right hw (isModelHomeo_wordHomeo hk v)
  refine ⟨fun v t t' ht ht' h => ?_, fun v t ht i hi hit b => ?_⟩
  · simp only [e]
    exact hF.rotation _ ht ht' h
  · simp only [e, ← mul_assoc]
    exact hF.letter _ ht hi hit b

/-- **Two neighbouring holes.** -/
theorem IsPotential.fits_pair
    (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht))) (hm : SimpleMoves)
    (hθ : IsFlat θ) (hS : IsOfType S g n 0) (ht : size t = k) (hi : (i, 1, 1) ∈ pieces 0 t) :
    Fits θ f (Ψ '' nodeRegion k (i, 1, 1)) (treeStd hΨ hk ht) := fun N hN => by
  have hik : i + 2 ≤ k := by
    have := (mem_pieces hi).2.2.2
    simp only at this
    omega
  obtain ⟨w, e, h⟩ := exists_joins_pair hθ hS hΨ hk ht hi hik hN
  have h1 := hF.joins_pair hm hθ hS ht hik hi w 1
  rw [one_mul, map_one, wordStd_one, e] at h1
  have h2 := h1.trans h
  rwa [mul_one] at h2

/-- **Three neighbouring holes.** -/
theorem IsPotential.fits_block
    (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht))) (hm : SimpleMoves)
    (hθ : IsFlat θ) (hS : IsOfType S g n 0) (h : IsFlip k t t' s 1 1 1) :
    Fits θ f (Ψ '' fourRegion k s 1 1 1) (treeStd hΨ hk h.size_eq) := fun N hN => by
  have hs : s + 3 ≤ k := h.one_le.2.2.2
  obtain ⟨w, h0⟩ := h.exists_joins_block hθ hΨ hk hs hN
  have h1 := hF.joins_block hm hθ hS h hs w 1
  rw [one_mul, map_one, wordStd_one] at h1
  obtain ⟨e, hw⟩ | ⟨e, hw⟩ := h0
  · have h2 := h1.trans hw
    rwa [mul_one, e] at h2
  · have h2 := h.joins hθ (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk (blockWord hs w))) hk
    rw [fourRegion_eq_blockRegion hs, image_comp_blockRegion hk (by norm_num) hs w,
      ← fourRegion_eq_blockRegion hs] at h2
    have h3 : Joins θ (Ψ '' fourRegion k s 1 1 1) (wordStd hΨ hk (blockWord hs w) h.size_eq)
        (wordStd hΨ hk (blockWord hs w) h.size_eq')
        ((f (cls (wordStd hΨ hk (blockWord hs w) h.size_eq)))⁻¹ *
          f (cls (wordStd hΨ hk (blockWord hs w) h.size_eq'))) := by
      rw [hF.rotation (blockWord hs w) h.size_eq h.size_eq' h.rotates]
      exact h2
    have h4 := h1.trans (h3.trans hw)
    rwa [mul_one, mul_assoc, mul_inv_cancel_left, e] at h4

end AdditionalLemmas.Lego
