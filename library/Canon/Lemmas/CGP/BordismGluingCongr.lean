/-
Gluings of collared bordisms with identified pieces.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.Bordism.GluingUnique

/-!
# Gluings and identifications of the pieces

A gluing of two collared bordisms is a gluing of every two bordisms which are identified with
them.

## Main results

* `BordismB.IsGluing.congr_left`, `BordismB.IsGluing.congr_right`: replacing one piece.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W W' : BordismB M N} {C C' : BordismB N P}
  {X : BordismB M P} {j₁ : W.carrier → X.carrier} {j₂ : C.carrier → X.carrier}

/-- A gluing of `W` and `C` is a gluing of every bordism identified with `W` and of `C`. -/
theorem IsGluing.congr_left (h : IsGluing W C X j₁ j₂)
    {θ : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier}
    (hθ : CGP.IsBordismEquiv W' W θ) : IsGluing W' C X (j₁ ∘ θ) j₂ := by
  obtain ⟨hθo, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := hθ
  have hout0 : ∀ y, θ (W'.outCollar (halfLineMk 0, y)) = W.outCollar (halfLineMk 0, y) :=
    fun y => hout _ (by simpa [halfLineMk] using hδ)
  have hnot : ∀ w, w ∉ W'.outCollar '' {p | p.1.1 0 = 0} →
      θ w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w hw ⟨⟨u, y⟩, hu, heq⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact hw ⟨(halfLineMk 0, y), hu, θ.injective ((hout0 y).trans heq)⟩
  refine IsGluing.mk (h.continuous_left.comp θ.continuous) h.continuous_right
    (h.injective_left.comp θ.injective) h.injective_right ?_ (fun w₁ w₂ => ?_)
    (fun w hw => ?_) (fun w hw => ?_)
    (fun w hw => h.isLocalDiffeomorphAt_right w hw) (fun w hw => h.preservesAt_right w hw)
    (fun y => ?_) ?_ h.exists_outCollar
  · exact (congrArg (· ∪ range j₂) (Function.Surjective.range_comp (f := ⇑θ) θ.surjective
      j₁)).trans h.range_union
  · show j₁ (θ w₁) = j₂ w₂ ↔ _
    rw [h.eq_iff]
    refine exists_congr fun y => and_congr_left fun _ => ?_
    rw [← hout0 y]
    exact θ.injective.eq_iff
  · exact IsLocalDiffeomorphAt.comp _ _ (θ.isLocalDiffeomorph w)
      (h.isLocalDiffeomorphAt_left _ (hnot w hw))
  · exact (h.preservesAt_left _ (hnot w hw)).comp (hθo w)
      ((h.isLocalDiffeomorphAt_left _ (hnot w hw)).mdifferentiableAt (by simp))
      (θ.mdifferentiable (by simp) _)
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt_bicollar y) ?_
    have hopen : IsOpen {p : ℝ × N.carrier | -δ < p.1} :=
      isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds (show -δ < (0 : ℝ) from neg_neg_iff_pos.2 hδ)] with p hp
    unfold bicollar
    split_ifs with hp0
    · refine congrArg j₁ (hout _ ?_).symm
      show halfLineCoord (halfLineMk (-p.1)) < δ
      rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hp0)]
      exact neg_lt.1 hp
    · rfl
  · obtain ⟨ε₁, hε₁, hin₁⟩ := h.exists_inCollar
    refine ⟨min ε₁ ε, lt_min hε₁ hε, fun p hp => ?_⟩
    rw [Function.comp_apply, hin p (hp.trans_le (min_le_right _ _)),
      hin₁ p (hp.trans_le (min_le_left _ _))]

/-- A gluing of `W` and `C` is a gluing of `W` and every bordism identified with `C`. -/
theorem IsGluing.congr_right (h : IsGluing W C X j₁ j₂)
    {θ : C'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ C.carrier}
    (hθ : CGP.IsBordismEquiv C' C θ) : IsGluing W C' X j₁ (j₂ ∘ θ) := by
  obtain ⟨hθo, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := hθ
  have hin0 : ∀ y, θ (C'.inCollar (halfLineMk 0, y)) = C.inCollar (halfLineMk 0, y) :=
    fun y => hin _ (by simpa [halfLineMk] using hε)
  have hnot : ∀ w, w ∉ C'.inCollar '' {p | p.1.1 0 = 0} →
      θ w ∉ C.inCollar '' {p | p.1.1 0 = 0} := by
    rintro w hw ⟨⟨u, y⟩, hu, heq⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact hw ⟨(halfLineMk 0, y), hu, θ.injective ((hin0 y).trans heq)⟩
  refine IsGluing.mk h.continuous_left (h.continuous_right.comp θ.continuous) h.injective_left
    (h.injective_right.comp θ.injective) ?_ (fun w₁ w₂ => ?_)
    (fun w hw => h.isLocalDiffeomorphAt_left w hw) (fun w hw => h.preservesAt_left w hw)
    (fun w hw => ?_) (fun w hw => ?_) (fun y => ?_) h.exists_inCollar ?_
  · exact (congrArg (range j₁ ∪ ·) (Function.Surjective.range_comp (f := ⇑θ) θ.surjective
      j₂)).trans h.range_union
  · show j₁ w₁ = j₂ (θ w₂) ↔ _
    rw [h.eq_iff]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [← hin0 y]
    exact θ.injective.eq_iff
  · exact IsLocalDiffeomorphAt.comp _ _ (θ.isLocalDiffeomorph w)
      (h.isLocalDiffeomorphAt_right _ (hnot w hw))
  · exact (h.preservesAt_right _ (hnot w hw)).comp (hθo w)
      ((h.isLocalDiffeomorphAt_right _ (hnot w hw)).mdifferentiableAt (by simp))
      (θ.mdifferentiable (by simp) _)
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt_bicollar y) ?_
    have hopen : IsOpen {p : ℝ × N.carrier | p.1 < ε} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hopen.mem_nhds (show (0 : ℝ) < ε from hε)] with p hp
    unfold bicollar
    split_ifs with hp0
    · rfl
    · refine congrArg j₂ (hin _ ?_).symm
      show halfLineCoord (halfLineMk p.1) < ε
      rw [halfLineCoord_mk_of_nonneg (not_le.1 hp0).le]
      exact hp
  · obtain ⟨ε₁, hε₁, hout₁⟩ := h.exists_outCollar
    refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun p hp => ?_⟩
    rw [Function.comp_apply, hout p (hp.trans_le (min_le_right _ _)),
      hout₁ p (hp.trans_le (min_le_left _ _))]

end BordismB
