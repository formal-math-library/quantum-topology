import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.Equiv

/-!
# Gluing is compatible with equivalence of bordisms

The predicate `BordismB.IsGluing` is stable under replacing each of the three bordisms by an
equivalent one (`BordismB.IsGluing.of_equiv_source`, `BordismB.IsGluing.of_equiv_target`,
`BordismB.IsGluing.congr`).  Together with the uniqueness of gluings this shows that gluings of
equivalent pairs are equivalent (`BordismB.IsGluing.equiv_of_equiv`), so that composition of
bordism classes by gluing does not depend on the representatives.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}
  {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P} {X X' : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

namespace IsGluing

/-- A gluing stays a gluing when the glued bordism is replaced by an equivalent one: compose the
two maps with a diffeomorphism realising the equivalence. -/
theorem of_equiv_target (h : IsGluing W₁ W₂ X j₁ j₂)
    (φ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier)
    (hφ : X.orientation.Preserves X'.orientation φ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (X.inCollar p) = X'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      φ (X.outCollar p) = X'.outCollar p) :
    IsGluing W₁ W₂ X' (φ ∘ j₁) (φ ∘ j₂) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hφd : ∀ x, MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) φ x :=
    φ.contMDiff.mdifferentiable h1
  refine IsGluing.mk (φ.continuous.comp h.continuous_left) (φ.continuous.comp h.continuous_right)
    (φ.injective.comp h.injective_left) (φ.injective.comp h.injective_right) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · rw [range_comp, range_comp, ← image_union, h.range_union, image_univ]
    exact φ.surjective.range_eq
  · intro w₁ w₂
    rw [← h.eq_iff w₁ w₂]
    exact φ.injective.eq_iff
  · intro w hw
    exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt_left w hw)
      (φ.isLocalDiffeomorph (j₁ w))
  · intro w hw
    exact Manifold.Orientation.PreservesAt.comp (hφ (j₁ w)) (h.preservesAt_left w hw)
      (hφd _) ((h.isLocalDiffeomorphAt_left w hw).mdifferentiableAt h1)
  · intro w hw
    exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt_right w hw)
      (φ.isLocalDiffeomorph (j₂ w))
  · intro w hw
    exact Manifold.Orientation.PreservesAt.comp (hφ (j₂ w)) (h.preservesAt_right w hw)
      (hφd _) ((h.isLocalDiffeomorphAt_right w hw).mdifferentiableAt h1)
  · intro y
    have hb : bicollar W₁ W₂ (φ ∘ j₁) (φ ∘ j₂) = φ ∘ bicollar W₁ W₂ j₁ j₂ := by
      funext p
      simp only [bicollar, comp_apply]
      split_ifs <;> rfl
    rw [hb]
    exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt_bicollar y)
      (φ.isLocalDiffeomorph _)
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := hin
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    simp only [comp_apply]
    rw [hc p (lt_of_lt_of_le hp (min_le_left _ _)), hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := hout
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    simp only [comp_apply]
    rw [hc p (lt_of_lt_of_le hp (min_le_left _ _)), hc' p (lt_of_lt_of_le hp (min_le_right _ _))]

/-- A gluing stays a gluing when the two glued pieces are replaced by equivalent bordisms:
compose the two maps with the inverses of diffeomorphisms realising the equivalences. -/
theorem of_equiv_source (h : IsGluing W₁ W₂ X j₁ j₂)
    (φ₁ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₁'.carrier)
    (hφ₁ : W₁.orientation.Preserves W₁'.orientation φ₁)
    (hin₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ₁ (W₁.inCollar p) = W₁'.inCollar p)
    (hout₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ₁ (W₁.outCollar p) = W₁'.outCollar p)
    (φ₂ : W₂.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₂'.carrier)
    (hφ₂ : W₂.orientation.Preserves W₂'.orientation φ₂)
    (hin₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ₂ (W₂.inCollar p) = W₂'.inCollar p)
    (hout₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      φ₂ (W₂.outCollar p) = W₂'.outCollar p) :
    IsGluing W₁' W₂' X (j₁ ∘ φ₁.symm) (j₂ ∘ φ₂.symm) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  obtain ⟨ε₁, hε₁, hout₁⟩ := hout₁
  obtain ⟨ε₂, hε₂, hin₂⟩ := hin₂
  have hmk : ∀ t : ℝ, (Manifold.halfLineMk t).1 0 = max t 0 := Manifold.halfLineCoord_mk
  have hφ₁s : W₁'.orientation.Preserves W₁.orientation φ₁.symm :=
    Manifold.Orientation.Preserves.of_inverse hφ₁ φ₁.apply_symm_apply
      (φ₁.contMDiff.mdifferentiable h1) (φ₁.symm.contMDiff.mdifferentiable h1)
  have hφ₂s : W₂'.orientation.Preserves W₂.orientation φ₂.symm :=
    Manifold.Orientation.Preserves.of_inverse hφ₂ φ₂.apply_symm_apply
      (φ₂.contMDiff.mdifferentiable h1) (φ₂.symm.contMDiff.mdifferentiable h1)
  -- the inverse diffeomorphisms respect the collars of the seam
  have hs₁ : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε₁ →
      φ₁.symm (W₁'.outCollar p) = W₁.outCollar p := fun p hp => by
    rw [← hout₁ p hp, Diffeomorph.symm_apply_apply]
  have hs₂ : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε₂ →
      φ₂.symm (W₂'.inCollar p) = W₂.inCollar p := fun p hp => by
    rw [← hin₂ p hp, Diffeomorph.symm_apply_apply]
  have hoff₁ : ∀ w, w ∉ W₁'.outCollar '' {p | p.1.1 0 = 0} →
      φ₁.symm w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w hw ⟨p, hp, hpw⟩
    refine hw ⟨p, hp, ?_⟩
    have hp' : p.1.1 0 < ε₁ := by
      have hp0 : p.1.1 0 = 0 := hp
      rw [hp0]
      exact hε₁
    rw [← hout₁ p hp', hpw, Diffeomorph.apply_symm_apply]
  have hoff₂ : ∀ w, w ∉ W₂'.inCollar '' {p | p.1.1 0 = 0} →
      φ₂.symm w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
    rintro w hw ⟨p, hp, hpw⟩
    refine hw ⟨p, hp, ?_⟩
    have hp' : p.1.1 0 < ε₂ := by
      have hp0 : p.1.1 0 = 0 := hp
      rw [hp0]
      exact hε₂
    rw [← hin₂ p hp', hpw, Diffeomorph.apply_symm_apply]
  have h0₁ : ∀ y : N.carrier, (Manifold.halfLineMk 0, y).1.1 0 < ε₁ := fun y => by
    simpa [hmk] using hε₁
  have h0₂ : ∀ y : N.carrier, (Manifold.halfLineMk 0, y).1.1 0 < ε₂ := fun y => by
    simpa [hmk] using hε₂
  refine IsGluing.mk (h.continuous_left.comp φ₁.symm.continuous)
    (h.continuous_right.comp φ₂.symm.continuous) (h.injective_left.comp φ₁.symm.injective)
    (h.injective_right.comp φ₂.symm.injective) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e₁ : range (j₁ ∘ φ₁.symm) = range j₁ := φ₁.symm.surjective.range_comp j₁
    have e₂ : range (j₂ ∘ φ₂.symm) = range j₂ := φ₂.symm.surjective.range_comp j₂
    rw [e₁, e₂, h.range_union]
  · intro w₁ w₂
    simp only [comp_apply]
    rw [h.eq_iff]
    constructor
    · rintro ⟨y, hy₁, hy₂⟩
      refine ⟨y, ?_, ?_⟩
      · rw [← hout₁ _ (h0₁ y), ← hy₁, Diffeomorph.apply_symm_apply]
      · rw [← hin₂ _ (h0₂ y), ← hy₂, Diffeomorph.apply_symm_apply]
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨y, hs₁ _ (h0₁ y), hs₂ _ (h0₂ y)⟩
  · intro w hw
    exact IsLocalDiffeomorphAt.comp _ _ (φ₁.symm.isLocalDiffeomorph w)
      (h.isLocalDiffeomorphAt_left _ (hoff₁ w hw))
  · intro w hw
    exact Manifold.Orientation.PreservesAt.comp (h.preservesAt_left _ (hoff₁ w hw)) (hφ₁s w)
      ((h.isLocalDiffeomorphAt_left _ (hoff₁ w hw)).mdifferentiableAt h1)
      (φ₁.symm.contMDiff.mdifferentiable h1 w)
  · intro w hw
    exact IsLocalDiffeomorphAt.comp _ _ (φ₂.symm.isLocalDiffeomorph w)
      (h.isLocalDiffeomorphAt_right _ (hoff₂ w hw))
  · intro w hw
    exact Manifold.Orientation.PreservesAt.comp (h.preservesAt_right _ (hoff₂ w hw)) (hφ₂s w)
      ((h.isLocalDiffeomorphAt_right _ (hoff₂ w hw)).mdifferentiableAt h1)
      (φ₂.symm.contMDiff.mdifferentiable h1 w)
  · intro y
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (h.isLocalDiffeomorphAt_bicollar y) ?_
    have hev : ∀ᶠ p : ℝ × N.carrier in 𝓝 ((0 : ℝ), y), p.1 ∈ Ioo (-ε₁) ε₂ :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hε₁) hε₂)
    filter_upwards [hev] with p hp
    simp only [bicollar, comp_apply]
    split_ifs with hp0
    · rw [hs₁]
      rw [hmk, max_eq_left (by linarith)]
      linarith [hp.1]
    · rw [hs₂]
      rw [hmk, max_eq_left (by linarith)]
      exact hp.2
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := hin₁
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    simp only [comp_apply]
    rw [← hc' p (lt_of_lt_of_le hp (min_le_right _ _)), Diffeomorph.symm_apply_apply,
      hc p (lt_of_lt_of_le hp (min_le_left _ _))]
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := hout₂
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    simp only [comp_apply]
    rw [← hc' p (lt_of_lt_of_le hp (min_le_right _ _)), Diffeomorph.symm_apply_apply,
      hc p (lt_of_lt_of_le hp (min_le_left _ _))]

/-- Gluing is compatible with equivalence of bordisms: a gluing of `W₁` and `W₂` is also a
gluing of any equivalent pair `W₁'`, `W₂'`, and any bordism equivalent to it is one as well. -/
theorem congr (h : IsGluing W₁ W₂ X j₁ j₂) (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂')
    (e : X.Equiv X') :
    ∃ (j₁' : W₁'.carrier → X'.carrier) (j₂' : W₂'.carrier → X'.carrier),
      IsGluing W₁' W₂' X' j₁' j₂' := by
  obtain ⟨φ₁, hφ₁, hin₁, hout₁⟩ := e₁
  obtain ⟨φ₂, hφ₂, hin₂, hout₂⟩ := e₂
  obtain ⟨φ, hφ, hin, hout⟩ := e
  exact ⟨_, _, (h.of_equiv_source φ₁ hφ₁ hin₁ hout₁ φ₂ hφ₂ hin₂ hout₂).of_equiv_target φ hφ
    hin hout⟩

/-- Gluings of equivalent pairs of bordisms are equivalent: gluing is well defined on
equivalence classes. -/
theorem equiv_of_equiv {X' : BordismB M P} {j₁' : W₁'.carrier → X'.carrier}
    {j₂' : W₂'.carrier → X'.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (h' : IsGluing W₁' W₂' X' j₁' j₂') (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') : X.Equiv X' := by
  obtain ⟨k₁, k₂, hk⟩ := h.congr e₁ e₂ (Equiv.refl X)
  exact hk.equiv h'

end IsGluing

end BordismB
