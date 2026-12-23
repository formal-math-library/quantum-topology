/-
Moves of pointed diagrams can be undone.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeGenus
import Canon.FloerAnalysis.MoveSequence

/-!
# Undoing moves

Every move of pointed diagrams has an inverse move, so being joined by admissible moves is
symmetric.

## Main results

* `FloerAnalysis.MOV.isMove_symm`, `FloerAnalysis.MOV.areJoined_symm`.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {D D' D'' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}
  {z'' : Set D''.Surface}

/-- A biholomorphism is a diffeomorphism. -/
def realDiffeomorph (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) :
    D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface where
  toEquiv := e.toEquiv
  contMDiff_toFun := contMDiff_iff.2 ⟨e.continuous, fun x y =>
    ((contMDiff_iff.1 e.contMDiff).2 x y).restrict_scalars ℝ⟩
  contMDiff_invFun := contMDiff_iff.2 ⟨e.symm.continuous, fun x y =>
    ((contMDiff_iff.1 e.symm.contMDiff).2 x y).restrict_scalars ℝ⟩

@[simp]
theorem coe_realDiffeomorph (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) :
    ⇑(realDiffeomorph e) = e :=
  rfl

/-- Diagrams on homeomorphic surfaces with the same basepoints have the same number of
circles. -/
theorem d_eq_of_equiv (e : D.Surface ≃ₜ D'.Surface) (hw : e '' range D.w = range D'.w) :
    D.d = D'.d := by
  have hg : D.genus = D'.genus := (D.isOfType.of_homeomorph e).genus_unique D'.isOfType
  have hk : D.k = D'.k := by
    have h := congrArg Set.ncard hw
    rw [Set.ncard_image_of_injective _ e.injective, Set.ncard_range_of_injective D.w_injective,
      Set.ncard_range_of_injective D'.w_injective] at h
    simpa using h
  have := D.d_add_one
  have := D'.d_add_one
  omega

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℝ, ℂ) ∞ Y]

/-- An isotopy of the image of a family pulls back, reversed, along the diffeomorphism. -/
theorem isSmoothCircleIsotopy_pullback {n m : ℕ} (hnm : n = m)
    (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) {avoid : Set Y} {γ : Fin n → Circle → X}
    {γ' : Fin m → Circle → Y} (h : IsSmoothCircleIsotopy avoid (fun i => φ ∘ γ i) γ') :
    IsSmoothCircleIsotopy (φ.symm '' avoid) (fun i => φ.symm ∘ γ' i) γ := by
  subst hnm
  have := isSmoothCircleIsotopy_symm (isSmoothCircleIsotopy_map h φ.symm)
  simpa [← comp_assoc, show φ.symm ∘ φ = id from funext φ.symm_apply_apply] using this

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ Y] in
/-- A handleslide of the image of a family pulls back, reversed, along the diffeomorphism. -/
theorem isSmoothHandleslide_pullback {n m : ℕ} (hnm : n = m)
    (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) {avoid : Set Y} {γ : Fin n → Circle → X}
    {γ' : Fin m → Circle → Y} (h : IsSmoothHandleslide avoid (fun i => φ ∘ γ i) γ') :
    IsSmoothHandleslide (φ.symm '' avoid) (fun i => φ.symm ∘ γ' i) γ := by
  subst hnm
  have := isSmoothHandleslide_symm (isSmoothHandleslide_map h φ.symm)
  simpa [← comp_assoc, show φ.symm ∘ φ = id from funext φ.symm_apply_apply] using this

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ Y] in
/-- The inverse of an orientation preserving diffeomorphism preserves orientation. -/
theorem isOrientationPreservingOn_symm {φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y}
    (h : IsOrientationPreservingOn φ univ) : IsOrientationPreservingOn φ.symm univ := by
  intro y _
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y)
  set L' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y
  have h1 : L.comp L' = ContinuousLinearMap.id ℝ ℂ := by
    have := mfderiv_comp y (φ.mdifferentiable (by simp) (φ.symm y))
      (φ.symm.mdifferentiable (by simp) y)
    rw [show φ ∘ φ.symm = id from funext φ.apply_symm_apply, mfderiv_id] at this
    exact this.symm
  have h2 : L.det * L'.det = 1 := by
    have := Cells.area_comp L L'
    rw [h1, Cells.area_id] at this
    simpa [det_eq_im_conj_mul, Cells.area] using this.symm
  have h3 : 0 < L.det := h _ trivial
  exact pos_of_mul_pos_right (h2 ▸ one_pos) h3.le

/-- The inverse of a pointed diffeomorphism is one. -/
theorem isPointedDiffeomorphism_symm {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (h : D.IsPointedDiffeomorphism D' e) : D'.IsPointedDiffeomorphism D e.symm := by
  obtain ⟨ho, hl, hu, hw⟩ := h
  have key : ∀ {n m : ℕ} {γ : Fin n → Circle → D.Surface} {γ' : Fin m → Circle → D'.Surface},
      range (fun i => range (e ∘ γ i)) = range (range ∘ γ') →
      range (fun i => range (e.symm ∘ γ' i)) = range (range ∘ γ) := by
    intro n m γ γ' h
    have := congrArg (fun A => image e.symm '' A) h.symm
    simp only [← range_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg range (funext fun i => range_comp _ _)
    · exact congrArg range (funext fun i => by simp [range_comp, image_image])
  refine ⟨isOrientationPreservingOn_symm ho, key hl, key hu, ?_⟩
  simp [← hw, image_image]

/-- A diffeomorphism of diagrams can be inverted. -/
theorem areDiffeomorphic_symm (h : D.AreDiffeomorphic z D' z') :
    D'.AreDiffeomorphic z' D z := by
  obtain ⟨e, he, hz⟩ := h
  refine ⟨e.symm, isPointedDiffeomorphism_symm he, ?_⟩
  simp [← hz, image_image]

/-- An isotopy of diagrams can be undone. -/
theorem isIsotopic_symm (h : D.IsIsotopic z D' z') : D'.IsIsotopic z' D z := by
  obtain ⟨e, hw, hz, hl, hu⟩ := h
  have hd := d_eq_of_equiv e.toHomeomorph hw
  have hw' : e.symm '' range D'.w = range D.w := by simp [← hw, image_image]
  have hz' : e.symm '' z' = z := by simp [← hz, image_image]
  refine ⟨e.symm, hw', hz', ?_, ?_⟩
  · have := isSmoothCircleIsotopy_pullback hd (realDiffeomorph e) hl
    rwa [show ⇑(realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hw', hz'] at this
  · have := isSmoothCircleIsotopy_pullback hd (realDiffeomorph e) hu
    rwa [show ⇑(realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hw', hz'] at this

/-- A handleslide of diagrams can be undone. -/
theorem isHandleslide_symm (h : D.IsHandleslide z D' z') : D'.IsHandleslide z' D z := by
  obtain ⟨e, hw, hz, hs⟩ := h
  have hd := d_eq_of_equiv e.toHomeomorph hw
  have hw' : e.symm '' range D'.w = range D.w := by simp [← hw, image_image]
  have hz' : e.symm '' z' = z := by simp [← hz, image_image]
  have key : ∀ {γ : Fin D.d → Circle → D.Surface} {γ' : Fin D'.d → Circle → D'.Surface},
      range (fun i => range (e ∘ γ i)) = range (range ∘ γ') →
      range (fun i => range (e.symm ∘ γ' i)) = range (range ∘ γ) := by
    intro γ γ' h
    have := congrArg (fun A => image e.symm '' A) h.symm
    simp only [← range_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg range (funext fun i => range_comp _ _)
    · exact congrArg range (funext fun i => by simp [range_comp, image_image])
  refine ⟨e.symm, hw', hz', ?_⟩
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨key h1, ?_⟩
    have := isSmoothHandleslide_pullback hd (realDiffeomorph e) h2
    rwa [show ⇑(realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hw', hz'] at this
  · refine Or.inr ⟨key h1, ?_⟩
    have := isSmoothHandleslide_pullback hd (realDiffeomorph e) h2
    rwa [show ⇑(realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hw', hz'] at this

/-- A move can be undone. -/
theorem isMove_symm (h : D.IsMove z D' z') : D'.IsMove z' D z := by
  rcases h with h | h | h | h | h
  · exact .inl (areDiffeomorphic_symm h)
  · exact .inr (.inl (isIsotopic_symm h))
  · exact .inr (.inr (.inl (isHandleslide_symm h)))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl h)))

/-- One move joins admissible diagrams. -/
theorem areJoined_of_isMove (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsMove z D' z') : D.AreJoinedByAdmissibleMoves z D' z' :=
  ⟨hD, .single ⟨h, hD'⟩⟩

/-- An admissible diagram is joined to itself. -/
theorem areJoined_refl (hD : D.IsAdmissible) : D.AreJoinedByAdmissibleMoves z D z :=
  ⟨hD, .refl⟩

/-- Chains of moves compose. -/
theorem areJoined_trans (h : D.AreJoinedByAdmissibleMoves z D' z')
    (h' : D'.AreJoinedByAdmissibleMoves z' D'' z'') : D.AreJoinedByAdmissibleMoves z D'' z'' :=
  ⟨h.1, h.2.trans h'.2⟩

/-- A chain ends at an admissible diagram and can be run backwards. -/
theorem areJoined_symm (h : D.AreJoinedByAdmissibleMoves z D' z') :
    D'.AreJoinedByAdmissibleMoves z' D z := by
  obtain ⟨hD, h⟩ := h
  suffices key : ∀ P Q : Σ E : PointedDiagram, Set E.Surface, P.1.IsAdmissible →
      Relation.ReflTransGen (fun P Q : Σ E : PointedDiagram, Set E.Surface =>
        P.1.IsMove P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible) P Q →
      Q.1.AreJoinedByAdmissibleMoves Q.2 P.1 P.2 from key ⟨D, z⟩ ⟨D', z'⟩ hD h
  intro P Q hP h
  induction h with
  | refl => exact areJoined_refl hP
  | @tail B C hB hBC ih =>
    exact areJoined_trans (areJoined_of_isMove hBC.2 ih.1 (isMove_symm hBC.1)) ih

end FloerAnalysis.MOV

end
