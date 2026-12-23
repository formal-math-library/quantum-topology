/-
The unfolded plane times a line as an interior piece in a collar of a cobordism.
-/
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Unfolding
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable
import Canon.Lemmas.FiniteTypeFoundations.Topology.SmoothPiece

/-!
# The unfolded piece

A collar of the boundary, read on the unfolded plane and with the heights stretched to the whole
line, is an oriented piece of the cobordism, after a reversal of the heights if necessary.

## Main results

* `FiniteTypeFoundations.Unfolding.exists_unfoldedPiece`.
-/

open AlgebraicTopology Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Unfolding

open FiniteTypeFoundations.LocalDegree

variable {g f : ℕ}

open Classical in
/-- The unfolding, as a map into the model surface. -/
def unfoldPoint (g f : ℕ) (ζ : ℂ) : modelSurface g f :=
  if h : ζ ∈ unfoldDomain g f then ⟨unfolding g f ζ, unfolding_mem h⟩
  else modelBottom g f (surfaceBasepoint f)

theorem coe_unfoldPoint {ζ : ℂ} (h : ζ ∈ unfoldDomain g f) :
    (unfoldPoint g f ζ : Space) = unfolding g f ζ := by
  rw [unfoldPoint, dif_pos h]

/-- The unfolded piece of the model space: all heights over the domain of the unfolding. -/
def slab (g f : ℕ) : Set (ℝ × ℂ) :=
  univ ×ˢ unfoldDomain g f

theorem isOpen_slab (g f : ℕ) : IsOpen (slab g f) :=
  isOpen_univ.prod (isOpen_unfoldDomain g f)

/-- The line squeezed into the unit interval. -/
def squashLevel (z : ℝ) : ℝ :=
  1 / 2 + z / (2 * (1 + |z|))

theorem squashLevel_mem (z : ℝ) : squashLevel z ∈ Ioo (0 : ℝ) 1 := by
  have h : |z / (2 * (1 + |z|))| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + |z|)), div_lt_iff₀ (by positivity)]
    linarith
  rw [abs_lt] at h
  constructor <;> simp only [squashLevel] <;> linarith

theorem injective_squashLevel : Function.Injective squashLevel := fun a b h => by
  have e : a * (1 + |b|) = b * (1 + |a|) := by
    have : a / (2 * (1 + |a|)) = b / (2 * (1 + |b|)) := add_left_cancel h
    rw [div_eq_div_iff (by positivity) (by positivity)] at this
    linarith
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at e
    linarith
  · rw [abs_of_nonneg ha, abs_of_neg hb] at e
    nlinarith
  · rw [abs_of_neg ha, abs_of_nonneg hb] at e
    nlinarith
  · rw [abs_of_neg ha, abs_of_neg hb] at e
    linarith

theorem continuous_squashLevel : Continuous squashLevel :=
  continuous_const.add (continuous_id.div (by fun_prop) fun z => by positivity)

/-- **The unfolded piece.** A piece of the cobordism which is the unfolded plane times the line,
placed in a given collar so that the heights go to levels of the collar. -/
theorem exists_unfoldedPiece (M : Cobordism g f) {c : modelSurface g f × ℝ → M.carrier}
    (hc : IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c)) :
    ∃ (P : M.InteriorPiece) (lvl : ℝ → ℝ) (J : ℝ × ℂ → P.space.carrier),
      Function.Injective lvl ∧ (∀ h, lvl h ∈ Ioo (0 : ℝ) 1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J (slab g f) ∧ InjOn J (slab g f) ∧
      (∀ p ∈ slab g f, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt P.space.orientation J p) ∧
      ∀ p ∈ slab g f, P.map (J p) = c (unfoldPoint g f p.2, lvl p.1) := by
  have hM := M.isTopologicalManifold
  have : T2Space M.carrier := hM.2.1
  have : RegularSpace M.carrier := regularSpace_of_manifold hM
  have hu : ContinuousOn (unfoldPoint g f) (unfoldDomain g f) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact continuousOn_unfolding.congr fun ζ hζ => coe_unfoldPoint hζ
  have hui : InjOn (unfoldPoint g f) (unfoldDomain g f) := fun a ha b hb e => injOn_unfolding ha hb
    (by rw [← coe_unfoldPoint ha, ← coe_unfoldPoint hb, e])
  let m := Clasper.modelToEuclidean
  let W : TopologicalSpace.Opens Space :=
    ⟨m.symm ⁻¹' slab g f, (isOpen_slab g f).preimage m.symm.continuous⟩
  have hne : Nonempty W := ⟨⟨m (0, (⟨0, -1⟩ : ℂ)), by
    show m.symm (m _) ∈ slab g f
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨mem_univ _, freeBox_subset ⟨by norm_num, by norm_num⟩⟩⟩⟩
  let ψ : ℝ → Space → M.carrier := fun s x =>
    c (unfoldPoint g f (m.symm x).2, squashLevel (s * (m.symm x).1))
  have hemb : ∀ s : ℝ, s ≠ 0 → IsOpenEmbedding ((W : Set Space).domRestrict (ψ s)) ∧
      MapsTo (ψ s) W (manifoldInterior 3 M.carrier) := by
    intro s hs
    have hmem : ∀ x : Space, (unfoldPoint g f (m.symm x).2, squashLevel (s * (m.symm x).1)) ∈
        (univ : Set (modelSurface g f)) ×ˢ Ico (0 : ℝ) 1 := fun x =>
      ⟨mem_univ _, (squashLevel_mem _).1.le, (squashLevel_mem _).2⟩
    have hcont : ContinuousOn (ψ s) W := (continuousOn_iff_continuous_domRestrict.2
      hc.continuous).comp ((hu.comp (continuous_snd.comp m.symm.continuous).continuousOn
        fun x hx => hx.2).prodMk (continuous_squashLevel.comp (continuous_const.mul
          (continuous_fst.comp m.symm.continuous))).continuousOn) fun x _ => hmem x
    have hinj : InjOn (ψ s) W := fun a ha b hb e => by
      have e' := congrArg Subtype.val (hc.injective
        (a₁ := ⟨_, hmem a⟩) (a₂ := ⟨_, hmem b⟩) e)
      simp only [Prod.mk.injEq] at e'
      exact m.symm.injective (Prod.ext (mul_left_cancel₀ hs (injective_squashLevel e'.2))
        (hui ha.2 hb.2 e'.1))
    obtain ⟨h1, h2⟩ := isOpenEmbedding_interior_of_injective hM (X := W)
      (fun w => ⟨W.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      hcont.domRestrict hinj.injective
    exact ⟨h1, fun x hx => h2 ⟨x, hx⟩⟩
  have hWc : IsPreconnected (W : Set Space) := by
    have : (W : Set Space) = m '' slab g f := by
      rw [ContinuousLinearEquiv.image_eq_preimage_symm]
      rfl
    rw [this]
    exact (isPreconnected_univ.prod (isPreconnected_unfoldDomain g f)).image _
      m.continuous.continuousOn
  have hfam := isFamilyOn_spaceClass.mono W.isOpen (subset_univ _)
  -- one of the two senses of the heights keeps the orientation
  obtain ⟨s, hs, hcar⟩ : ∃ s : ℝ, s ≠ 0 ∧
      ∀ x ∈ (W : Set Space), Carries spaceClass (localClass M.orientation) (ψ s) x := by
    rcases carries_or_carries_neg hfam (isFamilyOn_localClass M.orientation hM) hWc
        (hemb 1 one_ne_zero).1 (hemb 1 one_ne_zero).2 with h | h
    · exact ⟨1, one_ne_zero, h⟩
    refine ⟨-1, by norm_num, fun x hx => ?_⟩
    let F : ℝ × ℂ →L[ℝ] ℝ × ℂ := (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)
    let R : Space →L[ℝ] Space :=
      (m : (ℝ × ℂ) →L[ℝ] Space).comp (F.comp (m.symm : Space →L[ℝ] ℝ × ℂ))
    have hR : ∀ y, m.symm (R y) = (-(m.symm y).1, (m.symm y).2) := fun y => by
      simp [R, F, Prod.map]
    have hdet : R.det < 0 := by
      show LinearMap.det ((m.toLinearEquiv : ℝ × ℂ →ₗ[ℝ] Space) ∘ₗ
        ((F : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) ∘ₗ (m.toLinearEquiv.symm : Space →ₗ[ℝ] ℝ × ℂ))) < 0
      rw [LinearMap.det_conj]
      have : (F : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
          LinearMap.prodMap (-LinearMap.id) (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := rfl
      rw [this, LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← neg_one_smul ℝ
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul, LinearMap.det_id]
      norm_num
    have hRx : R x ∈ W := by
      show m.symm (R x) ∈ slab g f
      rw [hR]
      exact ⟨mem_univ _, hx.2⟩
    have hRi : InjOn R (W : Set Space) := fun a _ b _ e => m.symm.injective (by
      have e' := congrArg m.symm e
      rw [hR, hR] at e'
      simp only [Prod.mk.injEq, neg_inj] at e'
      exact Prod.ext e'.1 e'.2)
    have h1 := ((carries_spaceClass_of_hasFDerivAt W.isOpen hx R.continuous.continuousOn hRi
      R.hasFDerivAt).2 hdet).comp (h (R x) hRx).neg
    rw [neg_neg] at h1
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    show c _ = c _
    rw [hR]
    simp
  have hP := isOrientedPiece_of_carries M (hemb s hs).1 (hemb s hs).2 hcar
  let P : M.InteriorPiece :=
    ⟨⟨W, (Manifold.Orientation.euclidean 3).restrictOpens W⟩, _, hP⟩
  have hmaps : ∀ p ∈ slab g f, m p ∈ W := fun p hp => by
    show m.symm (m p) ∈ slab g f
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨P, fun h => squashLevel (s * h), Clasper.opensLift W m,
    injective_squashLevel.comp (mul_right_injective₀ hs), fun h => squashLevel_mem _, ?_, ?_, ?_,
    fun p hp => ?_⟩
  · exact Clasper.contMDiffOn_opensLift m.contDiff.contMDiff.contMDiffOn hmaps
  · intro a ha b hb e
    have e' := congrArg (Subtype.val : W → Space) e
    rw [Clasper.coe_opensLift (hmaps a ha), Clasper.coe_opensLift (hmaps b hb)] at e'
    exact m.injective e'
  · exact fun p hp => Clasper.preservesAt_opensLift (isOpen_slab g f) hp
      m.contDiff.contMDiff.contMDiffOn hmaps (Clasper.preserves_modelToEuclidean p)
  · show ψ s ((Clasper.opensLift W m p : W) : Space) = _
    rw [Clasper.coe_opensLift (hmaps p hp)]
    simp only [ψ, ContinuousLinearEquiv.symm_apply_apply]

end FiniteTypeFoundations.Unfolding
