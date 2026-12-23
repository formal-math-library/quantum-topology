/-
Local degree one means carrying the standard classes of three-space to themselves.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.Positive
import Canon.Lemmas.TopManifold.InversionReverses
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.Topology.SphereDegree

/-!
# Local degree and local homology of three-space

A map of local degree one is deformed to a translation through maps with one preimage of the
image point, so it carries the standard local classes to themselves.  By the dichotomy of local
degrees, an injective transition between two maps which carry them to one family has degree one.

## Main results

* `FiniteTypeFoundations.carries_spaceClass_of_isOrientationPreservingAt`.
* `FiniteTypeFoundations.isOrientationPreservingAt_of_carries_comp`.
-/

open AlgebraicTopology Set Topology Metric DoubleModels

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-- The coordinate reflection is a linear isometry of determinant `-1`. -/
theorem exists_reflection_three :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, ⇑R = reflect 3 ∧
      LinearMap.det (R.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 := by
  let u : Space := EuclideanSpace.single (0 : Fin 3) 1
  have hu : u ≠ 0 := fun h => by simpa [u] using congrArg (fun v : Space => v 0) h
  refine ⟨(ℝ ∙ u)ᗮ.reflection, funext fun v => ?_,
    SphereDegree.det_reflection_orthogonal_singleton hu⟩
  exact ((hasFDerivAt_inversion_axis (n := 3) (s := 1) (by simp) (u := u) rfl).1 v).symm

/-- **Translations preserve three-space.** -/
theorem carries_spaceClass_translation (c x : Space) :
    Carries spaceClass spaceClass (fun y => y + c) x := by
  have hc : ContinuousOn (fun y : Space => y + c) univ :=
    (continuous_id.add continuous_const).continuousOn
  refine (hasSimplexClass_iff_carries hc (add_left_injective c).injOn isOpen_univ Subset.rfl
    (mem_univ x) spaceClass).1 ?_
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, hκ⟩ := hasSimplexClass_spaceClass (x + c)
  have e : ∀ t : stdSimplex ℝ (Fin 4),
      SingularSimplex.affine (fun k => a k - c) t + c = SingularSimplex.affine a t := fun t => by
    show (∑ k, (t k : ℝ) • (a k - c)) + c = ∑ k, (t k : ℝ) • a k
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one t,
      one_smul, sub_add_cancel]
  refine ⟨fun k => a k - c, fun t => mem_univ _, t₀, w, ht₀, ?_,
    fun i => by rw [hw i, sub_sub_sub_cancel_right], hω, ?_⟩
  · exact (e t₀).trans h₀
  · refine Eq.trans ?_ hκ
    refine congrArg (fun σ => relChainClass ({x + c}ᶜ : Set Space) 3 (Finsupp.single σ 1)) ?_
    exact congrArg SingularSimplex.ofMap (ContinuousMap.ext e)

variable {F : Space → Space} {U : Set Space} {q : Space}

/-- **Local degree one carries the standard classes to themselves.** -/
theorem carries_spaceClass_of_isOrientationPreservingAt (hU : IsOpen U) (hc : ContinuousOn F U)
    (hi : InjOn F U) (hq : q ∈ U) (h : IsOrientationPreservingAt F q) :
    Carries spaceClass spaceClass F q := by
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := h.exists_ball_homotopy
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU q hq
  let B : Set Space := ball q (min ε δ)
  have hB : IsOpen B := isOpen_ball
  have hBε : B ⊆ ball q ε := ball_subset_ball (min_le_left _ _)
  have hBU : B ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hδU
  let p : B := ⟨q, mem_ball_self (lt_min hε hδ)⟩
  have hv : IsOpenEmbedding (Subtype.val : B → Space) := hB.isOpenEmbedding_subtypeVal
  let T : Space → Space := fun y => y + (F q - q)
  have hTc : Continuous (T ∘ (Subtype.val : B → Space)) :=
    (continuous_id.add continuous_const).comp continuous_subtype_val
  have hTi : Function.Injective (T ∘ (Subtype.val : B → Space)) :=
    (add_left_injective (F q - q)).comp Subtype.val_injective
  have hFc : Continuous (F ∘ (Subtype.val : B → Space)) := (hc.mono hBU).domRestrict
  have hFi : Function.Injective (F ∘ (Subtype.val : B → Space)) := (hi.mono hBU).injective
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq (R := ℤ) (Subtype.val : B → Space) hv spaceClass
  -- the deformation to the translation
  let H : C(B × unitInterval, Space) :=
    ⟨fun z => F q + K ((z.2 : ℝ), (z.1 : Space)), continuous_const.add
      (hK.comp_continuous (f := fun z : B × unitInterval => ((z.2 : ℝ), (z.1 : Space)))
        (by fun_prop) fun z => ⟨z.2.2, hBε z.1.2⟩)⟩
  have h0 : ∀ y : B, H (y, 0) = (F ∘ Subtype.val) y := fun y => by
    show F q + K ((0 : ℝ), (y : Space)) = F y
    rw [(hK01 y (hBε y.2)).1, add_sub_cancel]
  have h1 : ∀ y : B, H (y, 1) = (T ∘ Subtype.val) y := fun y => by
    show F q + K ((1 : ℝ), (y : Space)) = (y : Space) + (F q - q)
    rw [(hK01 y (hBε y.2)).2]
    abel
  have hne : ∀ y, y ≠ p → ∀ t, H (y, t) ≠ (F ∘ Subtype.val) p := fun y hy t e => by
    refine hy (Subtype.ext ((hK0 t t.2 y (hBε y.2)).1 ?_))
    exact add_eq_left.1 e
  have hTp : (F ∘ Subtype.val) p = (T ∘ Subtype.val) p := by
    show F q = q + (F q - q)
    abel
  refine Carries.intro hv p hFc hFi (μ p) (hμ p) ?_
  exact (homologyAlong.map_eq_iff_of_homotopy spaceClass _ _ hFc hFi hTc hTi hTp H h0 h1 hne
    (μ p)).2 ((carries_spaceClass_translation (F q - q) q).map_eq hv hTc hTi (μ p) (hμ p))

/-- **The dichotomy**: an injective map or its reflection has local degree one. -/
theorem isOrientationPreservingAt_or_reflect (hU : IsOpen U) (hc : ContinuousOn F U)
    (hi : InjOn F U) (hq : q ∈ U) :
    IsOrientationPreservingAt F q ∨ IsOrientationPreservingAt (reflect 3 ∘ F) q := by
  obtain ⟨R, hR, hdet⟩ := exists_reflection_three
  rcases LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg
    (by rw [finrank_euclideanSpace_fin]; norm_num) hU hc hi hq R.toContinuousLinearEquiv
    (lt_of_eq_of_lt hdet (by norm_num)) with h | h
  · exact Or.inl h
  · have e : ⇑R.toContinuousLinearEquiv ∘ F = reflect 3 ∘ F := congrArg (· ∘ F) hR
    exact Or.inr (e ▸ h)

/-- **A transition between two maps which carry the standard classes to one family has local
degree one.** -/
theorem isOrientationPreservingAt_of_carries_comp {X : Type} [TopologicalSpace X]
    {ν : ClassFamily 3 X} {k k' : Space → X} (hU : IsOpen U) (hc : ContinuousOn F U)
    (hi : InjOn F U) (hq : q ∈ U) (hν : ν (k' q) ≠ -ν (k' q))
    (hk : Carries spaceClass ν k (F q)) (hk' : Carries spaceClass ν k' q)
    (he : k ∘ F =ᶠ[𝓝 q] k') : IsOrientationPreservingAt F q := by
  refine (isOrientationPreservingAt_or_reflect hU hc hi hq).resolve_right fun hR => hν ?_
  have h1 := (carries_spaceClass_of_isOrientationPreservingAt hU
    ((continuous_reflect 3).comp_continuousOn hc)
    (fun a ha b hb h => hi ha hb (reflect_injective 3 h)) hq hR).comp
    (carries_spaceClass_reflect _)
  have h2 : Carries spaceClass (-spaceClass) F q :=
    h1.congr (Filter.Eventually.of_forall fun v => reflect_reflect 3 (F v))
  exact hk'.unique ((h2.comp hk.neg).congr he)

end FiniteTypeFoundations

end
