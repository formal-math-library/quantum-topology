/-
Seam covers of open subsets.
-/
import Canon.Lemmas.SpinTQFT.Rigid.Gluing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.LocalAtTarget

/-!
# Seam covers of open subsets

An open subset that contains the seam of a seam cover, as the complement of a link in the
interiors of the pieces, has a seam cover: the bicollar is squeezed into the subset.

## Main results

* `Manifold.isLocalDiffeomorph_arctanMap`: the squeeze of a tube.
* `Manifold.IsSeamCover.exists_restrict`: the seam cover of the open subset.
-/

open Set Function Filter Topology Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type v} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {M₁ : Type v} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I 1 M₁]
  {M₂ : Type v} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I 1 M₂]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type u} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type v} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

omit [IsManifold J 1 N] in
/-- The squeeze `(t, y) ↦ (δ arctan t, y)` of a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_arctanMap {δ : ℝ} (hδ : 0 < δ) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) 1
      (fun z : ℝ × N => (δ * Real.arctan z.1, z.2)) := by
  intro z
  let T : Set (ℝ × N) := Ioo (-(δ * (Real.pi / 2))) (δ * (Real.pi / 2)) ×ˢ univ
  have hdiv : ∀ s ∈ Ioo (-(δ * (Real.pi / 2))) (δ * (Real.pi / 2)),
      s / δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun s hs =>
    ⟨by rw [lt_div_iff₀ hδ]; linarith [hs.1], by rw [div_lt_iff₀ hδ]; linarith [hs.2]⟩
  refine ⟨{ toFun := fun z => (δ * Real.arctan z.1, z.2)
            invFun := fun w => (Real.tan (w.1 / δ), w.2)
            source := univ
            target := T
            map_source' := fun w _ => ?_
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun w _ => ?_
            right_inv' := fun w hw => ?_
            open_source := isOpen_univ
            open_target := isOpen_Ioo.prod isOpen_univ
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, mem_univ _, fun _ _ => rfl⟩
  · obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo w.1
    exact ⟨⟨by nlinarith, by nlinarith⟩, mem_univ _⟩
  · simp [mul_div_cancel_left₀ _ hδ.ne', Real.tan_arctan]
  · obtain ⟨h1, h2⟩ := hdiv _ hw.1
    simp only [Real.arctan_tan h1 h2, mul_div_cancel₀ _ hδ.ne']
  · exact (((contDiff_const.mul Real.contDiff_arctan).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn
  · intro w hw
    have hcos : Real.cos (w.1 / δ) ≠ 0 := (Real.cos_pos_of_mem_Ioo (hdiv _ hw.1)).ne'
    have h1 : ContDiffAt ℝ 1 (fun s : ℝ => Real.tan (s / δ)) w.1 :=
      (Real.contDiffAt_tan.2 hcos).comp (f := fun s : ℝ => s / δ) w.1
        (contDiffAt_id.div_const δ)
    exact ((h1.contMDiffAt.comp w contMDiffAt_fst).prodMk contMDiffAt_snd).contMDiffWithinAt

omit [IsManifold I 1 X] [IsManifold J 1 N] in
/-- A map into an open subset is a local diffeomorphism if its composite with the inclusion
is one. -/
theorem isLocalDiffeomorph_of_subtype_val_comp {U : Opens X} {f : ℝ × N → U}
    (hf : Continuous f)
    (h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I 1 fun z => (f z : X)) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I 1 f := by
  intro z
  have hi := isLocalDiffeomorph_subtype_val (I := I) (n := 1) U (f z)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp I U (h z) (g := hi.localInverse)
      hi.localInverse_isLocalDiffeomorphAt) ?_
  exact (hi.localInverse_eventuallyEq_left.comp_tendsto hf.continuousAt).mono fun w hw => hw

omit [IsManifold I 1 X] in
/-- A map into an open subset is continuously differentiable if its composite with the inclusion
is. -/
theorem contMDiff_of_subtype_val_comp {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    {U : Opens X} {f : M → U} (hf : Continuous f) (h : ContMDiff I I 1 fun z => (f z : X)) :
    ContMDiff I I 1 f := by
  intro z
  have hi := isLocalDiffeomorph_subtype_val (I := I) (n := 1) U (f z)
  refine (ContMDiffAt.comp z hi.localInverse_contMDiffAt (h z)).congr_of_eventuallyEq ?_
  exact (hi.localInverse_eventuallyEq_left.comp_tendsto hf.continuousAt).mono fun w hw => hw.symm

namespace IsSeamCover

variable {o : Orientation I X} {o₁ : Orientation I M₁} {o₂ : Orientation I M₂}
  {oT : Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N)} {e₁ : M₁ → X} {e₂ : M₂ → X} {β : ℝ × N → X}

/-- The map of the part of a piece over an open subset into the subset. -/
abbrev restrictMap {M : Type v} [TopologicalSpace M] {e : M → X} (he : Continuous e)
    (U : Opens X) : (⟨e ⁻¹' U, U.isOpen.preimage he⟩ : Opens M) → U :=
  fun x => ⟨e x.1, x.2⟩

/-- **An open subset that contains the seam has a seam cover**, with the same seam. -/
theorem exists_restrict [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompactSpace N]
    (h : IsSeamCover o o₁ o₂ oT e₁ e₂ β) (U : Opens X) (hU : ∀ y, β (0, y) ∈ U) :
    ∃ (oT' : Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N)) (β' : ℝ × N → U),
      IsSeamCover (o.restrictOpens U)
        (o₁.restrictOpens ⟨e₁ ⁻¹' U, U.isOpen.preimage h.contMDiff₁.continuous⟩)
        (o₂.restrictOpens ⟨e₂ ⁻¹' U, U.isOpen.preimage h.contMDiff₂.continuous⟩) oT'
        (restrictMap h.contMDiff₁.continuous U) (restrictMap h.contMDiff₂.continuous U) β' ∧
      ∀ y, (β' (0, y) : X) = β (0, y) := by
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (U.isOpen.preimage h.isOpenEmbedding.continuous) (s := {(0 : ℝ)}) (t := (univ : Set N))
    (fun z hz => by
      obtain ⟨t, y⟩ := z
      obtain ⟨rfl, -⟩ := hz
      exact hU y)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0 rfl)
  set δ : ℝ := ε / 2 with hδd
  have hδ : 0 < δ := half_pos hε
  let σ : ℝ × N → ℝ × N := fun z => (δ * Real.arctan z.1, z.2)
  have hσ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) 1 σ :=
    isLocalDiffeomorph_arctanMap hδ
  have hmem : ∀ z, β (σ z) ∈ U := fun z => by
    refine huv ⟨hεu ?_, hv (mem_univ _)⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    have h1 : |Real.arctan z.1| < 2 := abs_lt.2
      ⟨by linarith [(Real.arctan_mem_Ioo z.1).1, Real.pi_lt_four],
        by linarith [(Real.arctan_mem_Ioo z.1).2, Real.pi_lt_four]⟩
    calc δ * |Real.arctan z.1| < δ * 2 := by gcongr
      _ = ε := by rw [hδd]; ring
  let β' : ℝ × N → U := fun z => ⟨β (σ z), hmem z⟩
  have hc : Continuous β' :=
    (h.isOpenEmbedding.continuous.comp hσ.contMDiff.continuous).subtype_mk _
  have hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I 1 β' :=
    isLocalDiffeomorph_of_subtype_val_comp hc fun z =>
      IsLocalDiffeomorphAt.comp I X (hσ z) (h.isLocalDiffeomorph (σ z))
  have hinj : Injective β' := fun z w hzw => by
    have h1 := h.isOpenEmbedding.injective (congrArg Subtype.val hzw)
    simp only [σ, Prod.mk.injEq] at h1
    exact Prod.ext (Real.arctan_injective (mul_left_cancel₀ hδ.ne' h1.1)) h1.2
  have hbij : ∀ z, Bijective (mfderiv (𝓘(ℝ, ℝ).prod J) I β' z) := fun z =>
    ((hd z).mfderivToContinuousLinearEquiv one_ne_zero).bijective
  obtain ⟨oT', hoT', -⟩ := Orientation.existsUnique_preserves (o.restrictOpens U) hd.contMDiff hbij
  have h0' : ∀ y, (β' (0, y) : X) = β (0, y) := fun y => by simp [β', σ]
  have hcd : ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace H M] {e : M → X}
      (he : ContMDiff I I 1 e), ContMDiff I I 1 (restrictMap he.continuous U) := by
    intro M _ _ e he
    exact contMDiff_of_subtype_val_comp ((he.continuous.comp continuous_subtype_val).subtype_mk _)
      (he.comp contMDiff_subtype_val)
  refine ⟨oT', β', ⟨?_, ?_, hcd h.contMDiff₁, hcd h.contMDiff₂,
    (U : Set X).restrictPreimage_isClosedEmbedding h.isClosedEmbedding₁, (U : Set X).restrictPreimage_isClosedEmbedding h.isClosedEmbedding₂, ?_, ?_,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj hd.isOpenMap, hd, hoT', ?_, ?_⟩, h0'⟩
  · exact Orientation.preserves_restrictOpens_of_comp (fun _ => rfl)
      ((hcd h.contMDiff₁).mdifferentiable one_ne_zero)
      (fun x _ => h.contMDiff₁.mdifferentiable one_ne_zero x) fun x _ => h.preserves₁ x
  · exact Orientation.preserves_restrictOpens_of_comp (fun _ => rfl)
      ((hcd h.contMDiff₂).mdifferentiable one_ne_zero)
      (fun x _ => h.contMDiff₂.mdifferentiable one_ne_zero x) fun x _ => h.preserves₂ x
  · refine eq_univ_of_forall fun x => ?_
    rcases (h.cover.symm ▸ mem_univ x.1 : x.1 ∈ range e₁ ∪ range e₂) with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨⟨a, by show e₁ a ∈ U; rw [ha]; exact x.2⟩, Subtype.ext ha⟩
    · exact Or.inr ⟨⟨a, by show e₂ a ∈ U; rw [ha]; exact x.2⟩, Subtype.ext ha⟩
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      obtain ⟨y, hy⟩ := h.inter.subset (show e₁ a.1 ∈ range e₁ ∩ range e₂ from
        ⟨⟨a.1, rfl⟩, ⟨b.1, congrArg Subtype.val hb⟩⟩)
      exact ⟨y, Subtype.ext ((h0' y).trans hy)⟩
    · rintro x ⟨y, rfl⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h.inter.symm.subset (show β (0, y) ∈ _ from ⟨y, rfl⟩)
      exact ⟨⟨⟨a, by show e₁ a ∈ U; rw [ha]; exact hU y⟩, Subtype.ext (ha.trans (h0' y).symm)⟩,
        ⟨⟨b, by show e₂ b ∈ U; rw [hb]; exact hU y⟩, Subtype.ext (hb.trans (h0' y).symm)⟩⟩
  · intro t y ht
    obtain ⟨a, ha⟩ := h.nonpos (δ * Real.arctan t) y
      (mul_nonpos_of_nonneg_of_nonpos hδ.le (Real.arctan_le_zero.2 ht))
    exact ⟨⟨a, by show e₁ a ∈ U; rw [ha]; exact hmem (t, y)⟩, Subtype.ext ha⟩
  · intro t y ht
    obtain ⟨a, ha⟩ := h.nonneg (δ * Real.arctan t) y (mul_nonneg hδ.le (Real.arctan_nonneg.2 ht))
    exact ⟨⟨a, by show e₂ a ∈ U; rw [ha]; exact hmem (t, y)⟩, Subtype.ext ha⟩

end IsSeamCover

end Manifold
