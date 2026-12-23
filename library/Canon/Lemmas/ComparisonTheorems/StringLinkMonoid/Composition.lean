/-
Compositions of string links in a thickened surface are stacks of string links in vertical position.
-/
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.Straighten
import Canon.Lemmas.Clasper.VerticalStringLinkStack

/-!
# Compositions of string links

A composition of two string links is a smooth string link that consists of the two, squeezed into
the lower and the upper half of the thickened surface.  Its arcs are transverse to the middle level,
so that an ambient isotopy makes them vertical near the middle level as well as near the two faces.
On the two halves this isotopy carries the two factors into vertical position, and the composition
becomes their stack.

## Main result

* `ComparisonTheorems.StringLinkMonoid.exists_equivalent_toStringLink_stack`
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

open Clasper

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- Points that lie on an embedded arc and depend continuously on a parameter have continuous
places on the arc. -/
theorem exists_continuous_comp_eq {X T : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace T] {α : unitInterval → X} (hα : Continuous α) (hi : Function.Injective α)
    {β : T → X} (hβ : Continuous β) (h : ∀ t, β t ∈ range α) :
    ∃ θ : T → unitInterval, Continuous θ ∧ ∀ t, α (θ t) = β t := by
  choose θ hθ using h
  refine ⟨θ, (hα.isClosedEmbedding hi).isEmbedding.continuous_iff.2 ?_, hθ⟩
  rwa [show α ∘ θ = β from funext hθ]

/-- The squeezing of the thickened manifold into its lower half is smooth. -/
theorem contMDiff_lowerHalf : ContMDiff (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞
    (lowerHalf : S × unitInterval → S × unitInterval) := by
  refine contMDiff_fst.prodMk (contMDiff_iff_comp_subtypeVal_Icc.2 ⟨?_, ?_⟩)
  · exact ((continuous_subtype_val.comp continuous_snd).div_const 2).subtype_mk _
  · exact (contDiff_id.div_const (2 : ℝ)).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

/-- A smooth function on the line has a smooth inverse near a place where its derivative does not
vanish. -/
theorem exists_local_inverse {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {s : ℝ} (h : deriv g s ≠ 0) :
    ∃ L : ℝ → ℝ, ContDiffAt ℝ ∞ L (g s) ∧ ∀ᶠ r in 𝓝 s, L (g r) = r := by
  have h1 := (hg.differentiable (by simp) s).hasDerivAt.hasFDerivAt_equiv h
  exact ⟨hg.contDiffAt.localInverse h1 (by simp), hg.contDiffAt.to_localInverse h1 (by simp),
    (hg.contDiffAt.hasStrictFDerivAt' h1 (by simp)).eventually_left_inverse⟩

/-- The horizontal parts of the two halves of an arc, with the heights as parameters near the level
`1 / 2`, form a smooth curve. -/
theorem contMDiffOn_joined [T2Space S] [IsManifold I ∞ S] {x : Fin n → S} {γ γ' δ : StringLink I x}
    (h : IsComposition γ γ' δ) (i : Fin n) {φ φ' : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval}
    (h0 : φ 0 = 0) (h0' : φ' 0 = 0) (hφ : ∀ᶠ t in 𝓝 1, (γ.arc i (φ t)).2 = t)
    (hφ' : ∀ᶠ t in 𝓝 0, (γ'.arc i (φ' t)).2 = t) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun z : ℝ =>
      if z ≤ 1 / 2 then (γ.arc i (φ (projIcc 0 1 zero_le_one (2 * z)))).1
      else (γ'.arc i (φ' (projIcc 0 1 zero_le_one (2 * z - 1)))).1) (Icc 0 1) := by
  have hγ : ContMDiff (𝓡∂ 1) (I.prod (𝓡∂ 1)) ∞ fun t => γ.arc i (φ t) :=
    (γ.arc_contMDiff i).comp φ.contMDiff
  have hγ' : ContMDiff (𝓡∂ 1) (I.prod (𝓡∂ 1)) ∞ fun t => γ'.arc i (φ' t) :=
    (γ'.arc_contMDiff i).comp φ'.contMDiff
  have hδ := δ.continuous_arc i
  have hδi : Function.Injective (δ.arc i) := fun _ _ e => (δ.arc_injective e).2
  obtain ⟨θ, hθ, hδθ⟩ := exists_continuous_comp_eq hδ hδi
    (contMDiff_lowerHalf.comp hγ).continuous fun t => by
      rw [h i]
      exact .inl (mem_image_of_mem _ (mem_range_self _))
  obtain ⟨θ', hθ', hδθ'⟩ := exists_continuous_comp_eq hδ hδi
    (β := fun t => upperHalf (γ'.arc i (φ' t))) ((continuous_fst.comp hγ'.continuous).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp hγ'.continuous)).div_const 2).const_add
        (1 / 2) |>.subtype_mk _)) fun t => by
      rw [h i]
      exact .inr (mem_image_of_mem _ (mem_range_self _))
  have e1 : δ.arc i (θ 1) = (x i, ⟨1 / 2, by norm_num, by norm_num⟩) := by
    rw [hδθ, Function.comp_apply, diffeomorph_Icc_apply_one h0, γ.arc_one]
    rfl
  have hs : θ 1 = θ' 0 := hδi (e1.trans (by
    rw [hδθ', h0', γ'.arc_zero]
    exact Prod.ext rfl (Subtype.ext (by simp [upperHalf]))))
  have hs0 : (θ 1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(θ 1).2.1.lt_of_ne' fun h1 => ?_, (θ 1).2.2.lt_of_ne fun h1 => ?_⟩
    · rw [show θ 1 = 0 from Subtype.ext h1, δ.arc_zero] at e1
      simpa using congrArg (fun q : S × unitInterval => (q.2 : ℝ)) e1
    · rw [show θ 1 = 1 from Subtype.ext h1, δ.arc_one] at e1
      have h2 := congrArg (fun q : S × unitInterval => (q.2 : ℝ)) e1
      norm_num at h2
  obtain ⟨G, hG, hGδ⟩ := exists_heights (Published3.ProperLink.isIsotopy_const δ) i
  have hg : ContDiff ℝ ∞ fun s => G (0, s) := hG.comp (contDiff_prodMk_right 0)
  have hgδ : ∀ s : unitInterval, G (0, s) = (δ.arc i s).2 := hGδ 0 (left_mem_Icc.2 zero_le_one)
  have hgθ : ∀ᶠ t in 𝓝 1, G (0, θ t) = t / 2 := by
    filter_upwards [hφ] with t ht
    rw [hgδ, hδθ]
    exact congrArg (fun s : unitInterval => (s : ℝ) / 2) ht
  have hgθ' : ∀ᶠ t in 𝓝 0, G (0, θ' t) = 1 / 2 + t / 2 := by
    filter_upwards [hφ'] with t ht
    rw [hgδ, hδθ']
    exact congrArg (fun s : unitInterval => 1 / 2 + (s : ℝ) / 2) ht
  have hd : deriv (fun s => G (0, s)) (θ 1) ≠ 0 := fun hd => by
    have h1 := contMDiffAt_of_comp_eq (δ.arc_contMDiff i) (contMDiff_lowerHalf.comp hγ)
      (δ.arc_mfderiv_ne_zero i) hθ hδθ 1
    have h2 := mfderiv_comp_subtypeVal_Icc_one (1 : unitInterval)
      (g := fun t => t / 2) (by fun_prop)
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => G (0, s)) (θ 1) = 0 := by
      rw [mfderiv_eq_fderiv]
      exact ContinuousLinearMap.ext_ring ((fderiv_apply_one_eq_deriv).trans hd)
    have h4 : (fun t : unitInterval => (t : ℝ) / 2) =ᶠ[𝓝 1]
        (fun s => G (0, s)) ∘ fun t => (θ t : ℝ) := hgθ.mono fun t ht => ht.symm
    rw [h4.mfderiv_eq, mfderiv_comp (1 : unitInterval)
      (hg.differentiable (by simp) (θ 1)).mdifferentiableAt (h1.mdifferentiableAt (by simp)),
      h3] at h2
    have h5 : deriv (fun t : ℝ => t / 2) (1 : unitInterval) = 1 / 2 := by simp
    have h6 : (0 : ℝ) = 1 / 2 := h2.trans h5
    norm_num at h6
  obtain ⟨L, hL, hLg⟩ := exists_local_inverse hg hd
  have hg1 : G (0, θ 1) = 1 / 2 := hgθ.self_of_nhds
  rw [hg1] at hL
  have hL1 : L (1 / 2) = θ 1 := hg1 ▸ hLg.self_of_nhds
  -- near the level `1 / 2` both halves are read from the arc of `δ`
  have h1 : ∀ᶠ t in 𝓝 1, (γ.arc i (φ t)).1 = (δ.arc i (projIcc 0 1 zero_le_one (L (t / 2)))).1 := by
    filter_upwards [(continuous_subtype_val.comp hθ).continuousAt.eventually hLg, hgθ] with t ht ht'
    rw [← ht', show L (G (0, θ t)) = θ t from ht, projIcc_val, hδθ]
    rfl
  have h2 : ∀ᶠ t in 𝓝 0,
      (γ'.arc i (φ' t)).1 = (δ.arc i (projIcc 0 1 zero_le_one (L (1 / 2 + t / 2)))).1 := by
    rw [hs] at hLg
    filter_upwards [(continuous_subtype_val.comp hθ').continuousAt.eventually hLg, hgθ']
      with t ht ht'
    rw [← ht', show L (G (0, θ' t)) = θ' t from ht, projIcc_val, hδθ']
    rfl
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun z => (δ.arc i (projIcc 0 1 zero_le_one (L z))).1)
      (1 / 2) := by
    rw [← hL1] at hs0
    exact contMDiffAt_fst.comp _ ((δ.arc_contMDiff i).contMDiffAt.comp _ (ContMDiffAt.comp _
      ((contMDiffOn_projIcc _ (Ioo_subset_Icc_self hs0)).contMDiffAt (Icc_mem_nhds hs0.1 hs0.2))
      hL.contMDiffAt))
  have hlow : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun z => (γ.arc i (φ (projIcc 0 1 zero_le_one (2 * z)))).1)
      (Icc 0 (1 / 2)) :=
    (contMDiff_fst.comp hγ).comp_contMDiffOn (contMDiffOn_projIcc.comp
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun z hz =>
        ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hup : ContMDiffOn 𝓘(ℝ, ℝ) I ∞
      (fun z => (γ'.arc i (φ' (projIcc 0 1 zero_le_one (2 * z - 1)))).1) (Icc (1 / 2) 1) :=
    (contMDiff_fst.comp hγ').comp_contMDiffOn (contMDiffOn_projIcc.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.contMDiffOn fun z hz =>
        ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  intro z hz
  rcases lt_trichotomy z (1 / 2) with hz' | rfl | hz'
  · refine ((hlow z ⟨hz.1, hz'.le⟩).mono_of_mem_nhdsWithin (t := Icc 0 1) ?_).congr_of_eventuallyEq
      ?_ (if_pos hz'.le)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz')]
        with w h h'
      exact ⟨h.1, le_of_lt h'⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz')] with w h
      exact if_pos (le_of_lt h)
  · have t1 : Tendsto (fun z : ℝ => projIcc (0 : ℝ) 1 zero_le_one (2 * z)) (𝓝 (1 / 2)) (𝓝 1) :=
      (continuous_projIcc.comp (continuous_const.mul continuous_id)).tendsto' _ _
        (by
          show projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2)) = 1
          rw [mul_one_div_cancel two_ne_zero]
          exact projIcc_right _)
    have t2 : Tendsto (fun z : ℝ => projIcc (0 : ℝ) 1 zero_le_one (2 * z - 1)) (𝓝 (1 / 2)) (𝓝 0) :=
      (continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)).tendsto'
        _ _ (by
          show projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2) - 1) = 0
          rw [mul_one_div_cancel two_ne_zero, sub_self]
          exact projIcc_left _)
    refine (h3.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [t1.eventually h1, t2.eventually h2,
      Icc_mem_nhds (one_half_pos (α := ℝ)) one_half_lt_one] with z hz1 hz2 hz
    split_ifs with hle
    · rw [hz1, coe_projIcc_of_mem ⟨by linarith [hz.1], by linarith⟩,
        mul_div_cancel_left₀ z two_ne_zero]
    · rw [hz2, coe_projIcc_of_mem ⟨by linarith, by linarith [hz.2]⟩,
        show 1 / 2 + (2 * z - 1) / 2 = z by ring]
  · refine ((hup z ⟨hz'.le, hz.2⟩).mono_of_mem_nhdsWithin (t := Icc 0 1) ?_).congr_of_eventuallyEq
      ?_ (if_neg (not_le.2 hz'))
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hz')]
        with w h h'
      exact ⟨le_of_lt h', h.2⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hz')] with w h
      exact if_neg (not_le.2 h)

/-- **Compositions.**  A composition of two string links is equivalent to the link of a stack of two
string links in vertical position whose links are equivalent to the two. -/
theorem exists_equivalent_toStringLink_stack [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {x : Fin n ↪ I.interior S} {γ γ' δ : StringLink I fun i => (x i : S)}
    (h : IsComposition γ γ' δ) : ∃ v v' : VerticalStringLink I x,
      γ.Equivalent v.toStringLink ∧ γ'.Equivalent v'.toStringLink ∧
        δ.Equivalent
          (VerticalStringLink.stack (1 / 2) one_half_pos one_half_lt_one v v').toStringLink := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_diffeomorph_height γ
  obtain ⟨φ', hφ0', hφ'⟩ := exists_diffeomorph_height γ'
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let σ : Fin n → ℝ → S := fun i z => if z ≤ 1 / 2 then (γ.arc i (φ i (P (2 * z)))).1
    else (γ'.arc i (φ' i (P (2 * z - 1)))).1
  have hσs : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (σ i) (Icc 0 1) := fun i =>
    contMDiffOn_joined h i (hφ0 i) (hφ0' i) (hφ i 1 (.inr rfl)) (hφ' i 0 (.inl rfl))
  have hPt : ∀ t : unitInterval, P t = t := projIcc_val zero_le_one
  have hσ : ∀ i (t : unitInterval), σ i (t / 2) = (γ.arc i (φ i t)).1 := fun i t => by
    show (if (t : ℝ) / 2 ≤ 1 / 2 then _ else _) = _
    rw [if_pos (by linarith [t.2.2]), mul_div_cancel₀ _ two_ne_zero, hPt]
  have hσ1 : ∀ i, σ i (1 / 2) = x i := fun i => by
    rw [← Icc.coe_one, hσ, diffeomorph_Icc_apply_one (hφ0 i), γ.arc_one]
  have hσ' : ∀ i (t : unitInterval), σ i (1 / 2 + t / 2) = (γ'.arc i (φ' i t)).1 := fun i t => by
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [← ht, zero_div, add_zero, hσ1, show t = 0 from Subtype.ext ht.symm, hφ0', γ'.arc_zero]
    · show (if 1 / 2 + (t : ℝ) / 2 ≤ 1 / 2 then _ else _) = _
      rw [if_neg (by linarith), show 2 * (1 / 2 + (t : ℝ) / 2) - 1 = t by ring, hPt]
  have hσx : ∀ l ∈ ({0, 1 / 2, 1} : Finset ℝ), ∀ i, σ i l = x i := by
    intro l hl i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · have := hσ i 0
      rwa [Icc.coe_zero, zero_div, hφ0, γ.arc_zero] at this
    · exact hσ1 i
    · have := hσ' i 1
      rwa [Icc.coe_one, add_halves, diffeomorph_Icc_apply_one (hφ0' i), γ'.arc_one] at this
  have hx : Function.Injective fun i => (x i : S) := Subtype.val_injective.comp x.injective
  obtain ⟨A, A', hA, hAL, hAσ⟩ := exists_isLevelIsotopy_finset zero_lt_one hσs (L := {0, 1 / 2, 1})
    (by simp [Set.insert_subset_iff]; norm_num) (fun l hl i => by rw [hσx l hl]; exact (x i).2)
    fun l hl => by simpa only [hσx l hl] using hx
  -- the points near the three levels are carried back
  have key : ∀ (g : ℝ → ℝ), Continuous g → (∀ t : unitInterval, g t ∈ Icc (0 : ℝ) 1) →
      ∀ e : unitInterval, g e ∈ ({0, 1 / 2, 1} : Finset ℝ) →
        ∀ᶠ t : unitInterval in 𝓝 e, ∀ i, A (1, g t, σ i (g t)) = x i := by
    intro g hg hgI e he
    have h1 : Tendsto (fun t : unitInterval => g t) (𝓝 e) (𝓝[Icc (0 : ℝ) 1] (g e)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hg.comp continuous_subtype_val).continuousAt, .of_forall hgI⟩
    filter_upwards [h1.eventually (hAσ _ he)] with t ht i
    rw [ht, hσx _ he]
  obtain ⟨v, hv, hvA⟩ := exists_toStringLink_arc_eq γ
    (hA.comp_level (g := fun z => z / 2) (by fun_prop))
    (fun s i => ⟨hAL _ (by simp) s _, hAL _ (by simp) s _⟩) hφ0 fun i e he => by
      filter_upwards [hφ i e he, key (fun z => z / 2) (by fun_prop)
        (fun t => ⟨by linarith [t.2.1], by linarith [t.2.2]⟩) e
        (by rcases he with rfl | rfl <;> simp)] with t ht ht'
      exact ⟨ht, by rw [← hσ]; exact ht' i⟩
  obtain ⟨v', hv', hvA'⟩ := exists_toStringLink_arc_eq γ'
    (hA.comp_level (g := fun z => 1 / 2 + z / 2) (by fun_prop))
    (fun s i => ⟨hAL _ (by simp) s _, hAL _ (by norm_num) s _⟩) hφ0' fun i e he => by
      filter_upwards [hφ' i e he, key (fun z => 1 / 2 + z / 2) (by fun_prop)
        (fun t => ⟨by linarith [t.2.1], by linarith [t.2.2]⟩) e
        (by rcases he with rfl | rfl <;> norm_num)] with t ht ht'
      exact ⟨ht, by rw [← hσ']; exact ht' i⟩
  obtain ⟨ψ, hψ, hψ0, hψA⟩ := hA.exists_diffeomorph
  have hfix : ∀ s (e : Fin n × Bool), ψ s ((x e.1 : S), if e.2 then 1 else 0) =
      ((x e.1 : S), if e.2 then 1 else 0) := by
    rintro s ⟨i, b⟩
    cases b
    · simp [hψA, hAL]
    · simp [hψA, hAL]
  let δ' : StringLink I fun i => (x i : S) := Published3.ProperLink.moved δ (ψ 1) (hfix 1)
    (fun _ => Published3.ProperLink.IsParamChange.id) δ.toLink fun j => j.elim0
  have hδ' : ∀ i t, δ'.arc i t = ψ 1 (δ.arc i t) := fun _ _ => rfl
  have h1 : δ.Equivalent δ' := ⟨ψ, hψ, hψ0, hfix, fun i => ⟨Diffeomorph.refl _ _ _, rfl, hδ' i⟩,
    fun j => j.elim0⟩
  refine ⟨v, v', hv, hv', h1.trans (Link.equivalent_of_range_arc_eq fun i => ?_)⟩
  have e1 : lowerHalf ∘ v.toStringLink.arc i = (ψ 1 ∘ lowerHalf ∘ γ.arc i) ∘ φ i :=
    funext fun t => by
      simp only [Function.comp_apply, hvA, hψA]
      rfl
  have e2 : upperHalf ∘ v'.toStringLink.arc i = (ψ 1 ∘ upperHalf ∘ γ'.arc i) ∘ φ' i :=
    funext fun t => by
      simp only [Function.comp_apply, hvA', hψA]
      rfl
  rw [VerticalStringLink.isStacking_toStringLink_stack v v' i,
    show δ'.arc i = ψ 1 ∘ δ.arc i from rfl, range_comp, h i, image_union, ← range_comp,
    ← range_comp, ← range_comp, ← range_comp, ← range_comp, ← range_comp, e1, e2]
  exact congrArg₂ (· ∪ ·) ((φ i).surjective.range_comp _) ((φ' i).surjective.range_comp _)

end ComparisonTheorems.StringLinkMonoid
