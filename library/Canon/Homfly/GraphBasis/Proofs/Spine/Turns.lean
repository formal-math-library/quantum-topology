/-
The turns of the inner ribbons of a spine.
-/
import Canon.Homfly.GraphBasis.Proofs.Spine.LocalComplement
import Canon.Homfly.GraphBasis.Proofs.Spine.Push
import Mathlib.Analysis.Complex.Tietze

/-!
# The turns of the inner ribbons

An inner ribbon of a spine has no free end.  A function without zeros on the handlebody turns
once along the ribbon and is one on the coupons and on the other inner ribbons.

## Main results

* `SkeinStructure.GraphBasis.exists_turn`
-/

open Set Function Filter Manifold Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open scoped Manifold ContDiff Real

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The ribbons without free ends. -/
abbrev InnerRibbon (Γ : RibbonGraphB) : Type := {r : Fin Γ.ribbons // ∀ x, ¬Γ.IsFree (r, x)}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
  (T : CobordismGraph W)

/-- An inner ribbon lies in the open cube. -/
theorem strand_mem_inter_openCube (r : InnerRibbon T.diagram.graph) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    T.diagram.strand r.1 s ∈ T.diagram.support ∩ openCube :=
  ⟨Or.inl (mem_iUnion.2 ⟨r.1, s, hs, rfl⟩),
    T.diagram.strand_mem_openCube r.1 s hs fun e he => absurd he (r.2 e)⟩

/-- **The turn of an inner ribbon.** -/
theorem exists_turn
    (h : {x // x ∉ T.support} ≃ₜ
      {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} × Ico (0 : ℝ) 1)
    (hne : T.nhd.Nonempty) (r : InnerRibbon T.diagram.graph) :
    ∃ f : C(W.carrier, ℂ), (∀ x, f x ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, f (T.chart hne (T.diagram.strand r.1 s)) =
        Complex.exp (2 * π * Complex.I * s)) ∧
      (∀ r' : InnerRibbon T.diagram.graph, r' ≠ r → ∀ s ∈ Icc (0 : ℝ) 1,
        f (T.chart hne (T.diagram.strand r'.1 s)) = 1) ∧
      ∀ c, ∀ q ∈ unitSquare, f (T.chart hne (T.diagram.plaque c q)) = 1 := by
  classical
  let p : ℝ → W.carrier := fun s => T.chart hne (T.diagram.strand r.1 s)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, T.diagram.strand r.1 s ∈ T.diagram.support ∩ openCube :=
    fun s hs =>
    strand_mem_inter_openCube T r hs
  have hp : ContinuousOn p (Icc 0 1) := (T.contMDiffOn_chart hne).continuousOn.comp
    (T.diagram.strand_contDiff r.1).continuous.continuousOn fun s hs =>
      T.support_subset_nhd (hmem s hs)
  have hpinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, p s = p s' →
      Complex.exp (2 * π * Complex.I * s) = Complex.exp (2 * π * Complex.I * s') := by
    intro s hs s' hs' e
    rcases (T.diagram.strand_injective r.1 r.1 s s' hs hs' (T.injOn_chart hne
      (T.support_subset_nhd (hmem s hs)) (T.support_subset_nhd (hmem s' hs')) e)).2 with
      h | ⟨-, h⟩
    · rw [h]
    refine Complex.exp_eq_exp_iff_exists_int.2 ?_
    rcases abs_eq zero_le_one |>.1 h with h | h
    · exact ⟨1, by rw [show s = s' + 1 by linarith]; push_cast; ring⟩
    · exact ⟨-1, by rw [show s' = s + 1 by linarith]; push_cast; ring⟩
  set K := p '' Icc 0 1 with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn hp).isClosed
  let ψ : W.carrier → ℂ := fun x =>
    if hx : x ∈ K then Complex.exp (2 * π * Complex.I * (hx.choose : ℝ)) else 1
  have hψp : ∀ s ∈ Icc (0 : ℝ) 1, ψ (p s) = Complex.exp (2 * π * Complex.I * s) := fun s hs => by
    have h : p s ∈ K := mem_image_of_mem p hs
    simp only [ψ, dif_pos h]
    exact hpinj _ h.choose_spec.1 s hs h.choose_spec.2
  have hψK : ContinuousOn ψ K := by
    refine continuousOn_iff_isClosed.2 fun A hA => ⟨p '' (Icc 0 1 ∩
      (fun s : ℝ => Complex.exp (2 * π * Complex.I * s)) ⁻¹' A), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_right (hA.preimage (by fun_prop))).image_of_continuousOn
        (hp.mono inter_subset_left)).isClosed
    · refine Subset.antisymm ?_ ?_
      · rintro x ⟨hx, s, hs, rfl⟩
        exact ⟨⟨s, ⟨hs, show Complex.exp _ ∈ A from (hψp s hs) ▸ hx⟩, rfl⟩, s, hs, rfl⟩
      · rintro x ⟨⟨s, ⟨hs, hsA⟩, rfl⟩, hx⟩
        exact ⟨show ψ (p s) ∈ A from (hψp s hs).symm ▸ hsA, hx⟩
  -- near an inner point of the ribbon the spine is the ribbon
  have hnear : ∀ s ∈ Ioo (0 : ℝ) 1, p s ∉ closure (T.support \ K) := by
    intro s hs hcl
    set rest : Set (ℝ × ℝ × ℝ) := (⋃ r' : {r' // r' ≠ r.1}, T.diagram.strand r'.1 '' Icc 0 1) ∪
      (⋃ c, T.diagram.plaque c '' unitSquare) with hrest
    have hrc : IsClosed rest := (isClosed_iUnion_of_finite fun r' : {r' // r' ≠ r.1} =>
      (isCompact_Icc.image (T.diagram.strand_contDiff r'.1).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun c =>
        ((isCompact_Icc.prod isCompact_Icc).image
          (T.diagram.plaque_contDiff c).continuous).isClosed)
    have hV : IsOpen ((T.nhd ∩ openCube) \ rest) :=
      (T.isOpen_nhd.inter isOpen_openCube).sdiff hrc
    have hsV : T.diagram.strand r.1 s ∈ (T.nhd ∩ openCube) \ rest := by
      refine ⟨⟨T.support_subset_nhd (hmem s (Ioo_subset_Icc_self hs)),
        (hmem s (Ioo_subset_Icc_self hs)).2⟩, ?_⟩
      rintro (h | h)
      · obtain ⟨⟨r', hr'⟩, s', hs', e⟩ := mem_iUnion.1 h
        exact hr' (T.diagram.strand_injective _ _ s' s hs' (Ioo_subset_Icc_self hs) e).1
      · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 h
        obtain ⟨x, -, -, hx, -⟩ := T.diagram.strand_plaque r.1 c s q
          (Ioo_subset_Icc_self hs) hq e.symm
        cases x <;> simp [level] at hx <;> linarith [hs.1, hs.2]
    obtain ⟨x, ⟨w, hw, rfl⟩, hxG, hxK⟩ := mem_closure_iff.1 hcl _
      (isOpen_chart_image T hne hV fun w hw => hw.1.1) ⟨_, hsV, rfl⟩
    rcases (chart_mem_support_iff T hne hw.1.1 hw.1.2).1 hxG with h | h
    · obtain ⟨r', s', hs', rfl⟩ := mem_iUnion.1 h
      by_cases hr : r' = r.1
      · exact hxK ⟨s', hs', by rw [hr]⟩
      · exact hw.2 (Or.inl (mem_iUnion.2 ⟨⟨r', hr⟩, s', hs', rfl⟩))
    · exact hw.2 (Or.inr h)
  have hone : ∀ x ∈ closure (T.support \ K), ψ x = 1 := by
    intro x hx
    by_cases hxK : x ∈ K
    · obtain ⟨s, hs, rfl⟩ := hxK
      rw [hψp s hs]
      by_contra h1
      refine hnear s ⟨hs.1.lt_of_ne fun h => h1 ?_, hs.2.lt_of_ne fun h => h1 ?_⟩ hx
      · rw [← h]; simp
      · rw [h]; simp [Complex.exp_two_pi_mul_I]
    · simp [ψ, hxK]
  have hψG : ContinuousOn ψ T.support := ((hψK.union_of_isClosed
    (continuousOn_const.congr hone) hKc isClosed_closure).mono fun x hx => by
      by_cases h : x ∈ K
      exacts [Or.inl h, Or.inr (subset_closure ⟨hx, h⟩)])
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq T.isClosed_support
    ⟨T.support.domRestrict ψ, hψG.domRestrict⟩
  have hFψ : ∀ x ∈ T.support, F x = ψ x := fun x hx =>
    DFunLike.congr_fun hF ⟨x, hx⟩
  obtain ⟨g, hg, hgid⟩ := exists_push_of_product T.isClosed_support
    (S.finite_marks.image MarkedPoint.pt).isClosed h
    (isOpen_compl_singleton.preimage F.continuous) fun x hx => by
      show F x ≠ 0
      rw [hFψ x hx]
      simp only [ψ]
      split_ifs <;> simp [Complex.exp_ne_zero]
  have hval : ∀ z ∈ T.diagram.support ∩ openCube, F (g (T.chart hne z)) =
      ψ (T.chart hne z) := fun z hz => by
    have hG := (chart_mem_support_iff T hne (T.support_subset_nhd hz) hz.2).2 hz.1
    rw [hgid.self_of_nhdsSet _ hG, hFψ _ hG]
  refine ⟨F.comp g, fun x => hg (mem_range_self x), fun s hs => ?_, fun r' hr s hs => ?_,
    fun c q hq => ?_⟩
  · exact (hval _ (hmem s hs)).trans (hψp s hs)
  · refine (hval _ (strand_mem_inter_openCube T r' hs)).trans (dif_neg ?_)
    rintro ⟨s', hs', e⟩
    exact hr (Subtype.ext (T.diagram.strand_injective r.1 r'.1 s' s hs' hs (T.injOn_chart hne
      (T.support_subset_nhd (hmem s' hs'))
      (T.support_subset_nhd (strand_mem_inter_openCube T r' hs)) e)).1.symm)
  · have hz : T.diagram.plaque c q ∈ T.diagram.support ∩ openCube :=
      ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩), T.diagram.plaque_mem_openCube c q hq⟩
    refine (hval _ hz).trans ?_
    by_cases hK' : T.chart hne (T.diagram.plaque c q) ∈ K
    · obtain ⟨s, hs, e⟩ := hK'
      rw [← e, hψp s hs]
      obtain ⟨x, -, -, hx, -⟩ := T.diagram.strand_plaque r.1 c s q hs hq (T.injOn_chart hne
        (T.support_subset_nhd (hmem s hs)) (T.support_subset_nhd hz) e)
      cases x <;> simp only [level, hx] <;> simp [Complex.exp_two_pi_mul_I]
    · simp [ψ, hK']

end SkeinStructure.GraphBasis

end
