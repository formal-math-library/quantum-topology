/-
Layers with free groups below are reduced or have complete systems.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Waldhausen.Descent

/-!
# The induction on the weight

A layer with free groups below whose first boundary injects in the lower part and outside but not
in the layer has a reducing band or a complete system with a compressing band below off its rims.
This is proved by induction on the weight of the surface, through a minimal pair of systems.

## Main results

* `WaldhausenSphere.SystemPair.hasCompleteSystem_of_not_exists_band`
* `WaldhausenSphere.resolves`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {h f₀ : N → ℝ}

/-- A side with free groups below a surface with an essential loop has a compressing band. -/
theorem exists_band_of_free_nonpos (o : Manifold.Orientation (𝓡 3) N)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hfree : ∀ x : {x // h x ≤ 0}, IsFreeGroup (FundamentalGroup {x // h x ≤ 0} x))
    (hloop : ∃ γ : C(Circle, {x // h x = 0}), ¬ γ.Nullhomotopic) :
    ∃ d : Band h, d.IsEssential ∧ d.IsNullIn {x | h x ≤ 0} := by
  obtain ⟨γ, hγ⟩ := hloop
  let i : C({x // -h x = 0}, {x // h x = 0}) :=
    ⟨fun x => ⟨x.1, neg_eq_zero.1 x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let γ' : C(Circle, {x // -h x = 0}) :=
    ⟨fun u => ⟨(γ u).1, neg_eq_zero.2 (γ u).2⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  obtain ⟨b, hb, hbn⟩ := exists_band_of_free o.toOther hh.neg (regular_neg hreg)
    (isFreeGroup_congr (fun x => neg_nonneg) hfree) ⟨γ', fun hn => hγ (hn.comp_right i)⟩
  obtain ⟨d, hd, hde⟩ := b.exists_congr_zeros (h' := h) fun x => neg_eq_zero
  exact ⟨d, hde.1 hb, (SpansIn.congr hbn hd.symm).mono fun x (hx : 0 ≤ -h x) => neg_nonneg.1 hx⟩

/-- If no thinning of the first system of a pair leaves a compressing band above, that system is
complete. -/
theorem SystemPair.hasCompleteSystem_of_not_exists_band (hl : IsLayer f₀ h fun _ => 1)
    (P : SystemPair f₀ h)
    (hA : ¬ ∃ (τ : Fin P.left.card → ℝ) (hτ : ∀ i, 0 < τ i)
      (hle : ∀ i, τ i ≤ P.left.height i) (g₁ : N → ℝ),
      (P.left.withHeights τ hτ hle).IsCut g₁ ∧
        ∃ a₁ : Band g₁, a₁.IsEssential ∧ a₁.IsNullIn (lower f₀ g₁)) :
    HasCompleteSystem f₀ h := by
  obtain ⟨e, he, hen, hec⟩ := P.exists_essential_rimBand hl.contMDiff hl.regular
  refine ⟨P.left, P.left_subset, fun a had han => ?_, e, he,
    hen.mono P.right_discs_subset, P.disjoint_rims.symm.mono_left hec⟩
  obtain ⟨τ, hτ, hle, hsub⟩ := P.left.exists_withHeights_subset (W := a.coreᶜ)
    a.isCompact_core.isClosed.isOpen_compl fun x hx hxa => by
      rcases P.left.mem_rims_or_pos hx with hr | hp
      · exact disjoint_left.1 had hxa hr
      · exact hp.ne' (a.core_subset hxa)
  set D := P.left.withHeights τ hτ hle
  have haD : Disjoint a.core D.slabs := disjoint_left.2 fun x hx hxs => hsub hxs hx
  have hDsub : D.slabs ⊆ {x | f₀ x < 0} :=
    (P.left.slabs_withHeights_subset (hle := hle)).trans P.left_subset
  obtain ⟨g₁, hg₁⟩ := D.exists_isCut hl.contMDiff hl.regular
  obtain ⟨F, hF, hFA, hFa⟩ := han
  have hbd : ∀ z, ‖z‖ = 1 → h (F z) = 0 ∧ F z ∉ D.slabs := fun z hz => by
    rw [hFa (mem_sphere_zero_iff_norm.2 hz)]
    exact ⟨a.map_eq_zero z (Band.norm_mem hz),
      disjoint_left.1 haD (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz))⟩
  obtain ⟨F', hF', hF'A, hF'F⟩ := D.exists_disc_lower hl.contMDiff₀ hl.regular₀ hl.pos_of_nonneg₀
    hl.contMDiff hl.regular hDsub hg₁ hF hFA hbd
  obtain ⟨a₁, ha₁⟩ := exists_band_off (h' := g₁) (isClosed_iUnion_of_finite D.isClosed_slab)
    (fun x hx => (hg₁.eq_zero_iff x hx).2) a haD
  have ha₁n : a₁.IsNullIn {x | g₁ x = 0} := by
    by_contra hn'
    exact hA ⟨τ, hτ, hle, g₁, hg₁, a₁, a₁.isEssential_iff.2 hn', F', hF', hF'A, fun z hz =>
      ((hF'F z (mem_sphere_zero_iff_norm.1 hz)).trans (hFa hz)).trans (ha₁ hz).symm⟩
  rw [hg₁.zeros_eq] at ha₁n
  obtain ⟨κ, hκ, hκm, hκid⟩ := D.exists_collapseCaps hl.contMDiff.continuous
  refine ha₁n.of_map hκ hκm fun z hz => (hκid ?_).trans (ha₁ hz)
  refine ⟨?_, ha₁ hz ▸ disjoint_left.1 haD (mem_image_of_mem _ hz)⟩
  rw [← hg₁.zeros_eq]
  exact a₁.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))

/-- A layer with free groups below is reduced or has a complete system. -/
theorem resolves (o : Manifold.Orientation (𝓡 3) N) (f₀ h : N → ℝ) : Resolves f₀ h := by
  induction hn : (DiscSystem.empty h).weight using Nat.strong_induction_on generalizing f₀ h with
  | _ n ih =>
  intro hl hfree h0 hout hno
  have hopen : IsOpen {x | f₀ x < 0} := isOpen_lt hl.contMDiff₀.continuous continuous_const
  have hsubU : {x | f₀ x < 0} ⊆ body f₀ fun _ => 1 := fun x hx => ⟨le_of_lt hx, zero_le_one⟩
  -- the surface has an essential loop
  have hess : ∃ γ : C(Circle, {x // h x = 0}), ¬ γ.Nullhomotopic := by
    by_contra! hall
    refine hno fun F γ hF hFA hγF => ?_
    obtain ⟨F', hF', hF'A, hF'F⟩ := exists_disc_nonneg (U := body f₀ fun _ => 1) hl.contMDiff
      hl.regular (fun x hx => mem_interior.2 ⟨_, hsubU, hopen,
        not_le.1 fun hle => (hl.pos_of_nonneg₀ x hle).ne' hx⟩)
      (fun _ γ' _ _ _ => hall γ') (fun _ γ' _ _ _ => hall γ') hF hFA fun z hz => by
        show 0 ≤ h (F z)
        rw [← hγF ⟨z, hz⟩]
        exact (hl.pos_of_nonneg₀ _ (γ ⟨z, hz⟩).2.ge).le
    exact h0 F' γ hF' (fun z hz => ⟨(hF'A hz).1.1, (hF'A hz).2⟩) fun u =>
      (hγF u).trans (hF'F u.2).symm
  obtain ⟨d, hde, hdn⟩ := exists_band_of_free_nonpos o hl.contMDiff hl.regular hfree hess
  by_cases hpair : Nonempty (SystemPair f₀ h)
  swap
  · -- without a pair no band compresses above
    refine Or.inr ⟨DiscSystem.empty h, by simp [DiscSystem.slabs_empty], fun a _ ha => ?_,
      d, hde, hdn, by simp [DiscSystem.rims_empty]⟩
    by_contra hn'
    refine hno (injectsIn_body hl (fun hp => hpair (SystemPair.nonempty_of_hasPair hl hp))
      ⟨a, a.isEssential_iff.2 fun hz => hn' (hz.mono subset_union_left), ha⟩
      ⟨d, hde, hdn.mono fun x hx => ⟨hx, zero_le_one⟩⟩ h0)
  obtain ⟨P₀, hP₀⟩ := SystemPair.exists_isMinimal hpair
  obtain ⟨P, hP, hPd⟩ := SystemPair.exists_thin hP₀
  by_cases hA : ∃ (τ : Fin P.left.card → ℝ) (hτ : ∀ i, 0 < τ i)
      (hle : ∀ i, τ i ≤ P.left.height i) (g₁ : N → ℝ),
      (P.left.withHeights τ hτ hle).IsCut g₁ ∧
        ∃ a₁ : Band g₁, a₁.IsEssential ∧ a₁.IsNullIn (lower f₀ g₁)
  · obtain ⟨τ, hτ, hle, g₁, hg₁, a₁, ha₁, ha₁n⟩ := hA
    set Q := P.thinLeft τ hτ hle
    have hQd : Disjoint Q.left.slabs Q.right.slabs :=
      hPd.mono_left (P.left.slabs_withHeights_subset (hle := hle))
    have hQ : Q.IsMinimal := hP.thinLeft τ hτ hle
    obtain ⟨C, rfl⟩ := Q.exists_pairCut hl.contMDiff hl.regular hQd hg₁
    obtain ⟨e, he, hen, hec⟩ := Q.exists_essential_rimBand hl.contMDiff hl.regular
    rcases C.reducesIn_or_essential hl e he hen hec with hred | ⟨e₁, he₁, he₁n, -⟩
    · exact Or.inl hred
    obtain ⟨hf, hg⟩ := C.injectsIn_body_cut o hl hQ h0 a₁ ha₁ ha₁n e₁ he₁ he₁n
    refine Or.inl (C.reducesIn_of_resolves o hl hQ hfree
      (fun f₁ h₁ hw => ih _ (hn ▸ hw) f₁ h₁ rfl) (C.injectsIn_nonneg hl hf hg hout) fun hin => ?_)
    refine hno fun F γ hF hFA hγF => ?_
    obtain ⟨F', hF', hF'A, hF'F⟩ := exists_disc_nonneg (U := body f₀ fun _ => 1)
      C.isCut_left'.contMDiff C.isCut_left'.regular (fun x hx => mem_interior.2 ⟨_, hsubU, hopen,
        not_le.1 fun hle => (C.pos_of_nonneg hl hle).2.ne' hx⟩)
      (hin.mono inter_subset_right) (hg.mono fun x hx => ⟨hx.1.1, hx.2⟩) hF hFA fun z hz => by
        show 0 ≤ C.g (F z)
        rw [← hγF ⟨z, hz⟩]
        exact (C.pos_of_nonneg hl (γ ⟨z, hz⟩).2.ge).2.le
    exact hf F' γ hF' (fun z hz => ⟨(hF'A hz).1.1, (hF'A hz).2⟩) fun u =>
      (hγF u).trans (hF'F u.2).symm
  exact Or.inr (P.hasCompleteSystem_of_not_exists_band hl hA)

end WaldhausenSphere
