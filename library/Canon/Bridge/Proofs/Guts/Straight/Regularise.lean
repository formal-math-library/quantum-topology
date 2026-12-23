/-
A change of coordinates in space made smooth near the zeros of a coordinate in a band of levels.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A change of coordinates made smooth on a band of levels

A homeomorphism between open sets of space, smooth with smooth inverse near a closed set `K`,
becomes smooth with smooth inverse at the zeros of the last coordinate which go to levels of
absolute value at most `w`, after a motion with compact support that fixes `K`: these zeros are
treated in blocks of levels of length `w`, first the even ones and then the odd ones, each motion
keeping disjoint bands about the blocks, so that a level moves by less than `3 w`.

Route: `Canon.Smoothing.exists_isIsotopicToIdRel_regular`, applied twice.

## Main results

* `SkeinStructure.Guts.exists_regular_band`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- Euclidean space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Space read as Euclidean space. -/
private def spaceEquiv : (ℂ × ℝ) ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])

/-- A path of levels in disjoint bands stays in one of them. -/
private theorem mem_band_of_path {a b : ℝ} (hab : b < a + 2) {γ : I → ℝ} (hγ : Continuous γ)
    (hmem : ∀ s, ∃ k : ℤ, γ s ∈ Ioo (2 * k + a) (2 * k + b)) (s : I) :
    |γ s - γ 0| < b - a := by
  obtain ⟨k, h0⟩ := hmem 0
  obtain ⟨l, hl⟩ := hmem s
  suffices hkl : l = k by
    subst hkl
    rw [abs_lt]
    constructor <;> linarith [h0.1, h0.2, hl.1, hl.2]
  by_contra hne
  have hmid : ∀ j : ℤ, ∀ r ∈ ({γ 0, γ s} : Set ℝ), ∀ r' ∈ ({γ 0, γ s} : Set ℝ),
      r ≤ 2 * j + b → 2 * j + b ≤ r' → False := fun j r hr r' hr' h h' => by
    obtain ⟨u, hu⟩ : ∃ u, γ u = 2 * j + b := by
      rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
      exacts [⟨0, le_antisymm h h'⟩, intermediate_value_univ 0 s hγ ⟨h, h'⟩,
        intermediate_value_univ s 0 hγ ⟨h, h'⟩, ⟨s, le_antisymm h h'⟩]
    obtain ⟨i, hi⟩ := hmem u
    rw [hu] at hi
    have h1 : j < i := by
      by_contra hle
      have : (i : ℝ) ≤ j := by exact_mod_cast not_lt.1 hle
      linarith [hi.2]
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h1
    linarith [hi.1]
  rcases lt_or_gt_of_ne hne with h | h
  · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact hmid l (γ s) (by simp) (γ 0) (by simp) hl.2.le (by linarith [h0.1])
  · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    exact hmid k (γ 0) (by simp) (γ s) (by simp) h0.2.le (by linarith [hl.1])

/-- **Smooth on a band of levels.** -/
theorem exists_regular_band (g : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)) {L : ℂ × ℝ → ℝ}
    (hL : Continuous L) {w : ℝ} (hw : 0 < w) {K K₀ : Set (ℂ × ℝ)} (hK : IsClosed K)
    (hK₀ : K₀ ⊆ K)
    (hKreg : ∀ p ∈ g.source ∩ K, ∃ R : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), p ∈ R.source ∧
      ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧ EqOn g R R.source)
    (hcpt : IsCompact {p ∈ g.source \ K₀ | p.2 = 0 ∧ |L (g p)| ≤ 8 * w}) :
    ∃ ψ : I → (ℂ × ℝ) ≃ₜ (ℂ × ℝ), Continuous (fun q : I × (ℂ × ℝ) => ψ q.1 q.2) ∧
      ψ 0 = Homeomorph.refl _ ∧
      (∃ S, IsCompact S ∧ S ⊆ g.source ∩ (fun p => L (g p)) ⁻¹' Ioo (-(8 * w)) (8 * w) ∧
        ∀ t, ∀ p ∉ S \ K, ψ t p = p) ∧
      ∀ p ∈ g.source, p.2 = 0 → |L (g (ψ 1 p))| ≤ w →
        ∃ R : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), p ∈ R.source ∧
          ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
          EqOn (g ∘ ψ 1) R R.source := by
  classical
  set e := spaceEquiv
  -- the two open pieces of space
  let Ms : TopologicalSpace.Opens E3 :=
    ⟨e.symm ⁻¹' g.source, g.open_source.preimage e.symm.continuous⟩
  let Ns : TopologicalSpace.Opens E3 :=
    ⟨e.symm ⁻¹' g.target, g.open_target.preimage e.symm.continuous⟩
  let f : Ms ≃ₜ Ns :=
    { toFun := fun x => ⟨e (g (e.symm x)), by
        show e.symm (e _) ∈ g.target
        rw [e.symm_apply_apply]; exact g.map_source x.2⟩
      invFun := fun y => ⟨e (g.symm (e.symm y)), by
        show e.symm (e _) ∈ g.source
        rw [e.symm_apply_apply]; exact g.map_target y.2⟩
      left_inv := fun x => Subtype.ext (by
        show e (g.symm (e.symm (e (g (e.symm (x : E3)))))) = x
        rw [e.symm_apply_apply, g.left_inv x.2, e.apply_symm_apply])
      right_inv := fun y => Subtype.ext (by
        show e (g (e.symm (e (g.symm (e.symm (y : E3)))))) = y
        rw [e.symm_apply_apply, g.right_inv y.2, e.apply_symm_apply])
      continuous_toFun := (e.continuous.comp (g.continuousOn.comp_continuous
        (e.symm.continuous.comp continuous_subtype_val) fun x => x.2)).subtype_mk fun x => by
          show e.symm (e _) ∈ g.target
          rw [e.symm_apply_apply]; exact g.map_source x.2
      continuous_invFun := (e.continuous.comp (g.continuousOn_symm.comp_continuous
        (e.symm.continuous.comp continuous_subtype_val) fun y => y.2)).subtype_mk fun y => by
          show e.symm (e _) ∈ g.source
          rw [e.symm_apply_apply]; exact g.map_target y.2 }
  set ι : Ms → ℂ × ℝ := fun x => e.symm x with hι
  have hιo : IsOpenEmbedding ι :=
    e.symm.toHomeomorph.isOpenEmbedding.comp Ms.isOpen.isOpenEmbedding_subtypeVal
  have hιs : ∀ x, ι x ∈ g.source := fun x => x.2
  have hιr : range ι = g.source := by
    refine Subset.antisymm (range_subset_iff.2 hιs) fun p hp => ?_
    exact ⟨⟨e p, by show e.symm (e p) ∈ g.source; rwa [e.symm_apply_apply]⟩, e.symm_apply_apply p⟩
  -- the level
  set ℓ : Ms → ℝ := fun x => L (g (ι x)) / w with hℓ
  have hℓc : Continuous ℓ :=
    (hL.comp (g.continuousOn.comp_continuous hιo.continuous hιs)).div_const w
  set Γ : Set Ms := ι ⁻¹' {p ∈ g.source \ K₀ | p.2 = 0 ∧ |L (g p)| ≤ 8 * w} with hΓ
  have hΓc : IsCompact Γ := hιo.isInducing.isCompact_preimage' hcpt fun p hp => hιr ▸ hp.1.1
  set K' : Set Ms := ι ⁻¹' K with hK'
  have hK'c : IsClosed K' := hK.preimage hιo.continuous
  have hK'reg : K' ⊆ Canon.Smoothing.regularSet f := fun x hx => by
    obtain ⟨R, hxR, hR, hR', hgR⟩ := hKreg _ ⟨hιs x, hx⟩
    let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
      { toPartialEquiv := ((e.symm.toHomeomorph.toOpenPartialHomeomorph.trans R).trans
          e.toHomeomorph.toOpenPartialHomeomorph).toPartialEquiv
        open_source := OpenPartialHomeomorph.open_source _
        open_target := OpenPartialHomeomorph.open_target _
        contMDiffOn_toFun := ContMDiffOn.congr (contMDiffOn_iff_contDiffOn.2
          (e.contDiff.comp_contDiffOn (hR.comp e.symm.contDiff.contDiffOn
            fun y hy => hy.1.2))) fun y _ => rfl
        contMDiffOn_invFun := ContMDiffOn.congr (contMDiffOn_iff_contDiffOn.2
          (e.contDiff.comp_contDiffOn (hR'.comp e.symm.contDiff.contDiffOn
            fun y hy => hy.2.1))) fun y _ => rfl }
    have hΦ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => e (g (e.symm y))) (x : E3) :=
      ⟨Φ, ⟨⟨trivial, hxR⟩, trivial⟩, fun y hy => congrArg e (hgR hy.1.2)⟩
    exact (Ns.isLocalDiffeomorph_val (f x)).of_comp f.continuous.continuousAt
      (((Ms.isLocalDiffeomorph_val x).comp (K := 𝓡 3) (P := E3) hΦ).congr_of_eventuallyEq
        (Eventually.of_forall fun z => rfl))
  have : LocallyCompactSpace Ms := Ms.isOpen.locallyCompactSpace
  obtain ⟨W, hW, hΓW, hWsrc⟩ := exists_compact_between hΓc isOpen_univ (subset_univ _)
  -- bands of levels
  set band : ℝ → Set Ms := fun a =>
    interior W ∩ ℓ ⁻¹' (⋃ k : Finset.Icc (-3 : ℤ) 2,
      Ioo (2 * (k : ℤ) + a - 1 / 4) (2 * (k : ℤ) + a + 5 / 4)) with hband
  set block : ℝ → Set Ms := fun a =>
    Γ ∩ ℓ ⁻¹' (⋃ k : Finset.Icc (-3 : ℤ) 2,
      Icc (2 * (k : ℤ) + a) (2 * (k : ℤ) + a + 1)) with hblock
  have hbo : ∀ a, IsOpen (band a) := fun a =>
    isOpen_interior.inter ((isOpen_iUnion fun _ => isOpen_Ioo).preimage hℓc)
  have hbc : ∀ a, IsCompact (block a) := fun a =>
    hΓc.inter_right ((isClosed_iUnion_of_finite fun _ => isClosed_Icc).preimage hℓc)
  have hbb : ∀ a, block a ⊆ band a := fun a x hx => by
    refine ⟨hΓW hx.1, ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx.2
    exact mem_iUnion.2 ⟨k, by linarith [hk.1], by linarith [hk.2]⟩
  have hbs : ∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ band a, |ℓ x| < 8 := fun a ha x hx => by
    obtain ⟨⟨k, hk⟩, hk'⟩ := mem_iUnion.1 hx.2
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    have h1' : ((-3 : ℤ) : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) ≤ ((2 : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    rw [abs_lt]
    constructor <;> linarith [hk'.1, hk'.2, ha.1, ha.2]
  -- a motion of one step moves the levels little
  have hkeep : ∀ a : ℝ, ∀ φ : Ms ≃ₜ Ms, Canon.IsIsotopicToIdRel ((band a)ᶜ ∪ K') φ →
      ∀ x, |ℓ (φ x) - ℓ x| < 3 / 2 := fun a φ hφ x => by
    obtain ⟨F, hF, hF0, hF1, hFA⟩ := hφ
    by_cases hx : x ∈ band a
    · have hin : ∀ s, (F (s, x)).2 ∈ band a := fun s => by
        by_contra h
        have h1 : F (s, (F (s, x)).2) = F (s, x) := by
          rw [hFA s _ (.inl h)]
          exact Prod.ext (hF (s, x)).symm rfl
        exact h ((congrArg Prod.snd (F.injective h1)).symm ▸ hx)
      have := mem_band_of_path (a := a - 1 / 4) (b := a + 5 / 4) (by linarith)
        (γ := fun s => ℓ (F (s, x)).2)
        (hℓc.comp (continuous_snd.comp (F.continuous.comp (by fun_prop)))) (fun s => by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hin s).2
          exact ⟨k, by linarith [hk.1], by linarith [hk.2]⟩) 1
      simp only [hF0, hF1] at this
      linarith
    · have : φ x = x := congrArg Prod.snd ((hF1 x).symm.trans (hFA 1 x (.inl hx)))
      rw [this, sub_self, abs_zero]
      norm_num
  -- even blocks, then odd blocks
  obtain ⟨φ₁, hφ₁, -, hreg₁⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f
    (hbc 0) hK'c hK'reg (hbo 0) (hbb 0)
  obtain ⟨φ₂, hφ₂, -, hreg₂⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular (φ₁.trans f)
    (hbc 1) ((hbc 0).isClosed.union hK'c) hreg₁ (hbo 1) (hbb 1)
  have hcov : ∀ x : Ms, (ι x).2 = 0 → |ℓ x| ≤ 4 → x ∈ block 1 ∪ (block 0 ∪ K') := fun x hx0 hx => by
    by_cases hxK : ι x ∈ K₀
    · exact .inr (.inr (hK₀ hxK))
    have hΓx : x ∈ Γ := ⟨⟨hιs x, hxK⟩, hx0, by
      have : |L (g (ι x))| / w ≤ 4 := by rwa [hℓ, abs_div, abs_of_pos hw] at hx
      rw [div_le_iff₀ hw] at this
      linarith⟩
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have hn := Int.floor_le (ℓ x)
    have hn' := Int.lt_floor_add_one (ℓ x)
    have hb1 : (-4 : ℤ) ≤ ⌊ℓ x⌋ := Int.le_floor.2 (by push_cast; exact hx1)
    have hb2 : ⌊ℓ x⌋ ≤ 4 := Int.floor_le_iff.2 (by push_cast; linarith)
    rcases Int.emod_two_eq_zero_or_one ⌊ℓ x⌋ with h | h
    · have he : (⌊ℓ x⌋ : ℝ) = 2 * ((⌊ℓ x⌋ / 2 : ℤ) : ℝ) := by
        exact_mod_cast (show ⌊ℓ x⌋ = 2 * (⌊ℓ x⌋ / 2) by omega)
      refine .inr (.inl ⟨hΓx, mem_iUnion.2 ⟨⟨⌊ℓ x⌋ / 2, Finset.mem_Icc.2 (by omega)⟩, ?_, ?_⟩⟩) <;>
        simp only <;> linarith
    · have he : (⌊ℓ x⌋ : ℝ) = 2 * ((⌊ℓ x⌋ / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (show ⌊ℓ x⌋ = 2 * (⌊ℓ x⌋ / 2) + 1 by omega)
      refine .inl ⟨hΓx, mem_iUnion.2 ⟨⟨⌊ℓ x⌋ / 2, Finset.mem_Icc.2 (by omega)⟩, ?_, ?_⟩⟩ <;>
        simp only <;> linarith
  set S : Set Ms := W ∩ ℓ ⁻¹' Icc (-(31 / 4)) (31 / 4) with hS
  have hSc : IsCompact S := hW.inter_right (isClosed_Icc.preimage hℓc)
  have hbS : ∀ a ∈ Icc (0 : ℝ) 1, band a ⊆ S := fun a ha x hx => by
    refine ⟨interior_subset hx.1, ?_⟩
    obtain ⟨⟨k, hk⟩, hk'⟩ := mem_iUnion.1 hx.2
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    have h1' : ((-3 : ℤ) : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) ≤ ((2 : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    constructor <;> linarith [hk'.1, hk'.2, ha.1, ha.2]
  have hcomp : Canon.IsIsotopicToIdRel (Sᶜ ∪ K') (φ₂.trans φ₁) := by
    refine (hφ₂.mono ?_).trans (hφ₁.mono ?_)
    · rintro x (hx | hx)
      exacts [.inl fun h => hx (hbS 1 ⟨zero_le_one, le_rfl⟩ h), .inr (.inr hx)]
    · rintro x (hx | hx)
      exacts [.inl fun h => hx (hbS 0 ⟨le_rfl, zero_le_one⟩ h), .inr hx]
  -- back in space
  obtain ⟨Ψ, ⟨G, hG, hG0, hG1, hGA⟩, hΨι, -⟩ :=
    hcomp.exists_extend hιo hSc fun x hx => .inl hx
  have hGs : ∀ t p, (G.symm (t, p)).1 = t := fun t p => by
    rw [← hG (G.symm (t, p)), G.apply_symm_apply]
  let ψ : I → (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := fun t =>
    { toFun := fun p => (G (t, p)).2
      invFun := fun p => (G.symm (t, p)).2
      left_inv := fun p => by
        show (G.symm (t, (G (t, p)).2)).2 = p
        rw [show (t, (G (t, p)).2) = G (t, p) from Prod.ext (hG (t, p)).symm rfl,
          G.symm_apply_apply]
      right_inv := fun p => by
        show (G (t, (G.symm (t, p)).2)).2 = p
        rw [show (t, (G.symm (t, p)).2) = G.symm (t, p) from Prod.ext (hGs t p).symm rfl,
          G.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (G.continuous.comp (by fun_prop))
      continuous_invFun := continuous_snd.comp (G.symm.continuous.comp (by fun_prop)) }
  have hψ1 : ∀ p, ψ 1 p = Ψ p := fun p => congrArg Prod.snd (hG1 p)
  refine ⟨ψ, continuous_snd.comp G.continuous,
    Homeomorph.ext fun p => congrArg Prod.snd (hG0 p),
    ⟨ι '' S, hSc.image hιo.continuous, ?_, fun t p hp => ?_⟩, fun p hp hp0 hlev => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hιs x, ?_⟩
    have h1 := hx.2.1
    have h2 := hx.2.2
    simp only [hℓ] at h1 h2
    rw [le_div_iff₀ hw] at h1
    rw [div_le_iff₀ hw] at h2
    exact ⟨by show -(8 * w) < L (g (ι x)); linarith, by show L (g (ι x)) < 8 * w; linarith⟩
  · show (G (t, p)).2 = p
    by_cases hpr : p ∈ ι '' S
    · obtain ⟨x, hx, rfl⟩ := hpr
      rw [hGA t _ (.inr ⟨x, .inr (by_contra fun h => hp ⟨⟨x, hx, rfl⟩, h⟩), rfl⟩)]
    · rw [hGA t p (.inl hpr)]
  · obtain ⟨x, rfl⟩ : p ∈ range ι := hιr ▸ hp
    have hΨx : ψ 1 (ι x) = ι (φ₁ (φ₂ x)) := by rw [hψ1, hΨι]; rfl
    have hℓx : |ℓ x| ≤ 4 := by
      have h1 : |ℓ (φ₁ (φ₂ x)) - ℓ (φ₂ x)| < 3 / 2 :=
        hkeep 0 φ₁ (hφ₁.mono fun y hy => hy) (φ₂ x)
      have h2 : |ℓ (φ₂ x) - ℓ x| < 3 / 2 :=
        hkeep 1 φ₂ (hφ₂.mono fun y hy => hy.imp id .inr) x
      have h3 : |ℓ (φ₁ (φ₂ x))| ≤ 1 := by
        rw [hℓ, abs_div, abs_of_pos hw, div_le_one hw]
        show |L (g (ι (φ₁ (φ₂ x))))| ≤ w
        rwa [← hΨx]
      rw [abs_le] at h3
      rw [abs_lt] at h1 h2
      rw [abs_le]
      constructor <;> linarith
    have hxreg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ₂.trans (φ₁.trans f)) x :=
      hreg₂ (hcov x hp0 hℓx)
    have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : E3 => e (g (ψ 1 (e.symm y)))) x :=
      (Ms.isLocalDiffeomorph_val x).of_comp_right
        ((hxreg.comp (K := 𝓡 3) (P := E3) (Ns.isLocalDiffeomorph_val _)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => by
            show e (g (ψ 1 (ι z))) = ((f (φ₁ (φ₂ z)) : Ns) : E3)
            rw [hψ1, hΨι]
            rfl))
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc
    refine ⟨(e.toHomeomorph.toOpenPartialHomeomorph.trans Φ.toOpenPartialHomeomorph).trans
      e.symm.toHomeomorph.toOpenPartialHomeomorph, ⟨⟨trivial, ?_⟩, trivial⟩, ?_, ?_, ?_⟩
    · show e (e.symm (x : E3)) ∈ Φ.source
      rwa [e.apply_symm_apply]
    · exact (e.symm.contDiff.comp_contDiffOn ((contMDiffOn_iff_contDiffOn.1
        Φ.contMDiffOn_toFun).comp e.contDiff.contDiffOn fun y hy => hy.1.2)).congr fun y _ => rfl
    · exact (e.symm.contDiff.comp_contDiffOn ((contMDiffOn_iff_contDiffOn.1
        Φ.contMDiffOn_invFun).comp e.contDiff.contDiffOn fun y hy => hy.2.1)).congr fun y _ => rfl
    · intro y hy
      show g (ψ 1 y) = e.symm (Φ (e y))
      rw [← hΦ (show e y ∈ Φ.source from hy.1.2)]
      simp

end SkeinStructure.Guts

end
