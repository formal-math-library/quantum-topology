/-
An annular slab and a smooth surgered surface from a smooth annulus over a cut.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Ends
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Injective
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Shift
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LocalDefining

/-!
# Smooth annular surgery

Let a smooth annulus lie over a level `c` of the cut function of a frame, one rim in the parallel
of the surface at the slab level of value `c` and off the collar, the other off the slab. Shifted
down the collar it is an annular slab of the parallel surface, and the height of the new annuli
can be chosen so that the surgered surface is smooth and two-sided.

Route: the band of the annulus is pulled back by the shift of the collar that takes the boundary to
the height of `c`; the new annuli are the zeros of `flatProfile (H / δ) - compressionProfile (G /
ε)`, with `H` the slab factor less `c`, as for the compression along a disc.

## Main results

* `Canon.CutFrame.exists_annularSlab`
-/

noncomputable section

open Set Filter Function Topology unitInterval
open scoped Manifold ContDiff

namespace Canon

/-- The flat profile of a height sees the height only up to the scale. -/
theorem flatProfile_min_div {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    flatProfile (min x δ / δ) = flatProfile (x / δ) := by
  rcases le_total x δ with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, div_self hδ.ne', flatProfile.eq_zero le_rfl,
      flatProfile.eq_zero ((one_le_div₀ hδ).2 h)]

namespace CutFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} (D : CutFrame S)

/-- **The smooth annular surgery.** A smooth annulus over the level `c` of the cut function, with
one rim on the parallel surface at the level `r` of that value off the collar and the other off
the slab, gives an annular slab of that surface with the given core whose surgery is smooth and
two-sided, and near the band the open set between the new annuli is the side beyond the surface. -/
theorem exists_annularSlab [T2Space M] [CompactSpace M] (hS : IsClosed S) {c r : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hrc : slabProfile r = c) {O : Set M} (hO : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 3).interior M) {G : M → ℝ} (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O)
    {φ : Circle × I → M} (hφ : Continuous φ) (hinj : Injective φ)
    (hrange : range φ = {x | x ∈ O ∧ G x = 0 ∧ c ≤ D.cutFunction x})
    (hdG : ∀ x ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ))
    (hind : ∀ a, D.cutFunction (φ a) = c → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.cutFunction (φ a) v = (0 : ℝ) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (φ a) v ≠ (0 : ℝ))
    (hend : ∀ a, D.cutFunction (φ a) = c ↔ a.2 = 0 ∨ a.2 = 1)
    {N₀ : Set M} (hN₀ : IsOpen N₀)
    (h₀' : ∀ u, φ (u, 0) ∈ N₀ \ D.slab '' {q | |(q.2 : ℝ)| ≤ 3 / 2})
    (h₁ : ∀ u, φ (u, 1) ∈ D.levelSurface r ∧
      φ (u, 1) ∉ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}) :
    ∃ (A : Manifold3.AnnularSlab (D.levelSurface r)) (W : Set M),
      (∀ u, A.core u = φ (u, 1)) ∧
      (∀ u t, A.map (u, 0, t) ∈ D.proj '' (N₀ ∩ range D.collar)) ∧
      IsSmoothTwoSidedSurface A.surgered ∧ IsOpen W ∧
      A.band (3 / 4) ⊆ W ∧ W ⊆ range D.slab ∧
      ∀ z ∈ W, 0 < r * D.level z ∧
        (z ∈ A.map '' {p | p.2.1 ≠ 1 ∧ |(p.2.2 : ℝ)| < A.height (p.1, p.2.1)} ↔
          |r| < |D.level z|) := by
  classical
  have hr1 : slabProfile r < 1 := hrc ▸ hc.2
  have hr32 : |r| < 3 / 2 := lt_of_not_ge fun h => hr1.ne (slabProfile_eq_one h)
  have hr0 : r ≠ 0 := fun h => hc.1.ne (by rw [← hrc, h]; simp [slabProfile])
  have hrr : 0 < r * r := mul_self_pos.2 hr0
  obtain ⟨d, ⟨hd0, hdT⟩, hcol_lt, hcol_eq⟩ := D.exists_collarFactor_iff hc
  obtain ⟨Θ, hΘs, hΘi, hΘ, hΘr, hΘb, hΘfix, hΘsl, hΘlev, hΘpr, hΘd⟩ :=
    D.exists_collarShift hd0 hdT
  set H : M → ℝ := fun x => D.cutFunction x - c
  set Ht : M → ℝ := fun x => D.slabFactor x - c
  have hcut := D.contMDiff_cutFunction hS
  have hH : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H := hcut.sub contMDiff_const
  have hHt : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ Ht := (D.contMDiff_slabFactor hS).sub contMDiff_const
  have hle : ∀ x, H x ≤ Ht x := fun x =>
    sub_le_sub_right (mul_le_of_le_one_left (D.slabFactor_mem x).1 (D.collarFactor_mem x).2) c
  set U₀ : Set M := N₀ \ D.slab '' {q | |(q.2 : ℝ)| ≤ 3 / 2}
  set U₁ : Set M := D.slab '' {q | 0 < r * q.2} \ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
  have h₀ : ∀ u, φ (u, 0) ∈ U₀ := h₀'
  have hU₀ : IsOpen U₀ := hN₀.sdiff (D.isCompact_slab_le hS (by norm_num)).isClosed
  have hU₁ : IsOpen U₁ :=
    (D.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).sdiff
      (D.isCompact_collar_le D.depth_lt).isClosed
  have hH₀ : ∀ x ∈ U₀, H x = D.collarFactor x - c ∧ Ht x = 1 - c := fun x hx => by
    simp [H, Ht, CutFrame.cutFunction, D.slabFactor_eq_one hx.2]
  have hH₁ : ∀ x ∈ U₁, H x = Ht x ∧ x ∈ range D.slab ∧ 0 < r * D.level x ∧ Θ x = x := by
    rintro x ⟨⟨q, hq, rfl⟩, hx⟩
    refine ⟨?_, mem_range_self q, ?_, hΘfix _ hx⟩
    · simp [H, Ht, CutFrame.cutFunction, D.collarFactor_eq_one hx]
    · rw [D.level_slab]
      exact hq
  have hrΘ : ∀ x, 0 ≤ H x → x ∈ range Θ := fun x hx => hΘr ▸ fun h => by
    have h1 := (hcol_lt x).2 h
    have h2 : D.cutFunction x ≤ D.collarFactor x :=
      mul_le_of_le_one_right (D.collarFactor_mem x).1 (D.slabFactor_mem x).2
    linarith [show D.cutFunction x - c ≥ 0 from hx]
  have hnn : ∀ z, Θ z ∈ U₀ → 0 ≤ H (Θ z) := fun z hz => by
    have h : Θ z ∉ D.collar '' {q | (q.2 : ℝ) < d} := hΘr.le (mem_range_self z)
    rw [(hH₀ _ hz).1]
    linarith [not_lt.1 (mt (hcol_lt _).1 h)]
  -- the levels on the side of the parallel surface
  have hlt : ∀ x ∈ range D.slab, Ht x < 0 ↔ |D.level x| < |r| := fun x hx => by
    rw [sub_neg, ← hrc, D.slabFactor_lt_iff hr1 hx]
  have heq : ∀ x ∈ range D.slab, 0 < r * D.level x → (Ht x = 0 ↔ D.level x = r) :=
    fun x hx hpos => by
      rw [sub_eq_zero, ← hrc, D.slabFactor_eq_iff hr1 hx]
      refine ⟨fun h => (abs_eq_abs.1 h).resolve_right fun h' => ?_, fun h => h ▸ rfl⟩
      rw [h', mul_neg] at hpos
      linarith
  have hrL : ∀ x ∈ D.levelSurface r, Ht x = 0 := fun x hx => by
    obtain ⟨h1, h2⟩ := D.mem_levelSurface_iff.1 hx
    exact (heq x h1 (by rwa [h2])).2 h2
  have hend' : ∀ a, H (φ a) = 0 ↔ a.2 = 0 ∨ a.2 = 1 := fun a => sub_eq_zero.trans (hend a)
  have hmem : ∀ a, φ a ∈ O ∧ G (φ a) = 0 ∧ c ≤ D.cutFunction (φ a) := fun a => hrange.le ⟨a, rfl⟩
  have hu₁ : ∀ u, φ (u, 1) ∈ U₁ := fun u => by
    obtain ⟨⟨q, hq, hqu⟩, hn⟩ := h₁ u
    refine ⟨⟨q, ?_, hqu⟩, hn⟩
    show 0 < r * (q.2 : ℝ)
    rw [hq]
    exact hrr
  have hpair : ∀ x ∈ range φ, H x = 0 → x ∈ pairDomain O G H := by
    rintro _ ⟨a, rfl⟩ ha
    obtain ⟨v, hv, hvG⟩ := hind a (sub_eq_zero.1 ha)
    have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) H (φ a)
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.cutFunction (φ a)) :=
      (((hcut (φ a)).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const c (φ a))).congr_mfderiv (sub_zero _)
    have hne : ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.cutFunction (φ a) v ≠ (0 : ℝ) := by
      obtain ⟨u, s⟩ := a
      rcases (hend' _).1 ha with h | h <;> simp only at h <;> subst h
      · have hev : D.cutFunction =ᶠ[𝓝 (φ (u, 0))] D.collarFactor :=
          eventuallyEq_of_mem (hU₀.mem_nhds (h₀ u)) fun y hy => by
            simp [CutFrame.cutFunction, D.slabFactor_eq_one hy.2]
        have hcf : D.collarFactor (φ (u, 0)) = c := hev.self_of_nhds.symm.trans (sub_eq_zero.1 ha)
        rcases D.exists_hasMFDerivAt_collarFactor (hcf ▸ hc.1.ne') with ⟨h, -⟩ |
          ⟨q, hq, -, e, he, hA⟩
        · exact absurd (h.symm.trans hcf) hc.2.ne'
        · obtain ⟨w, -, hw⟩ := D.exists_vertical ⟨q, hq⟩
          refine ⟨w, ?_⟩
          rw [hev.mfderiv_eq, hA.mfderiv]
          exact mul_ne_zero he hw
      · have hev : D.cutFunction =ᶠ[𝓝 (φ (u, 1))] D.slabFactor :=
          eventuallyEq_of_mem (hU₁.mem_nhds (hu₁ u)) fun y hy => by
            simp [CutFrame.cutFunction, D.collarFactor_eq_one hy.2]
        have hsf : D.slabFactor (φ (u, 1)) = c := sub_eq_zero.1 (hrL _ (h₁ u).1)
        rcases D.exists_hasMFDerivAt_slabFactor hS (hsf ▸ hc.1.ne') with ⟨h, -⟩ | ⟨hx, e, he, hA⟩
        · exact absurd (h.symm.trans hsf) hc.2.ne'
        · obtain ⟨w, hw⟩ := D.regular _ hx
          refine ⟨w, ?_⟩
          rw [hev.mfderiv_eq, hA.mfderiv]
          exact mul_ne_zero he hw
    obtain ⟨e, he, hxe, heO, hco⟩ := exists_pairChart hO hOi hG hH.contMDiffOn (hmem a).1
      (by rwa [hd.mfderiv]) ⟨v, by rwa [hd.mfderiv], hvG⟩
    exact ⟨e, ⟨he, hco⟩, heO, hxe⟩
  obtain ⟨ε, δ₀, X, bd, hε, hδ₀, hδ₀c, hX, hXO, hXA₀, hXd, hbd, hbdr, hbdv₀, hbd0, hbde⟩ :=
    exists_annulusBand_ends hO hOi hG hH.contMDiffOn hφ hinj
      (by rw [hrange]; simp [H, sub_nonneg]) hdG hpair (fun a => (hend' a).1) hU₀ hU₁ h₀ hu₁
      (sub_pos.2 hc.2)
  -- half the scale of the band, so that below it the band is near one of the ends
  set δ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := half_pos hδ₀
  have hδ₀δ : δ < δ₀ := half_lt_self hδ₀
  have hδc : δ < 1 - c := hδ₀δ.trans hδ₀c
  have hXA : ∀ y ∈ X, y ∈ pairDomain O G H ∨ δ < H y := fun y hy =>
    (hXA₀ y hy).imp_right hδ₀δ.trans
  have hbdv : ∀ p, G (bd p) = ε * (p.2.2 : ℝ) ∧
      min (H (bd p)) δ = min (H (φ (p.1, p.2.1))) δ := fun p => by
    refine ⟨(hbdv₀ p).1, ?_⟩
    have h := congrArg (min · δ) (hbdv₀ p).2
    simpa [min_assoc, min_eq_right hδ₀δ.le] using h
  have hB : ∀ p, bd p ∈ X ∧ |G (bd p)| < ε ∧ 0 ≤ H (bd p) := fun p => hbdr.le ⟨p, rfl⟩
  choose map hmap using fun p => hrΘ (bd p) (hB p).2.2
  have hemb : IsEmbedding map := hΘ.isEmbedding.of_comp_iff.1 (by
    rwa [show Θ ∘ map = bd from funext hmap])
  -- the ends of the band
  have hzero : ∀ p, H (bd p) = 0 → p.2.1 = 0 ∨ p.2.1 = 1 := fun p hp => by
    refine (hend' (p.1, p.2.1)).1 ?_
    have h := (hbdv p).2
    rw [hp, min_eq_left hδ.le] at h
    rcases min_choice (H (φ (p.1, p.2.1))) δ with h' | h' <;> rw [h'] at h
    · exact h.symm
    · exact absurd h hδ.ne
  have hends : ∀ p, (p.2.1 = 0 → bd p ∈ U₀ ∧ H (bd p) = 0) ∧
      (p.2.1 = 1 → bd p ∈ U₁ ∧ H (bd p) = 0) := fun p => by
    have key : H (φ (p.1, p.2.1)) = 0 → H (bd p) = 0 := fun h => by
      have h' := (hbdv p).2
      rw [h, min_eq_left hδ.le] at h'
      rcases min_choice (H (bd p)) δ with h'' | h'' <;> rw [h''] at h'
      · exact h'
      · exact absurd h' hδ.ne'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : H (φ (p.1, p.2.1)) = 0 := (hend' _).2 (.inl h)
      rcases hbde p (h'.trans_le hδ₀.le) with ⟨-, hb, -⟩ | ⟨-, -, hb⟩
      exacts [⟨hb, key h'⟩, absurd h hb]
    · have h' : H (φ (p.1, p.2.1)) = 0 := (hend' _).2 (.inr h)
      rcases hbde p (h'.trans_le hδ₀.le) with ⟨-, -, hb⟩ | ⟨-, hb, -⟩
      exacts [absurd h hb, ⟨hb, key h'⟩]
  -- the value whose compression height is the height of the new annuli
  let Q : Circle × I → ℝ := fun a => flatProfile (Ht (φ a) / δ)
  have hfoot : ∀ p, flatProfile (Ht (bd p) / δ) = Q (p.1, p.2.1) := fun p => by
    rcases le_or_gt (H (φ (p.1, p.2.1))) δ with h | h
    · rcases hbde p (h.trans hδ₀δ.le) with ⟨hf, hb, -⟩ | ⟨hf, hb, -⟩
      · simp only [Q]
        rw [(hH₀ _ hb).2, (hH₀ _ hf).2]
      · simp only [Q]
        rw [← (hH₁ _ hb).1, ← (hH₁ _ hf).1, ← flatProfile_min_div hδ, (hbdv p).2,
          flatProfile_min_div hδ]
    · have h2 := (hbdv p).2
      rw [min_eq_right h.le, min_eq_right_iff] at h2
      simp only [Q]
      rw [flatProfile.eq_zero ((one_le_div₀ hδ).2 (h2.trans (hle _))),
        flatProfile.eq_zero ((one_le_div₀ hδ).2 (h.le.trans (hle _)))]
  have hHφ : ∀ a, 0 ≤ H (φ a) := fun a => sub_nonneg.2 (hmem a).2.2
  have hQI : ∀ a, Q a ∈ Icc (0 : ℝ) 1 := fun a => ⟨flatProfile.nonneg _, by
    rcases (div_nonneg ((hHφ a).trans (hle _)) hδ.le).eq_or_lt with h | h
    · simp only [Q]
      rw [← h, flatProfile.apply_zero]
    · exact (flatProfile.lt_one h).le⟩
  have hQ1 : ∀ a, Q a = 1 ↔ a.2 = 1 := fun a => by
    rw [flatProfile.eq_one_iff, div_eq_zero_iff, or_iff_left hδ.ne']
    obtain ⟨u, s⟩ := a
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (hend' (u, s)).1 (le_antisymm (h ▸ hle _) (hHφ _)) with hs | hs
      · simp only at hs
        subst hs
        rw [(hH₀ _ (h₀ u)).2] at h
        linarith [hc.2]
      · exact hs
    · simp only at h
      subst h
      exact hrL _ (h₁ u).1
  have hlevel : ∀ z, z ∈ D.levelSurface r ↔ Θ z ∈ D.levelSurface r := fun z => by
    rw [D.mem_levelSurface_iff, D.mem_levelSurface_iff, hΘsl]
    exact and_congr_right fun h => by rw [hΘlev z h]
  have hmem_iff : ∀ p, map p ∈ D.levelSurface r ↔ p.2.1 = 1 := fun p => by
    rw [hlevel, hmap]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine (hzero p (le_antisymm (hrL _ h ▸ hle _) (hB p).2.2)).resolve_left fun hp => ?_
      have h2 := hrL _ h
      rw [(hH₀ _ ((hends p).1 hp).1).2] at h2
      linarith [hc.2]
    · obtain ⟨hU, hH0⟩ := (hends p).2 h
      obtain ⟨h1, h2, h3, -⟩ := hH₁ _ hU
      exact D.mem_levelSurface_iff.2 ⟨h2, (heq _ h2 h3).1 (h1 ▸ hH0)⟩
  have hbdry : ∀ p, map p ∈ manifoldBoundary 3 M ↔ p.2.1 = 0 := fun p => by
    rw [← hΘb, hmap, ← hcol_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : H (bd p) ≤ 0 := sub_nonpos.2 ((mul_le_of_le_one_right
        (D.collarFactor_mem _).1 (D.slabFactor_mem _).2).trans h.le)
      refine (hzero p (le_antisymm h1 (hB p).2.2)).resolve_right fun hp => ?_
      rw [D.collarFactor_eq_one ((hends p).2 hp).1.2] at h
      exact hc.2.ne' h
    · obtain ⟨hU, hH0⟩ := (hends p).1 h
      rw [(hH₀ _ hU).1] at hH0
      linarith
  -- the neighbourhood of the band
  set Y : Set M := X ∩ (fun y => |G y|) ⁻¹' Iio ε
  have hY : IsOpen Y := (hG.continuousOn.mono hXO).abs.isOpen_inter_preimage hX isOpen_Iio
  have hband : ∀ z, Θ z ∈ Y → 0 ≤ H (Θ z) → ∃ p, map p = z := fun z hz hz0 => by
    obtain ⟨p, hp⟩ := hbdr.ge ⟨hz.1, hz.2, hz0⟩
    exact ⟨p, hΘ.injective ((hmap p).trans hp)⟩
  have hpY : ∀ p, Θ (map p) ∈ Y := fun p => by
    rw [hmap]
    exact ⟨(hB p).1, (hB p).2.1⟩
  have hsplit : ∀ p, 0 < H (bd p) ∨ bd p ∈ U₀ ∨ bd p ∈ U₁ := fun p => by
    rcases (hB p).2.2.lt_or_eq with h | h
    · exact .inl h
    · rcases hzero p h.symm with hp | hp
      exacts [.inr (.inl ((hends p).1 hp).1), .inr (.inr ((hends p).2 hp).1)]
  have hopen : IsOpen (map '' {p | p.2.1 ≠ 1}) := by
    convert ((hY.inter (isOpen_lt continuous_const hH.continuous)).union (hY.inter hU₀)).preimage
      hΘs.continuous using 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases (hB p).2.2.lt_or_eq with h | h
      · exact .inl ⟨hpY p, show 0 < H (Θ (map p)) by rwa [hmap]⟩
      · refine .inr ⟨hpY p, ?_⟩
        rw [hmap]
        exact ((hends p).1 ((hzero p h.symm).resolve_right hp)).1
    · intro hz
      have h0 : 0 ≤ H (Θ z) := hz.elim (fun h => le_of_lt h.2) fun h => hnn z h.2
      have hzY : Θ z ∈ Y := hz.elim (fun h => h.1) fun h => h.1
      obtain ⟨p, rfl⟩ := hband z hzY h0
      refine ⟨p, fun hp => ?_, rfl⟩
      obtain ⟨hU, hH0⟩ := (hends p).2 hp
      simp only [mem_preimage, mem_union, mem_inter_iff, hmap] at hz
      rcases hz with ⟨-, hz⟩ | ⟨-, hz⟩
      · exact lt_irrefl _ (hH0 ▸ (show 0 < H (bd p) from hz))
      · have h2 := hrL _ (hmap p ▸ (hlevel _).1 ((hmem_iff p).2 hp))
        rw [(hH₀ _ hz).2] at h2
        linarith [hc.2]
  have htrace : IsOpen (Subtype.val ⁻¹' (map '' {p | p.2.1 = 1}) : Set (D.levelSurface r)) := by
    convert ((hY.inter hU₁).preimage hΘs.continuous).preimage continuous_subtype_val using 1
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨p, hp, rfl : map p = z⟩
      refine ⟨hpY p, ?_⟩
      rw [hmap]
      exact ((hends p).2 hp).1
    · rintro ⟨hzY, hzU⟩
      obtain ⟨p, rfl⟩ := hband z hzY (by
        rw [(hH₁ _ hzU).1, hrL _ ((hlevel z).1 hz)])
      exact ⟨p, (hmem_iff p).1 hz, rfl⟩
  let A : Manifold3.AnnularSlab (D.levelSurface r) :=
    { map := map
      isEmbedding := hemb
      mem_iff := hmem_iff
      mem_boundary_iff := hbdry
      isOpen_image := hopen
      isOpen_trace := htrace
      height := compressionHeight ∘ Q
      continuous_height := compressionHeight.continuousOn.comp_continuous
        (flatProfile.contDiff.continuous.comp ((hHt.continuous.comp hφ).div_const δ)) hQI
      height_mem := fun a => ⟨compressionHeight.pos (hQI a), (compressionHeight.spec (hQI a)).1.2⟩
      height_one := fun u => by
        show compressionHeight (Q (u, 1)) = 3 / 4
        rw [(hQ1 (u, 1)).2 rfl, compressionHeight.apply_one] }
  have hlevelS : IsClosed (D.levelSurface r) :=
    (D.isSmoothTwoSidedSurface_levelSurface hS (by linarith)).1
  have hT : ∀ p, map p ∈ A.surgered ↔
      compressionProfile (p.2.2 : ℝ) = Q (p.1, p.2.1) := fun p => by
    rw [compressionProfile.eq_iff (hQI _), hQ1]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨s, u, v⟩, h⟩)
      · exact .inr ⟨(hmem_iff p).1 h1, le_of_not_gt fun h => h2 ⟨p, ⟨(hmem_iff p).1 h1, h⟩, rfl⟩⟩
      · obtain rfl := hemb.injective h
        refine .inl ?_
        have h0 := (A.height_mem (u, v)).1
        show |(A.signedHeight s (u, v) : ℝ)| = A.height (u, v)
        cases s <;> simp [Manifold3.AnnularSlab.signedHeight, abs_of_pos h0]
    · obtain ⟨u, s, t⟩ := p
      rintro (h | ⟨hs, ht⟩)
      · refine .inr ⟨(decide (0 ≤ (t : ℝ)), u, s), congrArg map (Prod.ext rfl (Prod.ext rfl
          (Subtype.ext ?_)))⟩
        show (bif decide (0 ≤ (t : ℝ)) then A.height (u, s) else -A.height (u, s)) = (t : ℝ)
        rw [show A.height (u, s) = |(t : ℝ)| from h.symm]
        rcases le_or_gt 0 (t : ℝ) with ht | ht
        · simp [ht, abs_of_nonneg ht]
        · simp [ht.not_ge, abs_of_neg ht]
      · refine .inl ⟨(hmem_iff _).2 hs, ?_⟩
        rintro ⟨q, ⟨-, hq⟩, hqp⟩
        obtain rfl := hemb.injective hqp
        exact ht.not_gt hq
  -- the two local functions
  set F : M → ℝ := fun y => flatProfile (Ht y / δ) - compressionProfile (G y / ε)
  have hF : ∀ p, F (bd p) = Q (p.1, p.2.1) - compressionProfile (p.2.2 : ℝ) := fun p => by
    simp only [F]
    rw [hfoot, (hbdv p).1, mul_div_cancel_left₀ _ hε.ne']
  have hFneg : ∀ y, Ht y < 0 → 0 < F y := fun y hy => by
    have h1 := flatProfile.one_lt (div_neg_of_neg_of_pos hy hδ)
    have h2 := compressionProfile.le_one (G y / ε)
    simp only [F]
    linarith
  have hFs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F O :=
    ((flatProfile.contDiff.comp (contDiff_id.div_const δ)).contMDiff.comp_contMDiffOn
      hHt.contMDiffOn).sub
      ((compressionProfile.contDiff.comp (contDiff_id.div_const ε)).contMDiff.comp_contMDiffOn hG)
  set N : Set M := Θ ⁻¹' (Y ∩ ({y | 0 < H y} ∪ U₀ ∪ U₁))
  have hN : IsOpen N := (hY.inter (((isOpen_lt continuous_const hH.continuous).union hU₀).union
    hU₁)).preimage hΘs.continuous
  have hmapN : ∀ p, map p ∈ N := fun p => ⟨hpY p, by
    rw [hmap]
    rcases hsplit p with h | h | h
    exacts [.inl (.inl h), .inl (.inr h), .inr h]⟩
  have hneg : ∀ z, Θ z ∈ U₁ → H (Θ z) < 0 → Θ z = z ∧ Ht (Θ z) < 0 ∧ z ∈ range D.slab ∧
      z ∉ range map := fun z h1 h2 => by
    obtain ⟨e1, e2, -, e4⟩ := hH₁ _ h1
    have hz := hΘ.injective e4
    refine ⟨hz, e1 ▸ h2, hz ▸ e2, fun ⟨p, hp⟩ => ?_⟩
    rw [← hp, hmap] at h2
    exact h2.not_ge (hB p).2.2
  have hNcase : ∀ z ∈ N, (∃ p, map p = z) ∨ (Θ z ∈ U₁ ∧ H (Θ z) < 0) := by
    rintro z ⟨hzY, hz⟩
    rcases le_or_gt 0 (H (Θ z)) with h | h
    · exact .inl (hband z hzY h)
    · rcases hz with (hz | hz) | hz
      · exact absurd (show 0 < H (Θ z) from hz) h.not_gt
      · exact absurd (hnn z hz) h.not_ge
      · exact .inr ⟨hz, h⟩
  have hsub : ∀ z ∈ A.surgered, z ∈ range map ∨ z ∈ D.levelSurface r := by
    rintro z (hz | ⟨q, rfl⟩)
    exacts [.inr hz.1, .inl (mem_range_self _)]
  have hz₁ : ∀ z ∈ N, z ∈ A.surgered ↔ F (Θ z) = 0 := fun z hz => by
    rcases hNcase z hz with ⟨p, rfl⟩ | ⟨h1, h2⟩
    · rw [hT, hmap, hF, sub_eq_zero]
      exact eq_comm
    · obtain ⟨hfix, hHt0, -, hnr⟩ := hneg z h1 h2
      refine iff_of_false (fun h => ?_) (hFneg _ hHt0).ne'
      rcases hsub z h with h' | h'
      · exact hnr h'
      · exact hHt0.ne (hrL _ ((hlevel z).1 h'))
  set K : Set M := map '' {p | |(p.2.2 : ℝ)| ≤ 3 / 4}
  have hK : IsClosed K := by
    refine (IsCompact.image ?_ hemb.continuous).isClosed
    have h : IsCompact {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 3 / 4} := by
      refine Subtype.isCompact_iff.2 ?_
      convert isCompact_Icc (a := (-(3 / 4) : ℝ)) (b := 3 / 4) using 1
      ext t
      exact ⟨fun ⟨u, hu, e⟩ => e ▸ abs_le.1 hu,
        fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, abs_le.2 ht, rfl⟩⟩
    convert (isCompact_univ (X := Circle)).prod ((isCompact_univ (X := I)).prod h) using 1
    ext p
    simp
  set U₂ : Set M := D.slab '' {q | 0 < r * q.2} \ K
  have hU₂ : IsOpen U₂ :=
    (D.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).sdiff hK
  have hU₂' : ∀ z ∈ U₂, z ∈ range D.slab ∧ 0 < r * D.level z := by
    rintro z ⟨⟨q, hq, rfl⟩, -⟩
    rw [D.level_slab]
    exact ⟨mem_range_self q, hq⟩
  set f₂ : M → ℝ := fun z => r * r - r * D.level z
  have hz₂ : ∀ z ∈ U₂, z ∈ A.surgered ↔ f₂ z = 0 := fun z hz => by
    obtain ⟨h1, -⟩ := hU₂' z hz
    show _ ↔ r * r - r * D.level z = 0
    rw [sub_eq_zero, mul_right_inj' hr0]
    constructor
    · rintro (⟨h, -⟩ | ⟨⟨s, a⟩, rfl⟩)
      · exact (D.mem_levelSurface_iff.1 h).2.symm
      · refine absurd ⟨_, ?_, rfl⟩ hz.2
        have h0 := A.height_mem a
        show |(A.signedHeight s a : ℝ)| ≤ 3 / 4
        cases s <;> simp [Manifold3.AnnularSlab.signedHeight, abs_of_pos h0.1, h0.2]
    · refine fun h => .inl ⟨D.mem_levelSurface_iff.2 ⟨h1, h.symm⟩, ?_⟩
      rintro ⟨p, ⟨-, hp⟩, hpz⟩
      exact hz.2 ⟨p, le_of_lt hp, hpz⟩
  have hsign : ∀ z ∈ N ∩ U₂, 0 < F (Θ z) ↔ 0 < f₂ z := fun z ⟨hz, hz'⟩ => by
    obtain ⟨h1, h2⟩ := hU₂' z hz'
    have hl : D.level (Θ z) = D.level z := hΘlev z h1
    have habs : |r| * |D.level z| = r * D.level z := by rw [← abs_mul, abs_of_pos h2]
    show _ ↔ 0 < r * r - r * D.level z
    rw [← abs_mul_abs_self r, ← habs]
    rcases hNcase z hz with ⟨p, rfl⟩ | ⟨ha, hb⟩
    · have hp : 3 / 4 < |(p.2.2 : ℝ)| := lt_of_not_ge fun h => hz'.2 ⟨p, h, rfl⟩
      have hge : |r| ≤ |D.level (map p)| := by
        refine le_of_not_gt fun h => ?_
        rw [← hl] at h
        have := (hlt _ ((hΘsl _).2 h1)).2 h
        rw [hmap] at this
        linarith [(hB p).2.2, hle (bd p)]
      rw [hmap, hF, compressionProfile.eq_one hp.le]
      refine iff_of_false (by linarith [(hQI (p.1, p.2.1)).2]) ?_
      nlinarith [abs_nonneg r]
    · obtain ⟨hfix, hHt0, -, -⟩ := hneg z ha hb
      refine iff_of_true (hFneg _ hHt0) ?_
      have := (hlt _ ((hΘsl _).2 h1)).1 hHt0
      rw [hl] at this
      nlinarith [abs_nonneg (D.level z)]
  have hcover : A.surgered ⊆ N ∪ U₂ := fun z hz => by
    by_cases hzK : z ∈ range map
    · obtain ⟨p, rfl⟩ := hzK
      exact .inl (hmapN p)
    · obtain ⟨q, hq, hqz⟩ := (hsub z hz).resolve_left hzK
      refine .inr ⟨⟨q, ?_, hqz⟩, fun h => hzK (image_subset_range _ _ h)⟩
      show 0 < r * (q.2 : ℝ)
      rw [show (q.2 : ℝ) = r from hq]
      exact hrr
  -- the regularity of the first function at a point of the band
  have hreg : ∀ y ∈ X, F y = 0 → (H y ≤ δ → y ∈ U₀ ∨ y ∈ U₁) →
      ∃ w : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F y w ≠ (0 : ℝ) := by
    intro y hy hy0 hside
    have hzero' : flatProfile (Ht y / δ) = compressionProfile (G y / ε) := sub_eq_zero.1 hy0
    by_cases hy1 : y ∈ U₁
    · have hev : F =ᶠ[𝓝 y] fun y => flatProfile (H y / δ) - compressionProfile (G y / ε) :=
        eventuallyEq_of_mem (hU₁.mem_nhds hy1) fun x hx => by simp only [F, (hH₁ x hx).1]
      rw [hev.mfderiv_eq]
      exact exists_mfderiv_discFunction_ne_zero hO hOi hG hH.contMDiffOn hδ hε (hXO hy)
        (hXA y hy) (fun _ => hXd y hy) ((hH₁ y hy1).1.symm ▸ hzero')
    · have hgt : δ < Ht y := by
        rcases le_or_gt (H y) δ with h | h
        · rw [(hH₀ y ((hside h).resolve_right hy1)).2]
          exact hδc
        · exact h.trans_le (hle y)
      exact exists_mfderiv_discFunction_ne_zero hO hOi hG hHt.contMDiffOn hδ hε (hXO hy)
        (.inr hgt) (fun _ => hXd y hy) hzero'
  have hd₁ : ∀ z ∈ A.surgered ∩ N, ∃ v : EuclideanSpace ℝ (Fin 3),
      (z ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun z => F (Θ z)) z v ≠ (0 : ℝ) := by
    rintro z ⟨hzT, hzN⟩
    have hF0 := (hz₁ z hzN).1 hzT
    obtain ⟨p, rfl⟩ : ∃ p, map p = z := (hNcase z hzN).resolve_right fun h =>
      (hFneg _ (hneg z h.1 h.2).2.1).ne' hF0
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡∂ 3) Θ (map p)
    have hL : Surjective L :=
      (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (hΘi (map p))
    have hyO : Θ (map p) ∈ O := hXO (hmapN p).1.1
    have hcomp := (((hFs.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (map p) ((hΘs (map p)).mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv
    suffices h : ∃ v : EuclideanSpace ℝ (Fin 3), (map p ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (bd p) (L v) ≠ (0 : ℝ) by
      obtain ⟨v, hv, hv'⟩ := h
      refine ⟨v, hv, ?_⟩
      rw [show (fun z => F (Θ z)) = F ∘ Θ from rfl, hcomp]
      show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (Θ (map p)) (L v) ≠ (0 : ℝ)
      rwa [hmap]
    rw [hmap] at hF0 hyO
    by_cases hzb : map p ∈ (𝓡∂ 3).boundary M
    swap
    · obtain ⟨w, hw⟩ := hreg _ (hB p).1 hF0 fun hHy => by
        -- a point of the band below the scale is near one of the ends
        rcases le_or_gt (H (φ (p.1, p.2.1))) δ₀ with h' | h'
        · rcases hbde p h' with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
          exacts [.inl hb, .inr hb]
        · have h2 := (hbdv₀ p).2
          rw [min_eq_right h'.le, min_eq_right_iff] at h2
          linarith
      obtain ⟨v, hv⟩ := hL w
      exact ⟨v, fun h => absurd h hzb, hv ▸ hw⟩
    · rw [← manifoldBoundary_eq_boundary] at hzb
      have hp0 := (hbdry p).1 hzb
      obtain ⟨hyU, hH0⟩ := (hends p).1 hp0
      obtain ⟨e, he, heO, hye⟩ := (hXA _ (hB p).1).resolve_right (by rw [hH0]; exact hδ.not_gt)
      obtain ⟨hdG', hsurj⟩ := exists_fderiv_chart he.mem_maximalAtlas (f := G)
        (h := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) hye (hOi hyO)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt (by
          filter_upwards [e.open_source.mem_nhds hye] with x hx
          simp [(he.coord x hx).1])
      obtain ⟨hdH', -⟩ := exists_fderiv_chart he.mem_maximalAtlas (f := H)
        (h := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) hye (hOi hyO)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt (by
          filter_upwards [e.open_source.mem_nhds hye] with x hx
          simp [(he.coord x hx).2])
      obtain ⟨w, hw⟩ := hsurj (EuclideanSpace.single 1 1)
      have hGw : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (bd p) w = (1 : ℝ) := by
        have h := hdG' w
        rw [ContinuousLinearMap.fderiv, hw] at h
        exact h.trans (by simp; rfl)
      have hHw : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H (bd p) w = (0 : ℝ) := by
        have h := hdH' w
        rw [ContinuousLinearMap.fderiv, hw] at h
        exact h.trans (by simp; rfl)
      -- the height of the collar does not change along `w`
      have hcf : D.collarFactor (bd p) = c := by
        rw [(hH₀ _ hyU).1] at hH0
        linarith
      obtain ⟨⟨q, hq, -, a, ha, hA⟩⟩ : Nonempty _ := ⟨(D.exists_hasMFDerivAt_collarFactor
        (hcf ▸ hc.1.ne')).resolve_left fun h => hc.2.ne' (h.1.symm.trans hcf)⟩
      have hHA : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) H (bd p)
          (a • mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (bd p)) :=
        ((hA.sub (hasMFDerivAt_const c (bd p))).congr_mfderiv (sub_zero _)).congr_of_eventuallyEq
          (eventuallyEq_of_mem (hU₀.mem_nhds hyU) fun x hx => (hH₀ x hx).1)
      rw [hHA.mfderiv] at hHw
      have hhw : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (bd p) w = (0 : ℝ) :=
        (mul_eq_zero.1 hHw).resolve_left ha
      obtain ⟨v, hv⟩ := hL w
      have hvh : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (map p) v = (0 : ℝ) :=
        hΘd (map p) (D.boundary_subset hzb) v (by
          rw [hmap]
          show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (bd p) (L v) = (0 : ℝ)
          rwa [hv])
      refine ⟨v, fun _ => D.apply_zero_of_mfderiv_height hzb hvh, ?_⟩
      rw [hv]
      -- near the end the function depends on `G` alone
      have hflat : flatProfile ((1 - c) / δ) = 0 := flatProfile.eq_zero ((one_le_div₀ hδ).2 hδc.le)
      have hcp : compressionProfile (G (bd p) / ε) = 0 := by
        have h := hF0
        simp only [F] at h
        rw [(hH₀ _ hyU).2, hflat] at h
        linarith
      have hev : F =ᶠ[𝓝 (bd p)] fun x => -compressionProfile (G x / ε) :=
        eventuallyEq_of_mem (hU₀.mem_nhds hyU) fun x hx => by
          simp only [F, (hH₀ x hx).2, hflat, zero_sub]
      have hcd : deriv compressionProfile (G (bd p) / ε) ≠ 0 :=
        compressionProfile.deriv_ne_zero (lt_of_not_ge fun h => by
          rw [compressionProfile.eq_one h] at hcp; exact one_ne_zero hcp) fun h => by
          rw [h, compressionProfile.apply_zero] at hcp; norm_num at hcp
      have hout : HasDerivAt (fun t => -compressionProfile (t / ε))
          (-(deriv compressionProfile (G (bd p) / ε) * (1 / ε))) (G (bd p)) :=
        (((compressionProfile.contDiff.differentiable (by simp)) _).hasDerivAt.comp (G (bd p))
          ((hasDerivAt_id (G (bd p))).div_const ε)).neg
      have hG' := ((hG.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [((hout.hasFDerivAt.hasMFDerivAt.comp (bd p) hG').congr_of_eventuallyEq hev).mfderiv]
      show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (bd p) w) •
        -(deriv compressionProfile (G (bd p) / ε) * (1 / ε)) ≠ 0
      rw [show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (bd p) w) = 1 from hGw, one_smul]
      exact neg_ne_zero.2 (mul_ne_zero hcd (one_div_ne_zero hε.ne'))
  have hd₂ : ∀ z ∈ A.surgered ∩ U₂, ∃ v : EuclideanSpace ℝ (Fin 3),
      (z ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₂ z v ≠ (0 : ℝ) := by
    rintro z ⟨-, hz⟩
    obtain ⟨h1, -⟩ := hU₂' z hz
    obtain ⟨v, hv, hv'⟩ := D.exists_tangent_mfderiv_level h1
    refine ⟨v, hv, ?_⟩
    have hl := ((D.smooth_level.contMDiffAt
      (D.isOpenEmbedding.isOpen_range.mem_nhds h1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f₂ z ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        r • (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level z)) :=
      (hasMFDerivAt_const (r * r) z).sub (hl.const_smul r)
    rw [hd.mfderiv]
    show (0 : ℝ) - r * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level z v) ≠ 0
    rw [zero_sub]
    exact neg_ne_zero.2 (mul_ne_zero hr0 hv')
  have hsm : IsSmoothTwoSidedSurface A.surgered :=
    isSmoothTwoSidedSurface_of_two (A.isClosed_surgered hlevelS) hN hU₂
      ((hFs.comp hΘs.contMDiffOn fun z hz => hXO hz.1.1).mono fun z hz => hz)
      (contMDiffOn_const.sub ((contMDiffOn_const.mul D.smooth_level).mono fun z hz =>
        (hU₂' z hz).1))
      hz₁ hz₂ hd₁ hd₂ hcover hsign
  -- the side of the surgered surface near the band
  set V : Set M := (O ∩ F ⁻¹' Ioi 0) ∩ (Y ∩ U₁) ∩ {y | |G y| < 3 / 4 * ε}
  have hV : IsOpen V := by
    have h1 := hFs.continuousOn.isOpen_inter_preimage hO (isOpen_Ioi (a := (0 : ℝ)))
    have h2 : IsOpen (O ∩ (fun y => |G y|) ⁻¹' Iio (3 / 4 * ε)) :=
      hG.continuousOn.abs.isOpen_inter_preimage hO isOpen_Iio
    convert (h1.inter (hY.inter hU₁)).inter h2 using 1
    ext y
    simp only [V, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Iio]
    tauto
  refine ⟨A, Θ ⁻¹' V, fun u => ?_, fun u => ?_, hsm, hV.preimage hΘs.continuous, ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · show map (u, 1, _) = φ (u, 1)
    have h := hmap (u, 1, ⟨0, by norm_num⟩)
    rw [hbd0 (u, 1)] at h
    exact hΘ.injective (h.trans (hΘfix _ (h₁ u).2).symm)
  · intro t
    show map (u, 0, t) ∈ _
    have hz := (hbdry (u, 0, t)).2 rfl
    have hU := ((hends (u, 0, t)).1 rfl).1
    have hzc := D.boundary_subset hz
    refine ⟨bd (u, 0, t), ⟨hU.1, by_contra fun hn => ?_⟩, ?_⟩
    · have h1 := (hH₀ _ hU).1
      rw [((hends (u, 0, t)).1 rfl).2, D.collarFactor_eq_one fun h => hn (image_subset_range _ _ h)]
        at h1
      linarith [hc.2]
    · rw [← hmap, hΘpr _ hzc]
      exact (congrArg D.proj (D.isCollar.apply_zero ⟨_, hz⟩)).symm.trans (D.isCollar.proj_apply _)
  · rintro _ ⟨⟨u, s, t⟩, ⟨hs : s = 1, ht⟩, rfl⟩
    subst hs
    have hab : |G (bd (u, 1, t))| < 3 / 4 * ε := by
      rw [(hbdv _).1, abs_mul, abs_of_pos hε, mul_comm]
      exact mul_lt_mul_of_pos_right ht hε
    refine ⟨⟨⟨hXO (hpY _).1, ?_⟩, hpY _, ?_⟩, ?_⟩
    · show 0 < F (Θ (map _))
      rw [hmap, hF, (hQ1 _).2 rfl]
      linarith [compressionProfile.lt_one ht]
    · rw [hmap]
      exact ((hends _).2 rfl).1
    · show |G (Θ (map _))| < _
      rwa [hmap]
  · exact (hΘsl z).1 (hH₁ _ hz.1.2.2).2.1
  · obtain ⟨⟨⟨-, hFz⟩, hzY, hzU⟩, hGz⟩ := hz
    obtain ⟨-, hzs, hpos, hfix⟩ := hH₁ _ hzU
    have hzz : Θ z = z := hΘ.injective hfix
    refine ⟨hzz ▸ hpos, ?_⟩
    rcases le_or_gt 0 (H (Θ z)) with h | h
    · obtain ⟨p, rfl⟩ := hband z hzY h
      have hlt' : |(p.2.2 : ℝ)| < A.height (p.1, p.2.1) := by
        refine (compressionProfile.lt_iff_of_mem (hQI _)).1 ?_
        have h2 : 0 < F (Θ (map p)) := hFz
        rw [hmap, hF] at h2
        linarith
      rw [hzz] at hzs hpos
      constructor
      · rintro ⟨q, ⟨hq, -⟩, hqp⟩
        obtain rfl := hemb.injective hqp
        have hbp : bd q = map q := (hmap q).symm.trans hzz
        have hHne : 0 < H (bd q) := (hB q).2.2.lt_of_ne fun h0 => by
          obtain ⟨hU, hH0⟩ := (hends q).1 ((hzero q h0.symm).resolve_right hq)
          have h3 := (hH₁ _ (hmap q ▸ hzU)).1
          rw [(hH₀ _ hU).2] at h3
          linarith [hc.2]
        rw [hbp] at hHne
        by_contra hge
        rcases (not_lt.1 hge).lt_or_eq with h4 | h4
        · linarith [(hlt _ hzs).2 h4, hle (map q)]
        · have h5 := (D.slabFactor_eq_iff hr1 hzs).2 h4
          rw [hrc] at h5
          have h6 : Ht (map q) = 0 := sub_eq_zero.2 h5
          linarith [hle (map q)]
      · intro h
        refine ⟨p, ⟨fun hp => ?_, hlt'⟩, rfl⟩
        rw [(D.mem_levelSurface_iff.1 ((hmem_iff p).2 hp)).2] at h
        exact lt_irrefl _ h
    · obtain ⟨-, hHt0, -, hnr⟩ := hneg z hzU h
      refine iff_of_false (fun hz' => hnr (image_subset_range _ _ hz')) ?_
      have := (hlt _ hzs).1 hHt0
      rw [hzz] at this
      exact this.not_gt

end CutFrame

end Canon

end
