/-
The type of a disoriented Klein bottle.
-/
import Canon.ClarkMorrisonWalker.Surface.Witnesses.MappingTorus
import Canon.ClarkMorrisonWalker.Surface.Witnesses.SmoothType
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Surface.PlaneCylinderType
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# The type of a disoriented Klein bottle

The Klein bottle fibres over the circle with a circle as fibre.  An odd number of parallel fibres
are the seams of a disorientation, whose regions are annuli in a ring.

## Main result

* `ClarkMorrisonWalker.SmoothSurface.exists_hasType_kleinBottle`.
-/

open Set Topology Module Manifold Filter Sum FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothSurface

variable {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold J ∞ S] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {f : S ≃ₘ^∞⟮J, J⟯ S} {π : S × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ S] [ChartedSpace H' M] in
/-- Going round the mapping torus changes the height by a multiple of `k`. -/
theorem exists_height_eq (hπ : MappingTorusB.IsPresentation f.toHomeomorph π) (k : ℕ)
    {p q : S × ℝ} (h : π p = π q) : ∃ n : ℤ, height k q = height k p + (k * n : ℤ) := by
  obtain ⟨n, rfl⟩ := hπ.apply_eq_iff.1 h
  refine ⟨n, ?_⟩
  show (k : ℝ) * (p.2 + n) = k * p.2 + _
  push_cast
  ring

omit [FiniteDimensional ℝ E] [IsManifold J ∞ S] [ChartedSpace H' M] in
/-- The points at the heights in `T` have the same image as those at the heights in `T` up to
multiples of `k`. -/
theorem image_height (hπ : MappingTorusB.IsPresentation f.toHomeomorph π) (k : ℕ) (T : Set ℝ) :
    π '' {p | ∃ n : ℤ, height k p + (k * n : ℤ) ∈ T} = π '' {p | height k p ∈ T} := by
  refine Subset.antisymm ?_ (image_mono fun p hp => ⟨0, by simpa using hp⟩)
  rintro _ ⟨p, ⟨n, hn⟩, rfl⟩
  refine ⟨MappingTorusB.shift f.toHomeomorph n p, ?_, hπ.apply_shift n p⟩
  have h : height k (MappingTorusB.shift f.toHomeomorph n p) = height k p + (k * n : ℤ) := by
    show (k : ℝ) * (p.2 + n) = k * p.2 + _
    push_cast
    ring
  rw [mem_ofPred_eq, h]
  exact hn

omit [FiniteDimensional ℝ E] [IsManifold J ∞ S] in
/-- What lies between two neighbouring seams is an open annulus. -/
theorem isOfType_image_height (hπ : MappingTorusB.IsPresentation f.toHomeomorph π)
    (e : Circle ≃ₜ S) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    Surface.IsOfType ↥(π '' {p | height k p ∈ Ioo (j : ℝ) (j + 1)}) 0 0 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let σ := orderIsoIooNegOneOne ℝ
  have hσ : IsOpenEmbedding fun u : ℝ => (σ u : ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp σ.toHomeomorph.isOpenEmbedding
  let a : ℝ ≃ₜ ℝ := affineHomeomorph (1 / (2 * k)) ((j + 1 / 2) / k) (by positivity)
  have ha : ∀ u, k * a u = j + 1 / 2 + u / 2 := fun u => by
    show (k : ℝ) * (1 / (2 * k) * u + (j + 1 / 2) / k) = _
    field_simp
    ring
  let g : Circle × ℝ → S × ℝ := Prod.map e (a ∘ fun u => (σ u : ℝ))
  have hg : IsOpenEmbedding g := e.isOpenEmbedding.prodMap (a.isOpenEmbedding.comp hσ)
  have hrange : range g = {p | height k p ∈ Ioo (j : ℝ) (j + 1)} := by
    ext p
    constructor
    · rintro ⟨⟨z, u⟩, rfl⟩
      have h : height k (g (z, u)) = j + 1 / 2 + (σ u : ℝ) / 2 := ha _
      obtain ⟨h1, h2⟩ := (σ u).2
      rw [mem_ofPred_eq, h]
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have hv : 2 * (height k p - j - 1 / 2) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith
      refine ⟨(e.symm p.1, σ.symm ⟨_, hv⟩), Prod.ext (e.apply_symm_apply _) ?_⟩
      show a (σ (σ.symm ⟨_, hv⟩)) = p.2
      rw [σ.apply_symm_apply]
      refine mul_left_cancel₀ hk'.ne' ((ha _).trans ?_)
      show _ = height k p
      ring
  have hinj : InjOn π (range g) := by
    rw [hrange]
    refine (hπ.injOn_Ico (j / k)).mono fun p hp => ?_
    have h1 : (j : ℝ) < k * p.2 := hp.1
    have h2 : (k : ℝ) * p.2 < j + 1 := hp.2
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨by rw [div_le_iff₀ hk']; linarith, ?_⟩
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hk']
    linarith
  have hemb : IsOpenEmbedding (π ∘ g) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hπ.continuous.comp hg.continuous)
      (fun x y h => hg.injective (hinj ⟨x, rfl⟩ ⟨y, rfl⟩ h)) (hπ.isOpenMap.comp hg.isOpenMap)
  refine Surface.isOfType_circle_prod_real.of_homeomorph
    (hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_))
  rw [range_comp, hrange]

/-- **The type of a disoriented mapping torus** of a circle: annuli in a ring. -/
theorem hasType_mappingTorus {oS : Manifold.Orientation J S} (hf : oS.Reverses oS f)
    (hπ : MappingTorusB.IsPresentation f.toHomeomorph π)
    (hd : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ π) {k : ℕ} (hk : Odd k) (e : Circle ≃ₜ S)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (eS : ZMod k ≃ Y.Seam) (eR : ZMod k ≃ Y.Region)
    (hY : ∀ j b, Y.regionOf (inr (inr (eS j, b))) = eR (bif b then j else j - 1))
    (hdots : ∀ R, Y.dots R = 0) (he : ∀ R, Y.euler R = 0) :
    HasType (mappingTorus hf hπ hd hk) Y := by
  have hk0 := hk.pos
  have : NeZero k := ⟨hk0.ne'⟩
  let lev : S × ℝ → ZMod k := fun p => (⌊height k p⌋ : ZMod k)
  have hlev : ∀ p q, π p = π q → lev p = lev q := fun p q h => by
    obtain ⟨n, hn⟩ := exists_height_eq hπ k h
    show (⌊height k p⌋ : ZMod k) = (⌊height k q⌋ : ZMod k)
    rw [hn, Int.floor_add_intCast]
    simp
  have hcont : Continuous (height k : S × ℝ → ℝ) := (contMDiff_height (J := J) k).continuous
  have himg : ∀ T : Set ℝ, IsConnected T → IsConnected (π '' {p | height k p ∈ T}) := fun T hT => by
    have : ConnectedSpace S := e.surjective.connectedSpace e.continuous
    refine IsConnected.image ?_ _ hπ.continuous.continuousOn
    have h : {p : S × ℝ | height k p ∈ T} = (fun q : S × ℝ => (q.1, q.2 / k)) '' (univ ×ˢ T) := by
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
      ext p
      refine ⟨fun hp => ⟨(p.1, height k p), ⟨mem_univ _, hp⟩,
        Prod.ext rfl (mul_div_cancel_left₀ _ hk')⟩, ?_⟩
      rintro ⟨q, ⟨-, hq⟩, rfl⟩
      rw [mem_ofPred_eq, height, mul_div_cancel₀ _ hk']
      exact hq
    rw [h]
    exact (isConnected_univ.prod hT).image _ (by fun_prop)
  have hmod : ∀ (m : ℤ) (j : ZMod k), (m : ZMod k) = j ↔ ∃ n : ℤ, m + k * n = j.val := by
    intro m j
    have h : ((j.val : ℤ) : ZMod k) = j := by simp
    rw [← h, ZMod.intCast_eq_intCast_iff_dvd_sub, h]
    exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩
  have hseam : ∀ j, {p : S × ℝ | (∃ m : ℤ, height k p = m) ∧ eS (lev p) = eS j} =
      {p | ∃ n : ℤ, height k p + (k * n : ℤ) ∈ ({(j.val : ℝ)} : Set ℝ)} := by
    intro j
    ext p
    simp only [mem_ofPred_eq, eS.apply_eq_iff_eq, mem_singleton_iff, lev]
    constructor
    · rintro ⟨⟨m, hm⟩, h⟩
      rw [hm, Int.floor_intCast, hmod] at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, by rw [hm]; exact_mod_cast hn⟩
    · rintro ⟨n, hn⟩
      have hm : height k p = ((j.val - k * n : ℤ) : ℝ) := by
        push_cast at hn ⊢
        linarith
      exact ⟨⟨_, hm⟩, by rw [hm, Int.floor_intCast, hmod]; exact ⟨n, by ring⟩⟩
  have hregion : ∀ j, {p : S × ℝ | ¬ (∃ m : ℤ, height k p = m) ∧ eR (lev p) = eR j} =
      {p | ∃ n : ℤ, height k p + (k * n : ℤ) ∈ Ioo (j.val : ℝ) (j.val + 1)} := by
    intro j
    ext p
    simp only [mem_ofPred_eq, eR.apply_eq_iff_eq, lev, hmod, mem_Ioo]
    constructor
    · rintro ⟨h0, n, hn⟩
      have h1 : (⌊height k p⌋ : ℝ) < height k p :=
        lt_of_le_of_ne (Int.floor_le _) fun h => h0 ⟨_, h.symm⟩
      have h2 := Int.lt_floor_add_one (height k p)
      have hn' : (⌊height k p⌋ : ℝ) + (k * n : ℤ) = j.val := by exact_mod_cast hn
      exact ⟨n, by linarith, by linarith⟩
    · rintro ⟨n, h1, h2⟩
      have h3 : ⌊height k p + (k * n : ℤ)⌋ = j.val :=
        Int.floor_eq_iff.2 ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
      refine ⟨?_, n, by rw [← h3, Int.floor_add_intCast]⟩
      rintro ⟨m, hm⟩
      rw [hm, ← Int.cast_add, Int.floor_intCast] at h3
      rw [hm, ← Int.cast_add, h3] at h1
      exact absurd h1 (by simp)
  refine hasType_descend Y (fun p => eS (lev p)) (fun p => eR (lev p))
    (fun p q h _ => congrArg eS (hlev p q h)) (fun p q h _ => congrArg eR (hlev p q h))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rintro p ⟨m, hm⟩
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
      (show height k p ∈ Ioo (m - 1 : ℝ) (m + 1) by rw [hm]; constructor <;> linarith))]
    rintro q hq ⟨m', hm'⟩
    rw [mem_preimage, hm'] at hq
    have h1 : m - 1 < m' := by exact_mod_cast hq.1
    have h2 : m' < m + 1 := by exact_mod_cast hq.2
    obtain rfl : m' = m := by omega
    exact congrArg (fun t : ℝ => eS (⌊t⌋ : ZMod k)) (hm'.trans hm.symm)
  · intro p hp
    have h0 : (⌊height k p⌋ : ℝ) < height k p :=
      lt_of_le_of_ne (Int.floor_le _) fun h => hp ⟨_, h.symm⟩
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
      (show height k p ∈ Ioo (⌊height k p⌋ : ℝ) (⌊height k p⌋ + 1) from
        ⟨h0, Int.lt_floor_add_one _⟩))] with q hq
    exact congrArg (fun m : ℤ => eR (m : ZMod k)) (Int.floor_eq_iff.2 ⟨hq.1.le, hq.2⟩)
  · intro z
    obtain ⟨j, rfl⟩ := eS.surjective z
    refine (congrArg (fun A => IsConnected (π '' A)) (hseam j)).mpr ?_
    rw [image_height hπ]
    exact himg _ isConnected_singleton
  · intro R
    obtain ⟨j, rfl⟩ := eR.surjective R
    refine (congrArg (fun A => IsConnected (π '' A)) (hregion j)).mpr ?_
    rw [image_height hπ]
    exact himg _ (isConnected_Ioo (by linarith))
  · rintro p ⟨m, hm⟩
    have hdiff : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (height k) p :=
      (contMDiff_height k).mdifferentiable (by simp) p
    have hd := (hdiff.hasMFDerivAt.sub (hasMFDerivAt_const (m : ℝ) p))
    refine ⟨fun q => height k q - m, sub_eq_zero.2 hm, hd.mdifferentiableAt, ?_, ?_⟩
    · exact congrArg (fun D : E × ℝ →L[ℝ] ℝ => {v | 0 < D v})
        (hd.mfderiv.trans (sub_zero (mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (height k) p))).symm
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (show height k p ∈ Ioo (m - 1 : ℝ) (m + 1) by rw [hm]; constructor <;> linarith))]
        with q hq hqs
      rw [hY]
      refine congrArg eR ?_
      have hp : lev p = m := by
        show (⌊height k p⌋ : ZMod k) = m
        rw [hm, Int.floor_intCast]
      rw [hp]
      by_cases hpos : (m : ℝ) < height k q
      · have h1 : ⌊height k q⌋ = m := Int.floor_eq_iff.2 ⟨hpos.le, hq.2⟩
        rw [decide_eq_true (sub_pos.2 hpos)]
        exact congrArg _ h1
      · have h1 : ⌊height k q⌋ = m - 1 := by
          refine Int.floor_eq_iff.2 ⟨by push_cast; exact hq.1.le, ?_⟩
          push_cast
          have := lt_of_le_of_ne (not_lt.1 hpos) fun h => hqs ⟨m, h⟩
          linarith
        rw [decide_eq_false fun h => hpos (sub_pos.1 h)]
        show (⌊height k q⌋ : ZMod k) = m - 1
        rw [h1, Int.cast_sub, Int.cast_one]
  · intro R
    obtain ⟨j, rfl⟩ := eR.surjective R
    refine ⟨hdots _, 0, 2, ?_, by rw [he]; norm_num⟩
    refine (congrArg (fun A => Surface.IsOfType ↥(π '' A) 0 0 2) (hregion j)).mpr ?_
    rw [image_height hπ]
    exact isOfType_image_height hπ e hk0 j.val

/-- **The Klein bottle is disoriented** with any odd number of annuli in a ring as its type. -/
theorem exists_hasType_kleinBottle {k : ℕ} (hk : Odd k)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (eS : ZMod k ≃ Y.Seam) (eR : ZMod k ≃ Y.Region)
    (hY : ∀ j b, Y.regionOf (inr (inr (eS j, b))) = eR (bif b then j else j - 1))
    (hdots : ∀ R, Y.dots R = 0) (he : ∀ R, Y.euler R = 0) :
    ∃ d : Khovanov.DisorientedManifold (𝓡∂ 2) Manifold.KleinBottle, HasType d Y :=
  ⟨_, hasType_mappingTorus CircleOverHalfSpace.reverses_reflection KleinBottle.isPresentation_proj
    KleinBottle.isLocalDiffeomorph_proj hk CircleOverHalfSpace.ofCircle.toHomeomorph Y eS eR hY
    hdots he⟩

end ClarkMorrisonWalker.SmoothSurface
