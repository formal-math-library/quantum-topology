/-
The relative intersection number does not change when the first surface is deformed.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Additive
import Canon.Lemmas.EmbeddedContact.StandardEnd

/-!
# Deformations of a punctured surface

## Main results

* `EmbeddedContact.HasRelativeIntersection.of_homotopy`: a homotopy of the first surface that keeps
  its ends near their orbits does not change the relative intersection number.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {u v : Parametrisation M} {φ : M → M} {g : v.Domain → ℝ × M}

/-- Near a puncture a pushed surface is the moved one. -/
theorem IsPushed.eventually_eq [T2Space v.Domain] (h : IsPushed v φ g) {a : v.Domain}
    (ha : a ∉ v.interior) :
    ∀ᶠ z in 𝓝 a, z ∈ v.interior → g z = ((v.map z).1, φ (v.map z).2) := by
  obtain ⟨-, K, H, hK, hKv, -, hH, hHK⟩ := h
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => ha (hKv h)] with z hz hzi
  exact (hH z hzi).2.symm.trans (hHK 1 ⟨zero_le_one, le_rfl⟩ z ⟨hzi, hz⟩)

/-- The first and the last map of a family are joined by it when all meetings with a second map lie
in a compact set. -/
theorem areJoined_homotopy [T1Space u.Domain] {D : Type*} [TopologicalSpace D] {f : D → ℝ × M}
    {U : ℝ × u.Domain → ℝ × M}
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ U (univ ×ˢ u.interior))
    {K : Set (D × u.surface)} (hK : IsCompact K)
    (hKm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a (b : u.surface), f a = U (t, b) → (a, b) ∈ K) :
    AreJoined f (fun z : u.surface => U (0, z)) fun z => U (1, z) := by
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × u.surface => U (Real.smoothTransition (3 * p.1 - 1), p.2) := fun p =>
    (hU.contMDiffAt ((isOpen_univ.prod u.surface.isOpen).mem_nhds ⟨mem_univ _, p.2.2⟩)).comp p
      (((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).contMDiff.comp contMDiff_fst).prodMk
          (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffAt
  refine ⟨_, hH.continuous, fun t ht b => ?_, fun t ht b => ?_, ⟨K, hK, fun t a b h =>
    hKm _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ a b h⟩, ∅,
    isCompact_empty, fun t b _ => hH.contMDiffAt⟩
  · simp only [Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)]
  · simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- A framed surface with another map that has the same ends is framed. -/
theorem IsFramedSurface.withMap (h : IsFramedSurface α ψ u) {f : u.Domain → ℝ × M}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior)
    (he : ∀ p ∈ u.punctures, ∀ σ C m, u.IsEnd α p σ C m → (u.withMap f).IsEnd α p σ C m) :
    IsFramedSurface α ψ (u.withMap f) :=
  ⟨h.1, h.2.1, h.2.2.1, hf, fun p hp => by
    obtain ⟨σ, C, m, h1, h2⟩ := h.2.2.2.2 p hp
    exact ⟨σ, C, m, he p hp σ C m h1, h2⟩⟩

/-- During a homotopy that keeps the ends of a surface near their orbits it meets a pushed surface,
whose orbits are moved off these, in a compact set only. -/
theorem exists_isCompact_meeting_homotopy [T2Space M] [CompactSpace u.Domain] [T2Space u.Domain]
    [CompactSpace v.Domain] [T2Space v.Domain] (hφ : Continuous φ) (hg : IsPushed v φ g)
    (hve : ∀ a ∈ v.punctures, ∃ σ C m, v.IsEnd α a σ C m) {U : ℝ × u.Domain → ℝ × M}
    (hU : ContinuousOn U (univ ×ˢ u.interior))
    (hue : ∀ p ∈ u.punctures, ∃ (σ : ℤˣ) (C : Set M), IsCompact C ∧
      (∀ a ∈ v.punctures, ∀ σ' C' m', v.IsEnd α a σ' C' m' → ∀ x ∈ C, ∀ y ∈ C', x ≠ φ y) ∧
      ∀ (R : ℝ), ∀ O ∈ 𝓝ˢ C, ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1,
        R < ((σ : ℤ) : ℝ) * (U (t, z)).1 ∧ (U (t, z)).2 ∈ O) :
    ∃ K : Set (v.surface × u.surface), IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ (a : v.surface) (b : u.surface), g a = U (t, b) → (a, b) ∈ K := by
  have hne : ∀ {w : Parametrisation M} {z p : w.Domain}, z ∈ w.interior → p ∉ w.interior → z ≠ p :=
    fun hz hp e => hp (e ▸ hz)
  suffices h : ∀ a b, a ∉ v.interior ∨ b ∉ u.interior → ∀ᶠ q : v.Domain × u.Domain in 𝓝 (a, b),
      q.1 ∈ v.interior → q.2 ∈ u.interior → ¬ ∃ t ∈ Icc (0 : ℝ) 1, g q.1 = U (t, q.2) by
    obtain ⟨K, hK, hKm⟩ := Parametrisation.exists_isCompact_of_eventually (u := v) (v := u)
      (P := fun a b => ∃ t ∈ Icc (0 : ℝ) 1, g a = U (t, b)) h
    exact ⟨K, hK, fun t ht a b h => hKm a b ⟨t, ht, h⟩⟩
  intro a b hab
  by_cases hb : b ∈ u.interior
  · -- the height of the pushed surface is large, that of the other one is bounded
    have ha := hab.resolve_right (not_not_intro hb)
    obtain ⟨σ, C, m, h⟩ := hve a (not_not.1 ha)
    have hc : ContinuousOn (fun t => |(U (t, b)).1|) (Icc 0 1) :=
      (continuous_fst.comp_continuousOn (hU.comp (by fun_prop) fun t _ => ⟨mem_univ t, hb⟩)).abs
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    have hO : IsOpen (univ ×ˢ u.interior ∩ (fun q : ℝ × u.Domain => |(U q).1|) ⁻¹' Iio (R + 1)) :=
      (continuous_fst.comp_continuousOn hU).abs.isOpen_inter_preimage
        (isOpen_univ.prod Parametrisation.isOpen_compl_punctures) isOpen_Iio
    obtain ⟨I, W, -, hW, hI, hbW, hIW⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_singleton (x := b)) hO fun q hq => by
        obtain ⟨t, b'⟩ := q
        obtain rfl : b' = b := hq.2
        exact ⟨⟨mem_univ t, hb⟩, (hR ⟨t, hq.1, rfl⟩).trans_lt (lt_add_one R)⟩
    filter_upwards [((hg.eventually_eq ha).and (h.eventually_abs (R + 1))).prod_nhds
      (hW.mem_nhds (hbW rfl))] with q hq hqa hqb hP
    obtain ⟨t, ht, he⟩ := hP
    have h1 : |(U (t, q.2)).1| < R + 1 := (hIW (mk_mem_prod (hI ht) hq.2)).2
    rw [← he, hq.1.1 hqa] at h1
    exact lt_asymm h1 (hq.1.2 (hne hqa ha))
  obtain ⟨σ, C, hC, hCv, h⟩ := hue b (not_not.1 hb)
  by_cases ha : a ∈ v.interior
  · have h1 := (continuous_fst.continuousAt.comp (hg.1.continuousOn.continuousAt
      (Parametrisation.isOpen_compl_punctures.mem_nhds ha))).abs.eventually_lt continuousAt_const
        (lt_add_one |(g a).1|)
    filter_upwards [h1.prod_nhds (eventually_nhdsWithin_iff.1 (h (|(g a).1| + 1) univ univ_mem))]
      with q hq hqa hqb hP
    obtain ⟨t, ht, he⟩ := hP
    refine lt_asymm hq.1 ((hq.2 (hne hqb hb) t ht).1.trans_le ?_)
    rw [← he]
    refine (le_abs_self _).trans_eq ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  · obtain ⟨σ', C', m, h'⟩ := hve a (not_not.1 ha)
    obtain ⟨O, O', hO, hO', hCO, hCO', hOO'⟩ := SeparatedNhds.of_isCompact_isCompact hC
      (h'.isCompact.image hφ) (disjoint_left.2 fun x hx ⟨y, hy, hxy⟩ =>
        hCv a (not_not.1 ha) σ' C' m h' x hx y hy hxy.symm)
    filter_upwards [((hg.eventually_eq ha).and (h'.eventually_mem (hO'.preimage hφ)
      (image_subset_iff.1 hCO'))).prod_nhds
        (eventually_nhdsWithin_iff.1 (h 0 O (hO.mem_nhdsSet.2 hCO)))] with q hq hqa hqb hP
    obtain ⟨t, ht, he⟩ := hP
    refine disjoint_left.1 hOO' (hq.2 (hne hqb hb) t ht).2 ?_
    rw [← he, hq.1.1 hqa]
    exact hq.1.2 (hne hqa ha)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Transversality is symmetric. -/
theorem transverse_symm {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
    [ChartedSpace ℂ D'] {f : D → ℝ × M} {g : D' → ℝ × M}
    (h : Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f g) :
    Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g f := fun b a he => by
  rw [Manifold.sumDeriv_swap]
  exact (h a b he.symm).comp (LinearEquiv.prodComm ℝ ℂ ℂ).surjective

/-- Surfaces that are joined off a compact set of meetings with `g` have as many intersections with
`g`. -/
theorem IsCount.eq_of_areJoined [T2Space M] [CompactSpace M] [CompactSpace u.Domain]
    [T2Space u.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hα : Manifold3.IsContactForm o α) {f f' : u.Domain → ℝ × M} {q q' : ℤ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior)
    (hf' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f' u.interior)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior)
    (hgp : IsProperMap fun w : v.surface => g w) (hq : IsCount α f g q) (hq' : IsCount α f' g q')
    (h : AreJoined (fun w : v.surface => g w) (fun z : u.surface => f z) fun z => f' z) :
    q = q' := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := u.surface) 𝓘(ℝ, ℂ)
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ u.Domain
  have : SigmaCompactSpace u.surface := sigmaCompactSpace_of_locallyCompact_secondCountable
  rw [hq.eq_intersectionNumber hα hf hg, hq'.eq_intersectionNumber hα hf' hg,
    Manifold.intersectionNumber_swap (complexOrientation u.surface),
    Manifold.intersectionNumber_swap (complexOrientation u.surface)]
  exact congrArg _ (h.intersectionNumber_eq (contMDiff_restrict hg) hgp (contMDiff_restrict hf)
    (contMDiff_restrict hf') (transverse_symm (hq.transverse hα hf hg))
    (transverse_symm (hq'.transverse hα hf' hg)))

/-- **Homotopy invariance** of the relative intersection number in the first surface. -/
theorem HasRelativeIntersection.of_homotopy [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {q : ℤ} (h : HasRelativeIntersection α ψ u v q)
    {U : ℝ × u.Domain → ℝ × M}
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ U (univ ×ˢ u.interior))
    (h0 : ∀ z ∈ u.interior, U (0, z) = u.map z)
    (hend : ∀ p ∈ u.punctures, ∀ σ C m, u.IsEnd α p σ C m →
      (u.withMap fun z => U (1, z)).IsEnd α p σ C m ∧
      ∀ (R : ℝ), ∀ O ∈ 𝓝ˢ C, ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1,
        R < ((σ : ℤ) : ℝ) * (U (t, z)).1 ∧ (U (t, z)).2 ∈ O) :
    HasRelativeIntersection α ψ (u.withMap fun z => U (1, z)) v q := by
  obtain ⟨hu, hv, P, hP, hP0, hP1, -⟩ := id h
  have hU1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun z => U (1, z)) u.interior :=
    hU.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun z hz => ⟨mem_univ _, hz⟩
  have hu' := hu.withMap hU1 fun p hp σ C m h => (hend p hp σ C m h).1
  obtain ⟨q', h'⟩ := exists_hasRelativeIntersection_of_motion hα hu' hv hP hP0 hP1
  obtain ⟨ε, h1, h2, hne, Ψ, hΨ, hg, r, hr⟩ := ((h.eventually_eq hα hP hP0 hP1).and
    ((h'.eventually_eq hα hP hP0 hP1).and
      (eventually_exists_isotopy_isCount hα (hu.sum hu') hv hP hP0 hP1))).exists
  obtain ⟨q₁, q₂, hq₁, hq₂, -⟩ := hr.exists_add_eq
  obtain rfl := h1 _ _ hg hq₁
  obtain rfl := h2 _ _ hg hq₂
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := id hu
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := id hv
  have hPε : Continuous (P ε) := hP.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K, hK, hKm⟩ := exists_isCompact_meeting_homotopy hPε hg hv.exists_isEnd hU.continuousOn
    fun p hp => by
      obtain ⟨σ, C, m, hp'⟩ := hu.exists_isEnd p hp
      exact ⟨σ, C, hp'.isCompact, fun a ha σ' C' m' ha' => hne (Sum.inl p)
        (Finset.inl_mem_disjSum.2 hp) a ha σ C m σ' C' m' hp'.inl ha', (hend p hp σ C m hp').2⟩
  have hj := areJoined_homotopy hU hK hKm
  rw [funext fun z : u.surface => h0 z z.2] at hj
  rwa [hq₁.eq_of_areJoined hα hu4 hU1 hg.1 ((Ψ 1).toHomeomorph.isProperMap.comp
    (isProperMap_moved hv4.continuousOn hv.exists_isEnd hPε)) hq₂ hj]

end EmbeddedContact
