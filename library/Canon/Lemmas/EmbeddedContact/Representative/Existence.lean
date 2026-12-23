/-
Existence of representatives of relative classes with given braids near their boundaries.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.BraidNumbers
import Canon.Lemmas.EmbeddedContact.Representative.BraidCollar
import Canon.Lemmas.EmbeddedContact.Representative.SameClass
import Canon.Lemmas.EmbeddedContact.Representative.Transverse

/-!
# Existence of transverse representatives

The relative classes of two surfaces in `ℝ × M` with ends at closed orbits are represented by
compact surfaces in `[-1, 1] × M` that meet transversally and form disjoint braids near their
boundaries.

## Main results

* `EmbeddedContact.isRepresentative_of_homotopy`: representatives with a homotopic projection to
  `M`.
* `EmbeddedContact.exists_isRepresentative`: two transverse representatives with a linking number.
-/

universe u

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The support of the total multiplicities of finitely many orbits. -/
private theorem support_sum_single_union {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {σ : ι → ℤˣ}
    {C : ι → κ} {m : ι → ℕ} (hm : ∀ p ∈ s, 0 < m p) :
    (∑ p ∈ s with σ p = 1, Finsupp.single (C p) (m p)).support ∪
      (∑ p ∈ s with σ p = -1, Finsupp.single (C p) (m p)).support = s.image C := by
  ext c
  simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finset.mem_image,
    Finset.sum_eq_zero_iff, ne_eq, not_forall, Finset.mem_filter, exists_prop]
  constructor
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩) <;>
    exact ⟨p, hp.1, by_contra fun h' => h (Finsupp.single_eq_of_ne' h')⟩
  · rintro ⟨p, hp, rfl⟩
    rcases Int.units_eq_one_or (σ p) with h | h
    · exact .inl ⟨p, ⟨hp, h⟩, by simpa using (hm p hp).ne'⟩
    · exact .inr ⟨p, ⟨hp, h⟩, by simpa using (hm p hp).ne'⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}
  {σ : u.Domain → ℤˣ} {C : u.Domain → Set M} {m : u.Domain → ℕ}

/-- **Representatives by a homotopy**: a compact surface in `[-1, 1] × M` represents the class of
a surface in `ℝ × M` with the same domain if it covers the same orbits and the projections to `M`
are homotopic. -/
theorem isRepresentative_of_homotopy [T2Space M] (hα : IsContactForm o α)
    (hσ : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (m p)) {f : u.Domain → ℝ × M}
    (hf : IsBoundedSurface α (u.withMap f))
    (hr : ∀ p ∈ u.punctures, (u.withMap f).IsRim α p (σ p) (C p) (m p)) {F : ℝ × u.Domain → M}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ u.interior)) (h0 : ∀ z ∈ u.interior, F (0, z) = (u.map z).2)
    (h1 : ∀ z ∈ u.interior, F (1, z) = (f z).2)
    (hend : ∀ p ∈ u.punctures, ∀ O ∈ 𝓝ˢ (C p), ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, F (t, z) ∈ O) :
    IsRepresentative α u (u.withMap f) := by
  classical
  have : IsManifold 𝓘(ℂ) ω u.Domain := hf.isManifold
  have : CompactSpace u.Domain := hf.compactSpace
  have : T2Space u.Domain := hf.t2Space
  refine ⟨hf, _, _, ⟨σ, C, m, hσ, rfl, rfl⟩, ⟨σ, C, m, hr, rfl, rfl⟩, ?_⟩
  have hC {p : u.Domain} (hp : p ∈ u.punctures) : IsClosed (C p) := by
    obtain ⟨-, γ, T, -, hγ, hC, -⟩ := hσ p hp
    exact (isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, hC⟩).isClosed
  rw [support_sum_single_union fun p hp => (hσ p hp).1, Finset.set_biUnion_finset_image]
  exact hasSameClass_of_homotopy (isClosed_biUnion_finset fun p hp => hC hp) hF h0 h1
    fun p hp O hO => hend p hp O (nhdsSet_mono (subset_biUnion_of_mem (u := C) hp) hO)

/-- A framed surface has a representative with given braids near its boundary. -/
theorem IsFramedSurface.exists_hasBraidCollar [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hu : IsFramedSurface α ψ u) (hσ : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (m p))
    {γ : u.Domain → ℝ → M} {T : u.Domain → ℝ} {Ψ : u.Domain → ℝ × ℂ → M}
    (hΨ : ∀ p ∈ u.punctures, range (γ p) = C p ∧ IsDirectedTube α ψ (γ p) (T p) (Ψ p)) (c : ℂ) :
    ∃ (f : u.Domain → ℝ × M) (F : ℝ × u.Domain → M) (θ₀ : u.Domain → ℝ),
      IsBoundedSurface α (u.withMap f) ∧
      (∀ p ∈ u.punctures, HasBraidCollar (S := u.withMap f) (Ψ p) (σ p) (m p) (θ₀ p) c p) ∧
      ContinuousOn F (univ ×ˢ u.interior) ∧ (∀ z, F (0, z) = (u.map z).2) ∧
      (∀ z, F (1, z) = (f z).2) ∧
      ∀ p ∈ u.punctures, ∀ O ∈ 𝓝ˢ (C p), ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, F (t, z) ∈ O := by
  obtain ⟨h, F, θ₀, hh, hh1, hF, hF0, hp⟩ := hu.exists_braid_ends hα hσ
    (fun p hp => ⟨(hΨ p hp).2.isReebOrbit, (hΨ p hp).1, (hΨ p hp).2.toIsOrbitTube⟩) fun _ => c
  have hb : ∀ p ∈ u.punctures, HasBraidCollar (S := u.withMap fun z => (h z, F (1, z))) (Ψ p)
      (σ p) (m p) (θ₀ p) c p := fun p hp' => (hp p hp').1.mono fun r hr t =>
    Prod.ext (hr t).1 (hr t).2
  obtain ⟨h1, h2, h3, -⟩ := hu
  refine ⟨fun z => (h z, F (1, z)), F, θ₀, ⟨h1, h2, h3, hh.prodMk ?_,
    fun z hz => abs_lt.1 (hh1 z hz), fun p hp' => ⟨σ p, range (γ p), m p, (hb p hp').isRim
      (hσ p hp').1 (hΨ p hp').2.isReebOrbit (hΨ p hp').2.toIsOrbitTube⟩⟩, hb, hF.continuousOn, hF0,
    fun _ => rfl, fun p hp' => (hp p hp').2⟩
  exact hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun z hz => ⟨mem_univ 1, hz⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A homotopy followed by another one. -/
private theorem continuousOn_trans {D : Type*} [TopologicalSpace D] {V : Set D} {F G : ℝ × D → M}
    (hF : ContinuousOn F (univ ×ˢ V)) (hG : ContinuousOn G (univ ×ˢ V))
    (h : ∀ z ∈ V, F (1, z) = G (0, z)) : ContinuousOn (fun q : ℝ × D =>
      if q.1 ≤ 1 / 2 then F (2 * q.1, q.2) else G (2 * q.1 - 1, q.2)) (univ ×ˢ V) := by
  refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
  · have h1 : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
    rw [h1]
    simpa using h q.2 hq.1.2
  · exact hF.comp (by fun_prop) fun q hq => ⟨mem_univ _, hq.1.2⟩
  · exact hG.comp (by fun_prop) fun q hq => ⟨mem_univ _, hq.1.2⟩

/-- **Existence of transverse representatives**: the relative classes of two framed surfaces have
representatives that meet transversally, with disjoint braids near their boundaries. -/
theorem exists_isRepresentative [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    {P : ℝ → M → M} (hP : IsMotion P ψ) (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) :
    ∃ (S S' : Parametrisation M) (l : ℤ), IsRepresentative α u S ∧ IsRepresentative α v S' ∧
      TransverseOn α S.map S'.map (S.interior ×ˢ S'.interior) ∧ HasLinking α ψ S S' l := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · -- all surfaces are empty
    have h0 {w : Parametrisation M} {P : w.Domain → Prop} (z : w.Domain) : P z :=
      isEmptyElim (w.map z).2
    have h1 {w : Parametrisation M} (hw : IsFramedSurface α ψ w) : IsRepresentative α w w :=
      isRepresentative_of_homotopy hα (σ := 1) (C := fun _ => ∅) (m := 0)
        (F := fun q => (w.map q.2).2) h0 ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, h0, h0⟩ h0
          (fun q => isEmptyElim (w.map q.2).2) h0 h0 h0
    exact ⟨u, v, _, h1 hu, h1 hv, fun r => isEmptyElim (u.map r.1).2, 1, fun _ => ∅, 0, 1,
      fun _ => ∅, 0, 0, h0, h0, h0, rfl⟩
  obtain ⟨-, -, -, -, hue⟩ := id hu
  obtain ⟨-, -, -, -, hve⟩ := id hv
  choose! σ C m hσ using hue
  choose! σ' C' m' hσ' using hve
  -- coordinates near the orbits
  have hD (D : Set M) (hD : D ∈ reebOrbits α ∧ IsFrameOn α ψ D) : ∃ (γ : ℝ → M) (T : ℝ)
      (Ψ : ℝ × ℂ → M), range γ = D ∧ IsDirectedTube α ψ γ T Ψ := by
    obtain ⟨⟨γ, T, hγ, rfl⟩, hψ⟩ := hD
    obtain ⟨Ψ, hΨ⟩ := exists_isDirectedTube hα hP hγ hψ
    exact ⟨γ, T, Ψ, rfl, hΨ⟩
  choose! γ T Ψ hΨ using hD
  have hC {w : Parametrisation M} {p : w.Domain} {s : ℤˣ} {D : Set M} {n : ℕ}
      (h : w.IsEnd α p s D n) : D ∈ reebOrbits α := by
    obtain ⟨-, γ, T, -, hγ, hD, -⟩ := h
    exact ⟨γ, T, hγ, hD⟩
  have hΨu := fun p hp => hΨ (C p) ⟨hC (hσ p hp).1, (hσ p hp).2.1⟩
  have hΨv := fun p hp => hΨ (C' p) ⟨hC (hσ' p hp).1, (hσ' p hp).2.1⟩
  obtain ⟨f, F, θ, hf, hfb, hF, hF0, hF1, hFe⟩ :=
    hu.exists_hasBraidCollar hα (fun p hp => (hσ p hp).1) hΨu 1
  obtain ⟨f', F', θ', hf', hfb', hF', hF0', hF1', hFe'⟩ :=
    hv.exists_hasBraidCollar hα (fun p hp => (hσ' p hp).1) hΨv 2
  have hru : ∀ p ∈ u.punctures, (u.withMap f).IsRim α p (σ p) (C p) (m p) := fun p hp => by
    have h1 := (hfb p hp).isRim (hσ p hp).1.1 (hΨu p hp).2.isReebOrbit (hΨu p hp).2.toIsOrbitTube
    rwa [(hΨu p hp).1] at h1
  have hrv {g : v.Domain → ℝ × M} (hg : ∀ p ∈ v.punctures,
      HasBraidCollar (S := v.withMap g) (Ψ (C' p)) (σ' p) (m' p) (θ' p) 2 p) :
      ∀ p ∈ v.punctures, (v.withMap g).IsRim α p (σ' p) (C' p) (m' p) := fun p hp => by
    have h1 := (hg p hp).isRim (hσ' p hp).1.1 (hΨv p hp).2.isReebOrbit (hΨv p hp).2.toIsOrbitTube
    rwa [(hΨv p hp).1] at h1
  -- the surfaces do not meet near their boundaries
  have hd : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures,
      ∀ᶠ r in 𝓝[≠] p ×ˢ 𝓝[≠] p', f r.1 ≠ f' r.2 := fun p hp p' hp' => by
    by_cases h : σ p = σ' p' ∧ C p = C' p'
    · have h1 := hfb' p' hp'
      rw [← h.1, ← h.2] at h1
      exact (hfb p hp).eventually_ne h1 (by norm_num) (hΨu p hp).2
    · have h1 := hC (hσ p hp).1
      have h1' := hC (hσ' p' hp').1
      have h2 : Disjoint ({((σ p : ℤ) : ℝ)} ×ˢ C p) ({((σ' p' : ℤ) : ℝ)} ×ˢ C' p') :=
        disjoint_left.2 fun x hx hx' => h ⟨Units.ext (by exact_mod_cast hx.1.symm.trans hx'.1),
          eq_of_mem_reebOrbits hα h1 h1' hx.2 hx'.2⟩
      obtain ⟨N, N', hN, hN', hCN, hCN', hNN'⟩ := SeparatedNhds.of_isCompact_isCompact
        (isCompact_singleton.prod (isCompact_of_mem_reebOrbits hα h1))
        (isCompact_singleton.prod (isCompact_of_mem_reebOrbits hα h1')) h2
      filter_upwards [((hru p hp).eventually_mem (hN.mem_nhdsSet.2 hCN)).prod_mk
        ((hrv hfb' p' hp').eventually_mem (hN'.mem_nhdsSet.2 hCN'))] with r hr he
      exact disjoint_left.1 hNN' hr.1 (mem_of_eq_of_mem he hr.2)
  obtain ⟨K, H, hK, hKv, hH, hH0, hHK, hH1, ht⟩ := hf.exists_transverseOn hα hf' hd
  have : T2Space v.Domain := hf'.t2Space
  have hKc : IsClosed (X := v.Domain) K := (show IsCompact (X := v.Domain) K from hK).isClosed
  have hK' {p : v.Domain} (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, z ∉ K :=
    mem_nhdsWithin_of_mem_nhds (hKc.isOpen_compl.mem_nhds fun h => hKv h hp)
  have hb : ∀ p ∈ v.punctures,
      HasBraidCollar (S := v.withMap (H 1)) (Ψ (C' p)) (σ' p) (m' p) (θ' p) 2 p := fun p hp => by
    filter_upwards [hfb' p hp, Parametrisation.eventually_endPoint (σ' p) (hK' hp)] with r hr h t
    exact (hHK 1 _ (h t)).trans (hr t)
  have hS' : IsBoundedSurface α (v.withMap (H 1)) := ⟨hf'.isManifold, hf'.compactSpace, hf'.t2Space,
    hH.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun z hz => ⟨mem_univ 1, hz⟩, hH1,
    fun p hp => ⟨_, _, _, hrv hb p hp⟩⟩
  have hk : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ p = σ' p' → C p = C' p' → ∃ k,
      HasRimLinking α ψ (u.withMap f) (v.withMap (H 1)) p p' (σ p) (C p) (m p) (m' p') k :=
    fun p hp p' hp' h1 h2 => by
      have h3 := hb p' hp'
      rw [← h1, ← h2] at h3
      have h4 := (hfb p hp).exists_hasRimLinking h3 (hσ p hp).1.1 (hσ' p' hp').1.1 (by norm_num)
        (hΨu p hp).2
      rwa [(hΨu p hp).1] at h4
  choose! k hk using hk
  have hG := continuousOn_trans hF' hH.continuousOn.snd fun z hz => by
    rw [hF1', hH0]
    rfl
  refine ⟨u.withMap f, v.withMap (H 1), _, isRepresentative_of_homotopy hα (fun p hp => (hσ p hp).1)
    hf hru (hF.mono (prod_mono_left (subset_univ _))) (fun z _ => hF0 z) (fun z _ => hF1 z) hFe,
    isRepresentative_of_homotopy hα (fun p hp => (hσ' p hp).1) hS' (hrv hb)
      (hG.mono (prod_mono_left (subset_univ _))) (fun z _ => ?_) (fun z _ => ?_)
        fun p hp O hO => ?_, ht, σ, C, m, σ', C', m', k, hru, hrv hb, hk, rfl⟩
  · simp [hF0']
  · norm_num
  · filter_upwards [hFe' p hp O hO, hK' hp] with z hz hzK t ht
    split_ifs with h
    · exact hz _ ⟨by linarith [ht.1], by linarith⟩
    · rw [hHK _ z hzK]
      exact (hF1' z).symm ▸ hz 1 ⟨zero_le_one, le_rfl⟩

end EmbeddedContact
