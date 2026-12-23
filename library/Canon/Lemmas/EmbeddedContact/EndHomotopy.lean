/-
A surface in a symplectisation is homotopic to one with other ends.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Ends
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Changing the ends of a surface

Maps to a compact manifold that tend to each other at a puncture are joined by a short homotopy near
it.  So a surface in a symplectisation is homotopic to one that equals given surfaces near the
punctures, if these tend to the ends of the first one.

## Main results

* `EmbeddedContact.Parametrisation.exists_homotopy`: the homotopy.
* `EmbeddedContact.Parametrisation.IsEnd.eventually_homotopy`: it stays near the orbits at the ends.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M]

/-- Segments between near points of a space that is mapped to a vector space. -/
theorem segment_mem_nhdsSet_diagonal {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : M → E} (hι : Continuous ι) {B : Set (M × E)}
    (hB : IsOpen B) (h : ∀ x, (x, ι x) ∈ B) :
    {q : M × M | ∀ s ∈ Icc (0 : ℝ) 1, (q.1, ι q.1 + s • (ι q.2 - ι q.1)) ∈ B} ∈
      𝓝ˢ (diagonal M) := by
  refine mem_nhdsSet_iff_forall.2 ?_
  rintro ⟨x, _⟩ (rfl : x = _)
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
  have h1 : Continuous fun r : (M × M) × ℝ => (r.1.1, ι r.1.1 + r.2 • (ι r.1.2 - ι r.1.1)) := by
    fun_prop
  exact h1.continuousAt.eventually (hB.mem_nhds (by simpa using h x))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {u : Parametrisation M}

/-- **The ends of a surface change to given ones** that tend to them, by a homotopy that keeps the
surface near them. -/
theorem Parametrisation.exists_homotopy [IsManifold 𝓘(ℂ) ω u.Domain] [CompactSpace u.Domain]
    [T2Space u.Domain] (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
    {n : u.Domain → u.Domain → ℝ × M}
    (hs : ∀ p ∈ u.punctures, ∀ᶠ z in 𝓝[≠] p,
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (n p) z)
    (hn : ∀ p ∈ u.punctures,
      Tendsto (fun z => ((u.map z).2, (n p z).2)) (𝓝[≠] p) (𝓝ˢ (diagonal M))) :
    ∃ U : ℝ × u.Domain → ℝ × M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ U (univ ×ˢ u.interior) ∧
      (∀ z, U (0, z) = u.map z) ∧
      ∀ p ∈ u.punctures, (∀ᶠ z in 𝓝[≠] p, U (1, z) = n p z) ∧
        (∀ᶠ z in 𝓝[≠] p, ∀ t, (U (t, z)).1 ∈ segment ℝ (u.map z).1 (n p z).1) ∧
        ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ z in 𝓝[≠] p, ∀ t, ((u.map z).2, (U (t, z)).2) ∈ W := by
  have hU : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun q => u.map q.2, fun q _ => isEmptyElim (u.map q.2).2, fun z => rfl,
      fun p _ => isEmptyElim (u.map p).2⟩
  obtain ⟨k, ι, V, ρ, hι, hV, hρ, hιV, hρι⟩ := Manifold.exists_smooth_retraction (n := 3) (M := M)
  have hdisc : ∀ p ∈ u.punctures, ∃ D : Set u.Domain, IsOpen D ∧ p ∈ D ∧ ∀ z ∈ D, z ≠ p →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (n p) z ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ι (u.map z).2 + s • (ι (n p z).2 - ι (u.map z).2) ∈ V := fun p hp => by
    obtain ⟨D, hD, hDo, hpD⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 ((hs p hp).and
      (hn p hp (segment_mem_nhdsSet_diagonal hι.continuous (hV.preimage continuous_snd) hιV))))
    exact ⟨D, hDo, hpD, hD⟩
  choose! D hDo hpD hD using hdisc
  obtain ⟨E, hE, hEd⟩ := u.punctures.finite_toSet.t2_separation
  have hN : ∀ z, ∃ x : ℝ × M, ∀ p ∈ u.punctures, z ∈ D p ∩ E p → x = n p z := fun z => by
    by_cases hz : ∃ p ∈ u.punctures, z ∈ D p ∩ E p
    · obtain ⟨p, hp, hz⟩ := hz
      exact ⟨n p z, fun p' hp' hz' => by rw [hEd.elim_set hp hp' z hz.2 hz'.2]⟩
    · exact ⟨u.map z, fun p hp hz' => absurd ⟨p, hp, hz'⟩ hz⟩
  choose N hN using hN
  have hG : IsOpen (⋃ p ∈ u.punctures, D p ∩ E p) :=
    isOpen_biUnion fun p hp => (hDo p hp).inter (hE p).2
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    hG.isClosed_compl u.punctures.finite_toSet.isClosed
    (disjoint_left.2 fun z hz hp => hz (mem_biUnion hp ⟨hpD z hp, (hE z).1⟩))
  have hβs : ∀ (t : ℝ) (z : u.Domain), Real.smoothTransition t * β z ∈ Icc (0 : ℝ) 1 := fun t z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg t) (hβ z).1,
      mul_le_one₀ (Real.smoothTransition.le_one t) (hβ z).1 (hβ z).2⟩
  let U : ℝ × u.Domain → ℝ × M := fun q =>
    ((u.map q.2).1 + (Real.smoothTransition q.1 * β q.2) • ((N q.2).1 - (u.map q.2).1),
      ρ (ι (u.map q.2).2 + (Real.smoothTransition q.1 * β q.2) • (ι (N q.2).2 - ι (u.map q.2).2)))
  refine ⟨U, fun q hq => ContMDiffAt.contMDiffWithinAt ?_, fun z => by
    simp [U, Real.smoothTransition.zero, hρι], fun p hp => ?_⟩
  · have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun q => u.map q.2) q :=
      (hu.contMDiffAt (hU.mem_nhds hq.2)).comp q contMDiffAt_snd
    by_cases hz : q.2 ∈ ⋃ p ∈ u.punctures, D p ∩ E p
    · obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨h1, h2⟩ := hD p hp q.2 hz.1 fun e => hq.2 (e ▸ hp)
      have hg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun q => N q.2) q :=
        (h1.congr_of_eventuallyEq ((((hDo p hp).inter (hE p).2).eventually_mem hz).mono
          fun z hz => hN z p hp hz)).comp q contMDiffAt_snd
      have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
          (fun q => Real.smoothTransition q.1 * β q.2) q :=
        (Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp q contMDiffAt_fst).mul
          (β.contMDiff.contMDiffAt.comp q contMDiffAt_snd)
      refine (hf.fst.add (hc.smul (hg.fst.sub hf.fst))).prodMk
        (ContMDiffAt.comp q (hρ.contMDiffAt (hV.mem_nhds ?_)) ((hι.contMDiffAt.comp q hf.snd).add
          (hc.smul ((hι.contMDiffAt.comp q hg.snd).sub (hι.contMDiffAt.comp q hf.snd)))))
      rw [hN q.2 p hp hz]
      exact h2 _ (hβs q.1 q.2)
    · refine hf.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hβ0.filter_mono (nhds_le_nhdsSet hz))] with r hr
      simp [U, hr, hρι]
  · have hz : ∀ᶠ z in 𝓝[≠] p, N z = n p z ∧ β z = 1 := eventually_nhdsWithin_of_eventually_nhds
      (((((hDo p hp).inter (hE p).2).eventually_mem ⟨hpD p hp, (hE p).1⟩).mono
        fun z hz => hN z p hp hz).and (hβ1.filter_mono (nhds_le_nhdsSet hp)))
    refine ⟨hz.mono fun z hz => ?_, hz.mono fun z hz t => ?_, fun W hW => ?_⟩
    · show U (1, z) = n p z
      rw [← hz.1]
      simp [U, hz.2, hρι]
    · rw [segment_eq_image', ← hz.1]
      exact ⟨_, hβs t z, rfl⟩
    · obtain ⟨W', hW', hdW', hW'W⟩ := mem_nhdsSet_iff_exists.1 hW
      have h1 : ContinuousOn (fun q : M × EuclideanSpace ℝ (Fin k) => (q.1, ρ q.2))
          (Prod.snd ⁻¹' V) := continuousOn_fst.prodMk
            (hρ.continuousOn.comp continuousOn_snd fun q hq => hq)
      filter_upwards [hz, hn p hp (segment_mem_nhdsSet_diagonal hι.continuous
        (h1.isOpen_inter_preimage (hV.preimage continuous_snd) hW') fun x =>
          ⟨hιV x, hdW' (by simp [hρι])⟩)] with z hz h2 t
      rw [mem_preimage, ← hz.1] at h2
      exact hW'W (h2 _ (hβs t z)).2

/-- Surfaces near an end are near its orbit, far up or down. -/
theorem Parametrisation.IsEnd.eventually_homotopy {p : u.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : u.IsEnd α p σ C m)
    {n : u.Domain → ℝ × M} {U : ℝ × u.Domain → ℝ × M}
    (hn : Tendsto (fun z => ((σ : ℤ) : ℝ) * (n z).1) (𝓝[≠] p) atTop)
    (hU : ∀ᶠ z in 𝓝[≠] p, ∀ t, (U (t, z)).1 ∈ segment ℝ (u.map z).1 (n z).1)
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ z in 𝓝[≠] p, ∀ t, ((u.map z).2, (U (t, z)).2) ∈ W) (R : ℝ)
    {O : Set M} (hO : O ∈ 𝓝ˢ C) :
    ∀ᶠ z in 𝓝[≠] p, ∀ t, R < ((σ : ℤ) : ℝ) * (U (t, z)).1 ∧ (U (t, z)).2 ∈ O := by
  obtain ⟨K, hK, hCK, hKO⟩ := exists_compact_between h.isCompact isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hO)
  have h1 : {q : M × M | q.1 ∉ K ∨ q.2 ∈ _root_.interior O} ∈ 𝓝ˢ (diagonal M) :=
    ((hK.isClosed.isOpen_compl.preimage continuous_fst).union
      (isOpen_interior.preimage continuous_snd)).mem_nhdsSet.2 fun q (hq : q.1 = q.2) =>
        or_iff_not_imp_left.2 fun h => show q.2 ∈ _ from hq ▸ hKO (not_not.1 h)
  filter_upwards [hU, hn.eventually_gt_atTop R, eventually_nhdsWithin_iff.2 (h.eventually_height R),
    hW _ h1, eventually_nhdsWithin_iff.2 (h.eventually_mem isOpen_interior hCK)]
    with z h2 h3 h4 h5 h6 t
  have h7 : Convex ℝ {x : ℝ | R < ((σ : ℤ) : ℝ) * x} :=
    convex_halfSpace_gt (IsLinearMap.isLinearMap_smul _) R
  exact ⟨h7.segment_subset h4 h3 (h2 t),
    interior_subset ((h5 t).resolve_left (not_not_intro (interior_subset h6)))⟩

end EmbeddedContact
