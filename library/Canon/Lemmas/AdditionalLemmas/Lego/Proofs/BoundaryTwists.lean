/-
Left-handed Dehn twists about curves parallel to one boundary circle are isotopic.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.ParallelCurves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.UniqueTwist
import Canon.Lemmas.Checks.SurfaceCurves.AnnulusCurves
import Canon.Lemmas.Manifold.InteriorConnected
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Surface.LevelLink

/-!
# Dehn twists about parallel curves

Parallel curves have the same left-handed Dehn twists.  Two curves in the interior which cobound
annuli with one boundary circle are parallel to a third one near that circle.  So there is one
left-handed Dehn twist about all of them.

## Main results

* `AdditionalLemmas.Lego.eq_of_coboundAnnulus`: twists about two parallel curves.
* `AdditionalLemmas.Lego.eq_of_isBoundaryCircle`: twists about two curves parallel to a boundary circle.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Topology Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

section Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [IsManifold I ∞ S] in
/-- An annulus without its boundary circles is open and lies in the interior of the surface. -/
theorem isOpen_image_inside (hE : Module.finrank ℝ E = 2) {f : Circle × unitInterval → S}
    (hf : IsEmbedding f) : IsOpen (f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}) ∧
      f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} ⊆ (I.boundary S)ᶜ := by
  have h := isOpen_cylinder_image (I := I) (f := f ∘ Prod.map id unitInterval.sigmoid) hE
    isOpen_univ
    (hf.continuous.comp (continuous_id.prodMap unitInterval.continuous_sigmoid)).continuousOn
    (hf.injective.comp (injective_id.prodMap unitInterval.sigmoid_injective)).injOn
  have hr : univ ×ˢ Ioo 0 1 = {p : Circle × unitInterval | p.2 ≠ 0 ∧ p.2 ≠ 1} := by
    ext p
    simp [unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
  rwa [image_univ, range_comp, range_prodMap, range_id, unitInterval.range_sigmoid, hr] at h

/-- An annulus at a boundary circle contains a neighbourhood of the circle. -/
theorem range_mem_nhds (hE : Module.finrank ℝ E = 2) {f : Circle × unitInterval → S}
    (hf : IsEmbedding f) (h1 : ∀ z, f (z, 1) ∈ I.boundary S) (z : Circle) :
    range f ∈ 𝓝 (f (z, 1)) := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ho, hob⟩ := isOpen_image_inside (I := I) hE hf
  have hA : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hc : IsClosed (f '' {p | p.2 = 0}) :=
    ((isClosed_singleton.preimage continuous_snd).isCompact.image hf.continuous).isClosed
  obtain ⟨N, hN, hNc, hpre⟩ := Manifold.exists_nhds_isPreconnected_inter_interior I (f (z, 1))
    (hc.isOpen_compl.mem_nhds (x := f (z, 1)) fun ⟨p, hp, e⟩ => zero_ne_one
      ((show p.2 = 0 from hp).symm.trans (congrArg Prod.snd (hf.injective e))))
  -- the interior near the point is inside the annulus
  have hsub : N ∩ I.interior S ⊆ f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} := by
    refine hpre.subset_left_of_subset_union ho hA.isOpen_compl (disjoint_left.2 ?_) ?_ ?_
    · rintro _ ⟨p, -, rfl⟩ h
      exact h (mem_range_self p)
    · rintro x ⟨hx, hxi⟩
      by_cases h : x ∈ range f
      · obtain ⟨⟨w, t⟩, rfl⟩ := h
        refine Or.inl ⟨(w, t), ⟨fun h0 => hNc hx ⟨_, h0, rfl⟩, ?_⟩, rfl⟩
        rintro rfl
        exact disjoint_left.1 (I.disjoint_interior_boundary (M := S)) hxi (h1 w)
      · exact Or.inr h
    · have ht : ∀ᶠ t in 𝓝[≠] (1 : unitInterval), f (z, t) ∈ N ∧ t ≠ 0 ∧ t ≠ 1 :=
        (((hf.continuous.comp (Continuous.prodMk_right z)).continuousAt.eventually hN).filter_mono
          nhdsWithin_le_nhds).and (((eventually_ne_nhds one_ne_zero).filter_mono
            nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)
      obtain ⟨t, ht, h01⟩ := ht.exists
      have hm : f (z, t) ∈ f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} := mem_image_of_mem f h01
      exact ⟨_, ⟨ht, isInteriorPoint_of_notMem_boundary (hob hm)⟩, hm⟩
  refine Filter.mem_of_superset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN)) ?_
  refine ((I.dense_interior (M := S)).open_subset_closure_inter isOpen_interior).trans ?_
  exact closure_minimal (((inter_subset_inter_left _ interior_subset).trans hsub).trans
    (image_subset_range _ _)) hA

/-- **Between two annuli at one boundary circle** there is a curve parallel to both. -/
theorem exists_coboundAnnulus (hE : Module.finrank ℝ E = 2) {c c' d : Set S}
    (hd : d ⊆ I.boundary S) (h : CoboundAnnulus c d) (h' : CoboundAnnulus c' d)
    (hc : Disjoint c (I.boundary S)) :
    ∃ e, Disjoint e (I.boundary S) ∧ CoboundAnnulus c e ∧ CoboundAnnulus e c' := by
  obtain ⟨G, hG, rfl, hG1⟩ := h
  obtain ⟨f, hf, rfl, hf1⟩ := h'
  have hfb : ∀ z, f (z, 1) ∈ I.boundary S := fun z => hd (hf1 ▸ ⟨(z, 1), rfl, rfl⟩)
  have hfc : IsClosed (f '' {p | p.2 = 0}) :=
    ((isClosed_singleton.preimage continuous_snd).isCompact.image hf.continuous).isClosed
  -- near the circle the first annulus is inside the second one
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : unitInterval, s ≠ 0 ∧ s ≠ 1 ∧
      ∀ z t, s ≤ t → G (z, t) ∈ range f ∧ G (z, t) ∉ f '' {p | p.2 = 0} := by
    obtain ⟨u, v, -, hv, hu, h1v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (1 : unitInterval)))
      ((isOpen_interior (s := range f)).inter hfc.isOpen_compl |>.preimage hG.continuous)
      fun p hp => by
        obtain ⟨⟨w, t⟩, ht, e⟩ := hf1.ge (hG1.le ⟨p, hp.2, rfl⟩)
        obtain rfl : t = 1 := ht
        rw [mem_preimage, ← e]
        exact ⟨mem_interior_iff_mem_nhds.2 (range_mem_nhds hE hf hfb w), fun ⟨q, hq, e'⟩ =>
          zero_ne_one ((show q.2 = 0 from hq).symm.trans (congrArg Prod.snd (hf.injective e')))⟩
    obtain ⟨l, hl, hlv⟩ := exists_Ioc_subset_of_mem_nhds (hv.mem_nhds (h1v rfl)) ⟨0, zero_lt_one⟩
    obtain ⟨s, hls, hs1⟩ := exists_between hl
    exact ⟨s, (unitInterval.nonneg'.trans_lt hls).ne', hs1.ne, fun z t ht =>
      ⟨interior_subset (huv ⟨hu (mem_univ z), hlv ⟨hls.trans_le ht, t.2.2⟩⟩).1,
        (huv ⟨hu (mem_univ z), hlv ⟨hls.trans_le ht, t.2.2⟩⟩).2⟩⟩
  have hlev : ∀ {γ : unitInterval → unitInterval} (a : unitInterval), Injective γ →
      Prod.map id γ '' {p : Circle × unitInterval | p.2 = a} = {p | p.2 = γ a} := fun a hγ => by
    ext ⟨z, t⟩
    simp [eq_comm]
  have hmul : ∀ {r : unitInterval}, r ≠ 0 → Injective (r * ·) := fun {r} hr t t' h =>
    Subtype.ext (mul_left_cancel₀ (fun h0 => hr (Subtype.ext h0)) (congrArg Subtype.val h))
  have hemb : ∀ {γ : unitInterval → unitInterval}, Continuous γ → Injective γ →
      IsEmbedding (Prod.map id γ : Circle × unitInterval → _) := fun h h' =>
    .prodMap .id (h.isClosedEmbedding h').isEmbedding
  refine ⟨G '' {p | p.2 = s}, disjoint_left.2 ?_, ⟨G ∘ Prod.map id (s * ·),
    hG.comp (hemb (by fun_prop) (hmul hs0)), ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ h
    exact hs1 ((show p.2 = s from hp).symm.trans (eq_one_of_mem_boundary hE hG hc h))
  · rw [image_comp, hlev 0 (hmul hs0), mul_zero]
  · rw [image_comp, hlev 1 (hmul hs0), mul_one]
  -- the rest of the first annulus, read in the second one
  let γ : unitInterval → unitInterval := fun t =>
    unitInterval.symm (unitInterval.symm s * unitInterval.symm t)
  have hγ : Injective γ := unitInterval.symm_bijective.1.comp ((hmul fun h => hs1 (by
    rw [← unitInterval.symm_symm s, h, unitInterval.symm_zero])).comp unitInterval.symm_bijective.1)
  have hγ0 : γ 0 = s := by simp [γ]
  have hγ1 : γ 1 = 1 := by simp [γ]
  have hle : ∀ t, s ≤ γ t := fun t => by
    rw [← unitInterval.symm_symm s]
    exact unitInterval.strictAnti_symm.antitone unitInterval.mul_le_left
  choose q hq using fun p : Circle × unitInterval => (hs p.1 (γ p.2) (hle p.2)).1
  have hfq : f ∘ q = G ∘ Prod.map id γ := funext hq
  have hqe : IsEmbedding q := hf.of_comp_iff.1 (hfq ▸ hG.comp (hemb (by fun_prop) hγ))
  have hfq' : ∀ a, f '' (q '' {p | p.2 = a}) = G '' {p | p.2 = γ a} := fun a => by
    rw [← image_comp, hfq, image_comp, hlev a hγ]
  have hcob : CoboundAnnulus (q '' {p | p.2 = 0}) {p : Circle × unitInterval | p.2 = 1} :=
    ⟨q, hqe, rfl, hf.injective.image_injective (by rw [hfq', hγ1, hG1, hf1])⟩
  have hσ := unitInterval.symm_bijective.1
  have h1 := Checks.coboundAnnulus_of_subset_annulus (hemb unitInterval.continuous_symm hσ)
    hcob.isSimpleClosedCurve_left (by
      rintro _ ⟨⟨z, t⟩, ht, rfl⟩
      obtain rfl : t = 0 := ht
      have hz := hq (z, 0)
      rw [hγ0] at hz
      have h0 : (q (z, 0)).2 ≠ 0 := fun h => (hs z s le_rfl).2 ⟨_, h, hz⟩
      have h1 : (q (z, 0)).2 ≠ 1 := fun h => by
        obtain ⟨r, hr, e⟩ := (hf1.trans hG1.symm).le (mem_image_of_mem f h)
        exact hs1 ((congrArg Prod.snd (hG.injective (e.trans hz))).symm.trans hr)
      exact ⟨(_, unitInterval.symm (q (z, 0)).2), ⟨fun h => h1 (by simpa using h), fun h => h0 (by
        simpa using h)⟩, Prod.ext rfl (unitInterval.symm_symm _)⟩)
    fun h => LevelLink.not_isContractibleCurve_level 1
      (hcob.isContractibleCurve_iff.1 h.isContractibleCurve)
  have h2 := h1.image hf
  rwa [hfq', hγ0, hlev 1 hσ, unitInterval.symm_one] at h2

/-- Parallel curves in the interior have the same left-handed Dehn twists. -/
theorem isLeftDehnTwist_of_coboundAnnulus {X : ESurface I S} {c d : Set S}
    {φ : HomeoMod X.orientation (∅ : Set S)} (h : IsLeftDehnTwist X.orientation c φ)
    (hcd : CoboundAnnulus c d) (hd : Disjoint d (I.boundary S)) :
    IsLeftDehnTwist X.orientation d φ := by
  obtain ⟨Γ, hΓ⟩ := isParallelIn_of_coboundAnnulus X hcd
    (FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist
      X.finrank_eq_two h) hd
  obtain ⟨q, hq, rfl⟩ := exists_isIsotopy_carry X hΓ disjoint_compl_left
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective φ
  have := isLeftDehnTwist_conj q h
  simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq this
  rwa [hq, one_mul, inv_one, mul_one] at this

end Annulus

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {X : ESurface (𝓡∂ 2) S} {c c' d : Set S} {g n : ℕ}
  {φ φ' : HomeoMod X.orientation (∅ : Set S)}

/-- **Parallel curves have one left-handed Dehn twist.** -/
theorem eq_of_coboundAnnulus (hS : IsOfType S g (n + 1) 0)
    (h : IsLeftDehnTwist X.orientation c φ) (h' : IsLeftDehnTwist X.orientation c' φ')
    (hcc : CoboundAnnulus c c') : φ = φ' :=
  eq_of_isLeftDehnTwist hS (isLeftDehnTwist_of_coboundAnnulus h hcc
    (FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist
      X.finrank_eq_two h')) h'

/-- **A boundary circle has one left-handed Dehn twist** about the curves parallel to it. -/
theorem eq_of_isBoundaryCircle (hS : IsOfType S g (n + 1) 0) (hd : IsBoundaryCircle (𝓡∂ 2) d)
    (hc : CoboundAnnulus c d) (hc' : CoboundAnnulus c' d) (h : IsLeftDehnTwist X.orientation c φ)
    (h' : IsLeftDehnTwist X.orientation c' φ') : φ = φ' := by
  obtain ⟨x, -, rfl⟩ := hd
  obtain ⟨e, he, hce, hec⟩ := exists_coboundAnnulus X.finrank_eq_two
    (connectedComponentIn_subset _ x) hc hc'
    (FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist
      X.finrank_eq_two h)
  exact eq_of_coboundAnnulus hS (isLeftDehnTwist_of_coboundAnnulus h hce he) h' hec

end AdditionalLemmas.Lego
