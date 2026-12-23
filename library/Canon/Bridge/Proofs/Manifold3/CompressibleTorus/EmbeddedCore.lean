/-
Domains bounded by tori that are embedded in a closed irreducible 3-manifold without
incompressible tori.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Atoroidal
import Canon.Lemmas.Manifold3.DehnFilling

/-!
# Embedded cores in manifolds without incompressible tori

A core bounded by bicollared tori, as a cusped hyperbolic manifold has it, that is embedded with a
neighbourhood in a closed irreducible 3-manifold in which no collared torus is injective on
fundamental groups is either traded for a solid torus (the manifold is a Dehn filling of the outer
side of one of the tori), or an embedding homotopic to the given one exhibits the manifold as a
Dehn filling of the core.

## Main results

* `Manifold3.CompressibleTorus.exists_isDehnFillingVia_of_isOpenEmbedding`
-/

noncomputable section

open Set Topology Function

universe u

namespace Manifold3.CompressibleTorus

/-- **Embedded cores in manifolds without incompressible tori.** A core bounded by bicollared tori
that is embedded with a neighbourhood in a closed connected irreducible 3-manifold in which no
collared torus is injective on fundamental groups has a torus whose outer side, missing the core,
fills to the manifold with one solid torus, or the manifold is a Dehn filling of the core along an
embedding homotopic to the given one. -/
theorem exists_isDehnFillingVia_of_isOpenEmbedding {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hirr : Manifold3.IsIrreducible M)
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι] {C U : Set X} (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : IsCompact C) (hCc : IsConnected C)
    {e : ι → Circle × Circle × ℝ → X} (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2.2 ≤ 0)
    (hdis : Pairwise (Disjoint on fun i => range (e i)))
    (hfr : frontier C ⊆ ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0))
    {Ψ : C(U, M)} (hΨ : IsOpenEmbedding Ψ) :
    (∃ (i : ι) (V : Set M) (j : C(V, M)) (c : Circle → V) (δ : ℝ), IsClosed V ∧ 0 < δ ∧
      frontier V ⊆ Ψ '' (Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0)) ∧
      (∀ p : Circle × Circle × ℝ, |p.2.2| < δ →
        ∃ hp : e i p ∈ U, Ψ ⟨e i p, hp⟩ ∈ V ↔ 0 ≤ p.2.2) ∧
      (Ψ '' (Subtype.val ⁻¹' C)) ∩ V ⊆
        Ψ '' (Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0)) ∧
      Manifold3.IsDehnFillingVia j (fun _ : Unit => Subtype.val ⁻¹'
        (Ψ '' (Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0))))
        (fun _ => c)) ∨
    ∃ (j : C(C, M)) (c : ι → Circle → C),
      (Ψ.comp ⟨inclusion hCU, continuous_inclusion hCU⟩).Homotopic j ∧
      Manifold3.IsDehnFillingVia j
        (fun i => Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0)) c := by
  have hlev : ∀ i (q : Circle × Circle), e i (q.1, q.2, 0) ∈ C := fun i q => (hside i _).2 le_rfl
  have hsh : ∀ i, ∃ h : ℝ → ℝ,
      IsOpenEmbedding (fun p : Circle × Circle × ℝ => e i (p.1, p.2.1, h p.2.2)) ∧ h 0 = 0 ∧
        (∀ t, h t ≤ 0 ↔ t ≤ 0) ∧ (∀ t, 0 ≤ h t ↔ 0 ≤ t) ∧ ∀ p : Circle × Circle × ℝ, e i (p.1, p.2.1, h p.2.2) ∈ U := by
    intro i
    obtain ⟨h, hh, h0, hle, hge, hmem⟩ := exists_shrink (e := e i ∘ Homeomorph.prodAssoc _ _ _)
      ((he i).comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding) hU fun q => hCU (hlev i q)
    exact ⟨h, hh.comp (Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding, h0, hle, hge,
      fun p => hmem ((p.1, p.2.1), p.2.2)⟩
  choose h hh h0 hle hge hmem using hsh
  let lift : ι → Circle × Circle × ℝ → U := fun i p => ⟨_, hmem i p⟩
  have hlift : ∀ i, IsOpenEmbedding (lift i) := fun i =>
    IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal (hh i)
  let incl : C(C, M) := Ψ.comp ⟨inclusion hCU, continuous_inclusion hCU⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hCc.isPreconnected
  have : Nonempty C := hCc.nonempty.to_subtype
  have hinj : Injective incl := hΨ.injective.comp (inclusion_injective hCU)
  have hincl : IsClosedEmbedding incl := incl.continuous.isClosedEmbedding hinj
  have hlevel : ∀ i, (range fun q : Circle × Circle => Ψ (lift i (q.1, q.2, 0))) =
      incl '' (Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0)) := fun i => by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨e i (q.1, q.2, 0), hlev i q⟩, ⟨q, rfl⟩, ?_⟩
      exact congrArg Ψ (Subtype.ext (by simp [lift, h0 i]))
    · rintro ⟨z, ⟨q, hq⟩, rfl⟩
      exact ⟨q, congrArg Ψ (Subtype.ext (by simpa [lift, h0 i] using hq))⟩
  have hsides : ∀ i p, Ψ (lift i p) ∈ range incl ↔ p.2.2 ≤ 0 := fun i p => by
    constructor
    · rintro ⟨z, hz⟩
      have hz' : (z : X) = e i (p.1, p.2.1, h i p.2.2) := congrArg Subtype.val (hΨ.injective hz)
      exact (hle i _).1 ((hside i _).1 (hz' ▸ z.2))
    · exact fun hp => ⟨⟨_, (hside i (p.1, p.2.1, h i p.2.2)).2 ((hle i _).2 hp)⟩, rfl⟩
  have key := exists_isDehnFillingVia_of_forall_not_injective hirr hnt (C := range incl)
    hincl.isClosed_range (isPreconnected_range incl.continuous) (range_nonempty incl)
    (e := fun i p => Ψ (lift i p)) (fun i => hΨ.comp (hlift i)) hsides ?_ ?_
  rotate_left
  · intro i k hik
    simp only [hlevel]
    refine disjoint_image_of_injective hinj (((hdis hik).mono ?_ ?_).preimage _) <;>
      exact range_subset_iff.2 fun q => mem_range_self _
  · intro y hy
    rw [hincl.isClosed_range.frontier_eq] at hy
    obtain ⟨⟨z, rfl⟩, hy⟩ := hy
    have hz : (z : X) ∈ frontier C := by
      refine ⟨subset_closure z.2, fun hzi => hy (mem_interior.2
        ⟨Ψ '' (Subtype.val ⁻¹' interior C), ?_, hΨ.isOpenMap _
          (isOpen_interior.preimage continuous_subtype_val), ⟨inclusion hCU z, hzi, rfl⟩⟩)⟩
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, interior_subset hu⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hfr hz)
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [hlevel]
    exact ⟨z, hi, rfl⟩
  let H : range incl ≃ₜ C := hincl.isEmbedding.toHomeomorph.symm
  let Hs : C(C, range incl) := ⟨H.symm, H.symm.continuous⟩
  have hHs : (⟨Subtype.val, continuous_subtype_val⟩ : C(range incl, M)).comp Hs = incl := rfl
  rcases key with ⟨i, V, j, c, hV, hVfr, hVs, hfill⟩ | ⟨j, c, hj, g, hg⟩
  · let L : Set U := Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0)
    have hL : (range fun q : Circle × Circle => Ψ (lift i (q.1, q.2, 0))) = Ψ '' (L : Set U) := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨lift i (q.1, q.2, 0), ⟨q, by simp [lift, h0 i]⟩, rfl⟩
      · rintro ⟨z, ⟨q, hq⟩, rfl⟩
        exact ⟨q, congrArg Ψ (Subtype.ext (by simpa [lift, h0 i] using hq))⟩
    obtain ⟨δ, hδ, hδh⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → t ∈ range (h i) := by
      have ho : IsOpen (range (h i)) := by
        have h2 : range (h i) = (fun t => e i (1, 1, t)) ⁻¹'
            range fun p : Circle × Circle × ℝ => e i (p.1, p.2.1, h i p.2.2) := by
          ext t
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨(1, 1, s), rfl⟩
          · rintro ⟨p, hp⟩
            exact ⟨p.2.2, congrArg (fun q : Circle × Circle × ℝ => q.2.2) ((he i).injective hp)⟩
        rw [h2]
        exact (hh i).isOpen_range.preimage ((he i).continuous.comp (by fun_prop))
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 ho 0 ⟨0, h0 i⟩
      exact ⟨δ, hδ, fun t ht => hsub (mem_ball_zero_iff.2 (by rwa [Real.norm_eq_abs]))⟩
    refine Or.inl ⟨i, V, j, c, δ, hV, hδ, hVfr.trans hL.subset, fun p hp => ?_, ?_, by
      rw [hL] at hfill
      exact hfill⟩
    · obtain ⟨s, hs⟩ := hδh _ hp
      have hp' : e i p = e i (p.1, p.2.1, h i s) := by rw [hs]
      refine ⟨hp' ▸ hmem i (p.1, p.2.1, s), ?_⟩
      have h2 := hVs (p.1, p.2.1, s)
      simp only [lift] at h2
      simp only [hp']
      rw [h2, ← hs, hge]
    · rw [← hL]
      have hsub : Ψ '' (Subtype.val ⁻¹' C) ⊆ range incl := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
      refine (inter_subset_inter_left V hsub).trans ?_
      let E : (Circle × Circle) × ℝ ≃ₜ Circle × Circle × ℝ := Homeomorph.prodAssoc _ _ _
      exact inter_subset_of_sides (e := fun q => Ψ (lift i (E q)))
        ((hΨ.comp (hlift i)).comp E.isOpenEmbedding) hincl.isClosed_range
        (isPreconnected_range incl.continuous) hVfr (fun q => hsides i _) (fun q => hVs _)
  · refine Or.inr ⟨j.comp Hs, fun i u => H (c i u), ?_, g, ?_⟩
    · have := hj.comp (ContinuousMap.Homotopic.refl Hs)
      rwa [hHs] at this
    · show IsDehnFillingGluing (j ∘ H.symm) g _ _
      convert IsDehnFillingGluing.of_homeomorph H hg using 2 with i
      show _ = H '' (Subtype.val ⁻¹' range fun q : Circle × Circle => Ψ (lift i (q.1, q.2, 0)))
      rw [hlevel]
      ext z
      constructor
      · intro hz
        exact ⟨H.symm z, ⟨z, hz, rfl⟩, H.apply_symm_apply z⟩
      · rintro ⟨w, ⟨z', hz', hw⟩, rfl⟩
        rwa [show H w = z' from H.symm.injective (by
          rw [H.symm_apply_apply]; exact Subtype.ext hw.symm)]

end Manifold3.CompressibleTorus
