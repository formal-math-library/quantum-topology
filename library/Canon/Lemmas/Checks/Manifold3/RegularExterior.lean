/-
Exteriors of links as complements of regular neighbourhoods.
-/
import Canon.Lemmas.Knot.CompanionTube
import Canon.Lemmas.Manifold3.LinkTubeExterior
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Exteriors and closed solid tori

A regular neighbourhood of a link in a closed 3-manifold is a union `V` of disjoint closed solid
tori, of which the link is the core, such that the closed complement `N ∖ int V` is a 3-manifold
as well.  The exteriors of the link are the complements `N ∖ int V`.

## Main results

* `Checks.RegularExterior.image_openPart`: the open solid tori are the interior of the closed ones.
* `Checks.RegularExterior.boundary_compl_interior`: the boundary of the closed complement consists
  of the boundary tori.
* `Checks.RegularExterior.isExterior_iff_exists_closedTubes`: exteriors by closed solid tori.
-/

open Function Metric Set TopManifold Topology
open scoped unitInterval

namespace Checks.RegularExterior

variable {N : Type*} [TopologicalSpace N] {n : ℕ}
  {e : Fin n × (Circle × closedBall (0 : ℂ) 1) → N}

/-- An injective continuous map of disjoint open solid tori into a 3-manifold without boundary is
an open map. -/
theorem isOpenMap_of_injective [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {ν : Fin n × (Circle × ℂ) → N} (hν : Continuous ν) (hi : Injective ν) : IsOpenMap ν := by
  intro U hU
  have h : ν '' U = ⋃ i, (fun p => ν (i, p)) '' ((fun p => (i, p)) ⁻¹' U) := by
    ext y
    simp only [mem_image, mem_iUnion, mem_preimage, Prod.exists]
  rw [h]
  exact isOpen_iUnion fun i => (Knot.isOpenEmbedding_of_injective_circleProdComplex
    (hν.comp (Continuous.prodMk_right i))
    (hi.comp (Prod.mk_right_injective i))).isOpenMap _ (hU.preimage (Continuous.prodMk_right i))

/-- The boundary of disjoint solid tori. -/
theorem mem_boundary_iff {p : Fin n × (Circle × closedBall (0 : ℂ) 1)} :
    p ∈ boundary 3 (Fin n × (Circle × closedBall (0 : ℂ) 1)) ↔ ‖(p.2.2 : ℂ)‖ = 1 := by
  have hf : IsOpenEmbedding fun q : closedBall (0 : ℂ) 1 × Circle => (p.1, q.swap) := by
    refine IsOpenEmbedding.comp ⟨isEmbedding_prodMkRight p.1, ?_⟩
      (Homeomorph.prodComm (closedBall (0 : ℂ) 1) Circle).isOpenEmbedding
    have h : range (fun q : Circle × closedBall (0 : ℂ) 1 => (p.1, q)) = Prod.fst ⁻¹' {p.1} := by
      ext ⟨j, q⟩
      simp [eq_comm]
    rw [h]
    exact (isOpen_discrete _).preimage continuous_fst
  have h := mem_boundary_iff_of_isOpenEmbedding (n := 3) hf (p.2.2, p.2.1)
  rw [boundary_solidTorus] at h
  exact h

/-- In a closed 3-manifold the open solid tori are the interior of the closed ones. -/
theorem image_openPart (hN : IsClosedManifold 3 N) (he : Continuous e) (hi : Injective e) :
    e '' {p | ‖(p.2.2 : ℂ)‖ < 1} = interior (range e) := by
  let := hN.chartedSpace
  have := hN.t2Space
  apply subset_antisymm
  · refine interior_maximal (image_subset_range _ _) ?_
    let b : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨Homeomorph.unitBall w,
      ball_subset_closedBall (Homeomorph.unitBall w).2⟩
    have hb : Continuous b := by fun_prop
    have hbi : Injective b := fun w w' h => Homeomorph.unitBall.injective
      (Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h))
    have h : e '' {p | ‖(p.2.2 : ℂ)‖ < 1} =
        range fun q : Fin n × (Circle × ℂ) => e (q.1, q.2.1, b q.2.2) := by
      ext y
      constructor
      · rintro ⟨⟨i, u, w⟩, hw, rfl⟩
        refine ⟨(i, u, Homeomorph.unitBall.symm ⟨w, mem_ball_zero_iff.2 hw⟩), ?_⟩
        simp [b]
      · rintro ⟨⟨i, u, w⟩, rfl⟩
        exact ⟨_, mem_ball_zero_iff.1 (Homeomorph.unitBall w).2, rfl⟩
    rw [h]
    refine (isOpenMap_of_injective (by fun_prop) fun q q' hq => ?_).isOpen_range
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi hq)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    exact Prod.ext h1 (Prod.ext h2 (hbi h3))
  · intro y hy
    obtain ⟨p, rfl⟩ := interior_subset hy
    refine ⟨p, lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2.2.2) fun h1 => ?_, rfl⟩
    have hO : IsOpen (e ⁻¹' interior (range e)) := isOpen_interior.preimage he
    have hE : IsOpenEmbedding fun q : ↥(e ⁻¹' interior (range e)) => e q := by
      refine ⟨(he.isClosedEmbedding hi).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
      have h : range (fun q : ↥(e ⁻¹' interior (range e)) => e q) = interior (range e) := by
        rw [range_comp' e, Subtype.range_coe, image_preimage_eq_of_subset interior_subset]
      rw [h]
      exact isOpen_interior
    have h2 := (mem_boundary_iff_of_isOpenEmbedding (n := 3)
      hO.isOpenEmbedding_subtypeVal ⟨p, hy⟩).1 (mem_boundary_iff.2 h1)
    have h3 := (mem_boundary_iff_of_isOpenEmbedding (n := 3) hE ⟨p, hy⟩).2 h2
    rw [boundary_eq_empty_of_chartedSpace] at h3
    exact h3

/-- The closed solid tori are the closure of their interior. -/
theorem mem_closure (hN : IsClosedManifold 3 N) (he : Continuous e) (hi : Injective e)
    (p : Fin n × (Circle × closedBall (0 : ℂ) 1)) : e p ∈ closure (interior (range e)) := by
  have hw (t : I) : ‖(t : ℝ) • (p.2.2 : ℂ)‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_right t.2.1 (mem_closedBall_zero_iff.1 p.2.2.2)
  let g : I → Fin n × (Circle × closedBall (0 : ℂ) 1) := fun t =>
    (p.1, p.2.1, ⟨(t : ℝ) • (p.2.2 : ℂ), mem_closedBall_zero_iff.2 ((hw t).trans t.2.2)⟩)
  have hg : Continuous g := by fun_prop
  have hp : g 1 = p := by simp [g]
  rw [← image_openPart hN he hi, ← hp]
  refine closure_mono ?_ (image_closure_subset_closure_image (he.comp hg)
    (mem_image_of_mem (e ∘ g) (closure_Iio' ⟨(0 : I), zero_lt_one⟩ ▸ self_mem_Iic)))
  rintro _ ⟨t, ht, rfl⟩
  exact mem_image_of_mem e ((hw t).trans_lt ht)

/-- If the closed complement of disjoint solid tori of a closed 3-manifold is a 3-manifold, its
boundary consists of the boundary tori. -/
theorem boundary_compl_interior (hN : IsClosedManifold 3 N) (he : Continuous e) (hi : Injective e)
    (hW : IsTopologicalManifold 3 ↥(interior (range e))ᶜ) :
    boundary 3 ↥(interior (range e))ᶜ = Subtype.val ⁻¹' range e := by
  let := hN.chartedSpace
  have := hN.t2Space
  ext y
  constructor
  · intro hy
    by_contra hyV
    have hO : IsOpen (range e)ᶜ := (he.isClosedEmbedding hi).isClosed_range.isOpen_compl
    have hsub : (range e)ᶜ ⊆ (interior (range e))ᶜ := compl_subset_compl.2 interior_subset
    have hE : IsOpenEmbedding (inclusion hsub) := by
      refine ⟨IsEmbedding.inclusion hsub, ?_⟩
      rw [range_inclusion]
      exact hO.preimage continuous_subtype_val
    have h1 := (mem_boundary_iff_of_isOpenEmbedding (n := 3) hE ⟨y, hyV⟩).1 hy
    have h2 := (mem_boundary_iff_of_isOpenEmbedding (n := 3)
      hO.isOpenEmbedding_subtypeVal ⟨y, hyV⟩).2 h1
    rw [boundary_eq_empty_of_chartedSpace] at h2
    exact h2
  · rintro ⟨p, hp⟩
    by_contra hy
    obtain ⟨Φ, hΦ⟩ := (hW.2.2 y).resolve_right fun ⟨_, Φ, h1, h2⟩ => hy ⟨Φ, h1, h2⟩
    have hmem : (y : N) ∈ Subtype.val '' Φ.source := mem_image_of_mem _ hΦ
    have hopen : IsOpen (Subtype.val '' Φ.source) := by
      have h := (isOpen_image_and_exists_chart_of_injOn
        ((isClosedManifold_iff_isTopologicalManifold.1 hN).1) Φ.open_target
        (f := fun v => (Φ.symm v : N))
        (continuous_subtype_val.comp_continuousOn Φ.continuousOn_symm)
        fun a ha b hb h => Φ.symm.injOn ha hb (Subtype.ext h)).1
      rwa [← image_image Subtype.val, Φ.symm_image_target_eq_source] at h
    have hsub : Subtype.val '' Φ.source ⊆ (interior (range e))ᶜ := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have hcl : (y : N) ∈ closure (interior (range e)) := hp ▸ mem_closure hN he hi p
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hcl _ hopen hmem
    exact hsub hz hz'

/-- Disjoint closed solid tori whose closed complement is a 3-manifold are part of disjoint open
solid tori: they grow into a collar of the complement. -/
theorem exists_openTubes (hN : IsClosedManifold 3 N) (he : Continuous e) (hi : Injective e)
    (hW : IsTopologicalManifold 3 ↥(interior (range e))ᶜ) :
    ∃ ν : Fin n × (Circle × ℂ) → N, IsOpenEmbedding ν ∧ ∀ p, ν (p.1, p.2.1, ↑p.2.2) = e p := by
  classical
  let := hN.chartedSpace
  have := hN.t2Space
  have := hN.compactSpace
  have : CompactSpace ↥(interior (range e))ᶜ :=
    isCompact_iff_compactSpace.1 isOpen_interior.isClosed_compl.isCompact
  obtain ⟨k, hk, hk0, hkb, -⟩ := exists_boundaryCollar hW
  -- the radial retraction of the plane onto the disc, and the height outside the disc
  have hm (w : ℂ) : 1 ≤ max 1 ‖w‖ := le_max_left _ _
  have hn (w : ℂ) : ‖(max 1 ‖w‖)⁻¹ • w‖ = (max 1 ‖w‖)⁻¹ * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans (hm w)))]
  let ρ : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, hn, inv_mul_le_one₀ (zero_lt_one.trans_le (hm w))]
    exact le_max_right _ _⟩
  have hinv : Continuous fun w : ℂ => (max 1 ‖w‖)⁻¹ :=
    (continuous_const.max continuous_norm).inv₀ fun w => (zero_lt_one.trans_le (hm w)).ne'
  have hρc : Continuous ρ := (hinv.smul continuous_id).subtype_mk _
  let s : ℂ → I := fun w => ⟨1 - (max 1 ‖w‖)⁻¹,
    sub_nonneg.2 (inv_le_one_of_one_le₀ (hm w)),
    sub_le_self _ (inv_nonneg.2 (zero_le_one.trans (hm w)))⟩
  have hsc : Continuous s := (continuous_const.sub hinv).subtype_mk _
  have hρ₁ {w : ℂ} (hw : ‖w‖ ≤ 1) : (ρ w : ℂ) = w := by simp [ρ, max_eq_left hw]
  have hρ₂ {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖(ρ w : ℂ)‖ = 1 := by
    show ‖(max 1 ‖w‖)⁻¹ • w‖ = 1
    rw [hn, max_eq_right hw, inv_mul_cancel₀ (zero_lt_one.trans_le hw).ne']
  let f : Fin n × (Circle × ℂ) → N := fun q => e (q.1, q.2.1, ρ q.2.2)
  have hf : Continuous f := by fun_prop
  have hfW {q : Fin n × (Circle × ℂ)} (hq : 1 ≤ ‖q.2.2‖) : f q ∈ (interior (range e))ᶜ := by
    rw [← image_openPart hN he hi]
    rintro ⟨p, hp, hpe⟩
    rw [hi hpe] at hp
    exact hp.ne (hρ₂ hq)
  let b : {q : Fin n × (Circle × ℂ) // 1 ≤ ‖q.2.2‖} → boundary 3 ↥(interior (range e))ᶜ :=
    fun q => ⟨⟨f q, hfW q.2⟩, by
      rw [boundary_compl_interior hN he hi hW]
      exact mem_range_self (f := e) _⟩
  have hb : Continuous b := ((hf.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  let g : {q : Fin n × (Circle × ℂ) // 1 ≤ ‖q.2.2‖} → N := fun q => (k (b q, s q.1.2.2)).1
  have hg : Continuous g := by fun_prop
  let ν : Fin n × (Circle × ℂ) → N := fun q => if h : 1 ≤ ‖q.2.2‖ then g ⟨q, h⟩ else f q
  have hν₁ {q : Fin n × (Circle × ℂ)} (hq : ‖q.2.2‖ ≤ 1) : ν q = f q := by
    by_cases h : 1 ≤ ‖q.2.2‖
    · have hs : s q.2.2 = 0 := Subtype.ext (by simp [s, max_eq_left hq])
      show dite _ _ _ = _
      rw [dif_pos h]
      show ((k (b ⟨q, h⟩, s q.2.2)) : N) = f q
      rw [hs, hk0]
    · exact dif_neg h
  have hν₂ {q : Fin n × (Circle × ℂ)} (hq : 1 ≤ ‖q.2.2‖) : ν q = g ⟨q, hq⟩ := dif_pos hq
  have hνc : Continuous ν := by
    have h1 : ContinuousOn ν {q | ‖q.2.2‖ ≤ 1} := hf.continuousOn.congr fun q hq => hν₁ hq
    have h2 : ContinuousOn ν {q | 1 ≤ ‖q.2.2‖} :=
      continuousOn_iff_continuous_domRestrict.2 (hg.congr fun q => (hν₂ q.2).symm)
    have h := h1.union_of_isClosed h2 (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))
    rwa [show {q : Fin n × (Circle × ℂ) | ‖q.2.2‖ ≤ 1} ∪ {q | 1 ≤ ‖q.2.2‖} = univ from
      eq_univ_of_forall fun q => le_total ‖q.2.2‖ 1, continuousOn_univ] at h
  have hmix {q q' : Fin n × (Circle × ℂ)} (hq : 1 ≤ ‖q.2.2‖) (hq' : ‖q'.2.2‖ < 1) :
      ν q ≠ ν q' := fun h => by
    have h1 : ν q' ∈ interior (range e) := by
      rw [hν₁ hq'.le, ← image_openPart hN he hi]
      exact ⟨_, by simpa [hρ₁ hq'.le] using hq', rfl⟩
    rw [← h, hν₂ hq] at h1
    exact (k (b ⟨q, hq⟩, s q.2.2)).2 h1
  have hext {q q' : Fin n × (Circle × ℂ)} (h : f q = f q')
      (hw : (ρ q.2.2 : ℂ) = ρ q'.2.2 → q.2.2 = q'.2.2) : q = q' := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi h)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    exact Prod.ext h1 (Prod.ext h2 (hw (congrArg Subtype.val h3)))
  have hνi : Injective ν := fun q q' h => by
    rcases le_or_gt 1 ‖q.2.2‖ with hq | hq <;> rcases le_or_gt 1 ‖q'.2.2‖ with hq' | hq'
    · rw [hν₂ hq, hν₂ hq'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hk.injective (Subtype.ext h))
      refine hext (congrArg (fun y => (y.1.1 : N)) h1) fun h3 => ?_
      have h4 : (max 1 ‖q.2.2‖)⁻¹ = (max 1 ‖q'.2.2‖)⁻¹ :=
        sub_right_injective (congrArg (fun t : I => (t : ℝ)) h2)
      change (max 1 ‖q.2.2‖)⁻¹ • q.2.2 = (max 1 ‖q'.2.2‖)⁻¹ • q'.2.2 at h3
      rw [h4] at h3
      exact smul_right_injective ℂ (inv_pos.2 (zero_lt_one.trans_le (hm q'.2.2))).ne' h3
    · exact absurd h (hmix hq hq')
    · exact absurd h.symm (hmix hq' hq)
    · rw [hν₁ hq.le, hν₁ hq'.le] at h
      exact hext h fun h3 => by rwa [hρ₁ hq.le, hρ₁ hq'.le] at h3
  refine ⟨ν, .of_continuous_injective_isOpenMap hνc hνi (isOpenMap_of_injective hνc hνi),
    fun p => (hν₁ (mem_closedBall_zero_iff.1 p.2.2.2)).trans ?_⟩
  exact congrArg (fun w => e (p.1, p.2.1, w))
    (Subtype.ext (hρ₁ (mem_closedBall_zero_iff.1 p.2.2.2)))

/-- **Exteriors by regular neighbourhoods.**  The exteriors of a link `L` in a closed 3-manifold
`N` are the complements `N ∖ int V`, where `V` is a union of disjoint closed solid tori with `L`
as core and `N ∖ int V` is a 3-manifold. -/
theorem isExterior_iff_exists_closedTubes (hN : IsClosedManifold 3 N) {L : Set N} {M : Type*}
    [TopologicalSpace M] :
    Manifold3.IsExterior L M ↔ ∃ (n : ℕ) (e : Fin n × (Circle × closedBall (0 : ℂ) 1) → N),
      Continuous e ∧ Injective e ∧ e '' {p | (p.2.2 : ℂ) = 0} = L ∧
        IsTopologicalManifold 3 ↥(interior (range e))ᶜ ∧
        Nonempty (M ≃ₜ ↥(interior (range e))ᶜ) := by
  let := hN.chartedSpace
  have := hN.t2Space
  have := hN.secondCountableTopology
  have key {n : ℕ} {e : Fin n × (Circle × closedBall (0 : ℂ) 1) → N}
      {ν : Fin n × (Circle × ℂ) → N} (h : ∀ p, ν (p.1, p.2.1, ↑p.2.2) = e p) (P : ℂ → Prop)
      (hP : ∀ w, P w → ‖w‖ ≤ 1) : ν '' {p | P p.2.2} = e '' {p | P p.2.2} := by
    ext y
    constructor
    · rintro ⟨⟨i, u, w⟩, hw, rfl⟩
      exact ⟨(i, u, ⟨w, mem_closedBall_zero_iff.2 (hP w hw)⟩), hw, (h _).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2.1, ↑p.2.2), hp, h p⟩
  constructor
  · intro h
    obtain ⟨n, ν, hν, rfl, ⟨φ⟩⟩ := h.exists_tubes
    let e : Fin n × (Circle × closedBall (0 : ℂ) 1) → N := fun p => ν (p.1, p.2.1, ↑p.2.2)
    have hνc := hν.continuous
    have he : Continuous e := by fun_prop
    have hi : Injective e := fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hν.injective h)
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
      exact Prod.ext h1 (Prod.ext h2 (Subtype.ext h3))
    have hV : interior (range e) = ν '' {p | ‖p.2.2‖ < 1} := by
      rw [← image_openPart hN he hi]
      exact (key (fun _ => rfl) (fun w => ‖w‖ < 1) fun _ => le_of_lt).symm
    refine ⟨n, e, he, hi, (key (fun _ => rfl) (· = 0) (by simp +contextual)).symm, ?_⟩
    rw [hV]
    exact ⟨Manifold3.LinkTube.isTopologicalManifold_compl_tubes hν, ⟨φ⟩⟩
  · rintro ⟨n, e, he, hi, rfl, hW, ⟨φ⟩⟩
    obtain ⟨ν, hν, h⟩ := exists_openTubes hN he hi hW
    refine ⟨(isClosedManifold_iff_isTopologicalManifold.1 hN).1, n, ν, hν,
      key h (· = 0) (by simp +contextual), ?_⟩
    rw [key h (fun w => ‖w‖ < 1) fun _ => le_of_lt, image_openPart hN he hi]
    exact ⟨φ⟩

end Checks.RegularExterior
