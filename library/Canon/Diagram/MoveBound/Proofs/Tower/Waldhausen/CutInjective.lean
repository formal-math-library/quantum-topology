/-
What an injective family of bands with edge leaves of an irreducible manifold.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandFamily
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.StageDrop
import Canon.Manifold3.Hierarchy.Proofs.First.CutPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.RegionSurface
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.IrreduciblePart

/-!
# Cuts along injective bands with edge

Let `S` be the middle of a family of bands in an irreducible compact manifold, with every component
of `S` meeting the boundary and every disc of the manifold retreating into `S`.  Then what the open
bands leave is irreducible, discs retreat into it, and each level of the bands is as `S` is.

## Main results

* `LowDimensionalTopology.Tower.IsBandFamily.cut_of_injective`: the cut along such a family.

This file contains auxiliary lemmas only.
-/

open Set Function Topology
open Canon.Chartwise
open Canon (manifoldBoundary mem_manifoldBoundary_iff_of_isOpenEmbedding)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {N K : ℕ} {Y : Set (Fin N → ℝ)} {S : Set Y} {c : S × ℝ → Y}

/-- A height over a point of the boundary lies in the boundary. -/
theorem IsBandFamily.apply_mem_manifoldBoundary (hb : IsBandFamily K S c) {x : S}
    (hx : (x : Y) ∈ manifoldBoundary 3 Y) (t : ℝ) : c (x, t) ∈ manifoldBoundary 3 Y := by
  let φ : S × ℝ ≃ₜ S × ℝ := (Homeomorph.refl S).prodCongr (Homeomorph.addRight t)
  rw [← hb.apply_zero x, mem_manifoldBoundary_iff_of_isOpenEmbedding hb.isOpenEmbedding,
    ← mem_manifoldBoundary_iff_of_isOpenEmbedding φ.isOpenEmbedding,
    ← mem_manifoldBoundary_iff_of_isOpenEmbedding hb.isOpenEmbedding] at hx
  simpa [φ] using hx

/-- The heights over a component of the surface form a connected set that meets the boundary. -/
theorem IsBandFamily.exists_preconnected_level (hman : TopManifold.IsTopologicalManifold 3 Y)
    (hb : IsBandFamily K S c)
    (hedge : ∀ x : S, ∃ w ∈ connectedComponent x, (w : Y) ∈ edgeSet (univ : Set Y))
    (p : S × ℝ) : ∃ C ⊆ c '' {q | q.2 = p.2}, IsPreconnected C ∧ c p ∈ C ∧
      (C ∩ manifoldBoundary 3 Y).Nonempty := by
  obtain ⟨w, hw, hwY⟩ := hedge p.1
  rw [edgeSet_univ, hman.boundary_eq_other] at hwY
  refine ⟨c '' (connectedComponent p.1 ×ˢ {p.2}), image_mono fun q hq => hq.2,
    (isPreconnected_connectedComponent.prod isPreconnected_singleton).image c
      hb.isOpenEmbedding.continuous.continuousOn,
    ⟨p, ⟨mem_connectedComponent, rfl⟩, rfl⟩,
    c (w, p.2), ⟨(w, p.2), ⟨hw, rfl⟩, rfl⟩, hb.apply_mem_manifoldBoundary hwY p.2⟩

/-- The two ends of the bands are not inside what the open bands leave. -/
theorem IsBandFamily.notMem_interior_compl (hb : IsBandFamily K S c) {p : S × ℝ}
    (hp : |p.2| = 1) : c p ∉ interior (c '' {p | |p.2| < 1})ᶜ := fun h => by
  have hmem : (p.1, p.2) ∈ closure ({p.1} ×ˢ Ioo (-1 : ℝ) 1 : Set (S × ℝ)) := by
    rw [closure_prod_eq, closure_Ioo (by norm_num)]
    exact ⟨subset_closure rfl, abs_le.1 hp.le⟩
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hmem _
    (isOpen_interior.preimage hb.isOpenEmbedding.continuous) h
  exact interior_subset hq ⟨q, abs_lt.2 hq'.2, rfl⟩

/-- **What the open bands leave is irreducible** when every component of the surface has edge. -/
theorem IsBandFamily.isIrreducible_compl (hman : TopManifold.IsTopologicalManifold 3 Y)
    (hirr : Manifold3.IsIrreducible Y) (hb : IsBandFamily K S c)
    (hedge : ∀ x : S, ∃ w ∈ connectedComponent x, (w : Y) ∈ edgeSet (univ : Set Y)) :
    Manifold3.IsIrreducible ↥(c '' {p | |p.2| < 1})ᶜ := by
  set W := (c '' {p | |p.2| < 1})ᶜ
  have hW : IsClosed W := (hb.isOpenEmbedding.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have hbd : ∀ w : W, (w : Y) ∉ interior W → w ∈ manifoldBoundary 3 W := fun w hw h =>
    hw (NormalSurfaces.Haken.Hierarchy.mem_interior_of_mem_manifoldInterior hman.toOther h)
  refine isIrreducible_of_frontier_joined hW hirr (fun w hw => hbd w hw.2) fun w hw => ?_
  obtain ⟨p, hp, hpw⟩ : (w : Y) ∈ c '' {p | |p.2| ≤ 1} := by
    by_contra h
    have hsub : c '' {p | |p.2| < 1} ⊆ c '' {p | |p.2| ≤ 1} := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, (show |q.2| < 1 from hq).le, rfl⟩
    exact hw.2 (interior_maximal (compl_subset_compl.2 hsub) hb.isClosed_band.isOpen_compl h)
  have hp1 : |p.2| = 1 := le_antisymm hp (not_lt.1 fun h => w.2 ⟨p, h, hpw⟩)
  obtain ⟨C, hC, hCpre, hpC, hCY⟩ := hb.exists_preconnected_level hman hedge p
  refine ⟨C, fun y hy => ?_, hCpre, hpw ▸ hpC, hCY⟩
  obtain ⟨q, hq, rfl⟩ := hC hy
  have hq1 : |q.2| = 1 := by rw [hq, hp1]
  have hqW : c q ∈ W := fun ⟨r, hr, he⟩ => (hb.isOpenEmbedding.injective he ▸ hr).ne hq1
  exact ⟨⟨c q, hqW⟩, hbd _ (hb.notMem_interior_compl hq1), rfl⟩

/-- **Discs retreat into what the open bands leave** when they retreat into the surface. -/
theorem IsBandFamily.discsRetreat_compl (hman : TopManifold.IsTopologicalManifold 3 Y)
    (hb : IsBandFamily K S c) (hinj : DiscsRetreat univ S) :
    DiscsRetreat univ (c '' {p | |p.2| < 1})ᶜ := by
  let toUniv : C(Y, (univ : Set Y)) := ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
  have hS : ∀ x : S, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y)) x) := fun x => by
    by_contra h
    obtain ⟨γ, -, hγ, hnull⟩ := Canon.exists_circleMap_of_not_injective _ h
    exact hγ (hinj.nullhomotopic γ _ (fun _ => rfl) (hnull.comp_right toUniv))
  have hcompl : DiscsRetreat univ Sᶜ := by
    refine .of_injective (toUniv.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl)
      fun x => Canon.fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set Y), Y))) ?_
    exact Canon.injective_map_compl_of_collar hb.isCompact.isClosed
      (fun y O hO => hman.toOther.exists_simplyConnected_nhds_of_isOpenEmbedding .id y O hO)
      hS isOpen_univ (fun _ => trivial) (fun _ _ _ _ => trivial) (k := fun p => c p.1)
      (hb.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) hb.apply_zero x
  obtain ⟨r, hr⟩ :=
    Chambers.exists_pushCompl ⟨S, c, hb.isCompact, hb.isOpenEmbedding, hb.apply_zero⟩
  have hW : (c '' {p | |p.2| < 1})ᶜ = NormalSurfaces.TorusUniqueness.cutSet c := by
    simp [NormalSurfaces.TorusUniqueness.cutSet, abs_lt]
  rw [hW]
  refine hcompl.trans (.of_retraction r fun y hy => congrArg Subtype.val (hr y hy))
    fun y hy hyS => hy ⟨(⟨y, hyS⟩, 0), by norm_num, hb.apply_zero _⟩

/-- **Discs retreat into each level of the bands** when they retreat into the surface. -/
theorem IsBandFamily.discsRetreat_level (hb : IsBandFamily K S c) (hinj : DiscsRetreat univ S)
    (a : ℝ) : DiscsRetreat univ (c '' {p | p.2 = a}) := by
  refine .of_nullhomotopic fun γ γ' he hnull => ?_
  let e := hb.isOpenEmbedding.isEmbedding.toHomeomorph
  let co : C(↥(c '' {p : S × ℝ | p.2 = a}), S × ℝ) :=
    ⟨fun z => e.symm ⟨z, image_subset_range _ _ z.2⟩, by fun_prop⟩
  have hco : ∀ z, c (co z) = z := fun z => congrArg Subtype.val (e.apply_symm_apply _)
  have hcoa : ∀ z, (co z).2 = a := fun z => by
    obtain ⟨p, hp, hpz⟩ := z.2
    rw [hb.isOpenEmbedding.injective ((hco z).trans hpz.symm)]
    exact hp
  let γ₀ : C(Circle, S) := ⟨fun z => (co (γ z)).1, by fun_prop⟩
  let γ₀' : C(Circle, (univ : Set Y)) := ⟨fun z => ⟨γ₀ z, trivial⟩, by fun_prop⟩
  have hslide : γ'.Homotopic γ₀' := ⟨{
    toFun := fun q => ⟨c (γ₀ q.2, (1 - (q.1 : ℝ)) * a), trivial⟩
    continuous_toFun := (hb.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun z => Subtype.ext <| by
      simpa [γ₀, ← hcoa (γ z), hco] using he z
    map_one_left := fun z => Subtype.ext <| by simp [γ₀', hb.apply_zero] }⟩
  obtain ⟨y, hy⟩ := hnull
  let lift : C(S, ↥(c '' {p : S × ℝ | p.2 = a})) :=
    ⟨fun s => ⟨c (s, a), mem_image_of_mem c rfl⟩,
      (hb.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  rw [show γ = lift.comp γ₀ from ContinuousMap.ext fun z => Subtype.ext <| by
    simp [lift, γ₀, ← hcoa (γ z), hco]]
  exact (hinj.nullhomotopic γ₀ γ₀' (fun _ => rfl) ⟨y, hslide.symm.trans hy⟩).comp_right lift

/-- **An injective family of bands with edge cuts well**: what it leaves is irreducible, discs
retreat into that, and the levels of the bands are injective and meet the boundary componentwise. -/
theorem IsBandFamily.cut_of_injective (hman : TopManifold.IsTopologicalManifold 3 Y)
    (hirr : Manifold3.IsIrreducible Y) (hb : IsBandFamily K S c) (hinj : DiscsRetreat univ S)
    (hedge : ∀ x : S, ∃ w ∈ connectedComponent x, (w : Y) ∈ edgeSet (univ : Set Y)) :
    Manifold3.IsIrreducible ↥(c '' {p | |p.2| < 1})ᶜ ∧
      DiscsRetreat univ (c '' {p | |p.2| < 1})ᶜ ∧
      ∀ a ∈ Ioo (-1 : ℝ) 1, DiscsRetreat univ (c '' {p | p.2 = a}) ∧
        ∀ w ∈ c '' {p | p.2 = a},
          (connectedComponentIn (c '' {p | p.2 = a}) w ∩ edgeSet (univ : Set Y)).Nonempty := by
  refine ⟨hb.isIrreducible_compl hman hirr hedge, hb.discsRetreat_compl hman hinj,
    fun a _ => ⟨hb.discsRetreat_level hinj a, ?_⟩⟩
  rintro _ ⟨p, rfl, rfl⟩
  obtain ⟨C, hC, hCpre, hpC, v, hvC, hv⟩ := hb.exists_preconnected_level hman hedge p
  refine ⟨v, hCpre.subset_connectedComponentIn hpC hC hvC, ?_⟩
  rw [edgeSet_univ, hman.boundary_eq_other]
  exact hv

end LowDimensionalTopology.Tower
