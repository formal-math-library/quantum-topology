/-
Data and split paths of a split stabilisation of based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Stab.ContainingData
import Canon.Lemmas.FloerApplications.Based.Stab.SplitDomains
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegular
import Canon.Lemmas.FloerAnalysis.Stab.SplitData
import Canon.Lemmas.FloerAnalysis.Stab.SplitPathDiscs
import Canon.Lemmas.FloerAnalysis.Stab.TransportedMetric

/-!
# Data of a split stabilisation

Data of the stabilised diagram are given by any finite set of marked points of it, data of the
old diagram that hold the tuples with a point outside the interior of the core or over a marked
point, and a cut-off that is one about the new circles: then every split path of a path is a path,
and the two diagrams with these paths are a split pair, read at one further point of the base
region.

## Main results

* `FarFloer.Based.IsSplitStabilisation.exists_basePoint`: the point.
* `FarFloer.Based.IsSplitStabilisation.exists_splitData`: the data and the cut-off.
* `FarFloer.Based.IsSplitStabilisation.isSplitPair`: the split pair.
-/

open scoped Manifold ContDiff Topology
open Set Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Based.IsSplitStabilisation

variable {B B' : BasedDiagram} {f : OpenPartialHomeomorph B.Surface B'.Surface}
  {W : Set B'.Surface} {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
  (h : IsSplitStabilisation B B' f W σ τ c K)

include h

/-- A point of the domain outside the core, in the base regions of both diagrams. -/
theorem exists_basePoint :
    ∃ p₀ ∈ f.source, p₀ ∉ K ∧ p₀ ∈ B.baseRegion ∧ f p₀ ∈ B'.baseRegion := by
  obtain ⟨p, hp, hpK⟩ := h.nonempty_source_diff
  exact ⟨p, hp, hpK, h.base_of_notMem p hpK, (h.base_iff p hp).2 (h.base_of_notMem p hpK)⟩

/-- **Data of a split stabilisation**, with a cut-off that is one about the new circles. -/
theorem exists_splitData :
    ∃ (A : AnalyticData B) (A' : AnalyticData (B'.recount (d_eq σ))) (χ : B'.Surface → ℝ)
      (K₁ : Set B'.Surface),
      (∀ x : SymmetricProductSpace B.Surface B.d, (∃ a ∈ points x, a ∉ K) → x ∈ A.nearDiagonal) ∧
      IsCompact K₁ ∧ K₁ ⊆ W ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∉ K₁, χ e = 0) ∧ (∀ᶠ e in 𝓝 c, χ e = 1) ∧
      ∀ J, A.IsPath J → A'.IsPath (splitPath f h.isOpen h.disjoint χ J) := by
  obtain ⟨A₀⟩ := nonempty_analyticData B
  obtain ⟨A₀'⟩ := nonempty_analyticData (B'.recount (d_eq σ))
  obtain ⟨J₀', ⟨hMf, hMoff, -, -, -, -, -⟩, -⟩ := A₀'.exists_isNearlySymmetric
  obtain ⟨hl', hu', hoff'⟩ := B'.iUnion_range_recount (d_eq σ)
  set M : Set B'.Surface := A₀'.marked
  have hMoff' : ∀ q ∈ M, q ∈ offCurves (range ∘ B'.lower) (range ∘ B'.upper) := fun q hq => by
    rw [← hoff']
    refine fun hc => Set.disjoint_left.1 hMoff hq ?_
    rcases hc with hc | hc <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exacts [mem_iUnion.2 ⟨i, Or.inl hi⟩, mem_iUnion.2 ⟨i, Or.inr hi⟩]
  -- the compact piece about the new circles
  set X : Set B'.Surface := range (B'.lower (σ none)) ∪ range (B'.upper (τ none))
  have hXc : IsCompact X :=
    ((B'.isClosed_circles _).1.union (B'.isClosed_circles _).2).isCompact
  have hXW : X ⊆ W \ M := fun q hq => ⟨hq.elim (fun hq => h.lower_new hq) fun hq => h.upper_new hq,
    fun hM => hMoff' q hM (hq.elim (fun hq => Or.inl (mem_iUnion.2 ⟨_, hq⟩))
      fun hq => Or.inr (mem_iUnion.2 ⟨_, hq⟩))⟩
  obtain ⟨K₁, hK₁, hXK, hK₁W⟩ :=
    exists_compact_between hXc (h.isOpen.sdiff hMf.isClosed) hXW
  have hK₁W' : K₁ ⊆ W := hK₁W.trans sdiff_subset
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_cutoff (S' := B'.Surface) hXc.isClosed hXK
  -- the data of the old diagram
  have hPf : (f.symm '' (M ∩ f.target)).Finite := (hMf.inter_of_left _).image _
  obtain ⟨A, -, -, -, hA, -⟩ := exists_data_containing A₀
    (isOpen_interior.isClosed_compl.isCompact.union hPf.isCompact)
    (K := (interior K)ᶜ ∪ f.symm '' (M ∩ f.target)) (disjoint_union_left.2
      ⟨disjoint_compl_left.mono_right h.circles_subset, by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨q, ⟨hq, hqt⟩, rfl⟩
        have := hMoff' q hq
        rw [← f.right_inv hqt, h.apply_mem_offCurves_iff (f.map_target hqt)] at this
        exact this⟩)
  have hVK : ∀ x : SymmetricProductSpace B.Surface B.d, (∃ a ∈ points x, a ∉ K) →
      x ∈ A.nearDiagonal := fun x ⟨a, ha, haK⟩ =>
    hA x ⟨a, ha, Or.inl fun hi => haK (interior_subset hi)⟩
  have hB₀ : ∀ x : SymmetricProductSpace B.Surface B.d, (∀ p ∈ points x, p ∈ K) →
      (∃ p ∈ points x, f p ∈ M) → x ∈ A.nearDiagonal := fun x hx ⟨p, hp, hpM⟩ =>
    hA x ⟨p, hp, Or.inr ⟨f p, ⟨hpM, f.map_source (h.subset_source (hx p hp))⟩,
      f.left_inv (h.subset_source (hx p hp))⟩⟩
  obtain ⟨J₀, ⟨-, -, hVo, hVd, -, -, hg⟩, hJ₀⟩ := A.exists_isNearlySymmetric
  obtain ⟨g', hg', hgf⟩ := exists_hermitianMetric_agreeing f h.contMDiffOn h.contMDiffOn_symm
    A.metric hg h.isCompact h.subset_source
  set V' := splitNearDiagonal f h.isOpen h.disjoint K K₁ A.nearDiagonal
  set a : Fin (B.d + 1) → Set B'.Surface :=
    Fin.snoc (fun i => f '' range (B.lower i)) (range (B'.lower (σ none)))
  set b : Fin (B.d + 1) → Set B'.Surface :=
    Fin.snoc (fun i => f '' range (B.upper i)) (range (B'.upper (τ none)))
  have hTa : torus (range ∘ (B'.recount (d_eq σ)).lower) = torus a := by
    rw [h.torus_lower, torus_snoc]
  have hTb : torus (range ∘ (B'.recount (d_eq σ)).upper) = torus b := by
    rw [h.torus_upper, torus_snoc]
  have hab : (⋃ k, a k ∪ b k) ⊆ (⋃ i, range (B'.lower i)) ∪ ⋃ i, range (B'.upper i) := by
    refine iUnion_subset fun k => k.lastCases ?_ fun i => ?_
    · simp only [a, b, Fin.snoc_last]
      exact union_subset_union (subset_iUnion (fun i => range (B'.lower i)) _)
        (subset_iUnion (fun i => range (B'.upper i)) _)
    · simp only [a, b, Fin.snoc_castSucc, h.lower_old, h.upper_old]
      exact union_subset_union (subset_iUnion (fun i => range (B'.lower i)) _)
        (subset_iUnion (fun i => range (B'.upper i)) _)
  obtain ⟨⟨⟨-, -, hVo', hVd', hVB', -, -⟩, -⟩, hcl⟩ :=
    isNearlySymmetric_splitPath f h.isOpen h.disjoint h.subset_source hK₁W' hVd hVK h.contMDiffOn
      h.contMDiffOn_symm h.isCompact hK₁ hVo hg hg' hgf hJ₀ hχ hχI hχ0
      (a := fun i => range (B.lower i)) (b := fun i => range (B.upper i))
      (fun q hq => hXK (Or.inl hq)) (fun q hq => hXK (Or.inr hq)) A.disjoint_closure hMf
      (Set.disjoint_left.2 fun q hq hc => hMoff' q hq (hab hc))
      (Set.disjoint_left.2 fun q hq hk => (hK₁W hk).2 hq) hB₀ (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [← hTa, ← hTb] at hcl
  exact ⟨A, { marked := M
              nearDiagonal := V'
              metric := g'
              isData := ⟨hMf, hMoff, hVo', hVd', hVB', hcl.mono_left subset_closure, hg'⟩
              meetsEveryRegion := A₀'.meetsEveryRegion
              disjoint_closure := hcl
              w_mem := A₀'.w_mem },
    χ, K₁, hVK, hK₁, hK₁W', hχ, hχI, hχ0,
    hχ1.filter_mono (nhds_le_nhdsSet (show c ∈ X from Or.inl h.mem_new.1)), fun J hJ =>
      isNearlySymmetricPathFor_splitPath f h.isOpen h.disjoint h.contMDiffOn h.contMDiffOn_symm
        h.isCompact h.subset_source hK₁ hK₁W' hVd hVK hg hJ hχ hχI hχ0 hg' hgf⟩

/-- A crossing coordinate inside the set where a cut-off is one. -/
theorem exists_crossingCoord_mem {O : Set B'.Surface} (hO : O ∈ 𝓝 c) :
    ∃ φ, IsCrossingCoord φ W (range (B'.lower (σ none))) (range (B'.upper (τ none))) c ∧
      φ.source ⊆ O := by
  obtain ⟨φ, hφ⟩ := h.exists_crossingCoord
  refine ⟨φ.restrOpen (interior O) isOpen_interior,
    { mem_source := ⟨hφ.mem_source, mem_interior_iff_mem_nhds.2 hO⟩
      apply_self := hφ.apply_self
      source_subset := fun q hq => hφ.source_subset hq.1
      contMDiffOn := hφ.contMDiffOn.mono fun q hq => hq.1
      contMDiffOn_symm := hφ.contMDiffOn_symm.mono fun z hz => hz.1
      mem_left_iff := fun q hq => hφ.mem_left_iff q hq.1
      mem_right_iff := fun q hq => hφ.mem_right_iff q hq.1 }, fun q hq => interior_subset hq.2⟩

variable {A : AnalyticData B} {χ : B'.Surface → ℝ} {K₁ : Set B'.Surface}
  {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}

/-- **The two diagrams with a path and its split path are a split pair**, read at a point of the
base region. -/
theorem isSplitPair
    (hVK : ∀ x : SymmetricProductSpace B.Surface B.d, (∃ a ∈ points x, a ∉ K) →
      x ∈ A.nearDiagonal)
    (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ K₁, χ e = 0) (hχ1 : ∀ᶠ e in 𝓝 c, χ e = 1)
    (hJ : A.IsPath J) {p₀ : B.Surface} (hps : p₀ ∈ f.source) (hpK : p₀ ∉ K) :
    IsSplitPair f W (range (B'.lower (σ none))) (range (B'.upper (τ none))) c (range ∘ B.lower)
      (range ∘ B.upper) (fun _ : Fin 1 => p₀) J (range ∘ (B'.recount (d_eq σ)).lower)
      (range ∘ (B'.recount (d_eq σ)).upper) (fun _ : Fin 1 => f p₀)
      (splitPath f h.isOpen h.disjoint χ J) := by
  obtain ⟨J₀, ⟨-, -, hVo, hVd, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨hl', hu', hoff'⟩ := B'.iUnion_range_recount (d_eq σ)
  have hbase := h.base_of_notMem p₀ hpK
  have hbase' : f p₀ ∈ B'.baseRegion := (h.base_iff p₀ hps).2 hbase
  have hoff₀ := B.baseRegion_subset hbase
  have hoff₀' : f p₀ ∈ offCurves (range ∘ (B'.recount (d_eq σ)).lower)
      (range ∘ (B'.recount (d_eq σ)).upper) := by rw [hoff']; exact B'.baseRegion_subset hbase'
  refine isSplitPair_splitPath h.contMDiffOn h.contMDiffOn_symm h.isCompact h.subset_source hK₁
    hK₁W hVd hVo hVK (fun _ x hx => hVK x ⟨p₀, hx, hpK⟩) hg hJ hχ hχI hχ0 hχ1.self_of_nhds
    h.lower_new h.upper_new h.inter_eq h.interior_eq h.isPreconnected h.not_subset_compact
    (fun k => (h.circles_source k).1) (fun k => (h.circles_source k).2) h.torus_lower h.torus_upper
    (fun k => (B.isClosed_circles k).1) (fun k => (B.isClosed_circles k).2)
    (fun k => ((B'.recount (d_eq σ)).isClosed_circles k).1)
    (fun k => ((B'.recount (d_eq σ)).isClosed_circles k).2)
    (fun _ j => ⟨fun hj => hoff₀ (Or.inl (mem_iUnion.2 ⟨j, hj⟩)),
      fun hj => hoff₀ (Or.inr (mem_iUnion.2 ⟨j, hj⟩))⟩)
    (fun _ j => ⟨fun hj => hoff₀' (Or.inl (mem_iUnion.2 ⟨j, hj⟩)),
      fun hj => hoff₀' (Or.inr (mem_iUnion.2 ⟨j, hj⟩))⟩)
    (fun _ => hps) (fun _ => rfl) (fun q hq => ⟨0, ?_⟩) fun q hq => ⟨0, ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hbase
    have hq' := h.base_of_notMem q fun hk => hq (h.subset_source hk)
    rw [B.baseRegion_eq h.k_eq m, connectedComponentIn_eq hm] at hq'
    rw [iUnion_union_distrib]
    exact hq'
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hbase'
    have hq' := h.base_of_notMem' q hq
    rw [B'.baseRegion_eq h.k_eq' m, connectedComponentIn_eq hm] at hq'
    rw [iUnion_union_distrib]
    show q ∈ connectedComponentIn (offCurves (range ∘ (B'.recount (d_eq σ)).lower)
      (range ∘ (B'.recount (d_eq σ)).upper)) (f p₀)
    rw [hoff']
    exact hq'

end FarFloer.Based.IsSplitStabilisation

end
