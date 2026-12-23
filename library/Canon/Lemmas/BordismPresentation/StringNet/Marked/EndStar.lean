import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualStar
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscInverse
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink

/-!
# The disc at a one-valent vertex

Around a point where one piecewise-linear path starts and nothing else of a graph arrives there is a
disc in which the graph is one vertex with one straight leg.

## Main results

* `BordismPresentation.StringNets.exists_isStar_end`: the disc.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **The disc at a one-valent vertex.** -/
theorem exists_isStar_end {G : GraphData C S} (hinj : Function.Injective G.vertex)
    (hPL : ∀ e, IsPLPath (G.edge e)) {v : Fin G.numVertices} {e : Fin G.numEdges}
    (hv : G.halfEdges v = [(e, true)]) (h0 : G.edge e 0 = G.vertex v)
    (hoff : ∀ f, ∀ t ∈ Icc (0 : ℝ) 1, G.edge f t = G.vertex v → f = e ∧ t = 0) {U : Set S}
    (hU : U ∈ 𝓝 (G.vertex v)) :
    ∃ h : ℂ → S, IsEmbeddedDisc σ U h ∧ G.IsStar h unitSquare v squareCentre
      ((List.range (G.halfEdges v).length).map fun i => bottomPoint (G.halfEdges v).length i) := by
  obtain ⟨g, hgp, -, -, hg⟩ := exists_chartDisc (σ := σ) hU isCompact_unitSquare squareCentre
  have hd : IsEmbeddedDisc σ U g := hg (AffineMap.id ℝ ℂ) (by simp) fun z hz => hz
  obtain ⟨ε, hε, w, hw⟩ := exists_straight_path hd (hPL e) (t := 0) (d := 1)
    (by simp) squareCentre_mem (h0.trans hgp.symm)
  simp only [zero_add, mul_one] at hw
  have hc : ∀ f, ContinuousOn (G.edge f) (Icc 0 1) := fun f =>
    continuousOn_iff_continuous_domRestrict.2 (hPL f).1
  have hw0 : w ≠ 0 := fun h => by
    have h1 := (hw ε ⟨hε.1.le, le_rfl⟩).2
    rw [h, smul_zero, add_zero, hgp] at h1
    exact hε.1.ne' (hoff e ε ⟨hε.1.le, hε.2⟩ h1).2
  -- the rest of the graph
  set R : Set S := (G.vertex '' {v}ᶜ ∪ ⋃ f : {f // f ≠ e}, G.edge f '' Icc 0 1) ∪
    G.edge e '' Icc ε 1 with hR
  have hRc : IsClosed R := by
    refine (((toFinite {v}ᶜ).image G.vertex).isClosed.union ?_).union
      (isCompact_Icc.image_of_continuousOn ((hc e).mono (Icc_subset_Icc_left hε.1.le))).isClosed
    exact isClosed_iUnion_of_finite fun f : {f // f ≠ e} =>
      (isCompact_Icc.image_of_continuousOn (hc f)).isClosed
  have hRv : G.vertex v ∉ R := by
    rintro ((⟨w', hw', e'⟩ | h) | ⟨t, ht, e'⟩)
    · exact hw' (hinj e')
    · obtain ⟨f, t, ht, e'⟩ := mem_iUnion.1 h
      exact f.2 (hoff f t ht e').1
    · linarith [(hoff e t ⟨hε.1.le.trans ht.1, ht.2⟩ e').2, ht.1, hε.1]
  obtain ⟨r, hr, hdr, hsmall⟩ := exists_isEmbeddedDisc_homothety hd
    (hRc.isOpen_compl.mem_nhds (hgp.symm ▸ hRv : g squareCentre ∈ Rᶜ))
  set k := (2 * max |w.re| |w.im|)⁻¹ with hk
  have hz : squarePoint w = squareCentre + k • w := rfl
  have hzQ := squarePoint_mem hw0
  have hk0 : 0 < k := by
    have : 0 < max |w.re| |w.im| := by
      by_contra h
      have := max_le_iff.1 (not_lt.1 h)
      exact hw0 (Complex.ext (abs_nonpos_iff.1 this.1) (abs_nonpos_iff.1 this.2))
    positivity
  have hconv : Convex ℝ unitSquare := isPiece_unitSquare.convex
  -- the leg in the small disc is short
  have hshort : r * k < ε := by
    by_contra hle
    have hs : ε / r ∈ Icc 0 k :=
      ⟨(div_pos hε.1 hr.1).le, (div_le_iff₀' hr.1).2 (not_lt.1 hle)⟩
    have hy : squareCentre + (ε / r) • w ∈ unitSquare := by
      have := hconv.add_smul_sub_mem (interior_subset squareCentre_mem_interior) hzQ.1
        (t := ε / r / k) ⟨div_nonneg hs.1 hk0.le, (div_le_one hk0).2 hs.2⟩
      rwa [hz, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hk0.ne'] at this
    refine (hsmall _ hy).2 (.inr ⟨ε, ⟨le_rfl, hε.2⟩, ?_⟩)
    rw [(hw ε ⟨hε.1.le, le_rfl⟩).2, add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hr.1.ne']
  refine exists_isStar_disc (q := [squarePoint w]) hdr isPiece_unitSquare
    ⟨squareCentre_mem_interior, fun z hz' => ?_, by simp [hv], by simp [hgp],
      fun i a z ha hz' => ?_, fun w' hw' => ?_, fun f t ht hft => ?_⟩
    (List.nodup_singleton _) (by simp [IsCcwList])
  · rw [List.mem_singleton.1 hz', isPiece_unitSquare.isClosed.frontier_eq, interior_unitSquare]
    exact hzQ
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain rfl : i = 0 := by simpa [hv] using hi
    obtain rfl : squarePoint w = z := by simpa using hz'
    have hrk : 0 < r * k := mul_pos hr.1 hk0
    refine ⟨fun t => r * k * t, mul_zero _, fun x _ y _ hxy => mul_lt_mul_of_pos_left hxy hrk,
      by fun_prop, fun t ht => ⟨mul_nonneg hrk.le ht.1, by nlinarith [ht.1, ht.2, hε.2]⟩,
      fun t ht => ?_⟩
    have := (hw (r * k * t) ⟨mul_nonneg hrk.le ht.1, by nlinarith [ht.1, ht.2]⟩).2
    simp only [hv, List.getElem_singleton, GraphData.germ, cond_true]
    rw [this]
    congr 1
    rw [hz]
    simp only [Complex.real_smul]
    push_cast
    ring
  · by_contra hne
    obtain ⟨y, hy, e'⟩ := hw'
    exact (hsmall y hy).2 (.inl (.inl ⟨w', hne, e'.symm⟩))
  · obtain ⟨y, hy, e'⟩ := hft
    refine ⟨_, List.mem_singleton_self _, y, ?_, e'⟩
    have hR' := (hsmall y hy).2
    obtain rfl : f = e := by
      by_contra hne
      exact hR' (.inl (.inr (mem_iUnion.2 ⟨⟨f, hne⟩, t, ht, e'.symm⟩)))
    have htε : t < ε := not_le.1 fun hle => hR' (.inr ⟨t, ⟨hle, ht.2⟩, e'.symm⟩)
    obtain ⟨h1, h2⟩ := hw t ⟨ht.1, htε.le⟩
    have hyw := hd.injOn (openUnitSquare_subset h1) (hsmall y hy).1 (h2.symm.trans e'.symm)
    have hyt : y = squareCentre + (t / r) • w := by
      have h3 : t • w = r • (y - squareCentre) := add_left_cancel hyw
      rw [div_eq_inv_mul, mul_smul, h3, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul,
        add_sub_cancel]
    have htr : 0 ≤ t / r := div_nonneg ht.1 hr.1.le
    have hle : t / r ≤ k := by
      by_contra hlt
      rw [not_le] at hlt
      have ht0 : 0 < t / r := hk0.trans hlt
      refine hzQ.2 (interior_unitSquare ▸ hconv.openSegment_interior_self_subset_interior
        squareCentre_mem_interior hy ⟨1 - k / (t / r), k / (t / r),
          sub_pos.2 ((div_lt_one ht0).2 hlt), div_pos hk0 ht0, by ring, ?_⟩)
      rw [hyt, hz, smul_add, smul_smul, div_mul_cancel₀ _ ht0.ne']
      module
    refine ⟨1 - t / r / k, t / r / k, sub_nonneg.2 ((div_le_one hk0).2 hle),
      div_nonneg htr hk0.le, by ring, ?_⟩
    rw [hyt, hz, smul_add, smul_smul, div_mul_cancel₀ _ hk0.ne']
    module

end BordismPresentation.StringNets
