/-
Every bare line has a band.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.BandSteps
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Bands
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.EndSegments

/-!
# Bands at the bare lines

The bare lines of a compact space of dimension three have bands that begin at the ends of the space
with segments of a refinement of a given triangulation.

## Main result

* `CutOpen.exists_isBanding`
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification
open AbstractSimplicialComplex

noncomputable section

namespace CutOpen

variable {X : Type*} [TopologicalSpace X] {E : Set X} {F : ℕ → Set X}

/-- A half tube of a bare line at its end is a chart of the ends. -/
theorem exists_end_chart {f : ℂ × (Ici 0 : Set ℝ) → X} (hf : IsOpenEmbedding f)
    (hE : ∀ p, f p ∈ E ↔ p.2.1 = 0) : ∃ φ : ℂ → E, IsOpenEmbedding φ ∧
      ∀ z, (φ z : X) = f (z, ⟨0, self_mem_Ici⟩) := by
  refine ⟨fun z => ⟨f (z, ⟨0, self_mem_Ici⟩), (hE _).2 rfl⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
  · refine .of_comp (.subtype_mk (hf.continuous.comp (by fun_prop)) _) continuous_subtype_val ?_
    exact hf.isEmbedding.comp (isEmbedding_prodMkLeft _)
  · have hc : Continuous fun e : E => (e : X) := continuous_subtype_val
    convert hf.isOpen_range.preimage hc using 1
    ext e
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨p, hp⟩
      have : p.2 = ⟨0, self_mem_Ici⟩ := Subtype.ext ((hE p).1 (hp ▸ e.2))
      exact ⟨p.1, Subtype.ext ((congrArg (fun t => f (p.1, t)) this.symm).trans hp)⟩

/-- The bare lines have finitely many ends. -/
theorem finite_ends [CompactSpace X] (hE : IsClosed E) (hF : IsClosed (F 1))
    (hB : ∀ x, IsBookAt E F 3 x) : {e : E | (e : X) ∈ bareLines F}.Finite := by
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE.isCompact
  refine (((isClosed_bareLines hB hF).preimage continuous_subtype_val).isCompact).finite ?_
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun e he => ?_
  rcases exists_tube hB he with ⟨f, hf, hfe, hfE⟩ | ⟨f, hf, hfe, hfE⟩
  · exact absurd e.2 (hfe ▸ (hfE _).1)
  · refine ⟨(↑) ⁻¹' range f, hf.isOpen_range.preimage continuous_subtype_val, ?_⟩
    ext e'
    constructor
    · rintro ⟨⟨p, hp⟩, he'⟩
      have h1 : p.1 = 0 := (mem_bareLines_iff hf (fun p => (hfE p).2) p).1 (hp ▸ he')
      have h2 : p.2.1 = 0 := (hfE p).1.1 (hp ▸ e'.2)
      refine Subtype.ext (hp.symm.trans (Eq.trans ?_ hfe))
      exact congrArg f (Prod.ext h1 (Subtype.ext h2))
    · rintro rfl
      exact ⟨⟨_, hfe⟩, he⟩

/-- **Bands at bare lines.** The bare lines of a space of dimension three have bands, with which all
lines bound surfaces, and for which a given triangulation of the ends has a refinement. -/
theorem exists_isBanding [CompactSpace X] [T2Space X]
    (hE : IsClosed E) (hm : Monotone F)
    (hF : ∀ i, IsClosed (F i)) (hB : ∀ x, IsBookAt E F 3 x) (TE : TriangulationB E)
    (hTE : TE.InStrata fun j => (↑) ⁻¹' stratumOf F j) :
    ∃ (b : X → ℝ → X) (ε : ℝ), IsBanding F b ε ∧
      (∀ x, IsBookAt E (fun i => F i ∪ bandSteps (bareLines F) b ε i) 3 x) ∧
      ∃ T : TriangulationB E, T.Refines id TE ∧
        T.InStrata fun j => (↑) ⁻¹' stratumOf (fun i => F i ∪ bandSteps (bareLines F) b ε i) j := by
  have hK := (isClosed_bareLines hB (hF 1)).isCompact
  -- the tubes
  have hin (x : X) (hx : x ∈ bareLines F) (hxE : x ∉ E) : ∃ f : ℂ × ℝ → X, IsOpenEmbedding f ∧
      f (0, 0) = x ∧ ∀ p, f p ∉ E ∧ (f p ∈ bareLines F ↔ p.1 = 0) := by
    rcases exists_tube hB hx with ⟨f, hf, hfx, hfE⟩ | ⟨f, hf, hfx, hfE⟩
    · exact ⟨f, hf, hfx, fun p => ⟨(hfE p).1, mem_bareLines_iff hf (fun p => (hfE p).2) p⟩⟩
    · exact absurd (hfx ▸ (hfE _).1.2 rfl) hxE
  have hout (x : X) (hx : x ∈ bareLines F) (hxE : x ∈ E) : ∃ f : ℂ × (Ici 0 : Set ℝ) → X,
      IsOpenEmbedding f ∧ f (0, ⟨0, self_mem_Ici⟩) = x ∧
        ∀ p, (f p ∈ E ↔ p.2.1 = 0) ∧ (f p ∈ bareLines F ↔ p.1 = 0) := by
    rcases exists_tube hB hx with ⟨f, hf, hfx, hfE⟩ | ⟨f, hf, hfx, hfE⟩
    · exact absurd hxE (hfx ▸ (hfE _).1)
    · exact ⟨f, hf, hfx, fun p => ⟨(hfE p).1, mem_bareLines_iff hf (fun p => (hfE p).2) p⟩⟩
  choose! f hf hfx hfE using hout
  -- the segments in the ends
  have hφ (e : E) (he : (e : X) ∈ bareLines F) :=
    exists_end_chart (hf e he e.2) fun p => (hfE e he e.2 p).1
  choose! φ hφ hφf using hφ
  obtain ⟨H, hH0, hH⟩ := exists_end_segments TE (finite_ends hE (hF 1) hB) (φ := φ) fun e he =>
    ⟨hφ e he, Subtype.ext ((hφf e he 0).trans (hfx e he e.2))⟩
  classical
  let k (x : X) : ℂ ≃ₜ ℂ := if hx : x ∈ E then H ⟨x, hx⟩ else .refl ℂ
  have hk (e : E) : k e = H e := dif_pos e.2
  have hk0 (x : X) (z : ℂ) : k x z = 0 ↔ z = 0 := by
    have h0 : k x 0 = 0 := by
      by_cases hx : x ∈ E
      · exact (congrArg (fun h : ℂ ≃ₜ ℂ => h 0) (hk ⟨x, hx⟩)).trans (hH0 _)
      · simp [k, hx]
    exact ⟨fun h => (k x).injective (h.trans h0.symm), fun h => h ▸ h0⟩
  -- the bands
  obtain ⟨b, ε₀, hε₀, hb, hb0, hbE, hbf, hloc⟩ := exists_bands hE hK hin
    (f := fun x => f x ∘ Prod.map (k x) id) fun x hx hxE =>
      ⟨(hf x hx hxE).comp ((k x).isOpenEmbedding.prodMap .id),
        (congrArg (fun z => f x (z, ⟨0, self_mem_Ici⟩)) ((hk0 x 0).2 rfl)).trans (hfx x hx hxE),
        fun p => ⟨(hfE x hx hxE _).1, (hfE x hx hxE _).2.trans (hk0 x p.1)⟩⟩
  have hbφ (e : E) (he : (e : X) ∈ bareLines F) {r : ℝ} (hr : r ∈ Icc 0 ε₀) :
      b e r = φ e (H e r) := by
    rw [hbf e he e.2 r hr, hφf e he, ← hk e]
    rfl
  -- their width
  have : CompactSpace (bareLines F) := isCompact_iff_compactSpace.1 hK
  have hU : ∀ᶠ s : Icc 0 ε₀ in 𝓝 ⟨0, le_rfl, hε₀.le⟩, ∀ y ∈ (univ : Set (bareLines F)),
      b y s ∉ closure (F 2 \ bareLines F) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    refine (hb.continuous.comp continuous_swap).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds ?_)
    show b y 0 ∉ closure (F 2 \ bareLines F)
    rw [hb0 y y.2]
    exact disjoint_left.1 (disjoint_closure_diff_bareLines hB) y.2
  obtain ⟨δ, hδ, hU⟩ := Metric.eventually_nhds_iff.1 hU
  obtain ⟨ε, ⟨T, hT, hTs⟩, hε, hεm⟩ := (hH.and (Ioo_mem_nhdsGT (lt_min hε₀ hδ))).exists
  have hεε : Icc 0 ε ⊆ Icc 0 ε₀ := Icc_subset_Icc_right (hεm.trans_le (min_le_left _ _)).le
  have h : IsBanding F b ε := by
    refine ⟨hε, hb.comp (IsEmbedding.id.prodMap (.inclusion hεε)), hb0, fun y hy r hr => ?_⟩
    refine hU (y := ⟨r, hεε hr⟩) ?_ ⟨y, hy⟩ trivial
    show dist r 0 < δ
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2.trans_lt (hεm.trans_le (min_le_right _ _))
  refine ⟨b, ε, h, fun x => ?_, T, hT, fun s hs => ?_⟩
  · by_cases hx : x ∈ bandSteps (bareLines F) b ε 2
    · obtain ⟨r, hr, -, y, hy, rfl⟩ := hx
      obtain ⟨h1, h2⟩ := hloc y hy r (hεε hr)
      by_cases hyE : y ∈ E
      · have h3 := h.isBookAt_of_chart hm hB (isBookAt_segmentSteps hε hr).prodHalf
          (((hf y hy hyE).comp ((k y).isOpenEmbedding.prodMap .id)).toOpenPartialHomeomorph _)
          trivial hr (.of_forall fun p => (hfE y hy hyE _).1)
          ((h2 hyE).mono fun p hp r hr => hp r (hεε hr))
        exact (hbf y hy hyE r (hεε hr)) ▸ h3
      · obtain ⟨g, hg, hgy, hgb⟩ := h1 hyE
        let e : ℂ × (univ : Set ℝ) ≃ₜ ℂ × ℝ :=
          (Homeomorph.refl ℂ).prodCongr (Homeomorph.Set.univ ℝ)
        have h4 : Tendsto e (𝓝 ((r : ℂ), ⟨0, trivial⟩)) (𝓝 ((r : ℂ), (0 : ℝ))) :=
          e.continuous.tendsto _
        have h5 : ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)), g p ∉ E :=
          (g.continuousAt hg).eventually (hE.isOpen_compl.mem_nhds (by
            rw [hgy]
            exact fun h => hyE ((hbE y hy r (hεε hr)).1 h)))
        have h3 := h.isBookAt_of_chart hm hB ((isBookAt_segmentSteps hε hr).prodLine ⟨0, trivial⟩)
          (e.toOpenPartialHomeomorph.trans g) ⟨trivial, hg⟩ hr
          ((h4.eventually h5).mono fun p hp => iff_of_false hp id)
          ((h4.eventually hgb).mono fun p hp r hr => hp r (hεε hr))
        exact hgy ▸ h3
    · refine (hB x).congr ?_
      filter_upwards [(h.isClosed_bandSteps hK 2).isOpen_compl.mem_nhds hx] with z hz
      exact ⟨Iff.rfl, fun i => (or_iff_left fun h => hz (bandSteps_subset i h)).symm⟩
  · have hzero (x : X) : x ∉ F 0 ∪ bandSteps (bareLines F) b ε 0 :=
      fun h => h.elim (hB x).notMem_zero id
    by_cases hs' : ∀ e : E, (e : X) ∈ bareLines F → Disjoint
        {x | (T.toHomeomorph.symm x).1 ∈ openSimplex s} ((fun r : ℝ => φ e (H e r)) '' Icc 0 ε)
    · obtain ⟨w, hw⟩ := hT
      rcases hw s hs with h1 | ⟨t, ht, h1⟩
      · exact ⟨0, fun x hx => absurd ⟨x, rfl⟩ (h1 x hx)⟩
      · obtain ⟨j, hj⟩ := hTE t ht
        refine ⟨j, fun x hx => ?_⟩
        obtain ⟨y, hyx, hy, -⟩ := h1 x hx
        obtain rfl : y = x := hyx
        have hyb : (y : X) ∉ bandSteps (bareLines F) b ε 2 := by
          rintro ⟨r, hr, -, z, hz, hzr⟩
          have hzE : z ∈ E := (hbE z hz r (hεε hr)).1 (hzr ▸ y.2)
          exact disjoint_left.1 (hs' ⟨z, hzE⟩ hz) hx
            ⟨r, hr, Subtype.ext ((hbφ ⟨z, hzE⟩ hz (hεε hr)).symm.trans hzr)⟩
        exact ⟨Or.inl (hj y hy).1, fun i hi h3 =>
          h3.elim ((hj y hy).2 i hi) fun h3 => hyb (bandSteps_subset i h3)⟩
    · push Not at hs'
      obtain ⟨e, he, hs'⟩ := hs'
      rcases hTs e he s hs with h1 | h1 | h1 | h1
      · refine ⟨1, fun x hx => ?_⟩
        obtain rfl : x = e := h1 hx
        exact ⟨Or.inl he.1, fun j hj => Nat.lt_one_iff.1 hj ▸ hzero _⟩
      · refine ⟨1, fun x hx => ?_⟩
        obtain rfl : x = φ e (H e ε) := h1 hx
        refine ⟨Or.inr ⟨ε, ⟨hε.le, le_rfl⟩, Or.inr rfl, e, he, ?_⟩, fun j hj =>
          Nat.lt_one_iff.1 hj ▸ hzero _⟩
        exact hbφ e he (hεε ⟨hε.le, le_rfl⟩)
      · refine ⟨2, fun x hx => ?_⟩
        obtain ⟨r, hr, rfl⟩ := h1 hx
        have h2 := h.mem_stratumOf hm he hr
        rwa [hbφ e he (hεε (Ioo_subset_Icc_self hr))] at h2
      · exact absurd h1 hs'

end CutOpen
