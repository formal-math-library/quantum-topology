/-
Segments at the bare points of a stratified surface.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.BookGerm

/-!
# Bare points

A point of step zero of a stratified surface is bare if no line begins there. In the strata of a
polyhedral decorated surface there is no such point: each point of step zero lies in the closure of
the lines. So each bare point gets a short segment as an additional line, whose other end is a new
point of step zero.

## Main statements

* `CutOpen.finite_step_zero`: the points of step zero of a compact surface are finitely many.
* `CutOpen.exists_steps_of_bare_points`: segments at the bare points make finer steps of a compact
  surface, without bare points.
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification

noncomputable section

namespace CutOpen

variable {X : Type*} [TopologicalSpace X] {E : Set X} {F : ℕ → Set X}

/-- The points of step zero of a surface are inner points where finitely many lines begin. -/
theorem IsBookAt.exists_pages {x : X} (h : IsBookAt E F 2 x) (hx : x ∈ F 0) :
    ∃ (P : Set (UnitSphere 1)) (f : Euc 2 → X), P.Finite ∧ IsOpenEmbedding f ∧ f 0 = x ∧
      (∀ y, f y ∉ E) ∧ ∀ i y, f y ∈ F i ↔ y ∈ coneSkeleton (fun i => {p | i = 0 → p ∈ P}) i := by
  cases h with
  | inner hG hf hE hF =>
    rw [hF] at hx
    cases hG with
    | line h => exact absurd hx id
    | pages hP => exact ⟨_, _, hP, hf, rfl, hE, hF⟩
  | outer hG hf hE hF => exact absurd ((hF 0 _).1 hx) id

/-- A bare point of a surface has a chart with no line. -/
theorem IsBookAt.exists_chart_of_bare {x : X} (h : IsBookAt E F 2 x) (hx : x ∈ F 0)
    (hb : x ∉ closure (F 1 \ F 0)) : ∃ f : ℂ → X, IsOpenEmbedding f ∧ f 0 = x ∧ (∀ z, f z ∉ E) ∧
      (∀ z, f z ∈ F 0 ↔ z = 0) ∧ ∀ z, f z ∈ F 1 ↔ z = 0 := by
  obtain ⟨P, f, -, hf, rfl, hE, hF⟩ := h.exists_pages hx
  have hP : P = ∅ := by
    by_contra hne
    obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hne
    have h0 : Tendsto (fun s : ℝ => Real.exp s • (q : Euc 2)) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.smul_const (q : Euc 2)
    refine hb (mem_closure_of_tendsto ((hf.continuous.tendsto 0).comp h0) (.of_forall fun s => ?_))
    exact ⟨(hF 1 _).2 fun _ _ => by rwa [direction_exp_smul], fun h =>
      exp_smul_ne_zero s q ((hF 0 _).1 h)⟩
  subst hP
  let e : ℂ ≃ₜ Euc 2 := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have he (z) : e z = 0 ↔ z = 0 := Complex.orthonormalBasisOneI.repr.map_eq_zero_iff
  refine ⟨f ∘ e, hf.comp e.isOpenEmbedding, congrArg f ((he 0).2 rfl), fun z => hE _, fun z => ?_,
    fun z => ?_⟩
  · rw [Function.comp_apply, hF]
    exact he z
  · rw [Function.comp_apply, hF]
    simp [coneSkeleton, he]

/-- The points of step zero of a compact surface are finitely many. -/
theorem finite_step_zero [CompactSpace X] (hF : IsClosed (F 0)) (h : ∀ x, IsBookAt E F 2 x) :
    (F 0).Finite := by
  choose! P f _ hf h0 _ hfF using fun x (hx : x ∈ F 0) => (h x).exists_pages hx
  obtain ⟨t, ht⟩ := hF.isCompact.elim_nhds_subcover' (fun x _ => range (f x)) fun x hx =>
    (hf x hx).isOpen_range.mem_nhds ⟨0, h0 x hx⟩
  refine (t.finite_toSet.image Subtype.val).subset fun x hx => ?_
  obtain ⟨y, hy, z, rfl⟩ := mem_iUnion₂.1 (ht hx)
  exact ⟨y, hy, by rw [show z = 0 from (hfF y y.2 0 z).1 hx, h0 y y.2]⟩

/-- A compact surface with steps that look like books has finer steps without bare points. They are
the same at the ends, and connected parts of the finer strata lie in strata of the given steps. -/
theorem exists_steps_of_bare_points [T2Space X] [CompactSpace X] (hF : ∀ i, IsClosed (F i))
    (hm : Monotone F) (h : ∀ x, IsBookAt E F 2 x) :
    ∃ F' : ℕ → Set X, (∀ i, IsClosed (F' i)) ∧ Monotone F' ∧ (∀ x, IsBookAt E F' 2 x) ∧
      F' 0 ⊆ closure (F' 1 \ F' 0) ∧ (∀ i, F' i ∩ E = F i ∩ E) ∧
      ∀ s : Set X, IsPreconnected s → ∀ i, s ⊆ stratumOf F' i → ∃ j, s ⊆ stratumOf F j := by
  let K : Set X := {x ∈ F 0 | x ∉ closure (F 1 \ F 0)}
  have hK : K.Finite := (finite_step_zero (hF 0) h).subset (sep_subset _ _)
  choose! φ hφ h0 hE hF0 hF1 using fun x (hx : x ∈ K) => (h x).exists_chart_of_bare hx.1 hx.2
  obtain ⟨U, hU, hUd⟩ := hK.t2_separation
  have hε (x) (hx : x ∈ K) : ∃ ε > 0, ∀ z ∈ segmentSteps ε 1, φ x z ∈ U x := by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hφ x hx).continuous.continuousAt
      (x := 0) ((hU x).2.mem_nhds ((h0 x hx).symm ▸ (hU x).1)))
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact h (by simpa [abs_of_nonneg hr.1] using hr.2)
  choose! ε hε hεU using hε
  let S (i : ℕ) : Set X := ⋃ x ∈ K, φ x '' (segmentSteps (ε x) 1 ∩ segmentSteps (ε x) i)
  have hseg (ε : ℝ) (i) : IsCompact (segmentSteps ε 1 ∩ segmentSteps ε i) := by
    have h1 : IsCompact (segmentSteps ε 1) := isCompact_Icc.image Complex.continuous_ofReal
    refine h1.inter_right ?_
    match i with
    | 0 => exact (toFinite {0, (ε : ℂ)}).isClosed
    | 1 => exact h1.isClosed
    | i + 2 => exact isClosed_univ
  have hS (i) : IsClosed (S i) := hK.isClosed_biUnion fun x hx =>
    ((hseg _ i).image (hφ x hx).continuous).isClosed
  have hS1 (i) : S i ⊆ S 1 := iUnion₂_mono fun x _ => image_mono fun z hz => ⟨hz.1, hz.1⟩
  have key (i) {x} (hx : x ∈ K) {z} (hz : φ x z ∈ U x) :
      φ x z ∈ F i ∪ S i ↔ z ∈ segmentSteps (ε x) i := by
    have h1 : (0 : ℂ) ∈ segmentSteps (ε x) 1 := ⟨0, ⟨le_rfl, (hε x hx).le⟩, by simp⟩
    have h2 (i) : (0 : ℂ) ∈ segmentSteps (ε x) i := match i with
      | 0 => .inl rfl
      | 1 => h1
      | _ + 2 => trivial
    constructor
    · rintro (hz' | hz')
      · match i with
        | 0 => exact ((hF0 x hx z).1 hz') ▸ h2 0
        | 1 => exact ((hF1 x hx z).1 hz') ▸ h2 1
        | _ + 2 => trivial
      · obtain ⟨y, hy, w, hw, hwz⟩ := mem_iUnion₂.1 hz'
        obtain rfl : y = x := hUd.elim hy hx (not_disjoint_iff.2 ⟨_, hεU y hy w hw.1, hwz ▸ hz⟩)
        exact (hφ y hy).injective hwz ▸ hw.2
    · intro hz'
      match i with
      | 0 =>
        refine .inr (mem_iUnion₂.2 ⟨x, hx, z, ⟨?_, hz'⟩, rfl⟩)
        rcases hz' with rfl | rfl
        exacts [h1, ⟨ε x, ⟨(hε x hx).le, le_rfl⟩, rfl⟩]
      | 1 => exact .inr (mem_iUnion₂.2 ⟨x, hx, z, ⟨hz', hz'⟩, rfl⟩)
      | _ + 2 => exact .inl ((h _).mem_step (by omega))
  have hSF {x} (hx : x ∈ S 1) (hx1 : x ∈ F 1) : x ∈ F 0 := by
    obtain ⟨p, hp, z, -, rfl⟩ := mem_iUnion₂.1 hx
    exact (hF0 p hp z).2 ((hF1 p hp z).1 hx1)
  have hS2 (i) : S 1 ⊆ S (i + 1) := iUnion₂_mono fun x _ => image_mono fun z hz =>
    ⟨hz.1, match i with
      | 0 => hz.1
      | _ + 1 => trivial⟩
  refine ⟨fun i => F i ∪ S i, fun i => (hF i).union (hS i), monotone_nat_of_le_succ fun i =>
    union_subset_union (hm i.le_succ) ((hS1 i).trans (hS2 i)), fun x => ?_, ?_, fun i => ?_,
    fun s hs i hi => ?_⟩
  · by_cases hx : x ∈ S 1
    · obtain ⟨p, hp, _, ⟨⟨r, hr, rfl⟩, -⟩, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨G, hG, e, he, heG⟩ := exists_isBook_segmentSteps (hε p hp) hr
      have hf := (hφ p hp).comp e.isOpenEmbedding
      suffices IsBookAt E (fun i => F i ∪ S i) 2 ((φ p ∘ e) 0) by
        rwa [Function.comp_apply, he] at this
      refine .of_eventually_inner hG hf ?_
      have hU' : ∀ᶠ y in 𝓝 0, φ p (e y) ∈ U p := hf.continuous.continuousAt
        ((hU p).2.mem_nhds (by rw [Function.comp_apply, he]; exact hεU p hp r ⟨r, hr, rfl⟩))
      filter_upwards [heG, hU'] with y hy hyU
      exact ⟨hE p hp _, fun i => (key i hp hyU).trans (hy i)⟩
    · refine (h x).congr ?_
      filter_upwards [(hS 1).isOpen_compl.mem_nhds hx] with y hy
      exact ⟨Iff.rfl, fun i => (or_iff_left fun hi => hy (hS1 i hi)).symm⟩
  · have hcl : S 1 ⊆ closure ((F 1 ∪ S 1) \ (F 0 ∪ S 0)) := by
      refine iUnion₂_subset fun p hp => ?_
      rintro _ ⟨_, ⟨⟨r, hr, rfl⟩, -⟩, rfl⟩
      rw [← closure_Ioo (hε p hp).ne] at hr
      refine map_mem_closure (f := fun r : ℝ => φ p r)
        ((hφ p hp).continuous.comp Complex.continuous_ofReal) hr fun r hr => ?_
      have hr1 : (r : ℂ) ∈ segmentSteps (ε p) 1 := ⟨r, Ioo_subset_Icc_self hr, rfl⟩
      refine ⟨(key 1 hp (hεU p hp r hr1)).2 hr1, fun h => ?_⟩
      rcases (key 0 hp (hεU p hp r hr1)).1 h with h | h
      · exact hr.1.ne' (Complex.ofReal_eq_zero.1 h)
      · exact hr.2.ne (Complex.ofReal_inj.1 h)
    rintro x (hx | hx)
    · by_cases hxK : x ∈ K
      · refine hcl (mem_iUnion₂.2 ⟨x, hxK, 0, ?_, h0 x hxK⟩)
        exact ⟨⟨0, ⟨le_rfl, (hε x hxK).le⟩, by simp⟩, ⟨0, ⟨le_rfl, (hε x hxK).le⟩, by simp⟩⟩
      · refine closure_mono ?_ (not_not.1 fun h => hxK ⟨hx, h⟩)
        exact fun y hy => ⟨.inl hy.1, fun h => hy.2 (h.elim id fun h => hSF (hS1 0 h) hy.1)⟩
    · exact hcl (hS1 0 hx)
  · rw [union_inter_distrib_right, union_eq_left]
    rintro y ⟨hy, hyE⟩
    obtain ⟨p, hp, z, -, rfl⟩ := mem_iUnion₂.1 hy
    exact absurd hyE (hE p hp z)
  · match i with
    | 0 =>
      have hfin : (F 0 ∪ S 0).Finite := by
        refine (finite_step_zero (hF 0) h).union (hK.biUnion fun x _ => ?_)
        exact ((toFinite {0, (ε x : ℂ)}).subset inter_subset_right).image _
      rcases (not_nontrivial_iff.1 fun hn => hs.infinite_of_nontrivial hn
        (hfin.subset fun x hx => (hi hx).1)).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · exact ⟨0, empty_subset _⟩
      · have hx : ∃ j, x ∈ F j := ⟨2, (h x).mem_step le_rfl⟩
        classical
        exact ⟨Nat.find hx, singleton_subset_iff.2 ⟨Nat.find_spec hx, fun _ => Nat.find_min hx⟩⟩
    | 1 =>
      have hd : s ∩ (F 1 ∩ S 1) = ∅ := disjoint_iff_inter_eq_empty.1 <| disjoint_left.2
        fun x hx h => (hi hx).2 0 one_pos (.inl (hSF h.2 h.1))
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hs _ _ (hF 1) (hS 1)
        (fun x hx => (hi hx).1) hd with h' | h'
      · exact ⟨1, fun x hx => ⟨h' hx, fun k hk h => (hi hx).2 k hk (.inl h)⟩⟩
      · exact ⟨2, fun x hx => ⟨(h x).mem_step le_rfl, fun k hk h =>
          (hi hx).2 0 one_pos (.inl (hSF (h' hx) (hm (Nat.le_of_lt_succ hk) h)))⟩⟩
    | 2 => exact ⟨2, fun x hx => ⟨(h x).mem_step le_rfl, fun k hk h => (hi hx).2 k hk (.inl h)⟩⟩
    | i + 3 => exact ⟨0, fun x hx => absurd (.inl ((h x).mem_step le_rfl)) ((hi hx).2 2 (by omega))⟩

end CutOpen
