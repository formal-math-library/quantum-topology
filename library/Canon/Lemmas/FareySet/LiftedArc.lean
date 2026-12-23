/-
The lifts of an arc between marked points to the universal cover and their cusps.
-/
import Canon.Lemmas.FareySet.CuspPoint
import Canon.Lemmas.FareySet.DiscCusp
import Canon.Lemmas.FareySet.LiftEnds
import Canon.Lemmas.FareySet.DiscChart
import Canon.Lemmas.Topology.DiscInterlaced
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Lifted arcs

Let `K` be a compact surface, `P` a finite set of marked points, and let an ideal triangulation on
a Farey set live in the universal cover `p : E → S` of `S = K \ P`.  A path `γ` of `K` between
marked points which meets no marked point in between lifts to a path of `E` on the open interval
whose two ends run into two cusps, over the ends of `γ`.  These two cusps are unique up to the deck
transformations; as an unordered pair they depend only on the image of an injective `γ`, and they
do not change when `γ` is moved by an isotopy fixing the marked points.  If two lifted arcs are
disjoint, their pairs of cusps do not cross.

## Main definitions and results

* `FareySet.IsLiftedArc p cusp γ u a b`: `u` lifts the inside of `γ` and runs from `a` to `b`.
* `FareySet.IdealTriangulation.exists_isLiftedArc`, `IsLiftedArc.exists_smul_eq`: existence and
  uniqueness up to a deck transformation.
* `FareySet.IdealTriangulation.exists_smul_eq_of_range_eq`: the pair of an injective arc.
* `FareySet.IdealTriangulation.exists_isLiftedArc_isotopy`: invariance under isotopy.
* `FareySet.IdealTriangulation.not_crosses_of_isLiftedArc`: disjoint lifts do not cross, whence
  `not_crosses_smul_of_disjoint` and `not_crosses_smul_of_injective`.
-/

open Filter Topology Set
open scoped unitInterval ComplexConjugate

noncomputable section

namespace FareySet

/-- The open unit interval inside the closed one. -/
def toUnitInterval (t : Ioo (0 : ℝ) 1) : I := ⟨t, Ioo_subset_Icc_self t.2⟩

/-- The inclusion of the open unit interval in the closed one is continuous. -/
theorem continuous_toUnitInterval : Continuous toUnitInterval :=
  continuous_subtype_val.subtype_mk _

/-- A point of the open unit interval is not the start of the closed one. -/
theorem toUnitInterval_ne_zero (t : Ioo (0 : ℝ) 1) : toUnitInterval t ≠ 0 := fun h =>
  t.2.1.ne' (congrArg Subtype.val h)

/-- A point of the open unit interval is not the end of the closed one. -/
theorem toUnitInterval_ne_one (t : Ioo (0 : ℝ) 1) : toUnitInterval t ≠ 1 := fun h =>
  t.2.2.ne (congrArg Subtype.val h)

/-- A point of the closed unit interval other than its ends is in the open one. -/
theorem exists_toUnitInterval_eq {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ∃ s, toUnitInterval s = t :=
  ⟨⟨t, lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm),
    lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)⟩, rfl⟩

/-- The end at `0` of the open interval runs to the start of the closed one. -/
theorem tendsto_toUnitInterval_zero :
    Tendsto toUnitInterval (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)) (𝓝 0) := by
  rw [tendsto_subtype_rng]
  exact tendsto_comap

/-- The end at `1` of the open interval runs to the end of the closed one. -/
theorem tendsto_toUnitInterval_one :
    Tendsto toUnitInterval (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)) (𝓝 1) := by
  rw [tendsto_subtype_rng]
  exact tendsto_comap

/-- Near each end the open interval leaves every compact set. -/
theorem comap_le_cocompact_Ioo {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x) ≤ cocompact (Ioo (0 : ℝ) 1) := by
  intro s hs
  obtain ⟨C, hC, hCs⟩ := mem_cocompact.1 hs
  refine mem_comap.2 ⟨(Subtype.val '' C)ᶜ,
    (hC.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds ?_, fun t ht => hCs ?_⟩
  · rintro ⟨t, -, rfl⟩
    exact hx t.2
  · exact fun htC => ht ⟨t, htC, rfl⟩

variable {K : Type*} [TopologicalSpace K] {P : Set K} {E : Type*} [TopologicalSpace E]
  {G C ι : Type*}

/-- The path `u` on the open interval is a *lift* of the inside of the path `γ` of `K` to `E`
running from the cusp `a` to the cusp `b`. -/
structure IsLiftedArc (p : E → {x : K // x ∉ P}) (cusp : C → Filter E) (γ : I → K)
    (u : Ioo (0 : ℝ) 1 → E) (a b : C) : Prop where
  /-- The lift is continuous. -/
  continuous : Continuous u
  /-- The lift is over the inside of the path. -/
  proj_eq : ∀ t, (p (u t)).1 = γ (toUnitInterval t)
  /-- The lift runs into the first cusp at the start. -/
  tendsto_zero : Tendsto u (comap Subtype.val (𝓝 0)) (cusp a)
  /-- The lift runs into the second cusp at the end. -/
  tendsto_one : Tendsto u (comap Subtype.val (𝓝 1)) (cusp b)

variable [T2Space K] [CompactSpace K] [Group G] [CircularOrder C] [MulAction G C]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}
  {γ γ' : I → K} {u u' : Ioo (0 : ℝ) 1 → E} {a b a' b' : C}

omit [CompactSpace K] in
/-- The inside of a path between marked points leaves every compact set of the complement of the
marked points at both ends. -/
theorem tendsto_cocompact_of_tendsto {α : Type*} {l : Filter α} {f : α → {x : K // x ∉ P}}
    {m : K} (hm : m ∈ P) (hf : Tendsto (fun t => (f t).1) l (𝓝 m)) :
    Tendsto f l (cocompact {x : K // x ∉ P}) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun C hC => ?_
  have hmC : m ∉ Subtype.val '' C := by
    rintro ⟨x, -, rfl⟩
    exact x.2 hm
  filter_upwards [hf.eventually ((hC.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
    hmC)] with t ht htC
  exact ht ⟨f t, htC, rfl⟩

namespace IdealTriangulation

omit [CompactSpace K] in
/-- A continuous lift of the inside of a path between marked points runs into two cusps. -/
theorem exists_isLiftedArc_of_continuous (T : IdealTriangulation G p cusp ι) (hγ : Continuous γ)
    (h0 : γ 0 ∈ P) (h1 : γ 1 ∈ P) (hu : Continuous u)
    (hpu : ∀ t, (p (u t)).1 = γ (toUnitInterval t)) : ∃ a b, IsLiftedArc p cusp γ u a b := by
  have := neBot_comap_zero
  have := neBot_comap_one
  obtain ⟨a, ha, -⟩ := T.existsUnique_tendsto_cusp (fun _ => exists_isPreconnected_comap_zero) hu
    (tendsto_cocompact_of_tendsto h0
      (((hγ.tendsto 0).comp tendsto_toUnitInterval_zero).congr fun t => (hpu t).symm))
  obtain ⟨b, hb, -⟩ := T.existsUnique_tendsto_cusp (fun _ => exists_isPreconnected_comap_one) hu
    (tendsto_cocompact_of_tendsto h1
      (((hγ.tendsto 1).comp tendsto_toUnitInterval_one).congr fun t => (hpu t).symm))
  exact ⟨a, b, hu, hpu, ha, hb⟩

omit [CompactSpace K] in
/-- **Lifts exist**: a path between marked points has a lifted arc through every point over a
point of its inside. -/
theorem exists_isLiftedArc (T : IdealTriangulation G p cusp ι) (hγ : Continuous γ) (h0 : γ 0 ∈ P)
    (h1 : γ 1 ∈ P) (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ P) (t₀ : Ioo (0 : ℝ) 1) (e : E)
    (he : (p e).1 = γ (toUnitInterval t₀)) :
    ∃ u a b, u t₀ = e ∧ IsLiftedArc p cusp γ u a b := by
  have : ContractibleSpace (Ioo (0 : ℝ) 1) := (convex_Ioo 0 1).contractibleSpace ⟨t₀, t₀.2⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  let f : C(Ioo (0 : ℝ) 1, {x : K // x ∉ P}) :=
    ⟨fun t => ⟨γ (toUnitInterval t),
      hint _ (toUnitInterval_ne_zero t) (toUnitInterval_ne_one t)⟩,
      (hγ.comp continuous_toUnitInterval).subtype_mk _⟩
  obtain ⟨U, ⟨hU0, hU⟩, -⟩ := T.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts
    f t₀ e (Subtype.ext he)
  obtain ⟨a, b, h⟩ := T.exists_isLiftedArc_of_continuous hγ h0 h1 U.continuous
    fun t => congrArg Subtype.val (congrFun hU t)
  exact ⟨U, a, b, hU0, h⟩

/-- The cusps of a lifted arc are over the ends of the path. -/
theorem cuspPoint_eq_of_isLiftedArc (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    (hγ : Continuous γ) (h : IsLiftedArc p cusp γ u a b) :
    T.cuspPoint hP a = γ 0 ∧ T.cuspPoint hP b = γ 1 := by
  have := neBot_comap_zero
  have := neBot_comap_one
  exact ⟨T.cuspPoint_eq_of_tendsto hP h.tendsto_zero
      (((hγ.tendsto 0).comp tendsto_toUnitInterval_zero).congr fun t => (h.proj_eq t).symm),
    T.cuspPoint_eq_of_tendsto hP h.tendsto_one
      (((hγ.tendsto 1).comp tendsto_toUnitInterval_one).congr fun t => (h.proj_eq t).symm)⟩

omit [T2Space K] [CompactSpace K] in
/-- A deck transformation carries a lifted arc to a lifted arc. -/
theorem isLiftedArc_smul (T : IdealTriangulation G p cusp ι) (h : IsLiftedArc p cusp γ u a b)
    (g : G) : IsLiftedArc p cusp γ (fun t => g • u t) (g • a) (g • b) := by
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  exact ⟨h.continuous.const_smul g,
    fun t => by rw [T.isQuotientCoveringMap.map_smul, h.proj_eq],
    T.tendsto_smul_cusp g h.tendsto_zero, T.tendsto_smul_cusp g h.tendsto_one⟩

omit [T2Space K] [CompactSpace K] in
/-- **Lifts are unique up to deck transformations.** -/
theorem exists_smul_eq_of_isLiftedArc (T : IdealTriangulation G p cusp ι)
    (h : IsLiftedArc p cusp γ u a b) (h' : IsLiftedArc p cusp γ u' a' b') :
    ∃ g : G, (∀ t, g • u t = u' t) ∧ g • a = a' ∧ g • b = b' := by
  have := neBot_comap_zero
  have := neBot_comap_one
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo zero_lt_one)
  obtain ⟨g, hg⟩ := T.exists_smul_eq_lift h.continuous h'.continuous
    fun t => Subtype.ext ((h.proj_eq t).trans (h'.proj_eq t).symm)
  refine ⟨g, hg, T.eq_of_tendsto_cusp ?_ h'.tendsto_zero, T.eq_of_tendsto_cusp ?_ h'.tendsto_one⟩
  · exact (T.tendsto_smul_cusp g h.tendsto_zero).congr hg
  · exact (T.tendsto_smul_cusp g h.tendsto_one).congr hg

omit [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] in
/-- The inside of an injective arc between marked points is closedly embedded in the complement
of the marked points. -/
theorem isClosedEmbedding_of_injective (hp : Continuous p) (hP : P.Finite) (hγ : Continuous γ)
    (h0 : γ 0 ∈ P) (h1 : γ 1 ∈ P) (hu : Continuous u)
    (hpu : ∀ t, (p (u t)).1 = γ (toUnitInterval t))
    (hinj : ∀ s t, γ (toUnitInterval s) = γ (toUnitInterval t) → s = t) :
    IsClosedEmbedding fun t => p (u t) := by
  have : LocallyCompactSpace {x : K // x ∉ P} :=
    hP.isClosed.isOpen_compl.locallyCompactSpace
  refine .of_continuous_injective_isClosedMap (hp.comp hu)
    (fun s t e => hinj s t (by rw [← hpu, ← hpu]; exact congrArg Subtype.val e)) ?_
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hp.comp hu, ?_⟩).isClosedMap
  refine Tendsto.mono_left (tendsto_sup.2 ⟨?_, ?_⟩) cocompact_Ioo_le
  · exact tendsto_cocompact_of_tendsto h0
      (((hγ.tendsto 0).comp tendsto_toUnitInterval_zero).congr fun t => (hpu t).symm)
  · exact tendsto_cocompact_of_tendsto h1
      (((hγ.tendsto 1).comp tendsto_toUnitInterval_one).congr fun t => (hpu t).symm)

omit [TopologicalSpace K] [TopologicalSpace E] [T2Space K] [CompactSpace K] [CircularOrder C]
  [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] in
/-- The insides of two paths with one image between marked points have one image. -/
theorem range_proj_subset (hrange : range γ ⊆ range γ') (h0' : γ' 0 ∈ P) (h1' : γ' 1 ∈ P)
    (hpu : ∀ t, (p (u t)).1 = γ (toUnitInterval t))
    (hpu' : ∀ t, (p (u' t)).1 = γ' (toUnitInterval t)) :
    range (fun t => p (u t)) ⊆ range fun t => p (u' t) := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs⟩ := hrange ⟨toUnitInterval t, rfl⟩
  have hnot : γ' s ∉ P := by
    rw [hs, ← hpu t]
    exact (p (u t)).2
  obtain ⟨s', rfl⟩ := exists_toUnitInterval_eq
    (t := s) (fun e => hnot (e ▸ h0')) (fun e => hnot (e ▸ h1'))
  exact ⟨s', Subtype.ext (by rw [hpu', hs, hpu])⟩

omit [T2Space K] [CompactSpace K] in
/-- A reparametrised lift runs at each end into one of its two cusps. -/
theorem eq_or_eq_of_tendsto_comp (T : IdealTriangulation G p cusp ι)
    (h : IsLiftedArc p cusp γ u a b) (φ : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1) {x : ℝ}
    [(comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x)).NeBot] (hx : x ∉ Ioo (0 : ℝ) 1) {c : C}
    (hc : Tendsto (u ∘ φ) (comap Subtype.val (𝓝 x)) (cusp c)) : c = a ∨ c = b := by
  by_contra hne
  push Not at hne
  have hφ : Tendsto φ (comap Subtype.val (𝓝 x))
      (comap Subtype.val (𝓝 0) ⊔ comap Subtype.val (𝓝 1)) :=
    (φ.map_cocompact.le.trans cocompact_Ioo_le).trans'
      (map_mono (comap_le_cocompact_Ioo hx))
  exact hc.not_tendsto ((T.disjoint_cusp _ _ hne.1).sup_right (T.disjoint_cusp _ _ hne.2))
    (((h.tendsto_zero.mono_right le_sup_left).sup
      (h.tendsto_one.mono_right le_sup_right)).comp hφ)

omit [T2Space K] [CompactSpace K] in
/-- Two lifts which differ by a reparametrisation have one pair of cusps. -/
theorem pair_eq_of_comp (T : IdealTriangulation G p cusp ι) (h : IsLiftedArc p cusp γ u a b)
    (φ : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1) (h' : IsLiftedArc p cusp γ' (u ∘ φ) a' b') :
    s(a, b) = s(a', b') := by
  have := neBot_comap_zero
  have := neBot_comap_one
  have i₁ := T.eq_or_eq_of_tendsto_comp h φ (by simp) h'.tendsto_zero
  have i₂ := T.eq_or_eq_of_tendsto_comp h φ (by simp) h'.tendsto_one
  have i₃ := T.eq_or_eq_of_tendsto_comp h' φ.symm (x := 0) (c := a) (by simp)
    (by simpa [Function.comp_def] using h.tendsto_zero)
  have i₄ := T.eq_or_eq_of_tendsto_comp h' φ.symm (x := 1) (c := b) (by simp)
    (by simpa [Function.comp_def] using h.tendsto_one)
  rw [Sym2.eq_iff]
  rcases i₁ with rfl | rfl <;> rcases i₂ with rfl | rfl
  · rcases i₄ with e | e <;> exact Or.inl ⟨rfl, e⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases i₃ with e | e <;> exact Or.inl ⟨e, rfl⟩

/-- **The unordered pair of cusps of an injective arc depends only on its image.** -/
theorem exists_smul_eq_of_range_eq (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    (hγ : Continuous γ) (hγ' : Continuous γ') (h0 : γ 0 ∈ P) (h1 : γ 1 ∈ P)
    (h0' : γ' 0 ∈ P) (h1' : γ' 1 ∈ P)
    (hinj : ∀ s t, γ (toUnitInterval s) = γ (toUnitInterval t) → s = t)
    (hinj' : ∀ s t, γ' (toUnitInterval s) = γ' (toUnitInterval t) → s = t)
    (hrange : range γ = range γ') (h : IsLiftedArc p cusp γ u a b)
    (h' : IsLiftedArc p cusp γ' u' a' b') :
    ∃ g : G, s(g • a, g • b) = s(a', b') := by
  have hp := T.isQuotientCoveringMap.isCoveringMap.continuous
  have e₁ := isClosedEmbedding_of_injective hp hP hγ h0 h1 h.continuous h.proj_eq hinj
  have e₂ := isClosedEmbedding_of_injective hp hP hγ' h0' h1' h'.continuous h'.proj_eq hinj'
  have hr : range (fun t => p (u' t)) = range fun t => p (u t) :=
    (range_proj_subset hrange.ge h0 h1 h'.proj_eq h.proj_eq).antisymm
      (range_proj_subset hrange.le h0' h1' h.proj_eq h'.proj_eq)
  let φ : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 := e₂.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hr).trans e₁.isEmbedding.toHomeomorph.symm)
  have hφ : ∀ t, p (u (φ t)) = p (u' t) := fun t =>
    congrArg Subtype.val (e₁.isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (e₂.isEmbedding.toHomeomorph t)))
  obtain ⟨a₁, b₁, h₁⟩ := T.exists_isLiftedArc_of_continuous (u := u ∘ φ) hγ' h0' h1'
    (h.continuous.comp φ.continuous)
    fun t => (congrArg Subtype.val (hφ t)).trans (h'.proj_eq t)
  obtain ⟨g, -, ga, gb⟩ := T.exists_smul_eq_of_isLiftedArc h₁ h'
  exact ⟨g, by simpa [ga, gb] using congrArg (Sym2.map (g • ·)) (T.pair_eq_of_comp h φ h₁)⟩

/-- **An isotopy fixing the marked points keeps the cusps of a lifted arc.** -/
theorem exists_isLiftedArc_isotopy [LocallyConnectedSpace K] (T : IdealTriangulation G p cusp ι)
    (hP : P.Finite) (h : I → K ≃ₜ K) (hh : Continuous fun x : I × K => h x.1 x.2)
    (hh0 : h 0 = Homeomorph.refl K) (hfix : ∀ t, ∀ x ∈ P, h t x = x)
    (hu : IsLiftedArc p cusp γ u a b) (t₁ : I) :
    ∃ u', IsLiftedArc p cusp (fun t => h t₁ (γ t)) u' a b := by
  have hopen : IsOpen {x : K | x ∉ P} := hP.isClosed.isOpen_compl
  have : LocallyCompactSpace {x : K // x ∉ P} := hopen.locallyCompactSpace
  have : LocallyConnectedSpace {x : K // x ∉ P} := hopen.locallyConnectedSpace
  have hmem : ∀ t x, x ∉ P ↔ h t x ∉ P := fun t x => not_congr
    ⟨fun hx => (hfix t x hx).symm ▸ hx, fun hx => (h t).injective (hfix t _ hx) ▸ hx⟩
  let F : C(I × {x : K // x ∉ P}, {x : K // x ∉ P}) :=
    ⟨fun q => ⟨h q.1 q.2.1, (hmem q.1 q.2.1).1 q.2.2⟩,
      (hh.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  obtain ⟨H, hH, hH0⟩ := exists_lift_homotopy T.isQuotientCoveringMap.isCoveringMap F
    fun x => Subtype.ext (by simp [F, hh0])
  have hstage : ∀ t, IsHomeomorph fun x => F (t, x) := fun t =>
    ((h t).subtype fun x => hmem t x).isHomeomorph
  have key : ∀ (l : Filter (Ioo (0 : ℝ) 1)), l.NeBot →
      (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) → ∀ c, Tendsto u l (cusp c) →
      Tendsto (fun x => H (t₁, u x)) l (cusp c) := fun l hl hbasis c hc =>
    tendsto_lift_cusp T.disjoint_cusp (fun l hl hb ht => T.exists_le_cusp l hl ht hb) F hstage H
      hH hH0 hbasis hu.continuous hc ((T.tendsto_cusp c).comp hc) t₁
  refine ⟨fun x => H (t₁, u x), H.continuous.comp (continuous_const.prodMk hu.continuous),
    fun t => ?_, key _ neBot_comap_zero (fun _ => exists_isPreconnected_comap_zero) a
      hu.tendsto_zero,
    key _ neBot_comap_one (fun _ => exists_isPreconnected_comap_one) b hu.tendsto_one⟩
  rw [hH]
  exact congrArg (h t₁) (hu.proj_eq t)

/-- A path on the open interval with limits at both ends extends to the closed interval. -/
private theorem exists_extension {f : Ioo (0 : ℝ) 1 → ℂ} (hf : Continuous f) {A B : ℂ}
    (hA : Tendsto f (comap Subtype.val (𝓝 0)) (𝓝 A))
    (hB : Tendsto f (comap Subtype.val (𝓝 1)) (𝓝 B)) :
    ∃ F : I → ℂ, Continuous F ∧ F 0 = A ∧ F 1 = B ∧ ∀ t, F (toUnitInterval t) = f t := by
  classical
  let F : I → ℂ := fun t => if t = 0 then A else if t = 1 then B else
    if ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 then f ⟨t, ht⟩ else 0
  have hF : ∀ t, F (toUnitInterval t) = f t := fun t => by
    simp only [F, if_neg (toUnitInterval_ne_zero t), if_neg (toUnitInterval_ne_one t)]
    exact dif_pos t.2
  refine ⟨F, continuous_iff_continuousAt.2 fun t => ?_, if_pos rfl,
    by simp [F, show (1 : I) ≠ 0 from one_ne_zero], hF⟩
  have hrange : IsOpenEmbedding toUnitInterval := by
    refine ⟨IsEmbedding.of_comp continuous_toUnitInterval continuous_subtype_val
      IsEmbedding.subtypeVal, ?_⟩
    have e : range toUnitInterval = ({0, 1} : Set I)ᶜ := by
      ext s
      simp only [mem_range, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ ⟨toUnitInterval_ne_zero r, toUnitInterval_ne_one r⟩,
        fun h => exists_toUnitInterval_eq h.1 h.2⟩
    rw [e]
    exact (toFinite _).isClosed.isOpen_compl
  by_cases ht : t = 0 ∨ t = 1
  · -- near an end
    refine tendsto_nhds.2 fun V hV hVt => ?_
    have aux : ∀ (x : I) (A : ℂ), F x = A → A ∈ V →
        Tendsto f (comap Subtype.val (𝓝 (x : ℝ))) (𝓝 A) → ∀ y : I, (x = 0 ∧ y = 1 ∨
          x = 1 ∧ y = 0) → F ⁻¹' V ∈ 𝓝 x := by
      intro x A hx hAV hlim y hy
      obtain ⟨W, hW, hWV⟩ := mem_comap.1 (hlim (hV.mem_nhds hAV))
      have hxy : ({y} : Set I)ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds (by
        rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      filter_upwards [hxy, continuous_subtype_val.continuousAt.preimage_mem_nhds hW]
        with s hsy hsW
      by_cases hsx : s = x
      · rwa [mem_preimage, hsx, hx]
      · obtain ⟨r, rfl⟩ : ∃ r, toUnitInterval r = s := by
          rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact exists_toUnitInterval_eq hsx hsy
          · exact exists_toUnitInterval_eq hsy hsx
        rw [mem_preimage, hF]
        exact hWV hsW
    rcases ht with rfl | rfl
    · exact aux 0 _ rfl hVt (by simpa [F] using hA) 1 (Or.inl ⟨rfl, rfl⟩)
    · exact aux 1 _ rfl hVt (by simpa [F] using hB) 0 (Or.inr ⟨rfl, rfl⟩)
  · push Not at ht
    obtain ⟨r, rfl⟩ := exists_toUnitInterval_eq ht.1 ht.2
    rw [← hrange.continuousAt_iff]
    exact hf.continuousAt.congr (Eventually.of_forall fun s => (hF s).symm)

omit [T2Space K] [CompactSpace K] in
/-- **Disjoint lifted arcs have pairs of cusps which do not cross.** -/
theorem not_crosses_of_isLiftedArc (T : IdealTriangulation G p cusp ι)
    (h : IsLiftedArc p cusp γ u a b) (h' : IsLiftedArc p cusp γ' u' a' b')
    (hdisj : ∀ s t, u s ≠ u' t) : ¬ Crosses s(a, b) s(a', b') := by
  rintro ⟨x, y, z, w, hxy, hzw, hz, hw⟩
  obtain ⟨d, θ, hd, hdinj, hdball, hdlim, hθ⟩ := T.exists_disc
  obtain ⟨Γ, hΓ, hΓ0, hΓ1, hΓf⟩ := exists_extension (hd.comp h.continuous)
    ((hdlim a).comp h.tendsto_zero) ((hdlim b).comp h.tendsto_one)
  obtain ⟨Δ, hΔ, hΔ0, hΔ1, hΔf⟩ := exists_extension (hd.comp h'.continuous)
    ((hdlim a').comp h'.tendsto_zero) ((hdlim b').comp h'.tendsto_one)
  have hball : ∀ {Φ : I → ℂ} {v : Ioo (0 : ℝ) 1 → E} {c c' : C}, Φ 0 = ((θ c).toCircle : ℂ) →
      Φ 1 = ((θ c').toCircle : ℂ) → (∀ t, Φ (toUnitInterval t) = d (v t)) →
      ∀ t, (‖Φ t‖ = 1 ∧ (Φ t = ((θ c).toCircle : ℂ) ∨ Φ t = ((θ c').toCircle : ℂ))) ∨
        ∃ r, toUnitInterval r = t ∧ ‖Φ t‖ < 1 := by
    intro Φ v c c' e0 e1 ef t
    by_cases ht0 : t = 0
    · exact Or.inl ⟨by rw [ht0, e0]; exact Circle.norm_coe _, Or.inl (ht0 ▸ e0)⟩
    by_cases ht1 : t = 1
    · exact Or.inl ⟨by rw [ht1, e1]; exact Circle.norm_coe _, Or.inr (ht1 ▸ e1)⟩
    obtain ⟨r, rfl⟩ := exists_toUnitInterval_eq ht0 ht1
    exact Or.inr ⟨r, rfl, by rw [ef]; exact hdball _⟩
  have hle : ∀ {Φ : I → ℂ} {v : Ioo (0 : ℝ) 1 → E} {c c' : C}, Φ 0 = ((θ c).toCircle : ℂ) →
      Φ 1 = ((θ c').toCircle : ℂ) → (∀ t, Φ (toUnitInterval t) = d (v t)) → ∀ t, ‖Φ t‖ ≤ 1 :=
    fun e0 e1 ef t => by
      rcases hball e0 e1 ef t with h | ⟨-, -, h⟩
      · exact h.1.le
      · exact h.le
  have hpos : ∀ {α β δ : C}, sbtw α β δ → 0 < (conj (((θ β).toCircle : ℂ) - (θ α).toCircle) *
      (((θ δ).toCircle : ℂ) - (θ α).toCircle)).im := fun h => cross_pos_of_sbtw ((hθ _ _ _).1 h)
  have hneg : ∀ {α β δ : C}, sbtw α δ β → (conj (((θ β).toCircle : ℂ) - (θ α).toCircle) *
      (((θ δ).toCircle : ℂ) - (θ α).toCircle)).im < 0 := fun h => by
    have := hpos h
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at this ⊢
    linarith
  have hne : ∀ {α β : C}, α ≠ β → ((θ α).toCircle : ℂ) ≠ (θ β).toCircle := by
    intro α β hab he
    exact hab (angle_injective_of_sbtw_iff hθ T.exists_three (toCircle_coe_injective he))
  -- the interlaced ends, in the order of the two paths
  obtain ⟨c₁, c₂, hc, hlo, hhi⟩ : ∃ c₁ c₂, (c₁ = a' ∧ c₂ = b' ∨ c₁ = b' ∧ c₂ = a') ∧
      sbtw a c₁ b ∧ sbtw b c₂ a := by
    rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, hz, hw⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, hz, hw⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, hw, hz⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, hw, hz⟩
  have hsep : ∀ {α : C}, (α = a ∨ α = b) → α ≠ a' ∧ α ≠ b' := by
    have hab := T.isFareyAction
    rintro α (rfl | rfl) <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;>
      rintro rfl <;>
      first
      | exact sbtw_irrefl_left hlo
      | exact sbtw_irrefl_right hlo
      | exact sbtw_irrefl_left hhi
      | exact sbtw_irrefl_right hhi
  obtain ⟨Δ', v', hΔ'0, hΔ'1, hΔ'c, hΔ'f, hv'⟩ : ∃ (Δ' : I → ℂ) (v' : Ioo (0 : ℝ) 1 → E),
      Δ' 0 = ((θ c₁).toCircle : ℂ) ∧ Δ' 1 = ((θ c₂).toCircle : ℂ) ∧ Continuous Δ' ∧
      (∀ t, Δ' (toUnitInterval t) = d (v' t)) ∧ ∀ t, ∃ s, v' t = u' s := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Δ, u', hΔ0, hΔ1, hΔ, hΔf, fun t => ⟨t, rfl⟩⟩
    · refine ⟨Δ ∘ σ, fun t => u' ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩,
        by simp [hΔ1], by simp [hΔ0], hΔ.comp unitInterval.continuous_symm, fun t => ?_,
        fun t => ⟨_, rfl⟩⟩
      exact hΔf ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩
  obtain ⟨s, t, hst⟩ := Complex.exists_eq_of_interlaced_closedBall hΓ hΔ'c (hle hΓ0 hΓ1 hΓf)
    (hle hΔ'0 hΔ'1 hΔ'f) (by rw [hΓ0]; exact Circle.norm_coe _)
    (by rw [hΓ1]; exact Circle.norm_coe _) (by rw [hΔ'0]; exact Circle.norm_coe _)
    (by rw [hΔ'1]; exact Circle.norm_coe _) (by rw [hΓ0, hΓ1, hΔ'0]; exact hneg hlo)
    (by rw [hΓ0, hΓ1, hΔ'1]; exact hpos (sbtw_cyclic_right hhi))
  have hmem : ∀ c, (c = c₁ ∨ c = c₂) → c = a' ∨ c = b' := by
    rintro c (rfl | rfl) <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rcases hball hΓ0 hΓ1 hΓf s with ⟨hs1, hs⟩ | ⟨r, rfl, hs1⟩ <;>
    rcases hball hΔ'0 hΔ'1 hΔ'f t with ⟨ht1, ht⟩ | ⟨r', rfl, ht1⟩
  · have hkey : ∀ {α c : C}, (α = a ∨ α = b) → (c = c₁ ∨ c = c₂) → α ≠ c := fun hα hc' e =>
      (hmem _ hc').elim (fun q => (hsep hα).1 (e.trans q)) fun q => (hsep hα).2 (e.trans q)
    rw [hst] at hs
    rcases hs with hs | hs <;> rcases ht with ht | ht <;>
      exact hne (hkey (by simp) (by simp)) (hs.symm.trans ht)
  · rw [hst] at hs1
    exact ht1.ne hs1
  · rw [hst] at hs1
    exact hs1.ne ht1
  · obtain ⟨s', hs'⟩ := hv' r'
    rw [hΓf, hΔ'f] at hst
    exact hdisj r s' ((hdinj hst).trans hs')

omit [T2Space K] [CompactSpace K] in
/-- **Lifts of disjoint arcs do not cross**: the pair of cusps of one crosses no translate of the
pair of the other. -/
theorem not_crosses_smul_of_disjoint (T : IdealTriangulation G p cusp ι)
    (h : IsLiftedArc p cusp γ u a b) (h' : IsLiftedArc p cusp γ' u' a' b')
    (hdisj : ∀ s t, γ (toUnitInterval s) ≠ γ' (toUnitInterval t)) (g : G) :
    ¬ Crosses s(a, b) s(g • a', g • b') :=
  T.not_crosses_of_isLiftedArc h (T.isLiftedArc_smul h' g) fun s t e => hdisj s t <| by
    rw [← h.proj_eq, e, T.isQuotientCoveringMap.map_smul, h'.proj_eq]

omit [T2Space K] [CompactSpace K] in
/-- **The pair of cusps of an injective arc is simple**: it crosses none of its translates. -/
theorem not_crosses_smul_of_injective (T : IdealTriangulation G p cusp ι)
    (h : IsLiftedArc p cusp γ u a b)
    (hinj : ∀ s t, γ (toUnitInterval s) = γ (toUnitInterval t) → s = t) (g : G) :
    ¬ Crosses s(a, b) s(g • a, g • b) := by
  by_cases hg : g = 1
  · simpa [hg] using not_crosses_self s(a, b)
  refine T.not_crosses_of_isLiftedArc h (T.isLiftedArc_smul h g) fun s t e => hg ?_
  obtain rfl := hinj s t (by
    rw [← h.proj_eq, e, T.isQuotientCoveringMap.map_smul, h.proj_eq])
  obtain ⟨U, hU, hU'⟩ := T.isQuotientCoveringMap.disjoint (u s)
  exact hU' g ⟨u s, ⟨u s, mem_of_mem_nhds hU, e.symm⟩, mem_of_mem_nhds hU⟩

end IdealTriangulation

end FareySet
