/-
Tests for the double cover cut along circles and reglued with its two sheets exchanged.
-/
import Canon.InstantonFloer.RegluedDoubleCover
import Canon.Skein.Teichmuller.Bonahon.Triangulation.Sanity
import Canon.Topology.Covering.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.LocalAtTarget

/-!
# Tests for `SingularInstanton.IsRegluedDoubleCover`

A reglued double cover is onto; the set along which the space is cut has no interior point; and
over every point off the cut there is exactly one point of each of the two labels, so the labels
are the two sheets of the cover over the complement of the cut: the projection and the label
identify the part of the cover off the cut with two copies of the complement of the cut.

Along a closed two-sided cut the reglued double cover is unique: two of them are homeomorphic
by exactly one homeomorphism that commutes with the projections and keeps the labels
(`existsUnique_homeomorph_of_isTwoSided`).  So the relation determines the cover that the source
constructs, for the unit circle in the plane and for a meridian of the torus in particular.

The torus cut along a meridian is an example: the cover is the curve `w ^ 2 = z` over the torus
of the points `(z, u)`, another torus, which winds twice around the first factor.  Two disjoint
copies of the torus are not this cover, whatever the labels.  The plane cut along the unit
circle is another example: there the circle bounds a disc, and the cover is made of two copies
of the plane whose labels are exchanged outside the circle.

The identity map is not a reglued double cover, and neither are two disjoint copies of a space,
each labelled by its number, when the cut is not empty: there the sheets are not exchanged.

Two tests link the notion with other notions of the library: a branched double cover without
branch points (`CutBranchedCover`) is a reglued double cover, and a reglued double cover is a
double cover (`IsDoubleCover`).  Over a Hausdorff space the sheet labelled `1` is a continuous
section over the complement of the cut that has no limit at any point of the cut.
-/

namespace SingularInstanton

namespace RegluedDoubleCoverSanity

open Set Topology Filter BonahonTriangulationRouteModels

universe u

section Properties

variable {S : Type u} [TopologicalSpace S] {C : Set S} {D : Type*} [TopologicalSpace D]
  {p : C(D, S)} {sheet : p ⁻¹' Cᶜ → ℤˣ}

/-- Property. A reglued double cover is onto. -/
theorem surjective_of_isRegluedDoubleCover (h : IsRegluedDoubleCover C p sheet) :
    Function.Surjective p := fun s => by
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := p ⁻¹' {s}) (by rw [h.2.1 s]; norm_num)
  exact ⟨y, hy⟩

/-- Property. The set along which the surface is cut has no interior point: the sheets are
labelled over a dense open set. -/
theorem interior_eq_empty_of_isRegluedDoubleCover (h : IsRegluedDoubleCover C p sheet) :
    interior C = ∅ := by
  by_contra hne
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨y, rfl⟩ := surjective_of_isRegluedDoubleCover h c
  obtain ⟨z, hz, z', -, rfl⟩ := mem_closure_iff.1 (h.2.2.2.2 y (interior_subset hc) 1) _
    (isOpen_interior.preimage p.continuous) hc
  exact z'.2 (interior_subset hz)

/-- Property. Over the complement of the cut the labels give the trivialisation of the cover:
every point off the cut has one point of each label over it. -/
theorem existsUnique_sheet_eq_of_isRegluedDoubleCover (h : IsRegluedDoubleCover C p sheet)
    {s : S} (hs : s ∉ C) (i : ℤˣ) : ∃! y : p ⁻¹' Cᶜ, p y.1 = s ∧ sheet y = i := by
  obtain ⟨a, b, hab, hfib⟩ := Set.ncard_eq_two.1 (h.2.1 s)
  have ha : p a = s := show a ∈ p ⁻¹' {s} by rw [hfib]; simp
  have hb : p b = s := show b ∈ p ⁻¹' {s} by rw [hfib]; simp
  have hma : a ∈ p ⁻¹' Cᶜ := by rw [mem_preimage, ha]; exact hs
  have hmb : b ∈ p ⁻¹' Cᶜ := by rw [mem_preimage, hb]; exact hs
  have hne : sheet ⟨a, hma⟩ ≠ sheet ⟨b, hmb⟩ := fun e =>
    hab (congrArg Subtype.val (h.2.2.2.1 ⟨a, hma⟩ ⟨b, hmb⟩ (ha.trans hb.symm) e))
  have huniq : ∀ y y' : p ⁻¹' Cᶜ, (p y.1 = s ∧ sheet y = i) → (p y'.1 = s ∧ sheet y' = i) →
      y = y' := fun y y' hy hy' =>
    h.2.2.2.1 y y' (hy.1.trans hy'.1.symm) (hy.2.trans hy'.2.symm)
  rcases Int.units_eq_one_or (sheet ⟨a, hma⟩) with ea | ea <;>
    rcases Int.units_eq_one_or (sheet ⟨b, hmb⟩) with eb | eb <;>
    rcases Int.units_eq_one_or i with ei | ei
  all_goals first
    | exact absurd (ea.trans eb.symm) hne
    | exact ⟨⟨a, hma⟩, ⟨ha, ea.trans ei.symm⟩, fun y hy => huniq _ _ hy ⟨ha, ea.trans ei.symm⟩⟩
    | exact ⟨⟨b, hmb⟩, ⟨hb, eb.trans ei.symm⟩, fun y hy => huniq _ _ hy ⟨hb, eb.trans ei.symm⟩⟩

/-- Property. Over the complement of the cut the cover is two labelled copies of that
complement: the projection together with the label is a homeomorphism from the part of the
cover off the cut onto the product of the complement of the cut with the two labels. -/
theorem exists_homeomorph_of_isRegluedDoubleCover (h : IsRegluedDoubleCover C p sheet) :
    ∃ e : p ⁻¹' Cᶜ ≃ₜ (Cᶜ : Set S) × ℤˣ, ∀ y, e y = (⟨p y.1, y.2⟩, sheet y) := by
  have hinj : Function.Injective fun y : p ⁻¹' Cᶜ => ((⟨p y.1, y.2⟩ : (Cᶜ : Set S)), sheet y) :=
    fun y y' e => h.2.2.2.1 y y' (congrArg (fun z => (z.1 : S)) e) (congrArg Prod.snd e)
  have hsurj : Function.Surjective
      fun y : p ⁻¹' Cᶜ => ((⟨p y.1, y.2⟩ : (Cᶜ : Set S)), sheet y) := by
    rintro ⟨⟨s, hs⟩, i⟩
    obtain ⟨y, ⟨hy, hi⟩, -⟩ := existsUnique_sheet_eq_of_isRegluedDoubleCover h hs i
    exact ⟨y, Prod.ext (Subtype.ext hy) hi⟩
  have hcont : Continuous fun y : p ⁻¹' Cᶜ => ((⟨p y.1, y.2⟩ : (Cᶜ : Set S)), sheet y) :=
    ((p.continuous.comp continuous_subtype_val).subtype_mk _).prodMk h.2.2.1.continuous
  have hq : IsOpenMap (Cᶜ.restrictPreimage p) := h.1.isLocalHomeomorph.isOpenMap.restrictPreimage _
  have hopen : IsOpenMap fun y : p ⁻¹' Cᶜ => ((⟨p y.1, y.2⟩ : (Cᶜ : Set S)), sheet y) := by
    intro U hU
    have himg : (fun y : p ⁻¹' Cᶜ => ((⟨p y.1, y.2⟩ : (Cᶜ : Set S)), sheet y)) '' U =
        ⋃ i : ℤˣ, (Cᶜ.restrictPreimage p '' (U ∩ sheet ⁻¹' {i})) ×ˢ ({i} : Set ℤˣ) := by
      ext ⟨s, j⟩
      simp only [mem_image, Prod.mk.injEq, mem_iUnion, mem_prod, mem_inter_iff, mem_preimage,
        mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl, rfl⟩
        exact ⟨_, ⟨y, ⟨hy, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨i, ⟨y, ⟨hy, hi⟩, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl, hi⟩
    rw [himg]
    exact isOpen_iUnion fun i =>
      (hq _ (hU.inter (h.2.2.1.isOpen_fiber i))).prod (isOpen_discrete _)
  exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun y => rfl⟩

/-- Non-example. The identity map of a non-empty space is not a reglued double cover, whatever
the cut and the labels: one point only lies over every point. -/
theorem not_isRegluedDoubleCover_id [Nonempty S] (sheet : ContinuousMap.id S ⁻¹' Cᶜ → ℤˣ) :
    ¬ IsRegluedDoubleCover C (ContinuousMap.id S) sheet := by
  intro h
  obtain ⟨s⟩ := ‹Nonempty S›
  have h2 := h.2.1 s
  rw [ContinuousMap.coe_id, Set.preimage_id, Set.ncard_singleton] at h2
  exact absurd h2 (by norm_num)

/-- Non-example. Two disjoint copies of a space, each labelled by its number, are not the
double cover reglued along a non-empty cut: the sheets are not exchanged across the cut. -/
theorem not_isRegluedDoubleCover_fst (hC : C.Nonempty) :
    ¬ IsRegluedDoubleCover C (ContinuousMap.fst : C(S × ℤˣ, S)) (fun y => y.1.2) := by
  intro h
  obtain ⟨c, hc⟩ := hC
  obtain ⟨z, hz, z', hz', rfl⟩ := mem_closure_iff.1 (h.2.2.2.2 (c, 1) hc (-1))
    {y : S × ℤˣ | y.2 = 1} (isOpen_discrete ({1} : Set ℤˣ) |>.preimage continuous_snd) rfl
  have e1 : z'.1.2 = 1 := hz
  have e2 : z'.1.2 = -1 := hz'
  rw [e1] at e2
  exact absurd e2 (by decide)

end Properties

section Link

variable {S : Type} [TopologicalSpace S]

/-- The label `1` for the sheet `0` and the label `-1` for the sheet `1`. -/
def label (i : ZMod 2) : ℤˣ := if i = 0 then 1 else -1

/-- The two labels are different. -/
theorem label_injective : Function.Injective label := by decide

/-- Link. A branched double cover without branch points, in the sense of the structure
`CutBranchedCover`, which carries the covering involution as data, is a reglued double
cover: the sheets `0` and `1` off the cut get the labels `1` and `-1`. -/
theorem isRegluedDoubleCover_proj {C : Set S} (c : CutBranchedCover C ∅) :
    IsRegluedDoubleCover C c.proj fun y => label (c.sheet y) := by
  refine ⟨?_, fun s => ?_, c.isLocallyConstant.comp label, fun y y' h hsh => ?_,
    fun y hy i => ?_⟩
  · have h := c.isCoveringMapOn
    rw [Set.compl_empty] at h
    exact isCoveringMap_iff_isCoveringMapOn_univ.2 h
  · obtain ⟨y, rfl⟩ := c.surjective s
    have hne : y ≠ c.inv y := fun h => (c.inv_eq_iff y).1 h.symm
    have hfib : c.proj ⁻¹' {c.proj y} = {y, c.inv y} := by
      ext y'
      simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
      constructor
      · intro h
        exact c.fiber y y' h.symm
      · rintro (rfl | rfl)
        · rfl
        · exact c.proj_inv y
    rw [hfib, Set.ncard_pair hne]
  · rcases c.fiber y.1 y'.1 h with h' | h'
    · exact Subtype.ext h'.symm
    · exfalso
      have h1 := c.sheet_inv y
      have e : y' = ⟨c.inv y.1, by
          show c.proj (c.inv y.1) ∈ Cᶜ
          rw [c.proj_inv]; exact y.2⟩ := Subtype.ext h'
      rw [← e, ← label_injective hsh] at h1
      exact absurd h1 (by generalize c.sheet y = a; revert a; decide)
  · obtain ⟨j, rfl⟩ : ∃ j, label j = i := by
      rcases Int.units_eq_one_or i with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    refine closure_mono ?_ (c.mem_closure y hy j)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, congrArg label hz, rfl⟩

end Link

section Section

variable {S D : Type} [TopologicalSpace S] [TopologicalSpace D] {C : Set S} {p : C(D, S)}
  {sheet : p ⁻¹' Cᶜ → ℤˣ}

/-- Link. A reglued double cover is a double cover in the sense of `IsDoubleCover`. -/
theorem isDoubleCover_of_isRegluedDoubleCover (h : IsRegluedDoubleCover C p sheet) :
    IsDoubleCover p :=
  ⟨h.1, fun b => by rw [Nat.card_coe_set_eq, h.2.1 b]⟩

/-- The sheet labelled `1` of a reglued double cover, as a section over the complement of the
cut. -/
noncomputable def plusSection (h : IsRegluedDoubleCover C p sheet) (x : ↥Cᶜ) : D :=
  ((existsUnique_sheet_eq_of_isRegluedDoubleCover h x.2 1).choose : p ⁻¹' Cᶜ)

/-- Property. The sheet labelled `1` of a reglued double cover of a Hausdorff space is a
continuous section over the complement of the cut, and it has no limit at any point of the
cut: across the cut it continues as the sheet labelled `-1`. -/
theorem plusSection_not_tendsto [T2Space S] (h : IsRegluedDoubleCover C p sheet) :
    Continuous (plusSection h) ∧ (∀ x, p (plusSection h x) = x) ∧
      ∀ c ∈ C, ∀ e, ¬ Tendsto (plusSection h) (comap Subtype.val (𝓝 c)) (𝓝 e) := by
  have hspec : ∀ x : ↥Cᶜ, ∃ hm : plusSection h x ∈ p ⁻¹' Cᶜ, p (plusSection h x) = x ∧
      sheet ⟨plusSection h x, hm⟩ = 1 := fun x =>
    ⟨(existsUnique_sheet_eq_of_isRegluedDoubleCover h x.2 1).choose.2,
      (existsUnique_sheet_eq_of_isRegluedDoubleCover h x.2 1).choose_spec.1⟩
  have huniq : ∀ (x : ↥Cᶜ) (z : p ⁻¹' Cᶜ), p z.1 = x → sheet z = 1 → z.1 = plusSection h x :=
    fun x z hz1 hz2 => by
      obtain ⟨hm, h1, h2⟩ := hspec x
      exact congrArg Subtype.val (h.2.2.2.1 z ⟨_, hm⟩ (hz1.trans h1.symm) (hz2.trans h2.symm))
  have hloc : ∀ y : p ⁻¹' Cᶜ, ∃ V : Set D, IsOpen V ∧ y.1 ∈ V ∧
      ∀ z : p ⁻¹' Cᶜ, z.1 ∈ V → sheet z = sheet y := fun y => by
    obtain ⟨U, hU, hyU, hconst⟩ := (IsLocallyConstant.iff_exists_open _).1 h.2.2.1 y
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    exact ⟨V, hV, hyU, fun z hz => hconst z hz⟩
  refine ⟨?_, fun x => (hspec x).2.1, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x W hW
    obtain ⟨hm, h1, h2⟩ := hspec x
    obtain ⟨V, hV, hyV, hVc⟩ := hloc ⟨_, hm⟩
    have hmap := h.1.isLocalHomeomorph.map_nhds_eq (plusSection h x)
    have himg : p '' (W ∩ V) ∈ 𝓝 (x : S) := by
      rw [← h1, ← hmap]
      exact Filter.image_mem_map (Filter.inter_mem hW (hV.mem_nhds hyV))
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds himg) ?_
    rintro x' ⟨z, ⟨hzW, hzV⟩, hzx⟩
    have hzm : z ∈ p ⁻¹' Cᶜ := by rw [mem_preimage, hzx]; exact x'.2
    have := huniq x' ⟨z, hzm⟩ hzx ((hVc ⟨z, hzm⟩ hzV).trans h2)
    show plusSection h x' ∈ W
    rw [← this]
    exact hzW
  · intro c hc e ht
    have hne : (Filter.comap (Subtype.val : ↥Cᶜ → S) (𝓝 c)).NeBot := by
      rw [← mem_closure_iff_comap_neBot, closure_compl,
        interior_eq_empty_of_isRegluedDoubleCover h, compl_empty]
      exact mem_univ c
    have hpe : p e = c := by
      have h1 : Tendsto (fun x : ↥Cᶜ => p (plusSection h x)) (Filter.comap Subtype.val (𝓝 c))
          (𝓝 (p e)) := (p.continuous.tendsto e).comp ht
      have h2 : Tendsto (fun x : ↥Cᶜ => p (plusSection h x)) (Filter.comap Subtype.val (𝓝 c))
          (𝓝 c) := by
        simp only [fun x => (hspec x).2.1]
        exact Filter.tendsto_comap
      exact tendsto_nhds_unique h1 h2
    obtain ⟨N, hN, heN, hinj⟩ : ∃ N : Set D, IsOpen N ∧ e ∈ N ∧ Set.InjOn p N := by
      obtain ⟨f, hef, hf⟩ := h.1.isLocalHomeomorph e
      exact ⟨f.source, f.open_source, hef, hf ▸ f.injOn⟩
    obtain ⟨U, hU, hUN⟩ := Filter.mem_comap.1 (ht (hN.mem_nhds heN))
    obtain ⟨U', hU'U, hU', hcU'⟩ := mem_nhds_iff.1 hU
    obtain ⟨z, ⟨hzN, hzU⟩, z', hz', rfl⟩ := mem_closure_iff.1 (h.2.2.2.2 e (hpe ▸ hc) (-1))
      (N ∩ p ⁻¹' U') (hN.inter (hU'.preimage p.continuous))
      ⟨heN, by rw [mem_preimage, hpe]; exact hcU'⟩
    have hs : plusSection h ⟨p z'.1, z'.2⟩ ∈ N := hUN (hU'U hzU)
    obtain ⟨hm, h1, h2⟩ := hspec ⟨p z'.1, z'.2⟩
    have heq : plusSection h ⟨p z'.1, z'.2⟩ = z'.1 := hinj hs hzN h1
    have : sheet z' = 1 := by
      rw [← h2]
      exact congrArg sheet (Subtype.ext heq.symm)
    have hz'' : sheet z' = -1 := hz'
    rw [this] at hz''
    exact absurd hz'' (by decide)

end Section

section Uniqueness

variable {S : Type u} [TopologicalSpace S] {C : Set S} {D : Type*} [TopologicalSpace D]
  {p : C(D, S)} {sheet : p ⁻¹' Cᶜ → ℤˣ} {D' : Type*} [TopologicalSpace D'] {p' : C(D', S)}
  {sheet' : p' ⁻¹' Cᶜ → ℤˣ}

/-- A map `φ` between two covers of `S` whose sheets are labelled off `C` is a *map of labelled
covers* on the set `V`: there it commutes with the projections and keeps the labels. -/
def IsLabelledMapOn (p : C(D, S)) (sheet : p ⁻¹' Cᶜ → ℤˣ) (p' : C(D', S))
    (sheet' : p' ⁻¹' Cᶜ → ℤˣ) (φ : D → D') (V : Set D) : Prop :=
  (∀ y ∈ V, p' (φ y) = p y) ∧
    ∀ (y : p ⁻¹' Cᶜ) (z : p' ⁻¹' Cᶜ), y.1 ∈ V → z.1 = φ y.1 → sheet' z = sheet y

/-- Two maps of labelled covers that are continuous on an open set agree on it: off the cut the
label tells which of the two points over a point is the image, and the points off the cut are
dense. -/
theorem eqOn_of_isLabelledMapOn (h : IsRegluedDoubleCover C p sheet)
    (h' : IsRegluedDoubleCover C p' sheet') {V : Set D} (hV : IsOpen V) {g₁ g₂ : D → D'}
    (hc₁ : ContinuousOn g₁ V) (hc₂ : ContinuousOn g₂ V)
    (hg₁ : IsLabelledMapOn p sheet p' sheet' g₁ V)
    (hg₂ : IsLabelledMapOn p sheet p' sheet' g₂ V) : EqOn g₁ g₂ V := by
  have hoff : ∀ z ∈ V, p z ∉ C → g₁ z = g₂ z := fun z hz hzC => by
    have m₁ : g₁ z ∈ p' ⁻¹' Cᶜ := by rw [mem_preimage, hg₁.1 z hz]; exact hzC
    have m₂ : g₂ z ∈ p' ⁻¹' Cᶜ := by rw [mem_preimage, hg₂.1 z hz]; exact hzC
    exact congrArg Subtype.val (h'.2.2.2.1 ⟨g₁ z, m₁⟩ ⟨g₂ z, m₂⟩
      ((hg₁.1 z hz).trans (hg₂.1 z hz).symm)
      ((hg₁.2 ⟨z, hzC⟩ ⟨g₁ z, m₁⟩ hz rfl).trans (hg₂.2 ⟨z, hzC⟩ ⟨g₂ z, m₂⟩ hz rfl).symm))
  intro z hz
  by_cases hzC : p z ∈ C
  · by_contra hne
    obtain ⟨O₁, O₂, hO₁, hO₂, h1, h2, hdisj⟩ := h'.1.isSeparatedMap (g₁ z) (g₂ z)
      ((hg₁.1 z hz).trans (hg₂.1 z hz).symm) hne
    have hN : V ∩ g₁ ⁻¹' O₁ ∩ g₂ ⁻¹' O₂ ∈ 𝓝 z :=
      Filter.inter_mem (Filter.inter_mem (hV.mem_nhds hz)
        ((hc₁.continuousAt (hV.mem_nhds hz)).preimage_mem_nhds (hO₁.mem_nhds h1)))
        ((hc₂.continuousAt (hV.mem_nhds hz)).preimage_mem_nhds (hO₂.mem_nhds h2))
    obtain ⟨w, hw, w', -, rfl⟩ := mem_closure_iff_nhds.1 (h.2.2.2.2 z hzC 1) _ hN
    have e := hoff w'.1 hw.1.1 w'.2
    exact Set.disjoint_left.1 hdisj hw.1.2 (e ▸ hw.2)
  · exact hoff z hz hzC

/-- The label is constant on every connected set of points of the cover off the cut. -/
theorem sheet_eq_of_isPreconnected (h : IsRegluedDoubleCover C p sheet) {T : Set D}
    (hT : IsPreconnected T) (hTC : T ⊆ p ⁻¹' Cᶜ) {a b : p ⁻¹' Cᶜ} (ha : a.1 ∈ T)
    (hb : b.1 ∈ T) : sheet a = sheet b := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' T : Set (p ⁻¹' Cᶜ)) = T := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 hTC
  have hT' : IsPreconnected (Subtype.val ⁻¹' T : Set (p ⁻¹' Cᶜ)) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1 (himg.symm ▸ hT)
  exact h.2.2.1.apply_eq_of_isPreconnected hT' ha hb

/-- Two labels that are constant on each of two pieces, and take both values on the union of
the pieces, differ by a constant sign there. -/
theorem exists_eq_mul_of_const {X : Type*} {A B : Set X} {α β : X → ℤˣ}
    (hαA : ∀ u ∈ A, ∀ v ∈ A, α u = α v) (hαB : ∀ u ∈ B, ∀ v ∈ B, α u = α v)
    (hβA : ∀ u ∈ A, ∀ v ∈ A, β u = β v) (hβB : ∀ u ∈ B, ∀ v ∈ B, β u = β v)
    (hα : ∀ i, ∃ u ∈ A ∪ B, α u = i) (hβ : ∀ i, ∃ u ∈ A ∪ B, β u = i) :
    ∃ ε : ℤˣ, ∀ u ∈ A ∪ B, β u = ε * α u := by
  have key : ∀ {A B : Set X}, (∀ u ∈ A, ∀ v ∈ A, α u = α v) → (∀ u ∈ B, ∀ v ∈ B, α u = α v) →
      (∀ u ∈ A, ∀ v ∈ A, β u = β v) → (∀ u ∈ B, ∀ v ∈ B, β u = β v) →
      (∀ i, ∃ u ∈ A ∪ B, β u = i) → ∀ u₁ ∈ A, α u₁ = 1 → ∀ u₂ ∈ A ∪ B, α u₂ = -1 →
      ∃ ε : ℤˣ, ∀ u ∈ A ∪ B, β u = ε * α u := by
    intro A B hαA hαB hβA hβB hβ u₁ hu₁ e₁ u₂ hu₂ e₂
    have hu₂B : u₂ ∈ B := hu₂.resolve_left fun hA => by
      have := hαA u₁ hu₁ u₂ hA
      rw [e₁, e₂] at this
      exact absurd this (by decide)
    have hne : β u₂ ≠ β u₁ := fun heq => by
      obtain ⟨v, hv, ev⟩ := hβ (-β u₁)
      have hv' : β v = β u₁ := by
        rcases hv with hA | hB
        · exact hβA v hA u₁ hu₁
        · exact (hβB v hB u₂ hu₂B).trans heq
      rw [hv'] at ev
      rcases Int.units_eq_one_or (β u₁) with h1 | h1 <;> rw [h1] at ev <;>
        exact absurd ev (by decide)
    refine ⟨β u₁, fun u hu => ?_⟩
    rcases hu with hA | hB
    · rw [hαA u hA u₁ hu₁, e₁, mul_one]
      exact hβA u hA u₁ hu₁
    · rw [hαB u hB u₂ hu₂B, e₂, hβB u hB u₂ hu₂B]
      rcases Int.units_eq_one_or (β u₁) with h1 | h1 <;>
        rcases Int.units_eq_one_or (β u₂) with h2 | h2 <;> rw [h1, h2] at hne ⊢ <;>
        first | rfl | exact absurd rfl hne
  obtain ⟨u₁, hu₁, e₁⟩ := hα 1
  obtain ⟨u₂, hu₂, e₂⟩ := hα (-1)
  rcases hu₁ with hA | hB
  · exact key hαA hαB hβA hβB hβ u₁ hA e₁ u₂ hu₂ e₂
  · rw [union_comm] at hu₂ hβ ⊢
    exact key hαB hαA hβB hβA hβ u₁ hB e₁ u₂ hu₂ e₂

/-- The set `C` is *two-sided* in `S`: every point of `C` has arbitrarily small open
neighbourhoods which `C` cuts into at most two connected pieces.  A circle in a surface is
two-sided, with the two pieces on its two sides. -/
def IsTwoSided (C : Set S) : Prop :=
  ∀ c ∈ C, ∀ N ∈ 𝓝 c, ∃ U ⊆ N, IsOpen U ∧ c ∈ U ∧
    ∃ A B : Set S, IsPreconnected A ∧ IsPreconnected B ∧ U \ C = A ∪ B

/-- Near a point over a two-sided cut there is a map of labelled covers: the labels change
across the cut on the local sheets of both covers, so the identification of two local sheets
that keeps the labels on one side of the cut keeps them on the other side. -/
theorem exists_isLabelledMapOn_of_mem (hC : IsTwoSided C) (h : IsRegluedDoubleCover C p sheet)
    (h' : IsRegluedDoubleCover C p' sheet') {y : D} (hy : p y ∈ C) :
    ∃ (V : Set D) (g : D → D'), IsOpen V ∧ y ∈ V ∧ ContinuousOn g V ∧
      IsLabelledMapOn p sheet p' sheet' g V := by
  classical
  obtain ⟨e, hye, hpe⟩ := h.1.isLocalHomeomorph y
  obtain ⟨a', b', hab, hfib⟩ := Set.ncard_eq_two.1 (h'.2.1 (p y))
  have ha : p' a' = p y := show a' ∈ p' ⁻¹' {p y} by rw [hfib]; simp
  have hb : p' b' = p y := show b' ∈ p' ⁻¹' {p y} by rw [hfib]; simp
  obtain ⟨O₁, O₂, hO₁, hO₂, haO, hbO, hdisj⟩ :=
    h'.1.isSeparatedMap a' b' (ha.trans hb.symm) hab
  obtain ⟨e₁, hae, hpe₁⟩ := h'.1.isLocalHomeomorph a'
  obtain ⟨e₂, hbe, hpe₂⟩ := h'.1.isLocalHomeomorph b'
  set f₁ := e₁.restrOpen O₁ hO₁ with hf₁
  set f₂ := e₂.restrOpen O₂ hO₂ with hf₂
  have hf₁s : f₁.source = e₁.source ∩ O₁ := e₁.restrOpen_source O₁ hO₁
  have hf₂s : f₂.source = e₂.source ∩ O₂ := e₂.restrOpen_source O₂ hO₂
  have hpf₁ : ∀ z, p' z = f₁ z := fun z => congrFun hpe₁ z
  have hpf₂ : ∀ z, p' z = f₂ z := fun z => congrFun hpe₂ z
  have hpe' : ∀ z, p z = e z := fun z => congrFun hpe z
  have haf : a' ∈ f₁.source := hf₁s ▸ ⟨hae, haO⟩
  have hbf : b' ∈ f₂.source := hf₂s ▸ ⟨hbe, hbO⟩
  have hN : e.target ∩ (f₁.target ∩ f₂.target) ∈ 𝓝 (p y) := by
    refine Filter.inter_mem (e.open_target.mem_nhds ?_)
      (Filter.inter_mem (f₁.open_target.mem_nhds ?_) (f₂.open_target.mem_nhds ?_))
    · rw [hpe']; exact e.map_source hye
    · rw [← ha, hpf₁]; exact f₁.map_source haf
    · rw [← hb, hpf₂]; exact f₂.map_source hbf
  obtain ⟨U, hUN, hU, hcU, A, B, hA, hB, hAB⟩ := hC (p y) hy _ hN
  have hs : ∀ u ∈ U, p (e.symm u) = u := fun u hu => by
    rw [hpe']; exact e.right_inv (hUN hu).1
  have hs₁ : ∀ u ∈ U, f₁.symm u ∈ O₁ ∧ p' (f₁.symm u) = u := fun u hu =>
    ⟨(hf₁s ▸ f₁.map_target (hUN hu).2.1 : f₁.symm u ∈ e₁.source ∩ O₁).2, by
      rw [hpf₁]; exact f₁.right_inv (hUN hu).2.1⟩
  have hs₂ : ∀ u ∈ U, f₂.symm u ∈ O₂ ∧ p' (f₂.symm u) = u := fun u hu =>
    ⟨(hf₂s ▸ f₂.map_target (hUN hu).2.2 : f₂.symm u ∈ e₂.source ∩ O₂).2, by
      rw [hpf₂]; exact f₂.right_inv (hUN hu).2.2⟩
  set sh : D → ℤˣ := fun z => if hz : p z ∈ Cᶜ then sheet ⟨z, hz⟩ else 1 with hsh
  set sh' : D' → ℤˣ := fun z => if hz : p' z ∈ Cᶜ then sheet' ⟨z, hz⟩ else 1 with hsh'
  have hsh_eq : ∀ z : p ⁻¹' Cᶜ, sh z.1 = sheet z := fun z => dif_pos z.2
  have hsh'_eq : ∀ z : p' ⁻¹' Cᶜ, sh' z.1 = sheet' z := fun z => dif_pos z.2
  have hconst : ∀ {T : Set S}, IsPreconnected T → T ⊆ U \ C → ∀ u ∈ T, ∀ v ∈ T,
      sh (e.symm u) = sh (e.symm v) := by
    intro T hT hTU u hu v hv
    have hcont : ContinuousOn e.symm T :=
      e.continuousOn_symm.mono fun w hw => (hUN (hTU hw).1).1
    have himg : e.symm '' T ⊆ p ⁻¹' Cᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_preimage, hs w (hTU hw).1]; exact (hTU hw).2
    have := sheet_eq_of_isPreconnected h (hT.image _ hcont) himg
      (a := ⟨e.symm u, himg ⟨u, hu, rfl⟩⟩) (b := ⟨e.symm v, himg ⟨v, hv, rfl⟩⟩)
      ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [← hsh_eq, ← hsh_eq] at this
    exact this
  have hconst' : ∀ {T : Set S}, IsPreconnected T → T ⊆ U \ C → ∀ u ∈ T, ∀ v ∈ T,
      sh' (f₁.symm u) = sh' (f₁.symm v) := by
    intro T hT hTU u hu v hv
    have hcont : ContinuousOn f₁.symm T :=
      f₁.continuousOn_symm.mono fun w hw => (hUN (hTU hw).1).2.1
    have himg : f₁.symm '' T ⊆ p' ⁻¹' Cᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_preimage, (hs₁ w (hTU hw).1).2]; exact (hTU hw).2
    have := sheet_eq_of_isPreconnected h' (hT.image _ hcont) himg
      (a := ⟨f₁.symm u, himg ⟨u, hu, rfl⟩⟩) (b := ⟨f₁.symm v, himg ⟨v, hv, rfl⟩⟩)
      ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [← hsh'_eq, ← hsh'_eq] at this
    exact this
  have hAU : A ⊆ U \ C := hAB ▸ subset_union_left
  have hBU : B ⊆ U \ C := hAB ▸ subset_union_right
  have hboth : ∀ i, ∃ u ∈ A ∪ B, sh (e.symm u) = i := by
    intro i
    have hV : e.source ∩ p ⁻¹' U ∈ 𝓝 y :=
      Filter.inter_mem (e.open_source.mem_nhds hye) ((hU.preimage p.continuous).mem_nhds hcU)
    obtain ⟨z, hz, z', hz', rfl⟩ := mem_closure_iff_nhds.1 (h.2.2.2.2 y hy i) _ hV
    refine ⟨p z'.1, hAB ▸ ⟨hz.2, z'.2⟩, ?_⟩
    rw [hpe', e.left_inv hz.1, hsh_eq]
    exact hz'
  have hboth' : ∀ i, ∃ u ∈ A ∪ B, sh' (f₁.symm u) = i := by
    intro i
    have hV : f₁.source ∩ p' ⁻¹' U ∈ 𝓝 a' :=
      Filter.inter_mem (f₁.open_source.mem_nhds haf)
        ((hU.preimage p'.continuous).mem_nhds (by rw [mem_preimage, ha]; exact hcU))
    obtain ⟨z, hz, z', hz', rfl⟩ :=
      mem_closure_iff_nhds.1 (h'.2.2.2.2 a' (by rw [ha]; exact hy) i) _ hV
    refine ⟨p' z'.1, hAB ▸ ⟨hz.2, z'.2⟩, ?_⟩
    rw [hpf₁, f₁.left_inv hz.1, hsh'_eq]
    exact hz'
  obtain ⟨ε, hε⟩ := exists_eq_mul_of_const (hconst hA hAU) (hconst hB hBU) (hconst' hA hAU)
    (hconst' hB hBU) hboth hboth'
  have hneg : ∀ u ∈ U \ C, sh' (f₂.symm u) = -sh' (f₁.symm u) := by
    intro u hu
    have m₁ : f₁.symm u ∈ p' ⁻¹' Cᶜ := by rw [mem_preimage, (hs₁ u hu.1).2]; exact hu.2
    have m₂ : f₂.symm u ∈ p' ⁻¹' Cᶜ := by rw [mem_preimage, (hs₂ u hu.1).2]; exact hu.2
    have hne : sheet' ⟨f₂.symm u, m₂⟩ ≠ sheet' ⟨f₁.symm u, m₁⟩ := fun heq => by
      have e12 : f₂.symm u = f₁.symm u := congrArg Subtype.val
        (h'.2.2.2.1 ⟨f₂.symm u, m₂⟩ ⟨f₁.symm u, m₁⟩
          ((hs₂ u hu.1).2.trans (hs₁ u hu.1).2.symm) heq)
      exact Set.disjoint_left.1 hdisj (hs₁ u hu.1).1 (e12 ▸ (hs₂ u hu.1).1)
    rw [hsh'_eq ⟨f₂.symm u, m₂⟩, hsh'_eq ⟨f₁.symm u, m₁⟩]
    rcases Int.units_eq_one_or (sheet' ⟨f₂.symm u, m₂⟩) with h1 | h1 <;>
      rcases Int.units_eq_one_or (sheet' ⟨f₁.symm u, m₁⟩) with h2 | h2 <;>
      rw [h1, h2] at hne ⊢ <;> first | rfl | exact absurd rfl hne
  obtain ⟨s', hs'c, hs'p, hs'l⟩ : ∃ s' : S → D', ContinuousOn s' U ∧ (∀ u ∈ U, p' (s' u) = u) ∧
      ∀ u ∈ U \ C, sh' (s' u) = sh (e.symm u) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨f₁.symm, f₁.continuousOn_symm.mono fun u hu => (hUN hu).2.1,
        fun u hu => (hs₁ u hu).2, fun u hu => by rw [hε u (hAB ▸ hu), one_mul]⟩
    · exact ⟨f₂.symm, f₂.continuousOn_symm.mono fun u hu => (hUN hu).2.2,
        fun u hu => (hs₂ u hu).2, fun u hu => by
          rw [hneg u hu, hε u (hAB ▸ hu), neg_mul, one_mul, neg_neg]⟩
  refine ⟨e.source ∩ p ⁻¹' U, fun z => s' (p z), e.open_source.inter (hU.preimage p.continuous),
    ⟨hye, hcU⟩, hs'c.comp p.continuous.continuousOn fun z hz => hz.2,
    fun z hz => hs'p (p z) hz.2, fun z w hz hw => ?_⟩
  have hu : p z.1 ∈ U \ C := ⟨hz.2, z.2⟩
  rw [← hsh'_eq w, hw, hs'l (p z.1) hu, hpe', e.left_inv hz.1, hsh_eq]

/-- Near a point off a closed cut there is a map of labelled covers: the one that sends a point
to the point with the same label over the same point. -/
theorem exists_isLabelledMapOn_of_notMem (hC : IsClosed C) (h : IsRegluedDoubleCover C p sheet)
    (h' : IsRegluedDoubleCover C p' sheet') {y : D} (hy : p y ∉ C) :
    ∃ (V : Set D) (g : D → D'), IsOpen V ∧ y ∈ V ∧ ContinuousOn g V ∧
      IsLabelledMapOn p sheet p' sheet' g V := by
  classical
  obtain ⟨E, hE⟩ := exists_homeomorph_of_isRegluedDoubleCover h
  obtain ⟨E', hE'⟩ := exists_homeomorph_of_isRegluedDoubleCover h'
  obtain ⟨d₀, -⟩ := surjective_of_isRegluedDoubleCover h' (p y)
  have hkey : ∀ z : p ⁻¹' Cᶜ,
      p' (E'.symm (E z)).1 = p z.1 ∧ sheet' (E'.symm (E z)) = sheet z := by
    intro z
    have e := ((hE' (E'.symm (E z))).symm.trans (E'.apply_symm_apply (E z))).trans (hE z)
    exact ⟨congrArg (fun q : (Cᶜ : Set S) × ℤˣ => (q.1 : S)) e, congrArg Prod.snd e⟩
  refine ⟨p ⁻¹' Cᶜ, fun z => if hz : p z ∈ Cᶜ then (E'.symm (E ⟨z, hz⟩)).1 else d₀,
    hC.isOpen_compl.preimage p.continuous, hy, ?_, fun z hz => ?_, fun z w hz hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (p ⁻¹' Cᶜ).domRestrict (fun z => if hz : p z ∈ Cᶜ then (E'.symm (E ⟨z, hz⟩)).1
        else d₀) = fun z => (E'.symm (E z)).1 := by
      funext z
      rw [Set.domRestrict_apply, dif_pos (show p z.1 ∈ Cᶜ from z.2)]
    rw [e]
    exact continuous_subtype_val.comp (E'.symm.continuous.comp E.continuous)
  · beta_reduce
    rw [dif_pos (show p z ∈ Cᶜ from hz)]
    exact (hkey ⟨z, hz⟩).1
  · have e : w = E'.symm (E z) := Subtype.ext (by
      rw [hw]
      beta_reduce
      rw [dif_pos (show p z.1 ∈ Cᶜ from z.2)])
    rw [e]
    exact (hkey z).2

/-- Along a closed two-sided cut there is a continuous map of labelled covers from a reglued
double cover to another one. -/
theorem exists_continuousMap_isLabelledMapOn (hC : IsClosed C) (hC2 : IsTwoSided C)
    (h : IsRegluedDoubleCover C p sheet) (h' : IsRegluedDoubleCover C p' sheet') :
    ∃ φ : C(D, D'), IsLabelledMapOn p sheet p' sheet' φ univ := by
  have hloc : ∀ y : D, ∃ (V : Set D) (g : D → D'), IsOpen V ∧ y ∈ V ∧ ContinuousOn g V ∧
      IsLabelledMapOn p sheet p' sheet' g V := fun y => by
    by_cases hy : p y ∈ C
    · exact exists_isLabelledMapOn_of_mem hC2 h h' hy
    · exact exists_isLabelledMapOn_of_notMem hC h h' hy
  choose V g hVo hyV hgc hgl using hloc
  have hagree : ∀ y z, z ∈ V y → g z z = g y z := fun y z hz =>
    eqOn_of_isLabelledMapOn h h' ((hVo y).inter (hVo z)) ((hgc z).mono inter_subset_right)
      ((hgc y).mono inter_subset_left)
      ⟨fun x hx => (hgl z).1 x hx.2, fun x w hx hw => (hgl z).2 x w hx.2 hw⟩
      ⟨fun x hx => (hgl y).1 x hx.1, fun x w hx hw => (hgl y).2 x w hx.1 hw⟩ ⟨hz, hyV z⟩
  refine ⟨⟨fun y => g y y, continuous_iff_continuousAt.2 fun y => ?_⟩,
    fun z _ => (hgl z).1 z (hyV z), fun z w _ hw => (hgl z.1).2 z w (hyV z.1) hw⟩
  exact ((hgc y).continuousAt ((hVo y).mem_nhds (hyV y))).congr
    (Filter.eventually_of_mem ((hVo y).mem_nhds (hyV y)) fun z hz => (hagree y z hz).symm)

/-- Property (uniqueness). Along a closed two-sided cut the reglued double cover is unique: two
double covers of `S` cut along `C` and reglued with the sheets exchanged are homeomorphic by
exactly one homeomorphism that commutes with the projections and keeps the labels. -/
theorem existsUnique_homeomorph_of_isTwoSided (hC : IsClosed C) (hC2 : IsTwoSided C)
    (h : IsRegluedDoubleCover C p sheet) (h' : IsRegluedDoubleCover C p' sheet') :
    ∃! e : D ≃ₜ D', IsLabelledMapOn p sheet p' sheet' e univ := by
  obtain ⟨φ, hφ⟩ := exists_continuousMap_isLabelledMapOn hC hC2 h h'
  obtain ⟨ψ, hψ⟩ := exists_continuousMap_isLabelledMapOn hC hC2 h' h
  have hmem : ∀ z : p ⁻¹' Cᶜ, φ z.1 ∈ p' ⁻¹' Cᶜ := fun z => by
    rw [mem_preimage, hφ.1 z.1 (mem_univ _)]; exact z.2
  have hmem' : ∀ z : p' ⁻¹' Cᶜ, ψ z.1 ∈ p ⁻¹' Cᶜ := fun z => by
    rw [mem_preimage, hψ.1 z.1 (mem_univ _)]; exact z.2
  have hψφ : ∀ y, ψ (φ y) = y := fun y =>
    eqOn_of_isLabelledMapOn h h isOpen_univ (g₁ := fun y => ψ (φ y)) (g₂ := id)
      (ψ.continuous.comp φ.continuous).continuousOn continuous_id.continuousOn
      ⟨fun z _ => by rw [hψ.1 _ (mem_univ _), hφ.1 _ (mem_univ _)], fun z w _ hw =>
        (hψ.2 ⟨φ z.1, hmem z⟩ w (mem_univ _) hw).trans
          (hφ.2 z ⟨φ z.1, hmem z⟩ (mem_univ _) rfl)⟩
      ⟨fun z _ => rfl, fun z w _ hw => congrArg sheet (Subtype.ext hw)⟩ (mem_univ y)
  have hφψ : ∀ y, φ (ψ y) = y := fun y =>
    eqOn_of_isLabelledMapOn h' h' isOpen_univ (g₁ := fun y => φ (ψ y)) (g₂ := id)
      (φ.continuous.comp ψ.continuous).continuousOn continuous_id.continuousOn
      ⟨fun z _ => by rw [hφ.1 _ (mem_univ _), hψ.1 _ (mem_univ _)], fun z w _ hw =>
        (hφ.2 ⟨ψ z.1, hmem' z⟩ w (mem_univ _) hw).trans
          (hψ.2 z ⟨ψ z.1, hmem' z⟩ (mem_univ _) rfl)⟩
      ⟨fun z _ => rfl, fun z w _ hw => congrArg sheet' (Subtype.ext hw)⟩ (mem_univ y)
  refine ⟨Homeomorph.mk (Equiv.mk φ ψ hψφ hφψ) φ.continuous ψ.continuous, hφ,
    fun e he => ?_⟩
  exact Homeomorph.ext fun y => eqOn_of_isLabelledMapOn h h' isOpen_univ
    e.continuous.continuousOn φ.continuous.continuousOn he hφ (mem_univ y)

end Uniqueness

section Torus

/-- The first coordinate of a point of the torus `S¹ × S¹`, as a complex number. -/
def torusFst (x : Circle × Circle) : ℂ := x.1

/-- The first coordinate is a negative real number exactly on the meridian `{-1} × S¹`. -/
theorem mem_meridian_iff (x : Circle × Circle) :
    x ∈ {x : Circle × Circle | x.1 = -1} ↔ torusFst x ∉ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  show x.1 = -1 ↔ ¬ (0 < (x.1 : ℂ).re ∨ (x.1 : ℂ).im ≠ 0)
  have hn := Circle.normSq_coe x.1
  rw [Complex.normSq_apply] at hn
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    simp only [not_or, not_lt, not_not] at h
    obtain ⟨hre, him⟩ := h
    have hre' : (x.1 : ℂ).re = -1 := by nlinarith
    exact Circle.ext (Complex.ext (by simpa using hre') (by simpa using him))

/-- The first coordinate is continuous. -/
theorem continuous_torusFst : Continuous torusFst :=
  continuous_subtype_val.comp continuous_fst

/-- Every point of the meridian is a limit of points of the torus at which the imaginary part
of the first coordinate has a given sign. -/
theorem exists_tendsto_torusFst (x : Circle × Circle)
    (hx : x ∈ {x : Circle × Circle | x.1 = -1}) (ε : ℝ) (hε : ε ≠ 0) :
    ∃ φ : ℝ → Circle × Circle, Tendsto φ (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < ε * (torusFst (φ t)).im := by
  set σ : ℝ := if 0 < ε then 1 else -1
  have hσ : 0 < ε * σ := by
    simp only [σ]
    split_ifs with h
    · rw [mul_one]; exact h
    · rw [mul_neg_one, neg_pos]; exact lt_of_le_of_ne (not_lt.1 h) hε
  have hc : Continuous fun t : ℝ => (Circle.exp (Real.pi - σ * t), x.2) :=
    (Circle.exp.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).prodMk
      continuous_const
  refine ⟨fun t => (Circle.exp (Real.pi - σ * t), x.2), ?_, ?_⟩
  · have h0 : (Circle.exp (Real.pi - σ * 0), x.2) = x := by
      refine Prod.ext (Circle.ext ?_) rfl
      rw [show x.1 = -1 from hx, mul_zero, sub_zero, Circle.coe_exp, Complex.exp_pi_mul_I]
      simp
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at this
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ⟨ht0, ht1⟩
    show 0 < ε * ((Circle.exp (Real.pi - σ * t) : Circle) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 ht1
    have e : Real.sin (σ * t) = σ * Real.sin t := by
      simp only [σ]
      split_ifs
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, neg_one_mul, Real.sin_neg]
    rw [e, ← mul_assoc]
    exact mul_pos hσ hs

/-- Example. The torus cut along the meridian `{-1} × S¹` and reglued with the two sheets
exchanged: the curve `w ^ 2 = z` over the torus of the points `(z, u)`, which is again a torus
and winds twice around the first factor, with the sheets labelled by the sign of the real part
of `w`. -/
theorem isRegluedDoubleCover_torus :
    IsRegluedDoubleCover {x : Circle × Circle | x.1 = -1} (sqProj torusFst)
      fun y => label (sqSheet torusFst {x : Circle × Circle | x.1 = -1} y) :=
  isRegluedDoubleCover_proj (sqCover continuous_torusFst {x : Circle × Circle | x.1 = -1} ∅
    (fun x => by simp [torusFst]) mem_meridian_iff exists_tendsto_torusFst)

/-- Example. The torus has a double cover cut along a meridian and reglued with its sheets
exchanged. -/
theorem exists_isRegluedDoubleCover_torus :
    ∃ (D : Type) (_ : TopologicalSpace D) (p : C(D, Circle × Circle))
      (sheet : p ⁻¹' {x : Circle × Circle | x.1 = -1}ᶜ → ℤˣ),
      IsRegluedDoubleCover {x : Circle × Circle | x.1 = -1} p sheet :=
  ⟨_, _, _, _, isRegluedDoubleCover_torus⟩

/-- The torus without a meridian is connected. -/
theorem isPreconnected_compl_meridian :
    IsPreconnected {x : Circle × Circle | x.1 = -1}ᶜ := by
  have hpi : Circle.exp Real.pi = -1 := by
    refine Circle.ext ?_
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  have himg : {x : Circle × Circle | x.1 = -1}ᶜ =
      (fun q : ℝ × Circle => (Circle.exp q.1, q.2)) '' (Ioo (-Real.pi) Real.pi ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      refine ⟨((x.1 : ℂ).arg, x.2), ⟨⟨Complex.neg_pi_lt_arg _,
        lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hx ?_⟩, mem_univ _⟩,
        Prod.ext (Circle.exp_arg x.1) rfl⟩
      have h' : (x.1 : ℂ).arg = Real.pi := h
      show x.1 = -1
      rw [← Circle.exp_arg x.1, h', hpi]
    · rintro ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩ h
      have h' : Circle.exp q.1 = Circle.exp Real.pi := by rw [hpi]; exact h
      have e1 := Circle.arg_exp h1 h2.le
      have e2 := Circle.arg_exp (x := Real.pi) (by linarith [Real.pi_pos]) le_rfl
      rw [h'] at e1
      linarith
  rw [himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn

/-- Non-example. Two disjoint copies of the torus are not its double cover reglued along a
meridian, whatever the labels of their points: the complement of the meridian is connected, so
the label is constant on the first copy, and the points of the first copy over the meridian are
not limits of points of both labels.  The reglued cover of the torus is not a product. -/
theorem not_isRegluedDoubleCover_torus_fst
    (sheet : (ContinuousMap.fst : C((Circle × Circle) × ℤˣ, Circle × Circle)) ⁻¹'
      {x : Circle × Circle | x.1 = -1}ᶜ → ℤˣ) :
    ¬ IsRegluedDoubleCover {x : Circle × Circle | x.1 = -1}
      (ContinuousMap.fst : C((Circle × Circle) × ℤˣ, Circle × Circle)) sheet := by
  intro h
  have := Subtype.preconnectedSpace isPreconnected_compl_meridian
  have hg : Continuous fun x : ({x : Circle × Circle | x.1 = -1}ᶜ : Set (Circle × Circle)) =>
      (⟨(x.1, 1), x.2⟩ : (ContinuousMap.fst : C((Circle × Circle) × ℤˣ, Circle × Circle)) ⁻¹'
        {x : Circle × Circle | x.1 = -1}ᶜ) :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
  have hconst := (h.2.2.1.comp_continuous hg).apply_eq_of_preconnectedSpace
  have h1 : ((1, 1) : Circle × Circle) ∈ {x : Circle × Circle | x.1 = -1}ᶜ := by
    intro h
    have h' : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h
    norm_num at h'
  obtain ⟨z, hz, z', hz', rfl⟩ := mem_closure_iff.1
    (h.2.2.2.2 ((-1, 1), 1) rfl (-sheet ⟨((1, 1), 1), h1⟩))
    {y : (Circle × Circle) × ℤˣ | y.2 = 1}
    (isOpen_discrete ({1} : Set ℤˣ) |>.preimage continuous_snd) rfl
  have e : z' = ⟨(z'.1.1, 1), z'.2⟩ := Subtype.ext (Prod.ext rfl hz)
  have e2 : sheet z' = -sheet ⟨((1, 1), 1), h1⟩ := hz'
  rw [e] at e2
  have e3 := hconst ⟨z'.1.1, z'.2⟩ ⟨(1, 1), h1⟩
  simp only [Function.comp_apply] at e3
  rw [e3] at e2
  rcases Int.units_eq_one_or (sheet ⟨((1, 1), 1), h1⟩) with e4 | e4 <;> rw [e4] at e2 <;>
    exact absurd e2 (by decide)

/-- The meridian `{-1} × S¹` is two-sided in the torus: a point of it has small neighbourhoods
that are images of discs of the plane of the two angles, which the meridian cuts into the images
of two half discs. -/
theorem isTwoSided_meridian : IsTwoSided {x : Circle × Circle | x.1 = -1} := by
  intro c hc N hN
  have hc1 : c.1 = -1 := hc
  have hmc : Continuous fun q : ℝ × ℝ => (Circle.exp q.1, Circle.exp q.2) :=
    (Circle.exp.continuous.comp continuous_fst).prodMk (Circle.exp.continuous.comp continuous_snd)
  have hmo : IsOpenMap fun q : ℝ × ℝ => (Circle.exp q.1, Circle.exp q.2) :=
    isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap
  have hpi : Circle.exp Real.pi = -1 := by
    refine Circle.ext ?_
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  have hmθ : (Circle.exp Real.pi, Circle.exp (c.2 : ℂ).arg) = c :=
    Prod.ext (hpi.trans hc1.symm) (Circle.exp_arg c.2)
  have h0 : (fun q : ℝ × ℝ => (Circle.exp q.1, Circle.exp q.2)) ⁻¹' N ∈
      𝓝 ((Real.pi, (c.2 : ℂ).arg) : ℝ × ℝ) :=
    hmc.continuousAt.preimage_mem_nhds (by rw [hmθ]; exact hN)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have hsub : Metric.ball ((Real.pi, (c.2 : ℂ).arg) : ℝ × ℝ) (min ε 1) ⊆
      Metric.ball (Real.pi, (c.2 : ℂ).arg) ε := Metric.ball_subset_ball (min_le_left _ _)
  have hkey : ∀ q ∈ Metric.ball ((Real.pi, (c.2 : ℂ).arg) : ℝ × ℝ) (min ε 1),
      Circle.exp q.1 = -1 → q.1 = Real.pi := by
    intro q hq hq1
    have hd : dist q.1 Real.pi < 1 := by
      have hq' := Metric.mem_ball.1 hq
      rw [Prod.dist_eq] at hq'
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq' (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd
    have hsin : Real.sin q.1 = 0 := by
      have := congrArg (fun z : Circle => (z : ℂ).im) hq1
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
    have h3 : Real.sin (q.1 - Real.pi) = 0 := by rw [Real.sin_sub_pi, hsin, neg_zero]
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h3
    linarith
  refine ⟨(fun q : ℝ × ℝ => (Circle.exp q.1, Circle.exp q.2)) ''
      Metric.ball (Real.pi, (c.2 : ℂ).arg) (min ε 1),
    image_subset_iff.2 (hsub.trans hball), hmo _ Metric.isOpen_ball,
    ⟨_, Metric.mem_ball_self hδ, hmθ⟩,
    (fun q : ℝ × ℝ => (Circle.exp q.1, Circle.exp q.2)) ''
      (Metric.ball (Real.pi, (c.2 : ℂ).arg) (min ε 1) ∩ {q | q.1 < Real.pi}),
    (fun q : ℝ × ℝ => (Circle.exp q.1, Circle.exp q.2)) ''
      (Metric.ball (Real.pi, (c.2 : ℂ).arg) (min ε 1) ∩ {q | Real.pi < q.1}),
    (((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear
      Real.pi)).isPreconnected).image _ hmc.continuousOn,
    (((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear
      Real.pi)).isPreconnected).image _ hmc.continuousOn, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hz⟩
    have hne : q.1 ≠ Real.pi := fun h0 => hz (by
      show Circle.exp q.1 = -1
      rw [h0, hpi])
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨q, ⟨hq, h⟩, rfl⟩
    · exact Or.inr ⟨q, ⟨hq, h⟩, rfl⟩
  · rintro (⟨q, ⟨hq, h⟩, rfl⟩ | ⟨q, ⟨hq, h⟩, rfl⟩)
    · exact ⟨⟨q, hq, rfl⟩, fun hz => h.ne (hkey q hq hz)⟩
    · exact ⟨⟨q, hq, rfl⟩, fun hz => h.ne' (hkey q hq hz)⟩

/-- Example (uniqueness). The double cover of the torus cut along the meridian `{-1} × S¹` and
reglued with the sheets exchanged is unique: every such cover is homeomorphic, by exactly one
homeomorphism over the torus that keeps the labels, to the curve `w ^ 2 = z` of
`isRegluedDoubleCover_torus`. -/
theorem existsUnique_homeomorph_torus {D : Type*} [TopologicalSpace D]
    {p : C(D, Circle × Circle)} {sheet : p ⁻¹' {x : Circle × Circle | x.1 = -1}ᶜ → ℤˣ}
    (h : IsRegluedDoubleCover {x : Circle × Circle | x.1 = -1} p sheet) :
    ∃! e : D ≃ₜ sqCurve torusFst, IsLabelledMapOn p sheet (sqProj torusFst)
      (fun y => label (sqSheet torusFst {x : Circle × Circle | x.1 = -1} y)) e univ :=
  existsUnique_homeomorph_of_isTwoSided (isClosed_eq continuous_fst continuous_const)
    isTwoSided_meridian h isRegluedDoubleCover_torus

end Torus

section Plane

/-- The label of a point of two copies of the plane cut along the unit circle: the number of its
copy inside the circle, and the opposite number outside. -/
noncomputable def planeSheet (y : (ContinuousMap.fst : C(ℂ × ℤˣ, ℂ)) ⁻¹' {z : ℂ | ‖z‖ = 1}ᶜ) : ℤˣ :=
  if ‖y.1.1‖ < 1 then y.1.2 else -y.1.2

/-- Example. The plane cut along the unit circle and reglued with the two sheets exchanged: two
copies of the plane, the labels of the two copies being exchanged outside the circle.  Here the
circle bounds a disc and the reglued cover is a product. -/
theorem isRegluedDoubleCover_plane :
    IsRegluedDoubleCover {z : ℂ | ‖z‖ = 1} (ContinuousMap.fst : C(ℂ × ℤˣ, ℂ)) planeSheet := by
  have hc1 : Continuous fun y : (ContinuousMap.fst : C(ℂ × ℤˣ, ℂ)) ⁻¹' {z : ℂ | ‖z‖ = 1}ᶜ =>
      ‖y.1.1‖ := continuous_norm.comp (continuous_fst.comp continuous_subtype_val)
  have hc2 : Continuous fun y : (ContinuousMap.fst : C(ℂ × ℤˣ, ℂ)) ⁻¹' {z : ℂ | ‖z‖ = 1}ᶜ =>
      y.1.2 := continuous_snd.comp continuous_subtype_val
  refine ⟨?_, fun s => ?_, ?_, fun y y' h1 h2 => ?_, fun y hy i => ?_⟩
  · exact IsCoveringMap.mk _ (fun _ => ℤˣ) (fun _ =>
      { toOpenPartialHomeomorph := OpenPartialHomeomorph.refl (ℂ × ℤˣ)
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp
        target_eq := by simp
        proj_toFun := fun _ _ => rfl }) fun x => Set.mem_univ x
  · refine Set.ncard_eq_two.2 ⟨(s, 1), (s, -1), by simp, ?_⟩
    ext ⟨a, u⟩
    show a = s ↔ (a, u) = (s, 1) ∨ (a, u) = (s, -1)
    simp only [Prod.mk.injEq]
    constructor
    · rintro rfl
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> rfl
  · rw [IsLocallyConstant.iff_exists_open]
    intro y
    rcases lt_or_gt_of_ne (show ‖y.1.1‖ ≠ 1 from y.2) with h | h
    · refine ⟨{y' | ‖y'.1.1‖ < 1} ∩ {y' | y'.1.2 = y.1.2},
        (isOpen_lt hc1 continuous_const).inter ((isOpen_discrete {y.1.2}).preimage hc2),
        ⟨h, rfl⟩, fun y' hy' => ?_⟩
      simp only [planeSheet, if_pos h, if_pos (show ‖y'.1.1‖ < 1 from hy'.1)]
      exact hy'.2
    · refine ⟨{y' | 1 < ‖y'.1.1‖} ∩ {y' | y'.1.2 = y.1.2},
        (isOpen_lt continuous_const hc1).inter ((isOpen_discrete {y.1.2}).preimage hc2),
        ⟨h, rfl⟩, fun y' hy' => ?_⟩
      simp only [planeSheet, if_neg (not_lt.2 h.le),
        if_neg (not_lt.2 (show 1 < ‖y'.1.1‖ from hy'.1).le)]
      exact congrArg Neg.neg hy'.2
  · have e : y.1.1 = y'.1.1 := h1
    refine Subtype.ext (Prod.ext e ?_)
    simp only [planeSheet, e] at h2
    split_ifs at h2
    · exact h2
    · exact neg_injective h2
  · obtain ⟨z, u⟩ := y
    have hz : ‖z‖ = 1 := hy
    rw [mem_closure_iff]
    intro o ho hyo
    have hr : {r : ℝ | ((r : ℂ) * z, u) ∈ o} ∈ 𝓝 (1 : ℝ) :=
      (ho.preimage ((Complex.continuous_ofReal.mul continuous_const).prodMk
        continuous_const)).mem_nhds (by
          show (((1 : ℝ) : ℂ) * z, u) ∈ o
          rw [Complex.ofReal_one, one_mul]; exact hyo)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hr
    have hnorm : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ) * z‖ = r := fun r h0 => by
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
    by_cases hiu : i = u
    · have hmem : 1 - min ε 1 / 2 ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left ε 1, lt_min hε one_pos]
      have h0 : 0 ≤ 1 - min ε 1 / 2 := by linarith [min_le_right ε 1]
      have hlt : ‖((1 - min ε 1 / 2 : ℝ) : ℂ) * z‖ < 1 := by
        rw [hnorm _ h0]; linarith [lt_min hε one_pos]
      exact ⟨_, hball hmem, ⟨_, fun h1 => hlt.ne h1⟩, by
        show planeSheet _ = i
        simp only [planeSheet, if_pos hlt]
        exact hiu.symm, rfl⟩
    · have hmem : 1 + ε / 2 ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hgt : 1 < ‖((1 + ε / 2 : ℝ) : ℂ) * z‖ := by
        rw [hnorm _ (by linarith)]; linarith
      exact ⟨_, hball hmem, ⟨_, fun h1 => hgt.ne' h1⟩, by
        show planeSheet _ = i
        simp only [planeSheet, if_neg (not_lt.2 hgt.le)]
        rcases Int.units_eq_one_or i with rfl | rfl <;>
          rcases Int.units_eq_one_or u with rfl | rfl <;> first | rfl | exact absurd rfl hiu,
        rfl⟩

/-- The unit circle is two-sided in the plane: a point `c` of it has the small neighbourhoods
`c * exp W`, with `W` a disc around `0`, which the circle cuts into the images of the two open
half discs. -/
theorem isTwoSided_unitCircle : IsTwoSided {z : ℂ | ‖z‖ = 1} := by
  intro c hc N hN
  have hc1 : ‖c‖ = 1 := hc
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc1; exact zero_ne_one hc1
  have hm : Continuous fun w : ℂ => c * Complex.exp w := continuous_const.mul Complex.continuous_exp
  have hopen : IsOpenMap fun w : ℂ => c * Complex.exp w :=
    (Homeomorph.mulLeft₀ c hc0).isOpenMap.comp Complex.isOpenMap_exp
  have hnorm : ∀ w : ℂ, ‖c * Complex.exp w‖ = Real.exp w.re := fun w => by
    rw [norm_mul, hc1, one_mul, Complex.norm_exp]
  have h0 : (fun w : ℂ => c * Complex.exp w) ⁻¹' N ∈ 𝓝 (0 : ℂ) :=
    hm.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  refine ⟨(fun w : ℂ => c * Complex.exp w) '' Metric.ball 0 ε, image_subset_iff.2 hball,
    hopen _ Metric.isOpen_ball, ⟨0, Metric.mem_ball_self hε, by simp⟩,
    (fun w : ℂ => c * Complex.exp w) '' (Metric.ball 0 ε ∩ {w | w.re < 0}),
    (fun w : ℂ => c * Complex.exp w) '' (Metric.ball 0 ε ∩ {w | 0 < w.re}),
    (((convex_ball (0 : ℂ) ε).inter (convex_halfSpace_re_lt 0)).isPreconnected).image _
      hm.continuousOn,
    (((convex_ball (0 : ℂ) ε).inter (convex_halfSpace_re_gt 0)).isPreconnected).image _
      hm.continuousOn, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    have hre : w.re ≠ 0 := fun h0 => hz (by
      show ‖c * Complex.exp w‖ = 1
      rw [hnorm, h0, Real.exp_zero])
    rcases lt_or_gt_of_ne hre with h | h
    · exact Or.inl ⟨w, ⟨hw, h⟩, rfl⟩
    · exact Or.inr ⟨w, ⟨hw, h⟩, rfl⟩
  · rintro (⟨w, ⟨hw, h⟩, rfl⟩ | ⟨w, ⟨hw, h⟩, rfl⟩)
    · refine ⟨⟨w, hw, rfl⟩, fun hz => ?_⟩
      have hz' : ‖c * Complex.exp w‖ = 1 := hz
      rw [hnorm] at hz'
      have : Real.exp w.re < 1 := Real.exp_lt_one_iff.2 h
      linarith
    · refine ⟨⟨w, hw, rfl⟩, fun hz => ?_⟩
      have hz' : ‖c * Complex.exp w‖ = 1 := hz
      rw [hnorm] at hz'
      have : 1 < Real.exp w.re := Real.one_lt_exp_iff.2 h
      linarith

/-- Example (uniqueness). The double cover of the plane cut along the unit circle and reglued
with the sheets exchanged is unique: every such cover is homeomorphic, by exactly one
homeomorphism over the plane that keeps the labels, to the two copies of the plane of
`isRegluedDoubleCover_plane`, whose labels are exchanged outside the circle. -/
theorem existsUnique_homeomorph_plane {D : Type*} [TopologicalSpace D] {p : C(D, ℂ)}
    {sheet : p ⁻¹' {z : ℂ | ‖z‖ = 1}ᶜ → ℤˣ}
    (h : IsRegluedDoubleCover {z : ℂ | ‖z‖ = 1} p sheet) :
    ∃! e : D ≃ₜ ℂ × ℤˣ, IsLabelledMapOn p sheet ContinuousMap.fst planeSheet e univ :=
  existsUnique_homeomorph_of_isTwoSided (isClosed_eq continuous_norm continuous_const)
    isTwoSided_unitCircle h isRegluedDoubleCover_plane

end Plane

end RegluedDoubleCoverSanity

end SingularInstanton
