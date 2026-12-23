/-
Riemann surfaces from discs with a common image.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Riemann surfaces from discs

Discs in a set whose germs are disjoint or equal are the charts of a Riemann surface.

## Main results

* `EmbeddedContact.exists_chartedSpace`: a set with injective parametrisations by parts of the plane
  is a Riemann surface if they differ by analytic maps.
* `EmbeddedContact.exists_surface`: injective punctured discs in a set.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace EmbeddedContact

section Parametrisations

variable {D ι : Type*} {q : ι → ℂ → D} {U : ι → Set ℂ}

/-- **Parametrisations** of a set by parts of the plane that differ by analytic maps make it a
Riemann surface. -/
theorem exists_chartedSpace (hU : ∀ i, IsOpen (U i)) (hi : ∀ i, InjOn (q i) (U i))
    (hD : ∀ x, ∃ i, ∃ z ∈ U i, q i z = x)
    (h : ∀ i j, ∀ z ∈ U i, ∀ w ∈ U j, q i z = q j w →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z ∧ ψ z = w ∧ ∀ᶠ z' in 𝓝 z, q j (ψ z') = q i z') :
    ∃ (_ : TopologicalSpace D) (_ : ChartedSpace ℂ D), IsManifold 𝓘(ℂ) ω D ∧
      (∀ e ∈ atlas ℂ D, ∃ i, e.target = U i ∧ EqOn e.symm (q i) (U i)) ∧
      ∀ i, ∃ e ∈ atlas ℂ D, e.target = U i ∧ EqOn e.symm (q i) (U i) := by
  let e (i : ι) : PartialEquiv D ℂ := ((hi i).toPartialEquiv).symm
  have key {i j : ι} {z : ℂ} (hz : z ∈ ((e i).symm.trans (e j)).source) :
      AnalyticAt ℂ ((e i).symm.trans (e j)) z ∧
        ((e i).symm.trans (e j)).source ∈ 𝓝 z := by
    obtain ⟨hz, w, hw, hwz⟩ : z ∈ U i ∧ q i z ∈ q j '' U j := hz
    obtain ⟨ψ, hψ, rfl, h1⟩ := h i j z hz w hw hwz.symm
    have h2 : ∀ᶠ z' in 𝓝 z, z' ∈ U i ∧ ψ z' ∈ U j ∧ q j (ψ z') = q i z' :=
      ((hU i).eventually_mem hz).and ((hψ.continuousAt.eventually_mem ((hU j).mem_nhds hw)).and h1)
    refine ⟨hψ.congr (h2.mono fun z' hz' => ?_), h2.mono fun z' hz' => ⟨hz'.1, ψ z', hz'.2⟩⟩
    change ψ z' = e j (q i z')
    rw [← hz'.2.2]
    exact ((hi j).toPartialEquiv.left_inv hz'.2.1).symm
  let c : ChartedSpaceCore ℂ D :=
    { atlas := range e
      chartAt := fun x => e (hD x).choose
      mem_chart_source := fun x => (hD x).choose_spec
      chart_mem_atlas := fun x => mem_range_self _
      open_source := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        exact isOpen_iff_mem_nhds.2 fun z hz => (key hz).2
      continuousOn_toFun := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ z hz
        exact (key hz).1.continuousAt.continuousWithinAt }
  let _ : TopologicalSpace D := c.toTopologicalSpace
  let _ : ChartedSpace ℂ D := c.toChartedSpace
  let χ (i : ι) : OpenPartialHomeomorph D ℂ := c.openPartialHomeomorph (e i) (mem_range_self i)
  have h1 (f : OpenPartialHomeomorph D ℂ) : f ∈ atlas ℂ D ↔ ∃ i, χ i = f := by
    change f ∈ ⋃ (e : PartialEquiv D ℂ) (he : e ∈ c.atlas), {c.openPartialHomeomorph e he} ↔ _
    simp only [mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨_, mem_range_self i, h.symm⟩⟩
  have h2 : IsManifold 𝓘(ℂ) ω D := by
    refine isManifold_of_contDiffOn _ _ _ fun f f' hf hf' => ?_
    obtain ⟨i, rfl⟩ := (h1 f).1 hf
    obtain ⟨j, rfl⟩ := (h1 f').1 hf'
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id,
      inter_univ, Function.comp_id, Function.id_comp]
    exact fun z hz => (key hz).1.contDiffAt.contDiffWithinAt
  refine ⟨_, _, h2, fun f hf => ?_, fun i => ⟨χ i, (h1 _).2 ⟨i, rfl⟩, rfl, fun _ _ => rfl⟩⟩
  obtain ⟨i, rfl⟩ := (h1 f).1 hf
  exact ⟨i, rfl, fun _ _ => rfl⟩

end Parametrisations

/-- An injective analytic map takes punctured neighbourhoods to punctured neighbourhoods. -/
theorem map_nhdsNE_of_injOn {ψ : ℂ → ℂ} {z : ℂ} {V : Set ℂ} (hψ : AnalyticAt ℂ ψ z) (hV : V ∈ 𝓝 z)
    (hi : InjOn ψ V) : map ψ (𝓝[≠] z) = 𝓝[≠] (ψ z) := by
  have h1 : ∀ᶠ w in 𝓝 z, ψ w = ψ z → w = z := by
    filter_upwards [hV] with w hw h using hi hw (mem_of_mem_nhds hV) h
  have h2 : map ψ (𝓝 z) = 𝓝 (ψ z) := le_antisymm hψ.continuousAt
    (hψ.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h => by
      obtain ⟨w, hw, hw'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (h.and h1)).and
        (eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ))).exists
      exact hw' (hw.2 hw.1))
  refine Filter.ext fun s => ?_
  rw [mem_map, mem_nhdsWithin_iff_eventually, mem_nhdsWithin_iff_eventually, ← h2, eventually_map]
  exact eventually_congr (h1.mono fun w hw => imp_congr_left
    ⟨fun h h' => h (hw h'), fun h h' => h (congrArg ψ h')⟩)

variable {Y : Type*} {f g : ℂ → Y} {a b : ℂ} {V : Set ℂ} {ψ : ℂ → ℂ}

/-- Germs of a disc and of another one that contains it. -/
theorem eventually_map_eq (hV : V ∈ 𝓝 a) (hf : InjOn f (V \ {a})) (hψ : AnalyticAt ℂ ψ a)
    (h : ∀ᶠ z in 𝓝[≠] a, g (ψ z) = f z) :
    ∀ᶠ z in 𝓝 a, map f (𝓝[≠] z) = map g (𝓝[≠] (ψ z)) := by
  have hne {P : ℂ → Prop} (hP : ∀ᶠ z in 𝓝 a, P z) : ∃ z ≠ a, P z :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds (s := {a}ᶜ) hP)).exists
  have h1 : ∀ᶠ z in 𝓝 a, z ∈ V ∧ AnalyticAt ℂ ψ z ∧ (z ≠ a → g (ψ z) = f z) :=
    (eventually_mem_set.2 hV).and (hψ.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 h))
  have h2 {z w : ℂ} (hz : z ∈ V ∧ AnalyticAt ℂ ψ z ∧ (z ≠ a → g (ψ z) = f z))
      (hw : w ∈ V ∧ AnalyticAt ℂ ψ w ∧ (w ≠ a → g (ψ w) = f w)) (hza : z ≠ a) (hwa : w ≠ a)
      (hzw : ψ z = ψ w) : z = w :=
    hf ⟨hz.1, hza⟩ ⟨hw.1, hwa⟩ (by rw [← hz.2.2 hza, ← hw.2.2 hwa, hzw])
  have h3 : ∀ᶠ z in 𝓝 a, z ≠ a → ψ z ≠ ψ a := by
    refine eventually_nhdsWithin_iff.1 ((hψ.eventually_eq_or_eventually_ne
      analyticAt_const).resolve_left fun h3 => ?_)
    obtain ⟨z, hza, hz, hz1⟩ := hne (h3.and h1)
    obtain ⟨w, hwa, ⟨hw, hw1⟩, hwz⟩ := hne ((h3.and h1).and (eventually_ne_nhds hza.symm))
    exact hwz (h2 hw1 hz1 hwa hza (hw.trans hz.symm))
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h3)
  have h5 : InjOn ψ (ball a r) := fun z hz w hw hzw => by
    by_cases hza : z = a
    · subst hza
      exact (not_imp_not.1 ((h4 w hw).2) hzw.symm).symm
    · by_cases hwa : w = a
      · subst hwa
        exact not_imp_not.1 ((h4 z hz).2) hzw
      · exact h2 (h4 z hz).1 (h4 w hw).1 hza hwa hzw
  filter_upwards [ball_mem_nhds a hr] with z hz
  have hb := isOpen_ball.mem_nhds hz
  rw [← map_nhdsNE_of_injOn (h4 z hz).1.2.1 hb h5, map_map]
  refine map_congr ?_
  have h6 : ∀ᶠ w in 𝓝[≠] z, w ≠ a := by
    by_cases hza : z = a
    · exact hza ▸ eventually_mem_nhdsWithin
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hza)
  filter_upwards [h6, eventually_nhdsWithin_of_eventually_nhds hb] with w hwa hw
  exact ((h4 w hw).1.2.2 hwa).symm

theorem sdiff_singleton_mem_nhdsNE {U : Set ℂ} {z : ℂ} (hU : U ∈ 𝓝 z) (a : ℂ) :
    U \ {a} ∈ 𝓝[≠] z :=
  inter_mem (mem_nhdsWithin_of_mem_nhds hU)
    (nhdsNE_le_cofinite z (finite_singleton a).compl_mem_cofinite)

/-- **A Riemann surface from discs**: punctured discs in a set are charts of a Riemann surface if
the germs of any two of them are disjoint or equal up to an analytic map. -/
theorem exists_surface {ι : Type*} [Small.{0} ι] {φ : ι → ℂ → Y}
    (hi : ∀ i, InjOn (φ i) (ball 0 1 \ {0}))
    (h : ∀ i j, ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1,
      Disjoint (map (φ i) (𝓝[≠] a)) (map (φ j) (𝓝[≠] b)) ∨
        ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ a ∧ ψ a = b ∧ ∀ᶠ z in 𝓝[≠] a, φ j (ψ z) = φ i z) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ChartedSpace ℂ D) (q : ι → ℂ → D),
      T2Space D ∧ IsManifold 𝓘(ℂ) ω D ∧
      (∀ e ∈ atlas ℂ D, ∃ i, e.target = ball 0 1 ∧ EqOn e.symm (q i) (ball 0 1)) ∧
      (∀ i, ∃ e ∈ atlas ℂ D, e.target = ball 0 1 ∧ EqOn e.symm (q i) (ball 0 1)) ∧
      ∀ i j, ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1,
        q i a = q j b ↔ ¬Disjoint (map (φ i) (𝓝[≠] a)) (map (φ j) (𝓝[≠] b)) := by
  classical
  let F (x : Shrink.{0} ι × ball (0 : ℂ) 1) : Filter Y :=
    map (φ ((equivShrink ι).symm x.1)) (𝓝[≠] (x.2 : ℂ))
  let q (i : ι) (z : ℂ) : Quotient (Setoid.ker F) :=
    ⟦(equivShrink ι i, if hz : z ∈ ball 0 1 then ⟨z, hz⟩ else ⟨0, mem_ball_self one_pos⟩)⟧
  have hq (i j : ι) (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) :
      q i a = q j b ↔ map (φ i) (𝓝[≠] a) = map (φ j) (𝓝[≠] b) := by
    simp only [q, dif_pos ha, dif_pos hb, Quotient.eq, Setoid.ker_def, F, Equiv.symm_apply_apply]
  have hU {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (a : ℂ) : U \ {a} ∈ 𝓝[≠] z :=
    sdiff_singleton_mem_nhdsNE (hU.mem_nhds hz) a
  have hd {i j : ι} {a b : ℂ} (hab : map (φ i) (𝓝[≠] a) = map (φ j) (𝓝[≠] b)) :
      ¬Disjoint (map (φ i) (𝓝[≠] a)) (map (φ j) (𝓝[≠] b)) := fun h =>
    (inferInstance : (map (φ j) (𝓝[≠] b)).NeBot).ne (disjoint_self.1 (hab ▸ h))
  -- germs that meet are equal near the point
  have hψ {i j : ι} {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
      (hab : ¬Disjoint (map (φ i) (𝓝[≠] a)) (map (φ j) (𝓝[≠] b))) :
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ a ∧ ψ a = b ∧ ∀ᶠ z in 𝓝 a, q j (ψ z) = q i z := by
    obtain ⟨ψ, h1, rfl, h2⟩ := (h i j a ha b hb).resolve_left hab
    refine ⟨ψ, h1, rfl, ?_⟩
    filter_upwards [eventually_map_eq (V := insert a (ball (0 : ℂ) 1 \ {0}))
      (insert_mem_nhds_iff.2 (hU isOpen_ball ha 0)) ((hi i).mono (by simp)) h1 h2,
      isOpen_ball.mem_nhds ha, h1.continuousAt.eventually_mem (isOpen_ball.mem_nhds hb)]
      with z hz hz1 hz2
    exact ((hq i j z hz1 _ hz2).2 hz).symm
  have hinj (i : ι) : InjOn (q i) (ball 0 1) := fun a ha b hb hab => by
    by_contra hne
    refine hd ((hq i i a ha b hb).1 hab) (disjoint_iff.2 ?_)
    rw [← map_inf' (hU isOpen_ball ha 0) (hU isOpen_ball hb 0) (hi i), map_eq_bot_iff]
    exact eq_bot_mono (inf_le_inf nhdsWithin_le_nhds nhdsWithin_le_nhds)
      (disjoint_iff.1 (disjoint_nhds_nhds.2 hne))
  have hs (x : Quotient (Setoid.ker F)) : ∃ i, ∃ z ∈ ball (0 : ℂ) 1, q i z = x := by
    obtain ⟨⟨i, z⟩, rfl⟩ := Quotient.exists_rep x
    exact ⟨(equivShrink ι).symm i, z, z.2, by simp only [q, dif_pos z.2, Equiv.apply_symm_apply]⟩
  obtain ⟨_, _, h1, h2, h3⟩ := exists_chartedSpace (q := q) (fun _ => isOpen_ball) hinj hs
    fun i j z hz w hw hzw => hψ hz hw (hd ((hq i j z hz w hw).1 hzw))
  have hq' (i j : ι) (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) :
      q i a = q j b ↔ ¬Disjoint (map (φ i) (𝓝[≠] a)) (map (φ j) (𝓝[≠] b)) := by
    refine ⟨fun hab => hd ((hq i j a ha b hb).1 hab), fun hab => ?_⟩
    obtain ⟨ψ, -, h4, h5⟩ := hψ ha hb hab
    exact h4 ▸ h5.self_of_nhds.symm
  refine ⟨_, _, _, q, ⟨fun x y hxy => ?_⟩, h1, h2, h3, hq'⟩
  obtain ⟨i, a, ha, rfl⟩ := hs x
  obtain ⟨j, b, hb, rfl⟩ := hs y
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.1
    (not_not.1 ((hq' i j a ha b hb).not.1 hxy))
  obtain ⟨U, hUo, haU, hUs⟩ := mem_nhdsWithin.1 (mem_map.1 hs)
  obtain ⟨V, hV, hbV, hVt⟩ := mem_nhdsWithin.1 (mem_map.1 ht)
  have ho (i : ι) {U : Set ℂ} (hU : IsOpen U) : IsOpen (q i '' (ball 0 1 ∩ U)) := by
    obtain ⟨e, -, h4, h5⟩ := h3 i
    rw [← (h5.mono inter_subset_left).image_eq]
    exact e.symm.isOpen_image_of_subset_source (isOpen_ball.inter hU)
      (inter_subset_left.trans h4.ge)
  refine ⟨_, _, ho i hUo, ho j hV, ⟨a, ⟨ha, haU⟩, rfl⟩, ⟨b, ⟨hb, hbV⟩, rfl⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  exact (hq' j i w hw.1 z hz.1).1 hwz (Filter.disjoint_iff.2
    ⟨t, mem_map.2 (mem_of_superset (hU hV hw.2 b) hVt), s,
      mem_map.2 (mem_of_superset (hU hUo hz.2 a) hUs), hst.symm⟩)

end EmbeddedContact
