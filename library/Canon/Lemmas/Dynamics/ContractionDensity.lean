/-
Dense semi-orbits on homogeneous spaces of finite measure.
-/
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Dense semi-orbits on homogeneous spaces of finite measure

Let a topological group act on a space with a finite invariant measure. The elements that fix a
measurable set up to a null set form a subgroup, and by the continuity of the measure of symmetric
differences this subgroup contains every element of which some conjugate by one of its elements
is arbitrarily close to `1` (Mautner's phenomenon). So a closed set that a semigroup maps into
itself, with enough such elements, and that misses an open set is null: almost every semi-orbit
is dense. On a coset space two σ-finite invariant measures have the same null sets, so this holds
for every σ-finite invariant measure.

## Main results

* `MeasureTheory.ae_dense_semiOrbit`: almost every semi-orbit is dense.
* `MeasureTheory.absolutelyContinuous_of_smulInvariant`: on a coset space all σ-finite invariant
  measures are absolutely continuous with respect to each non-zero one.
* `MeasureTheory.ae_dense_contractingOrbit`: the form with a contracting one-parameter group.
-/

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped symmDiff Pointwise ENNReal

namespace MeasureTheory

section Action

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X] {m : Measure X}
  [SMulInvariantMeasure G X m]

/-- The elements of a group that fix a set up to a null set form a subgroup. -/
def aeStabilizer (m : Measure X) [SMulInvariantMeasure G X m] (E : Set X) : Subgroup G where
  carrier := {g | (g • ·) ⁻¹' E =ᵐ[m] E}
  one_mem' := by
    change ((1 : G) • ·) ⁻¹' E =ᵐ[m] E
    simp only [one_smul, preimage_id']
    rfl
  mul_mem' {g h} hg hh := by
    have h1 : (h • ·) ⁻¹' ((g • ·) ⁻¹' E) =ᵐ[m] (h • ·) ⁻¹' E :=
      (measurePreserving_smul h m).quasiMeasurePreserving.preimage_ae_eq hg
    rw [preimage_preimage] at h1
    change ((g * h) • ·) ⁻¹' E =ᵐ[m] E
    rw [show ((g * h) • · : X → X) = fun x => g • h • x from funext (mul_smul g h)]
    exact h1.trans hh
  inv_mem' {g} hg := by
    have h1 : (g⁻¹ • ·) ⁻¹' ((g • ·) ⁻¹' E) =ᵐ[m] (g⁻¹ • ·) ⁻¹' E :=
      (measurePreserving_smul g⁻¹ m).quasiMeasurePreserving.preimage_ae_eq hg
    rw [preimage_preimage] at h1
    simp only [smul_inv_smul, preimage_id'] at h1
    exact h1.symm

/-- An element of the group fixes a set up to a null set when its preimage of the set differs from
it by a null set. -/
theorem mem_aeStabilizer {E : Set X} {g : G} :
    g ∈ aeStabilizer m E ↔ (g • ·) ⁻¹' E =ᵐ[m] E :=
  Iff.rfl

variable [IsFiniteMeasure m] [R1Space X] [m.InnerRegularCompactLTTop]

/-- **Mautner's phenomenon.** An element with conjugates by almost stabilisers of a measurable set
arbitrarily close to `1` almost stabilises the set. -/
theorem mem_aeStabilizer_of_conj_tendsto_one {E : Set X} (hE : MeasurableSet E) {g : G}
    (hg : ∀ V ∈ 𝓝 (1 : G), ∃ h ∈ aeStabilizer m E, h * g * h⁻¹ ∈ V) :
    g ∈ aeStabilizer m E := by
  set f : G → C(X, X) := fun k => ⟨(k • ·), continuous_const_smul k⟩ with hf
  have hfc : Continuous f :=
    (ContinuousMap.curry ⟨fun p : G × X => p.1 • p.2, continuous_smul⟩).continuous
  have ht : Tendsto (fun k : G => m (((k • ·) ⁻¹' E) ∆ E)) (𝓝 1) (𝓝 0) := by
    have h := tendsto_measure_symmDiff_preimage_nhds_zero (hfc.tendsto (1 : G))
      (Eventually.of_forall fun k => measurePreserving_smul k m) (measurePreserving_smul (1 : G) m)
      hE.nullMeasurableSet (measure_ne_top m E)
    simpa [hf] using h
  rw [mem_aeStabilizer, ← measure_symmDiff_eq_zero_iff, ← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  obtain ⟨h, hh, hlt⟩ := hg _ (ENNReal.tendsto_nhds_zero.1 ht ε (by exact_mod_cast hε))
  refine le_of_eq_of_le ?_ (show m ((((h * g * h⁻¹) • ·) ⁻¹' E) ∆ E) ≤ ε from hlt)
  have hE' : (h • ·) ⁻¹' E =ᵐ[m] E := hh
  calc m (((g • ·) ⁻¹' E) ∆ E)
      = m (((g • ·) ⁻¹' ((h • ·) ⁻¹' E)) ∆ ((h • ·) ⁻¹' E)) :=
        measure_congr
          (((measurePreserving_smul g m).quasiMeasurePreserving.preimage_ae_eq hE'.symm).symmDiff
            hE'.symm)
    _ = m ((h • ·) ⁻¹' (((( h * g * h⁻¹) • ·) ⁻¹' E) ∆ E)) := by
        rw [preimage_symmDiff, preimage_preimage, preimage_preimage]
        simp only [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    _ = m (((( h * g * h⁻¹) • ·) ⁻¹' E) ∆ E) :=
        (measurePreserving_smul h m).measure_preimage
          (((continuous_const_smul _).measurable hE).symmDiff hE).nullMeasurableSet

/-- If a set `S` of elements containing `1` and closed under products generates, together with
elements that conjugates by elements of its closure bring close to `1`, the whole group, and the
action is transitive, then almost every semi-orbit under `S` is dense. -/
theorem ae_dense_semiOrbit [SecondCountableTopology X] [MulAction.IsPretransitive G X]
    {S B : Set G} (h1 : (1 : G) ∈ S) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hgen : Subgroup.closure (S ∪ B) = ⊤)
    (hB : ∀ b ∈ B, ∀ V ∈ 𝓝 (1 : G), ∃ h ∈ Subgroup.closure S, h * b * h⁻¹ ∈ V) :
    ∀ᵐ x ∂m, Dense ((· • x) '' S) := by
  have key : ∀ U ∈ countableBasis X, m {x | ∀ s ∈ S, s • x ∉ U} = 0 := by
    intro U hU
    set E := {x | ∀ s ∈ S, s • x ∉ U} with hE
    have hUo : IsOpen U := isOpen_of_mem_countableBasis hU
    have hEm : MeasurableSet E := by
      refine IsClosed.measurableSet ?_
      simp only [hE, ofPred_forall]
      exact isClosed_biInter fun s _ => hUo.isClosed_compl.preimage (continuous_const_smul s)
    have hS : S ⊆ ((aeStabilizer m E : Subgroup G) : Set G) := fun s hs => by
      change (s • ·) ⁻¹' E =ᵐ[m] E
      refine (ae_eq_of_subset_of_measure_ge (show E ⊆ (s • ·) ⁻¹' E from fun x hx t ht => ?_) ?_
        hEm.nullMeasurableSet
        (measure_ne_top _ _)).symm
      · change t • s • x ∉ U
        rw [← mul_smul]
        exact hx _ (hmul t ht s hs)
      · exact ((measurePreserving_smul s m).measure_preimage hEm.nullMeasurableSet).le
    have hall : ∀ g : G, (g • ·) ⁻¹' E =ᵐ[m] E := fun g => by
      have hle : Subgroup.closure (S ∪ B) ≤ aeStabilizer m E := by
        rw [Subgroup.closure_le]
        rintro b (hb | hb)
        · exact hS hb
        · exact mem_aeStabilizer_of_conj_tendsto_one hEm fun V hV =>
            (hB b hb V hV).imp fun h hh => ⟨(Subgroup.closure_le _).2 hS hh.1, hh.2⟩
      exact hle (hgen ▸ Subgroup.mem_top g)
    obtain ⟨u, hu⟩ := nonempty_of_mem_countableBasis hU
    obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable (fun g : G => (g • ·) ⁻¹' U)
      fun g => hUo.preimage (continuous_const_smul g)
    have huniv : ⋃ g ∈ T, (g • ·) ⁻¹' U = univ := hT.trans <| eq_univ_of_forall fun x => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x u
      exact mem_iUnion.2 ⟨g, show g • x ∈ U from hg ▸ hu⟩
    refine measure_mono_null (fun x hx => ?_) ((measure_biUnion_null_iff hTc).2
      fun g _ => ae_eq_set.1 (hall g) |>.2)
    obtain ⟨g, hg, hgx⟩ := mem_iUnion₂.1 (huniv ▸ mem_univ x)
    refine mem_iUnion₂.2 ⟨g, hg, hx, fun hgE => ?_⟩
    exact hgE 1 h1 (by rwa [one_smul])
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_)
    ((measure_biUnion_null_iff (countable_countableBasis X)).2 key)
  rw [mem_ofPred_eq, (isBasis_countableBasis X).dense_iff] at hx
  simp only [not_forall] at hx
  obtain ⟨U, hU, -, hne⟩ := hx
  exact mem_iUnion₂.2 ⟨U, hU, fun s hs hsU => hne ⟨s • x, hsU, s, hs, rfl⟩⟩

end Action

section Cosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
  [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]

/-- On a coset space, a set that is null for a non-zero σ-finite invariant measure is null for
every σ-finite invariant measure. -/
theorem absolutelyContinuous_of_smulInvariant (m ν : Measure (G ⧸ Γ)) [SigmaFinite m]
    [SigmaFinite ν] [SMulInvariantMeasure G (G ⧸ Γ) m] [SMulInvariantMeasure G (G ⧸ Γ) ν]
    (hm : m ≠ 0) : ν ≪ m := by
  let K : PositiveCompacts G := Classical.arbitrary _
  let μ := Measure.haarMeasure K
  have hμ : μ univ ≠ 0 := NeZero.ne' (μ univ) |>.symm
  refine Measure.AbsolutelyContinuous.mk fun E hE hm0 => ?_
  have hA : MeasurableSet ((fun p : G × (G ⧸ Γ) => p.1 • p.2) ⁻¹' E) :=
    (continuous_smul (M := G) (X := G ⧸ Γ)).measurable hE
  have key : ∀ (l : Measure (G ⧸ Γ)) [SigmaFinite l] [SMulInvariantMeasure G (G ⧸ Γ) l],
      μ univ * l E = ∫⁻ x, μ ((fun g : G => g • x) ⁻¹' E) ∂l := by
    intro l _ _
    calc μ univ * l E = ∫⁻ _g : G, l E ∂μ := by rw [lintegral_const, mul_comm]
      _ = ∫⁻ g : G, l ((g • ·) ⁻¹' E) ∂μ := by simp only [measure_preimage_smul]
      _ = (μ.prod l) ((fun p : G × (G ⧸ Γ) => p.1 • p.2) ⁻¹' E) :=
          (Measure.prod_apply hA).symm
      _ = ∫⁻ x, μ ((fun g : G => g • x) ⁻¹' E) ∂l := Measure.prod_apply_symm hA
  have h0 : ∀ h : G, μ ((fun g : G => g • (h : G ⧸ Γ)) ⁻¹' E) = 0 ↔
      μ (((↑) : G → G ⧸ Γ) ⁻¹' E) = 0 := fun h => by
    rw [show (fun g : G => g • (h : G ⧸ Γ)) ⁻¹' E =
      (fun g : G => g * h) ⁻¹' (((↑) : G → G ⧸ Γ) ⁻¹' E) from rfl]
    exact measure_mul_right_null μ h
  have hmx := key m
  have hmeas : Measurable fun x : G ⧸ Γ => μ ((fun g : G => g • x) ⁻¹' E) :=
    measurable_measure_prodMk_right hA
  rw [hm0, mul_zero, eq_comm, lintegral_eq_zero_iff hmeas] at hmx
  have : NeZero m := ⟨hm⟩
  obtain ⟨x, hx⟩ := hmx.exists
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  have hπ := (h0 h).1 hx
  have hν := key ν
  rw [show (fun x : G ⧸ Γ => μ ((fun g : G => g • x) ⁻¹' E)) = 0 from funext fun x => by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    exact (h0 k).2 hπ, lintegral_zero_fun, mul_eq_zero] at hν
  exact hν.resolve_left hμ

/-- **Density of contracting semi-orbits.** Let `G / Γ` carry a non-zero finite invariant measure,
let `a` be a one-parameter group on the positive reals and let the group be generated by its image
together with continuous one-parameter groups `b i` that one-parameter groups with the same image
as `a` contract. Then, for every σ-finite invariant measure, almost every set
`{a t | 0 < t ≤ 1} x Γ` is dense in `G`. -/
theorem ae_dense_contractingOrbit [T2Space G] [DiscreteTopology Γ]
    (m : Measure (G ⧸ Γ)) [IsFiniteMeasure m] [SMulInvariantMeasure G (G ⧸ Γ) m] (hm : m ≠ 0)
    (ν : Measure (G ⧸ Γ)) [SigmaFinite ν] [SMulInvariantMeasure G (G ⧸ Γ) ν]
    (a : ℝ → G) (ha : ∀ t t', 0 < t → 0 < t' → a (t * t') = a t * a t')
    {I : Type*} (b α : I → ℝ → G) (hb : ∀ i, ContinuousAt (b i) 0) (hb0 : ∀ i, b i 0 = 1)
    (hα : ∀ i t, 0 < t → α i t ∈ a '' Ioi 0)
    (hconj : ∀ i s t, 0 < t → α i t * b i s * (α i t)⁻¹ = b i (t * s))
    (hgen : Subgroup.closure (a '' Ioi 0 ∪ ⋃ i, range (b i)) = ⊤) :
    ∀ᵐ x ∂ν, Dense {g : G | ∃ t ∈ Ioc (0 : ℝ) 1, ∃ k : G, (k : G ⧸ Γ) = x ∧
      ∃ γ ∈ Γ, g = a t * k * γ} := by
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have ha1 : a 1 = 1 := by simpa using (ha 1 1 one_pos one_pos)
  have hS : Subgroup.closure (a '' Ioc 0 1) = Subgroup.closure (a '' Ioi 0) := by
    refine le_antisymm (Subgroup.closure_mono (image_mono Ioc_subset_Ioi_self))
      ((Subgroup.closure_le _).2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t 1 with h | h
    · exact Subgroup.subset_closure ⟨t, ⟨ht, h⟩, rfl⟩
    · have h2 : a t = (a t⁻¹)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← ha t t⁻¹ ht (inv_pos.2 ht), mul_inv_cancel₀ (ne_of_gt ht), ha1]
      rw [h2]
      exact inv_mem (Subgroup.subset_closure ⟨_, ⟨inv_pos.2 ht, inv_le_one_of_one_le₀ h.le⟩, rfl⟩)
  have hd : ∀ᵐ x ∂m, Dense ((· • x) '' (a '' Ioc (0 : ℝ) 1)) := by
    refine ae_dense_semiOrbit (B := ⋃ i, range (b i)) ⟨1, ⟨one_pos, le_rfl⟩, ha1⟩ ?_ ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
      exact ⟨t * t', ⟨mul_pos ht.1 ht'.1, mul_le_one₀ ht.2 ht'.1.le ht'.2⟩, ha t t' ht.1 ht'.1⟩
    · rw [Subgroup.closure_union, hS, ← Subgroup.closure_union, hgen]
    · rintro _ ⟨_, ⟨i, rfl⟩, s, rfl⟩ V hV
      have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), b i (t * s) ∈ V := by
        refine nhdsWithin_le_nhds ((ContinuousAt.comp (g := b i) ?_
          (continuousAt_id.mul continuousAt_const)).preimage_mem_nhds ?_)
        · simpa using hb i
        · simpa [hb0 i] using hV
      obtain ⟨t, ht, htV⟩ := (eventually_mem_nhdsWithin.and hc).exists
      refine ⟨α i t, hS ▸ Subgroup.subset_closure (hα i t ht), ?_⟩
      rwa [hconj i s t ht]
  refine (absolutelyContinuous_of_smulInvariant m ν hm).ae_le ?_
  filter_upwards [hd] with x hx
  refine (hx.preimage QuotientGroup.isOpenMap_coe).mono ?_
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  rintro g ⟨_, ⟨t, ht, rfl⟩, hg⟩
  exact ⟨t, ht, k, rfl, (a t * k)⁻¹ * g, QuotientGroup.eq.1 hg, by group⟩

end Cosets

end MeasureTheory
