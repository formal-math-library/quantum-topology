import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Patch
import Canon.CobordismLow.Structured.Proofs.Continuous.Retraction

/-!
# Patches at one parameter extend to the parameters near it

A parametrisation of an open part of one member of a fibrewise submanifold, followed by a
retraction onto the submanifold, parametrises an open part of all the members near a compact set
of its points.  So a patch of one member carries a patch of the family, with the same coordinates
at that parameter.

## Main results

* `CobordismLow.Sites.exists_immersion_extension`: the extended parametrisation.
* `CobordismLow.Sites.exists_isPatchOf_of_immersion`: parametrisations are patches.
* `CobordismLow.Sites.exists_compact_preimage`: compact sets of covered points come from compact
  sets of coordinates.
-/

open Set Filter Function Canon Canon.Bordism
open scoped ContDiff Topology

namespace CobordismLow.Sites

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Type} {d : ℕ} {S : Set (E × P)}

/-- A map smooth along fibres is injective near each point at which it is an immersion. -/
theorem exists_injOn_nhds [TopologicalSpace P] {Φ : V × P → E} {O : Set (V × P)} (hO : IsOpen O)
    (hΦ : IsSmoothAlongFibres Φ O) {q : V × P} (hq : q ∈ O)
    (hinj : Injective (fibreDeriv Φ q)) :
    ∃ U ∈ 𝓝 q, InjOn (fun q ↦ (Φ q, q.2)) U := by
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
    (fibreDeriv Φ q).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  let π : E →L[ℝ] V := π₀.toContinuousLinearMap
  have hd : fibreDeriv (fun q ↦ π (Φ q)) q = π.comp (fibreDeriv Φ q) :=
    (π.hasFDerivAt.comp q.1 (hΦ.hasFDerivAt hq)).fderiv
  obtain ⟨G, hqG, -, hG, -⟩ := (hΦ.comp_left π).exists_openPartialHomeomorph hO hq
    (ContinuousLinearEquiv.refl ℝ V) (by
      rw [hd]
      exact ContinuousLinearMap.ext fun v ↦ (DFunLike.congr_fun hπ₀ v).symm)
  refine ⟨G.source, G.open_source.mem_nhds hqG, fun a ha b hb hab ↦ G.injOn ha hb ?_⟩
  rw [hG a ha, hG b hb]
  exact Prod.ext (congrArg π (Prod.ext_iff.1 hab).1) (Prod.ext_iff.1 hab).2

/-- A parametrisation of a part of one member extends to the members near it, near a compact set
of its coordinates. -/
theorem exists_immersion_extension [MetricSpace P] (hS : IsFibrewiseSubmanifold d S) {x : P}
    {dom₀ : Set V} (hdom₀ : IsOpen dom₀) {φ₀ : V → E} (hφ₀ : ContDiffOn ℝ ∞ φ₀ dom₀)
    (hmem : ∀ u ∈ dom₀, (φ₀ u, x) ∈ S) (hinj : InjOn φ₀ dom₀)
    (himm : ∀ u ∈ dom₀, Injective (fderiv ℝ φ₀ u)) {K : Set V} (hK : IsCompact K)
    (hK₀ : K ⊆ dom₀) :
    ∃ (O : Set (V × P)) (Φ : V × P → E), IsOpen O ∧ K ×ˢ {x} ⊆ O ∧
      IsSmoothAlongFibres Φ O ∧ InjOn (fun q ↦ (Φ q, q.2)) O ∧
      (∀ q ∈ O, Injective (fibreDeriv Φ q)) ∧ (∀ q ∈ O, (Φ q, q.2) ∈ S) ∧
      ∀ u, (u, x) ∈ O → u ∈ dom₀ ∧ Φ (u, x) = φ₀ u := by
  have hKS : (fun u ↦ (φ₀ u, x)) '' K ⊆ S := image_subset_iff.2 fun u hu ↦ hmem u (hK₀ hu)
  have hKc : IsCompact ((fun u ↦ (φ₀ u, x)) '' K) := hK.image_of_continuousOn
    ((hφ₀.continuousOn.mono hK₀).prodMk continuousOn_const)
  obtain ⟨U, r, hr, -, hKU, -⟩ := exists_retraction_extend hS hKc hKS isOpen_univ (subset_univ _)
    (U := ∅) (r := fun z ↦ z.1) ⟨isOpen_empty,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  obtain ⟨hU, hrs, hrS, hrid⟩ := id hr
  set Φ : V × P → E := fun q ↦ r (φ₀ q.1, q.2)
  set O₀ : Set (V × P) := dom₀ ×ˢ univ ∩ (fun q ↦ (φ₀ q.1, q.2)) ⁻¹' U
  have hO₀ : IsOpen O₀ :=
    ((hφ₀.continuousOn.comp continuous_fst.continuousOn fun q hq ↦ hq.1).prodMk
      continuous_snd.continuousOn).isOpen_inter_preimage (hdom₀.prod isOpen_univ) hU
  have hΦ : IsSmoothAlongFibres Φ O₀ :=
    hrs.comp (IsSmoothAlongFibres.of_contDiffOn_fst hdom₀ hφ₀ fun q hq ↦ hq.1.1) hO₀ hU
      fun q hq ↦ hq.2
  have hΦx : ∀ u, (u, x) ∈ O₀ → Φ (u, x) = φ₀ u := fun u hu ↦ hrid _ hu.2 (hmem u hu.1.1)
  have hK' : K ×ˢ {x} ⊆ O₀ := by
    rintro ⟨u, s⟩ ⟨hu, rfl⟩
    exact ⟨⟨hK₀ hu, trivial⟩, hKU ⟨u, hu, rfl⟩⟩
  set O₁ : Set (V × P) := O₀ ∩ fibreDeriv Φ ⁻¹' {L | Injective L}
  have hO₁ : IsOpen O₁ :=
    (hΦ.fibreDeriv hO₀).continuousOn.isOpen_inter_preimage hO₀
      ContinuousLinearMap.isOpen_injective
  have hK₁ : K ×ˢ {x} ⊆ O₁ := by
    rintro ⟨u, s⟩ ⟨hu, hs⟩
    obtain rfl : s = x := hs
    refine ⟨hK' ⟨hu, rfl⟩, ?_⟩
    show Injective (fderiv ℝ (fun e ↦ Φ (e, s)) u)
    rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem
      ((hO₀.preimage (Continuous.prodMk_left s)).mem_nhds (hK' ⟨hu, rfl⟩)) hΦx)]
    exact himm u (hK₀ hu)
  obtain ⟨T, hT, hKT, hTinj⟩ := Set.InjOn.exists_isOpen_superset
    (f := fun q ↦ (Φ q, q.2)) (s := K ×ˢ {x}) (fun a ha b hb hab ↦ by
      obtain ⟨u, s⟩ := a
      obtain ⟨v, t⟩ := b
      obtain ⟨hu, hs⟩ := ha
      obtain ⟨hv, ht⟩ := hb
      obtain rfl : s = x := hs
      obtain rfl : t = s := ht
      have h : Φ (u, t) = Φ (v, t) := (Prod.ext_iff.1 hab).1
      rw [hΦx u (hK' ⟨hu, rfl⟩), hΦx v (hK' ⟨hv, rfl⟩)] at h
      exact Prod.ext (hinj (hK₀ hu) (hK₀ hv) h) rfl)
    (hK.prod isCompact_singleton)
    (fun q hq ↦ ((hΦ.continuousOn.continuousAt (hO₀.mem_nhds (hK' hq))).prodMk
      continuousAt_snd))
    fun q hq ↦ exists_injOn_nhds hO₀ hΦ (hK' hq) (hK₁ hq).2
  exact ⟨O₁ ∩ T, Φ, hO₁.inter hT, fun q hq ↦ ⟨hK₁ hq, hKT hq⟩,
    hΦ.mono fun q hq ↦ hq.1.1, hTinj.mono inter_subset_right, fun q hq ↦ hq.1.2,
    fun q hq ↦ (hrS _ hq.1.1.2).1, fun u hu ↦ ⟨hu.1.1.1.1, hΦx u hu.1.1⟩⟩

variable {l N : ℕ} {M : Set (Point 2 l)}
  {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)}

/-- An injective parametrisation of points of a family is a patch of an open part. -/
theorem exists_isPatchOf_of_immersion (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hS : IsFibrewiseSubmanifold 2 (inclPoint N ⁻¹' M)) (hdom : IsOpen dom)
    (hφ : IsSmoothAlongFibres φ dom) (hinj : InjOn (fun q ↦ (φ q, q.2)) dom)
    (himm : ∀ q ∈ dom, Injective (fibreDeriv φ q))
    (hmem : ∀ q ∈ dom, inclPoint N (φ q, q.2) ∈ M) :
    ∃ W, IsOpen W ∧ IsPatchOf M W dom φ := by
  have hπ : Continuous fun p : Point 2 l ↦ (projLinear 2 N p.1, p.2) := by fun_prop
  set I := (fun q ↦ inclPoint N (φ q, q.2)) '' dom
  refine ⟨interior (I ∪ Mᶜ), isOpen_interior, hdom, hφ, hinj, himm, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, hmem q hq⟩
    have hev := eventually_exists_of_immersion hS (Module.finrank_fin_fun ℝ) hdom hφ hmem hq
      (himm q hq) (hdom.mem_nhds hq)
    have e : (projLinear 2 N (inclPoint N (φ q, q.2)).1, (inclPoint N (φ q, q.2)).2) =
        (φ q, q.2) := by
      rw [inclPoint_eq]
      exact Prod.ext (projLinear_inclLinear _) rfl
    rw [← e] at hev
    filter_upwards [hπ.continuousAt.eventually hev] with p hp
    by_cases hpM : p ∈ M
    · have hpe := inclPoint_projLinear (hN p hpM)
      obtain ⟨v, hv, hve⟩ := hp (by show inclPoint N _ ∈ M; rwa [hpe])
      exact Or.inl ⟨(v, p.2), hv, by simp only [hve]; exact hpe⟩
    · exact Or.inr hpM
  · rintro p ⟨hp, hpM⟩
    exact (interior_subset hp).resolve_right fun h ↦ h hpM

/-- A compact set of points of one member covered by a parametrisation comes from a compact set
of coordinates. -/
theorem exists_compact_preimage [TopologicalSpace P] (hS : IsFibrewiseSubmanifold d S) {x : P}
    (hd : Module.finrank ℝ V = d) {dom₀ : Set V} (hdom₀ : IsOpen dom₀) {φ₀ : V → E}
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ dom₀) (hmem : ∀ u ∈ dom₀, (φ₀ u, x) ∈ S)
    (himm : ∀ u ∈ dom₀, Injective (fderiv ℝ φ₀ u)) {K : Set E} (hK : IsCompact K)
    (hKS : ∀ e ∈ K, (e, x) ∈ S) (hK₀ : K ⊆ φ₀ '' dom₀) :
    ∃ C, IsCompact C ∧ C ⊆ dom₀ ∧ K ⊆ φ₀ '' C := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hS₀ := hS.preimage (f := fun _ : Unit ↦ x) continuous_const
  suffices ∃ C, IsCompact C ∧ C ⊆ dom₀ ∧ ∀ e ∈ K, (e, x) ∈ S → e ∈ φ₀ '' C by
    obtain ⟨C, hC, hC₀, hKC⟩ := this
    exact ⟨C, hC, hC₀, fun e he ↦ hKC e he (hKS e he)⟩
  refine hK.induction_on (p := fun s ↦ ∃ C, IsCompact C ∧ C ⊆ dom₀ ∧
    ∀ e ∈ s, (e, x) ∈ S → e ∈ φ₀ '' C) ⟨∅, isCompact_empty, empty_subset _, by simp⟩
    (fun s t hst ⟨C, hC, hC₀, hs⟩ ↦ ⟨C, hC, hC₀, fun e he ↦ hs e (hst he)⟩)
    (fun s t ⟨C, hC, hC₀, hs⟩ ⟨C', hC', hC₀', ht⟩ ↦ ⟨C ∪ C', hC.union hC', union_subset hC₀ hC₀',
      fun e he heS ↦ ?_⟩) fun e he ↦ ?_
  · rw [image_union]
    exact he.imp (hs e · heS) (ht e · heS)
  obtain ⟨u, hu, rfl⟩ := hK₀ he
  obtain ⟨C, hC, hCu, hC₀⟩ := exists_compact_subset hdom₀ hu
  have hev := eventually_exists_of_immersion (V := V) hS₀ hd
    (O := dom₀ ×ˢ univ) (hdom₀.prod isOpen_univ)
    (ψ := fun q : V × Unit ↦ φ₀ q.1)
    (IsSmoothAlongFibres.of_contDiffOn_fst hdom₀ hφ₀ fun q hq ↦ hq.1)
    (fun q hq ↦ hmem q.1 hq.1) (q₀ := (u, Unit.unit)) ⟨hu, trivial⟩
    (show Injective (fderiv ℝ φ₀ u) from himm u hu)
    (O' := interior C ×ˢ univ) ((isOpen_interior.prod isOpen_univ).mem_nhds ⟨hCu, trivial⟩)
  refine ⟨{e' | (e', x) ∈ S → e' ∈ φ₀ '' C}, mem_nhdsWithin_of_mem_nhds ?_,
    C, hC, hC₀, fun e' he' ↦ he'⟩
  filter_upwards [(Continuous.prodMk_left Unit.unit).continuousAt.eventually hev] with e' he' hS'
  obtain ⟨v, hv, hve⟩ := he' hS'
  exact ⟨v, interior_subset hv.1, hve⟩

end CobordismLow.Sites
