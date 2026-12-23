import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Classes

/-!
# Patches are open in their parts

An immersion of an open set of the space of the parameters of the points into a fibrewise
submanifold of the same dimension covers a neighbourhood in it of each of its points.  So the
coordinates of a part with a patch are local homeomorphisms, and with properness over the box the
coordinates of its points form a relatively closed part of the model region.

## Main results

* `CobordismLow.Sites.eventually_exists_of_immersion`: immersions cover neighbourhoods.
* `CobordismLow.Sites.IsPatchOf.eventually_exists`: patches cover neighbourhoods.
* `CobordismLow.Sites.IsPatchOf.isCompact_inter`: properness in coordinates.
-/

open Set Filter Function Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.Sites

universe u

/-- The derivative of a map with values in a finite-dimensional subspace has values in it. -/
theorem _root_.Submodule.hasFDerivAt_mem {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Submodule ℝ E)
    {f : V → E} {A : V →L[ℝ] E} {x : V} (hf : HasFDerivAt f A x) (h : ∀ᶠ y in 𝓝 x, f y ∈ L)
    (v : V) : A v ∈ L := by
  obtain ⟨π₀, hπ₀⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  let π : E →L[ℝ] L := π₀.toContinuousLinearMap
  have heq : (fun y ↦ L.subtypeL (π (f y))) =ᶠ[𝓝 x] f := h.mono fun y hy ↦
    show ((π ((⟨f y, hy⟩ : L) : E) : L) : E) = f y from
      congrArg Subtype.val (DFunLike.congr_fun hπ₀ ⟨f y, hy⟩)
  rw [hf.unique (((L.subtypeL.comp π).hasFDerivAt.comp x hf).congr_of_eventuallyEq heq.symm)]
  exact (π (A v)).2

/-- An immersion into a fibrewise submanifold of the same dimension covers a neighbourhood in it
of each of its points. -/
theorem eventually_exists_of_immersion {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)} (hS : IsFibrewiseSubmanifold d S)
    (hd : Module.finrank ℝ V = d) {O : Set (V × P)} (hO : IsOpen O) {ψ : V × P → E}
    (hψ : IsSmoothAlongFibres ψ O) (hmem : ∀ q ∈ O, (ψ q, q.2) ∈ S) {q₀ : V × P} (hq₀ : q₀ ∈ O)
    (hinj : Injective (fibreDeriv ψ q₀)) {O' : Set (V × P)} (hO' : O' ∈ 𝓝 q₀) :
    ∀ᶠ x in 𝓝 (ψ q₀, q₀.2), x ∈ S → ∃ v, (v, x.2) ∈ O' ∧ ψ (v, x.2) = x.1 := by
  obtain ⟨Φ, L, hΦp, hL, hfst, hΦs, hΦs', hLmem⟩ := hS _ (hmem q₀ hq₀)
  have hc : ContinuousOn (fun q ↦ (ψ q, q.2)) O :=
    hψ.continuousOn.prodMk continuous_snd.continuousOn
  set O₁ : Set (V × P) := O ∩ (fun q ↦ (ψ q, q.2)) ⁻¹' Φ.source
  have hO₁ : IsOpen O₁ := hc.isOpen_inter_preimage hO Φ.open_source
  have hq₁ : q₀ ∈ O₁ := ⟨hq₀, hΦp⟩
  obtain ⟨π₀, hπ₀⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  let π : E →L[ℝ] L := π₀.toContinuousLinearMap
  have hπ : ∀ x : L, π (x : E) = x := fun x ↦ DFunLike.congr_fun hπ₀ x
  have hΦψ : IsSmoothAlongFibres (fun q ↦ (Φ (ψ q, q.2)).1) O₁ :=
    hΦs.comp (hψ.mono inter_subset_left) hO₁ Φ.open_source fun q hq ↦ hq.2
  have hh : IsSmoothAlongFibres (fun q ↦ π (Φ (ψ q, q.2)).1) O₁ := hΦψ.comp_left π
  -- the derivative in the chart
  set A := fibreDeriv (fun q ↦ (Φ (ψ q, q.2)).1) q₀
  have hAi : Injective A := by
    have hback : HasFDerivAt (fun e ↦ (Φ.symm (e, q₀.2)).1)
        (fibreDeriv (fun q ↦ (Φ.symm q).1) ((Φ (ψ q₀, q₀.2)).1, q₀.2))
        (Φ (ψ q₀, q₀.2)).1 :=
      hΦs'.hasFDerivAt (q := ((Φ (ψ q₀, q₀.2)).1, q₀.2)) (by
        rw [show ((Φ (ψ q₀, q₀.2)).1, q₀.2) = Φ (ψ q₀, q₀.2) from
          Prod.ext rfl (hfst _ hΦp).symm]
        exact Φ.map_source hΦp)
    have heq : (fun e ↦ (Φ.symm ((Φ (ψ (e, q₀.2), q₀.2)).1, q₀.2)).1) =ᶠ[𝓝 q₀.1]
        fun e ↦ ψ (e, q₀.2) := by
      filter_upwards [(hO₁.preimage (Continuous.prodMk_left q₀.2)).mem_nhds hq₁] with e he
      rw [show ((Φ (ψ (e, q₀.2), q₀.2)).1, q₀.2) = Φ (ψ (e, q₀.2), q₀.2) from
        Prod.ext rfl (hfst _ he.2).symm, Φ.left_inv he.2]
    have hcomp := (hback.comp q₀.1 (hΦψ.hasFDerivAt hq₁)).congr_of_eventuallyEq heq.symm
    intro v w hvw
    refine hinj ?_
    rw [show fibreDeriv ψ q₀ = _ from hcomp.fderiv]
    exact congrArg (fibreDeriv (fun q ↦ (Φ.symm q).1) ((Φ (ψ q₀, q₀.2)).1, q₀.2)) hvw
  have hAL : ∀ v, A v ∈ L := fun v ↦ by
    refine L.hasFDerivAt_mem (hΦψ.hasFDerivAt hq₁) ?_ v
    filter_upwards [(hO₁.preimage (Continuous.prodMk_left q₀.2)).mem_nhds hq₁] with e he
    exact (hLmem _ he.2).1 (hmem _ he.1)
  have hfd : fibreDeriv (fun q ↦ π (Φ (ψ q, q.2)).1) q₀ = π.comp A :=
    (π.hasFDerivAt.comp q₀.1 (hΦψ.hasFDerivAt hq₁)).fderiv
  have hBi : Injective (π.comp A) := fun v w hvw ↦ hAi <| by
    have h := congrArg Subtype.val hvw
    have h₁ : ∀ u, ((π (A u) : L) : E) = A u := fun u ↦ congrArg Subtype.val (hπ ⟨A u, hAL u⟩)
    simpa only [ContinuousLinearMap.comp_apply, h₁] using h
  let B : V ≃L[ℝ] L := (LinearEquiv.ofInjectiveOfFinrankEq (π.comp A).toLinearMap hBi
    (hd.trans hL.symm)).toContinuousLinearEquiv
  obtain ⟨G, hG₀, hGU, hGeq, -⟩ := hh.exists_openPartialHomeomorph hO₁ hq₁ B
    (by rw [hfd]; exact ContinuousLinearMap.ext fun v ↦ rfl)
  -- the image of the neighbourhood
  obtain ⟨O₂, hO₂, hO₂o, hq₂⟩ := mem_nhds_iff.1 hO'
  have himg : IsOpen (G '' (G.source ∩ O₂)) :=
    G.isOpen_image_of_subset_source (G.open_source.inter hO₂o) inter_subset_left
  have hk : ContinuousAt (fun x : E × P ↦ (π (Φ x).1, x.2)) (ψ q₀, q₀.2) :=
    (π.continuous.continuousAt.comp ((Φ.continuousAt hΦp).fst)).prodMk continuousAt_snd
  have hk₀ : (π (Φ (ψ q₀, q₀.2)).1, q₀.2) ∈ G '' (G.source ∩ O₂) :=
    ⟨q₀, ⟨hG₀, hq₂⟩, hGeq q₀ hG₀⟩
  filter_upwards [Φ.open_source.mem_nhds hΦp, hk.preimage_mem_nhds (himg.mem_nhds hk₀)]
    with x hxΦ hx hxS
  obtain ⟨q, ⟨hqG, hqO⟩, hq⟩ := hx
  rw [hGeq q hqG] at hq
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hq
  obtain ⟨v, s⟩ := q
  change s = x.2 at e₂
  subst e₂
  have hqU := hGU hqG
  have h₁ : (Φ (ψ (v, x.2), x.2)).1 = (Φ x).1 := by
    have ha := congrArg Subtype.val (hπ ⟨_, (hLmem _ hqU.2).1 (hmem _ hqU.1)⟩)
    have hb := congrArg Subtype.val (hπ ⟨_, (hLmem _ hxΦ).1 hxS⟩)
    exact ha.symm.trans ((congrArg Subtype.val e₁).trans hb)
  exact ⟨v, hO₂ hqO, congrArg Prod.fst (Φ.injOn hqU.2 hxΦ
    (Prod.ext h₁ ((hfst _ hqU.2).trans (hfst _ hxΦ).symm)))⟩

variable {N l : ℕ} {k : Fin 2 → ℕ} {I : IntervalGrid k l} {M : Set (Point 2 l)}
  {dom : Set ((Fin 2 → ℝ) × TopologicalSimplex l)}
  {φ : (Fin 2 → ℝ) × TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)}


/-- A patch covers a neighbourhood of each of its points in the whole family. -/
theorem IsPatchOf.eventually_exists (h : IsPatchOf M univ dom φ) (hM : IsBordismFamily I M)
    {q₀ : (Fin 2 → ℝ) × TopologicalSimplex l} (hq₀ : q₀ ∈ dom)
    {O' : Set ((Fin 2 → ℝ) × TopologicalSimplex l)} (hO' : O' ∈ 𝓝 q₀) :
    ∀ᶠ p in 𝓝 (inclPoint N (φ q₀, q₀.2)), p ∈ M →
      ∃ q ∈ O' ∩ dom, inclPoint N (φ q, q.2) = p := by
  obtain ⟨N₀, hN₀⟩ := hM.exists_chart_le
  obtain ⟨hz, hfam⟩ := hN₀ (max N₀ N) (le_max_left _ _)
  set ι : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin (max N₀ N) → ℝ) × (Fin 2 → ℝ) :=
    (projLinear 2 (max N₀ N)).comp (inclLinear 2 N)
  have hincl : ∀ v s, inclPoint (max N₀ N) (ι v, s) = (inclPoint N (v, s) : Point 2 l) :=
    fun v s ↦ by
      have : ∀ j, max N₀ N ≤ j → (inclPoint N (v, s) : Point 2 l).1.1 j = 0 := fun j hj ↦ by
        simp [inclPoint, not_lt.2 ((le_max_right N₀ N).trans hj)]
      have e := inclPoint_projLinear this
      rw [inclPoint_eq (q := (v, s))] at e ⊢
      exact e
  have hιinj : Injective ι := fun v w e ↦ by
    have := congrArg (fun x ↦ inclPoint (max N₀ N) (x, q₀.2)) e
    simp only [hincl] at this
    exact congrArg Prod.fst (inclPoint_injective this)
  have hmem : ∀ q ∈ dom, inclPoint N (φ q, q.2) ∈ M := fun q hq ↦ by
    have : inclPoint N (φ q, q.2) ∈ univ ∩ M := h.image_eq ▸ ⟨q, hq, rfl⟩
    exact this.2
  have hd : fibreDeriv (fun q ↦ ι (φ q)) q₀ = ι.comp (fibreDeriv φ q₀) :=
    (ι.hasFDerivAt.comp q₀.1 (h.smooth.hasFDerivAt hq₀)).fderiv
  have hev := eventually_exists_of_immersion hfam (Module.finrank_fin_fun ℝ) h.isOpen
    (h.smooth.comp_left ι) (fun q hq ↦ by
      show inclPoint (max N₀ N) (ι (φ q), q.2) ∈ M
      rw [hincl]
      exact hmem q hq) hq₀ (by rw [hd]; exact hιinj.comp (h.injective_fibreDeriv q₀ hq₀))
      (inter_mem hO' (h.isOpen.mem_nhds hq₀))
  have hπ : Continuous fun p : Point 2 l ↦ (projLinear 2 (max N₀ N) p.1, p.2) := by fun_prop
  have e₀ : (projLinear 2 (max N₀ N) (inclPoint N (φ q₀, q₀.2)).1,
      (inclPoint N (φ q₀, q₀.2)).2) = (ι (φ q₀), q₀.2) := by
    rw [inclPoint_eq]
    rfl
  rw [← e₀] at hev
  filter_upwards [hπ.continuousAt.eventually hev] with p hp hpM
  have hpS : inclPoint (max N₀ N) (projLinear 2 (max N₀ N) p.1, p.2) = p :=
    inclPoint_projLinear (hz p hpM)
  obtain ⟨v, hv, he⟩ := hp (by show inclPoint _ _ ∈ M; rwa [hpS])
  refine ⟨(v, p.2), hv, ?_⟩
  rw [← hincl, show (ι (φ (v, p.2))) = _ from he]
  exact hpS

/-- The coordinates of the points with times in a compact part of the box form a compact set. -/
theorem IsPatchOf.isCompact_inter (h : IsPatchOf M univ dom φ) (hM : IsBordismFamily I M)
    {K : Set ((Fin 2 → ℝ) × TopologicalSimplex l)} (hK : IsCompact K) (hKI : K ⊆ I.box) :
    IsCompact {q | q ∈ dom ∧ ((φ q).2, q.2) ∈ K} := by
  have hC : IsCompact (M ∩ timeParam ⁻¹' K) := hM.proper K hK hKI
  have himage : ∀ p : ↥(M ∩ timeParam ⁻¹' K), ∃ q ∈ dom, inclPoint N (φ q, q.2) = p.1 := fun p ↦ by
    have : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := h.image_eq ▸ ⟨trivial, p.2.1⟩
    exact this
  choose f hfd hf using himage
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun p ↦ tendsto_def.2 fun O' hO' ↦ by
    have hev := h.eventually_exists hM (hfd p) hO'
    rw [hf p] at hev
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with z hz
    obtain ⟨q, hq, hqz⟩ := hz z.2.1
    have he := inclPoint_injective (hqz.trans (hf z).symm)
    rw [mem_preimage, ← h.injOn hq.2 (hfd z) he]
    exact hq.1
  have : CompactSpace ↥(M ∩ timeParam ⁻¹' K) := isCompact_iff_compactSpace.1 hC
  convert isCompact_range hcont using 1
  ext q
  refine ⟨fun hq ↦ ?_, ?_⟩
  · have hqM : inclPoint N (φ q, q.2) ∈ M ∩ timeParam ⁻¹' K :=
      ⟨(h.image_eq ▸ (⟨q, hq.1, rfl⟩ : inclPoint N (φ q, q.2) ∈ _ '' dom) :
        inclPoint N (φ q, q.2) ∈ univ ∩ M).2, hq.2⟩
    exact ⟨⟨_, hqM⟩, h.injOn (hfd _) hq.1 (inclPoint_injective (hf ⟨_, hqM⟩))⟩
  · rintro ⟨p, rfl⟩
    have hpK : timeParam p.1 ∈ K := p.2.2
    rw [← hf p] at hpK
    exact ⟨hfd p, hpK⟩

end CobordismLow.Sites
