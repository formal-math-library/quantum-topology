import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidHomology
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.UniformSpace.DiscreteUniformity

open Filter Topology UniformSpace

noncomputable section

namespace InjectionMonoid.BridgeCompletedLimit

/-- `ℤ[[M]] ≅ lim_n ℤM/I_n` as abelian groups, compatibly with `ℤM → ℤ[[M]]`: an injective
additive map to `∏_n ℤM/I_n` that sends `a` to its classes and whose image is the compatible
families (those `s` with `s_n` the class of any lift of `s_{n+1}`).
Catalogue: ht-def-completed-monoid-ring-of-the-injection-monoid. -/
theorem completedMonoidRing_limit :
    ∃ Φ : CompletedMonoidRing →+ (∀ n : ℕ, MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n),
      Function.Injective Φ ∧
      (∀ (a : MonoidAlgebra ℤ InjectionMonoid) (n : ℕ),
        Φ (Completion.coeRingHom (α := FilteredMonoidRing) a) n = Submodule.Quotient.mk a) ∧
      ∀ s : ∀ n : ℕ, MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n,
        s ∈ Set.range Φ ↔
          ∀ (n : ℕ) (a : MonoidAlgebra ℤ InjectionMonoid),
            s (n + 1) = Submodule.Quotient.mk a → s n = Submodule.Quotient.mk a := by
  let _ : ∀ n : ℕ, UniformSpace (MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n) :=
    fun _ ↦ ⊥
  have _ : ∀ n : ℕ, DiscreteUniformity (MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n) :=
    fun _ ↦ ⟨rfl⟩
  have _ : ∀ n : ℕ, CompleteSpace (MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n) :=
    fun _ ↦ ⟨fun {f} hf ↦ by
      obtain ⟨t, ht, hts⟩ :=
        Filter.mem_prod_same_iff.1 (hf.2 (DiscreteUniformity.relId_mem_uniformity _))
      obtain ⟨x, hx⟩ := hf.1.nonempty_of_mem ht
      refine ⟨x, ?_⟩
      rw [nhds_discrete, Filter.le_pure_iff]
      exact Filter.mem_of_superset ht fun y hy ↦ (hts (Set.mk_mem_prod hy hx) : y = x)⟩
  have anti {m n : ℕ} (h : m ≤ n) : filtrationIdeal n ≤ filtrationIdeal m :=
    Ideal.span_mono fun _ ⟨f, g, hfg, e⟩ ↦ ⟨f, g, fun i hi ↦ hfg i (by omega), e⟩
  have hopen (n : ℕ) : ((filtrationIdeal n : Set (MonoidAlgebra ℤ InjectionMonoid)) :
      Set FilteredMonoidRing) ∈ 𝓝 (0 : FilteredMonoidRing) :=
    filtrationBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.mem_of_mem ⟨n, rfl⟩
  let q₀ : ∀ n : ℕ, MonoidAlgebra ℤ InjectionMonoid →+
      (MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n) :=
    fun n ↦ (filtrationIdeal n).mkQ.toAddMonoidHom
  let q : ∀ n : ℕ, FilteredMonoidRing →+ (MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n) :=
    q₀
  have hq (n : ℕ) : Continuous (q n) := by
    refine continuous_of_continuousAt_zero (q n) ?_
    rw [ContinuousAt, map_zero, nhds_discrete (MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n),
      Filter.tendsto_pure]
    filter_upwards [hopen n] with a ha
    exact (Submodule.Quotient.mk_eq_zero (filtrationIdeal n)
      (x := show MonoidAlgebra ℤ InjectionMonoid from a)).2 ha
  let Φn : ∀ n : ℕ, CompletedMonoidRing →+ (MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n) :=
    fun n ↦ (q n).extension (hq n)
  have hΦc (n : ℕ) : Continuous (Φn n) := (q n).continuous_extension (hq n)
  have hΦa (n : ℕ) (a : FilteredMonoidRing) :
      Φn n (a : Completion FilteredMonoidRing) = q₀ n a :=
    (q n).extension_coe (hq n) a
  let Φ : CompletedMonoidRing →+ (∀ n : ℕ, MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n) :=
    { toFun := fun z n ↦ Φn n z
      map_zero' := funext fun n ↦ map_zero (Φn n)
      map_add' := fun z w ↦ funext fun n ↦ map_add (Φn n) z w }
  have hΦ0 (z : CompletedMonoidRing) (hz : ∀ n, Φn n z = 0) : z = 0 := by
    by_contra hne
    have hV : ({z}ᶜ : Set CompletedMonoidRing) ∈ 𝓝 (0 : CompletedMonoidRing) :=
      isOpen_compl_singleton.mem_nhds (Ne.symm hne)
    obtain ⟨V, ⟨hV0, hVc⟩, hVz⟩ := (closed_nhds_basis (0 : CompletedMonoidRing)).mem_iff.1 hV
    have hpre : ((↑) : FilteredMonoidRing → CompletedMonoidRing) ⁻¹' V ∈
        𝓝 (0 : FilteredMonoidRing) :=
      (Completion.continuous_coe FilteredMonoidRing).continuousAt.preimage_mem_nhds
        (by rwa [Completion.coe_zero])
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      filtrationBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.mem_iff.1 hpre
    have hW : IsOpen {w : CompletedMonoidRing | Φn n w = 0} :=
      (isOpen_discrete ({0} : Set (MonoidAlgebra ℤ InjectionMonoid ⧸ filtrationIdeal n))).preimage
        (hΦc n)
    have hzcl := (Completion.denseRange_coe (α := FilteredMonoidRing)).open_subset_closure_inter
      hW (hz n)
    have hsub : {w : CompletedMonoidRing | Φn n w = 0} ∩
        Set.range ((↑) : FilteredMonoidRing → Completion FilteredMonoidRing) ⊆ V := by
      rintro _ ⟨hw, a, rfl⟩
      have h0 : Φn n (a : Completion FilteredMonoidRing) = 0 := hw
      rw [hΦa] at h0
      exact hn ((Submodule.Quotient.mk_eq_zero (filtrationIdeal n)
        (x := show MonoidAlgebra ℤ InjectionMonoid from a)).1 h0)
    exact hVz (hVc.closure_subset_iff.2 hsub hzcl) rfl
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).2 fun z hz ↦ hΦ0 z fun n ↦ congrFun hz n,
    fun a n ↦ hΦa n a, fun s ↦ ⟨?_, fun hs ↦ ?_⟩⟩
  ·
    rintro ⟨z, rfl⟩ n a ha
    have hcl : IsClosed {w : CompletedMonoidRing |
        Φn n w = Submodule.factor (anti (Nat.le_succ n)) (Φn (n + 1) w)} :=
      isClosed_eq (hΦc n) (continuous_of_discreteTopology.comp (hΦc (n + 1)))
    have hz : Φn n z = Submodule.factor (anti (Nat.le_succ n)) (Φn (n + 1) z) :=
      Completion.induction_on z hcl fun b ↦ by
        show Φn n (b : Completion FilteredMonoidRing) = _
        rw [hΦa, hΦa]
        rfl
    have ha' : Φn (n + 1) z = Submodule.Quotient.mk a := ha
    show Φn n z = _
    rw [hz, ha']
    rfl
  ·
    choose a ha using fun n ↦ Submodule.Quotient.mk_surjective _ (s n)
    have step (n : ℕ) : a n - a (n + 1) ∈ filtrationIdeal n := by
      have h := hs n (a (n + 1)) (ha (n + 1)).symm
      rw [← ha n] at h
      exact (Submodule.Quotient.eq _).1 h
    have mono (m : ℕ) : ∀ k, m ≤ k → a m - a k ∈ filtrationIdeal m := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rw [sub_self]; exact zero_mem _
      | succ k hmk ih =>
        have h := anti hmk (step k)
        rw [show a m - a (k + 1) = (a m - a k) + (a k - a (k + 1)) by abel]
        exact add_mem ih h
    have hb : (uniformity FilteredMonoidRing).HasBasis
        (fun V ↦ V ∈ filtrationBasis.toAddGroupFilterBasis.sets)
        (fun V ↦ (fun p : FilteredMonoidRing × FilteredMonoidRing ↦ p.2 - p.1) ⁻¹' V) := by
      rw [uniformity_eq_comap_nhds_zero FilteredMonoidRing]
      exact filtrationBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.comap _
    let a' : ℕ → FilteredMonoidRing := a
    have hC : CauchySeq a' := by
      refine hb.cauchySeq_iff.2 fun V hV ↦ ?_
      obtain ⟨m, rfl⟩ := hV
      refine ⟨m, fun k hk l hl ↦ ?_⟩
      have h := sub_mem (mono m k hk) (mono m l hl)
      rw [show a m - a k - (a m - a l) = a l - a k by abel] at h
      exact h
    obtain ⟨z, hzlim⟩ := cauchySeq_tendsto_of_complete
      ((Completion.uniformContinuous_coe FilteredMonoidRing).comp_cauchySeq hC)
    refine ⟨z, funext fun n ↦ ?_⟩
    have h1 := ((hΦc n).tendsto z).comp hzlim
    have h2 : Tendsto (fun k ↦ Φn n (a' k : Completion FilteredMonoidRing)) atTop
        (𝓝 (s n)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      rw [hΦa, ← ha n]
      exact (Submodule.Quotient.eq _).2 (mono n k hk)
    exact tendsto_nhds_unique h1 h2

end InjectionMonoid.BridgeCompletedLimit
