/-
The orbit space of an invariant set of maps of the closed disc under the translations of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.TRI.EndGluing
import Canon.Lemmas.Topology.FreeFlow

/-!
# Orbits of invariant sets of maps of the disc

For a set of maps of the closed disc that the translations of the strip preserve, the orbit map is
an open quotient map and the orbit space is second countable with the maps.  If the maps are not
constant it is Hausdorff, and a slice gives a chart.  If the maps form a surface there is a slice
at each of them, and if they form a line the orbits are open.  In such a space finitely many
glued ends are evenly many, and a sequentially compact discrete one is finite.

## Main results

* `FloerAnalysis.Orbits.isOpenQuotientMap_mk`, `FloerAnalysis.Orbits.t2Space`.
* `FloerAnalysis.Orbits.exists_chart_of_slice`, `FloerAnalysis.Orbits.isOpen_singleton`.
* `FloerAnalysis.Orbits.exists_chart_of_surface`, `FloerAnalysis.Orbits.eventually_translate`.
* `FloerAnalysis.Orbits.exists_gluedEnds`: ends given one by one.
* `FloerAnalysis.Orbits.finite_of_discrete`: finiteness in dimension zero.
-/

open Metric Set Filter Topology

noncomputable section

namespace FloerAnalysis.Orbits

variable {X : Type*} [TopologicalSpace X] (M : Set C(closedBall (0 : ℂ) 1, X))

/-- Translations compose. -/
theorem translate_translate (τ σ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    translate τ (translate σ u) = translate (σ + τ) u := by
  rw [translate_eq_comp_diskShift, translate_eq_comp_diskShift, translate_eq_comp_diskShift,
    ContinuousMap.comp_assoc, ← diskShift_add]

/-- The translation by zero changes nothing. -/
theorem translate_zero (u : C(closedBall (0 : ℂ) 1, X)) : translate 0 u = u := by
  rw [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]

/-- Two maps of the set are equivalent when a translation carries one to the other. -/
def setoid : Setoid M where
  r u v := ∃ τ, translate τ u.1 = v.1
  iseqv := by
    refine ⟨fun u => ⟨0, translate_zero _⟩, ?_, ?_⟩
    · rintro u v ⟨τ, hτ⟩
      exact ⟨-τ, by rw [← hτ, translate_translate, add_neg_cancel, translate_zero]⟩
    · rintro u v w ⟨τ, hτ⟩ ⟨σ, hσ⟩
      exact ⟨τ + σ, by rw [← translate_translate, hτ, hσ]⟩

/-- The space of orbits, with the quotient topology. -/
abbrev Space : Type _ := Quotient (setoid M)

/-- The orbit of a map. -/
abbrev mk (u : M) : Space M := Quotient.mk (setoid M) u

variable {M}

/-- **Ends given one by one** make glued ends, when two different ones are apart very near their
configurations and every sequence of orbits has a limit or comes near one of them. -/
theorem exists_gluedEnds {ι : Type*} [Finite ι] {N : ι → ℝ → Set (Space M)}
    {L : ι → Space M → ℝ} (hopen : ∀ i ε, IsOpen (N i ε))
    (hmono : ∀ i {ε ε'}, 0 < ε → ε ≤ ε' → N i ε ⊆ N i ε')
    (hcont : ∀ i, ∃ ε > 0, ContinuousOn (L i) (N i ε))
    (hlarge : ∀ i T, ∃ ε > 0, ∀ p ∈ N i ε, T < L i p)
    (hglued : ∀ i ε, 0 < ε → ∃ T, ∀ g > T, ∃ p ∈ N i ε, L i p = g)
    (hunique : ∀ i, ∃ ε > 0, InjOn (L i) (N i ε))
    (hlimit : ∀ i (p : Space M), ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ N i ε)
    (hapart : ∀ i j, i ≠ j → ∃ ε > 0, Disjoint (N i ε) (N j ε))
    (hbreak : ∀ a : ℕ → Space M,
      (∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 p)) ∨
      ∃ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ n in atTop, a (φ n) ∈ N i ε) :
    ∃ ε₀, GluedEnds N L ε₀ := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ i, ContinuousOn (L i) (N i ε)) ∧
      ∀ i j, i ≠ j → Disjoint (N i ε) (N j ε) := by
    refine eventually_mem_nhdsWithin.and ((eventually_all.2 fun i => ?_).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    · obtain ⟨ε₁, hε₁, hc⟩ := hcont i
      filter_upwards [eventually_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε₁)] with ε hε hle
      exact hc.mono (hmono i hε hle)
    · by_cases hij : i = j
      · exact Eventually.of_forall fun ε h => absurd hij h
      obtain ⟨ε₁, hε₁, hd⟩ := hapart i j hij
      filter_upwards [eventually_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε₁)] with ε hε hle _
      exact hd.mono (hmono i hε hle) (hmono j hε hle)
  obtain ⟨ε, hε, hc, hd⟩ := hsmall.exists
  exact ⟨ε, ⟨hε, hopen, hmono, hd, hc, hlarge, hglued, hunique, hlimit, hbreak⟩⟩

/-- Two maps have one orbit exactly when they are translates. -/
theorem mk_eq_mk_iff {u v : M} : mk M u = mk M v ↔ ∃ τ, translate τ u.1 = v.1 :=
  Quotient.eq (r := setoid M)

variable (hinv : ∀ τ, ∀ u ∈ M, translate τ u ∈ M)
include hinv

/-- **The orbit map is an open quotient map.** -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk M) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  let f : ℝ → M → M := fun τ u => ⟨translate τ u.1, hinv τ _ u.2⟩
  have hf : ∀ τ, Continuous (f τ) := fun τ =>
    (((ContinuousMap.continuous_precomp (diskShift τ)).comp continuous_subtype_val).congr
      fun u => (translate_eq_comp_diskShift τ u.1).symm).subtype_mk _
  have he : mk M ⁻¹' (mk M '' U) = ⋃ τ, f τ ⁻¹' U := by
    ext v
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, huv⟩
      obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 huv.symm
      exact ⟨τ, (Subtype.ext hτ : f τ v = u) ▸ hu⟩
    · rintro ⟨τ, hτ⟩
      exact ⟨f τ v, hτ, (mk_eq_mk_iff.2 ⟨τ, rfl⟩).symm⟩
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  exact he ▸ isOpen_iUnion fun τ => hU.preimage (hf τ)

/-- **The orbit space is second countable** with the maps. -/
theorem secondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (Space M) :=
  (isOpenQuotientMap_mk hinv).isQuotientMap.secondCountableTopology
    (isOpenQuotientMap_mk hinv).isOpenMap

/-- Translates of maps that converge within the set give convergent orbits. -/
theorem tendsto_mk_of_translates {ι : Type*} {l : Filter ι} {u : ι → M} {τ : ι → ℝ} {v : M}
    (h : Tendsto (fun n => translate (τ n) (u n).1) l (𝓝 v.1)) :
    Tendsto (fun n => mk M (u n)) l (𝓝 (mk M v)) :=
  (((isOpenQuotientMap_mk hinv).continuous.tendsto v).comp
    (tendsto_subtype_rng.2 h : Tendsto (fun n => (⟨_, hinv (τ n) _ (u n).2⟩ : M)) l (𝓝 v))).congr
    fun n => (mk_eq_mk_iff.2 ⟨τ n, rfl⟩).symm

/-- An orbit whose neighbours are its translates is open as a point. -/
theorem isOpen_singleton {u : M} (h : ∀ᶠ v in 𝓝 u, ∃ τ, translate τ u.1 = v.1) :
    IsOpen ({mk M u} : Set (Space M)) := by
  refine isOpen_singleton_iff_nhds_eq_pure _ |>.2 (le_antisymm ?_ (pure_le_nhds _))
  rw [le_pure_iff]
  refine mem_of_superset ((isOpenQuotientMap_mk hinv).isOpenMap.image_mem_nhds h) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (mk_eq_mk_iff.2 hv).symm

variable [T2Space X] (hne : ∀ u ∈ M, ∃ z z', u z ≠ u z')
include hne

/-- **The orbit space is Hausdorff.** -/
theorem t2Space : T2Space (Space M) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk hinv)]
  convert (isProperMap_translate hne hinv).isClosedMap.isClosed_range using 1
  ext ⟨v, w⟩
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 (Eq.symm h)
    exact ⟨(τ, w), Prod.ext (Subtype.ext hτ) rfl⟩
  · rintro ⟨⟨τ, u⟩, hu⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hu
    exact (mk_eq_mk_iff.2 ⟨τ, rfl⟩).symm

/-- Translates that are near a given map and near each other are translates by little. -/
theorem exists_nhds_abs_lt (u₀ : M) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ 𝓝 u₀, ∀ v ∈ W, ∀ w ∈ W, ∀ τ, translate τ v.1 = w.1 → |τ| < η := by
  let F : ℝ × M → M × M := fun p => (⟨translate p.1 p.2.1, hinv p.1 _ p.2.2⟩, p.2)
  have hF : IsClosed (F '' {p | η ≤ |p.1|}) :=
    (isProperMap_translate hne hinv).isClosedMap _
      (isClosed_le continuous_const (continuous_abs.comp continuous_fst))
  have hnot : (u₀, u₀) ∈ (F '' {p | η ≤ |p.1|})ᶜ := by
    rintro ⟨⟨τ, v⟩, hτ, hv⟩
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 hv
    obtain rfl := translate_free (hne _ v.2) (congrArg Subtype.val h₁)
    simp only [mem_ofPred_eq, abs_zero] at hτ
    linarith
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hF.isOpen_compl.mem_nhds hnot)
  refine ⟨U ∩ V, inter_mem hU hV, fun v hv w hw τ hτ => ?_⟩
  by_contra hle
  exact hUV (mk_mem_prod hw.1 hv.2) ⟨(τ, v), not_lt.1 hle, Prod.ext (Subtype.ext hτ) rfl⟩

/-- **A slice gives a chart.**  An arc through `g t` not repeated by small translations, whose
short pieces about `t` meet all nearby orbits, gives a chart at that orbit. -/
theorem exists_chart_of_slice {g : ℝ → M} {a b t η : ℝ} (ht : t ∈ Ioo a b) (hη : 0 < η)
    (hg : ContinuousOn g (Icc a b))
    (hslice : ∀ r ∈ Icc a b, ∀ r' ∈ Icc a b, ∀ τ, |τ| < η →
      translate τ (g r).1 = (g r').1 → r = r')
    (hcover : ∀ δ > 0, ∀ᶠ w in 𝓝 (g t), ∃ r, |r - t| ≤ δ ∧ mk M w = mk M (g r)) :
    ∃ Φ : OpenPartialHomeomorph (Space M) ℝ, mk M (g t) ∈ Φ.source := by
  have := t2Space hinv hne
  obtain ⟨W, hW, hsmall⟩ := exists_nhds_abs_lt hinv hne (g t) hη
  have hWt : Icc a b ∩ g ⁻¹' W ∈ 𝓝 t :=
    inter_mem (Icc_mem_nhds ht.1 ht.2) ((hg.continuousAt (Icc_mem_nhds ht.1 ht.2)) hW)
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hWt
  rw [Real.closedBall_eq_Icc] at hsub
  refine GLUB.exists_chart_of_arc (γ := fun r => mk M (g r)) (a := t - δ) (b := t + δ)
    ⟨by linarith, by linarith⟩ ?_ ?_ ?_
  · exact (isOpenQuotientMap_mk hinv).continuous.comp_continuousOn
      (hg.mono fun r hr => (hsub hr).1)
  · intro r hr r' hr' h
    obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 h
    exact hslice r (hsub hr).1 r' (hsub hr').1 τ (hsmall _ (hsub hr).2 _ (hsub hr').2 τ hτ) hτ
  · refine mem_of_superset ((isOpenQuotientMap_mk hinv).isOpenMap.image_mem_nhds (hcover δ hδ)) ?_
    rintro _ ⟨w, ⟨r, hr, hw⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 hr
    exact ⟨r, ⟨by linarith, by linarith⟩, hw.symm⟩

/-- The translations act continuously, jointly in the time and the map. -/
theorem continuous_translate :
    Continuous fun q : ℝ × M => (⟨translate q.1 q.2.1, hinv q.1 _ q.2.2⟩ : M) :=
  (isProperMap_translate hne hinv).continuous.fst

/-- **Where the maps form a surface the orbits form a line.** -/
theorem exists_chart_of_surface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) (hchart : ∀ u : M, ∃ Θ : OpenPartialHomeomorph M E, u ∈ Θ.source)
    (p : Space M) : ∃ Φ : OpenPartialHomeomorph (Space M) ℝ, p ∈ Φ.source := by
  obtain ⟨u, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨Θ, hu⟩ := hchart u
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  let L : E ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans Complex.finrank_real_complex.symm)
  obtain ⟨γ, a, b, η, ha, hb, hη, hγ, h0, hslice, hcover⟩ :=
    Topology.FreeFlow.exists_arc (M := M) (u := u)
      (g := fun τ (v : M) => (⟨translate τ v.1, hinv τ _ v.2⟩ : M))
      (continuous_translate hinv hne) (fun v => Subtype.ext (translate_zero _))
      (fun τ σ v => Subtype.ext (translate_translate τ σ _))
      (fun τ h => translate_free (hne _ u.2) (congrArg Subtype.val h))
      (Θ.trans L.toHomeomorph.toOpenPartialHomeomorph) (by simpa using hu)
  have h := exists_chart_of_slice hinv hne (g := γ) (t := 0) ⟨ha, hb⟩ hη hγ
    (fun r hr r' hr' τ hτ e => hslice r hr r' hr' τ hτ (Subtype.ext e)) fun δ hδ => ?_
  · rwa [h0] at h
  · rw [h0]
    filter_upwards [hcover δ hδ] with w ⟨r, hr, τ, hτ⟩
    exact ⟨r, by simpa using hr, mk_eq_mk_iff.2 ⟨τ, congrArg Subtype.val hτ⟩⟩

/-- **Where the maps form a line the orbits are open.** -/
theorem eventually_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 1) {u : M} (hchart : ∃ Θ : OpenPartialHomeomorph M E, u ∈ Θ.source) :
    ∀ᶠ v in 𝓝 u, ∃ τ, translate τ u.1 = v.1 := by
  obtain ⟨Θ, hu⟩ := hchart
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  let L : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (hE.trans (Module.finrank_self ℝ).symm)
  let g : ℝ → M := fun τ => ⟨translate τ u.1, hinv τ _ u.2⟩
  have hg : Continuous g :=
    (continuous_translate hinv hne).comp (Continuous.prodMk_left u)
  have hg0 : g 0 = u := Subtype.ext (translate_zero _)
  have hinj : InjOn (fun τ => L (Θ (g τ))) (g ⁻¹' Θ.source) := by
    intro τ hτ σ hσ h
    have he : translate τ u.1 = translate σ u.1 :=
      congrArg Subtype.val (Θ.injOn hτ hσ (L.injective h))
    have he' := congrArg (translate (-σ)) he
    rw [translate_translate, translate_translate, add_neg_cancel, translate_zero] at he'
    linarith [translate_free (hne _ u.2) he']
  have hopen := GLUB.isOpen_image_of_injOn_real (Θ.open_source.preimage hg)
    (L.continuous.comp_continuousOn (Θ.continuousOn.comp hg.continuousOn fun τ h => h)) hinj
  have hmem : L (Θ u) ∈ (fun τ => L (Θ (g τ))) '' (g ⁻¹' Θ.source) :=
    ⟨0, by rwa [mem_preimage, hg0], by simp [hg0]⟩
  filter_upwards [Θ.open_source.mem_nhds hu,
    (L.continuous.continuousAt.comp (Θ.continuousAt hu)).preimage_mem_nhds (hopen.mem_nhds hmem)]
    with v hv ⟨τ, hτ, he⟩
  exact ⟨τ, congrArg Subtype.val (Θ.injOn hτ hv (L.injective he))⟩

omit [T2Space X] hne in
/-- **Finiteness in dimension zero**: discrete orbits are finitely many when every sequence of
orbits has a convergent subsequence. -/
theorem finite_of_discrete (hdisc : ∀ u : M, ∀ᶠ v in 𝓝 u, ∃ τ, translate τ u.1 = v.1)
    (hseq : ∀ a : ℕ → Space M, ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 p)) :
    Finite (Space M) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨p, φ, hφ, hlim⟩ := hseq (Infinite.natEmbedding (Space M))
  obtain ⟨u, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim ((isOpen_singleton hinv (hdisc u)).mem_nhds rfl))
  exact hφ.injective.ne (Nat.succ_ne_self N).symm
    ((Infinite.natEmbedding (Space M)).injective
      ((hN N le_rfl).trans (hN (N + 1) N.le_succ).symm))

end FloerAnalysis.Orbits
