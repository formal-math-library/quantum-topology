/-
Lemmas only: curves near a confined path of almost complex structures have limits.
-/
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.FiniteSolutions
import Canon.Lemmas.BareCurves.PathRoom

/-!
# Limits of curves in the setting of general position

Let the curves of given classes be confined along a path of almost complex structures.  Then the
path has limits of curves in the sense of `BareCurves.HasCurveLimits`, with one bound for the
distance of the structures.

## Main results

* `BareCurves.exists_forall_hasCurveLimits`: for a path.
* `BareCurves.exists_forall_hasCurveLimits_static`: for one almost complex structure.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Bare maps without points tend to each other. -/
private theorem tendsto_nearly_of_isEmpty {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    {L : Set X} {α : Type*} {l : Filter α} {v : α → BareMap L}
    (hv : ∀ᶠ k in l, IsEmpty (v k).carrier) (u : BareMap L) [IsEmpty u.carrier]
    (ψ : ∀ k, u.carrier → (v k).carrier) :
    Tendsto (fun k => (⟨v k, ψ k⟩ : Σ v : BareMap L, u.carrier → v.carrier)) l
      (nearly σ J u ∅) := by
  refine tendsto_inf.2 ⟨tendsto_iInf.2 fun W => tendsto_iInf.2 fun _ => tendsto_iInf.2 fun U =>
    tendsto_iInf.2 fun _ => tendsto_principal.2 (hv.mono fun k hk => ?_),
    tendsto_principal.2 (hv.mono fun k hk => ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩)⟩
  exact ⟨⟨⊤, fun p => isEmptyElim p, .of_isEmpty _, continuous_of_const fun p => isEmptyElim p,
    fun e _ e' _ z hz => isEmptyElim (e.symm (EuclideanHalfSpace.ofComplex z))⟩,
    fun p => isEmptyElim p, fun p => isEmptyElim p⟩

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}

/-- Structures near those of a tame path are near those of nearby times. -/
private theorem exists_forall_nhds_isWithin {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J : ℝ → EndoField E X} (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) {K : Set X} (hK : IsCompact K) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ᶠ q : ℝ × X in 𝓝 (t, x),
      ∀ B : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2,
        IsWithin (σ t) (J t) η q.2 B (J t q.2) →
          IsWithin (σ q.1) (J q.1) (1 / 2) q.2 B (J q.1 q.2) ∧
            ∀ v, (σ q.1).toFun q.2 ![v, J q.1 q.2 v] ≤ 4 * (σ q.1).toFun q.2 ![v, B v] := by
  have := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  choose η hη N hN htN h using fun t => hσ'.exists_nearby (hJ t) hσ hK' one_pos
  obtain ⟨F, -, hF⟩ := isCompact_Icc.elim_nhds_subcover N fun t _ => (hN t).mem_nhds (htN t)
  obtain ⟨r, hrF, hr⟩ := (((eventually_all_finset F).2 fun t _ => Ioc_mem_nhdsGT (hη t)).and
    self_mem_nhdsWithin).exists
  refine ⟨r, hr, fun t ht x hx => ?_⟩
  obtain ⟨t₀, ht₀, htt⟩ := mem_iUnion₂.1 (hF ht)
  filter_upwards [prod_mem_nhds ((hN t₀).mem_nhds htt) (mem_interior_iff_mem_nhds.1 (hKK hx))] with
    q hq B hB
  exact ((h t₀ t htt q.2 hq.2).1 B (isWithin_mono (hσ t) (le_of_lt hr) (hrF t₀ ht₀).2 hB)).2.2 q.1
    hq.1

/-- **The limit equation** for structures near those of nearby times. -/
private theorem exists_forall_isHolomorphic_near.{v} [T2Space X]
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) {K : Set X}
    (hK : IsCompact K) {t₀ : ℝ} (hJ : IsSmoothFamily J t₀) :
    ∃ ε > 0, ∃ N : Set ℝ, IsOpen N ∧ t₀ ∈ N ∧ ∀ {α : Type v} (l : Filter α) [l.NeBot] (s : α → ℝ)
      (v : α → BareMap (range i)) (J' : ∀ k, (v k).carrier → EndoField E X), (∀ k, s k ∈ N) →
      (∀ k p x, (J' k p x).comp (J' k p x) =
        -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      (∀ k p, IsWithin (σ (s k)) (J (s k)) ε ((v k).toFun p) (J' k p ((v k).toFun p))
        (J (s k) ((v k).toFun p))) →
      (∀ k, (v k).IsHolomorphic (J' k)) → (∀ k p, (v k).toFun p ∈ K) →
      ∀ t ∈ N, ∀ (u : BareMap (range i)) (P : Finset u.carrier)
        (ψ : ∀ k, u.carrier → (v k).carrier),
      Tendsto (fun k => (⟨v k, ψ k⟩ : Σ v : BareMap (range i), u.carrier → v.carrier)) l
        (u.exactApproach P) → ∀ J₁ : u.carrier → EndoField E X,
      (∀ p x, (J₁ p x).comp (J₁ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : u.carrier × X => Bundle.TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (J₁ q.1 q.2)) →
      (∀ O, IsOpen O → ↑P ⊆ O → ∀ K, IsCompact K → ∀ δ > 0, ∀ᶠ k in l, ∀ p ∉ O,
        let x := (v k).toFun (ψ k p)
        x ∈ K → IsWithin (σ t) (J t) δ x (J' k (ψ k p) x) (J₁ p x)) → u.IsHolomorphic J₁ := by
  obtain ⟨r, hr, hlim⟩ := isHolomorphic_of_tendsto.{v} hJ.isAlmostComplexStructure (hσ t₀) (hi t₀)
    hK
  obtain ⟨ε, hε, N, hN, ht₀, hNK⟩ := hσ'.exists_nearby hJ hσ hK hr
  refine ⟨ε, hε, N, hN, ht₀, fun l _ s v J' hs hJ' hw hv hvK t ht u P ψ h J₁ h1 h2 h3 =>
    hlim l v J' hJ' (fun k p => ((hNK (s k) (hs k) _ (hvK k p)).1 _ (hw k p)).1) hv u P ψ h
      (forall_mem_of_tendsto hK.isClosed h (.of_forall hvK)) J₁ h1 h2 fun O hO hPO δ hδ => ?_⟩
  filter_upwards [h3 O hO hPO K hK (δ / 2) (half_pos hδ)] with k hk p hp
  have h4 := (hNK t ht _ (hvK k (ψ k p))).2 _ _ _ (hk p hp (hvK k _))
  rwa [mul_div_cancel₀ _ two_ne_zero] at h4

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {K : Set X}
  {b ε₀ : ℝ}

/-- **A confined path has limits of curves.** -/
theorem exists_forall_hasCurveLimits {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 m K b ε₀) :
    ∃ ε₁ > 0, ∀ m' ≥ m, HasCurveLimits σ J 𝒜 m' (Icc 0 1) ε₁ := by
  have := hw.isEmbedding.t2Space
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve hJ hσ hσ' hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_nhds_isWithin hJ hσ hσ' hK
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_exists_isCurveLimit.{1} hw hJ hσ hσ' hi hc hK hε₀ hA
  choose η hη N hN htN h₄ using fun t => exists_forall_isHolomorphic_near.{1} hσ hσ' hi hK (hJ t)
  obtain ⟨F, -, hF⟩ := isCompact_Icc.elim_nhds_subcover N fun t _ => (hN t).mem_nhds (htN t)
  obtain ⟨ε, ⟨⟨⟨hεη, -, hε1⟩, -, hε2⟩, hε, hε3⟩⟩ :=
    ((((eventually_all_finset F).2 fun t _ => Ioc_mem_nhdsGT (hη t)).and
      (Ioc_mem_nhdsGT hε₁)).and (Ioc_mem_nhdsGT hε₂)).and (Ioc_mem_nhdsGT hε₃) |>.exists
  have hε0 : 0 ≤ ε := le_of_lt hε
  refine ⟨ε, hε, fun m' hm => ?_⟩
  have hn {r : ℝ} (hr : ε ≤ r) {t : ℝ} {u : BareMap (range i)} {J' : u.carrier → EndoField E X}
      (h : IsCurveWithin σ J 𝒜 m' (Icc 0 1) ε t u J') : IsNearCurve σ J 𝒜 m r t u J' :=
    IsNearCurve.mono hσ ⟨h.mem, h.comp_self, h.isWithin, h.isHolomorphic,
      hm.le.trans h.le_eulerCharacteristic, h.exists_hasClass⟩ hε0 hr
  have hin {t : ℝ} {u : BareMap (range i)} {J' : u.carrier → EndoField E X}
      (h : IsCurveWithin σ J 𝒜 m' (Icc 0 1) ε t u J') (p) : u.toFun p ∈ K :=
    (h₁ t u J' (hn hε1 h)).2 p
  refine ⟨fun t u J' h => (h₁ t u J' (hn hε1 h)).1, fun t u J' h p => (h₂ t h.mem _ (hin h p)).mono
    fun q hq B hB => hq B (isWithin_mono (hσ t) hε0 hε2 hB), fun {α} l s v J' hl => ?_,
    fun t ht u P => ?_,
    fun {α} l s v J' hl t ht u P ψ h J₁ hJ₁ hJ₁' hlim => ?_⟩
  · obtain hne | hne := l.em fun k => Nonempty (v k).carrier
    · let G : Set α := {k | IsCurveWithin σ J 𝒜 m' (Icc 0 1) ε (s k) (v k) (J' k) ∧
        Nonempty (v k).carrier}
      have hG : range ((↑) : G → α) ∈ l := by
        rw [Subtype.range_coe]
        exact hl.and hne
      have hv (k : G) : Nonempty (v k).carrier := k.2.2
      obtain ⟨t, ht, u, P, ψ, h, -⟩ := h₃ (l.comap Subtype.val_injective hG) (fun k => s k)
        (fun k => v k) (fun k => J' k) fun k => hn hε3 k.2.1
      obtain ⟨k, hk, hk'⟩ := h.eventually_hasClass.exists
      refine ⟨t, ht, u, P, (l.comap Subtype.val_injective hG).map fun k : G => ⟨k, ψ k⟩, ?_,
        tendsto_map'_iff.2 h.tendsto, k.2.1.le_eulerCharacteristic.trans hk,
        k.2.1.exists_hasClass.imp fun a ha => ⟨ha.1, hk' a ha.2⟩⟩
      refine Ultrafilter.coe_injective ?_
      rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Ultrafilter.coe_comap, map_map]
      exact map_comap_of_mem hG
    · have hne' : ∀ᶠ k in (l : Filter α), IsEmpty (v k).carrier := by simpa using hne
      obtain ⟨k, hk, hk'⟩ := (hl.and hne').exists
      obtain ⟨t, ht, hst : Tendsto s l (𝓝 t)⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map s)
        (tendsto_principal.2 (hl.mono fun k h => h.mem))
      exact ⟨t, ht, v k, ∅, l.map fun k => ⟨k, isEmptyElim⟩, Ultrafilter.coe_injective map_map,
        tendsto_map'_iff.2 (hst.prodMk (tendsto_nearly_of_isEmpty hne' _ _)),
        hk.le_eulerCharacteristic, hk.exists_hasClass⟩
  · obtain ⟨C, -, hC⟩ := exists_forall_isTameMap_of_isNearlyHolomorphic
      (hJ t).isAlmostComplexStructure (hσ t) hw.contMDiff hK
    let G : Set (Σ v : BareMap (range i), u.carrier → v.carrier) :=
      {q | IsNearlyHolomorphic (σ t) (J t) q.1 ∧ ∀ p, q.1.toFun p ∈ K}
    have h5 := hasClass_of_tendsto hw (hi t) hc hK C
      (comap (Subtype.val : G → _) (u.exactApproach P))
      (fun q => q.1.1) (fun q => hC _ q.2.1 q.2.2) (fun q => q.2.2) (ψ := fun q => q.1.2)
      tendsto_comap
    filter_upwards [(tendsto_snd.mono_right inf_le_left).eventually (eventually_comap.1 h5),
      tendsto_snd.eventually (mem_inf_of_right (mem_principal_self _))] with q h6 h7 J' h
    exact (h6 ⟨q.2, h7, hin h⟩ rfl).1
  · obtain ⟨t₀, ht₀, htt⟩ := mem_iUnion₂.1 (hF ht)
    let G : Set α := {k | IsCurveWithin σ J 𝒜 m' (Icc 0 1) ε (s k) (v k) (J' k) ∧ s k ∈ N t₀}
    have hG : range ((↑) : G → α) ∈ l := by
      rw [Subtype.range_coe]
      exact hl.and ((tendsto_fst.comp h).eventually ((hN t₀).mem_nhds htt))
    exact h₄ t₀ (l.comap Subtype.val_injective hG) (fun k : G => s k) (fun k => v k)
      (fun k => J' k) (fun k => k.2.2) (fun k => k.2.1.comp_self)
      (fun k p => isWithin_mono (hσ _) hε0 (hεη t₀ ht₀).2 (k.2.1.isWithin p))
      (fun k => k.2.1.isHolomorphic) (fun k => hin k.2.1) t htt u P (fun k => ψ k)
      (((tendsto_snd.comp h).mono_right inf_le_left).comp tendsto_comap) J₁ hJ₁ hJ₁'
      fun O hO hPO K' hK' δ hδ => tendsto_comap.eventually (hlim O hO hPO K' hK' δ hδ)

/-- **One almost complex structure** has limits of curves if they are confined. -/
theorem exists_forall_hasCurveLimits_static {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hK : IsCompact K) (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 m K b ε₀) :
    ∃ ε₁ > 0, ∀ m' ≥ m, HasCurveLimits (fun _ : Unit => σ) (fun _ => J) 𝒜 m' univ ε₁ := by
  obtain ⟨ε, hε, h⟩ := exists_forall_hasCurveLimits (J := fun _ => J) hw (fun _ => ⟨univ, univ_mem,
    fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩) (fun _ => hσ)
    (isContinuousFamily_of_isTamed hσ) (fun _ => hi) hc hK hε₀ fun _ _ => hA
  refine ⟨ε, hε, fun m' hm => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hc {t : Unit} {u : BareMap (range i)} {J' : u.carrier → EndoField E X}
      (h : IsCurveWithin (fun _ => σ) (fun _ => J) 𝒜 m' univ ε t u J') :
      IsCurveWithin (fun _ : ℝ => σ) (fun _ => J) 𝒜 m' (Icc 0 1) ε 0 u J' :=
    ⟨h0, h.comp_self, h.isWithin, h.isHolomorphic, h.le_eulerCharacteristic, h.exists_hasClass⟩
  have H := h m' hm
  refine ⟨fun t u J' h => H.isNearlyHolomorphic 0 u J' (hc h), fun t u J' h p => ?_,
    fun l s v J' hl => ?_, fun t _ u P => ?_,
    fun l s v J' hl t _ u P ψ h => H.isHolomorphic l (fun _ => 0) v J' (hl.mono fun _ => hc) 0 h0 u
      P ψ (tendsto_const_nhds.prodMk (tendsto_snd.comp h))⟩
  · have h1 : Tendsto (fun q : Unit × X => ((0 : ℝ), q.2)) (𝓝 (t, u.toFun p)) (𝓝 (0, u.toFun p)) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd
    exact h1.eventually (H.eventually_isWithin 0 u J' (hc h) p)
  · obtain ⟨t, -, u, P, l', h1, h2, h3⟩ := H.exists_tendsto l (fun _ => 0) v J'
      (hl.mono fun _ => hc)
    exact ⟨(), trivial, u, P, l', h1, tendsto_const_nhds.prodMk (tendsto_snd.comp h2), h3⟩
  · have h1 : Tendsto (fun q : Unit × Σ v : BareMap (range i), u.carrier → v.carrier =>
        ((0 : ℝ), q.2)) (𝓝 t ×ˢ nearly σ J u P) (𝓝 0 ×ˢ nearly σ J u P) :=
      tendsto_const_nhds.prodMk tendsto_snd
    exact (h1.eventually (H.eulerCharacteristic_le 0 h0 u P)).mono fun q hq J' h => hq J' (hc h)

end BareCurves
