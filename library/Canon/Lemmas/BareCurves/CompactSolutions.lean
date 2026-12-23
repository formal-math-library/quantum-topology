/-
The solutions of small paths of perturbations are compact.
-/
import Canon.Lemmas.BareCurves.AreaLimit.CloseForms
import Canon.Lemmas.BareCurves.CurveLimits
import Canon.Lemmas.BareCurves.ImmersedArea
import Canon.Lemmas.BareCurves.Index
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Compact paths of solutions

Let the curves of given classes be confined along a path of almost complex structures, also for
structures near those of the path.  Then the solutions of a small path of perturbations are a
compact path: solutions at times that tend to `t` have a limit, a solution at the time `t`.

## Main results

* `BareCurves.Family.exists_forall_eventually_isWithin`: the branches along a convergent family of
  maps tend to one branch of the limit.
* `BareCurves.exists_forall_isCompactPath`: **compactness** of the solutions.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Along an ultrafilter of maps that tend to `u`, any choice of branches tends to one branch at
`u`. -/
theorem Family.exists_forall_eventually_isWithin {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X}
    (Γ : Family σ J J₀ L) {t : T} (ht : (σ t).IsTamed (J t)) {u : BareMap L} {P : Finset u.carrier}
    {α : Type*} (l : Ultrafilter α) (q : α → T × Σ v : BareMap L, u.carrier → v.carrier)
    (hq : Tendsto q l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) (k : α → Fin Γ.number) {K : Set X}
    (hK : IsCompact K) : ∃ k₀, ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ a in l, ∀ p ∉ O, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (Γ.branch (q a).1 (q a).2.1 (k a) ((q a).2.2 p) x)
        (Γ.branch t u k₀ p x) := by
  by_contra! h
  choose O hO hP ε hε h using h
  obtain ⟨ε', hε', hεε⟩ : ∃ ε' > 0, ∀ k₀, ε' ≤ ε k₀ := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k₀, r ≤ ε k₀ := eventually_all.2 fun k₀ =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε k₀))
    obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  have h1 := hq.eventually (Γ.continuity t u P (⋂ k₀, O k₀) (isOpen_iInter_of_finite hO)
    (subset_iInter hP) K hK ε' hε')
  obtain ⟨a, ⟨π, hπ⟩, ha⟩ := (h1.and (eventually_all.2 h)).exists
  obtain ⟨p, hp, x, hx, hpx⟩ := ha (π.symm (k a))
  have h2 := hπ (π.symm (k a)) p (fun h => hp (mem_iInter.1 h _)) x hx
  rw [π.apply_symm_apply] at h2
  exact hpx (isWithin_mono ht hε'.le (hεε _) h2)

section Path

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {i : M → X}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {w : X → V}

/-- **Limits of curves** for structures near those of a confined path. -/
theorem exists_forall_exists_limit.{v} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∃ N ∈ 𝓝 t, ∀ {α : Type v} (l : Ultrafilter α) (s : α → ℝ)
      (u : α → BareMap (range i)) [∀ k, Nonempty (u k).carrier]
      (J' : ∀ k, (u k).carrier → EndoField E X), (∀ k, s k ∈ Icc (0 : ℝ) 1 ∩ N) →
      Tendsto s l (𝓝 t) →
      (∀ k p x, (J' k p x).comp (J' k p x) =
        -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      (∀ k p, IsWithin (σ (s k)) (J (s k)) ε ((u k).toFun p) (J' k p ((u k).toFun p))
        (J (s k) ((u k).toFun p))) →
      (∀ k, (u k).IsHolomorphic (J' k)) → (∀ k, n ≤ eulerCharacteristic (u k).carrier) →
      (∀ k, ∃ A ∈ 𝒜, HasClass (range i) (u k).toFun A) →
      ∃ (v : BareMap (range i)) (P : Finset v.carrier) (ψ : ∀ k, v.carrier → (u k).carrier),
        Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap (range i), v.carrier → v'.carrier)) l
          (nearly (σ t) (J t) v P) ∧
        n ≤ eulerCharacteristic v.carrier ∧ (∃ A ∈ 𝒜, HasClass (range i) v.toFun A) ∧
        ∀ J₁ : v.carrier → EndoField E X,
          (∀ p x, (J₁ p x).comp (J₁ p x) =
            -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
          ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
            (fun q : v.carrier × X => Bundle.TotalSpace.mk'
              (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
              (E →L[ℝ] E) q.2 (J₁ q.1 q.2)) →
          (∀ O, IsOpen O → ↑P ⊆ O → ∀ δ > 0, ∀ᶠ k in l, ∀ p ∉ O,
            let x := (u k).toFun (ψ k p)
            x ∈ K → IsWithin (σ t) (J t) δ x (J' k (ψ k p) x) (J₁ p x)) →
          v.IsHolomorphic J₁ := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_exists_isCurveLimit.{v} hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve hJ hσ hσ' hK hε₀ hA
  have h0 := (lt_min hε₁ hε₂).le
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ⟨univ, univ_mem, fun l s u _ J' hs hst hJ' hJε hu
    hn hA' => ?_⟩⟩
  have hu' (k) : IsNearCurve σ J 𝒜 n (min ε₁ ε₂) (s k) (u k) (J' k) :=
    ⟨(hs k).1, hJ' k, hJε k, hu k, hn k, hA' k⟩
  obtain ⟨t', -, v, P, ψ, hv, hvK⟩ := h₁ l s u J' fun k => (hu' k).mono hσ h0 (min_le_left _ _)
  obtain rfl := tendsto_nhds_unique (tendsto_fst.comp hv.tendsto) hst
  obtain ⟨k, hk, hk'⟩ := hv.eventually_hasClass.exists
  have hn' (k) := h₂ _ _ _ ((hu' k).mono hσ h0 (min_le_right _ _))
  choose μ hμ using fun k => (isTameMap_zero (hn' k).1.1 fun p =>
    (hn' k).1.areaDensity_nonneg (hJ _).isAlmostComplexStructure (hσ _) p).exists_isAreaMeasure
  exact ⟨v, P, ψ, tendsto_snd.comp hv.tendsto, (hn k).trans hk, (hA' k).imp fun A hA =>
    ⟨hA.1, hk' A hA.2⟩, fun J₁ h1 h2 h3 => hv.isHolomorphic J' (fun _ _ => 0) μ J₁ (fun k p =>
      isWithin_mono (hσ _) h0 (min_le_left _ _) (hJε k p)) hμ (fun k => continuous_const)
        (fun k p => isWithin_self (hσ _) 0 _ _) (by simp) h1 h2 fun O hO hPO δ hδ =>
          (h3 O hO hPO δ hδ).mono fun k h p hp => h p hp ((hn' k).2 _)⟩

/-- **The solutions of a small path of perturbations are a compact path.** -/
theorem exists_forall_isCompactPath (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
        IsCompactPath (Γ.solutions 𝒜 n) := by
  obtain ⟨ε, hε, hlim⟩ := exists_forall_exists_limit.{1} hw hJ hσ hσ' hi hc hK hε₀ hA
  refine ⟨ε, hε, fun J₀ Γ hΓ t ht l hl hl' => ?_⟩
  obtain ⟨N, hN, hlim⟩ := hlim t ht
  have hlG : ∀ᶠ q : ℝ × BareMap (range i) in l, q.1 ∈ Icc (0 : ℝ) 1 ∩ N ∧
      q.2 ∈ Γ.solutions 𝒜 n q.1 :=
    (hl.eventually (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN))).and hl'
  obtain hne | hne := l.em fun q => Nonempty q.2.carrier
  · let G : Set (ℝ × BareMap (range i)) := {q | (q.1 ∈ Icc (0 : ℝ) 1 ∩ N ∧
      q.2 ∈ Γ.solutions 𝒜 n q.1) ∧ Nonempty q.2.carrier}
    have hG : range ((↑) : G → _) ∈ l := by
      rw [Subtype.range_coe]
      exact hlG.and hne
    let l' : Ultrafilter G := l.comap Subtype.val_injective hG
    have hll : (l : Filter _) = map Subtype.val (l' : Filter G) := by
      rw [Ultrafilter.coe_comap, map_comap_of_mem hG]
    have hl₁ : Tendsto (fun q : G => q.1.1) l' (𝓝[Icc 0 1] t) :=
      hl.comp (tendsto_map'_iff.1 (by rw [hll]; exact tendsto_id))
    have hu (q : G) : Nonempty q.1.2.carrier := q.2.2
    choose k hk using fun q : G => q.2.1.2.1
    obtain ⟨v, P, ψ, hv, hn, hA', heq⟩ := hlim l' (fun q => q.1.1) (fun q => q.1.2)
      (fun q => Γ.branch q.1.1 q.1.2 (k q)) (fun q => q.2.1.1) (hl₁.mono_right nhdsWithin_le_nhds)
      (fun q => Γ.comp_self _ _ _) (fun q p => hΓ _ q.2.1.1.1 _ _ _ _) hk (fun q => q.2.1.2.2.1)
      fun q => q.2.1.2.2.2
    obtain ⟨k₀, hk₀⟩ := Γ.exists_forall_eventually_isWithin (hσ t) l' _
      ((hl₁.mono_right nhdsWithin_le_nhds).prodMk hv) k hK
    refine ⟨v, ⟨⟨k₀, heq _ (Γ.comp_self _ _ _) (Γ.contMDiff _ _ _) fun O hO hPO δ hδ =>
      (hk₀ O hO hPO δ hδ).mono fun q hq p hp hx => hq p hp _ hx⟩, hn, hA'⟩,
      le_inf (le_iSup_of_le P ?_) (le_principal_iff.2 hl')⟩
    rw [hll]
    exact (map_mono (m := fun q : ℝ × Σ v' : BareMap (range i), v.carrier → v'.carrier =>
      (q.1, q.2.1)) (hl₁.prodMk (hv.mono_right inf_le_left))).trans' (by rw [map_map]; rfl)
  · obtain ⟨q₀, ⟨-, ⟨k, hk⟩, h⟩, h0⟩ := (hlG.and hne).exists
    have := not_nonempty_iff.1 h0
    refine ⟨q₀.2, ⟨⟨k, hk.1, fun p => isEmptyElim p⟩, h⟩, le_inf (le_iSup_of_le ∅ ?_)
      (le_principal_iff.2 hl')⟩
    let f (q : ℝ × BareMap (range i)) : ℝ × Σ v : BareMap (range i), q₀.2.carrier → v.carrier :=
      (q.1, ⟨q.2, isEmptyElim⟩)
    have hf : Tendsto f l (𝓝[Icc 0 1] t ×ˢ q₀.2.exactApproach ∅) := by
      refine Tendsto.prodMk hl ?_
      refine tendsto_iInf.2 fun W => tendsto_iInf.2 fun _ => tendsto_iInf.2 fun U =>
        tendsto_iInf.2 fun _ => tendsto_principal.2 (hne.mono fun q hq => ?_)
      have := not_nonempty_iff.1 hq
      refine ⟨⟨⊤, fun p => isEmptyElim p, .of_isEmpty _, continuous_of_const fun p => isEmptyElim p,
        fun e _ e' _ z hz => isEmptyElim (e.symm (EuclideanHalfSpace.ofComplex z))⟩,
        fun p => isEmptyElim p, fun p => isEmptyElim p⟩
    exact (map_mono (m := fun q : ℝ × Σ v : BareMap (range i), q₀.2.carrier → v.carrier =>
      (q.1, q.2.1)) hf).trans' (by rw [map_map]; exact map_id.ge)

end Path

end BareCurves
