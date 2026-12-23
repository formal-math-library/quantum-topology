/-
The sum over the curves near a crossing.
-/
import Canon.Lemmas.BareCurves.CompactSolutions
import Canon.Lemmas.BareCurves.CrossingSum
import Canon.Lemmas.BareCurves.NearbyClass
import Canon.Lemmas.BareCurves.NearlyHolomorphic
import Canon.Lemmas.BareCurves.RealVolumes
import Canon.Lemmas.BareCurves.SolvedBranches

/-!
# The sum over the curves near a crossing

A perturbation that depends on the time has a solution with one node on the threefold.  For a value
of curves the sum over the solutions near it, with their weights, does not depend on the time.

## Main results

* `BareCurves.IsCurveValue.eq_of_isIsomorphic`: isomorphic clean curves have the same value.
* `BareCurves.exists_forall_hasSumNear_of_isFrozenNear`: the sum near a frozen solution.
* `BareCurves.exists_forall_hasSumNear`: **the sum near a crossing does not depend on the time**.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X}

/-- Structures that agree near the threefold are flat together. -/
theorem IsFlat.congr {J₀ J' : ℝ → EndoField E X} {K K' : Set X} {t : ℝ} (h : IsFlat J₀ i K t)
    (hK' : IsClosed K') (hd : Disjoint K' (range i)) (hJ : ∀ s, ∀ x ∉ K', J' s x = J₀ s x) :
    IsFlat J' i K t := fun m hm => by
  obtain ⟨U, φ, hU, hmU, hφ, hφ', h⟩ := h m hm
  have hV : IsOpen (U ∩ Prod.snd ⁻¹' K'ᶜ) := hU.inter (hK'.isOpen_compl.preimage continuous_snd)
  refine ⟨U ∩ Prod.snd ⁻¹' K'ᶜ, φ, hV,
    ⟨hmU, fun h => hd.le_bot ⟨h, mem_range_self m⟩⟩, hφ.mono inter_subset_left,
    fun s => (hφ' s).mono fun x hx => hx.1, fun q hq => ⟨(h q hq.1).1, (h q hq.1).2.1, fun v => ?_⟩⟩
  rw [hJ q.1 q.2 hq.2]
  exact (h q hq.1).2.2 v

/-- Clean curves stay clean in other coordinates. -/
theorem IsClean.comp_diffeomorph {u v : BareMap (range i)} (hv : IsClean E v)
    {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : v.toFun ∘ e = u.toFun) : IsClean E u := by
  rw [IsClean, ← he]
  refine ⟨hv.1.comp e.contMDiff, hv.2.1.comp e.injective, fun p => ?_, fun p hp => ?_⟩
  · rw [mfderiv_comp p (hv.1.mdifferentiable (by simp) _) (e.contMDiff.mdifferentiable (by simp) p)]
    exact (hv.2.2.1 (e p)).comp (e.mfderivToContinuousLinearEquiv (by simp) p).injective
  · exact hv.2.2.2 (e p) (((e.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).1 hp)

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Isomorphic clean curves have the same value. -/
theorem IsCurveValue.eq_of_isIsomorphic {V : Type*} [AddCommGroup V] {J' : ℝ → EndoField E X}
    {T : ℝ × BareMap (range i) → V} (hT : IsCurveValue J' i o T) {t : ℝ} {u v : BareMap (range i)}
    (hu : IsClean E u) (hu' : IsEdgeHolomorphic (J' t) u.toFun)
    (hv : IsEdgeHolomorphic (J' t) v.toFun) (h : u.IsIsomorphic v) : T (t, u) = T (t, v) := by
  obtain ⟨e, he, huv⟩ := h
  have h1 : Continuous (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u.toFun) :=
    hu.1.continuous_tangentMap (by simp)
  refine (eventually_pure.1 (hT.clean t u hu hu' (pure (t, ⟨v, e⟩))
    (tendsto_pure_left.2 fun s hs => mem_of_mem_nhds hs)
    (eventually_pure.2 ⟨hv, ⟨e, rfl⟩, preserves_orientation he⟩) fun ξ _ => ?_)).symm
  refine ((h1.tendsto ξ).comp tendsto_snd).congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_pure.2 rfl : ∀ᶠ q in pure (t, ⟨v, e⟩),
    q = ((t, ⟨v, e⟩) : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier))] with q hq
  rw [hq, huv]
  rfl

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {K : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

open Classical in
/-- **The sum near a frozen solution** is the mean of the sums for the branches that it solves. -/
theorem exists_forall_hasSumNear_of_isFrozenNear (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, ∀ J', Γ.IsFrozenNear t u J' →
        ∀ T : ℝ × BareMap (range i) → ℚ, (∀ q, eulerCharacteristic q.2.carrier < n → T q = 0) →
        (∀ᶠ q in nearbyAt σ J t u, q.1 ≠ t → q.2 ∈ Γ.solutions 𝒜 n q.1 → ∀ k,
          u.IsHolomorphic (Γ.branch t u k) → q.2.IsHolomorphic (fun _ => J' k q.1) → ∀ v,
            v.IsHolomorphic (fun _ => J' k q.1) → q.2.IsIsomorphic v → T q = T (q.1, v)) →
        ∀ x : Fin Γ.number → ℚ, (∀ k, u.IsHolomorphic (Γ.branch t u k) →
          IsSmoothFamily (J' k) t ∧ (σ t).IsTamed (J' k t) ∧ u.IsHolomorphic (fun _ => J' k t) ∧
            HasSignedSum σ J closes (J' k) T t u (x k) ∧ ∀ᶠ q in nearbyAt σ J t u,
              q.2.IsHolomorphic (fun _ => J' k q.1) → q.1 = t → q.2.IsIsomorphic u) →
          HasSumNear (Γ.solutions 𝒜 n) (HasWeight closes Γ) T t u
            ((∑ k, if u.IsHolomorphic (Γ.branch t u k) then x k else 0) / Γ.number) ∧
            ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.1 = t → q.2.IsIsomorphic u := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_symm hJ hσ hσ' hi hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_near_le hJ hσ hσ' hK hε₀ hA
  refine ⟨min ε₁ ε₂, by positivity, fun J₀ Γ hΓ t ht u hu J' hJ' T hT hTv x hx => ?_⟩
  have hsmall {δ : ℝ} (hδ : min ε₁ ε₂ ≤ δ) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x) := fun t ht u k p x =>
    isWithin_mono (hσ t) (by positivity) hδ (hΓ t ht u k p x)
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  have hclass : {q : ℝ × BareMap (range i) | ∃ A ∈ 𝒜, HasClass (range i) q.2.toFun A} ∈
      nearbyAt σ J t u := mem_iSup.2 fun P => mem_map.2 ((tendsto_snd.eventually
    (eventually_hasClass ⟨(hi t).1.isEmbedding, hc⟩ u P)).mono fun q hq =>
      hu.2.2.imp fun B hB => ⟨hB.1, (hq B).2 hB.2⟩)
  have hsym := h₁ J₀ Γ (hsmall (min_le_left _ _)) t ht u hu J'
    fun k hk => ⟨(hx k hk).1, (hx k hk).2.1, (hx k hk).2.2.1⟩
  have hle := h₂ J₀ Γ (hsmall (min_le_right _ _)) t ht u
  obtain ⟨hJ₁, O, hO, hOn, hO'⟩ := id hJ'
  have hOu : ∀ᶠ q in nearbyAt σ J t u, q ∈ O := mem_iSup.2 fun P => mem_map.2 (hOn _ hO P)
  refine ⟨hasSumNear_of_hasSignedSum hJ' hsym hclass hle (fun s v => hT (s, v)) ?_
    fun k hk => (hx k hk).2.2.2.1, ?_⟩
  · have h1 : ∀ᶠ q in nearbyAt σ J t u, ∀ k, u.IsHolomorphic (Γ.branch t u k) →
        IsAlmostComplexStructure (J' k q.1) := eventually_all.2 fun k => by
      by_cases hk : u.IsHolomorphic (Γ.branch t u k)
      · exact ((tendsto_fst.mono_left (nearbyAt_le t u)).eventually (hJ₁ k hk)).mono
          fun q hq _ => hq
      · exact .of_forall fun q h => absurd h hk
    filter_upwards [hOu, hclass, h1, hTv] with q h2 h3 h4 h5 hqt k hk hq v hv
    by_cases hn : n ≤ eulerCharacteristic q.2.carrier
    · obtain ⟨π, hπ⟩ := hO' q h2
      obtain ⟨e, he, h6⟩ := (isomorphism _).symm hv
      exact h5 hqt ⟨⟨π k, (isHolomorphic_congr fun p => hπ k hk p _ mem_connectedComponent).2 hq⟩,
        hn, h3⟩ k hk hq v (hq.comp he h6 fun _ => (h4 k hk).comp_self) hv
    · obtain ⟨e, -, -⟩ := hv
      rw [hT q (not_le.1 hn), hT (q.1, v)]
      exact (eulerCharacteristic_eq_of_homeomorph e.toHomeomorph).symm.trans_lt (not_le.1 hn)
  · have h1 : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, ∀ k, u.IsHolomorphic (Γ.branch t u k) →
        q.2.IsHolomorphic (fun _ => J' k q.1) → q.1 = t → q.2.IsIsomorphic u :=
      eventually_all.2 fun k => by
        by_cases hk : u.IsHolomorphic (Γ.branch t u k)
        · filter_upwards [hle (hx k hk).2.2.2.2] with q hq _ using hq
        · exact .of_forall fun q h => absurd h hk
    have h2 : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.2 ∈ Γ.solutions 𝒜 n q.1 := by
      rw [near]
      exact mem_inf_of_right (mem_principal_self _)
    filter_upwards [hsym, h1, hle hOu, h2] with q h3 h4 h5 ⟨⟨j, hj⟩, _⟩
    obtain ⟨π, hπ⟩ := hO' q h5
    have h6 := h3 π (fun k hk p => hπ k hk p _ mem_connectedComponent) j hj
    refine h4 _ h6 ((isHolomorphic_congr fun p => hπ _ h6 p _ mem_connectedComponent).1 ?_)
    rwa [π.apply_symm_apply]

/-- **The sum near a crossing** does not depend on the time. -/
theorem exists_forall_hasSumNear (hcl : IsSpinTest closes) (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ t, IsRealVolumeForm (J t) i (Ω t)) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t m, J₀ t (i m) = J t (i m)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Ioo (0 : ℝ) 1, IsFlat J₀ i K t →
        (∀ᶠ s in 𝓝[≠] t, ∀ v ∈ Γ.solutions 𝒜 n s, IsClean E v) →
        ∀ u ∈ Γ.solutions 𝒜 n t, IsCrossing closes Γ t u → ∀ T : ℝ × BareMap (range i) → ℚ,
          IsCurveValue J i o T →
          (∀ q, eulerCharacteristic q.2.carrier < n → T q = 0) →
            (∃ x, HasSumNear (Γ.solutions 𝒜 n) (HasWeight closes Γ) T t u x) ∧
              ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.1 = t → q.2.IsIsomorphic u := by
  obtain ⟨ε₁, hε₁, h₁⟩ :=
    exists_forall_hasSumNear_of_isFrozenNear (closes := closes) hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_isNearlyHolomorphic (L := range i) hJ hσ hσ' hK
  refine ⟨min ε₁ (min ε₂ ε₀), by positivity, fun J₀ Γ hJ₀ hΓ t ht hflat hclean u hu h T hT hT' =>
    ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have hsmall {δ : ℝ} (hδ : min ε₁ (min ε₂ ε₀) ≤ δ) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x) := fun t ht u k p x =>
    isWithin_mono (hσ t) (by positivity) hδ (hΓ t ht u k p x)
  obtain ⟨J', hJ', ⟨K', hK', hd, hJK⟩, himm, hk⟩ := h
  -- the curve lies in `K`
  have huK : ∀ p, u.toFun p ∈ K := by
    obtain ⟨⟨k, hk⟩, hu⟩ := hu
    exact (hA t ht' u _ (fun p =>
      hsmall ((min_le_right _ _).trans (min_le_right _ _)) t ht' u k p _) hk hu.1 hu.2).1
  have hhol (k) (hk' : u.IsHolomorphic (Γ.branch t u k)) : u.IsHolomorphic fun _ => J' k t := by
    obtain ⟨-, -, ⟨s, hs⟩, -⟩ := hk k hk'
    exact hs.isHolomorphic
  have hJ'' (k s m) : J' k s (i m) = J s (i m) :=
    (hJK k s _ fun h => hd.le_bot ⟨h, mem_range_self m⟩).trans (hJ₀ s m)
  have huk (k) (hk' : u.IsHolomorphic (Γ.branch t u k)) (p) : IsWithin (σ t) (J t) ε₂ (u.toFun p)
      (J' k t (u.toFun p)) (J t (u.toFun p)) := by
    obtain ⟨-, O, hO, -, hO'⟩ := hJ'
    obtain ⟨π, hπ⟩ := hO' _ hO
    rw [← hπ k hk' p _ mem_connectedComponent]
    exact hsmall ((min_le_right _ _).trans (min_le_left _ _)) t ht' _ _ _ _
  -- the sums for the branches
  have hx (k) : ∃ x, u.IsHolomorphic (Γ.branch t u k) → HasSignedSum σ J closes (J' k) T t u x ∧
      ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' k q.1) → q.1 = t →
        ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = u.toFun := by
    by_cases hk' : u.IsHolomorphic (Γ.branch t u k)
    swap
    · exact ⟨0, fun h => absurd h hk'⟩
    obtain ⟨hJk, htame, ⟨s, hs⟩, w, hw, hnode⟩ := hk k hk'
    have h4 : ∀ᶠ s in 𝓝 t, ∀ m v w, threefoldDeriv (E := E) i m v =
        structureAt (J' k s) (i m) (threefoldDeriv i m w) → v = 0 :=
      htame.mono fun s hs m v w h => eq_zero_of_threefoldDeriv_eq (hi s) hs h
    have h5 : ∀ᶠ s in 𝓝 t, ∃ Ω, IsRealVolumeForm (J' k s) i Ω :=
      (htame.and (hJ'.1 k hk')).mono fun s ⟨hs, hs'⟩ =>
        (hΩ s).exists_of_isTamed (hJ s).isAlmostComplexStructure hs' (hσ s) hs fun m => hJ'' k s m
    have h6 : IsFlat (J' k) i (range u.toFun) t := fun m hm => by
      obtain ⟨p, hp⟩ := hm
      exact (hflat.congr hK' hd fun s x hx => hJK k s x hx) m (hp ▸ huK p)
    have h7 := h₂ t ht' (J' k) hJk u huK (huk k hk')
    have h8 := hT.congr (hJ'' k)
    obtain ⟨h9, h10⟩ | ⟨h9, h10⟩ := hnode
    · obtain ⟨⟨x, hx⟩, hx'⟩ := exists_hasSignedSum_of_isHyperbolic (hi t) hc hcl hJk
        htame.self_of_nhds h4 h5 h6 himm hs hw h7 h8 h9 h10
      exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
    · obtain ⟨⟨x, hx⟩, hx'⟩ := exists_hasSignedSum_of_isElliptic (hi t) hc hcl hJk
        htame.self_of_nhds h4 h5 h6 himm hs hw h7 h8 h9 h10
      exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
  choose x hx using hx
  obtain ⟨h3, h4⟩ := h₁ J₀ Γ (hsmall (min_le_left _ _)) t ht' u hu J' hJ' T hT' (by
      have h3 : ∀ᶠ q in nearbyAt σ J t u, q.1 ≠ t → ∀ v ∈ Γ.solutions 𝒜 n q.1, IsClean E v :=
        (tendsto_fst.mono_left (nearbyAt_le t u)).eventually (eventually_nhdsWithin_iff.1 hclean)
      filter_upwards [h3] with q h3 hqt hqs k hk' hq v hv hqv
      exact (hT.congr (hJ'' k)).eq_of_isIsomorphic (h3 hqt _ hqs) ⟨hq.1, fun p _ => hq.2 p⟩
        ⟨hv.1, fun p _ => hv.2 p⟩ hqv) x fun k hk' => by
    refine ⟨(hk k hk').1, (hk k hk').2.1.self_of_nhds, hhol k hk', (hx k hk').1, ?_⟩
    rw [nearbyAt_eq]
    filter_upwards [inf_le_left (a := around t u) (hx k hk').2] with q hq hq' hqt
    obtain ⟨e, he⟩ := hq hq' hqt
    refine isIsomorphic_of_comp_eq (hJ'.1 k hk').self_of_nhds (hqt ▸ hq') (hhol k hk') himm
      (e := e.symm) (funext fun p => ?_)
    rw [← he, comp_apply, comp_apply, e.apply_symm_apply]
  exact ⟨⟨_, h3⟩, h4⟩

end BareCurves
