/-
Lemmas only: the sum over the solutions near a clean regular one.
-/
import Canon.Lemmas.BareCurves.CleanFamily
import Canon.Lemmas.BareCurves.SteadyValues
import Canon.Lemmas.BareCurves.WallSum

/-!
# The sum over the solutions near a clean regular one

Near a clean regular curve there is one curve for each time.  So the sum over the solutions near a
clean regular solution does not depend on the time: it is the value of this solution, with its
weight.

## Main results

* `BareCurves.hasSignedSum_of_isClean`: the sum near a clean regular curve.
* `BareCurves.exists_forall_hasSumNear_of_isClean`: the sum near a clean regular solution.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **The sum near a clean regular curve** is its value, with its sign.  The curves near it are
clean, and at the same time they are isomorphic to it. -/
theorem hasSignedSum_of_isClean (hcl : IsSpinTest closes) {σ₀ : SymplecticForm 𝓘(ℝ, E) X}
    (hi : σ₀.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {J' : ℝ → EndoField E X}
    {t : ℝ} (hJ : IsSmoothFamily J' t) (hσ : σ₀.IsTamed (J' t))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm (J' t) i Ω)
    {u : BareMap (range i)} (hu : IsClean E u) {ε : ℤˣ}
    (hs : HasSignFor (J' t) i closes u.toFun ε)
    (hn : ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      IsNearlyHolomorphic (σ t) (J t) q.2) {T : ℝ × BareMap (range i) → ℚ}
    (hT : IsCurveValue J' i o T) :
    HasSignedSum σ J closes J' T t u ((ε : ℤ) * T (t, u)) ∧ ∀ᶠ q in around t u,
      q.2.IsHolomorphic (fun _ => J' q.1) → IsClean E q.2 ∧ (q.1 = t → q.2.IsIsomorphic u) := by
  have hJ' : ∀ᶠ s in 𝓝 t, IsAlmostComplexStructure (J' s) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  obtain ⟨O, w, hO, ht, hw0, hw, hwO, hnear⟩ :=
    exists_cleanFamily hcl hi hc hJ hσ hu (hΩ.isRealVolume hs.contMDiff) hs
  replace hO := hO.mem_nhds ht
  have hwt : Tendsto (fun s => (s, w s)) (𝓝 t) (𝓝 t ×ˢ nearTangent E u.toFun) := by
    have h1 := tendsto_nearTangent hO hw
    rw [hw0] at h1
    exact tendsto_id.prodMk h1
  -- the curves at nearby times
  have hex : ∀ᶠ s in 𝓝 t, ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' s) ∧
      ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ e = w s := by
    filter_upwards [eventually_mem_nhds_iff.2 hO, hJ'] with s hs hJs
    obtain ⟨h1, h2, h3⟩ := hwO s (mem_of_mem_nhds hs)
    obtain ⟨v, e, hv, he⟩ := exists_bareMap_of_hasComplexPlaneAt hJs (w := w s) (fun p =>
      (hw.contMDiffAt (x := (s, p)) (prod_mem_nhds hs univ_mem)).comp p
        (contMDiffAt_const.prodMk contMDiffAt_id)) h1 h2 h3
    exact ⟨v, hv, e, he⟩
  have : Nonempty (BareMap (range i)) := ⟨u⟩
  choose! a hwa using fun s (hs : ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' s) ∧
    ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ e = w s) => hs
  replace hwa := hex.mono hwa
  have ha : ∀ F ∈ around t u, ∀ᶠ s in 𝓝 t, (s, a s) ∈ F := fun F hF => by
    filter_upwards [hwa, hwt.eventually (eventually_mem_around hi hu.2.2.1 hJ hσ hs hF)]
      with s ⟨h1, e, he⟩ h2 using h2 _ e h1 he
  have hclean : ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) → IsClean E q.2 ∧
      HasSignFor (J' q.1) i closes q.2.toFun ε ∧
        ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1 :=
    mem_iSup.2 fun P => mem_map.2 (hnear P)
  have hfst : Tendsto Prod.fst (around t u) (𝓝 t) :=
    tendsto_iSup.2 fun P => tendsto_map'_iff.2 tendsto_fst
  have hTa : ∀ᶠ s in 𝓝 t, T (s, a s) = T (t, u) := by
    filter_upwards [hwa, hwt.eventually (hT.eventually_eq hu ⟨hs.contMDiff, fun p _ =>
      hs.isHolomorphic.2 p⟩), hwt.eventually (eventually_isOrientedDiffeo hJ hu.2.2.1
        hs.isHolomorphic)] with s ⟨h1, e, he⟩ h2 h3
    exact h2 (a s) e ⟨h1.1, fun p _ => h1.2 p⟩ (h3 _ e h1 he) he
  refine ⟨hasSignedSum_of_pair (a := a) (b := a) (Z := ∅) (ε' := 1) ?_ ?_ (by simp) (by simp) ?_ ?_,
    ?_⟩
  · exact nhdsWithin_le_nhds ((hwa.and (ha _ hclean)).mono fun s hs => ⟨hs.1.1, (hs.2 hs.1.1).2.1⟩)
  · rw [nearbyAt_eq]
    refine tendsto_inf.2 ⟨fun F hF => nhdsWithin_le_nhds (ha F hF), tendsto_principal.2 ?_⟩
    exact nhdsWithin_le_nhds ((hwa.and (ha _ hn)).mono fun s hs => hs.2 hs.1.1)
  · rw [nearbyAt_eq]
    refine inf_le_left (a := around t u) ?_
    filter_upwards [hclean, hfst.eventually hwa, hfst.eventually (ha _ hclean),
      hfst.eventually hJ'] with q h2 ⟨h3, e, he⟩ h4 h5 hq
    obtain ⟨-, -, e', he'⟩ := h2 hq
    refine .inl (isIsomorphic_of_comp_eq h5 hq h3 (h4 h3).1.2.2.1 (e := e'.symm.trans e)
      (funext fun x => ?_))
    have h7 := congrFun (he.trans he'.symm) (e'.symm x)
    rwa [comp_apply, comp_apply, e'.apply_symm_apply] at h7
  · exact nhdsWithin_le_nhds (hTa.mono fun s hs => .inl ⟨hs, notMem_empty s⟩)
  · filter_upwards [hclean] with q h1 hq
    obtain ⟨h2, -, e, he⟩ := h1 hq
    refine ⟨h2, fun hqt => isIsomorphic_of_comp_eq hJ'.self_of_nhds (hqt ▸ hq) hs.isHolomorphic
      hu.2.2.1 (e := e.symm) (funext fun x => ?_)⟩
    rw [hqt, hw0] at he
    rw [← he, comp_apply, comp_apply, e.apply_symm_apply]

variable [SecondCountableTopology X] {K : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

/-- **The sum near a clean regular solution** is its value, with its weight. -/
theorem exists_forall_hasSumNear_of_isClean (hcl : IsSpinTest closes)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ t, IsRealVolumeForm (J t) i (Ω t)) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, IsClean E u → ∀ J', Γ.IsFrozenNear t u J' →
        ∀ s : Fin Γ.number → ℤˣ, (∀ k, u.IsHolomorphic (Γ.branch t u k) →
          IsSmoothFamily (J' k) t ∧ (σ t).IsTamed (J' k t) ∧ (∀ r m, J' k r (i m) = J r (i m)) ∧
            HasSignFor (J' k t) i closes u.toFun (s k)) →
        ∀ T : ℝ × BareMap (range i) → ℚ, IsCurveValue J i o T →
          (∀ q, eulerCharacteristic q.2.carrier < n → T q = 0) →
          (∃ w, HasWeight closes Γ t u w ∧
            HasSumNear (Γ.solutions 𝒜 n) (HasWeight closes Γ) T t u (w * T (t, u))) ∧
            ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.1 = t → q.2.IsIsomorphic u := by
  obtain ⟨ε₁, hε₁, h₁⟩ :=
    exists_forall_hasSumNear_of_isFrozenNear (closes := closes) hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_isNearlyHolomorphic (L := range i) hJ hσ hσ' hK
  refine ⟨min ε₁ (min ε₂ ε₀), by positivity, fun J₀ Γ hΓ t ht u hu hclean J' hJ' s hs T hT hT' =>
    ?_⟩
  have hsmall {δ : ℝ} (hδ : min ε₁ (min ε₂ ε₀) ≤ δ) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x) := fun t ht u k p x =>
    isWithin_mono (hσ t) (by positivity) hδ (hΓ t ht u k p x)
  have huK : ∀ p, u.toFun p ∈ K := by
    obtain ⟨⟨k, hk⟩, hu⟩ := hu
    exact (hA t ht u _ (fun p =>
      hsmall ((min_le_right _ _).trans (min_le_right _ _)) t ht u k p _) hk hu.1 hu.2).1
  have huk (k) (hk : u.IsHolomorphic (Γ.branch t u k)) (p) : IsWithin (σ t) (J t) ε₂ (u.toFun p)
      (J' k t (u.toFun p)) (J t (u.toFun p)) := by
    obtain ⟨-, O, hO, -, hO'⟩ := hJ'
    obtain ⟨π, hπ⟩ := hO' _ hO
    rw [← hπ k hk p _ mem_connectedComponent]
    exact hsmall ((min_le_right _ _).trans (min_le_left _ _)) t ht _ _ _ _
  have hsum (k) (hk : u.IsHolomorphic (Γ.branch t u k)) :
      HasSignedSum σ J closes (J' k) T t u ((s k : ℤ) * T (t, u)) ∧ ∀ᶠ q in around t u,
        q.2.IsHolomorphic (fun _ => J' k q.1) → IsClean E q.2 ∧ (q.1 = t → q.2.IsIsomorphic u) := by
    obtain ⟨h1, h2, h3, h4⟩ := hs k hk
    obtain ⟨Ω', hΩ'⟩ := (hΩ t).exists_of_isTamed (hJ t).isAlmostComplexStructure
      h1.isAlmostComplexStructure (hσ t) h2 (h3 t)
    exact hasSignedSum_of_isClean hcl (hi t) hc h1 h2 hΩ' hclean h4
      (h₂ t ht (J' k) h1 u huK (huk k hk)) (hT.congr h3)
  obtain ⟨h3, h4⟩ := h₁ J₀ Γ (hsmall (min_le_left _ _)) t ht u hu J' hJ' T hT' (by
      have h3 : ∀ᶠ q in nearbyAt σ J t u, ∀ k, u.IsHolomorphic (Γ.branch t u k) →
          q.2.IsHolomorphic (fun _ => J' k q.1) → IsClean E q.2 := eventually_all.2 fun k => by
        by_cases hk : u.IsHolomorphic (Γ.branch t u k)
        · rw [nearbyAt_eq]
          exact inf_le_left (a := around t u) ((hsum k hk).2.mono fun q hq _ h => (hq h).1)
        · exact .of_forall fun q h => absurd h hk
      filter_upwards [h3] with q h3 _ _ k hk hq v hv hqv
      exact (hT.congr (hs k hk).2.2.1).eq_of_isIsomorphic (h3 k hk hq) ⟨hq.1, fun p _ => hq.2 p⟩
        ⟨hv.1, fun p _ => hv.2 p⟩ hqv) (fun k => (s k : ℤ) * T (t, u)) fun k hk => by
    refine ⟨(hs k hk).1, (hs k hk).2.1, (hs k hk).2.2.2.isHolomorphic, (hsum k hk).1, ?_⟩
    rw [nearbyAt_eq]
    exact inf_le_left (a := around t u) ((hsum k hk).2.mono fun q hq h => (hq h).2)
  refine ⟨⟨_, ⟨J', s, hJ', hu.1, fun k hk => (hs k hk).2.2.2, rfl⟩, ?_⟩, h4⟩
  classical
  convert h3 using 1
  rw [div_mul_eq_mul_div, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.sum_mul]
  refine congrArg (· / (Γ.number : ℚ)) (Finset.sum_congr rfl fun k _ => ?_)
  rw [finsum_eq_if]
  split_ifs <;> simp

end BareCurves
