/-
Near the ends of a generic path the solutions have no nodes.
-/
import Canon.Lemmas.BareCurves.CleanPart
import Canon.Lemmas.BareCurves.CompactSolutions
import Canon.Lemmas.BareCurves.MeanDistance
import Canon.Lemmas.BareCurves.NearCurveMaps
import Canon.Lemmas.BareCurves.Value.Basic

/-!
# The ends of a path

For a short time a path of perturbations may be near a regular perturbation.  Then its solutions at
these times have no nodes: they have no double points at the boundary, and do not meet the threefold
elsewhere.

## Main result

* `BareCurves.exists_forall_injOn_boundary`: the solutions near the ends of the path.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Structures that are near each other for a tame structure are near each other. -/
private theorem exists_norm_sub_le {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hσ : σ.IsTamed J) (x : X) : ∃ C, ∀ η, 0 ≤ η → ∀ J₁ J₂ : EndoField E X,
      IsWithin σ J η x (J₁ x) (J₂ x) → ‖structureAt J₁ x - structureAt J₂ x‖ ≤ C * η := by
  let f : E [⋀^Fin 2]→L[ℝ] ℝ := σ.toFun x
  obtain ⟨c, hc, hcu⟩ := exists_mul_sq_le f (structureAt J x) fun v hv => hσ x v hv
  have h1 (v : E) : f ![v, structureAt J x v] ≤ ‖f‖ * ‖structureAt J x‖ * ‖v‖ ^ 2 := by
    refine (le_abs_self _).trans ((abs_apply_two_le f v _).trans ?_)
    have := mul_le_mul_of_nonneg_left ((structureAt J x).le_opNorm v)
      (by positivity : 0 ≤ ‖f‖ * ‖v‖)
    linarith
  set M := ‖f‖ * ‖structureAt J x‖
  have hM : 0 ≤ M := by positivity
  refine ⟨√(M / c), fun η hη J₁ J₂ h => ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun v => (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_⟩
  have h2 : c * ‖(structureAt J₁ x - structureAt J₂ x) v‖ ^ 2 ≤ η ^ 2 * (M * ‖v‖ ^ 2) :=
    (hcu _).trans ((h v).trans (mul_le_mul_of_nonneg_left (h1 v) (sq_nonneg η)))
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀' hc]
  linarith

/-- A structure near `J t₀` is near `J t` for the times `t` near `t₀`. -/
private theorem eventually_isWithin_four_mul {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J : ℝ → EndoField E X} (hσ' : IsContinuousFamily σ J) {t₀ : ℝ} (hJ : IsSmoothFamily J t₀)
    (hσ : (σ t₀).IsTamed (J t₀)) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ∀ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsWithin (σ t₀) (J t₀) ε x A (J t₀ x) → IsWithin (σ t) (J t) (4 * ε) x A (J t x) := by
  obtain ⟨δ, hδ, -, h⟩ := hσ'.exists_forall_le_two_mul hJ.isAlmostComplexStructure hσ hK one_pos
  filter_upwards [h, hJ.eventually_isWithin hσ hK (lt_min hδ hε)] with t h1 h2 x hx A hA v
  have h3 := h1 x hx (J t x) (isWithin_mono hσ (lt_min hδ hε).le (min_le_left _ _) (h2 x hx))
  have h4 := isWithin_two_mul hσ (isWithin_symm hA)
    (isWithin_symm (isWithin_mono hσ (lt_min hδ hε).le (min_le_right _ _) (h2 x hx)))
  have h5 := mul_le_mul_of_nonneg_left (h3 v).1 (sq_nonneg (2 * ε))
  linarith [(h3 ((A - J t x) v)).2, h4 v]

variable [T2Space X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **The ends of a path**: near them the solutions have no nodes.  For a short time the path is
near the regular perturbation `Λ`, in the mean along nearly holomorphic maps to `K`, and equal to
`J' δ` off `S`. -/
theorem exists_forall_injOn_boundary (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)
    {J' : ℝ → ℝ → EndoField E X}
    (hJ' : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ t, IsAlmostComplexStructure (J' δ t))
    (hJJ : ∀ η > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ t x, IsWithin (σ t) (J t) η x (J' δ t x) (J t x))
    (hJL : ∀ x, ∃ C, ∃ N ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x), ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith C (structureInChart (J' δ t) x) N) :
    ∃ ε > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ Λ : StaticFamily (σ t₀) (J t₀) (range i), Λ.IsSmall ε →
      IsRegularFor closes 𝒜 n Λ → ∀ S, IsClosed S → Disjoint S (range i) → ∃ ε' > 0,
        ∀ᶠ δ in 𝓝[>] 0, ∀ Γ : Family σ J (J' δ) (range i),
          (∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| ≤ δ →
            (∀ u k p, ∀ x ∉ S, Γ.branch t u k p x = J' δ t x) ∧
              ∀ u, IsNearlyHolomorphic (σ t) (J t) u → (∀ p, u.toFun p ∈ K) → ∀ k, ∃ k',
                IsMeanWithin (σ t) (J t) ε' u (Γ.branch t u k) (Λ.branch () u k')) →
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
            IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
          ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| ≤ δ → ∀ u ∈ Γ.solutions 𝒜 n t,
            InjOn u.toFun ((𝓡∂ 2).boundary u.carrier) ∧
              ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i := by
  obtain ⟨ε₁, hε₁, hlim⟩ := exists_forall_exists_isCurveLimit.{0} hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, hnh⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve hJ hσ hσ' hK hε₀ hA
  obtain ⟨ε, hε, hε₁', hε₂', hε₀'⟩ : ∃ ε > 0, 4 * ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₀ :=
    ⟨min (ε₁ / 4) (min ε₂ ε₀), by positivity, by linarith [min_le_left (ε₁ / 4) (min ε₂ ε₀)],
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ε, hε, fun t₀ ht₀ Λ hΛε hΛ S hS hSd => ?_⟩
  by_contra! hcon
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1
    (eventually_isWithin_four_mul hσ' (hJ t₀) (hσ t₀) hK hε)
  -- a sequence of solutions with nodes
  have h1 (m : ℕ) := ((hcon (1 / (m + 1)) (by positivity)).and_eventually
    ((hJJ (1 / (m + 1)) (by positivity)).and
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (min (1 / 2) r) (1 / (m + 1)))))).exists
  choose δ h1 hδJ hδ using h1
  choose Γ hΓ hΓs t ht htδ u hu hbad using h1
  choose hk hn hA' using hu
  choose k hk using hk
  have hne (m : ℕ) : Nonempty (u m).carrier := by
    by_contra h
    have := not_nonempty_iff.1 h
    obtain ⟨p, -⟩ := hbad m fun p => isEmptyElim p
    exact h ⟨p⟩
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : Tendsto (fun m : ℕ => (1 / (m + 1) : ℝ)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hδ' (m : ℕ) : δ m ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨(hδ m).1, (hδ m).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have htl : Tendsto t l (𝓝 t₀) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun m => dist_nonneg) (fun m => (htδ m).trans ((hδ m).2.le.trans (min_le_right _ _))) hl)
  have hu' (m : ℕ) : IsNearCurve σ J 𝒜 n ε (t m) (u m) ((Γ m).branch (t m) (u m) (k m)) :=
    ⟨ht m, (Γ m).comp_self _ _ _, fun p => hΓs m _ (ht m) _ _ _ _, hk m, hn m, hA' m⟩
  have hnh (m : ℕ) := hnh _ _ _ ((hu' m).mono hσ hε.le hε₂')
  -- its limit
  obtain ⟨t', -, v, P, ψ, hv, -⟩ := hlim l t u _ fun m => (hu' m).mono hσ hε.le (by linarith)
  obtain rfl := tendsto_nhds_unique htl (tendsto_fst.comp hv.tendsto)
  obtain ⟨m, hvn, hvA⟩ := hv.eventually_hasClass.exists
  replace hvn := (hn m).trans hvn
  replace hvA := (hA' m).imp fun A hA => And.intro hA.1 (hvA A hA.2)
  choose μ hμ using fun m => (isTameMap_zero (hnh m).1.1 fun p =>
    (hnh m).1.areaDensity_nonneg (hJ _).isAlmostComplexStructure (hσ _) p).exists_isAreaMeasure
  choose k' hk' using fun m => (hΓ m (t m) (ht m) (htδ m)).2 (u m) (hnh m).1 (hnh m).2 (k m)
  choose g hg hgμ hgw using fun m => hk' m (μ m) (hμ m)
  have hgl : Tendsto (fun m => ∫ p, g m p ^ 2 ∂μ m) l (𝓝 0) := by
    refine squeeze_zero (fun m => MeasureTheory.integral_nonneg fun p => sq_nonneg _)
      (fun m => (hgμ m).trans (mul_le_mul_of_nonneg_left (add_le_add_right (hA _ (ht m) (u m) _
        (fun p => isWithin_mono (hσ _) hε.le hε₀' ((hu' m).isWithin p)) (hk m) (hn m) (hA' m)).2 1)
        (sq_nonneg _))) ?_
    simpa using (hl.pow 2).mul_const (1 + a)
  obtain ⟨k₀, hk₀⟩ := Λ.exists_forall_eventually_isWithin (hσ t₀) l
    (fun m => ((), ⟨u m, ψ m⟩)) (Tendsto.prodMk tendsto_const_nhds (tendsto_snd.comp hv.tendsto))
    k' hK
  have hvΛ : v.IsHolomorphic (Λ.branch () v k₀) := hv.isHolomorphic
    (fun m => Λ.branch () (u m) (k' m)) g μ _ (fun m p => isWithin_mono (hσ _) (by positivity) hε₁'
      (hrN (mem_ball.2 ((htδ m).trans_lt ((hδ m).2.trans_le ((min_le_left _ _).trans
        (min_le_right _ _))))) _ ((hnh m).2 p) _ (hΛε _ _ _ _ _))) hμ hg hgw hgl
    (Λ.comp_self _ _ _) (Λ.contMDiff _ _ _) fun O hO hPO η hη =>
      (hk₀ O hO hPO η hη).mono fun m h p hp => h p hp _ ((hnh m).2 _)
  have hvc := (hΛ v ⟨⟨k₀, hvΛ⟩, hvn, hvA⟩).1
  have hvb (p : v.carrier) (h : v.toFun p ∈ range i) : p ∈ (𝓡∂ 2).boundary v.carrier := by
    by_contra hp
    exact hvc.2.2.2 p ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.2 hp) h
  obtain ⟨S₀, hS₀, hS₀d, hS₀b⟩ := Λ.exists_support
  -- a neighbourhood of the part over the supports
  have hJ₀ := (hJ t₀).isAlmostComplexStructure
  have hSi : Disjoint (S ∪ S₀) (range i) := disjoint_union_left.2 ⟨hSd, hS₀d⟩
  have hvJ (p : v.carrier) (hp : v.toFun p ∉ S ∪ S₀) :
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun p (EuclideanSpace.single 0 (1 : ℝ)) = J t₀ (v.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun p (EuclideanSpace.single 1 (1 : ℝ))) := by
    rw [← hS₀b () v k₀ p _ fun h => hp (.inr h)]
    exact hvΛ.2 p
  obtain ⟨W, hW, hSW, hWi⟩ := normal_exists_closure_subset ((hS.union hS₀).preimage
    v.continuous_toFun) (hc.preimage v.continuous_toFun).isOpen_compl
    fun p hp h => disjoint_left.1 hSi hp h
  have h𝒰 := eventually_injOn_and_mem_boundary (hi t₀) hc hJ₀ (hσ t₀) hvΛ.1 (fun p hp =>
    hvJ p fun h => disjoint_left.1 hSi h (v.mapsTo_boundary hp)) hvc.2.2.1 isClosed_univ
    hvc.2.1.injOn fun p _ => hvb p
  have hJt (x : X) : Tendsto (fun m => structureAt (J' (δ m) (t m)) x) l
      (𝓝 (structureAt (J t₀) x)) := by
    obtain ⟨_, _, B, hB, htB, hBx⟩ :=
      hσ'.exists_nearby (hJ t₀) hσ (isCompact_singleton (x := x)) one_pos
    obtain ⟨C, hC⟩ := exists_norm_sub_le (hσ t₀) x
    have h1 : Tendsto (fun m => structureAt (J' (δ m) (t m)) x - structureAt (J (t m)) x) l
        (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun m : ℕ => C * (2 * (1 / (m + 1)))) ?_ (by
        simpa using (hl.const_mul 2).const_mul C)
      filter_upwards [htl.eventually (hB.mem_nhds htB)] with m hm
      exact hC _ (by positivity) _ _ ((hBx _ hm x rfl).2 _ _ _ (hδJ m (t m) x))
    simpa using h1.add ((hJ t₀).tendsto_structureAt htl x)
  obtain ⟨m, O, e, hO, hei, hes, hed, ⟨w', hw', hws, hwb, hwe⟩, he⟩ := (exists_map_of_approach
    (l := (l : Filter ℕ)) (J' := fun m => J' (δ m) (t m)) (v := fun m => ⟨u m, ψ m⟩) (hi t₀) hc hJ₀
    (hσ t₀) (hS.union hS₀) hvΛ.1 (fun p hp => ⟨hvJ p hp, hvc.2.2.1 p, fun q h => hvc.2.1 h, hvb p⟩)
    (.of_forall fun m => hJ' _ (hδ' m) _) (fun p _ => hJt _) (fun p _ => by
      obtain ⟨C, B, hB, h⟩ := hJL (v.toFun p)
      exact ⟨C, B, hB, .of_forall fun m => h _ (hδ' m) _ (ht m)⟩)
    ((tendsto_snd.comp hv.tendsto).mono_right inf_le_left) (.of_forall fun m => ⟨(hk m).1,
      fun p hp => by
      rw [← (hΓ m (t m) (ht m) (htδ m)).1 (u m) (k m) p _ fun h => hp (.inl h)]
      exact (hk m).2 p⟩) hW hSW h𝒰 hc.isOpen_compl (image_subset_iff.2 hWi)).exists
  obtain ⟨hinj, -, hwi⟩ := hw' hws hwb
  have hpre {y : (u m).carrier} (hy : (u m).toFun y ∈ range i) :
      ∃ p ∈ O, e p = y ∧ w' p = (u m).toFun y := by
    by_contra! h
    refine he y (fun ⟨p, hp, hpy⟩ => h p (hO hp) hpy ?_) hy
    rw [← hpy]
    exact (hwe p (hO hp)).symm
  obtain ⟨y, hy, hyi⟩ := hbad m fun y hy y' hy' h => by
    obtain ⟨p, -, rfl, hp⟩ := hpre ((u m).mapsTo_boundary hy)
    obtain ⟨p', -, rfl, hp'⟩ := hpre ((u m).mapsTo_boundary hy')
    rw [hinj trivial trivial (hp.trans (h.trans hp'.symm))]
  obtain ⟨p, hpO, rfl, hp⟩ := hpre hyi
  have h1 := hwi p trivial (hp ▸ hyi)
  rw [← (𝓡∂ 2).compl_boundary] at hy
  exact hy ((mem_boundary_iff_of_isOpenEmbedding hei ⟨p, hpO⟩).2
    ((mem_boundary_iff_of_isOpenEmbedding O.isOpenEmbedding' ⟨p, hpO⟩).1 h1))

end BareCurves
