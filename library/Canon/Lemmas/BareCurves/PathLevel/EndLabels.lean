/-
Labels that give the branches of a path of perturbations near its solutions at both ends.
-/
import Canon.Lemmas.BareCurves.Exact.BranchLabels
import Canon.Lemmas.BareCurves.Exact.SheetMean
import Canon.Lemmas.BareCurves.Freezing.Shell
import Canon.Lemmas.BareCurves.Linear.EndoFrame
import Canon.Lemmas.BareCurves.PathLevel.Marks
import Canon.Lemmas.BareCurves.PathLevel.Mass
import Canon.Lemmas.BareCurves.StructureNorm

/-!
# Labels at the ends of a path

The solutions of a path of perturbations at its ends may be isolated, and near them the branches
that they solve may be given by templates.  Then labels of all maps give these branches.  A label is
a mean over the domain of the map, so it does not depend on the point.

## Main results

* `BareCurves.Family.IsMarkedBy.exists_of_isIsomorphic`: isomorphic solutions are marked together.
* `BareCurves.exists_forall_isMarkedBy`: **labels at the ends**.
-/

open AlgebraicTopology Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {Γ : Family σ J J₀ L}

section Isomorphic

/-- Maps are near the isomorphic ones. -/
private theorem pure_le_nearbyAt {t : ℝ} {u v : BareMap L} (h : u.IsIsomorphic v)
    (hv : IsNearlyHolomorphic (σ t) (J t) v) : pure (t, v) ≤ nearbyAt σ J t u := by
  obtain ⟨e, he, h⟩ := h
  have h1 : pure (t, ⟨v, e⟩) ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u ∅ := by
    rw [← prod_pure_pure]
    exact Filter.prod_mono (pure_le_nhds t) (le_inf (BareMap.pure_le_exactApproach he h ∅)
      (by simpa using hv))
  exact le_iSup_of_le ∅ ((map_mono h1).trans' (by simp))

/-- **Isomorphic solutions** are marked by the same labels. -/
theorem Family.IsMarkedBy.exists_of_isIsomorphic {N : ℕ} {R : Fin N → EndoField E X}
    {D : Labels σ J L Γ.number (Fin N → ℝ)} {t : ℝ} {u v : BareMap L}
    {J' : Fin Γ.number → ℝ → EndoField E X} (h : Γ.IsMarkedBy R D t u J')
    (hJ' : ∀ k, u.IsHolomorphic (Γ.branch t u k) → u.IsHolomorphic fun _ => J' k t)
    (hσ : (σ t).IsTamed (J t)) (hv : IsNearlyHolomorphic (σ t) (J t) v) (huv : v.IsIsomorphic u) :
    ∃ π : Equiv.Perm (Fin Γ.number),
      (∀ k, v.IsHolomorphic (Γ.branch t v k) → v.IsHolomorphic fun _ => J' (π k) t) ∧
        Γ.IsMarkedBy R D t v fun k => J' (π k) := by
  obtain ⟨G, hG, hu, h⟩ := h
  have h1 := pure_le_nearbyAt huv.symm hv (mem_nearbyAt_of_isOpen hG hu)
  obtain ⟨e, he, hve⟩ := huv
  obtain ⟨π, hπ⟩ := exists_perm_of_isBiholomorphism Γ hσ hv he hve
  have h2 (k) (hk : v.IsHolomorphic (Γ.branch t v k)) :
      u.IsHolomorphic (Γ.branch t u (π.symm k)) := (hπ _).1 (by simpa using hk)
  refine ⟨π.symm, fun k hk => ?_, G, hG, h1, fun q hq => ?_⟩
  · obtain ⟨π', hπ'⟩ := h (t, u) hu
    have h3 (p) (x) (hx : x ∈ connectedComponent (u.toFun p)) := (hπ' _ (h2 k hk) p x hx).1
    refine (isHolomorphic_congr fun p => h3 (e p) _ ?_).1 (((isHolomorphic_congr fun p =>
      h3 p _ mem_connectedComponent).2 (hJ' _ (h2 k hk))).comp he hve (Γ.comp_self t u _))
    rw [← hve]
    exact mem_connectedComponent
  · obtain ⟨π', hπ'⟩ := h q hq
    exact ⟨π.symm.trans π', fun k hk => hπ' _ (h2 k hk)⟩

end Isomorphic

section Means

variable {μ : ℝ → ∀ v : BareMap L, Measure v.carrier} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {D : Labels σ J L Γ.number F}

variable (Γ μ) in
/-- The distance of the number `a` from the value of the linear function `c` at the branch `l`, in
the mean over the points of the domain whose images are in the component of `x`. -/
private def testMean (x : X) (c : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (a : ℝ) (t : ℝ) (v : BareMap L)
    (l : Fin Γ.number) : ℝ :=
  ∫ p, (connectedComponent x).indicator 1 (v.toFun p) *
    min 1 |c (Γ.branch t v l p x) - a| ∂μ t v

/-- Its value if the branch is equal to `A` at `x`. -/
private theorem testMean_eq {x : X} {c : (E →L[ℝ] E) →ₗ[ℝ] ℝ} {a t : ℝ} {v : BareMap L}
    {l : Fin Γ.number} {A : E →L[ℝ] E}
    (h : ∀ p, x ∈ connectedComponent (v.toFun p) → Γ.branch t v l p x = A) :
    testMean Γ μ x c a t v l =
      (∫ p, (connectedComponent x).indicator 1 (v.toFun p) ∂μ t v) * min 1 |c A - a| := by
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun p => ?_)
  by_cases hp : v.toFun p ∈ connectedComponent x
  · have h1 : x ∈ connectedComponent (v.toFun p) := by
      rw [← connectedComponent_eq hp]
      exact mem_connectedComponent
    simp only [h p h1]
  · simp [hp]

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The characteristic functions of components are continuous. -/
private theorem continuous_indicator [LocallyConnectedSpace X] (x : X) :
    Continuous ((connectedComponent x).indicator (1 : X → ℝ)) :=
  isClopen_connectedComponent.continuous_indicator continuous_one

/-- The distances converge with the branches. -/
private theorem tendsto_testMean (hμ : HasLimits σ J μ) {x : X} {c : (E →L[ℝ] E) →ₗ[ℝ] ℝ} {a t : ℝ}
    (hc : ∀ {Q : Type} [TopologicalSpace Q]
        (B : Q → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
        (Continuous fun q => Bundle.TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) x
          (B q)) → Continuous fun q => c (B q))
    {C : ℝ} (hC : ∀ ε, 0 ≤ ε → ∀ B B', IsWithin (σ t) (J t) ε x B B' → |c B - c B'| ≤ C * ε)
    {u : BareMap L} {P : Finset u.carrier}
    {l : Ultrafilter (ℝ × Σ v : BareMap L, u.carrier → v.carrier)}
    (hl : ↑l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P) {k k₀ : Fin Γ.number}
    (hk : Γ.IsBranchLimit D l t P id (fun _ => k) k₀) :
    Tendsto (fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier =>
      testMean Γ μ x c a q.1 q.2.1 k) l (𝓝 (testMean Γ μ x c a t u k₀)) := by
  have := ChartedSpace.locallyConnectedSpace E X
  have h1 (s : ℝ) (v : BareMap L) (k) : Continuous fun p => c (Γ.branch s v k p x) :=
    hc _ ((Γ.contMDiff s v k).continuous.comp (continuous_id.prodMk continuous_const))
  have h2 (v : BareMap L) := (continuous_indicator x).comp v.continuous_toFun
  have h3 : Continuous fun y : ℝ × ℝ => y.1 * min 1 |y.2 - a| := by fun_prop
  have h4 : ConvergesOff l P id (fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier =>
      (connectedComponent x).indicator (1 : X → ℝ) ∘ q.2.1.toFun)
      ((connectedComponent x).indicator 1 ∘ u.toFun) :=
    Sheets.convergesOff_comp (b := id) hl (continuous_indicator x)
  have h5 : ConvergesOff l P id (fun (q : ℝ × Σ v : BareMap L, u.carrier → v.carrier) p =>
      c (Γ.branch q.1 q.2.1 k p x)) fun p => c (Γ.branch t u k₀ p x) := fun O hO hP ε hε => by
    filter_upwards [hk O hO hP {x} isCompact_singleton (ε / (|C| + 1)) (by positivity)]
      with q hq p hp
    refine (hC _ (by positivity) _ _ ((hq p hp).2 x rfl)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self C]
  refine hμ.tendsto_integral (B := 1) (a := id) hl (fun q => h3.comp ((h2 _).prodMk (h1 _ _ _)))
    (.of_forall fun q p => ?_) (h3.comp ((h2 _).prodMk (h1 _ _ _)))
    (h4.comp₂ h5 (h2 _) (h1 _ _ _) h3)
  obtain ⟨h4, h5⟩ : 0 ≤ min 1 |c (Γ.branch q.1 q.2.1 k p x) - a| ∧
      min 1 |c (Γ.branch q.1 q.2.1 k p x) - a| ≤ 1 := ⟨by positivity, min_le_left _ _⟩
  show |(connectedComponent x).indicator (1 : X → ℝ) (q.2.1.toFun p) *
    (min 1 |c (Γ.branch q.1 q.2.1 k p x) - a|)| ≤ 1
  rw [abs_mul, abs_of_nonneg h4]
  refine mul_le_one₀ ?_ h4 h5
  by_cases hp : q.2.1.toFun p ∈ connectedComponent x <;> simp [hp]

/-- **Functions of the branches**, which are continuous together with them.  Near the curve `u` they
tell which of the fields `ξ` gives a branch. -/
private theorem exists_branchFunctions [FiniteDimensional ℝ E] [T2Space X]
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hμ : HasLimits σ J μ) (hμ' : ∀ t (u : BareMap L), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u))
    {t : ℝ} {u : BareMap L} (hu : IsNearlyHolomorphic (σ t) (J t) u)
    (hu' : ∀ p ∈ (𝓡∂ 2).interior u.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q))
    (hJ₀ : IsSmoothFamily J₀ t) (D : Labels σ J L Γ.number F) {ξ : Fin Γ.number → EndoField E X}
    (hξ : ∀ k k', (∀ p, ∀ x ∈ connectedComponent (u.toFun p),
        movedField ξ (J₀ t) (Pi.single k 1) x = movedField ξ (J₀ t) (Pi.single k' 1) x) →
          ∀ p, ∀ x ∈ connectedComponent (u.toFun p), ξ k x = ξ k' x) :
    ∃ (f : ℝ → BareMap L → Fin Γ.number → Fin Γ.number → ℝ) (c : Fin Γ.number → Fin Γ.number → ℝ),
      (∀ s v l k, 0 ≤ f s v l k) ∧
      (∀ (s : ℝ) (v : BareMap L) (P : Finset v.carrier)
        (l : Ultrafilter (ℝ × Σ v' : BareMap L, v.carrier → v'.carrier)) (k k₀ : Fin Γ.number),
        ↑l ≤ 𝓝 s ×ˢ nearly (σ s) (J s) v P → Γ.IsBranchLimit D l s P id (fun _ => k) k₀ →
          Tendsto (fun q : ℝ × Σ v' : BareMap L, v.carrier → v'.carrier => f q.1 q.2.1 k) l
            (𝓝 (f s v k₀))) ∧
      (∀ k k', 0 ≤ c k k') ∧ (∀ k, c k k = 1) ∧
      ∀ᶠ q in @nhds _ (mapTopology σ J L) (t, u),
        (∀ k k', c k k' ≠ 0 → ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p), ξ k' x = ξ k x) ∧
        ∀ k l, (∀ p, ∀ x ∈ connectedComponent (q.2.toFun p),
          Γ.branch q.1 q.2 l p x = movedField ξ (J₀ q.1) (Pi.single k 1) x) →
            f q.1 q.2 l = c k := by
  classical
  have := ChartedSpace.locallyConnectedSpace E X
  let := mapTopology σ J L
  let Z : Set X := ⋃ p, connectedComponent (u.toFun p)
  let A (k : Fin Γ.number) (s : ℝ) (x : X) := movedField ξ (J₀ s) (Pi.single k 1) x
  -- finitely many points tell the structures
  obtain ⟨T, hTZ, hT⟩ : ∃ T : Finset X, ↑T ⊆ Z ∧
      ∀ k k', (∀ x ∈ T, A k t x = A k' t x) → ∀ x ∈ Z, A k t x = A k' t x := by
    have h1 (k k') : ∃ T : Finset X, ↑T ⊆ Z ∧
        ((∀ x ∈ T, A k t x = A k' t x) → ∀ x ∈ Z, A k t x = A k' t x) := by
      by_cases h : ∀ x ∈ Z, A k t x = A k' t x
      · exact ⟨∅, by simp, fun _ => h⟩
      · push Not at h
        obtain ⟨x, hx, hne⟩ := h
        exact ⟨{x}, by simpa using hx, fun h => absurd (h x (by simp)) hne⟩
    choose T hTZ hT using h1
    exact ⟨Finset.univ.biUnion fun k => Finset.univ.biUnion (T k), by simpa using hTZ,
      fun k k' h => hT k k' fun x hx => h x (by simpa using ⟨k, k', hx⟩)⟩
  obtain ⟨m, R, c, -, -, hc, hcT, hcC⟩ := exists_endoFrame (E := E) T.finite_toSet.isCompact
  let g (k : Fin Γ.number) (s : ℝ) (v : BareMap L) (l : Fin Γ.number) : ℝ :=
    ∑ x ∈ T, ∑ i, testMean Γ μ x (c i x) (c i x (A k t x)) s v l
  let h (k k' : Fin Γ.number) (q : ℝ × BareMap L) : ℝ :=
    ∑ x ∈ T, ∑ i, (∫ p, (connectedComponent x).indicator 1 (q.2.toFun p) ∂μ q.1 q.2) *
      min 1 |c i x (A k q.1 x) - c i x (A k' t x)|
  have hgh {q : ℝ × BareMap L} {k l : Fin Γ.number} (hq : ∀ p, ∀ x ∈ connectedComponent
      (q.2.toFun p), Γ.branch q.1 q.2 l p x = A k q.1 x) (k') : g k' q.1 q.2 l = h k k' q :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => testMean_eq fun p => hq p x
  have hfst : Continuous (Prod.fst : ℝ × BareMap L → ℝ) :=
    ⟨fun U hU q hq P => tendsto_fst.eventually (hU.mem_nhds hq)⟩
  have hI (x : X) : Continuous fun q : ℝ × BareMap L =>
      ∫ p, (connectedComponent x).indicator 1 (q.2.toFun p) ∂μ q.1 q.2 :=
    isMapContinuous_iff.1 fun t u P => hμ.tendsto_integral_comp (continuous_indicator x)
  have hh (k k') : ContinuousAt (h k k') (t, u) := by
    refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun i _ =>
      (hI x).continuousAt.mul (tendsto_const_nhds.min (Tendsto.abs (Tendsto.sub_const ?_ _)))
    have h1 := hJ₀.tendsto_structureAt (hfst.tendsto (t, u)) x
    let c' : (E →L[ℝ] E) →ₗ[ℝ] ℝ := c i x
    have h2 : Continuous c' := c'.continuous_of_finiteDimensional
    exact (h2.tendsto _).comp ((h1.const_mul _).mul_const _)
  have h0 (k k') (hk : ∀ x ∈ Z, A k t x = A k' t x) : h k k' (t, u) = 0 :=
    Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun i _ => by simp [hk x (hTZ hx)]
  have h1 (k k') (hk : ¬ ∀ x ∈ Z, A k t x = A k' t x) : 0 < h k k' (t, u) := by
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ T, A k t x ≠ A k' t x := by
      by_contra! h
      exact hk (hT k k' h)
    obtain ⟨i, hi⟩ : ∃ i, c i x (A k t x) ≠ c i x (A k' t x) := by
      by_contra! h
      exact hne (by rw [← hcT x hx (A k t x), ← hcT x hx (A k' t x)]; simp only [h])
    have h2 (x : X) (i) : 0 ≤ (∫ p, (connectedComponent x).indicator 1 (u.toFun p) ∂μ t u) *
        min 1 |c i x (A k t x) - c i x (A k' t x)| :=
      mul_nonneg (integral_nonneg fun p => indicator_nonneg (fun _ _ => zero_le_one) _)
        (by positivity)
    refine (Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun i _ => h2 x i) ⟨x, hx,
      Finset.sum_pos' (fun i _ => h2 x i) ⟨i, Finset.mem_univ i, mul_pos ?_
        (lt_min one_pos (abs_pos.2 (sub_ne_zero.2 hi)))⟩⟩)
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hTZ hx)
    have := hμ.1 t u
    have := (hμ' t u hu.1 (hu.areaDensity_nonneg (hJ _) (hσ _))).isOpenPosMeasure hu (hJ _) (hσ _)
      hu'
    refine ((continuous_indicator x).comp
      u.continuous_toFun).integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
      (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) (x := p) ?_
    have h3 : u.toFun p ∈ connectedComponent x := by
      rw [← connectedComponent_eq hp]
      exact mem_connectedComponent
    simp [h3]
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ k k', (¬ ∀ x ∈ Z, A k t x = A k' t x) → r < h k k' (t, u) := by
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k k', (¬ ∀ x ∈ Z, A k t x = A k' t x) → r < h k k' (t, u) :=
      eventually_all.2 fun k => eventually_all.2 fun k' => by
        by_cases hk : ∀ x ∈ Z, A k t x = A k' t x
        · exact .of_forall fun r h => absurd hk h
        · exact mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (h1 k k' hk)))
            fun r hr _ => hr
    obtain ⟨r, hr, hr'⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  refine ⟨fun s v l k => Real.smoothTransition (2 - 3 * g k s v l / r),
    fun k k' => if ∀ x ∈ Z, A k t x = A k' t x then 1 else 0,
    fun s v l k => Real.smoothTransition.nonneg _, fun s v P l k k₀ hl hk => ?_,
    fun k k' => by positivity, fun k => if_pos fun _ _ => rfl, ?_⟩
  · refine tendsto_pi_nhds.2 fun k' => (Real.smoothTransition.continuous.tendsto _).comp
      (((tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun i _ => ?_).const_mul 3 |>.div_const
        r).const_sub 2)
    obtain ⟨C, hC⟩ := hcC (σ s) (J s) (hJ s) (hσ s)
    exact tendsto_testMean hμ (fun B hB => hc (fun _ => x) B hB i) (hC i x) hl hk
  · have hZ : IsOpen Z := isOpen_iUnion fun p => isOpen_connectedComponent
    have h2 : ∀ᶠ q in 𝓝 (t, u), ∀ k k', ((∀ x ∈ Z, A k t x = A k' t x) → h k k' q < r / 3) ∧
        ((¬ ∀ x ∈ Z, A k t x = A k' t x) → r < h k k' q) :=
      eventually_all.2 fun k => eventually_all.2 fun k' => by
        by_cases hk : ∀ x ∈ Z, A k t x = A k' t x
        · have h2 : h k k' (t, u) < r / 3 := (h0 k k' hk).trans_lt (by positivity)
          filter_upwards [(hh k k').eventually_lt_const h2] with q hq
            using ⟨fun _ => hq, fun h => absurd hk h⟩
        · filter_upwards [(hh k k').eventually_const_lt (hr' k k' hk)] with q hq
            using ⟨fun h => absurd h hk, fun _ => hq⟩
    filter_upwards [h2, (isOpen_setOf_forall_notMem hZ.isClosed_compl).mem_nhds
      (x := (t, u)) fun p => not_not.2 (mem_iUnion.2 ⟨p, mem_connectedComponent⟩)] with q h3 h4
    refine ⟨fun k k' hk p x hx => ?_, fun k l hl => funext fun k' => ?_⟩
    · obtain ⟨p', hp'⟩ := mem_iUnion.1 (not_not.1 (h4 p))
      rw [← connectedComponent_eq hp'] at hx
      have hk : ∀ x ∈ Z, A k t x = A k' t x := by_contra fun h => hk (if_neg h)
      exact (hξ k k' (fun p x hx => hk x (mem_iUnion.2 ⟨p, hx⟩)) p' x hx).symm
    · rw [hgh hl k']
      split_ifs with hk
      · refine Real.smoothTransition.one_of_one_le ?_
        have := (h3 k k').1 hk
        have h5 : 3 * h k k' q / r ≤ 1 := (div_le_one hr).2 (by linarith)
        linarith
      · refine Real.smoothTransition.zero_of_nonpos ?_
        have := (h3 k k').2 hk
        have h5 : 2 ≤ 3 * h k k' q / r := (le_div_iff₀ hr).2 (by linarith)
        linarith

end Means

/-- Weighted sums of small fields are small. -/
private theorem isWithin_sum_smul {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hσ : σ.IsTamed J) {δ : ℝ} (hδ : 0 ≤ δ) {x : X} {N : ℕ} {R : Fin N → EndoField E X}
    {y : Fin N → ℝ} (hR : ∀ l, y l ≠ 0 → IsWithin σ J δ x (R l x) 0) (hy : ∀ l, 0 ≤ y l)
    (hy' : ∑ l, y l ≤ 1) : IsWithin σ J δ x (∑ l, y l • R l x) 0 := by
  refine (isWithin_iff_structureNorm hσ hδ).2 fun v => ?_
  have h1 (l) : y l * structureNorm hσ x (structureAt (R l) x v) ≤
      y l * (δ * structureNorm hσ x v) := by
    by_cases hl : y l = 0
    · simp [hl]
    have := (isWithin_iff_structureNorm hσ hδ).1 (hR l hl) v
    rw [sub_zero] at this
    exact mul_le_mul_of_nonneg_left this (hy l)
  have h2 : structureNorm hσ x ((∑ l, y l • R l x - 0) v) =
      structureNorm hσ x (∑ l, y l • structureAt (R l) x v) := by
    rw [sub_zero]
    exact congrArg (structureNorm hσ x) (sum_apply ..)
  rw [h2]
  refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
    ((Finset.sum_le_sum fun l _ => (?_ : _ ≤ y l * (δ * structureNorm hσ x v))).trans
      ((Finset.sum_mul ..).symm.trans_le (mul_le_of_le_one_left (by positivity) hy')))
  rw [map_smul_eq_mul, Real.norm_of_nonneg (hy l)]
  exact h1 l

omit [IsManifold 𝓘(ℝ, E) ∞ X] [ChartedSpace E X] in
/-- Isolated solutions at one time are finitely many. -/
private theorem exists_isListFor_of_isolated {S : ℝ → Set (BareMap L)} (hS : IsCompactPath S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ u ∈ S t, ∀ᶠ q in near S t u, q.1 = t → q.2.IsIsomorphic u) :
    ∃ (m : ℕ) (u : Fin m → BareMap L), IsListFor (S t) u := by
  let : TopologicalSpace (Quotient (isomorphism L)) := ⊥
  have : DiscreteTopology (Quotient (isomorphism L)) := ⟨rfl⟩
  refine exists_isListFor (IsCompact.finite_of_discrete (isCompact_iff_ultrafilter_le_nhds.2
    fun g hg => ?_))
  have hg := le_principal_iff.1 hg
  obtain ⟨-, v, -⟩ := g.nonempty_of_mem hg
  have : Nonempty (BareMap L) := ⟨v⟩
  choose! s hs hs' using fun x (hx : x ∈ Quotient.mk (isomorphism L) '' S t) => hx
  obtain ⟨u, hu, hgu⟩ := hS t ht (g.map fun x => (t, s x))
    (tendsto_map'_iff.2 (tendsto_const_nhdsWithin ht)) (eventually_map.2 (mem_of_superset hg hs))
  refine ⟨_, mem_image_of_mem _ hu, ?_⟩
  rw [nhds_discrete, le_pure_iff]
  filter_upwards [hgu (h u hu), hg] with x h1 h2
  exact (hs' x h2).symm.trans (Quotient.sound (h1 rfl))

variable [FiniteDimensional ℝ E] [T2Space X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {K : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Labels at the ends.**  Let the solutions at the times `0` and `1` be isolated, and near each
of them let the branches that it solves be the structures `J₀`, moved by fields `ξ k`.  Then small
labels give them. -/
theorem exists_forall_isMarkedBy (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)), (∀ t, IsSmoothFamily J₀ t) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ (O : Set X) (δ : ℝ), 0 < δ →
      (∀ t ∈ ({0, 1} : Set ℝ), ∀ u ∈ Γ.solutions 𝒜 n t,
        (∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.1 = t → q.2.IsIsomorphic u) ∧
        ∃ ξ : Fin Γ.number → EndoField E X, IsWindowed (range i) O ξ (fun _ => univ) ∧
          (∀ᶠ s in 𝓝 t, ∀ k x, IsWithin (σ s) (J s) δ x (ξ k x) 0) ∧
          (∀ k k', (∀ p, ∀ x ∈ connectedComponent (u.toFun p),
            movedField ξ (J₀ t) (Pi.single k 1) x = movedField ξ (J₀ t) (Pi.single k' 1) x) →
              ∀ p, ∀ x ∈ connectedComponent (u.toFun p), ξ k x = ξ k' x) ∧
          (∀ k, u.IsHolomorphic (Γ.branch t u k) →
            u.IsHolomorphic fun _ => movedField ξ (J₀ t) (Pi.single k 1)) ∧
          ∃ G, IsOpen[mapTopology σ J (range i)] G ∧ (t, u) ∈ G ∧ ∀ q ∈ G,
            ∃ π : Equiv.Perm (Fin Γ.number), ∀ k, u.IsHolomorphic (Γ.branch t u k) → ∀ p,
              ∀ x ∈ connectedComponent (q.2.toFun p),
                Γ.branch q.1 q.2 (π k) p x = movedField ξ (J₀ q.1) (Pi.single k 1) x) →
      ∃ (N : ℕ) (R : Fin N → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)),
        IsWindowed (range i) O R (fun _ => univ) ∧ Γ.IsLabelledBy D ∧
        (∀ t u k p q, D.label t u k p = D.label t u k q) ∧
        (∃ B, ∀ t u k p, ‖D.label t u k p‖ ≤ B) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
          IsWithin (σ t) (J t) δ x (∑ j, D.label t u k p j • R j x) 0) ∧
        ∀ t ∈ ({0, 1} : Set ℝ), ∀ u ∈ Γ.solutions 𝒜 n t, ∃ c : Fin Γ.number → Fin N → ℝ,
          (∀ k, u.IsHolomorphic (Γ.branch t u k) →
            u.IsHolomorphic fun _ => movedField R (J₀ t) (c k)) ∧
          (∀ k x, IsWithin (σ t) (J t) δ x (∑ j, c k j • R j x) 0) ∧
          Γ.IsMarkedBy R D t u fun k s => movedField R (J₀ s) (c k) := by
  classical
  have h01 : ({0, 1} : Set ℝ) ⊆ Icc 0 1 := by
    rintro _ (rfl | rfl) <;> simp
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_solutions hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_isCompactPath hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨μ, hμ, hμ'⟩ := exists_areaMeasures hw hJ hσ hσ' hi hc
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun J₀ Γ hJ₀ hΓ O δ hδ hend => ?_⟩
  have hsmall {r : ℝ} (hr : min ε₁ ε₂ ≤ r) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) r x (Γ.branch t u k p x) (J t x) := fun t ht u k p x =>
    isWithin_mono (hσ t) (lt_min hε₁ hε₂).le hr (hΓ t ht u k p x)
  have hsol := (h₁ J₀ Γ (hsmall (min_le_left _ _)) n le_rfl).2
  -- finitely many solutions at the ends
  choose m b hb using fun t : ({0, 1} : Set ℝ) => exists_isListFor_of_isolated
    (h₂ J₀ Γ (hsmall (min_le_right _ _))) (h01 t.2) fun u hu => (hend t t.2 u hu).1
  let ι := Σ t : ({0, 1} : Set ℝ), Fin (m t)
  have : Finite ι := inferInstance
  have := Fintype.ofFinite ι
  let τ (j : ι) : ℝ := j.1
  let v (j : ι) : BareMap (range i) := b j.1 j.2
  have hv (j : ι) : v j ∈ Γ.solutions 𝒜 n (τ j) := (hb j.1).1 j.2
  have hvv (j j' : ι) (h : τ j = τ j') (h' : (v j).IsIsomorphic (v j')) : j = j' := by
    obtain ⟨t, k⟩ := j
    obtain ⟨t', k'⟩ := j'
    obtain rfl : t = t' := Subtype.ext h
    exact congrArg (Sigma.mk t) (((hb t).2 _ ((hb t).1 k)).unique ((isomorphism _).refl _) h')
  choose hiso ξ hξO hξδ hξ hξv G hG hvG hGq using fun j : ι => hend (τ j) j.1.2 (v j) (hv j)
  -- functions that tell them from each other, and their branches
  have hκ (j : ι) : ∃ κ : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) κ ∧
      (∀ t u, κ t u ∈ Icc (0 : ℝ) 1) ∧
      (∀ t u, κ t u ≠ 0 → ∀ k x, IsWithin (σ t) (J t) δ x (ξ j k x) 0) ∧
      ∀ j', ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (τ j', v j'),
        κ q.1 q.2 = if j' = j then 1 else 0 := by
    have h3 {S : Set (ℝ × BareMap (range i))} (hS : S ⊆ range fun j => (τ j, v j))
        (g : Ultrafilter (ℝ × BareMap (range i))) (hg : S ∈ g) :
        ∃ x ∈ S, ↑g ≤ nearbyAt σ J x.1 x.2 := by
      obtain ⟨x, hx, rfl⟩ := g.eq_pure_of_finite_mem ((finite_range _).subset hS) hg
      obtain ⟨j, rfl⟩ := hS hx
      exact ⟨_, hx, pure_le_nearbyAt ((isomorphism _).refl _) (hsol _ (h01 j.1.2) _ (hv j)).1⟩
    let B := (fun j => (τ j, v j)) '' {j}ᶜ
    have h4 {x} (hx : x ∈ {(τ j, v j)} ∪ B) : x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Γ.solutions 𝒜 n x.1 := by
      obtain rfl | ⟨j, -, rfl⟩ := hx
      exacts [⟨h01 j.1.2, hv j⟩, ⟨h01 j.1.2, hv j⟩]
    obtain ⟨κ, hκ, hκ01, h5, h6⟩ := exists_isMapContinuous_zero_one hw hJ hσ hσ' hi hc
      (A := {(τ j, v j)}) (B := B) (h3 (singleton_subset_iff.2 ⟨j, rfl⟩))
      (h3 (image_subset_range _ _)) (fun x hx => (hsol _ (h4 hx).1 _ (h4 hx).2).1)
      (fun x hx => (hsol _ (h4 hx).1 _ (h4 hx).2).2.2)
      (by
        rintro t u v' h ⟨j', hj', h'⟩ huv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨h7, rfl⟩ := Prod.mk.inj h'
        exact hj' (hvv j j' h7.symm huv).symm)
    obtain ⟨r, hr, hrδ⟩ := Metric.eventually_nhds_iff_ball.1 (hξδ j)
    let χ : ContDiffBump (τ j) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨fun t u => χ t * κ t u, fun t u P => ((χ.continuous.tendsto t).comp tendsto_fst).mul
      (hκ t u P), fun t u => ⟨mul_nonneg χ.nonneg (hκ01 t u).1, mul_le_one₀ χ.le_one (hκ01 t u).1
        (hκ01 t u).2⟩, fun t u h => hrδ t ?_, fun j' => ?_⟩
    · rw [← χ.support_eq]
      exact left_ne_zero_of_mul h
    by_cases hj : j' = j
    · subst hj
      let := mapTopology σ J (range i)
      have h7 : Continuous (Prod.fst : ℝ × BareMap (range i) → ℝ) :=
        ⟨fun U hU q hq P => tendsto_fst.eventually (hU.mem_nhds hq)⟩
      filter_upwards [h5 _ rfl, (h7.tendsto (τ j', v j')).eventually χ.eventuallyEq_one]
        with q h8 h9
      rw [h8, h9, if_pos rfl]
      exact mul_one 1
    · filter_upwards [h6 _ (mem_image_of_mem _ hj)] with q h8
      rw [h8, if_neg hj, mul_zero]
  choose κ hκ hκ01 hκδ hκv using hκ
  let D₀ : Labels σ J (range i) Γ.number ℝ := ⟨fun _ _ _ _ => 0, fun _ _ _ => contMDiff_const,
    fun _ _ _ _ _ _ ε hε => .of_forall fun _ => ⟨1, fun _ _ _ => by simpa using hε.le⟩⟩
  have hD₀ : Γ.IsLabelledBy D₀ := fun t u P O hO hP K hK ε hε =>
    (Γ.continuity t u P O hO hP K hK ε hε).mono fun q ⟨π, hπ⟩ => ⟨π, fun k p hp =>
      ⟨by simpa [D₀] using hε.le, hπ k p hp⟩⟩
  choose f c hf0 hf hc0 hc1 hfc using fun j : ι => exists_branchFunctions
    (fun t => (hJ t).isAlmostComplexStructure) hσ hμ hμ' (hsol _ (h01 j.1.2) _ (hv j)).1
    (hsol _ (h01 j.1.2) _ (hv j)).2.2 (hJ₀ (τ j)) D₀ (hξ j)
  -- the labels
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty (Fin N ≃ ι × Fin Γ.number) :=
    ⟨_, ⟨(Fintype.equivFin (ι × Fin Γ.number)).symm⟩⟩
  let R (l : Fin N) : EndoField E X := ξ (e l).1 (e l).2
  let ν (y : Fin N → ℝ) : Fin N → ℝ := (max 1 (∑ l, y l))⁻¹ • y
  have hν : Continuous ν := by
    have h3 (y : Fin N → ℝ) : max 1 (∑ l, y l) ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    fun_prop (disch := assumption)
  let W (t : ℝ) (u : BareMap (range i)) (k : Fin Γ.number) (l : Fin N) : ℝ :=
    κ (e l).1 t u * f (e l).1 t u k (e l).2
  obtain ⟨D, hD, hD'⟩ := hD₀.exists_labels hσ (g := fun t u k _ => ν (W t u k))
    (fun _ _ _ => contMDiff_const) fun t u P l k k₀ hl hk O hO hP ε hε => by
      have h3 : Tendsto (fun q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier =>
          ν (W q.1 q.2.1 k)) l (𝓝 (ν (W t u k₀))) := (hν.tendsto _).comp (tendsto_pi_nhds.2
        fun j => ((hκ _ t u P).mono_left hl).mul (tendsto_pi_nhds.1 (hf _ t u P l k k₀ hl hk) _))
      filter_upwards [Metric.tendsto_nhds.1 h3 ε hε] with q hq p hp
      exact (dist_eq_norm _ _).symm.trans_le hq.le
  have hW (t u k l) : 0 ≤ W t u k l := mul_nonneg (hκ01 _ t u).1 (hf0 _ t u k _)
  have hνW (t u k l) : 0 ≤ ν (W t u k) l := mul_nonneg (by positivity) (hW t u k l)
  have hνW' (t u k) : ∑ l, ν (W t u k) l ≤ 1 := by
    simp only [ν, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (inv_mul_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))).2 (le_max_right _ _)
  refine ⟨N, R, D, ⟨⟨fun l => (hξO _).isTemplate.isSmoothEndoAt _, ?_⟩, fun _ => isOpen_univ,
    fun l => (hξO _).exists_support _⟩, hD', fun t u k p q => by rw [hD], ⟨1, fun t u k p => ?_⟩,
    fun t ht u k p x => ?_, fun t ht u hu => ?_⟩
  · choose C hC hCi hRC using fun j => (hξO j).isTemplate.exists_support
    exact ⟨⋃ j, C j, isCompact_iUnion hC, disjoint_iUnion_left.2 hCi, fun l x hx => hRC _ _ x
      fun h => hx (mem_iUnion.2 ⟨_, h⟩)⟩
  · rw [hD]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
    rw [Real.norm_of_nonneg (hνW t u k l)]
    exact (Finset.single_le_sum (fun l _ => (hνW t u k l)) (Finset.mem_univ l)).trans (hνW' t u k)
  · rw [hD]
    exact isWithin_sum_smul (hσ t) hδ.le (fun l hl => hκδ _ t u (left_ne_zero_of_mul
      (right_ne_zero_of_mul hl)) _ x) (hνW t u k) (hνW' t u k)
  · obtain ⟨k₀, hk₀, -⟩ := (hb ⟨t, ht⟩).2 u hu
    let j : ι := ⟨⟨t, ht⟩, k₀⟩
    have h3 {k} {s : ℝ} {x : X} {y : Fin N → ℝ}
        (h : ∑ l, y l • structureAt (R l) x = structureAt (ξ j k) x) :
        movedField R (J₀ s) y x = movedField (ξ j) (J₀ s) (Pi.single k 1) x := by
      simp only [movedField, h, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rfl
    let y (k : Fin Γ.number) : Fin N → ℝ := Pi.single (e.symm (j, k)) 1
    have hy (k) (x : X) : ∑ l, y k l • structureAt (R l) x = structureAt (ξ j k) x := by
      simp [y, R, Pi.single_apply]
    suffices h : Γ.IsMarkedBy R D t (v j) fun k s => movedField R (J₀ s) (y k) by
      obtain ⟨π, hπ, h⟩ := h.exists_of_isIsomorphic (fun k hk =>
        (isHolomorphic_congr fun p => h3 (hy k _)).2 (hξv j k hk)) (hσ t)
          (hsol t (h01 ht) u hu).1 hk₀
      refine ⟨fun k => y (π k), hπ, fun k x => ?_, h⟩
      exact (congrArg (IsWithin (σ t) (J t) δ x · 0) (hy (π k) x)).mpr
        ((hξδ j).self_of_nhds (π k) x)
    let := mapTopology σ J (range i)
    obtain ⟨Z, hZ, hZo, hvZ⟩ := mem_nhds_iff.1 (((hfc j).and (eventually_all.2 fun j' =>
      hκv j' j)).and ((hG j).mem_nhds (hvG j)))
    refine ⟨Z, hZo, hvZ, fun q hq => ?_⟩
    obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := hZ hq
    obtain ⟨π, hπ⟩ := hGq j q h7
    refine ⟨π, fun k hk p x hx => ?_⟩
    have h8 : f j q.1 q.2 (π k) = c j k := h5 k (π k) fun p x hx => hπ k hk p x hx
    have h9 (l) (hl : W q.1 q.2 (π k) l ≠ 0) : structureAt (R l) x = structureAt (ξ j k) x := by
      have h10 := left_ne_zero_of_mul hl
      have h11 := right_ne_zero_of_mul hl
      rw [h6 (e l).1] at h10
      have h12 : j = (e l).1 := by_contra fun h => h10 (if_neg h)
      rw [← h12, h8] at h11
      simp only [R, ← h12]
      exact h4 k _ h11 p x hx
    have h10 : 1 ≤ ∑ l, W q.1 q.2 (π k) l := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun l _ => hW q.1 q.2 (π k) l)
        (Finset.mem_univ (e.symm (j, k))))
      simp [W, h6, h8, hc1]
    have h11 := h3 (s := q.1) (hy k x)
    refine ⟨(hπ k hk p x hx).trans h11.symm, (h3 ?_).trans h11.symm⟩
    have h12 : ∑ l, W q.1 q.2 (π k) l • structureAt (R l) x =
        (∑ l, W q.1 q.2 (π k) l) • structureAt (ξ j k) x := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : W q.1 q.2 (π k) l = 0
      · rw [hl, zero_smul, zero_smul]
      · rw [h9 l hl]
    rw [hD]
    simp only [ν, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, h12, max_eq_right h10]
    exact inv_smul_smul₀ (zero_lt_one.trans_le h10).ne' _

end BareCurves
