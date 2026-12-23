/-
Curves of nearby structures do not meet the cylinders of a current of index one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.SheetedEnds
import Canon.Lemmas.EmbeddedContact.Nearby.TurnedCharts
import Canon.Lemmas.EmbeddedContact.SheetedEnd.LargestWinding
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TurningSheets

/-!
# Nearby curves and cylinders

A current of index one consists of a curve and of cylinders over closed orbits. The curve turns
round these orbits as often as it can. So do the curves of nearby structures that tend to it, and
they do not meet the cylinders.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_forall_hasWinding`: how often nearby curves turn round a
  closed orbit.
* `EmbeddedContact.TendstoCurrent.eventually_disjoint`: they do not meet the cylinders.
* `EmbeddedContact.TendstoCurrent.eventually_hasTurningEnds`: their ends near the cylinders.
-/

open Filter Function Manifold3 Set FarFloer.Taubes EmbeddedContact.Ends
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N q : Set M →₀ ℕ}
  {v : ℕ → Parametrisation M} {u : Parametrisation M} {C U : Set M} {σ : ℤˣ} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}
  {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **The curves** turn round a closed orbit as often as the limit, if this is the largest possible
number of times. -/
theorem TendstoCurrent.exists_forall_hasWinding (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsCompatibleStructure α J) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1))
    (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') (hy : IsSheeted K s₀ y y')
    (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x)) {W : ℤ}
    (hW : ∀ᶠ s in atTop, HasWinding (fun t => pairProduct (y (s, t))) 1 W)
    (hb : ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = n → writheBound θ b ≤ W)
    (hV : ∀ᶠ s in atTop, HasWinding (fun t => ∏ i, y (s, t) i) 1 ⌊n * θ⌋) :
    ∃ S : ℝ, ∀ᶠ m in atTop, ∃ (Y : ℝ × ℝ → Fin n → ℂ) (Y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ),
      IsSheeted (K' m) S Y Y' ∧ ∀ x : ℝ × ℝ, S < x.1 → Injective (Y x) ∧
        {z | ‖z‖ < 1 / 2 ∧ Φ' m (x.1, x.2, z) ∈ (v m).image} = range (Y x) ∧
        HasWinding (fun t => ∏ i, Y (x.1, t) i) 1 ⌊n * θ⌋ := by
  obtain ⟨S₁, h1⟩ := h.exists_isSheeted_of_writheBound_le hα he hJ hs hΦ hU hy hyu hW hb
  obtain ⟨S₂, h2⟩ := h.exists_forall_norm_lt hΦ hU (r := 1 / 4) (by norm_num)
  obtain ⟨S₃, h3⟩ := hy.exists_forall_injective hΦ.toIsFibredTube (hΦ.isNondegenerateTube n)
  have h4 := hy.tendsto_zero.norm
  rw [norm_zero] at h4
  obtain ⟨S₄, h4⟩ := eventually_comap_fst.1 (h4.eventually_lt_const one_half_pos)
  obtain ⟨s, hsV, hs1, hs2, hs3, hs4, hs0⟩ := (hV.and ((eventually_gt_atTop S₁).and
    ((eventually_gt_atTop S₂).and ((eventually_gt_atTop S₃).and ((eventually_gt_atTop S₄).and
      (eventually_gt_atTop s₀)))))).exists
  have hFc : Continuous fun v : Fin n → ℂ => ∏ i, v i := by fun_prop
  have hFσ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℂ) : ∏ i, (v ∘ σ) i = ∏ i, v i :=
    Equiv.prod_comp σ v
  have hF := h.eventually_exists_equiv hα he hJ hs hΦ isOpen_Ioi hy.toIsSheetedOn (k := 0)
    (hasValues_of_eq_range hyu) (T := {s}) isCompact_singleton (singleton_subset_iff.2 hs0)
    (r₀ := -1) (r := 1 / 2) (by simp) (by norm_num) (by norm_num) (by
      rintro x rfl
      exact ⟨h3 x hs3, fun i => ⟨by linarith [norm_nonneg (y x i)],
        (norm_le_pi_norm (y x) i).trans_lt (h4 x hs4)⟩⟩) hFc hFσ (by
      rintro x rfl
      exact hsV.1 x.2)
  refine ⟨s, ?_⟩
  filter_upwards [h1, h2, hF] with m ⟨Y, Y', hY, hYv, hYW⟩ hm hF
  have hF := hF n Y Y' (Ioi S₁) isOpen_Ioi hY.toIsSheetedOn
    fun x hx => hasValues_of_eq_range (fun x hx => (hYv x hx).2) x hx
  have hYc {x : ℝ × ℝ} (hx : S₁ < x.1) : ContinuousAt (fun x => ∏ i, Y x i) x :=
    hY.toIsSheetedOn.continuousAt_comp hx (hYv x hx).1 hFc hFσ
  have hYV : HasWinding (fun t => ∏ i, Y (s, t) i) 1 ⌊n * θ⌋ := by
    refine hsV.of_norm_sub_lt (continuous_iff_continuousAt.2 fun t => ?_)
      (by simp [show y (s, 1) = y (s, 0) by simpa using (hy.map_add_one s 0).1])
      (continuous_iff_continuousAt.2 fun t => ?_)
      (by simp [show Y (s, 1) = Y (s, 0) by simpa using (hY.map_add_one s 0).1]) (r := 1)
      fun t => ?_
    · exact ContinuousAt.comp (f := fun t => (s, t)) (hy.toIsSheetedOn.continuousAt_comp
        (x := (s, t)) hs0 (h3 (s, t) hs3) hFc hFσ) (by fun_prop)
    · exact ContinuousAt.comp (f := fun t => (s, t)) (hYc hs1) (by fun_prop)
    · obtain ⟨e, -, -, h7⟩ := hF (s, t) rfl hs1 (hYv (s, t) hs1).1
      have h8 := Equiv.prod_comp ((Equiv.sumEmpty (Fin n) (Fin 0)).symm.trans e) (Y (s, t))
      simp only [Equiv.trans_apply, Equiv.sumEmpty_symm_apply] at h8
      rw [h8] at h7
      simpa using h7
  have h0 {x : ℝ × ℝ} (hx : s ≤ x.1) : ∏ i, Y x i ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    refine (hΦ.forall_isFibredChart m).ne_zero_of_hasWinding (hs.isContactForm m) he
      (hs.isTamedStructure m) (h.isTamedCurve m) (hΦ.forall_isNondegenerateTube m)
      (hΦ.forall_hasRotation m) (hY.mono (le_max_left S₁ S₂))
      (fun x hx => hYv x ((le_max_left _ _).trans_lt hx)) (fun x hx i => ?_)
      (fun s hs => hYW s ((le_max_left _ _).trans_lt hs)) (max_lt hs1 hs2) hYV hx i
    obtain ⟨h5, h6⟩ := (hYv x ((le_max_left _ _).trans_lt hx)).2.ge (mem_range_self i)
    exact (hm (x.1, x.2, Y x i) ((le_max_right _ _).trans_lt hx) h5 h6).le
  refine ⟨Y, Y', hY.mono hs1.le, fun x hx =>
    ⟨(hYv x (hs1.trans hx)).1, (hYv x (hs1.trans hx)).2, ?_⟩⟩
  exact hYV.of_isPreconnected (S := Ici s) isPreconnected_Ici (F := fun x => ∏ i, Y x i)
    (fun x hx => (hYc (hs1.trans_le hx.1)).continuousWithinAt) (fun s' hs' t => h0 hs') one_pos
    (fun s' _ t => by rw [(hY.map_add_one s' t).1]) self_mem_Ici (mem_Ici.2 hx.le)

omit [T2Space M] [CompactSpace M] in
/-- The values of a curve that does not meet the cylinder over the orbit. -/
theorem Ends.IsFibredChart.ne_zero_of_disjoint {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hΦ : IsFibredChart α X σ C K Φ) {Z : Set (ℝ × M)} (hC : Disjoint (univ ×ˢ C) Z) {s t : ℝ}
    {y : Fin n → ℂ} (hy : {z | ‖z‖ < 1 ∧ Φ (s, t, z) ∈ Z} = range y) (i : Fin n) : y i ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := hy.ge (mem_range_self i)
  exact disjoint_left.1 hC ⟨trivial, (hΦ.mem_iff (p := (s, t, y i)) h1).2 h⟩ h2

/-- If the winding numbers of the values above and below satisfy the relation for an orbit with one
cylinder, then they are the largest possible ones. -/
theorem Ends.eq_floor_of_floor_add_ceil_sub_eq {n n' : ℕ} {W W' : ℤ} (hW : W ≤ ⌊n * θ⌋)
    (hW' : W' ≤ ⌊n' * -θ⌋) (h : ⌊(n + 1 : ℕ) * θ⌋ + ⌈(n + 1 : ℕ) * θ⌉ - 2 * W =
      ⌊(n' + 1 : ℕ) * θ⌋ + ⌈(n' + 1 : ℕ) * θ⌉ + 2 * W') : W = ⌊n * θ⌋ ∧ W' = ⌊n' * -θ⌋ := by
  have h1 : ⌊n * θ⌋ + ⌊θ⌋ ≤ ⌊n * θ + θ⌋ := Int.le_floor_add _ _
  have h2 : ⌊n * θ⌋ + ⌈θ⌉ ≤ ⌈n * θ + θ⌉ := by
    rw [← Int.ceil_intCast_add]
    exact Int.ceil_mono (by linarith [Int.floor_le (n * θ)])
  have h3 : ⌊n' * θ + θ⌋ ≤ ⌈n' * θ⌉ + ⌊θ⌋ := by
    rw [← Int.floor_intCast_add]
    exact Int.floor_mono (by linarith [Int.le_ceil (n' * θ)])
  have h4 : ⌈n' * θ + θ⌉ ≤ ⌈n' * θ⌉ + ⌈θ⌉ := Int.ceil_add_le _ _
  rw [mul_neg, Int.floor_neg] at hW' ⊢
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h
  lia

section IndexOne

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
    HasCurveIndex α J u n → 1 ≤ n) (hs : IsNearSequence o α J L α' X')
  (hu : u.IsCurve α J) (hc : ¬ IsOrbitCylinder α u)
  (hI : HasECHIndex α J (P + q) (N + q) (.single u.image 1 + cylinderCurrent q) 1)
  (h : TendstoCurrent α J α' X' v P N (.single u.image 1))
include hα hn he hreg hs hu hc hI h

/-- **The curves near the orbits of the cylinders** turn round them as often as possible. -/
theorem TendstoCurrent.exists_forall_turning (hC0 : q C ≠ 0)
    (hΦ : TendstoChart α J 1 C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') : ∃ (S : ℝ) (n n' : ℕ),
      (∀ j : ℕ, 0 < j → j ≤ q C → ⌊(n + j : ℕ) * θ⌋ + ⌈(n + j : ℕ) * θ⌉ - 2 * ⌊n * θ⌋ =
        ⌊(n' + j : ℕ) * θ⌋ + ⌈(n' + j : ℕ) * θ⌉ + 2 * ⌊n' * -θ⌋) ∧
      ∀ᶠ m in atTop, ∃ (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ)
        (w : ℝ × ℝ → Fin n' → ℂ) (w' : ℝ × ℝ → Fin n' → ℝ × ℝ →L[ℝ] ℂ),
        IsSheeted (K' m) S y y' ∧ IsSheeted (pulledBack (-1) (K' m)) S w w' ∧
        ∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧ Injective (w x) ∧
          {z | ‖z‖ < 1 / 2 ∧ Φ' m (x.1, x.2, z) ∈ (v m).image} = range (y x) ∧
          {z | ‖z‖ < 1 / 2 ∧ Φ' m (-x.1, -x.2, z) ∈ (v m).image} = range (w x) ∧
          HasWinding (fun t => ∏ i, y (x.1, t) i) 1 ⌊n * θ⌋ ∧
          HasWinding (fun t => ∏ i, w (x.1, t) i) 1 ⌊n' * -θ⌋ := by
  have hJ := hI.1
  have hut := hu.isTamedCurve hα hJ
  obtain ⟨P₀, N₀, hPN⟩ := Parametrisation.exists_hasEnds hut.2.2.2.2.2.2.1
  obtain ⟨-, -, hd, h1, h2⟩ := hI.eq_add hα hn he hreg hu hc hPN
  rw [← add_right_cancel h1, ← add_right_cancel h2] at hPN
  obtain ⟨m, hm, hmu⟩ := hut.exists_isWeightedCurve hα he (isTamedStructure_complexStructure hα hJ)
  obtain ⟨n, s₀, y, y', hy, hyu⟩ := Parametrisation.exists_isSheeted hα hut hPN hm hmu
    hΦ.toIsFibredChart (fun p hp => (hΦ.mem p hp).1) hU
  obtain ⟨n', s₀', w, w', hw, hwu⟩ := Parametrisation.exists_isSheeted hα hut hPN hm hmu
    hΦ.turn.toIsFibredChart (fun p hp => (hΦ.turn.mem p hp).1) hU
  have hu0 : (.single u.image 1 + cylinderCurrent q : Set (ℝ × M) →₀ ℕ) u.image ≠ 0 := by simp
  have hdC := hd C (Finsupp.mem_support_iff.2 hC0)
  obtain ⟨V, hV⟩ := hy.exists_hasWinding hΦ.toIsFibredTube (hΦ.isNondegenerateTube n)
    (F := fun v => ∏ i, v i) (by fun_prop) (fun σ v => Equiv.prod_comp σ v)
    ((eventually_gt_atTop s₀).mono fun s hs t =>
      Finset.prod_ne_zero_iff.2 fun i _ => hΦ.ne_zero_of_disjoint hdC (hyu (s, t) hs) i)
  obtain ⟨V', hV'⟩ := hw.exists_hasWinding hΦ.turn.toIsFibredTube (hΦ.turn.isNondegenerateTube n')
    (F := fun v => ∏ i, v i) (by fun_prop) (fun σ v => Equiv.prod_comp σ v)
    ((eventually_gt_atTop s₀').mono fun s hs t =>
      Finset.prod_ne_zero_iff.2 fun i _ => hΦ.turn.ne_zero_of_disjoint hdC (hwu (s, t) hs) i)
  have hqC : cylinderCurrent q (univ ×ˢ C) = q C :=
    Finsupp.mapDomain_apply (fun C C' h => by simpa using congrArg (Prod.mk (0 : ℝ) ⁻¹' ·) h) q C
  have hrel (j : ℕ) (hj : 0 < j) (hjq : j ≤ q C) := hI.floor_add_ceil_sub_eq hα hn he hreg hu hc hu0
    hΦ.hasRotation hΦ.toIsFibredChart hj (hjq.trans (by simp [hqC])) hy hyu hw hwu hV hV'
  obtain ⟨s, hs1, hs2⟩ := (hV.and (eventually_gt_atTop s₀)).exists
  obtain ⟨s', hs3, hs4⟩ := (hV'.and (eventually_gt_atTop s₀')).exists
  obtain ⟨rfl, rfl⟩ := eq_floor_of_floor_add_ceil_sub_eq
    (hy.winding_prod_le_floor hΦ.toIsFibredTube (hΦ.isNondegenerateTube n) hΦ.hasRotation hs2 hs1)
    (hw.winding_prod_le_floor hΦ.turn.toIsFibredTube (hΦ.turn.isNondegenerateTube n')
      hΦ.turn.hasRotation hs4 hs3) (hrel 1 one_pos (Nat.pos_of_ne_zero hC0))
  obtain ⟨W, hW, hb⟩ := hI.exists_hasWinding_pairProduct hα hn he hreg hu hc hu0 hΦ.hasRotation
    hΦ.toIsFibredChart hΦ.isNondegenerateTube hy hyu
  obtain ⟨W', hW', hb'⟩ := hI.exists_hasWinding_pairProduct hα hn he hreg hu hc hu0
    hΦ.turn.hasRotation hΦ.turn.toIsFibredChart hΦ.turn.isNondegenerateTube hw hwu
  obtain ⟨S, hS⟩ := h.exists_forall_hasWinding hα he hJ hs hΦ hU hy hyu hW hb hV
  obtain ⟨S', hS'⟩ := h.exists_forall_hasWinding hα he hJ hs hΦ.turn hU hw hwu hW' hb' hV'
  refine ⟨max S S', n, n', hrel, ?_⟩
  filter_upwards [hS, hS'] with m ⟨Y, Y', hY, hYv⟩ ⟨Z, Z', hZ, hZv⟩
  refine ⟨Y, Y', Z, Z', hY.mono (le_max_left _ _), hZ.mono (le_max_right _ _), fun x hx => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hYv x ((le_max_left _ _).trans_lt hx)
  obtain ⟨h6, h7, h8⟩ := hZv x ((le_max_right _ _).trans_lt hx)
  exact ⟨h3, h6, h4, h7, h5, h8⟩

/-- The curves do not meet the cylinders of the current, and they turn round their orbits as often
as possible. -/
theorem TendstoCurrent.eventually_disjoint_and (hC0 : q C ≠ 0) (hC : HasCharts α J α' X' C) :
    ∀ᶠ m in atTop, Disjoint (v m).image (univ ×ˢ C) ∧
      HasTurningEnds (α' m) (X' m) C (q C) (v m).image := by
  have hut := hu.isTamedCurve hα hI.1
  obtain ⟨P₀, N₀, hPN⟩ := Parametrisation.exists_hasEnds hut.2.2.2.2.2.2.1
  obtain ⟨-, hq, hd, h1, h2⟩ := hI.eq_add hα hn he hreg hu hc hPN
  rw [← add_right_cancel h1, ← add_right_cancel h2] at hPN
  have hCq := Finsupp.mem_support_iff.2 hC0
  obtain ⟨U, hU, hUC⟩ := exists_mem_nhdsSet_forall_disjoint hα (P := P + N) (fun C' hC' =>
    (Finset.mem_union.1 (Finsupp.support_add hC')).elim (hPN.isOrbitSet.1 C') (hPN.isOrbitSet.2 C'))
    (hq C hCq)
  obtain ⟨θ, K, Φ, K', Φ', hΦ⟩ := hC U hU
  obtain ⟨S, n, n', hrel, hS⟩ := h.exists_forall_turning hα hn he hreg hs hu hc hI hC0 hΦ hUC
  have h3 : ∀ᶠ m in atTop, ∀ x ∈ Icc (-S) S ×ˢ Icc (0 : ℝ) 1, Φ' m (x.1, x.2, 0) ∉ (v m).image := by
    refine eventually_forall_of_isCompact (isCompact_Icc.prod isCompact_Icc)
      (P := fun q : ℕ × ℝ × ℝ => Φ' q.1 (q.2.1, q.2.2, 0) ∉ (v q.1).image) fun x hx => ?_
    have h4 : Continuous fun x : ℝ × ℝ => (x.1, x.2, (0 : ℂ)) := by fun_prop
    refine (tendsto_fst.prodMk ((h4.tendsto x).comp tendsto_snd)).eventually
      (h.eventually_notMem_image hα hΦ (by simp) ?_)
    by_contra h5
    rw [← ne_eq, currentWeight_ne_zero_iff] at h5
    exact disjoint_left.1 (hd C hCq)
      ⟨trivial, (hΦ.mem_iff (p := (x.1, x.2, 0)) (by simp)).2 rfl⟩ (by simpa using h5)
  filter_upwards [hS, h3] with m ⟨y, y', w, w', hy, hw, hm⟩ h3
  refine ⟨disjoint_left.2 fun p hp hpC => ?_, K' m, Φ' m, θ, S, n, n', y, y', w, w', _, _,
    hΦ.forall_isFibredChart m, hΦ.forall_hasRotation m, hy, hw, hm, hrel⟩
  obtain ⟨x, rfl⟩ := (hΦ.forall_isFibredChart m).exists_eq hpC.2
  have h4 {d : ℕ} {y : Fin d → ℂ} {Z : Set ℂ} (hZ : Z = range y) (h0 : (0 : ℂ) ∈ Z) :
      ∏ i, y i = 0 := by
    obtain ⟨i, hi⟩ := hZ.le h0
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  by_cases h5 : S < x.re
  · obtain ⟨-, -, h6, -, h7, -⟩ := hm (x.re, x.im) h5
    exact h7.1 x.im (h4 h6 ⟨by norm_num, hp⟩)
  by_cases h6 : S < -x.re
  · obtain ⟨-, -, -, h6, -, h7⟩ := hm (-x.re, -x.im) h6
    exact h7.1 (-x.im) (h4 h6 ⟨by norm_num, by simpa using hp⟩)
  obtain ⟨t, ht, h7⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => Φ' m (x.re, t, 0))
    (fun t => by simpa using (hΦ.forall_isFibredChart m).map_add_one (x.re, t, 0)) one_pos x.im
  exact h3 (x.re, t) ⟨⟨by linarith, by linarith⟩, Ico_subset_Icc_self ht⟩ (h7 ▸ hp)

/-- **The curves** do not meet the cylinders of the current. -/
theorem TendstoCurrent.eventually_disjoint (hC0 : q C ≠ 0) (hC : HasCharts α J α' X' C) :
    ∀ᶠ m in atTop, Disjoint (v m).image (univ ×ˢ C) :=
  (h.eventually_disjoint_and hα hn he hreg hs hu hc hI hC0 hC).mono fun _ h => h.1

/-- **The curves** turn round the orbits of the cylinders as often as possible. -/
theorem TendstoCurrent.eventually_hasTurningEnds (hC0 : q C ≠ 0) (hC : HasCharts α J α' X' C) :
    ∀ᶠ m in atTop, HasTurningEnds (α' m) (X' m) C (q C) (v m).image :=
  (h.eventually_disjoint_and hα hn he hreg hs hu hc hI hC0 hC).mono fun _ h => h.2

end IndexOne

end EmbeddedContact
