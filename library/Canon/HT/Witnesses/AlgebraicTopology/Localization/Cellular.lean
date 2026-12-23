import Canon.AlgebraicTopology.Localization.Cellular
import Canon.AlgebraicTopology.Localization.Cellular.Sanity
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.CharP.Algebra

open CategoryTheory Function unitInterval Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Localization.Cellular

variable (T : Set ℕ)

/-- `ℤ_T`, the integers with the primes outside `T` inverted. -/
abbrev ZT : Type := Localization (Int.primeToSubmonoid T)

theorem primeToSubmonoid_le : Int.primeToSubmonoid T ≤ nonZeroDivisors ℤ :=
  le_nonZeroDivisors_of_noZeroDivisors fun h ↦ (Int.mem_primeToSubmonoid.1 h).1 rfl

instance : IsDomain (ZT T) := IsLocalization.isDomain_localization (primeToSubmonoid_le T)

instance : CharZero (ZT T) :=
  charZero_of_injective_algebraMap (IsLocalization.injective _ (primeToSubmonoid_le T))

/-- The infinite simplex on `ℤ_T`: finitely supported probability functions. -/
def simplex : Set (ZT T → ℝ) :=
  {μ | (∀ g, 0 ≤ μ g) ∧ (support μ).Finite ∧ ∑ᶠ g, μ g = 1}

/-- The infinite simplex as a space. -/
abbrev E : Type := simplex T

theorem convex_simplex : Convex ℝ (simplex T) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨fun g ↦ add_nonneg (mul_nonneg ha (hμ.1 g)) (mul_nonneg hb (hν.1 g)), ?_, ?_⟩
  · refine (hμ.2.1.union hν.2.1).subset fun g hg ↦ ?_
    by_contra h
    simp only [Set.mem_union, mem_support, not_or, not_not] at h
    simp [h.1, h.2] at hg
  · have h1 : (support fun g ↦ a * μ g).Finite :=
      hμ.2.1.subset (support_mul_subset_right _ _)
    have h2 : (support fun g ↦ b * ν g).Finite :=
      hν.2.1.subset (support_mul_subset_right _ _)
    change ∑ᶠ g, (a * μ g + b * ν g) = 1
    rw [finsum_add_distrib h1 h2, ← mul_finsum' _ _ hμ.2.1, ← mul_finsum' _ _ hν.2.1, hμ.2.2,
      hν.2.2, mul_one, mul_one, hab]

/-- Translation `(g • μ)(h) = μ(h - g)`. -/
def shift (g : ZT T) (μ : ZT T → ℝ) : ZT T → ℝ := fun h ↦ μ (h - g)

theorem shift_mem {g : ZT T} {μ : ZT T → ℝ} (hμ : μ ∈ simplex T) : shift T g μ ∈ simplex T := by
  refine ⟨fun h ↦ hμ.1 _, ?_, ?_⟩
  · exact hμ.2.1.preimage fun a _ b _ h ↦ sub_left_injective h
  · rw [← hμ.2.2]
    exact finsum_comp_equiv (Equiv.subRight g)

instance : AddAction (ZT T) (E T) where
  vadd g μ := ⟨shift T g μ.1, shift_mem T μ.2⟩
  zero_vadd μ := Subtype.ext (funext fun h ↦ show μ.1 (h - 0) = μ.1 h by rw [sub_zero])
  add_vadd g g' μ := Subtype.ext (funext fun h ↦
    show μ.1 (h - (g + g')) = μ.1 (h - g - g') by rw [sub_sub])

theorem vadd_apply (g : ZT T) (μ : E T) (h : ZT T) : (g +ᵥ μ).1 h = μ.1 (h - g) := rfl

instance : ContinuousConstVAdd (ZT T) (E T) :=
  ⟨fun g ↦ Continuous.subtype_mk (f := fun μ : E T ↦ shift T g μ.1)
    (continuous_pi fun h ↦ (continuous_apply (h - g)).comp continuous_subtype_val)
    fun μ ↦ shift_mem T μ.2⟩

/-- The space `X_T = Δ(ℤ_T)/ℤ_T`. -/
abbrev X : Type := Quotient (AddAction.orbitRel (ZT T) (E T))

/-- The projection `Δ(ℤ_T) → X_T`. -/
def proj : E T → X T := Quotient.mk _

theorem exists_ne_zero (μ : E T) : ∃ h, μ.1 h ≠ 0 := by
  by_contra! h
  have := μ.2.2.2
  simp [h] at this

theorem nsmul_injective {g : ZT T} (hg : g ≠ 0) : Injective fun n : ℕ ↦ n • g := by
  intro n m h
  simp only [nsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ hg h

/-- The action is free. -/
theorem eq_zero_of_vadd_eq {g : ZT T} {μ : E T} (h : g +ᵥ μ = μ) : g = 0 := by
  by_contra hg
  obtain ⟨h₀, hh₀⟩ := exists_ne_zero T μ
  have key : ∀ n : ℕ, μ.1 (h₀ - n • g) = μ.1 h₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, succ_nsmul, ← sub_sub, ← vadd_apply T g μ, h]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ h₀ - n • g)
    (fun n m hnm ↦ nsmul_injective T hg (sub_right_injective hnm)) (fun n ↦ ?_) μ.2.2.1
  simp only [mem_support, key n]
  exact hh₀

theorem eventually_dist_lt (μ : E T) (h : ZT T) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ν in 𝓝 μ, dist (ν.1 h) (μ.1 h) < r :=
  Metric.tendsto_nhds.1 (((continuous_apply h).comp continuous_subtype_val).tendsto μ) r hr

/-- Every point has a neighbourhood disjoint from its nontrivial translates. -/
theorem disjoint (μ : E T) :
    ∃ U ∈ 𝓝 μ, ∀ g : ZT T, ((g +ᵥ ·) '' U ∩ U).Nonempty → g = 0 := by
  classical
  set F := μ.2.2.1.toFinset
  set D := (F ×ˢ F).image fun p ↦ p.1 - p.2
  have hfree : ∀ g : ZT T, ∃ h, g ≠ 0 → μ.1 (h - g) ≠ μ.1 h := by
    intro g
    by_cases hg : g = 0
    · exact ⟨0, fun h ↦ (h hg).elim⟩
    · by_contra! hc
      exact absurd (eq_zero_of_vadd_eq T (Subtype.ext (funext fun h ↦ (hc h).2))) hg
  choose w hw using hfree
  set ε : ℝ := 1 / (2 * F.card + 1)
  have hε : 0 < ε := by positivity
  have hεF : 2 * F.card * ε < 1 := by
    rw [show 2 * (F.card : ℝ) * ε = 2 * F.card / (2 * F.card + 1) by simp [ε]; ring]
    rw [div_lt_one (by positivity)]
    linarith
  set δ : ZT T → ℝ := fun g ↦ dist (μ.1 (w g - g)) (μ.1 (w g)) / 2
  let P : E T → Prop := fun ν ↦ (∀ h ∈ F, dist (ν.1 h) (μ.1 h) < ε) ∧
    ∀ g ∈ D, g ≠ 0 → dist (ν.1 (w g)) (μ.1 (w g)) < δ g ∧
      dist (ν.1 (w g - g)) (μ.1 (w g - g)) < δ g
  have hδ : ∀ g, g ≠ 0 → 0 < δ g := fun g hg ↦ half_pos (dist_pos.2 (hw g hg))
  refine ⟨{ν | P ν}, ?_, fun g ⟨_, ⟨ν, hν, rfl⟩, hgν⟩ ↦ ?_⟩
  · refine Filter.inter_mem ((Filter.eventually_all_finset F).2 fun h _ ↦
      eventually_dist_lt T μ h hε) ((Filter.eventually_all_finset D).2 fun g _ ↦ ?_)
    by_cases hg : g = 0
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hg).elim
    · filter_upwards [eventually_dist_lt T μ (w g) (hδ g hg),
        eventually_dist_lt T μ (w g - g) (hδ g hg)] with ν h1 h2 using fun _ ↦ ⟨h1, h2⟩
  by_contra hg
  by_cases hD : g ∈ D
  · have h1 := (hν.2 g hD hg).2
    have h2 := (hgν.2 g hD hg).1
    rw [vadd_apply] at h2
    have := dist_triangle_left (μ.1 (w g - g)) (μ.1 (w g)) (ν.1 (w g - g))
    simp only [δ] at h1 h2
    linarith
  · have hdisj : Disjoint F (F.image (· - g)) := by
      rw [Finset.disjoint_left]
      intro h hF hF'
      obtain ⟨h', hh', rfl⟩ := Finset.mem_image.1 hF'
      exact hD (Finset.mem_image.2 ⟨(h', h' - g), Finset.mem_product.2 ⟨hh', hF⟩, by simp⟩)
    have hsumμ : ∑ h ∈ F, μ.1 h = 1 := by
      rw [← μ.2.2.2]
      exact (finsum_eq_sum_of_support_subset _ (by simp [F])).symm
    have hlow1 : ∑ h ∈ F, (μ.1 h - ε) < ∑ h ∈ F, ν.1 h ∨ F = ∅ := by
      rcases F.eq_empty_or_nonempty with hF | hF
      · exact Or.inr hF
      · refine Or.inl (Finset.sum_lt_sum_of_nonempty hF fun h hh ↦ ?_)
        have := hν.1 h hh
        rw [Real.dist_eq] at this
        linarith [abs_lt.1 this]
    rcases hlow1 with hlow1 | hF
    · have hlow2 : ∑ h ∈ F, (μ.1 h - ε) < ∑ h ∈ F.image (· - g), ν.1 h := by
        rw [Finset.sum_image fun a _ b _ h ↦ sub_left_injective h]
        refine Finset.sum_lt_sum_of_nonempty ?_ fun h hh ↦ ?_
        · by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne] at hsumμ
        · have := hgν.1 h hh
          rw [Real.dist_eq, vadd_apply] at this
          linarith [abs_lt.1 this]
      have hle : ∑ h ∈ F ∪ F.image (· - g), ν.1 h ≤ 1 := by
        rw [← ν.2.2.2, finsum_eq_sum_of_support_subset (s := ν.2.2.1.toFinset ∪
          (F ∪ F.image (· - g))) _ (by intro x hx; simp [hx])]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun x _ _ ↦ ν.2.1 x
      rw [Finset.sum_union hdisj] at hle
      rw [Finset.sum_sub_distrib, hsumμ, Finset.sum_const, nsmul_eq_mul] at hlow1 hlow2
      linarith
    · simp [hF] at hsumμ

/-- `Δ(ℤ_T) → X_T` is a covering map with deck group `ℤ_T`. -/
theorem isAddQuotientCoveringMap_proj : IsAddQuotientCoveringMap (proj T) (ZT T) where
  __ := isQuotientMap_quotient_mk'
  continuous_const_vadd := (inferInstance : ContinuousConstVAdd (ZT T) (E T)).continuous_const_vadd
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint := disjoint T

/-- The hat function `max(0, 1 - |x|)`. -/
def hat (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem continuous_hat : Continuous hat := by unfold hat; fun_prop

theorem hat_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : hat x = 0 := max_eq_left (by linarith)

open Classical in
/-- The hat functions at the integers, `s ↦ Σₙ hat(s - n) δₙ`. -/
def cfun (s : ℝ) : ZT T → ℝ := fun g ↦
  if h : ∃ n : ℤ, (n : ZT T) = g then hat (s - h.choose) else 0

theorem cfun_intCast (s : ℝ) (n : ℤ) : cfun T s n = hat (s - n) := by
  have h : ∃ m : ℤ, (m : ZT T) = n := ⟨n, rfl⟩
  rw [cfun, dif_pos h, Int.cast_injective h.choose_spec]

theorem cfun_of_not {s : ℝ} {g : ZT T} (hg : ¬ ∃ n : ℤ, (n : ZT T) = g) : cfun T s g = 0 := by
  rw [cfun, dif_neg hg]

open Classical in
theorem support_cfun (s : ℝ) : support (cfun T s) ⊆
    (({((⌊s⌋ : ℤ) : ZT T), ((⌊s⌋ + 1 : ℤ) : ZT T)} : Finset (ZT T)) : Set (ZT T)) := by
  intro g hg
  by_cases h : ∃ n : ℤ, (n : ZT T) = g
  · obtain ⟨n, rfl⟩ := h
    rw [mem_support, cfun_intCast] at hg
    have h1 : |s - n| < 1 := by
      by_contra h1
      exact hg (hat_eq_zero (not_lt.1 h1))
    rw [abs_lt] at h1
    have h2 : n - 1 ≤ ⌊s⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h3 : ⌊s⌋ < n + 1 := Int.floor_lt.2 (by push_cast; linarith)
    have : n = ⌊s⌋ ∨ n = ⌊s⌋ + 1 := by omega
    rcases this with rfl | rfl <;> simp
  · exact absurd (cfun_of_not T h) hg

open Classical in
theorem cfun_mem (s : ℝ) : cfun T s ∈ simplex T := by
  refine ⟨fun g ↦ ?_, (Finset.finite_toSet _).subset (support_cfun T s), ?_⟩
  · unfold cfun
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · rw [finsum_eq_sum_of_support_subset _ (support_cfun T s), Finset.sum_pair (by
      intro h
      have := Int.cast_injective h
      omega), cfun_intCast, cfun_intCast]
    have h0 := Int.fract_nonneg s
    have h1 := Int.fract_lt_one s
    rw [Int.fract] at h0 h1
    simp only [hat]
    push_cast
    rw [abs_of_nonneg h0, abs_of_neg (by linarith : s - (⌊s⌋ + 1) < 0),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- The path of hat functions `ℝ → Δ(ℤ_T)`. -/
def cE (s : ℝ) : E T := ⟨cfun T s, cfun_mem T s⟩

theorem continuous_cE : Continuous (cE T) :=
  Continuous.subtype_mk (continuous_pi fun g ↦ by
    unfold cfun
    split_ifs
    · exact continuous_hat.comp (continuous_id.sub continuous_const)
    · exact continuous_const) _

theorem cE_add_int (s : ℝ) (k : ℤ) : cE T (s + k) = (k : ZT T) +ᵥ cE T s := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [vadd_apply]
  change cfun T (s + k) g = cfun T s (g - k)
  by_cases h : ∃ n : ℤ, (n : ZT T) = g
  · obtain ⟨n, rfl⟩ := h
    rw [cfun_intCast, ← Int.cast_sub, cfun_intCast]
    congr 1
    push_cast
    ring
  · rw [cfun_of_not T h, cfun_of_not T fun ⟨n, hn⟩ ↦ h ⟨n + k, by push_cast; rw [hn]; ring⟩]

instance : Nonempty (E T) := ⟨cE T 0⟩

instance : ContractibleSpace (E T) := (convex_simplex T).contractibleSpace ⟨_, (cE T 0).2⟩

instance : PathConnectedSpace (X T) :=
  (isAddQuotientCoveringMap_proj T).toIsQuotientMap.surjective.pathConnectedSpace
    (isAddQuotientCoveringMap_proj T).continuous

/-- The basepoint of `X_T`. -/
def x₀ : X T := proj T (cE T 0)

/-- `t ↦ [hat functions at t / 2π]`, a `2π`-periodic map `ℝ → X_T`. -/
def pR : C(ℝ, X T) :=
  ⟨fun t ↦ proj T (cE T (t / (2 * Real.pi))),
    (isAddQuotientCoveringMap_proj T).continuous.comp
      ((continuous_cE T).comp (continuous_id.div_const _))⟩

/-- `exp : ℝ → S¹` as a continuous map. -/
def expC : C(ℝ, ULift.{0} Circle) :=
  ⟨PointedTopCat.expU, PointedTopCat.isAddQuotientCoveringMap_expU.continuous⟩

theorem pR_factors : FactorsThrough (pR T) expC := by
  intro a b hab
  obtain ⟨⟨g, hg⟩, rfl⟩ := PointedTopCat.isAddQuotientCoveringMap_expU.apply_eq_iff_mem_orbit.1 hab
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
  change proj T (cE T ((k • (2 * Real.pi) + b) / (2 * Real.pi))) = proj T (cE T (b / _))
  rw [show (k • (2 * Real.pi) + b) / (2 * Real.pi) = b / (2 * Real.pi) + k by
    rw [zsmul_eq_mul]; field_simp; ring, cE_add_int]
  exact (isAddQuotientCoveringMap_proj T).map_vadd _

/-- `φ : S¹ → X_T`. -/
def φ : C(ULift.{0} Circle, X T) :=
  (PointedTopCat.isAddQuotientCoveringMap_expU.toIsQuotientMap (f := expC)).lift (pR T)
    (pR_factors T)

theorem φ_expU (t : ℝ) : φ T (PointedTopCat.expU t) = pR T t :=
  ContinuousMap.congr_fun ((PointedTopCat.isAddQuotientCoveringMap_expU.toIsQuotientMap
    (f := expC)).lift_comp (pR T) (pR_factors T)) t

theorem φ_one : φ T (ULift.up 1) = x₀ T := by
  rw [← PointedTopCat.expU_zero, φ_expU]
  simp [pR, x₀]

/-- If `Δ(ℤ_T)` covers `X_T`, every generalized loop `(Iᴺ, ∂Iᴺ) → (X_T, x)` with `|N| ≥ 2` is
homotopic rel `∂Iᴺ` to the constant loop. -/
theorem genLoop_homotopic_const {N : Type*} [DecidableEq N] {x : X T} {i j : N} (hij : i ≠ j)
    {e₀ : E T} (he₀ : proj T e₀ = x) (γ : GenLoop N (X T) x) :
    GenLoop.Homotopic γ GenLoop.const := by
  have hp := (isAddQuotientCoveringMap_proj T).isCoveringMap
  have h0 : (fun _ ↦ 0 : N → I) ∈ Cube.boundary N := ⟨i, Or.inl rfl⟩
  let H : C(I × (N → I), X T) := (γ : C(N → I, X T)).comp PointedTopCat.cubeScale
  have H0 : ∀ y, H (0, y) = proj T (ContinuousMap.const (N → I) e₀ y) := fun y ↦ by
    have hy : PointedTopCat.cubeScale ((0 : I), y) = fun _ ↦ 0 :=
      funext fun k ↦ Subtype.ext (zero_mul _)
    simp only [H, ContinuousMap.comp_apply, hy, ContinuousMap.const_apply, he₀]
    exact γ.2 _ h0
  let L := hp.liftHomotopy H (ContinuousMap.const _ e₀) H0
  let Γ : C(N → I, E T) := L.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))
  have hΓ : ∀ y, proj T (Γ y) = γ y := fun y ↦ by
    have h := congr_fun (hp.liftHomotopy_lifts H _ H0) ((1 : I), y)
    have hy : PointedTopCat.cubeScale ((1 : I), y) = y := funext fun k ↦ Subtype.ext (one_mul _)
    simp only [comp_apply] at h
    change proj T (L ((1 : I), y)) = γ y
    rw [h]
    simp only [H, ContinuousMap.comp_apply, hy]
    rfl
  have hfib : ∀ y ∈ Cube.boundary N, Γ y ∈ proj T ⁻¹' {x} := fun y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hΓ]
    exact γ.2 y hy
  have hdisc : _root_.IsDiscrete (proj T ⁻¹' {x}) :=
    isDiscrete_iff_discreteTopology.2 (hp x).discreteTopology_fiber
  have face : ∀ (k : N) (a : I), (a = 0 ∨ a = 1) → ∀ y z : N → I, y k = a → z k = a →
      Γ y = Γ z := by
    intro k a ha y z hy hz
    have hS : _root_.IsPreconnected (Set.range fun w : N → I ↦ update w k a) :=
      isPreconnected_range (continuous_id.update k continuous_const)
    refine hS.constant_of_mapsTo hdisc Γ.continuous.continuousOn ?_ ⟨y, ?_⟩ ⟨z, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact hfib _ ⟨k, by simpa using ha⟩
    · simp [← hy]
    · simp [← hz]
  let c := Γ fun _ ↦ 0
  have hc : ∀ y ∈ Cube.boundary N, Γ y = c := by
    rintro y ⟨k, hk⟩
    obtain ⟨k', hk'⟩ : ∃ k', k' ≠ k := if h : i = k then ⟨j, h ▸ hij.symm⟩ else ⟨i, h⟩
    have h1 := face k (y k) hk y (update (fun _ ↦ 0) k (y k)) rfl (by simp)
    have h2 := face k' 0 (Or.inl rfl) (update (fun _ ↦ 0) k (y k)) (fun _ ↦ 0)
      (by simp [hk']) rfl
    exact h1.trans h2
  have hpc : proj T c = x := by
    have := hfib _ h0
    simpa using this
  let seg : I × (N → I) → E T := fun ty ↦
    ⟨(1 - (ty.1 : ℝ)) • (Γ ty.2).1 + (ty.1 : ℝ) • c.1, convex_simplex T (Γ ty.2).2 c.2
      (sub_nonneg.2 ty.1.2.2) ty.1.2.1 (by ring)⟩
  have hseg : Continuous seg := Continuous.subtype_mk (by fun_prop) _
  refine ⟨{ toFun := fun ty ↦ proj T (seg ty)
            continuous_toFun := hp.continuous.comp hseg
            map_zero_left := fun y ↦ by
              simp only [seg, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
              exact hΓ y
            map_one_left := fun y ↦ by
              simp only [seg, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
              exact hpc
            prop' := fun t y hy ↦ by
              have : seg (t, y) = c := Subtype.ext (by
                simp only [seg, hc y hy]
                rw [← add_smul, sub_add_cancel, one_smul])
              simp only [ContinuousMap.coe_mk, this, hpc]
              exact (γ.2 y hy).symm }⟩

/-- `πₙ(X_T) = 0` for `n ≥ 2`. -/
theorem subsingleton_pi (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n (X T) (x₀ T)) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun γ δ ↦ Quotient.sound <|
    GenLoop.Homotopic.equiv.trans
      (genLoop_homotopic_const T (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by simp [Fin.ext_iff]) rfl γ)
      (GenLoop.Homotopic.equiv.symm
        (genLoop_homotopic_const T (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
          (by simp [Fin.ext_iff]) rfl δ))⟩

/-- `π₁ ≃* FundamentalGroup`, for the group law `HomotopyGroup.Pi 1` carries. -/
def piOneEquiv {Y : Type*} [TopologicalSpace Y] (y : Y) :
    HomotopyGroup.Pi 1 Y y ≃* FundamentalGroup Y y where
  toEquiv := homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)
  map_mul' a b := Quotient.inductionOn₂ a b fun p q ↦ by
    simp only [HomotopyGroup.mul_spec (i := default)]
    apply Quotient.sound
    rw [HomotopyGroup.genLoopEquivOfUnique_transAt (Fin 1) p q]

/-- The basepoint of `Δ(ℤ_T)` over `x₀`. -/
def e₀ : proj T ⁻¹' {x₀ T} := ⟨cE T 0, rfl⟩

/-- `π₁(X_T) ≃* ℤ_Tᵐᵒᵖ`, the deck group. -/
def fgX : FundamentalGroup (X T) (x₀ T) ≃* (Multiplicative (ZT T))ᵐᵒᵖ :=
  (isAddQuotientCoveringMap_proj T).fundamentalGroupEquiv (e₀ T)

/-- `π₁(X_T)` is abelian. -/
theorem mul_comm_pi (a b : HomotopyGroup.Pi 1 (X T) (x₀ T)) : a * b = b * a :=
  PointedTopCat.mul_comm_of_injective ((piOneEquiv _).trans (fgX T)).toMonoidHom
    (MulEquiv.injective _) a b

/-- A path `e ⇝ g • e` upstairs maps to the deck transformation `g`. -/
theorem fundamentalGroupEquiv_fromPath {E' Y G : Type*} [TopologicalSpace E'] [TopologicalSpace Y]
    [AddGroup G] [AddAction G E'] [SimplyConnectedSpace E'] {p : E' → Y}
    (hp : IsAddQuotientCoveringMap p G) {y : Y} (e : p ⁻¹' {y}) (g : G)
    (Γ : Path e.1 (g +ᵥ e.1)) (h₁ : y = p (g +ᵥ e.1)) :
    hp.fundamentalGroupEquiv e
      (FundamentalGroup.fromPath ⟦(Γ.map hp.continuous).cast e.2.symm h₁⟧) =
      MulOpposite.op (Multiplicative.ofAdd g) := by
  let e' : p ⁻¹' {y} := ⟨g +ᵥ e.1, h₁.symm⟩
  change hp.fundamentalGroupToMulOpposite e _ = _
  rw [IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
  change (e' : E') = _
  rw [← hp.isCoveringMap.monodromy_eq_of_map_eq (ex := e) (ey := e')
    (γ := ⟦(Γ.map hp.continuous).cast e.2.symm h₁⟧) ⟦Γ⟧ rfl]

/-- `2π`, the generator of the deck group of `exp`. -/
def twoPi : AddSubgroup.zmultiples (2 * Real.pi) := ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩

/-- `t ↦ 2πt`, the lift of the generator of `π₁(S¹)`. -/
def Γ₀ : Path (0 : ℝ) (twoPi +ᵥ (0 : ℝ)) where
  toFun t := 2 * Real.pi * t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := show 2 * Real.pi * ((1 : I) : ℝ) = 2 * Real.pi + 0 by simp

/-- The basepoint `0` over `1 ∈ S¹`. -/
def eS : PointedTopCat.expU.{0} ⁻¹' {ULift.up 1} := ⟨0, PointedTopCat.expU_zero⟩

theorem expU_twoPi : ULift.up 1 = PointedTopCat.expU.{0} (twoPi +ᵥ (0 : ℝ)) := by
  rw [PointedTopCat.isAddQuotientCoveringMap_expU.map_vadd, PointedTopCat.expU_zero]

/-- The generator of `π₁(S¹, 1)`. -/
def γS : Path (ULift.up (1 : Circle)) (ULift.up 1) :=
  (Γ₀.map PointedTopCat.isAddQuotientCoveringMap_expU.{0}.continuous).cast eS.2.symm expU_twoPi

theorem fgS_γS : PointedTopCat.isAddQuotientCoveringMap_expU.fundamentalGroupEquiv eS
    (FundamentalGroup.fromPath ⟦γS⟧) = MulOpposite.op (Multiplicative.ofAdd twoPi) :=
  fundamentalGroupEquiv_fromPath _ eS twoPi Γ₀ expU_twoPi

/-- `t ↦ hat functions at t`, from `δ₀` to `δ₁`. -/
def Γ₁ : Path (e₀ T).1 ((1 : ZT T) +ᵥ (e₀ T).1) where
  toFun t := cE T t
  continuous_toFun := (continuous_cE T).comp continuous_subtype_val
  source' := by simp [e₀]
  target' := by
    have := cE_add_int T 0 1
    simp only [zero_add, Int.cast_one] at this
    simpa [e₀] using this

theorem x₀_eq : x₀ T = proj T ((1 : ZT T) +ᵥ (e₀ T).1) :=
  ((isAddQuotientCoveringMap_proj T).map_vadd _).symm

/-- The loop `φ ∘ γS` in `X_T`. -/
def γX : Path (x₀ T) (x₀ T) :=
  ((Γ₁ T).map (isAddQuotientCoveringMap_proj T).continuous).cast (e₀ T).2.symm (x₀_eq T)

theorem fgX_γX : fgX T (FundamentalGroup.fromPath ⟦γX T⟧) =
    MulOpposite.op (Multiplicative.ofAdd (1 : ZT T)) :=
  fundamentalGroupEquiv_fromPath _ (e₀ T) 1 (Γ₁ T) (x₀_eq T)

theorem key_map : piOneEquiv (x₀ T) (HomotopyGroup.mapHom (φ T) (φ_one T) 0
    ((piOneEquiv _).symm (FundamentalGroup.fromPath ⟦γS⟧))) =
      FundamentalGroup.fromPath ⟦γX T⟧ := by
  refine congrArg (fun q : Path (x₀ T) (x₀ T) ↦ FundamentalGroup.fromPath ⟦q⟧)
    (Path.ext (funext fun t ↦ ?_))
  change φ T (PointedTopCat.expU (2 * Real.pi * t)) = proj T (cE T t)
  rw [φ_expU]
  change proj T (cE T (2 * Real.pi * t / (2 * Real.pi))) = _
  rw [mul_div_cancel_left₀ _ (by positivity)]

/-- `π₁(X_T) → ℤ_T`. -/
def ψX : HomotopyGroup.Pi 1 (X T) (x₀ T) →* Multiplicative (ZT T) where
  toFun a := (fgX T (piOneEquiv _ a)).unop
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, MulOpposite.unop_mul]
    exact mul_comm _ _

/-- `π₁(S¹) → 2πℤ`. -/
def ψS : HomotopyGroup.Pi 1 (ULift.{0} Circle) (ULift.up 1) →*
    Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) where
  toFun a := (PointedTopCat.isAddQuotientCoveringMap_expU.fundamentalGroupEquiv eS
    (piOneEquiv _ a)).unop
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, MulOpposite.unop_mul]
    exact mul_comm _ _

theorem lift_injective {G H : Type*} [Group G] [CommGroup H] (ψ : G →* H)
    (hψ : Injective ψ) : Injective (Abelianization.lift ψ) := by
  intro x y h
  obtain ⟨a, rfl⟩ : ∃ a, Abelianization.of a = x := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ : ∃ b, Abelianization.of b = y := QuotientGroup.mk_surjective y
  rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h
  rw [hψ h]

/-- `π₁(X_T)^{ab} → ℤ_T`. -/
def βX : Additive (Abelianization (HomotopyGroup.Pi 1 (X T) (x₀ T))) →ₗ[ℤ] ZT T :=
  (MonoidHom.toAdditiveLeft (Abelianization.lift (ψX T))).toIntLinearMap

/-- `π₁(S¹)^{ab} → 2πℤ`. -/
def βS : Additive (Abelianization (HomotopyGroup.Pi 1 (ULift.{0} Circle) (ULift.up 1))) →+
    AddSubgroup.zmultiples (2 * Real.pi) :=
  MonoidHom.toAdditiveLeft (Abelianization.lift ψS)

theorem βX_bijective : Bijective (βX T) := by
  refine ⟨fun x y h ↦ lift_injective (ψX T) (fun a b h ↦ (piOneEquiv _).injective
    ((fgX T).injective (MulOpposite.unop_injective h))) h, fun m ↦ ?_⟩
  refine ⟨Additive.ofMul (Abelianization.of ((piOneEquiv _).symm ((fgX T).symm
    (MulOpposite.op (Multiplicative.ofAdd m))))), ?_⟩
  change Multiplicative.toAdd (Abelianization.lift (ψX T) (Abelianization.of _)) = m
  rw [Abelianization.lift_apply_of]
  simp [ψX]

/-- The generator of `π₁(S¹)^{ab}`. -/
def a₀ : Additive (Abelianization (HomotopyGroup.Pi 1 (ULift.{0} Circle) (ULift.up 1))) :=
  Additive.ofMul (Abelianization.of ((piOneEquiv _).symm (FundamentalGroup.fromPath ⟦γS⟧)))

theorem βS_a₀ : βS a₀ = twoPi := by
  change Multiplicative.toAdd (Abelianization.lift ψS (Abelianization.of _)) = _
  rw [Abelianization.lift_apply_of]
  simp only [ψS, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]
  rw [fgS_γS]
  rfl

/-- The localization map of the structure. -/
def fX : Additive (Abelianization (HomotopyGroup.Pi 1 (ULift.{0} Circle) (ULift.up 1))) →ₗ[ℤ]
    Additive (Abelianization (HomotopyGroup.Pi 1 (X T) (x₀ T))) :=
  (MonoidHom.toAdditive
    (Abelianization.map (HomotopyGroup.mapHom (φ T) (φ_one T) 0))).toIntLinearMap

theorem βX_fX_a₀ : βX T (fX T a₀) = 1 := by
  change Multiplicative.toAdd (Abelianization.lift (ψX T)
    (Abelianization.map _ (Abelianization.of _))) = _
  rw [Abelianization.map_of, Abelianization.lift_apply_of]
  change Multiplicative.toAdd (fgX T (piOneEquiv _ _)).unop = _
  rw [key_map, fgX_γX]
  rfl

theorem α_bijective : Bijective (zmultiplesHom _ a₀).toIntLinearMap := by
  have hβS : Injective βS := fun x y h ↦ lift_injective ψS (fun a b h ↦
    (piOneEquiv _).injective
      ((PointedTopCat.isAddQuotientCoveringMap_expU.fundamentalGroupEquiv eS).injective
        (MulOpposite.unop_injective h))) h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun n m h ↦ ?_, fun a ↦ ?_⟩
  · have h' := congrArg (fun x ↦ ((βS x : AddSubgroup.zmultiples (2 * Real.pi)) : ℝ)) h
    simp only [AddMonoidHom.coe_toIntLinearMap, zmultiplesHom_apply, map_zsmul, βS_a₀,
      AddSubgroup.coe_zsmul, twoPi, zsmul_eq_mul] at h'
    exact_mod_cast mul_right_cancel₀ hpi h'
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (βS a).2
    refine ⟨k, hβS (Subtype.ext ?_)⟩
    simp only [AddMonoidHom.coe_toIntLinearMap, zmultiplesHom_apply, map_zsmul, βS_a₀,
      AddSubgroup.coe_zsmul, twoPi]
    exact hk

/-- `ℤ → ℤ_T` is a localization of `ℤ`-modules. -/
theorem isLocalizedModule_intCast :
    IsLocalizedModule (Int.primeToSubmonoid T) (Int.castAddHom (ZT T)).toIntLinearMap where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hs := IsLocalization.map_units (ZT T) s
    rw [eq_intCast] at hs
    have : ⇑(algebraMap ℤ (Module.End ℤ (ZT T)) s) = fun x ↦ ((s : ℤ) : ZT T) * x :=
      funext fun x ↦ by rw [Module.algebraMap_end_apply, zsmul_eq_mul]
    rw [this]
    exact ⟨fun a b h ↦ hs.mul_left_cancel h, fun y ↦ ⟨↑hs.unit⁻¹ * y,
      show _ * _ = y by rw [← mul_assoc, hs.mul_val_inv, one_mul]⟩⟩
  surj y := by
    obtain ⟨⟨x, s⟩, h⟩ := IsLocalization.surj (Int.primeToSubmonoid T) y
    refine ⟨⟨x, s⟩, ?_⟩
    simp only [eq_intCast] at h
    change ((s : ℤ)) • y = (x : ZT T)
    rw [zsmul_eq_mul, mul_comm, h]
  exists_of_eq {x₁ x₂} h := ⟨1, by
    have : x₁ = x₂ := Int.cast_injective (α := ZT T) h
    rw [this]⟩

/-- `φ_*` on `π₁^{ab}` is a localization of `ℤ`-modules at the integers prime to `T`. -/
theorem isLocalizedModule_fX : IsLocalizedModule (Int.primeToSubmonoid T) (fX T) := by
  have hL : βX T ∘ₗ (fX T ∘ₗ (zmultiplesHom _ a₀).toIntLinearMap) =
      (Int.castAddHom (ZT T)).toIntLinearMap := LinearMap.ext_ring (by
    simp only [LinearMap.coe_comp, comp_apply, AddMonoidHom.coe_toIntLinearMap,
      zmultiplesHom_apply, one_zsmul, βX_fX_a₀, Int.coe_castAddHom, Int.cast_one])
  have : IsLocalizedModule (Int.primeToSubmonoid T)
      (βX T ∘ₗ (fX T ∘ₗ (zmultiplesHom _ a₀).toIntLinearMap)) :=
    hL ▸ isLocalizedModule_intCast T
  replace this := (IsLocalizedModule.comp_iff_of_bijective_left (S := Int.primeToSubmonoid T)
    (e := βX T) (βX_bijective T)).1 this
  exact (IsLocalizedModule.comp_iff_of_bijective_right (S := Int.primeToSubmonoid T)
    (e := (zmultiplesHom _ a₀).toIntLinearMap) α_bijective).1 this

end HT.Witnesses.AlgebraicTopology.Localization.Cellular
