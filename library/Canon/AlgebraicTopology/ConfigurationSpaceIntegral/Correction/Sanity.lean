import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Correction
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Alexander
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Clutched
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Framing
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Product

open Set Function Metric Manifold
open scoped ContDiff Topology unitInterval

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝓠" n:max => modelWithCornersEuclideanQuadrant n

universe u

namespace DiskBundle.CorrectionSanity

open NormalizedConfigurationSpace

/-- The gauge `v ↦ 2v` on `ℝ¹`: the fibre metric `4⟨·,·⟩`. -/
abbrev twice : 𝔼 1 ≃L[ℝ] 𝔼 1 := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)

/-- `S_1(V)` is empty: its only point would be `y_1 = 0`, of norm `0 ≠ 1`. -/
theorem bundle_one_eq_empty {d : ℕ} {X : Type*} (g : X → 𝔼 d ≃L[ℝ] 𝔼 d) : bundle g 1 = ∅ := by
  ext ⟨x, y⟩
  simp only [bundle, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro _ h0
  rw [Fin.sum_univ_one, h0 0 rfl, map_zero, norm_zero]
  norm_num

/-- For the standard metric the fibre of `S_n(V)` is `S_n(ℝ^d)`. -/
theorem mem_bundle_refl_iff {d n : ℕ} {X : Type*} (x : X) (y : Fin n → 𝔼 d) :
    (x, y) ∈ bundle (fun _ : X ↦ ContinuousLinearEquiv.refl ℝ (𝔼 d)) n ↔
      ∃ z : NormalizedConfigurationSpace d n, z.1.1 = y := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨y, h1⟩, h2, by simpa using h3⟩, rfl⟩
  · rintro ⟨⟨⟨z, hz⟩, h2, h3⟩, rfl⟩
    exact ⟨hz, h2, by simpa using h3⟩

/-- With the metric `4⟨·,·⟩` the point `(0, e_1/2)` lies in `S_2(V)`: normalised by the fibre
metric, not the standard norm. -/
theorem mem_bundle_twice :
    ((), ![0, EuclideanSpace.single 0 (1 / 2 : ℝ)]) ∈ bundle (fun _ : Unit ↦ twice) 2 := by
  have hne : EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) ≠ 0 := by
    rw [← norm_ne_zero_iff, PiLp.norm_single]; norm_num
  refine ⟨Fin.cons_injective_iff.2
    ⟨fun ⟨i, hi⟩ ↦ hne (by rw [Subsingleton.elim i 0] at hi; exact hi),
      injective_of_subsingleton _⟩, fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := Fin.ext hi; rfl
  · simp [Fin.sum_univ_two, Units.smul_def, norm_smul, PiLp.norm_single]

/-- The diagonal action is an action: `(gh)·y = g·(h·y)`. -/
theorem isometryAct_mul {d n : ℕ} (g h : 𝔼 d ≃ₗᵢ[ℝ] 𝔼 d) (y : NormalizedConfigurationSpace d n) :
    isometryAct (g * h) y = isometryAct g (isometryAct h y) := rfl

/-- `-1 ∈ O(d)` acts by `y ↦ -y`. -/
theorem isometryAct_neg {d n : ℕ} (y : NormalizedConfigurationSpace d n) (i : Fin n) :
    (isometryAct (LinearIsometryEquiv.neg ℝ) y).1.1 i = -y.1.1 i := rfl

/-- On `S_2(V)` the edge map of the identity labelling is the identity: points are normalised. -/
theorem edgeMap_refl {d : ℕ} {X : Type*} (g : X → 𝔼 d ≃L[ℝ] 𝔼 d) (p : bundle g 2) :
    edgeMap g (Function.Embedding.refl _) p = p := by
  obtain ⟨⟨x, y⟩, h1, h2, h3⟩ := p
  dsimp only at h1 h2 h3
  have h0 : y 0 = 0 := h2 0 rfl
  rw [Fin.sum_univ_two, h0, map_zero, norm_zero] at h3
  have hn : ‖g x (y 1)‖ = 1 := by nlinarith [norm_nonneg (g x (y 1))]
  refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_))
  fin_cases i
  · exact h0.symm
  · simp [edgeMap, h0, hn]

/-- The edge map of the transposition is the antipode `(0, u) ↦ (0, -u)` of `S_2(V) = SV`. -/
theorem edgeMap_swap {d : ℕ} {X : Type*} (g : X → 𝔼 d ≃L[ℝ] 𝔼 d) (p : bundle g 2) :
    (edgeMap g (Equiv.swap (0 : Fin 2) 1).toEmbedding p).1.2 1 = -p.1.2 1 := by
  obtain ⟨⟨x, y⟩, h1, h2, h3⟩ := p
  dsimp only at h1 h2 h3
  have h0 : y 0 = 0 := h2 0 rfl
  rw [Fin.sum_univ_two, h0, map_zero, norm_zero] at h3
  have hn : ‖g x (y 1)‖ = 1 := by nlinarith [norm_nonneg (g x (y 1))]
  simp [edgeMap, h0, hn]

open SphereConfigurationSpace.FultonMacPherson in
/-- For `j = 0` no point collides with `∞`: the infinite face is all of `C̄_n(S^d, ∞)`. -/
theorem infiniteFace_zero (d n : ℕ) : infiniteFace d n 0 = univ := by
  refine eq_univ_of_forall fun p ↦ closure_subtype.2 (closure_mono ?_ p.2)
  rintro _ ⟨c, rfl⟩
  refine ⟨⟨_, subset_closure ⟨c, rfl⟩⟩, fun i j ↦ ?_, rfl⟩
  have hinj : Injective (SphereConfigurationSpace.withInfty c) := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (c.1 b).2
    · exact absurd h (c.1 a).2
    · exact congrArg some (c.2 (Subtype.ext h))
  show c.withInfty i = c.withInfty j ↔ _
  rw [hinj.eq_iff]
  refine ⟨Or.inl, ?_⟩
  rintro (h | ⟨hi, hj⟩)
  · exact h
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, not_lt_zero, and_false,
      false_and, exists_false, or_false] at hi hj
    rw [hi, hj]

open SphereConfigurationSpace.FultonMacPherson in
/-- On the infinite face the first `j` points sit at `∞`: `x_i = ∞` for `i ≤ j`. -/
theorem infiniteFace_collide {d n j : ℕ} {p : SphereConfigurationSpace.FultonMacPherson d n}
    (hp : p ∈ infiniteFace d n j) (i : Fin n) (hi : (i : ℕ) < j) :
    p.1.1 (some i) = p.1.1 none := by
  have hc : IsClosed {q : SphereConfigurationSpace.FultonMacPherson d n |
      q.1.1 (some i) = q.1.1 none} :=
    isClosed_eq ((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))
      ((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))
  exact closure_minimal (fun q hq ↦ (hq (some i) none).2 (Or.inr ⟨by simp [hi], by simp⟩)) hc hp

/-- The sum of `N_k` copies of a homotopy `(k + 4)`-sphere is zero in `Θ^{k+4}`. -/
theorem iterationOrder_nsmul (k : ℕ) (x : ComplementaryLemmas.HomotopySphereGroup (k + 4)) :
    iterationOrder k • x = 0 := by
  rw [iterationOrder, mul_assoc, mul_comm, mul_nsmul', AddMonoid.exponent_nsmul_eq_zero, nsmul_zero]

/-- The number `N_k` kills `π_{k+4} SO_4`. -/
theorem pow_iterationOrder (k : ℕ)
    (x : π_ (k + 4) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) : x ^ iterationOrder k = 1 := by
  rw [iterationOrder, mul_right_comm, pow_mul', Monoid.pow_exponent_eq_one, one_pow]

/-- The number `N_k` kills `π_{k+3} SO_4`. -/
theorem pow_iterationOrder' (k : ℕ)
    (x : π_ (k + 3) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) : x ^ iterationOrder k = 1 := by
  rw [iterationOrder, pow_mul', Monoid.pow_exponent_eq_one, one_pow]

/-- The sum of `N_k'` copies of a homotopy `(k + 5)`-sphere is zero in `Θ^{k+5}`. -/
theorem cobordismOrder_nsmul (k : ℕ) (x : ComplementaryLemmas.HomotopySphereGroup (k + 5)) :
    cobordismOrder k • x = 0 := by
  rw [cobordismOrder, mul_comm, mul_nsmul', AddMonoid.exponent_nsmul_eq_zero, nsmul_zero]

/-- The iteration by `N_k'` is one by `N_k` followed by another one. -/
theorem iterationOrder_dvd_cobordismOrder (k : ℕ) : iterationOrder k ∣ cobordismOrder k :=
  dvd_mul_left _ _

/-- The corner `(1, …, 1)` lies on `∂I^k` (Mathlib's `Cube.boundary`). -/
theorem one_mem_cubeBoundary (k : ℕ) [NeZero k] :
    (fun _ ↦ 1 : I^(Fin k)) ∈ Cube.boundary (Fin k) :=
  ⟨0, Or.inr rfl⟩

/-- The centre `(1/2, …, 1/2)` does not lie on `∂I^k` (Mathlib's `Cube.boundary`). -/
theorem half_notMem_cubeBoundary (k : ℕ) :
    (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩ : I^(Fin k)) ∉ Cube.boundary (Fin k) := by
  rintro ⟨i, h | h⟩ <;> rw [Subtype.ext_iff] at h <;> norm_num at h

/-- The second of two slabs starts at `1/2`: `s_1(0) = ((1 + 0)/2)`. -/
theorem cubeSlab_two_one :
    (cubeSlab 2 1 (fun _ ↦ 0 : I^(Fin 1)) 0 : ℝ) = 1 / 2 := by
  simp [cubeSlab, projIcc]
  norm_num

/-- The slab maps match across the walls: `s_j` at `t_1 = 1` is `s_{j+1}` at `t_1 = 0`. -/
theorem cubeSlab_wall {k : ℕ} [NeZero k] (N : ℕ) (j j' : Fin N) (hj : (j' : ℕ) = j + 1)
    (t t' : I^(Fin k)) (ht : t 0 = 1) (ht' : t' 0 = 0) (h : ∀ i, i ≠ 0 → t i = t' i) :
    cubeSlab N j t = cubeSlab N j' t' :=
  ComplementaryLemmas.cubeSlab_eq_cubeSlab j t hj ht ht' h

/-- The Alexander isotopy `v ↦ b g(v / b)` from the identity to `g` is continuous and consists of
diffeomorphisms of the disk, but it is a map of disk bundles over the interval only for `g = 1`: maps
of disk bundles are smooth in the direction of the base. -/
theorem isDiskBundleMap_alexander_iff {d : ℕ} (g : diffDiskBoundary d) :
    ComplementaryLemmas.IsDiskBundleMap (ComplementaryLemmas.DiskBundle.trivial (𝓡∂ 1) (Icc (0 : ℝ) 1) d)
      (ComplementaryLemmas.DiskBundle.trivial (𝓡∂ 1) (Icc (0 : ℝ) 1) d) id
      (fun x ↦ ⟨x.proj, (ComplementaryLemmas.DiskBundle.alexander g x.proj : Equiv.Perm (𝔼 d)) x.2⟩) ↔
        g = 1 := by
  refine ⟨fun h ↦ ComplementaryLemmas.DiskBundle.eq_one_of_contMDiff_alexander g ?_, ?_⟩
  · exact (contMDiff_snd.comp
      ((ComplementaryLemmas.DiskBundle.trivialDiffeomorph (𝓡∂ 1) (Icc (0 : ℝ) 1) d).symm.contMDiff.comp
        (h.contMDiff.comp (ComplementaryLemmas.DiskBundle.trivialDiffeomorph _ _ d).contMDiff))).of_le
          (by simp)
  · rintro rfl
    simp only [ComplementaryLemmas.DiskBundle.alexander_one]
    exact ⟨contMDiff_id, fun _ ↦ rfl, fun _ ↦ ⟨1, fun _ ↦ rfl⟩⟩

/-- A map of disk bundles determines the map of the bases. -/
theorem base_eq_of_isDiskBundleMap {EB HB EB' HB' : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
    {J : ModelWithCorners ℝ EB HB} {J' : ModelWithCorners ℝ EB' HB'} {B B' : Type*}
    [TopologicalSpace B] [TopologicalSpace B'] [ChartedSpace HB B] [ChartedSpace HB' B'] {d : ℕ}
    {Z : DiskBundle J B d} {Z' : DiskBundle J' B' d} {φ φ' : B → B'}
    {Φ : Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    (h : ComplementaryLemmas.IsDiskBundleMap Z Z' φ Φ) (h' : ComplementaryLemmas.IsDiskBundleMap Z Z' φ' Φ) :
    φ = φ' :=
  funext fun b ↦ (h.proj ⟨b, (0 : 𝔼 d)⟩).symm.trans (h'.proj ⟨b, (0 : 𝔼 d)⟩)

/-- A map of disk bundles over an injective map is injective: on the fibres it is a bijection. -/
theorem injective_of_isDiskBundleMap {EB HB EB' HB' : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
    [TopologicalSpace HB'] {J : ModelWithCorners ℝ EB HB} {J' : ModelWithCorners ℝ EB' HB'}
    {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] [ChartedSpace HB B]
    [ChartedSpace HB' B'] {d : ℕ} {Z : DiskBundle J B d} {Z' : DiskBundle J' B' d} {φ : B → B'}
    {Φ : Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    (h : ComplementaryLemmas.IsDiskBundleMap Z Z' φ Φ) (hφ : Injective φ) : Injective Φ := by
  rintro ⟨b, v⟩ ⟨b', v'⟩ hv
  obtain rfl : b = b' := hφ ((h.proj ⟨b, v⟩).symm.trans ((congrArg _ hv).trans (h.proj ⟨b', v'⟩)))
  obtain ⟨g, hg⟩ := h.fibre b
  have hv2 : (show 𝔼 d from (Φ ⟨b, v⟩).2) = (Φ ⟨b, v'⟩).2 := by rw [hv]
  exact congrArg _ ((g : Equiv.Perm (𝔼 d)).injective ((hg v).symm.trans (hv2.trans (hg v'))))

/-- In a clutched bundle the coordinates of the chosen local trivialisations do not frame the vertical
tangent bundle, unless the clutching diffeomorphism is the identity: a framing is continuous where
the chosen trivialisation changes. -/
theorem eq_one_of_isVerticalFraming_refl {d : ℕ} (g : diffDiskBoundary d)
    (h : ComplementaryLemmas.IsVerticalFraming (ComplementaryLemmas.DiskBundle.clutched 𝓘(ℝ, ℝ)
      ⟨projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩ g)
        fun _ ↦ ContinuousLinearEquiv.refl ℝ (𝔼 d)) : g = 1 :=
  ComplementaryLemmas.eq_one_of_isVerticalFraming_refl g h

variable {k d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]

/-- Every bundle is standard over a point (the chart at the point agrees with itself). -/
theorem isStandardOn_singleton (Z : DiskBundle (𝓠 k) B d) (b : B) : Z.IsStandardOn {b} := by
  rintro b₁ rfl b₂ rfl -
  exact Z.coordChange_self _ _ (Z.mem_baseSet_at _)

/-- A bundle whose chosen charts at two points `b, b'` of `A` differ over `b` by a non-identity
element of `Diff(D^d, ∂)` is not standard on `A`. -/
theorem not_isStandardOn_of_coordChange_ne_one (Z : DiskBundle (𝓠 k) B d) {A : Set B} {b b' : B}
    (hb : b ∈ A) (hb' : b' ∈ A) (hbb' : b ∈ Z.baseSet (Z.indexAt b'))
    (h : Z.coordChange (Z.indexAt b) (Z.indexAt b') b ≠ 1) : ¬ Z.IsStandardOn A :=
  fun hZ ↦ h (hZ b hb b' hb' hbb')

/-- Standardness passes to subsets: standard on `A'` and `A ⊆ A'` give standard on `A`. -/
theorem isStandardOn_mono (Z : DiskBundle (𝓠 k) B d) {A A' : Set B} (hA : A ⊆ A')
    (h : Z.IsStandardOn A') : Z.IsStandardOn A :=
  fun b hb b' hb' hbb' ↦ h b (hA hb) b' (hA hb') hbb'

variable [NeZero k]
  (cube : B ≃ₘ^∞⟮𝓠 k, ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1⟯ (I^(Fin k)))

/-- Nothing is a `0`-fold iterate: the slabs must cover `N_kE`. -/
theorem not_isIterate_zero (Z Z' : DiskBundle (𝓠 k) B d) : ¬ IsIterate cube 0 Z Z' := by
  rintro ⟨Φ, h⟩
  obtain ⟨j, -, -⟩ := h.exists_eq ⟨cube.symm fun _ ↦ 0, (0 : 𝔼 d)⟩
  exact j.elim0

/-- Only bundles that are standard over the boundary of the cube have iterates, and these are standard
there, too. -/
theorem isStandardOn_of_isIterate {N : ℕ} {Z Z' : DiskBundle (𝓠 k) B d} (h : IsIterate cube N Z Z') :
    Z.IsStandardOn (cube ⁻¹' Cube.boundary (Fin k)) ∧
      Z'.IsStandardOn (cube ⁻¹' Cube.boundary (Fin k)) :=
  h.elim fun _ h ↦ ⟨h.isStandardOn, h.isStandardOn_iterate⟩

/-- A bundle standard on `∂I^k` is its own `1`-fold iterate (the one slab map is the identity). -/
theorem isIterate_one_self (Z : DiskBundle (𝓠 k) B d)
    (h : Z.IsStandardOn (cube ⁻¹' Cube.boundary (Fin k))) : IsIterate cube 1 Z Z := by
  have hd (j : Fin 1) : ComplementaryLemmas.IsDiskBundleMap Z Z
      (fun b ↦ cube.symm (cubeSlab 1 j (cube b))) id := by
    refine ⟨contMDiff_id, fun x ↦ ?_, fun _ ↦ ⟨1, fun _ ↦ rfl⟩⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [cubeSlab]
  exact ⟨fun _ ↦ id, h, h, hd, fun y ↦ ⟨0, y, rfl⟩, fun _ _ _ _ ↦ rfl,
    ComplementaryLemmas.eq_iff_of_wall hd fun j j' _ _ _ hj _ _ _ ↦ by omega⟩

/-- Iterating the `N`-fold iterate `M` times gives the `M N`-fold iterate. -/
theorem isIterate_mul {M N : ℕ} {Z Z' Z'' : DiskBundle (𝓠 k) B d} (h : IsIterate cube M Z' Z'')
    (h' : IsIterate cube N Z Z') : IsIterate cube (M * N) Z Z'' :=
  ComplementaryLemmas.isIterate_mul h h'

/-- The iterates of a trivial bundle are trivial: the copies are glued by the identity. -/
theorem isIteration_trivial {N : ℕ} (hN : 0 < N) : ComplementaryLemmas.IsIteration cube N
    (ComplementaryLemmas.DiskBundle.trivial (𝓠 k) B d) (ComplementaryLemmas.DiskBundle.trivial (𝓠 k) B d)
    fun j x ↦ ⟨cube.symm (cubeSlab N j (cube x.proj)), x.2⟩ :=
  ComplementaryLemmas.isIteration_trivial hN

/-- Over the interval the `N`-fold iterate of the bundle clutched by `g` is the one clutched by
`g ^ N`: iterating multiplies the class of the bundle in `π₁ BDiff(D^d, ∂) = π₀ Diff(D^d, ∂)`. -/
theorem isIterate_clutched {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant 1) B]
    (cube : B ≃ₘ^∞⟮𝓠 1, ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓡∂ 1⟯ (I^(Fin 1)))
    (g : diffDiskBoundary d) {N : ℕ} (hN : 0 < N) : IsIterate cube N
      (ComplementaryLemmas.DiskBundle.clutched _ (ComplementaryLemmas.position cube) g)
      (ComplementaryLemmas.DiskBundle.clutched _ (ComplementaryLemmas.position cube) (g ^ N)) :=
  ComplementaryLemmas.isIterate_clutched cube g hN

variable [IsManifold (𝓠 k) ∞ B] {cube}

/-- If the framing of an iterate of a bundle is put together from copies of `τ`, then `τ` is a framing
of the vertical tangent bundle, too. -/
theorem isVerticalFraming_of_isIteratedFraming {N : ℕ} {Z Z' : DiskBundle (𝓠 k) B d}
    {Φ : Fin N → Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    (h : ComplementaryLemmas.IsIteration cube N Z Z' Φ) {τ : Z.toFiberBundleCore.TotalSpace → 𝔼 d ≃L[ℝ] 𝔼 d}
    {τ' : Z'.toFiberBundleCore.TotalSpace → 𝔼 d ≃L[ℝ] 𝔼 d}
    (hτ : ComplementaryLemmas.IsIteratedFraming Φ τ τ') (hτ' : ComplementaryLemmas.IsVerticalFraming Z' τ') :
    ComplementaryLemmas.IsVerticalFraming Z τ :=
  h.isVerticalFraming hτ hτ'

omit [NeZero k] in
/-- Along every radius the metric of a disk bundle is the standard one before the boundary of the disk
is reached. -/
theorem eventually_inner_smul {Z : DiskBundle (𝓠 k) B d} (m : ComplementaryLemmas.DiskBundleMetric Z) (b : B)
    {u : 𝔼 d} (hu : ‖u‖ = 1) (ξ : 𝔼 d) :
    ∀ᶠ t : ℝ in 𝓝 1, m.inner ⟨b, t • u⟩ (0, ξ) (0, ξ) = ‖ξ‖ ^ 2 := by
  have h : Continuous fun t : ℝ ↦ (⟨b, t • u⟩ : Z.toFiberBundleCore.TotalSpace) :=
    (Z.toFiberBundleCore.continuous_totalSpaceMk b).comp (by fun_prop)
  have h1 := h.continuousAt (x := 1)
  rw [ContinuousAt, one_smul] at h1
  exact h1.eventually ((m.eventually_eq b u hu).mono fun w hw ↦ hw ξ)

omit [NeZero k] in
/-- The map `ι` of a framed trivialisation is an immersion: it is a diffeomorphism, not only a
homeomorphism. -/
theorem injective_mfderiv_iota {Z : DiskBundle (𝓠 k) B d}
    (T : ComplementaryLemmas.FramedTrivialization cube Z) (x : 𝔼 d × B) :
    Injective (mfderiv (𝓘(ℝ, 𝔼 d).prod (𝓠 k)) ((𝓠 k).prod 𝓘(ℝ, 𝔼 d)) T.iota x) := by
  obtain ⟨e, he⟩ := T.isDiffeomorph
  rw [← he]
  exact (e.mfderivToContinuousLinearEquiv (by simp) x).injective

omit [NeZero k] in
/-- The map `ι` of a framed trivialisation is determined by its values on `D^d × I^k`. -/
theorem iota_eq_of_norm_le_one {Z : DiskBundle (𝓠 k) B d}
    (T T' : ComplementaryLemmas.FramedTrivialization cube Z)
    (h : ∀ u b, ‖u‖ ≤ 1 → T.iota (u, b) = T'.iota (u, b)) : T.iota = T'.iota := by
  funext ⟨u, b⟩
  rcases le_total ‖u‖ 1 with hu | hu
  · exact h u b hu
  · rw [T.iota_rel u b (Or.inl hu), T'.iota_rel u b (Or.inl hu)]

variable (cube) in
omit [NeZero k] in
/-- The trivial bundle has a framed trivialisation, in which `ι` exchanges the factors. -/
theorem exists_framedTrivialization_trivial (d : ℕ) :
    ∃ T : ComplementaryLemmas.FramedTrivialization cube (ComplementaryLemmas.DiskBundle.trivial (𝓠 k) B d),
      ∀ u b, T.iota (u, b) = ⟨b, u⟩ :=
  ⟨ComplementaryLemmas.DiskBundle.framedTrivialization d cube, fun _ _ ↦ rfl⟩

omit [NeZero k] in
/-- The metric of `T^vW` varies continuously. -/
theorem continuous_gauge {Z : DiskBundle (𝓠 k) B d} {m : ComplementaryLemmas.DiskBundleMetric Z}
    (C : ComplementaryLemmas.FramedCobordism cube Z m) (ξ : 𝔼 d) : Continuous fun w ↦ ‖C.gauge w ξ‖ := by
  obtain ⟨G, hG, h⟩ := C.contMDiff_gauge
  have hc : Continuous fun w : closedBall (0 : 𝔼 d) 1 × B × Icc (0 : ℝ) 1 ↦ G (w.1, w.2) ξ :=
    (hG.continuous.comp (by fun_prop)).clm_apply continuous_const
  refine hc.norm.congr fun w ↦ ?_
  rw [← h w]
  rfl

/-- The bundle that a cobordism ends in is the iterate of `E` by the product of the three numbers. -/
theorem isIterate_iteratedCobordism {l m n : ℕ} {Z : DiskBundle (𝓠 k) B d}
    (W : ComplementaryLemmas.IteratedCobordism cube l m n Z) : IsIterate cube (n * (m * l)) Z W.iterate := by
  obtain ⟨Φ, τ, h, -⟩ := W.isIteration_inner
  obtain ⟨Ψ, h', -⟩ := W.isIteration
  exact ComplementaryLemmas.isIterate_mul ⟨Ψ, h'⟩ (ComplementaryLemmas.isIterate_mul ⟨Φ, h⟩ W.isIterate_block)

variable (cube) in
/-- The product `D^d × I^k × I` is a cobordism from `D^d × I^k` to every iterate of the trivial
bundle. -/
theorem nonempty_iteratedCobordism_trivial (d : ℕ) {l m n : ℕ} (hl : l ≠ 0) (hm : m ≠ 0)
    (hn : n ≠ 0) : Nonempty (ComplementaryLemmas.IteratedCobordism cube l m n
      (ComplementaryLemmas.DiskBundle.trivial (𝓠 k) B d)) :=
  ⟨ComplementaryLemmas.DiskBundle.iteratedCobordism d cube hl hm hn⟩

variable (cube) in
/-- If `N_k' ≠ 0`, then the trivial bundle has a trivialising cobordism, the product
`D⁴ × I^k × I`. -/
theorem nonempty_trivializingCobordism_trivial (h : cobordismOrder k ≠ 0) :
    Nonempty (TrivializingCobordism cube (ComplementaryLemmas.DiskBundle.trivial (𝓠 k) B 4)) :=
  ComplementaryLemmas.DiskBundle.nonempty_trivializingCobordism cube h

variable {Z : DiskBundle (𝓠 k) B 4} (W : TrivializingCobordism cube Z)

/-- The bundle `N_k'E` that `W` ends in is the `N_k'`-fold iterate of `E`. -/
theorem isIterate_cobordismOrder : IsIterate cube (cobordismOrder k) Z W.iterate := by
  have h := isIterate_iteratedCobordism W
  convert h using 1
  rw [cobordismOrder, iterationOrder]
  ring

include W in
/-- Every `W` forces `N_k' ≠ 0`: there is no `0`-fold iterate. -/
theorem cobordismOrder_ne_zero : cobordismOrder k ≠ 0 := by
  have h1 := W.isIterate_block
  obtain ⟨Φ, -, h2, -⟩ := W.isIteration_inner
  obtain ⟨Ψ, h3, -⟩ := W.isIteration
  have key : ∀ {N : ℕ} {Z₁ Z₂ : DiskBundle (𝓠 k) B 4}, IsIterate cube N Z₁ Z₂ → N ≠ 0 := by
    rintro N Z₁ Z₂ h rfl
    exact not_isIterate_zero cube _ _ h
  have h1' := key h1
  simp only [ne_eq, mul_eq_zero, not_or] at h1'
  simp only [cobordismOrder, iterationOrder, ne_eq, mul_eq_zero, not_or]
  exact ⟨key ⟨Ψ, h3⟩, ⟨h1'.1, key ⟨Φ, h2⟩⟩, h1'.2⟩

include W in
/-- Every `W`, degenerate or not, forces `m(π_{k+4} SO_4) ≠ 0` and `m(π_{k+3} SO_4) ≠ 0`
(Serre's finiteness, not in Mathlib): no choice of `B`, `Z` avoids it. -/
theorem exponent_ne_zero_of_trivializingCobordism :
    Monoid.exponent (π_ (k + 4) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) ≠ 0 ∧
      Monoid.exponent (π_ (k + 3) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) ≠ 0 := by
  have h := cobordismOrder_ne_zero W
  simp only [cobordismOrder, iterationOrder, ne_eq, mul_eq_zero, not_or] at h
  exact ⟨h.2.1.2, h.2.2⟩

/-- At the bottom end `t = 0` the fibre of `ST^vW` is the standard unit sphere. -/
theorem mem_bundle_bottom_iff (u : closedBall (0 : 𝔼 4) 1) (b : B) (e : 𝔼 4) :
    ((u, b, ⊥), ![0, e]) ∈ bundle W.gauge 2 ↔ ‖e‖ = 1 := by
  constructor
  · rintro ⟨-, -, h⟩
    have h' : ‖e‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two, W.cobordism.gauge_bottom] using h
    nlinarith [norm_nonneg e]
  · intro h
    have hne : e ≠ 0 := by rw [← norm_ne_zero_iff, h]; exact one_ne_zero
    refine ⟨Fin.cons_injective_iff.2 ⟨by simpa [eq_comm] using hne, injective_of_subsingleton _⟩,
      fun i hi ↦ ?_, by simp [Fin.sum_univ_two, W.cobordism.gauge_bottom, h]⟩
    obtain rfl : i = 0 := Fin.ext hi; rfl

/-- A point at which the metric of `T^vW` is not the standard one lies inside `D⁴`, at a positive
height. -/
theorem norm_lt_one_of_gauge_ne {w : closedBall (0 : 𝔼 4) 1 × B × Icc (0 : ℝ) 1} {ξ : 𝔼 4}
    (h : ‖W.gauge w ξ‖ ≠ ‖ξ‖) : ‖(w.1 : 𝔼 4)‖ < 1 ∧ ⊥ < w.2.2 := by
  refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.1.2) fun h' ↦ h
    (W.cobordism.gauge_side w h' ξ), bot_lt_iff_ne_bot.2 fun h' ↦ h ?_⟩
  obtain ⟨u, b, t⟩ := w
  obtain rfl : t = ⊥ := h'
  rw [TrivializingCobordism.gauge, W.cobordism.gauge_bottom]
  rfl

/-- Over the side `∂D^4 × I^k × I` of `W`, at every height `t`, the fibre of `ST^vW` is the
standard unit sphere. -/
theorem mem_bundle_side_iff (u : closedBall (0 : 𝔼 4) 1) (hu : ‖(u : 𝔼 4)‖ = 1) (b : B)
    (t : Icc (0 : ℝ) 1) (e : 𝔼 4) : ((u, b, t), ![0, e]) ∈ bundle W.gauge 2 ↔ ‖e‖ = 1 := by
  have hg := W.cobordism.gauge_side (u, b, t) hu
  constructor
  · rintro ⟨-, -, h⟩
    have h' : ‖e‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two, hg] using h
    nlinarith [norm_nonneg e]
  · intro h
    have hne : e ≠ 0 := by rw [← norm_ne_zero_iff, h]; exact one_ne_zero
    refine ⟨Fin.cons_injective_iff.2 ⟨by simpa [eq_comm] using hne, injective_of_subsingleton _⟩,
      fun i hi ↦ ?_, by simp [Fin.sum_univ_two, hg, h]⟩
    obtain rfl : i = 0 := Fin.ext hi; rfl

section Gauge

omit [IsManifold (𝓠 k) ∞ B]

variable (cube : B ≃ₜ I^(Fin k)) (g : closedBall (0 : 𝔼 4) 1 × B × Icc (0 : ℝ) 1 → 𝔼 4 ≃L[ℝ] 𝔼 4) {m : ℕ}
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY (bundle g 2)] {C : Type*}
  (hswap : ContMDiff IY IY ∞ (edgeMap g (Equiv.swap (0 : Fin 2) 1).toEmbedding))
  (bd : GeometricChain.{u} IY (bundle g 2) (m + 1) →+ GeometricChain.{u} IY (bundle g 2) m)
  (top : C → GeometricChain.{u} IY (bundle g 2) m)
  (v : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) m) (θ : Fin (3 * k) → C)

omit [ChartedSpace (EuclideanQuadrant k) B] [NeZero k] in
/-- `η⃗ = 0` is adapted when the two ends already agree, `top θ^{(i)} = v^{(i)}` (with `top θ⃗`
over the top end and `v⃗` invariant over the bottom end). -/
theorem isAdapted_zero (h : ∀ i, top (θ i) = v i)
    (htop : ∀ i, ∀ s ∈ (top (θ i)).support, ∀ p, (s.toFun p).1.1.2.2 = ⊤)
    (hv : ∀ i, ∀ s ∈ (v i).support, ∀ p, (s.toFun p).1.1.2.2 = ⊥)
    (hvi : ∀ i, (v i).IsInvariant _ hswap) : IsAdapted cube g hswap bd top v θ 0 := fun i ↦
  ⟨htop i, hv i, hvi i, by
    simp only [GeometricChain.IsInvariant, Pi.zero_apply, Finsupp.mapDomain_zero], 0,
    by simp only [Pi.zero_apply, map_zero, h i, sub_self, add_zero],
    by simp only [Finsupp.support_zero, Finset.notMem_empty, IsEmpty.forall_iff, implies_true]⟩

omit [ChartedSpace (EuclideanQuadrant k) B] [NeZero k] in
/-- A pair with a top-end defect is not adapted: if a generator of `top θ^{(i)}` meets a point off
the top end `t = 1`, no `η⃗` is adapted to `θ⃗`. -/
theorem not_isAdapted_of_top_defect
    (η : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) (m + 1)) (i : Fin (3 * k))
    {s : OrientedCornerMap.{u} IY (bundle g 2) m} (hs : s ∈ (top (θ i)).support) (p)
    (hp : (s.toFun p).1.1.2.2 ≠ ⊤) : ¬ IsAdapted cube g hswap bd top v θ η :=
  fun h ↦ hp ((h i).1 s hs p)

omit [ChartedSpace (EuclideanQuadrant k) B] [NeZero k] in
/-- If `η⃗ = 0` is adapted and the top ends vanish, each `v^{(i)}` lies over the sides of `W`: the
boundary of `η^{(i)}` off the two ends is constrained. -/
theorem support_of_isAdapted_zero (h : IsAdapted cube g hswap bd top v θ 0)
    (htop : ∀ i, top (θ i) = 0) (i : Fin (3 * k)) :
    ∀ s ∈ (v i).support, ∀ p, ‖((s.toFun p).1.1.1 : 𝔼 4)‖ = 1 ∨
      cube (s.toFun p).1.1.2.1 ∈ Cube.boundary (Fin k) := by
  obtain ⟨-, -, -, -, c, hc, hside⟩ := h i
  rw [Pi.zero_apply, map_zero, htop i, zero_sub] at hc
  obtain rfl : c = v i := (neg_add_eq_zero.1 hc.symm).symm
  exact hside

variable {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HX)
  [ChartedSpace HX (bundle g (2 * k))]
  (oX : bundle g (2 * k) → Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oY : bundle g 2 → Orientation ℝ EY (Fin (m + 3)))
  (η : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) m)

omit [ChartedSpace (EuclideanQuadrant k) B] in
/-- `J^adm(Γ) = 0` for the zero chains (multilinearity in `η⃗`, `3k ≥ 1` factors). -/
theorem correctionIntegral_zero (Γ : LabelledTrivalentGraph k) :
    correctionIntegral g IX oX oY
      (0 : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) m) Γ = 0 := by
  unfold correctionIntegral
  split_ifs
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, by have := NeZero.pos k; omega⟩) (by simp),
      zero_mul]
  · rfl

omit [ChartedSpace (EuclideanQuadrant k) B] [NeZero k] in
/-- `J^adm(Γ) = 0` when `Γ` has a self-loop. -/
theorem correctionIntegral_of_loop (Γ : LabelledTrivalentGraph k) (e : Fin (3 * k))
    (he : (Γ.1.ends e).out.1 = (Γ.1.ends e).out.2) : correctionIntegral g IX oX oY η Γ = 0 := by
  unfold correctionIntegral
  rw [dif_neg fun h ↦ h e he]

omit [ChartedSpace (EuclideanQuadrant k) B] in
/-- `α_k^adm(0) = 0`. -/
theorem correctionTerm_zero :
    correctionTerm g IX oX oY
      (0 : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) m) = 0 := by
  have : correctionIntegral g IX oX oY
      (0 : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) m) = 0 :=
    funext (correctionIntegral_zero g IX oX oY)
  simp only [correctionTerm, TrivalentDiagramSpace.normalizedGraphSum, this, Pi.zero_apply,
    zero_smul, finsum_zero, smul_zero]

omit [ChartedSpace (EuclideanQuadrant k) B] [NeZero k] in
/-- `N_k' α_k^adm = (2^{3k}(2k)!(3k)!)⁻¹ ∑_Γ J^adm(Γ)[Γ]` when `N_k' ≠ 0`: the factor `1/N_k'`
is there. -/
theorem correctionTerm_smul (hN : cobordismOrder k ≠ 0) :
    (cobordismOrder k : ℚ) • correctionTerm g IX oX oY η =
      TrivalentDiagramSpace.normalizedGraphSum k (correctionIntegral g IX oX oY η) := by
  rw [correctionTerm, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN), one_smul]

variable (F : Z.FultonMacPhersonBundleCore (2 * k)) (F₂ : Z.FultonMacPhersonBundleCore 2)
  {HE : Type*} [TopologicalSpace HE] (IE : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HE)
  [ChartedSpace HE F.TotalSpace] {EF HF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [ChartedSpace HF F₂.TotalSpace] {m' : ℕ}
  (oE : F.TotalSpace → Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oF : F₂.TotalSpace → Orientation ℝ EF (Fin (m' + 3)))
  (θ' : Fin (3 * k) → GeometricChain.{u} IF F₂.TotalSpace m')

/-- For `η⃗ = 0` the corrected invariant is `Z_k^adm(θ⃗)`. -/
theorem correctedZ_zero :
    correctedZ g IX oX oY (0 : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) m)
      F F₂ IE oE oF θ' = F.admissibleZ F₂ IE oE oF θ' := by
  rw [correctedZ, correctionTerm_zero, sub_zero]

omit [NeZero k] in
/-- When one propagator `θ^{(e)}` is zero, `Z_k^adm(θ⃗) = 0` and `Ẑ_k^adm(θ⃗, η⃗) = -α_k^adm(η⃗)`:
the correction is subtracted. -/
theorem correctedZ_of_eq_zero (e : Fin (3 * k)) (he : θ' e = 0) :
    correctedZ g IX oX oY η F F₂ IE oE oF θ' = -correctionTerm g IX oX oY η := by
  have h0 : F.admissibleIntegral F₂ IE oE oF θ' = 0 := by
    funext Γ
    by_cases hΓ : ∀ e, (Γ.1.ends e).out.1 ≠ (Γ.1.ends e).out.2
    · rw [DiskBundle.FultonMacPhersonBundleCore.admissibleIntegral, dif_pos hΓ]
      unfold GeometricChain.pullbackIntersection
      rw [Fintype.piFinset_eq_empty.2 ⟨e, by rw [he, Finsupp.support_zero]⟩, Finset.sum_empty]
      rfl
    · rw [DiskBundle.FultonMacPhersonBundleCore.admissibleIntegral, dif_neg hΓ]
      rfl
  rw [correctedZ, DiskBundle.FultonMacPhersonBundleCore.admissibleZ, h0]
  simp only [TrivalentDiagramSpace.normalizedGraphSum, Pi.zero_apply, zero_smul, finsum_zero,
    smul_zero, zero_sub]

end Gauge

section Cobordism

variable {m : ℕ} {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY (bundle W.gauge 2)]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HX)
  [ChartedSpace HX (bundle W.gauge (2 * k))]
  (oX : bundle W.gauge (2 * k) → Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oY : bundle W.gauge 2 → Orientation ℝ EY (Fin (m + 3)))
  (η : Fin (3 * k) → GeometricChain.{u} IY (bundle W.gauge 2) m)
  (F : Z.FultonMacPhersonBundleCore (2 * k)) (F₂ : Z.FultonMacPhersonBundleCore 2)
  {HE : Type*} [TopologicalSpace HE] (IE : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HE)
  [ChartedSpace HE F.TotalSpace] {EF HF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [ChartedSpace HF F₂.TotalSpace] {m' : ℕ}
  (oE : F.TotalSpace → Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oF : F₂.TotalSpace → Orientation ℝ EF (Fin (m' + 3)))
  (θ' : Fin (3 * k) → GeometricChain.{u} IF F₂.TotalSpace m')

/-- `Ẑ_k^adm + α_k^adm = Z_k^adm`: the correction is subtracted. -/
theorem correctedZ_add_correctionTerm :
    W.correctedZ IX oX oY η F F₂ IE oE oF θ' + W.correctionTerm IX oX oY η =
      F.admissibleZ F₂ IE oE oF θ' :=
  sub_add_cancel _ _

end Cobordism

end DiskBundle.CorrectionSanity
