/-
The stratification of a manifold by the largest functions of a family.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Slice
import Canon.Lemmas.OrientedStratified.SmoothStructure
import Canon.Lemmas.OrientedStratified.Topological

/-!
# Strata of the largest functions

Let finitely many smooth functions on an oriented manifold of dimension `n` be given such that at
each point the differentials of the largest ones are affinely independent. The points where `k + 1`
of the functions are largest form a smooth manifold of codimension `k`, which is oriented by the
order of the functions.

## Main definitions

* `OrientedStratified.IsTransverseAt`: the condition on the functions.
* `OrientedStratified.Stratification.ofLargest`: the stratification.

## Main result

* `OrientedStratified.isOrientedIsoAt_ofLargest`: isomorphisms that carry the differences of the
  largest functions to positive multiples respect the strata.
-/

open Set Filter Topology SignedModel
open scoped ContDiff Manifold

noncomputable section

universe u v

namespace OrientedStratified

open scoped Classical in
/-- The indices of the largest members of a family of real numbers. -/
def largest {V : Type v} [Fintype V] (b : V → ℝ) : Finset V := {v | ∀ w, b w ≤ b v}

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {V : Type v} [Fintype V]

theorem mem_largest {b : V → ℝ} {v : V} : v ∈ largest b ↔ ∀ w, b w ≤ b v := by simp [largest]

theorem largest_nonempty [Nonempty V] (b : V → ℝ) : (largest b).Nonempty := by
  obtain ⟨v, hv⟩ := Finite.exists_max b
  exact ⟨v, mem_largest.2 hv⟩

/-- Near `x` the functions `l` are smooth, and at `x` the differentials of the largest ones are
affinely independent. -/
def IsTransverseAt (a : MaximalAtlas (smoothGroupoid (fullSpace n)) M) (l : M → V → ℝ) (x : M) :
    Prop :=
  Nonempty V ∧ ∃ c ∈ a.charts, x ∈ c.source ∧ ∃ g : (Fin n → ℝ) → V → ℝ,
    (∀ᶠ z in 𝓝 ((c x).2 : Fin n → ℝ), ContDiffAt ℝ ∞ g z) ∧ (∀ᶠ y in 𝓝 x, l y = g (c y).2) ∧
      AffineIndependent ℝ fun v : largest (l x) => fderiv ℝ (fun z => g z v) (c x).2

/-- The steps of the filtration: at the points of step `j` more than `n - j` of the functions are
largest. -/
def largestSkeleton (n : ℕ) (l : M → V → ℝ) (j : ℕ) : Set M := {x | n < (largest (l x)).card + j}

theorem finrank_clm (n : ℕ) : Module.finrank ℝ ((Fin n → ℝ) →L[ℝ] ℝ) = n := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin n → ℝ) (F' := ℝ)).finrank_eq,
    Subspace.dual_finrank_eq]
  simp

theorem exists_det_ne_zero {j k : ℕ} {f : Fin k → (Fin (k + j) → ℝ) →L[ℝ] ℝ}
    (hf : LinearIndependent ℝ f) : ∃ L : (Fin (k + j) → ℝ) →L[ℝ] Fin (k + j) → ℝ, L.det ≠ 0 ∧
      ∀ w i, L w (Fin.castAdd j i) = f i w := by
  let b := Module.Basis.sumExtend hf
  have := Module.Finite.finite_basis b
  have : Finite (Module.Basis.sumExtendIndex hf) :=
    Finite.of_injective (Sum.inr : _ → Fin k ⊕ Module.Basis.sumExtendIndex hf) Sum.inr_injective
  have := Fintype.ofFinite (Module.Basis.sumExtendIndex hf)
  have hc : Fintype.card (Module.Basis.sumExtendIndex hf) = Fintype.card (Fin j) := by
    have h1 := Module.finrank_eq_card_basis b
    rw [finrank_clm, Fintype.card_sum] at h1
    simp at h1 ⊢
    omega
  let e := Fintype.equivOfCardEq hc
  let b' := b.reindex (((Equiv.refl _).sumCongr e).trans finSumFinEquiv)
  have hb : ∀ i, b' (Fin.castAdd j i) = f i := fun i => by
    simp only [b', b, Module.Basis.sumExtend, Module.Basis.coe_reindex, Function.comp_apply,
      Module.Basis.coe_extend]
    simp
    rfl
  refine ⟨ContinuousLinearMap.pi b', ?_, fun w i => by simp [hb]⟩
  change LinearMap.det _ ≠ 0
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  intro w hw
  have h1 : ∀ φ : (Fin (k + j) → ℝ) →L[ℝ] ℝ, φ w = 0 := fun φ => by
    rw [← b'.sum_repr φ, sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [smul_apply, show b' i w = 0 from congrFun hw i, smul_zero]
  exact funext fun i => h1 (ContinuousLinearMap.proj i)

end OrientedStratified

namespace MaximalAtlas

open OrientedStratified

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}

/-- New coordinates that are smooth functions of those of a chart. -/
theorem exists_chart_comp {c : OpenPartialHomeomorph M (SignedModel (fullSpace n))}
    (hc : c ∈ a.charts) {x : M} (hx : x ∈ c.source) {G : (Fin n → ℝ) → Fin n → ℝ}
    (hG : ∀ᶠ z in 𝓝 ((c x).2 : Fin n → ℝ), ContDiffAt ℝ ∞ G z) (hd : (fderiv ℝ G (c x).2).det ≠ 0) :
    ∃ c' ∈ a.charts, x ∈ c'.source ∧ c'.source ⊆ c.source ∧
      ∀ y ∈ c'.source, ((c' y).2 : Fin n → ℝ) = G (c y).2 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, 0 < sign τ * (fderiv ℝ G (c x).2).det := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨-1, by simpa [sign] using h⟩
    · exact ⟨1, by simpa [sign] using h⟩
  have hcont : ContinuousAt (fun v => sign τ * (fderiv ℝ G v).det) (c x).2 :=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hG.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt)
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1
    (hG.and (hcont.eventually (lt_mem_nhds hτ)))
  have hf : HasFDerivAt G (((fderiv ℝ G (c x).2).toContinuousLinearEquivOfDetNeZero hd :
      (Fin n → ℝ) ≃L[ℝ] Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (c x).2 :=
    (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let K := (hG.self_of_nhds.toOpenPartialHomeomorph G hf (by simp)).restr O
  have hK : K.source = _ := OpenPartialHomeomorph.restr_source' _ _ hOo
  have hmem : signedLift τ K ∈ smoothGroupoid (fullSpace n) :=
    signedLift_mem_smoothGroupoid fun v hv => by
      rw [hK] at hv
      exact hO v hv.2
  exact ⟨c ≫ₕ signedLift τ K, a.trans_mem hc hmem, ⟨hx, mem_signedLift_source.2 (hK ▸
    ⟨hG.self_of_nhds.mem_toOpenPartialHomeomorph_source hf (by simp), hxO⟩)⟩, fun _ hy => hy.1,
      fun _ _ => rfl⟩

end MaximalAtlas

namespace OrientedStratified

variable {n j : ℕ} {M : Type u} {V : Type v} [Fintype V]

theorem mem_stratumOf_largestSkeleton {l : M → V → ℝ} {x : M}
    (h : (largest (l x)).card ≤ n + 1) :
    x ∈ stratumOf (largestSkeleton n l) j ↔ (largest (l x)).card + j = n + 1 := by
  simp only [stratumOf, largestSkeleton, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    cases j with
    | zero => omega
    | succ j =>
      have := h2 j (Nat.lt_succ_self j)
      omega
  · intro h1
    exact ⟨by omega, fun i hi => by omega⟩

variable [TopologicalSpace M] [LinearOrder V]

/-- In the chart `c` all but the last `j` coordinates are, up to a factor of the sign `s`, the
differences `l v - l w`, where `v` runs in increasing order through those of `n - j + 1` indices
that are larger than the smallest one `w`, and only these indices belong to largest functions. -/
def IsAdapted (s : ℤˣ) (l : M → V → ℝ) (j : ℕ)
    (c : OpenPartialHomeomorph M (SignedModel (fullSpace n))) : Prop :=
  j ≤ n ∧ ∃ (e : ℕ → V) (μ : M → ℝ), StrictMonoOn e (Iic (n - j)) ∧ ∀ y ∈ c.source,
    ContinuousAt μ y ∧ 0 < μ y ∧ (∀ v ∈ largest (l y), ∃ i ≤ n - j, e i = v) ∧
      ∀ i : Fin n, i + j < n →
        ((c y).2 : Fin n → ℝ) i = sign s * (μ y * (l y (e (i + 1)) - l y (e 0)))

theorem eventually_largest_subset {l : M → V → ℝ} {x : M} (h : ContinuousAt l x) :
    ∀ᶠ y in 𝓝 x, largest (l y) ⊆ largest (l x) := by
  have h1 : ∀ v, ∀ᶠ y in 𝓝 x, v ∈ largest (l y) → v ∈ largest (l x) := fun v => by
    by_cases hv : v ∈ largest (l x)
    · exact .of_forall fun _ _ => hv
    · obtain ⟨w, hw⟩ : ∃ w, l x v < l x w := by simpa [mem_largest] using hv
      filter_upwards [((continuousAt_pi.1 h v).eventually_lt (continuousAt_pi.1 h w) hw)] with y hy
        hy'
      exact absurd hy (mem_largest.1 hy' w).not_gt
  exact (eventually_all.2 h1).mono fun y hy v => hy v

omit [LinearOrder V] in
theorem IsTransverseAt.continuousAt {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}
    {l : M → V → ℝ} {x : M} (h : IsTransverseAt a l x) : ContinuousAt l x := by
  obtain ⟨-, c, -, hx, g, hg, hlg, -⟩ := h
  refine ContinuousAt.congr ?_ (hlg.mono fun _ h => h.symm)
  exact ContinuousAt.comp (f := fun y => ((c y).2 : Fin n → ℝ))
    hg.self_of_nhds.continuousAt (by have := c.continuousAt hx; fun_prop)

theorem IsTransverseAt.exists_isAdapted {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}
    {l : M → V → ℝ} {x : M} (h : IsTransverseAt a l x) (s : ℤˣ) :
    ∃ k, (largest (l x)).card = k + 1 ∧ ∃ j, n = k + j ∧
      ∃ c ∈ a.charts, x ∈ c.source ∧ IsAdapted s l j c := by
  have hl := h.continuousAt
  obtain ⟨hV, c, hc, hx, g, hg, hlg, hi⟩ := h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Finset.card_pos.2 (largest_nonempty (l x)))
  let e₀ := (largest (l x)).orderEmbOfFin hk
  have he₀ : ∀ i, e₀ i ∈ largest (l x) := Finset.orderEmbOfFin_mem _ hk
  have hf : LinearIndependent ℝ fun i : Fin k =>
      fderiv ℝ (fun z => g z (e₀ i.succ)) (c x).2 - fderiv ℝ (fun z => g z (e₀ 0)) (c x).2 := by
    refine ((affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨e₀ 0, he₀ 0⟩).1 hi).comp
      (fun i : Fin k => ⟨⟨e₀ i.succ, he₀ _⟩, fun h => i.succ_ne_zero
        (e₀.injective (congrArg Subtype.val h))⟩) fun i i' h => ?_
    exact Fin.succ_injective _ (e₀.injective (congrArg (fun z => (z.1 : V)) h))
  refine ⟨k, hk, ?_⟩
  have hkn : k ≤ n := by
    simpa [finrank_clm] using hf.fintype_card_le_finrank
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
  refine ⟨j, rfl, ?_⟩
  obtain ⟨L, hL, hLf⟩ := exists_det_ne_zero (hf.units_smul fun _ => Units.map (Int.castRingHom ℝ) s)
  let e : ℕ → V := fun i => if h : i < k + 1 then e₀ ⟨i, h⟩ else e₀ 0
  have he : ∀ i : Fin (k + 1), e i = e₀ i := fun i => dif_pos i.is_lt
  let G : (Fin (k + j) → ℝ) → Fin (k + j) → ℝ := fun z i =>
    if i + j < k + j then sign s * (g z (e (i + 1)) - g z (e 0)) else L z i
  have hG : ∀ᶠ z in 𝓝 ((c x).2 : Fin (k + j) → ℝ), ContDiffAt ℝ ∞ G z := by
    filter_upwards [hg] with z hz
    refine contDiffAt_pi.2 fun i => ?_
    by_cases hij : i + j < k + j
    · simpa only [G, if_pos hij] using
        contDiffAt_const.mul ((contDiffAt_pi.1 hz _).sub (contDiffAt_pi.1 hz _))
    · simpa only [G, if_neg hij] using contDiffAt_pi.1 L.contDiff.contDiffAt i
  have hGL : HasFDerivAt G L (c x).2 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    have hd : ∀ v, HasFDerivAt (fun z => g z v) (fderiv ℝ (fun z => g z v) (c x).2) (c x).2 :=
      fun v => ((contDiffAt_pi.1 hg.self_of_nhds v).differentiableAt (by simp)).hasFDerivAt
    by_cases hij : i + j < k + j
    · obtain ⟨i, rfl⟩ : ∃ i', i = Fin.castAdd j i' :=
        ⟨⟨i, by omega⟩, rfl⟩
      have h1 := he i.succ
      have h0 := he 0
      simp only [Fin.val_succ, Fin.val_zero] at h1 h0
      simp only [G, if_pos hij, Fin.val_castAdd, h1, h0]
      exact (((hd (e₀ i.succ)).sub (hd (e₀ 0))).const_mul (sign s)).congr_fderiv
        (ContinuousLinearMap.ext fun w => (hLf w i).symm)
    · simp only [G, if_neg hij]
      exact ((ContinuousLinearMap.proj i).comp L).hasFDerivAt
  obtain ⟨c', hc', hxc', hsub, hcG⟩ :=
    MaximalAtlas.exists_chart_comp hc hx hG (by rwa [hGL.fderiv])
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hlg.and (eventually_largest_subset hl))
  refine ⟨c'.restr U, a.restr_mem hc' hUo, ?_, by omega, e, fun _ => 1, ?_, ?_⟩
  · rw [c'.restr_source' U hUo]
    exact ⟨hxc', hxU⟩
  · intro i hi i' hi' hii
    simp only [Nat.add_sub_cancel, mem_Iic] at hi hi'
    rw [he ⟨i, Nat.lt_succ_of_le hi⟩, he ⟨i', Nat.lt_succ_of_le hi'⟩]
    exact e₀.strictMono hii
  · rw [c'.restr_source' U hUo]
    rintro y ⟨hy, hyU⟩
    refine ⟨continuousAt_const, one_pos, fun v hv => ?_, fun i hi => ?_⟩
    · obtain ⟨i, rfl⟩ : v ∈ range e₀ := by
        rw [Finset.range_orderEmbOfFin]
        exact (hU y hyU).2 hv
      exact ⟨i, by omega, he i⟩
    · change ((c' y).2 : Fin (k + j) → ℝ) i = _
      rw [hcG y hy, one_mul, (hU y hyU).1]
      exact if_pos hi

theorem IsTransverseAt.card_largest_le {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}
    {l : M → V → ℝ} {x : M} (h : IsTransverseAt a l x) : (largest (l x)).card ≤ n + 1 := by
  obtain ⟨k, hk, j, hj, -⟩ := h.exists_isAdapted 1
  omega

variable {s : ℤˣ} {l : M → V → ℝ} {c c' : OpenPartialHomeomorph M (SignedModel (fullSpace n))}

omit [TopologicalSpace M] in
/-- The indices of an adapted chart are, at the points of the stratum, those of the largest
functions. -/
theorem mem_stratumOf_iff_of_isAdapted (hl : ∀ x, (largest (l x)).card ≤ n + 1) {e : ℕ → V}
    (hj : j ≤ n) (he : StrictMonoOn e (Iic (n - j))) {y : M}
    (hsub : ∀ v ∈ largest (l y), ∃ i ≤ n - j, e i = v) :
    y ∈ stratumOf (largestSkeleton n l) j ↔ ∀ i ≤ n - j, e i ∈ largest (l y) := by
  have hE : ((Finset.Iic (n - j)).image e).card = n - j + 1 := by
    rw [Finset.card_image_of_injOn (by simpa using he.injOn), Nat.card_Iic]
  have hs : largest (l y) ⊆ (Finset.Iic (n - j)).image e := fun v hv => by
    simpa using hsub v hv
  rw [mem_stratumOf_largestSkeleton (hl y)]
  constructor
  · intro h i hi
    rw [Finset.eq_of_subset_of_card_le hs (by omega)]
    exact Finset.mem_image_of_mem _ (by simpa using hi)
  · intro h
    have := Finset.card_le_card (show (Finset.Iic (n - j)).image e ⊆ largest (l y) from
      Finset.image_subset_iff.2 fun i hi => h i (by simpa using hi))
    have := Finset.card_le_card hs
    omega

theorem IsAdapted.isSliceChart (h : IsAdapted s l j c) (hl : ∀ x, (largest (l x)).card ≤ n + 1) :
    MaximalAtlas.IsSliceChart j (stratumOf (largestSkeleton n l) j) c := by
  obtain ⟨hj, e, μ, he, h⟩ := h
  intro y hy
  obtain ⟨-, hμ, hsub, hcoord⟩ := h y hy
  rw [mem_stratumOf_iff_of_isAdapted hl hj he hsub]
  constructor
  · intro hi i hij
    rw [hcoord i hij, (mem_largest.1 (hi (i + 1) (by omega)) _).antisymm
      (mem_largest.1 (hi 0 (by omega)) _), sub_self, mul_zero, mul_zero]
  · intro h0
    have h1 : ∀ i ≤ n - j, l y (e i) = l y (e 0) := fun i hi => by
      cases i with
      | zero => rfl
      | succ i =>
        have h2 := hcoord ⟨i, by omega⟩ (by simp; omega)
        rw [h0 _ (by simp; omega)] at h2
        simpa [left_ne_zero_of_mul_eq_one (sign_mul_self s), hμ.ne', sub_eq_zero, eq_comm] using h2
    have : Nonempty V := ⟨e 0⟩
    obtain ⟨v, hv⟩ := largest_nonempty (l y)
    obtain ⟨i₀, hi₀, rfl⟩ := hsub v hv
    exact fun i hi => mem_largest.2 fun w => (mem_largest.1 hv w).trans_eq
      ((h1 i₀ hi₀).trans (h1 i hi).symm)

omit [Fintype V] in
/-- A finite set has only one increasing enumeration. -/
theorem eq_of_strictMonoOn {s : Finset V} {k : ℕ} (hs : s.card = k + 1) {e e' : ℕ → V}
    (he : StrictMonoOn e (Iic k)) (he' : StrictMonoOn e' (Iic k)) (h : ∀ i ≤ k, e i ∈ s)
    (h' : ∀ i ≤ k, e' i ∈ s) {i : ℕ} (hi : i ≤ k) : e i = e' i := by
  have hu : ∀ {e : ℕ → V}, StrictMonoOn e (Iic k) → (∀ i ≤ k, e i ∈ s) →
      (fun i : Fin (k + 1) => e i) = s.orderEmbOfFin hs := fun he h =>
    Finset.orderEmbOfFin_unique hs (fun i => h i (by omega)) fun i i' hi =>
      he (show (i : ℕ) ≤ _ by omega) (show (i' : ℕ) ≤ _ by omega) hi
  exact congrFun ((hu he h).trans (hu he' h').symm) ⟨i, by omega⟩

theorem IsAdapted.isNormalAt (h : IsAdapted s l j c) (h' : IsAdapted s l j c')
    (hl : ∀ x, (largest (l x)).card ≤ n + 1) {x : M} (hxT : x ∈ stratumOf (largestSkeleton n l) j)
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) : MaximalAtlas.IsNormalAt j c c' x := by
  obtain ⟨hj, e, μ, he, h⟩ := h
  obtain ⟨-, e', μ', he', h'⟩ := h'
  have h1 := (mem_stratumOf_iff_of_isAdapted hl hj he (h x hx).2.2.1).1 hxT
  have h1' := (mem_stratumOf_iff_of_isAdapted hl hj he' (h' x hx').2.2.1).1 hxT
  have hcard : (largest (l x)).card = n - j + 1 := by
    have := (mem_stratumOf_largestSkeleton (hl x)).1 hxT
    omega
  have hee : ∀ i ≤ n - j, e i = e' i := fun i => eq_of_strictMonoOn hcard he he' h1 h1'
  refine ⟨fun y => μ' y * (μ y)⁻¹, (h' x hx').1.mul ((h x hx).1.inv₀ (h x hx).2.1.ne'),
    mul_pos (h' x hx').2.1 (inv_pos.2 (h x hx).2.1), ?_⟩
  filter_upwards [c.open_source.mem_nhds hx, c'.open_source.mem_nhds hx'] with y hy hy' i hi
  rw [(h' y hy').2.2.2 i hi, (h y hy).2.2.2 i hi, hee _ (by omega), hee 0 (by omega), mul_assoc,
    mul_left_comm (μ y)⁻¹, inv_mul_cancel_left₀ (h y hy).2.1.ne', mul_left_comm]

variable {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}

/-- The sets where a given number of the functions are largest are slices. -/
theorem isSlice (s : ℤˣ) (h : ∀ x, IsTransverseAt a l x) (j : ℕ) :
    a.IsSlice j (stratumOf (largestSkeleton n l) j) {c | c ∈ a.charts ∧ IsAdapted s l j c} := by
  have hl x := (h x).card_largest_le
  refine ⟨fun c hc => hc.1, fun ⟨x, hx⟩ => ?_, fun c hc => hc.2.isSliceChart hl, fun x hx => ?_,
    fun c hc c' hc' x hxT hx hx' => hc.2.isNormalAt hc'.2 hl hxT hx hx'⟩
  · have := (h x).1
    have := Finset.card_pos.2 (largest_nonempty (l x))
    have := (mem_stratumOf_largestSkeleton (hl x)).1 hx
    omega
  · obtain ⟨k, hk, i, hi, c, hc, hxc, hca⟩ := (h x).exists_isAdapted s
    have := (mem_stratumOf_largestSkeleton (hl x)).1 hx
    obtain rfl : i = j := by omega
    exact ⟨c, ⟨hc, hca⟩, hxc⟩

/-- The stratification of an oriented smooth manifold by the number of the largest ones among the
functions `l`: the points where `k + 1` functions are largest form the strata of codimension `k`. At
such a point let `l₀, …, l_k` be the largest functions, in their order, and `v₁, …, v_k` vectors
such that `v_i` increases `l_i - l₀` and keeps `l_j - l₀` for `j ≠ i`. For `s = 1` a frame of the
stratum is positive if it makes a positive frame of the manifold when it follows `v₁, …, v_k`, and
for `s = -1` when it follows `-v₁, …, -v_k`. So for `s = (-1) ^ (n + 1)` it is positive if it makes
a positive frame of the manifold when it stands before `v₁, …, v_k`. -/
def Stratification.ofLargest [T2Space M] [SecondCountableTopology M] (s : ℤˣ)
    (a : MaximalAtlas (smoothGroupoid (fullSpace n)) M) (l : M → V → ℝ)
    (h : ∀ x, IsTransverseAt a l x) : Stratification fullSpace n M where
  skeleton := largestSkeleton n l
  monotone _ _ hij _ hx := lt_of_lt_of_le hx (Nat.add_le_add_left hij _)
  skeleton_top := eq_univ_of_forall fun x => by
    have := (h x).1
    have := Finset.card_pos.2 (largest_nonempty (l x))
    change n < _ + n
    omega
  orientation := a.topological
  strataAtlas j := MaximalAtlas.slice (isSlice s h j)
  isModel := Or.inl rfl

variable {N : Type u} [TopologicalSpace N] {W : Type*} [Fintype W] [LinearOrder W]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
  {b : MaximalAtlas (smoothGroupoid (fullSpace n)) N} {l' : N → W → ℝ} {f : M → N} {x : M}

/-- An isomorphism of oriented smooth manifolds that carries the largest functions, in their order,
to the largest functions and their differences to positive multiples respects the strata. -/
theorem isOrientedIsoAt_ofLargest (h : ∀ x, IsTransverseAt a l x) (h' : ∀ x, IsTransverseAt b l' x)
    (hf : a.IsIsoAt b f x) {e : V → W} (he : StrictMonoOn e (largest (l x)))
    (h0 : largest (l' (f x)) = (largest (l x)).image e) {μ : M → ℝ}
    (hμ : ∀ᶠ y in 𝓝 x, ContinuousAt μ y ∧ 0 < μ y ∧ ∀ v ∈ largest (l x), ∀ w ∈ largest (l x),
      l' (f y) (e v) - l' (f y) (e w) = μ y * (l y v - l y w)) :
    (Stratification.ofLargest s a l h).IsOrientedIsoAt (.ofLargest s b l' h') f x := by
  have hA : ∀ᶠ y in 𝓝 x, largest (l' (f y)) = (largest (l y)).image e := by
    filter_upwards [hμ, eventually_largest_subset (h x).continuousAt,
      hf.continuousAt.eventually (eventually_largest_subset (h' (f x)).continuousAt)]
      with y hy hy1 hy2
    have := (h y).1
    have := (h' (f y)).1
    rw [h0] at hy2
    obtain ⟨v₀, hv₀⟩ := largest_nonempty (l y)
    obtain ⟨w₀, hw₀⟩ := largest_nonempty (l' (f y))
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.1 (hy2 hw₀)
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hy2 hw)
      refine ⟨v, mem_largest.2 fun u => (mem_largest.1 hv₀ u).trans ?_, rfl⟩
      have h1 := hy.2.2 v hv v₀ (hy1 hv₀)
      have h2 := mem_largest.1 hw (e v₀)
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (h1 ▸ sub_nonneg.2 h2) hy.2.1)
    · rintro ⟨v, hv, rfl⟩
      refine mem_largest.2 fun u => (mem_largest.1 hw₀ u).trans (sub_nonneg.1 ?_)
      exact (hy.2.2 v (hy1 hv) u₀ hu₀).symm ▸
        mul_nonneg hy.2.1.le (sub_nonneg.2 (mem_largest.1 hv u₀))
  have hF : ∀ᶠ y in 𝓝 x, ∀ j, f y ∈ largestSkeleton n l' j ↔ y ∈ largestSkeleton n l j := by
    filter_upwards [hA, eventually_largest_subset (h x).continuousAt] with y hy hy' j
    simp only [largestSkeleton, mem_ofPred_eq, hy,
      Finset.card_image_of_injOn (he.injOn.mono (Finset.coe_subset.2 hy'))]
  have hT : ∀ᶠ y in 𝓝 x, ∀ j, f y ∈ stratumOf (largestSkeleton n l') j ↔
      y ∈ stratumOf (largestSkeleton n l) j := by
    filter_upwards [hF] with y hy j
    simp only [stratumOf, mem_ofPred_eq, hy]
  refine ⟨hf.topological, hF, fun j hx => ?_⟩
  classical
  have hfx := (hT.self_of_nhds j).2 hx
  let φ : stratumOf (largestSkeleton n l) j → stratumOf (largestSkeleton n l') j :=
    fun y => if hy : f y ∈ stratumOf (largestSkeleton n l') j then ⟨f y, hy⟩ else ⟨f x, hfx⟩
  have hφ : ∀ᶠ y in 𝓝 (⟨x, hx⟩ : stratumOf (largestSkeleton n l) j), (φ y : N) = f y := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hT] with y hy
    simp only [φ, dif_pos ((hy j).2 y.2)]
  refine ⟨φ, hφ, hf.slice (isSlice s h j) (isSlice s h' j) (hT.mono fun y hy => hy j) ?_ hφ⟩
  rintro c' ⟨hc', hj, e', μ', he', h1'⟩ hxc'
  have hlN y := (h' y).card_largest_le
  have hlM y := (h y).card_largest_le
  filter_upwards [hμ.eventually_nhds, hA, hf.eventually, hT,
    eventually_largest_subset (h x).continuousAt,
    hf.continuousAt.eventually (c'.open_source.mem_nhds hxc')] with y hμy hAy hfy hTy hly hyc' hyT
  rintro c ⟨hc, -, e₁, μ₁, he₁, h1⟩ hyc
  have hm := (mem_stratumOf_iff_of_isAdapted hlM hj he₁ (h1 y hyc).2.2.1).1 hyT
  have hm' := (mem_stratumOf_iff_of_isAdapted hlN hj he' (h1' _ hyc').2.2.1).1 ((hTy j).2 hyT)
  have hcard : (largest (l' (f y))).card = n - j + 1 := by
    have := (mem_stratumOf_largestSkeleton (hlN _)).1 ((hTy j).2 hyT)
    omega
  have hee : ∀ i ≤ n - j, e' i = e (e₁ i) := fun i => eq_of_strictMonoOn hcard he'
    (e' := fun i => e (e₁ i)) (fun i hi i' hi' hii => he (hly (hm i hi)) (hly (hm i' hi'))
      (he₁ hi hi' hii)) hm' fun i hi => hAy ▸ Finset.mem_image_of_mem _ (hm i hi)
  refine ⟨fun z => μ₁ z * (μ' (f z) * μ z)⁻¹, (h1 y hyc).1.mul
    ((((h1' _ hyc').1.comp hfy.continuousAt).mul hμy.self_of_nhds.1).inv₀
      (mul_pos (h1' _ hyc').2.1 hμy.self_of_nhds.2.1).ne'),
    mul_pos (h1 y hyc).2.1 (inv_pos.2 (mul_pos (h1' _ hyc').2.1 hμy.self_of_nhds.2.1)), ?_⟩
  filter_upwards [c.open_source.mem_nhds hyc, hμy,
    hfy.continuousAt.eventually (c'.open_source.mem_nhds hyc')] with z hz hμz hz' i hi
  have := (h1' _ hz').2.1.ne'
  have := hμz.2.1.ne'
  rw [(h1 z hz).2.2.2 i hi, Function.comp_apply, (h1' _ hz').2.2.2 i hi, hee _ (by omega),
    hee 0 (by omega), hμz.2.2 _ (hly (hm _ (by omega))) _ (hly (hm _ (by omega)))]
  field_simp

end OrientedStratified

end
