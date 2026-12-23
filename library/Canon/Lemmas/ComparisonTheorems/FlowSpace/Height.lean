/-
A height along the geodesic lines of a group.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.UrysohnsLemma

/-!
# A height along the geodesic lines of a group

Let a group act on the space of the pairs of ends of its geodesic lines, so that lines with the same
ends are at bounded distance.  There is then a continuous invariant function that tells, up to a
bounded factor and a bounded error, how far one element lies behind another on the lines with given
ends.  It counts the elements near the lines that come after the one and before the other, with
continuous weights.

## Main definitions

* `ComparisonTheorems.FlowSpace.Line ℓ`: the geodesic lines of a group with the length `ℓ`.
* `ComparisonTheorems.FlowSpace.IsEndMap e`: the map `e` sends the lines to their pairs of ends.

## Main results

* `ComparisonTheorems.FlowSpace.IsEndMap.exists_height`
-/

open Filter Topology Set

namespace ComparisonTheorems.FlowSpace

variable {G : Type*} [Group G] {ℓ : G → ℕ}

/-- A length function on a group, with finite balls. -/
structure IsProperLength (ℓ : G → ℕ) : Prop where
  map_one : ℓ 1 = 0
  map_inv (g : G) : ℓ g⁻¹ = ℓ g
  map_mul_le (g h : G) : ℓ (g * h) ≤ ℓ g + ℓ h
  finite_le (n : ℕ) : {g | ℓ g ≤ n}.Finite

namespace IsProperLength

variable (hℓ : IsProperLength ℓ)
include hℓ

/-- The distance of two elements is symmetric. -/
theorem comm (x y : G) : ℓ (x⁻¹ * y) = ℓ (y⁻¹ * x) := by
  rw [← hℓ.map_inv (x⁻¹ * y), mul_inv_rev, inv_inv]

/-- The triangle inequality for the distance of two elements. -/
theorem triangle (x y z : G) : ℓ (x⁻¹ * z) ≤ ℓ (x⁻¹ * y) + ℓ (y⁻¹ * z) := by
  simpa [mul_assoc] using hℓ.map_mul_le (x⁻¹ * y) (y⁻¹ * z)

/-- The length of an element is at most that of another one and their distance. -/
theorem le_add (x y : G) : ℓ y ≤ ℓ x + ℓ (x⁻¹ * y) := by
  simpa using hℓ.map_mul_le x (x⁻¹ * y)

end IsProperLength

/-- A geodesic line of a group with a length. -/
structure Line (ℓ : G → ℕ) where
  /-- The points of the line. -/
  toFun : ℤ → G
  dist_eq' (i j : ℤ) : ℓ ((toFun i)⁻¹ * toFun j) = (j - i).natAbs

namespace Line

instance : CoeFun (Line ℓ) fun _ => ℤ → G := ⟨toFun⟩

instance [TopologicalSpace G] : TopologicalSpace (Line ℓ) := .induced toFun inferInstance

/-- The distance of two points of a line is the difference of their parameters. -/
theorem dist_eq (γ : Line ℓ) (i j : ℤ) : ℓ ((γ i)⁻¹ * γ j) = (j - i).natAbs := γ.2 i j

/-- The line with its parameter moved. -/
def shift (γ : Line ℓ) (n : ℤ) : Line ℓ :=
  ⟨fun i => γ (i + n), fun i j => by rw [γ.dist_eq]; congr 1; ring⟩

/-- The points of the line with its parameter moved. -/
@[simp] theorem shift_apply (γ : Line ℓ) (n i : ℤ) : γ.shift n i = γ (i + n) := rfl

instance : SMul G (Line ℓ) :=
  ⟨fun g γ => ⟨fun i => g * γ i, fun i j => by rw [← γ.dist_eq i j]; congr 1; group⟩⟩

/-- The points of the translate of a line. -/
@[simp] theorem smul_apply (g : G) (γ : Line ℓ) (i : ℤ) : (g • γ) i = g * γ i := rfl

/-- The point of a line at a given parameter is a continuous function of the line. -/
theorem continuous_eval [TopologicalSpace G] (i : ℤ) : Continuous fun γ : Line ℓ => γ i :=
  (continuous_apply i).comp continuous_induced_dom

/-- A condition on the point at one parameter defines a closed set of lines. -/
theorem isClosed_setOf [TopologicalSpace G] [DiscreteTopology G] (i : ℤ) (p : G → Prop) :
    IsClosed {γ : Line ℓ | p (γ i)} :=
  (isClosed_discrete {g | p g}).preimage (continuous_eval i)

/-- Different parameters belong to different points of a line. -/
theorem injective (hℓ : IsProperLength ℓ) (γ : Line ℓ) : Function.Injective γ := fun i j h => by
  have := γ.dist_eq i j
  rw [h, inv_mul_cancel, hℓ.map_one] at this
  omega

/-- The lines that start in a given ball form a compact set. -/
theorem isCompact_le [TopologicalSpace G] [DiscreteTopology G] (hℓ : IsProperLength ℓ) (n : ℕ) :
    IsCompact {γ : Line ℓ | ℓ (γ 0) ≤ n} := by
  have hind : IsInducing (toFun : Line ℓ → ℤ → G) := ⟨rfl⟩
  rw [hind.isCompact_iff]
  have hpi : IsCompact (Set.univ.pi fun i : ℤ => {g : G | ℓ g ≤ n + i.natAbs}) :=
    isCompact_univ_pi fun i => (hℓ.finite_le _).isCompact
  refine hpi.of_isClosed_subset ?_ ?_
  · have : (toFun '' {γ : Line ℓ | ℓ (γ 0) ≤ n} : Set (ℤ → G)) =
        {γ : ℤ → G | ℓ (γ 0) ≤ n} ∩ ⋂ i, ⋂ j, {γ | ℓ ((γ i)⁻¹ * γ j) = (j - i).natAbs} := by
      ext γ
      simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨δ, h, e⟩ => e ▸ ⟨h, δ.2⟩, fun ⟨h, h'⟩ => ⟨⟨γ, h'⟩, h, rfl⟩⟩
    rw [this]
    have hc (i : ℤ) : Continuous fun γ : ℤ → G => γ i := continuous_apply i
    refine ((isClosed_discrete {g : G | ℓ g ≤ n}).preimage (hc 0)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    exact (isClosed_discrete {q : G × G | ℓ (q.1⁻¹ * q.2) = (j - i).natAbs}).preimage
      ((hc i).prodMk (hc j))
  · rintro _ ⟨γ, hγ, rfl⟩ i -
    have h1 := hℓ.le_add (γ 0) (γ i)
    rw [γ.dist_eq, sub_zero] at h1
    exact h1.trans (Nat.add_le_add_right hγ _)

end Line

section Ends

variable {P : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace G]

/-- `e` sends each line to a point that determines it up to a bounded distance. -/
structure IsEndMap (e : Line ℓ → P) : Prop where
  surjective : Function.Surjective e
  continuous : Continuous e
  map_smul (g : G) (γ : Line ℓ) : e (g • γ) = g • e γ
  map_shift (γ : Line ℓ) (n : ℤ) : e (γ.shift n) = e γ
  exists_close : ∃ C, ∀ γ δ : Line ℓ, e γ = e δ → ∃ k : ℤ, ∀ i, ℓ ((δ i)⁻¹ * γ (i + k)) ≤ C
  exists_near (p : P) : ∃ n, ∀ᶠ q in 𝓝 p, ∃ γ : Line ℓ, e γ = q ∧ ℓ (γ 0) ≤ n

/-- The ends of the lines that start in a given ball. -/
def core (e : Line ℓ → P) (n : ℕ) : Set P := e '' {γ | ℓ (γ 0) ≤ n}

omit [MulAction G P] [TopologicalSpace P] [TopologicalSpace G] in
/-- A larger ball gives more ends. -/
theorem core_mono (e : Line ℓ → P) : Monotone (core e) :=
  fun _ _ h => image_mono fun _ hγ => le_trans hγ h

namespace IsEndMap

variable {e : Line ℓ → P} (he : IsEndMap e)
include he

/-- The ends of the lines that start in a ball form a compact set. -/
theorem isCompact_core [DiscreteTopology G] (hℓ : IsProperLength ℓ) (n : ℕ) :
    IsCompact (core e n) :=
  (Line.isCompact_le hℓ n).image he.continuous

/-- Near each pair of ends the lines can be started in one ball. -/
theorem exists_core_mem_nhds (p : P) : ∃ n, core e n ∈ 𝓝 p :=
  (he.exists_near p).imp fun _ h => h.mono fun _ ⟨γ, h1, h2⟩ => ⟨γ, h2, h1⟩

/-- The space of the pairs of ends is locally compact. -/
theorem locallyCompactSpace [DiscreteTopology G] [T2Space P] (hℓ : IsProperLength ℓ) :
    LocallyCompactSpace P :=
  have : WeaklyLocallyCompactSpace P :=
    ⟨fun p => (he.exists_core_mem_nhds p).elim fun n h => ⟨_, he.isCompact_core hℓ n, h⟩⟩
  inferInstance

/-- The space of the pairs of ends is normal. -/
theorem normalSpace [DiscreteTopology G] [T2Space P] (hℓ : IsProperLength ℓ) : NormalSpace P :=
  have := he.locallyCompactSpace hℓ
  have : SigmaCompactSpace P := ⟨⟨core e, he.isCompact_core hℓ, eq_univ_of_forall fun p =>
    (he.surjective p).elim fun γ h => mem_iUnion.2 ⟨ℓ (γ 0), γ, le_refl (ℓ (γ 0)), h⟩⟩⟩
  inferInstance

/-- A compact set lies in the interior of some core. -/
theorem exists_subset_interior {K : Set P} (hK : IsCompact K) :
    ∃ n, K ⊆ interior (core e n) :=
  hK.elim_directed_cover (fun n => interior (core e n)) (fun _ => isOpen_interior)
    (fun p _ => (he.exists_core_mem_nhds p).elim fun n h =>
      mem_iUnion.2 ⟨n, mem_interior_iff_mem_nhds.2 h⟩)
    (directed_of_isDirected_le fun _ _ h => interior_mono (core_mono e h))

/-- A bump function around the lines through the unit. -/
theorem exists_bump [DiscreteTopology G] [T2Space P] (hℓ : IsProperLength ℓ) :
    ∃ (n : ℕ) (ψ : C(P, ℝ)), (∀ p, ψ p ∈ Icc (0 : ℝ) 1) ∧ (∀ p ∈ core e 0, ψ p = 1) ∧
      ∀ p, ψ p ≠ 0 → p ∈ core e n := by
  have := he.normalSpace hℓ
  obtain ⟨n, hn⟩ := he.exists_subset_interior (he.isCompact_core hℓ 0)
  obtain ⟨ψ, h0, h1, h⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := core e n)).isClosed_compl (he.isCompact_core hℓ 0).isClosed
    (disjoint_compl_left_iff_subset.2 hn)
  refine ⟨n, ψ, h, h1, fun p hp => interior_subset (not_not.1 fun hp' => hp (h0 hp'))⟩

omit he in
/-- The lines near `h` that pass `1` long before `h`, if `σ = -1`, or long after, if `σ = 1`. -/
theorem isClosed_side [DiscreteTopology G] [T2Space P] (he : IsEndMap e) (hℓ : IsProperLength ℓ)
    (n R : ℕ) (σ : ℤ) (hσ : σ.natAbs = 1) (h : G) :
    IsClosed (e '' {γ | ℓ ((γ 0)⁻¹ * h) ≤ n ∧ ∃ s : ℕ, 4 * ℓ (γ (σ * s)) + R ≤ s}) := by
  have hb (γ : Line ℓ) (hγ : ℓ ((γ 0)⁻¹ * h) ≤ n) : ℓ (γ 0) ≤ n + ℓ h := by
    have := hℓ.le_add h (γ 0)
    rw [hℓ.comm] at this
    omega
  have heq : {γ : Line ℓ | ℓ ((γ 0)⁻¹ * h) ≤ n ∧ ∃ s : ℕ, 4 * ℓ (γ (σ * s)) + R ≤ s} =
      {γ | ℓ (γ 0) ≤ n + ℓ h} ∩ ({γ | ℓ ((γ 0)⁻¹ * h) ≤ n} ∩
        ⋃ s ∈ Iic (2 * (n + ℓ h)), {γ | 4 * ℓ (γ (σ * s)) + R ≤ s}) := by
    ext γ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_Iic, exists_prop]
    refine ⟨fun ⟨h1, s, h2⟩ => ⟨hb γ h1, h1, s, ?_, h2⟩, fun ⟨_, h1, s, _, h2⟩ => ⟨h1, s, h2⟩⟩
    have h3 := hb γ h1
    have h4 := hℓ.map_mul_le (γ (σ * s))⁻¹ (γ 0)
    rw [γ.dist_eq, hℓ.map_inv, zero_sub, Int.natAbs_neg, Int.natAbs_mul, hσ, Int.natAbs_natCast,
      one_mul] at h4
    omega
  rw [heq]
  refine (((Line.isCompact_le hℓ _).inter_right ?_).image he.continuous).isClosed
  exact (Line.isClosed_setOf 0 fun g => ℓ (g⁻¹ * h) ≤ n).inter
    ((finite_Iic _).isClosed_biUnion fun s _ =>
      Line.isClosed_setOf (σ * s) fun g => 4 * ℓ g + R ≤ s)

/-- A line near `h` does not pass `1` both long before `h` and long after. -/
theorem exists_disjoint_side (hℓ : IsProperLength ℓ) (n : ℕ) : ∃ R, ∀ h : G,
    Disjoint (e '' {γ | ℓ ((γ 0)⁻¹ * h) ≤ n ∧ ∃ s : ℕ, 4 * ℓ (γ (1 * s)) + R ≤ s})
      (e '' {γ | ℓ ((γ 0)⁻¹ * h) ≤ n ∧ ∃ s : ℕ, 4 * ℓ (γ (-1 * s)) + R ≤ s}) := by
  obtain ⟨C, hC⟩ := he.exists_close
  refine ⟨C + n + 1, fun h => disjoint_left.2 ?_⟩
  rintro _ ⟨δ, ⟨h1, t, h2⟩, rfl⟩ ⟨γ, ⟨h3, s, h4⟩, h5⟩
  obtain ⟨k, hk⟩ := hC γ δ h5
  have h6 := hk 0
  have h7 := hk (1 * t)
  have h8 := hℓ.triangle (γ 0) h (δ 0)
  have h9 := hℓ.triangle (γ 0) (δ 0) (γ (0 + k))
  rw [hℓ.comm h] at h8
  rw [γ.dist_eq] at h9
  have h10 := hℓ.triangle (γ (-1 * s)) (δ (1 * t)) (γ (1 * t + k))
  have h11 := hℓ.map_mul_le (γ (-1 * s))⁻¹ (δ (1 * t))
  rw [γ.dist_eq] at h10
  rw [hℓ.map_inv] at h11
  omega

/-- A continuous equivariant function that tells whether `x` comes before `g` or after it on the
lines near `g`. -/
theorem exists_order [DiscreteTopology G] [T2Space P] [ContinuousConstSMul G P]
    (hℓ : IsProperLength ℓ) (n : ℕ) : ∃ (R : ℕ) (T : P → G → G → ℝ),
      (∀ x g, Continuous fun p => T p x g) ∧ (∀ a p x g, T (a • p) (a * x) (a * g) = T p x g) ∧
      (∀ p x g, T p x g ∈ Icc (0 : ℝ) 1) ∧ ∀ (γ : Line ℓ) (g : G) (k : ℤ), ℓ ((γ k)⁻¹ * g) ≤ n →
        ∀ (x : G) (i : ℤ), (4 * ℓ ((γ i)⁻¹ * x) + R ≤ k - i → T (e γ) x g = 1) ∧
          (4 * ℓ ((γ i)⁻¹ * x) + R ≤ i - k → T (e γ) x g = 0) := by
  have := he.normalSpace hℓ
  obtain ⟨R, hR⟩ := he.exists_disjoint_side hℓ n
  choose f h0 h1 h using fun h => exists_continuous_zero_one_of_isClosed
    (isClosed_side he hℓ n R 1 rfl h) (isClosed_side he hℓ n R (-1) rfl h) (hR h)
  refine ⟨R, fun p x g => f (x⁻¹ * g) (x⁻¹ • p),
    fun x g => (f _).continuous.comp (continuous_const_smul _), fun a p x g => ?_,
    fun p x g => h _ _, fun γ g k hk x i => ?_⟩
  · simp [mul_assoc, mul_smul]
  · have he' : x⁻¹ • e γ = e (x⁻¹ • γ.shift k) := by rw [he.map_smul, he.map_shift]
    have hk' : ℓ (((x⁻¹ • γ.shift k : Line ℓ) 0)⁻¹ * (x⁻¹ * g)) ≤ n := by
      simpa [mul_assoc] using hk
    dsimp only
    rw [he']
    refine ⟨fun hi => h1 _ (mem_image_of_mem _ ⟨hk', (k - i).toNat, ?_⟩),
      fun hi => h0 _ (mem_image_of_mem _ ⟨hk', (i - k).toNat, ?_⟩)⟩
    · have h2 : -1 * ((k - i).toNat : ℤ) + k = i := by omega
      rw [Line.smul_apply, Line.shift_apply, h2, ← hℓ.comm]
      omega
    · have h2 : 1 * ((i - k).toNat : ℤ) + k = i := by omega
      rw [Line.smul_apply, Line.shift_apply, h2, ← hℓ.comm]
      omega

/-- The part that `g` has in the difference of the heights of `x` and `y`. -/
theorem exists_weight [DiscreteTopology G] [T2Space P] [ContinuousConstSMul G P]
    (hℓ : IsProperLength ℓ) : ∃ (n R : ℕ) (w : P → G → G → G → ℝ),
      (∀ x y g, Continuous fun p => w p x y g) ∧
      (∀ a p x y g, w (a • p) (a * x) (a * y) (a * g) = w p x y g) ∧
      (∀ p x y z g, w p x y g + w p y z g = w p x z g) ∧ (∀ p x y g, |w p x y g| ≤ 1) ∧
      (∀ (γ : Line ℓ) (x y g : G), w (e γ) x y g ≠ 0 → ∃ k : ℤ, ℓ ((γ k)⁻¹ * g) ≤ n ∧ ∀ i j : ℤ,
        (k - i < 4 * ℓ ((γ i)⁻¹ * x) + R ∨ k - j < 4 * ℓ ((γ j)⁻¹ * y) + R) ∧
        (i - k < 4 * ℓ ((γ i)⁻¹ * x) + R ∨ j - k < 4 * ℓ ((γ j)⁻¹ * y) + R)) ∧
      ∀ (γ : Line ℓ) (i j : ℤ), i + 2 * R ≤ j → (∀ g, 0 ≤ w (e γ) (γ i) (γ j) g) ∧
        ∀ k : ℤ, i + R ≤ k → k + R ≤ j → w (e γ) (γ i) (γ j) (γ k) = 1 := by
  obtain ⟨m, ψ, hψ, hψ1, hψ0⟩ := he.exists_bump hℓ
  obtain ⟨C, hC⟩ := he.exists_close
  obtain ⟨R, T, hT, hTa, hT01, hTx⟩ := he.exists_order hℓ (C + m)
  have hnear (γ : Line ℓ) (g : G) (hg : ψ (g⁻¹ • e γ) ≠ 0) : ∃ k : ℤ, ℓ ((γ k)⁻¹ * g) ≤ C + m := by
    obtain ⟨δ, hδ, hδ'⟩ := hψ0 _ hg
    obtain ⟨k, hk⟩ := hC γ (g • δ) (by rw [he.map_smul, hδ', smul_inv_smul])
    have h1 := hk 0
    have h2 := hℓ.triangle (γ (0 + k)) ((g • δ) 0) g
    have h3 : ℓ (((g • δ) 0)⁻¹ * g) = ℓ (δ 0) := by
      rw [Line.smul_apply, mul_inv_rev, inv_mul_cancel_right, hℓ.map_inv]
    rw [hℓ.comm] at h1
    have h4 : ℓ (δ 0) ≤ m := hδ
    exact ⟨0 + k, by omega⟩
  refine ⟨C + m, R, fun p x y g => ψ (g⁻¹ • p) * (T p x g - T p y g), fun x y g => ?_,
    fun a p x y g => ?_, fun p x y z g => by ring, fun p x y g => ?_, fun γ x y g h => ?_,
    fun γ i j hij => ⟨fun g => ?_, fun k hi hj => ?_⟩⟩
  · exact (ψ.continuous.comp (continuous_const_smul _)).mul ((hT x g).sub (hT y g))
  · simp only [hTa, mul_inv_rev, mul_smul, inv_smul_smul]
  · have h1 := hψ (g⁻¹ • p)
    have h2 := hT01 p x g
    have h3 := hT01 p y g
    rw [abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) ?_ <;> rw [abs_le]
    · exact ⟨by linarith [h1.1], h1.2⟩
    · exact ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
  · obtain ⟨k, hk⟩ := hnear γ g (left_ne_zero_of_mul h)
    refine ⟨k, hk, fun i j => ⟨?_, ?_⟩⟩ <;> by_contra! h' <;> refine right_ne_zero_of_mul h ?_
    · rw [(hTx γ g k hk x i).1 h'.1, (hTx γ g k hk y j).1 h'.2, sub_self]
    · rw [(hTx γ g k hk x i).2 h'.1, (hTx γ g k hk y j).2 h'.2, sub_self]
  · rcases eq_or_ne (ψ (g⁻¹ • e γ)) 0 with h | h
    · simp [h]
    · obtain ⟨k, hk⟩ := hnear γ g h
      refine mul_nonneg (hψ _).1 (sub_nonneg.2 ?_)
      rcases le_total (i + R) k with h1 | h1
      · rw [(hTx γ g k hk (γ i) i).1 (by rw [inv_mul_cancel, hℓ.map_one]; omega)]
        exact (hT01 _ _ _).2
      · rw [(hTx γ g k hk (γ j) j).2 (by rw [inv_mul_cancel, hℓ.map_one]; omega)]
        exact (hT01 _ _ _).1
  · have hk : ℓ ((γ k)⁻¹ * γ k) ≤ C + m := by rw [inv_mul_cancel, hℓ.map_one]; omega
    have h1 : ψ ((γ k)⁻¹ • e γ) = 1 := by
      refine hψ1 _ ⟨(γ k)⁻¹ • γ.shift k, ?_, by rw [he.map_smul, he.map_shift]⟩
      simp [hℓ.map_one]
    dsimp only
    rw [h1, (hTx γ _ k hk (γ i) i).1 (by rw [inv_mul_cancel, hℓ.map_one]; omega),
      (hTx γ _ k hk (γ j) j).2 (by rw [inv_mul_cancel, hℓ.map_one]; omega)]
    ring

/-- The **height** along the lines: `D p x y` says how much higher `y` lies than `x` on the lines
with the ends `p`, up to a bounded error. -/
theorem exists_height [DiscreteTopology G] [T2Space P] [ContinuousConstSMul G P]
    (hℓ : IsProperLength ℓ) : ∃ D : P → G → G → ℝ,
      (∀ x y, Continuous fun p => D p x y) ∧ (∀ p x y z, D p x y + D p y z = D p x z) ∧
      (∀ a p x y, D (a • p) (a * x) (a * y) = D p x y) ∧
      ∃ L M : ℝ, ∀ (γ : Line ℓ) (i j : ℤ), i ≤ j →
        (j - i : ℝ) - M ≤ D (e γ) (γ i) (γ j) ∧ D (e γ) (γ i) (γ j) ≤ L * (j - i) + M := by
  classical
  obtain ⟨n, R, w, hw, hwa, hwz, hw1, hwk, hwij⟩ := he.exists_weight hℓ
  have hfin (p : P) (x y : G) :
      ∃ F : Finset G, ∀ᶠ q in 𝓝 p, Function.support (w q x y) ⊆ F := by
    obtain ⟨N, hN⟩ := he.exists_near p
    refine ⟨(hℓ.finite_le (N + (4 * (N + ℓ x + ℓ y) + R) + n)).toFinset, hN.mono ?_⟩
    rintro _ ⟨γ, rfl, hγ⟩ g hg
    obtain ⟨k, hk, hk'⟩ := hwk γ x y g hg
    have h1 := hk' 0 0
    have h2 := hℓ.map_mul_le (γ 0)⁻¹ x
    have h3 := hℓ.map_mul_le (γ 0)⁻¹ y
    have h4 := hℓ.le_add (γ k) g
    have h5 := hℓ.le_add (γ 0) (γ k)
    rw [hℓ.map_inv] at h2 h3
    rw [γ.dist_eq] at h5
    simp only [Finite.coe_toFinset, mem_ofPred_eq]
    omega
  have hsupp (p : P) (x y : G) : (Function.support (w p x y)).Finite :=
    (hfin p x y).elim fun F h => F.finite_toSet.subset h.self_of_nhds
  refine ⟨fun p x y => ∑ᶠ g, w p x y g, fun x y => ?_, fun p x y z => ?_, fun a p x y => ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨F, hF⟩ := hfin p x y
    refine ContinuousAt.congr (f := fun q => ∑ g ∈ F, w q x y g) ?_
      (hF.mono fun q hq => (finsum_eq_sum_of_support_subset _ hq).symm)
    exact (continuous_finsetSum F fun g _ => hw x y g).continuousAt
  · rw [← finsum_add_distrib (hsupp p x y) (hsupp p y z)]
    exact finsum_congr fun g => hwz p x y z g
  · dsimp only
    rw [← finsum_comp_equiv (Equiv.mulLeft a)]
    exact finsum_congr fun g => hwa a p x y g
  · set B := (hℓ.finite_le n).toFinset with hB
    refine ⟨B.card, 2 * R + 4 * R * B.card, fun γ i j hij => ?_⟩
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    set S := (Finset.Ioo (i - R) (j + R)).biUnion fun k => B.image (γ k * ·) with hS
    have hsub : Function.support (w (e γ) (γ i) (γ j)) ⊆ S := fun g hg => by
      obtain ⟨k, hk, hk'⟩ := hwk γ _ _ g hg
      have h1 := hk' i j
      simp only [inv_mul_cancel, hℓ.map_one] at h1
      simp only [hS, Finset.coe_biUnion, mem_iUnion, Finset.coe_image, mem_image, SetLike.mem_coe,
        Finset.mem_Ioo, exists_prop]
      exact ⟨k, by omega, (γ k)⁻¹ * g, by simpa [hB] using hk, by simp⟩
    have hcard : (S.card : ℝ) ≤ (j - i + 2 * R) * B.card := by
      have h1 : S.card ≤ (Finset.Ioo (i - R) (j + R)).card * B.card :=
        Finset.card_biUnion_le_card_mul _ _ _ fun k _ => Finset.card_image_le
      have h2 : ((Finset.Ioo (i - R) (j + R)).card : ℤ) ≤ j - i + 2 * R := by
        rw [Int.card_Ioo]
        omega
      have h3 : ((Finset.Ioo (i - R) (j + R)).card : ℝ) ≤ j - i + 2 * R := by exact_mod_cast h2
      calc (S.card : ℝ) ≤ (Finset.Ioo (i - R) (j + R)).card * B.card := by exact_mod_cast h1
        _ ≤ _ := by gcongr
    have hle : |∑ᶠ g, w (e γ) (γ i) (γ j) g| ≤ (j - i + 2 * R) * B.card := by
      rw [finsum_eq_sum_of_support_subset _ hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hcard)
      simpa using Finset.sum_le_card_nsmul S _ 1 fun g _ => hw1 (e γ) (γ i) (γ j) g
    have hB0 : (0 : ℝ) ≤ R * B.card := by positivity
    have hR0 : (0 : ℝ) ≤ R := by positivity
    dsimp only
    constructor
    · rcases le_total (i + 2 * R) j with h | h
      · obtain ⟨h0, h1⟩ := hwij γ i j h
        set I := (Finset.Icc (i + R) (j - R)).image γ with hI
        have h2 : (∑ g ∈ I, w (e γ) (γ i) (γ j) g) = (Finset.Icc (i + R) (j - R)).card := by
          rw [hI, Finset.sum_image (γ.injective hℓ).injOn, Finset.cast_card]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          exact h1 k hk.1 (by omega)
        have h3 : j - i - 2 * R ≤ ((Finset.Icc (i + R) (j - R)).card : ℤ) := by
          rw [Int.card_Icc]
          omega
        have h4 : (j - i - 2 * R : ℝ) ≤ ((Finset.Icc (i + R) (j - R)).card : ℝ) := by
          exact_mod_cast h3
        rw [finsum_eq_sum_of_support_subset _ (hsub.trans (Finset.coe_subset.2
          (Finset.subset_union_left (s₂ := I))))]
        have h5 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_union_right (s₁ := S) (s₂ := I)) fun g _ _ => h0 g
        linarith
      · have h1 : (j : ℝ) ≤ i + 2 * R := by exact_mod_cast h
        have h2 : (j - i + 2 * R) * (B.card : ℝ) ≤ (4 * R) * B.card := by
          gcongr
          linarith
        linarith [(abs_le.1 hle).1]
    · linarith [(abs_le.1 hle).2]

end IsEndMap

end Ends

end ComparisonTheorems.FlowSpace
