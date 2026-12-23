/-
The star of the trivial braid in the orthoscheme complex, in coordinates of the cone.
-/
import Canon.Lemmas.Braid.DualSimplesCycles
import Canon.Lemmas.Braid.OrthoschemeComplex.Proper
import Canon.Lemmas.Geometry.OrthoschemeCone.SublatticeProduct

/-!
# The star of a vertex and the cone of the interval below `δ`

A vertex next to `1` is a simple element `c` or `c * δ⁻¹`. Sending both to `c`, and taking the
weights of the second kind off at `δ`, carries a point with a weight at `1` to the cone of the
interval from `1` to `δ`; the coordinate in the place `i` is then the sum of those in the places
`i` and `i - (n - 1)`, less one. Conversely the positive and negative parts of the partial sums
give back the weights.

## Main definitions

* `Braid.DualChart n P`: a copy `P` of the simple elements with their order and rank.
* `Braid.DualChart.toCone`: the point of the cone of a point next to `1`.
* `Braid.DualChart.fromCone`: the point next to `1` of a point of the cone.

## Main results

* `Braid.DualChart.norm_vec_toCone_sub`: in a simplex the map preserves distances.
* `Braid.DualChart.toCone_fromCone`, `Braid.DualChart.fromCone_toCone`: they are inverse.
-/

open Set Function Geometry

namespace Braid

variable {n : ℕ}

/-- A copy of the simple elements of the dual structure with the prefix order and the exponent
sum. -/
structure DualChart (n : ℕ) (P : Type*) [PartialOrder P] where
  /-- The rank. -/
  rank : P → ℕ
  /-- The elements correspond to the simple elements. -/
  simple : Garside.simples (bandGenerators n) (dualGarside n) ≃ P
  le_iff : ∀ s t : Garside.simples (bandGenerators n) (dualGarside n),
    simple s ≤ simple t ↔ dualPrefixLE (s : BraidGroup n) t
  rank_eq : ∀ s : Garside.simples (bandGenerators n) (dualGarside n),
    dualRank (s : BraidGroup n) = rank (simple s)

namespace DualChart

open Geometry.OrthoschemeComplex (coord coordDist)

variable {P : Type*} [PartialOrder P] (G : DualChart n P)

/-- The element of the trivial braid. -/
noncomputable def bot : P := G.simple ⟨1, dual_one_mem_simples n⟩

/-- The element of `δ`. -/
noncomputable def top : P := G.simple ⟨dualGarside n, dual_dualGarside_mem_simples n⟩

/-- The vertex above `1` of an element. -/
noncomputable def high (c : P) : BraidGroup n := G.simple.symm c

/-- The vertex below `1` of an element. -/
noncomputable def low (c : P) : BraidGroup n := G.high c * (dualGarside n)⁻¹

theorem high_bot : G.high G.bot = 1 := by simp [high, bot]

theorem high_top : G.high G.top = dualGarside n := by simp [high, top]

theorem low_top : G.low G.top = 1 := by simp [low, high_top]

theorem high_mem (c : P) : G.high c ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  (G.simple.symm c).2

theorem high_le_high {c d : P} : dualPrefixLE (G.high c) (G.high d) ↔ c ≤ d := by
  rw [high, high, ← G.le_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem low_le_low {c d : P} :
    dualPrefixLE (G.low c) (G.low d) ↔ c ≤ d := by
  rw [← G.high_le_high, dualPrefixLE, dualPrefixLE, low, low,
    show (G.high c * (dualGarside n)⁻¹)⁻¹ * (G.high d * (dualGarside n)⁻¹) =
      dualGarside n * ((G.high c)⁻¹ * G.high d) * (dualGarside n)⁻¹ by group]
  refine ⟨fun h => ?_, DualGarside.dualGarside_conj_mem⟩
  have := DualGarside.dualGarside_inv_conj_mem h
  rwa [show (dualGarside n)⁻¹ * (dualGarside n * ((G.high c)⁻¹ * G.high d) * (dualGarside n)⁻¹) *
    dualGarside n = (G.high c)⁻¹ * G.high d by group] at this

theorem one_le_high (c : P) : dualPrefixLE 1 (G.high c) :=
  (DualSimples.mem_simples_iff.1 (G.high_mem c)).1

theorem high_le_dualGarside (c : P) : dualPrefixLE (G.high c) (dualGarside n) :=
  (DualSimples.mem_simples_iff.1 (G.high_mem c)).2

theorem bot_le (c : P) : G.bot ≤ c := by
  rw [← G.high_le_high, high_bot]
  exact G.one_le_high c

theorem le_top (c : P) : c ≤ G.top := by
  rw [← G.high_le_high, high_top]
  exact G.high_le_dualGarside c

theorem low_le_one (c : P) : dualPrefixLE (G.low c) 1 := by
  rw [← G.low_top, G.low_le_low]
  exact G.le_top c

theorem high_injective : Injective G.high := fun _ _ h =>
  le_antisymm (G.high_le_high.1 (h ▸ dualPrefixLE_refl _))
    (G.high_le_high.1 (h ▸ dualPrefixLE_refl _))

theorem low_injective : Injective G.low := fun _ _ h =>
  G.high_injective (mul_right_cancel h)

theorem dualRank_high (c : P) : dualRank (G.high c) = G.rank c := by
  rw [high, G.rank_eq, Equiv.apply_symm_apply]

theorem dualRank_low (c : P) : dualRank (G.low c) = G.rank c - (n - 1 : ℕ) := by
  rw [low, OrthoschemeComplex.dualRank_mul, dualRank_high]
  simp only [dualRank, BraidGroup.toAdd_exponentSum_inv,
    DualGarside.toAdd_exponentSum_dualGarside]
  ring

theorem rank_bot : G.rank G.bot = 0 := by
  have := G.dualRank_high G.bot
  rw [high_bot] at this
  simp only [dualRank, map_one, toAdd_one] at this
  omega

theorem rank_top : G.rank G.top = n - 1 := by
  have := G.dualRank_high G.top
  rw [high_top] at this
  simp only [dualRank, DualGarside.toAdd_exponentSum_dualGarside] at this
  omega

theorem strictMono_rank : StrictMono G.rank := fun c d h => by
  have hle := G.high_le_high.2 h.le
  have h₁ := OrthoschemeComplex.dualRank_le_of_dualPrefixLE hle
  have h₂ : dualRank (G.high c) ≠ dualRank (G.high d) := fun e => h.ne (G.high_injective
    (OrthoschemeComplex.eq_of_dualPrefixLE_of_dualRank_eq hle e))
  rw [dualRank_high, dualRank_high] at h₁ h₂
  omega

theorem rank_le (c : P) : G.rank c ≤ n - 1 :=
  G.rank_top ▸ G.strictMono_rank.monotone (G.le_top c)

/-- The two kinds of vertices meet in `1` only. -/
theorem eq_of_high_eq_low {c d : P} (h : G.high c = G.low d) : c = G.bot ∧ d = G.top := by
  have hr := congrArg dualRank h
  rw [dualRank_high, dualRank_low] at hr
  have := G.rank_le d
  refine ⟨((G.bot_le c).eq_or_lt.resolve_right fun h' => ?_).symm,
    (G.le_top d).eq_or_lt.resolve_right fun h' => ?_⟩
  · have := G.strictMono_rank h'
    omega
  · have := G.strictMono_rank h'
    rw [rank_top] at this
    omega

/-- A vertex of a simplex at `1` is of one of the two kinds. -/
theorem exists_eq_high_or_low {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces)
    (h1 : (1 : BraidGroup n) ∈ t) {v : BraidGroup n} (hv : v ∈ t) :
    ∃ c, v = G.high c ∨ v = G.low c := by
  rcases OrthoschemeComplex.mem_simples_or_mem_simples ht h1 hv with h | h
  · rw [inv_one, one_mul] at h
    exact ⟨G.simple ⟨v, h⟩, .inl (by simp [high])⟩
  · rw [mul_one] at h
    have hc : v * dualGarside n ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
      refine DualSimples.mem_simples_iff.2 ⟨DualSimples.one_le_iff.2 ?_, ?_⟩
      · simpa [bandSubmonoid] using h.2
      · rw [dualPrefixLE, show (v * dualGarside n)⁻¹ * dualGarside n =
          (dualGarside n)⁻¹ * v⁻¹ * dualGarside n by group]
        exact DualGarside.dualGarside_inv_conj_mem h.1
    exact ⟨G.simple ⟨_, hc⟩, .inr (by simp [low, high])⟩

/-- In a simplex the elements of the vertices above `1` lie below those of the vertices
below `1`. -/
theorem le_of_high_mem_of_low_mem {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces)
    {c d : P} (hc : G.high c ∈ t) (hd : G.low d ∈ t) : c ≤ d := by
  obtain ⟨-, a, -, b, -, hbet, hab⟩ := ht
  rw [← G.high_le_high]
  refine dualPrefixLE_trans (hbet _ hc).2 (dualPrefixLE_trans (h := a * dualGarside n) ?_ ?_)
  · rw [dualPrefixLE, show b⁻¹ * (a * dualGarside n) = (a⁻¹ * b)⁻¹ * dualGarside n by group]
    exact hab.2
  · rw [dualPrefixLE, show (a * dualGarside n)⁻¹ * G.high d =
      (dualGarside n)⁻¹ * (a⁻¹ * G.low d) * dualGarside n by rw [low]; group]
    exact DualGarside.dualGarside_inv_conj_mem (hbet _ hd).1

/-- The elements of the vertices of a simplex at `1` form a chain. -/
theorem le_or_le_of_face {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces)
    {c d : P} (hc : G.high c ∈ t ∨ G.low c ∈ t) (hd : G.high d ∈ t ∨ G.low d ∈ t) :
    c ≤ d ∨ d ≤ c := by
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact (ht.1 _ hc _ hd).imp G.high_le_high.1 G.high_le_high.1
  · exact .inl (G.le_of_high_mem_of_low_mem ht hc hd)
  · exact .inr (G.le_of_high_mem_of_low_mem ht hd hc)
  · exact (ht.1 _ hc _ hd).imp G.low_le_low.1 G.low_le_low.1

variable [Fintype P]

open Classical in
/-- A sum over the vertices of a point next to `1`, by the elements. -/
theorem sum_support_eq {p : OrthoschemeComplex n} (hp : (1 : BraidGroup n) ∈ p.weight.support)
    (g : BraidGroup n → ℝ) :
    ∑ v ∈ p.weight.support, p.weight v * g v = (∑ c, p.weight (G.high c) * g (G.high c)) +
      (∑ c, p.weight (G.low c) * g (G.low c)) - p.weight 1 * g 1 := by
  set A := Finset.univ.image G.high
  set B := Finset.univ.image G.low
  have hAB : A ∩ B = {1} := by
    refine Finset.ext fun v => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 h).1
      obtain ⟨d, -, hd⟩ := Finset.mem_image.1 (Finset.mem_inter.1 h).2
      rw [(G.eq_of_high_eq_low hd.symm).1, high_bot, Finset.mem_singleton]
    · rw [Finset.mem_singleton.1 h]
      exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, G.high_bot⟩,
        Finset.mem_image.2 ⟨_, Finset.mem_univ _, G.low_top⟩⟩
  have hsub : p.weight.support ⊆ A ∪ B := fun v hv => by
    obtain ⟨c, rfl | rfl⟩ := G.exists_eq_high_or_low p.support_mem hp hv <;> simp [A, B]
  rw [Finset.sum_subset hsub fun v _ hv => by simp [Finsupp.notMem_support_iff.1 hv],
    ← Finset.sum_image (f := fun v => p.weight v * g v) G.high_injective.injOn,
    ← Finset.sum_image (f := fun v => p.weight v * g v) G.low_injective.injOn,
    ← Finset.sum_union_inter, hAB, Finset.sum_singleton, add_sub_cancel_right]

open Classical in
/-- The weight in the cone of an element, of a point next to `1`. -/
noncomputable def coneWeight (p : OrthoschemeComplex n) (c : P) : ℝ :=
  if c = G.bot then 0
  else p.weight (G.high c) + p.weight (G.low c) -
    if c = G.top then ∑ d, p.weight (G.low d) else 0

/-- The weights in the cone of a point in a simplex at `1` lie on its vertices and the top. -/
theorem of_coneWeight_ne_zero {p : OrthoschemeComplex n} {t : Finset (BraidGroup n)}
    (ht : p.weight.support ⊆ t) {c : P} (hc : G.coneWeight p c ≠ 0) :
    c ≠ G.bot ∧ (c = G.top ∨ G.high c ∈ t ∨ G.low c ∈ t) := by
  rw [coneWeight] at hc
  split_ifs at hc with hb h
  · exact absurd rfl hc
  · exact ⟨hb, .inl h⟩
  · refine ⟨hb, .inr ?_⟩
    by_contra hh
    rw [not_or] at hh
    exact hc (by rw [Finsupp.notMem_support_iff.1 fun e => hh.1 (ht e),
      Finsupp.notMem_support_iff.1 fun e => hh.2 (ht e), add_zero, sub_zero])

/-- The elements of the weights in the cone, of points in one simplex at `1`, form a chain. -/
theorem isChain_coneWeight {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces)
    {p q : OrthoschemeComplex n} (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    IsChain (· ≤ ·) (support (G.coneWeight p) ∪ support (G.coneWeight q)) := by
  intro c hc d hd _
  have hc' := hc.elim (G.of_coneWeight_ne_zero hp) (G.of_coneWeight_ne_zero hq)
  have hd' := hd.elim (G.of_coneWeight_ne_zero hp) (G.of_coneWeight_ne_zero hq)
  rcases hc'.2 with rfl | hc'
  · exact .inr (G.le_top d)
  rcases hd'.2 with rfl | hd'
  · exact .inl (G.le_top c)
  exact G.le_or_le_of_face ht hc' hd'

/-- The cone of the interval from `1` to `δ`. -/
abbrev Cone : Type _ := OrthoschemeCone (n - 1) G.rank G.bot G.top

open Classical in
/-- The point of the cone of a point next to `1`, the origin for the other points. -/
noncomputable def toCone (p : OrthoschemeComplex n) : G.Cone :=
  if (1 : BraidGroup n) ∈ p.weight.support then
    { weight := G.coneWeight p
      mem := fun c hc =>
        ⟨(G.bot_le c).lt_of_ne (G.of_coneWeight_ne_zero subset_rfl hc).1.symm, G.le_top c⟩
      chain := by simpa using G.isChain_coneWeight p.support_mem subset_rfl subset_rfl
      nonneg := fun c hc => by
        rw [coneWeight]
        split_ifs
        · exact le_rfl
        · simpa using add_nonneg (p.weight_nonneg _) (p.weight_nonneg _) }
  else
    { weight := 0
      mem := fun c hc => absurd rfl hc
      chain := by simp [IsChain]
      nonneg := fun _ _ => le_rfl }

theorem weight_toCone {p : OrthoschemeComplex n} (hp : (1 : BraidGroup n) ∈ p.weight.support) :
    (G.toCone p).weight = G.coneWeight p := by
  rw [toCone, if_pos hp]

theorem joined_toCone {p q : OrthoschemeComplex n} (hp : (1 : BraidGroup n) ∈ p.weight.support)
    (hq : (1 : BraidGroup n) ∈ q.weight.support) {t : Finset (BraidGroup n)}
    (ht : t ∈ (dualComplex n).faces) (hpt : p.weight.support ⊆ t) (hqt : q.weight.support ⊆ t) :
    OrthoschemeCone.Joined (G.toCone p) (G.toCone q) := by
  rw [OrthoschemeCone.Joined, G.weight_toCone hp, G.weight_toCone hq]
  exact G.isChain_coneWeight ht hpt hqt

/-- The coordinates of the cone, on all points. -/
noncomputable def starVec (n : ℕ) (p : OrthoschemeComplex n) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i => coord p i + coord p ((i : ℤ) - (n - 1 : ℕ)) - 1

/-- A point next to `1` has the coordinates of its point of the cone. -/
theorem vec_toCone {p : OrthoschemeComplex n} (hp : (1 : BraidGroup n) ∈ p.weight.support) :
    OrthoschemeCone.vec (G.toCone p) = starVec n p := by
  classical
  have hcoord : ∀ i : ℤ, coord p i =
      ∑ v ∈ p.weight.support, p.weight v * if i < dualRank v then 1 else 0 := fun i =>
    Finset.sum_congr rfl fun v _ => by simp
  have hone : ∑ c, p.weight (G.high c) + ∑ c, p.weight (G.low c) - p.weight 1 = 1 := by
    have := G.sum_support_eq hp fun _ => 1
    simp only [mul_one] at this
    rw [← this]
    exact p.sum_weight
  ext i
  have hi : ((i : ℕ) : ℤ) < (n - 1 : ℕ) := by exact_mod_cast i.isLt
  have h0 : dualRank (1 : BraidGroup n) = 0 := by simp [dualRank]
  have h₁ : ∀ c, ((i : ℕ) : ℤ) < G.rank c - (n - 1 : ℕ) ↔ False := fun c => iff_false_intro <| by
    have := G.rank_le c
    omega
  have h₂ : ∀ c, ((i : ℕ) : ℤ) - (n - 1 : ℕ) < G.rank c := fun c => by omega
  simp only [OrthoschemeCone.vec, starVec, G.rank_bot, Nat.zero_le, if_true, OrthoschemeCone.tail,
    G.weight_toCone hp, hcoord, G.sum_support_eq hp, dualRank_high, dualRank_low, h0, h₁, h₂,
    sub_lt_sub_iff_right, Nat.cast_lt, if_false, if_true, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero, show ¬((i : ℕ) : ℤ) < 0 by omega,
    show ((i : ℕ) : ℤ) - (n - 1 : ℕ) < 0 by omega, sub_zero]
  have e : ∀ c, (if (i : ℕ) < G.rank c then G.coneWeight p c else 0) =
      p.weight (G.high c) * (if (i : ℕ) < G.rank c then 1 else 0) +
        p.weight (G.low c) * (if (i : ℕ) < G.rank c then 1 else 0) -
        if c = G.top then ∑ d, p.weight (G.low d) else 0 := fun c => by
    by_cases hc : (i : ℕ) < G.rank c
    · have hb : c ≠ G.bot := fun e => by rw [e, rank_bot] at hc; omega
      simp [coneWeight, hc, hb]
    · have ht : c ≠ G.top := fun e => by rw [e, rank_top] at hc; omega
      simp [hc, ht]
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  linarith

omit [Fintype P] in
/-- The ranks of the vertices of a simplex span at most `n - 1`. -/
theorem dualRank_le_add {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces)
    {v w : BraidGroup n} (hv : v ∈ t) (hw : w ∈ t) : dualRank w ≤ dualRank v + (n - 1 : ℕ) := by
  obtain ⟨-, a, -, b, -, hbet, hab⟩ := ht
  have h1 := OrthoschemeComplex.dualRank_le_of_dualPrefixLE (hbet v hv).1
  have h2 := OrthoschemeComplex.dualRank_le_of_dualPrefixLE (hbet w hw).2
  have h3 := DualGarside.toAdd_exponentSum_nonneg hab.2
  simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv,
    DualGarside.toAdd_exponentSum_dualGarside] at h3
  unfold dualRank at h1 h2 ⊢
  omega

omit [Fintype P] in
/-- In a simplex the coordinates of the cone change no more than the coordinates. -/
theorem norm_starVec_sub {p q : OrthoschemeComplex n} {t : Finset (BraidGroup n)}
    (ht : t ∈ (dualComplex n).faces) (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    ‖starVec n p - starVec n q‖ ≤ coordDist p q ∧
      ((1 : BraidGroup n) ∈ t → ‖starVec n p - starVec n q‖ = coordDist p q) := by
  obtain ⟨v, hv, hmin⟩ := t.exists_min_image dualRank ((dualComplex n).isRelLowerSet_faces ht).1
  set N : ℤ := ((n - 1 : ℕ) : ℤ) with hN
  set k := dualRank v with hk
  have hb : ∀ r : OrthoschemeComplex n, r.weight.support ⊆ t →
      ∀ w ∈ r.weight.support, k ≤ dualRank w ∧ dualRank w ≤ k + N :=
    fun r hr w hw => ⟨hmin w (hr hw), dualRank_le_add ht hv (hr hw)⟩
  set D : ℤ → ℝ := fun i => coord p i - coord q i
  have hout : ∀ i, i < k ∨ k + N ≤ i → D i = 0 := fun i hi => by
    rcases hi with hi | hi
    · simp only [D]
      rw [Geometry.OrthoschemeComplex.coord_eq_one fun w hw => hi.trans_le (hb p hp w hw).1,
        Geometry.OrthoschemeComplex.coord_eq_one fun w hw => hi.trans_le (hb q hq w hw).1,
        sub_self]
    · simp only [D]
      rw [Geometry.OrthoschemeComplex.coord_eq_zero fun w hw => (hb p hp w hw).2.trans hi,
        Geometry.OrthoschemeComplex.coord_eq_zero fun w hw => (hb q hq w hw).2.trans hi, sub_self]
  have hsum : ∑ i : Fin (n - 1), (D i + D ((i : ℤ) - N)) ^ 2 =
      ∑ i ∈ Finset.Ico (-N) N, D i ^ 2 := by
    have e : ∀ i : ℤ, (D i + D (i - N)) ^ 2 = D i ^ 2 + D (i - N) ^ 2 := fun i => by
      rcases lt_or_ge (i - N) k with h | h
      · rw [hout _ (.inl h)]
        ring
      · rw [hout i (.inr (by omega))]
        ring
    have hr : ∀ f : ℤ → ℝ, ∑ i : Fin (n - 1), f i = ∑ i ∈ Finset.Ico 0 N, f i := fun f => by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f i)]
      refine (Finset.sum_nbij' (fun i : ℤ => i.toNat) (fun i : ℕ => (i : ℤ))
        ?_ ?_ ?_ ?_ ?_).symm <;> intro i hi <;> simp_all
    simp only [e, Finset.sum_add_distrib]
    rw [hr fun i => D i ^ 2, hr fun i => D (i - N) ^ 2,
      ← Finset.Ico_union_Ico_eq_Ico (by omega : -N ≤ 0) (by omega : (0 : ℤ) ≤ N),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      add_comm]
    congr 1
    refine Finset.sum_nbij' (· - N) (· + N) (fun i hi => ?_) (fun i hi => ?_)
      (fun i _ => sub_add_cancel i N) (fun i _ => add_sub_cancel_right i N) fun i _ => ?_
    · rw [Finset.mem_Ico] at hi ⊢
      omega
    · rw [Finset.mem_Ico] at hi ⊢
      omega
    · simp
  have hsq : ‖starVec n p - starVec n q‖ ^ 2 = ∑ i ∈ Finset.Ico (-N) N, D i ^ 2 := by
    rw [← hsum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [starVec, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, D, hN]
    ring
  have hd : (0 : ℝ) ≤ coordDist p q := Real.sqrt_nonneg _
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero hd ?_
    rw [hsq]
    refine le_of_le_of_eq ?_ (Geometry.OrthoschemeComplex.sq_coordDist (lo := min (-N) k)
      (hi := max N (k + N)) (fun w hw => by have := hb p hp w hw; omega)
      (fun w hw => by have := hb q hq w hw; omega)).symm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
      fun i _ _ => sq_nonneg _
  · intro h1
    have hk1 : -N ≤ k ∧ k ≤ 0 := by
      have h0 : dualRank (1 : BraidGroup n) = 0 := by simp [dualRank]
      have h₁ := hmin 1 h1
      have h₂ := dualRank_le_add ht hv h1
      omega
    refine (sq_eq_sq₀ (norm_nonneg _) hd).1 ?_
    exact hsq.trans (Geometry.OrthoschemeComplex.sq_coordDist (lo := -N) (hi := N)
      (fun w hw => by have := hb p hp w hw; omega)
      (fun w hw => by have := hb q hq w hw; omega)).symm

/-- In a simplex at `1` the map to the cone preserves the distances of the coordinates. -/
theorem norm_vec_toCone_sub {p q : OrthoschemeComplex n}
    (hp1 : (1 : BraidGroup n) ∈ p.weight.support) (hq1 : (1 : BraidGroup n) ∈ q.weight.support)
    {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces) (hp : p.weight.support ⊆ t)
    (hq : q.weight.support ⊆ t) :
    ‖OrthoschemeCone.vec (G.toCone p) - OrthoschemeCone.vec (G.toCone q)‖ = coordDist p q := by
  rw [G.vec_toCone hp1, G.vec_toCone hq1]
  exact (norm_starVec_sub ht hp hq).2 (hp hp1)

/-- The weight of a vertex above `1`. -/
noncomputable def highPart (q : G.Cone) (c : P) : ℝ :=
  max (OrthoschemeCone.upSum c q.weight) 0 -
    max (OrthoschemeCone.upSum c q.weight - q.weight c) 0

open Classical in
/-- The weight of a vertex below `1`. -/
noncomputable def lowPart (q : G.Cone) (c : P) : ℝ :=
  max (-(OrthoschemeCone.upSum c q.weight - q.weight c)) 0 -
    max (-OrthoschemeCone.upSum c q.weight) 0 +
    (if c = G.bot then max (-∑ d, q.weight d) 0 else 0) +
    (if c = G.top then max (-q.weight G.top) 0 else 0)

/-- The weight left at `1`. -/
noncomputable def center (q : G.Cone) : ℝ :=
  1 - max (∑ c, q.weight c) 0 - max (-q.weight G.top) 0

theorem highPart_eq_zero (q : G.Cone) {c : P} (hc : q.weight c = 0) : G.highPart q c = 0 := by
  rw [highPart, hc, sub_zero, sub_self]

theorem lowPart_eq_zero (q : G.Cone) {c : P} (hb : c ≠ G.bot) (hc : q.weight c = 0) :
    G.lowPart q c = 0 := by
  rw [lowPart, hc, if_neg hb]
  split_ifs with h
  · subst h
    rw [OrthoschemeCone.upSum_top, hc]
    simp
  · simp

theorem highPart_bot (q : G.Cone) : G.highPart q G.bot = 0 :=
  G.highPart_eq_zero q (OrthoschemeCone.weight_bot q)

theorem lowPart_top (q : G.Cone) : G.lowPart q G.top = 0 := by
  classical
  rw [lowPart, OrthoschemeCone.upSum_top, sub_self, neg_zero, max_self, if_pos rfl]
  split_ifs with h
  · have h0 : ∑ d, q.weight d = 0 := by
      refine Finset.sum_eq_zero fun d _ => by_contra fun hd => ?_
      have := (q.mem d hd).1
      rw [← h] at this
      exact this.not_ge (q.mem d hd).2
    have h1 : q.weight G.top = 0 :=
      (congrArg q.weight h).trans (OrthoschemeCone.weight_bot q)
    rw [h0, h1]
    simp
  · ring

theorem highPart_nonneg (q : G.Cone) (c : P) : 0 ≤ G.highPart q c := by
  rw [highPart, sub_nonneg]
  rcases eq_or_ne c G.top with rfl | hc
  · rw [OrthoschemeCone.upSum_top, sub_self, max_self]
    exact le_max_right _ _
  · exact max_le_max (by linarith [q.nonneg c hc]) le_rfl

theorem lowPart_nonneg (q : G.Cone) (c : P) : 0 ≤ G.lowPart q c := by
  classical
  rcases eq_or_ne c G.top with rfl | hc
  · rw [lowPart_top]
  · rw [lowPart, if_neg hc, add_zero]
    refine add_nonneg (sub_nonneg.2 (max_le_max (by linarith [q.nonneg c hc]) le_rfl)) ?_
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl

/-- The weights above `1` lie below those below `1`. -/
theorem le_of_parts_ne_zero (q : G.Cone) {c d : P} (hc : G.highPart q c ≠ 0)
    (hd : G.lowPart q d ≠ 0) : c ≤ d := by
  classical
  have hcw : q.weight c ≠ 0 := fun e => hc (G.highPart_eq_zero q e)
  by_contra hcd
  have hdc : d < c := by
    refine lt_of_le_not_ge ?_ hcd
    rcases eq_or_ne d G.bot with rfl | hdb
    · exact G.bot_le c
    · exact ((q.chain.total hcw fun e => hd (G.lowPart_eq_zero q hdb e))).resolve_left hcd
  have hdt : d ≠ G.top := (hdc.trans_le (G.le_top c)).ne
  have hpos : 0 < OrthoschemeCone.upSum c q.weight := by
    by_contra hle
    refine hc ?_
    rw [highPart, max_eq_right (not_lt.1 hle)]
    rcases eq_or_ne c G.top with rfl | hct
    · simp [OrthoschemeCone.upSum_top]
    · rw [max_eq_right (by linarith [q.nonneg c hct, not_lt.1 hle])]
      simp
  have habove : 0 < OrthoschemeCone.upSum d q.weight - q.weight d := by
    rw [OrthoschemeCone.upSum_sub_eq]
    exact hpos.trans_le (OrthoschemeCone.sum_ite_le_sum_ite q (fun z hz => hdc.trans_le hz)
      fun _ => G.le_top c)
  have hfrom : 0 < OrthoschemeCone.upSum d q.weight := by linarith [q.nonneg d hdt]
  refine hd ?_
  rw [lowPart, max_eq_right (neg_nonpos.2 habove.le), max_eq_right (neg_nonpos.2 hfrom.le),
    if_neg hdt, sub_self, zero_add, add_zero]
  split_ifs with h
  · subst h
    rw [← OrthoschemeCone.upSum_bot]
    exact max_eq_right (neg_nonpos.2 hfrom.le)
  · rfl

open Classical in
/-- The barycentric coordinates of the point next to `1` of a point of the cone. -/
noncomputable def pointWeight (q : G.Cone) : BraidGroup n →₀ ℝ :=
  (∑ c, Finsupp.single (G.high c) (G.highPart q c)) +
    (∑ c, Finsupp.single (G.low c) (G.lowPart q c)) + Finsupp.single 1 (G.center q)

theorem pointWeight_one (q : G.Cone) : G.pointWeight q 1 = G.center q := by
  classical
  simp only [pointWeight, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    if_true]
  rw [Finset.sum_eq_single G.bot (fun c _ hc => if_neg fun e =>
      hc (G.high_injective (e.trans G.high_bot.symm))) (by simp), if_pos G.high_bot,
    Finset.sum_eq_single G.top (fun c _ hc => if_neg fun e =>
      hc (G.low_injective (e.trans G.low_top.symm))) (by simp), if_pos G.low_top,
    highPart_bot, lowPart_top, zero_add, zero_add]

theorem pointWeight_high (q : G.Cone) {c : P} (hc : c ≠ G.bot) :
    G.pointWeight q (G.high c) = G.highPart q c := by
  classical
  simp only [pointWeight, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single c (fun d _ hd => if_neg fun e => hd (G.high_injective e)) (by simp),
    if_pos rfl, Finset.sum_eq_zero fun d _ => if_neg fun e => hc (G.eq_of_high_eq_low e.symm).1,
    if_neg fun e => hc (G.high_injective (e.symm.trans G.high_bot.symm)), add_zero, add_zero]

theorem pointWeight_low (q : G.Cone) {c : P} (hc : c ≠ G.top) :
    G.pointWeight q (G.low c) = G.lowPart q c := by
  classical
  simp only [pointWeight, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_zero fun d _ => if_neg fun e => hc (G.eq_of_high_eq_low e).2,
    Finset.sum_eq_single c (fun d _ hd => if_neg fun e => hd (G.low_injective e)) (by simp),
    if_pos rfl, if_neg fun e => hc (G.low_injective (e.symm.trans G.low_top.symm)), zero_add,
    add_zero]

theorem sum_highPart (q : G.Cone) : ∑ c, G.highPart q c = max (∑ c, q.weight c) 0 := by
  classical
  have h := OrthoschemeCone.sum_sub_of_isChain (fun x => max x 0) q.weight
    (Finset.univ.filter fun c => q.weight c ≠ 0) (q.chain.mono fun c hc => by simpa using hc)
  have hsum : ∀ R : P → Prop, (∑ z ∈ Finset.univ.filter fun c => q.weight c ≠ 0,
      if R z then q.weight z else 0) = ∑ z, if R z then q.weight z else 0 := fun R =>
    Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
      simp [hz]
  simp only [hsum, ← OrthoschemeCone.upSum_sub_eq, Finset.sum_filter_ne_zero, max_self,
    sub_zero] at h
  rw [← h]
  exact (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => G.highPart_eq_zero q
    (by simpa using hz)).symm

theorem sum_lowPart (q : G.Cone) : ∑ c, G.lowPart q c = max (-q.weight G.top) 0 := by
  classical
  have h := OrthoschemeCone.sum_sub_of_isChain (fun x => max (-x) 0) q.weight
    (Finset.univ.filter fun c => q.weight c ≠ 0) (q.chain.mono fun c hc => by simpa using hc)
  have hsum : ∀ R : P → Prop, (∑ z ∈ Finset.univ.filter fun c => q.weight c ≠ 0,
      if R z then q.weight z else 0) = ∑ z, if R z then q.weight z else 0 := fun R =>
    Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
      simp [hz]
  simp only [hsum, ← OrthoschemeCone.upSum_sub_eq, Finset.sum_filter_ne_zero, neg_zero, max_self,
    sub_zero] at h
  have hext : ∑ c, (max (-OrthoschemeCone.upSum c q.weight) 0 -
      max (-(OrthoschemeCone.upSum c q.weight - q.weight c)) 0) = max (-∑ c, q.weight c) 0 := by
    rw [← h]
    exact (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
      simp [hz]).symm
  rw [Finset.sum_sub_distrib] at hext
  simp only [lowPart, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  linarith

theorem sum_pointWeight (q : G.Cone) : (G.pointWeight q).sum (fun _ r => r) = 1 := by
  rw [pointWeight, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  simp only [Finsupp.sum_single_index, sum_highPart, sum_lowPart, center]
  ring

theorem pointWeight_nonneg (q : G.Cone) (hq : 0 ≤ G.center q) (v : BraidGroup n) :
    0 ≤ G.pointWeight q v := by
  classical
  simp only [pointWeight, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun c _ => ?_)
    (Finset.sum_nonneg fun c _ => ?_)) ?_ <;> split_ifs <;>
    first | exact le_rfl | exact G.highPart_nonneg q c | exact G.lowPart_nonneg q c | exact hq

open Classical in
theorem support_pointWeight_mem (q : G.Cone) :
    (G.pointWeight q).support ∪ {1} ∈ (dualComplex n).faces := by
  set δ := dualGarside n with hδ
  have hδM : δ ∈ bandSubmonoid n := dualGarside_mem_bandSubmonoid n
  set t := (G.pointWeight q).support ∪ {1}
  have hcase : ∀ x ∈ t, x = 1 ∨ (∃ c, x = G.high c ∧ G.highPart q c ≠ 0) ∨
      ∃ c, x = G.low c ∧ G.lowPart q c ≠ 0 := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · by_contra hh
      push Not at hh
      refine Finsupp.mem_support_iff.1 hx ?_
      simp only [pointWeight, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_zero fun c _ => ite_eq_right_iff.2 fun e => hh.2.1 c e.symm,
        Finset.sum_eq_zero fun c _ => ite_eq_right_iff.2 fun e => hh.2.2 c e.symm,
        if_neg (Ne.symm hh.1)]
      simp
    · exact .inl (Finset.mem_singleton.1 hx)
  have hqc : ∀ {c}, c ≠ G.bot → (G.highPart q c ≠ 0 ∨ G.lowPart q c ≠ 0) → q.weight c ≠ 0 :=
    fun {c} hb h e => h.elim (fun h => h (G.highPart_eq_zero q e))
      fun h => h (G.lowPart_eq_zero q hb e)
  have hlh : ∀ c d, dualPrefixLE (G.low c) (G.high d) := fun c d =>
    dualPrefixLE_trans (G.low_le_one c) (G.one_le_high d)
  have htot : ∀ x ∈ t, ∀ y ∈ t, dualPrefixLE x y ∨ dualPrefixLE y x := by
    intro x hx y hy
    rcases hcase x hx with rfl | ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩ <;>
      rcases hcase y hy with rfl | ⟨d, rfl, hd⟩ | ⟨d, rfl, hd⟩
    · exact .inl (dualPrefixLE_refl _)
    · exact .inl (G.one_le_high d)
    · exact .inr (G.low_le_one d)
    · exact .inr (G.one_le_high c)
    · rcases eq_or_ne c G.bot with rfl | hcb
      · exact .inl (G.high_le_high.2 (G.bot_le d))
      rcases eq_or_ne d G.bot with rfl | hdb
      · exact .inr (G.high_le_high.2 (G.bot_le c))
      exact (q.chain.total (hqc hcb (.inl hc)) (hqc hdb (.inl hd))).imp G.high_le_high.2
        G.high_le_high.2
    · exact .inr (hlh d c)
    · exact .inl (G.low_le_one c)
    · exact .inl (hlh c d)
    · rcases eq_or_ne c G.bot with rfl | hcb
      · exact .inl (G.low_le_low.2 (G.bot_le d))
      rcases eq_or_ne d G.bot with rfl | hdb
      · exact .inr (G.low_le_low.2 (G.bot_le c))
      exact (q.chain.total (hqc hcb (.inr hc)) (hqc hdb (.inr hd))).imp G.low_le_low.2
        G.low_le_low.2
  have hshift : ∀ y, dualPrefixLE 1 y → dualPrefixLE δ (y * δ) := fun y hy => by
    rw [dualPrefixLE, ← mul_assoc]
    exact DualGarside.dualGarside_inv_conj_mem (DualSimples.one_le_iff.1 hy)
  have hlowδ : ∀ d, G.low d * δ = G.high d := fun d => by simp [low, hδ]
  have hδ' : ∀ x ∈ t, ∀ y ∈ t, dualPrefixLE x (y * δ) := by
    intro x hx y hy
    rcases hcase x hx with rfl | ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩ <;>
      rcases hcase y hy with rfl | ⟨d, rfl, hd⟩ | ⟨d, rfl, hd⟩
    · simpa using DualSimples.one_le_iff.2 hδM
    · exact DualSimples.one_le_iff.2 (mul_mem (DualSimples.one_le_iff.1 (G.one_le_high d)) hδM)
    · rw [hlowδ]
      exact G.one_le_high d
    · simpa using G.high_le_dualGarside c
    · exact dualPrefixLE_trans (G.high_le_dualGarside c) (hshift _ (G.one_le_high d))
    · rw [hlowδ, G.high_le_high]
      exact G.le_of_parts_ne_zero q hc hd
    · simpa using dualPrefixLE_trans (G.low_le_one c) (DualSimples.one_le_iff.2 hδM)
    · exact dualPrefixLE_trans (G.low_le_one c)
        (DualSimples.one_le_iff.2 (mul_mem (DualSimples.one_le_iff.1 (G.one_le_high d)) hδM))
    · rw [hlowδ]
      exact hlh c d
  have h1 : (1 : BraidGroup n) ∈ t := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  obtain ⟨a, ha, hla⟩ := exists_least_of_chain ⟨1, h1⟩ htot
  obtain ⟨b, hb, hlb⟩ := exists_greatest_of_chain ⟨1, h1⟩ htot
  refine ⟨htot, a, ha, b, hb, fun x hx => ⟨hla x hx, hlb x hx⟩, hla b hb, ?_⟩
  have := hδ' b hb a ha
  rwa [dualPrefixLE, show b⁻¹ * (a * δ) = (a⁻¹ * b)⁻¹ * δ by group] at this

open Classical in
/-- The point next to `1` of a point of the cone near enough to the origin, the vertex `1` for
the other points. -/
noncomputable def fromCone (q : G.Cone) : OrthoschemeComplex n :=
  if h : 0 < G.center q then
    { weight := G.pointWeight q
      weight_nonneg := G.pointWeight_nonneg q h.le
      sum_weight := G.sum_pointWeight q
      support_mem := by
        have e : (1 : BraidGroup n) ∈ (G.pointWeight q).support := by
          rw [Finsupp.mem_support_iff, pointWeight_one]
          exact h.ne'
        simpa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 e)] using
          G.support_pointWeight_mem q }
  else Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank 1

theorem weight_fromCone {q : G.Cone} (hq : 0 < G.center q) :
    (G.fromCone q).weight = G.pointWeight q := by
  unfold fromCone
  exact (congrArg (fun p : OrthoschemeComplex n => p.weight) (dif_pos hq)).trans rfl

theorem one_mem_fromCone {q : G.Cone} (hq : 0 < G.center q) :
    (1 : BraidGroup n) ∈ (G.fromCone q).weight.support := by
  rw [weight_fromCone G hq, Finsupp.mem_support_iff, pointWeight_one]
  exact hq.ne'

/-- The cone point of the point next to `1` of `q` is `q`. -/
theorem toCone_fromCone {q : G.Cone} (hq : 0 < G.center q) : G.toCone (G.fromCone q) = q := by
  classical
  refine OrthoschemeCone.ext (funext fun c => ?_)
  rw [G.weight_toCone (G.one_mem_fromCone hq), coneWeight, G.weight_fromCone hq]
  rcases eq_or_ne c G.bot with rfl | hb
  · rw [if_pos rfl, OrthoschemeCone.weight_bot]
  rw [if_neg hb, G.pointWeight_high q hb]
  rcases eq_or_ne c G.top with rfl | ht
  · rw [if_pos rfl, low_top, pointWeight_one, highPart, OrthoschemeCone.upSum_top, sub_self,
      max_self, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ G.top), low_top,
      pointWeight_one,
      Finset.sum_congr rfl fun d hd => G.pointWeight_low q (Finset.mem_erase.1 hd).1]
    have := G.sum_lowPart q
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ G.top), lowPart_top] at this
    linarith [max_zero_sub_max_neg_zero_eq_self (q.weight G.top)]
  · rw [G.pointWeight_low q ht, if_neg ht, highPart, lowPart, if_neg hb, if_neg ht]
    linarith [max_zero_sub_max_neg_zero_eq_self (OrthoschemeCone.upSum c q.weight),
      max_zero_sub_max_neg_zero_eq_self (OrthoschemeCone.upSum c q.weight - q.weight c)]

open Classical in
/-- On an upper set avoiding the bottom the positive part of the weight in the cone is the weight
above `1` there, the negative part the weight below `1` off it. -/
theorem max_coneWeight {p : OrthoschemeComplex n} (hp : (1 : BraidGroup n) ∈ p.weight.support)
    {R : P → Prop} (hb : ¬ R G.bot) (ht : R G.top) (hR : ∀ x y, x ≤ y → R x → R y) :
    max (∑ c, if R c then (G.toCone p).weight c else 0) 0 =
        (∑ c, if R c then p.weight (G.high c) else 0) ∧
      max (-∑ c, if R c then (G.toCone p).weight c else 0) 0 =
        ∑ c, if R c then 0 else p.weight (G.low c) := by
  set A := ∑ c, if R c then p.weight (G.high c) else 0
  set B := ∑ c, if R c then 0 else p.weight (G.low c)
  have e : (∑ c, if R c then (G.toCone p).weight c else 0) = A - B := by
    have e' : ∀ c, (if R c then (G.toCone p).weight c else 0) =
        (if R c then p.weight (G.high c) else 0) - (if R c then 0 else p.weight (G.low c)) +
          p.weight (G.low c) - (if c = G.top then ∑ d, p.weight (G.low d) else 0) := fun c => by
      rw [G.weight_toCone hp]
      by_cases h : R c
      · rw [if_pos h, if_pos h, if_pos h, coneWeight, if_neg fun e => hb (by rwa [← e])]
        ring
      · rw [if_neg h, if_neg h, if_neg h, if_neg fun e => h (by rwa [e])]
        ring
    simp only [e', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have hA : 0 ≤ A := Finset.sum_nonneg fun c _ => by
    split_ifs <;> first | exact p.weight_nonneg _ | exact le_rfl
  have hB : 0 ≤ B := Finset.sum_nonneg fun c _ => by
    split_ifs <;> first | exact p.weight_nonneg _ | exact le_rfl
  rw [e]
  rcases hA.eq_or_lt with hA0 | hA0
  · rw [← hA0, zero_sub, neg_neg, max_eq_right (neg_nonpos.2 hB), max_eq_left hB]
    exact ⟨rfl, rfl⟩
  rcases hB.eq_or_lt with hB0 | hB0
  · rw [← hB0, sub_zero, max_eq_left hA, max_eq_right (neg_nonpos.2 hA)]
    exact ⟨rfl, rfl⟩
  exfalso
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA0.ne'
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB0.ne'
  rw [ne_eq, ite_eq_right_iff, not_forall] at hc
  rw [ne_eq, ite_eq_left_iff, not_forall] at hd
  obtain ⟨hRc, hc⟩ := hc
  obtain ⟨hRd, hd⟩ := hd
  have hcmem := Finsupp.mem_support_iff.2 hc
  have hdmem := Finsupp.mem_support_iff.2 hd
  exact hRd (hR c d (G.le_of_high_mem_of_low_mem p.support_mem hcmem hdmem) hRc)

open Classical in
/-- The weight left at `1` of a cone point of `p` is the weight of `p` there. -/
theorem center_toCone {p : OrthoschemeComplex n} (hp : (1 : BraidGroup n) ∈ p.weight.support) :
    G.center (G.toCone p) = p.weight 1 := by
  rcases eq_or_ne G.bot G.top with h | h
  · have hc : ∀ c, c = G.bot := fun c => le_antisymm (h ▸ G.le_top c) (G.bot_le c)
    have hw : ∀ c, (G.toCone p).weight c = 0 := fun c => by
      rw [hc c]; exact OrthoschemeCone.weight_bot _
    have h1 := G.sum_support_eq hp fun _ => 1
    simp only [mul_one] at h1
    rw [show ∑ v ∈ p.weight.support, p.weight v = 1 from p.sum_weight,
      Finset.sum_eq_single G.bot (fun c _ hne => absurd (hc c) hne) (by simp),
      Finset.sum_eq_single G.bot (fun c _ hne => absurd (hc c) hne) (by simp), high_bot] at h1
    rw [h, low_top] at h1
    simp only [center, hw, Finset.sum_const_zero, neg_zero, max_self, sub_zero]
    linarith
  have e₁ := (G.max_coneWeight hp (R := (G.bot < ·)) (lt_irrefl _) (lt_of_le_of_ne (G.bot_le _) h)
    fun _ _ h h' => h'.trans_le h).1
  have e₂ := (G.max_coneWeight hp (R := (· = G.top)) h rfl
    fun x y hxy hx => le_antisymm (G.le_top y) (hx ▸ hxy)).2
  have htot : (∑ c, if G.bot < c then (G.toCone p).weight c else 0) =
      ∑ c, (G.toCone p).weight c := Finset.sum_congr rfl fun c _ => by
    rcases (G.bot_le c).eq_or_lt with rfl | hc
    · simp [OrthoschemeCone.weight_bot]
    · rw [if_pos hc]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at e₂
  rw [center, ← htot, e₁, e₂]
  have h1 := G.sum_support_eq hp fun _ => 1
  simp only [mul_one] at h1
  rw [show ∑ v ∈ p.weight.support, p.weight v = 1 from p.sum_weight] at h1
  have hA : ∀ c, (if G.bot < c then p.weight (G.high c) else 0) =
      p.weight (G.high c) - if c = G.bot then p.weight 1 else 0 := fun c => by
    rcases (G.bot_le c).eq_or_lt with rfl | hc
    · simp [high_bot]
    · simp [hc, hc.ne']
  have hB : ∀ c, (if c = G.top then 0 else p.weight (G.low c)) =
      p.weight (G.low c) - if c = G.top then p.weight 1 else 0 := fun c => by
    split_ifs with hc
    · simp [hc, low_top]
    · simp
  simp only [hA, hB, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linarith

/-- The point next to `1` of the cone point of `p` is `p`. -/
theorem fromCone_toCone {p : OrthoschemeComplex n} (hp : (1 : BraidGroup n) ∈ p.weight.support) :
    G.fromCone (G.toCone p) = p := by
  classical
  set q := G.toCone p with hq
  have hpos : 0 < G.center q := by
    rw [hq, G.center_toCone hp]
    exact (p.weight_nonneg 1).lt_of_ne (Finsupp.mem_support_iff.1 hp).symm
  refine Geometry.OrthoschemeComplex.Point.ext (Finsupp.ext fun v => ?_)
  rw [G.weight_fromCone hpos]
  by_cases hv : ∃ c, v = G.high c ∨ v = G.low c
  swap
  · rw [Finsupp.notMem_support_iff.1 fun h => hv (G.exists_eq_high_or_low p.support_mem hp h)]
    push Not at hv
    simp only [pointWeight, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_zero fun c _ => if_neg (hv c).1.symm,
      Finset.sum_eq_zero fun c _ => if_neg (hv c).2.symm,
      if_neg fun e => (hv G.bot).1 (by rw [high_bot, e]), add_zero, add_zero]
  by_cases h1 : v = 1
  · rw [h1, pointWeight_one, hq, G.center_toCone hp]
  obtain ⟨c, rfl | rfl⟩ := hv
  · have hb : c ≠ G.bot := fun e => h1 (e ▸ G.high_bot)
    have hlt : G.bot < c := lt_of_le_of_ne (G.bot_le c) hb.symm
    have e₁ := (G.max_coneWeight hp (R := (c ≤ ·)) hlt.not_ge (G.le_top c)
      fun _ _ h h' => h'.trans h).1
    rw [G.pointWeight_high q hb, highPart]
    rcases eq_or_ne c G.top with rfl | ht
    · rw [OrthoschemeCone.upSum_top, sub_self, max_self, sub_zero, ← OrthoschemeCone.upSum_top,
        OrthoschemeCone.upSum, e₁]
      refine (Finset.sum_eq_single G.top (fun d _ hd => if_neg fun hle => hd ?_) (by simp)).trans
        (if_pos le_rfl)
      exact le_antisymm (G.le_top d) hle
    · have e₂ := (G.max_coneWeight hp (R := (c < ·)) hlt.not_gt
        (lt_of_le_of_ne (G.le_top c) ht) fun _ _ h h' => h'.trans_le h).1
      rw [OrthoschemeCone.upSum_sub_eq, OrthoschemeCone.upSum, e₁, e₂, ← Finset.sum_sub_distrib]
      refine (Finset.sum_eq_single c (fun d _ hd => ?_) (by simp)).trans (by simp)
      simp [lt_iff_le_and_ne, hd.symm]
  · have ht : c ≠ G.top := fun e => h1 (e ▸ G.low_top)
    have htl : c < G.top := lt_of_le_of_ne (G.le_top c) ht
    have e₂ := (G.max_coneWeight hp (R := (c < ·)) (G.bot_le c).not_gt
      htl fun _ _ h h' => h'.trans_le h).2
    rw [G.pointWeight_low q ht, lowPart, if_neg ht, add_zero, OrthoschemeCone.upSum_sub_eq, e₂]
    rcases (G.bot_le c).eq_or_lt with rfl | hlt
    · rw [if_pos rfl, OrthoschemeCone.upSum_bot, sub_add_cancel]
      refine (Finset.sum_eq_single G.bot (fun d _ hd => if_pos ?_) (by simp)).trans
        (if_neg (lt_irrefl _))
      exact (G.bot_le d).lt_of_ne hd.symm
    · have e₁ := (G.max_coneWeight hp (R := (c ≤ ·)) hlt.not_ge (G.le_top c)
        fun _ _ h h' => h'.trans h).2
      rw [if_neg hlt.ne', add_zero, OrthoschemeCone.upSum, e₁, ← Finset.sum_sub_distrib]
      refine (Finset.sum_eq_single c (fun d _ hd => ?_) (by simp)).trans (by simp)
      simp [lt_iff_le_and_ne, hd.symm]

end DualChart

end Braid
