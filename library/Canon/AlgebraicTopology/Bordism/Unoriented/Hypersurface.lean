import Canon.AlgebraicTopology.Bordism.Unoriented.GradedCupPow
import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.AlgebraicTopology.Bordism.Unoriented.GeneratorClass
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open Set Topology
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace FinRealProjectiveSpace

variable {n m : ℕ}

/-- The hypersurface `H_{n,m} ⊆ RPⁿ × RPᵐ` (`m < n`) of the pairs `([x], [y])` with
`x₀y₀ + ⋯ + xₘyₘ = 0`; the equation is homogeneous in `x` and in `y`, so it is read on the
representatives `rep`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def hypersurface (n m : ℕ) (h : m < n) :
    Set (FinRealProjectiveSpace n × FinRealProjectiveSpace m) :=
  {p | ∑ j : Fin (m + 1),
    Projectivization.rep (K := ℝ) p.1 (Fin.castLE (Nat.succ_le_succ h.le) j) *
      Projectivization.rep (K := ℝ) p.2 j = 0}

/-- A representative of `[v]` is a nonzero multiple of `v`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem exists_rep_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) (hv : v ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ Projectivization.rep (Projectivization.mk ℝ v hv) = a • v := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _
    (Projectivization.rep_nonzero (Projectivization.mk ℝ v hv)) hv).1
      (Projectivization.mk_rep (Projectivization.mk ℝ v hv))
  refine ⟨a, fun h0 => Projectivization.rep_nonzero (Projectivization.mk ℝ v hv) ?_, ha.symm⟩
  rw [← ha, h0, zero_smul]

/-- `([v], [w]) ∈ H_{n,m}` iff `v₀w₀ + ⋯ + vₘwₘ = 0`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem mk_mem_hypersurface (h : m < n) (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (hw : w ≠ 0) :
    ((Projectivization.mk ℝ v hv, Projectivization.mk ℝ w hw) :
        FinRealProjectiveSpace n × FinRealProjectiveSpace m) ∈ hypersurface n m h ↔
      ∑ j : Fin (m + 1), v (Fin.castLE (Nat.succ_le_succ h.le) j) * w j = 0 := by
  obtain ⟨a, ha, ea⟩ := exists_rep_eq_smul v hv
  obtain ⟨b, hb, eb⟩ := exists_rep_eq_smul w hw
  show ∑ j : Fin (m + 1), _ = 0 ↔ _
  rw [ea, eb]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have e : ∀ j : Fin (m + 1), a * v (Fin.castLE (Nat.succ_le_succ h.le) j) * (b * w j) =
      (a * b) * (v (Fin.castLE (Nat.succ_le_succ h.le) j) * w j) := fun j => by ring
  simp only [e, ← Finset.mul_sum, mul_eq_zero, ha, hb, or_self, false_or]

/-- The ratio `[v] ↦ vᵢ / vₗ`, a function on `RPⁿ`, continuous on `Uₗ = {vₗ ≠ 0}`. Off `Uₗ` it
is `0`, Lean's `x / 0`, a value that no statement uses.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def ratio (l i : Fin (n + 1)) : FinRealProjectiveSpace n → ℝ :=
  Projectivization.lift (fun v : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} => v.1 i / v.1 l)
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t (h : a = t • b)
      have ht : t ≠ 0 := by rintro rfl; exact ha (by rw [h, zero_smul])
      simp only [h, PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht])

/-- `vᵢ / vₗ` is the ratio of `[v]`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem ratio_mk (l i : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) :
    ratio l i (Projectivization.mk ℝ v hv : FinRealProjectiveSpace n) = v i / v l :=
  rfl

/-- The ratio of `p` read on its representative.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem ratio_eq_rep (l i : Fin (n + 1)) (p : FinRealProjectiveSpace n) :
    ratio l i p = Projectivization.rep (K := ℝ) p i / Projectivization.rep (K := ℝ) p l := by
  conv_lhs => rw [← Projectivization.mk_rep (K := ℝ) p]
  rfl

/-- `p ∈ Uₗ` iff the `l`-th entry of its representative is not `0`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem mem_affineDomain_iff_rep {l : Fin (n + 1)} (p : FinRealProjectiveSpace n) :
    p ∈ affineDomain n l ↔ Projectivization.rep (K := ℝ) p l ≠ 0 := by
  conv_lhs => rw [← Projectivization.mk_rep (K := ℝ) p]
  rfl

/-- The ratio `[v] ↦ vᵢ / vₗ` is continuous on `Uₗ`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem continuousOn_ratio (l i : Fin (n + 1)) : ContinuousOn (ratio l i) (affineDomain n l) := by
  rw [(isQuotientMap_mk n).continuousOn_isOpen_iff (isOpen_affineDomain l)]
  exact ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).continuousOn.div
    ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).continuousOn fun v hv => hv

/-- The index of a chart of `H_{n,m}`: a pair `(l, k)`, `l ≤ n`, `k ≤ m`, with `l ≠ k`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
abbrev ChartIndex (h : m < n) : Type :=
  {lk : Fin (n + 1) × Fin (m + 1) // lk.1 ≠ Fin.castLE (Nat.succ_le_succ h.le) lk.2}

/-- The coordinates of the chart `(l, k)`: the indices `i ≤ n`, `i ≠ l, k` (for `xᵢ / xₗ`) and
`j ≤ m`, `j ≠ k` (for `yⱼ / y_k`).

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
abbrev CoordIndex {h : m < n} (c : ChartIndex h) : Type :=
  {i : Fin (n + 1) // i ≠ c.1.1 ∧ i ≠ Fin.castLE (Nat.succ_le_succ h.le) c.1.2} ⊕
    {j : Fin (m + 1) // j ≠ c.1.2}

/-- A chart has `(n − 1) + m = n + m − 1` coordinates.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem card_coordIndex {h : m < n} (c : ChartIndex h) :
    Fintype.card (CoordIndex c) = n + m - 1 := by
  have h1 : Fintype.card
      {i : Fin (n + 1) // i ≠ c.1.1 ∧ i ≠ Fin.castLE (Nat.succ_le_succ h.le) c.1.2} = n - 1 := by
    rw [Fintype.card_subtype]
    have e : (Finset.univ.filter fun i : Fin (n + 1) =>
        i ≠ c.1.1 ∧ i ≠ Fin.castLE (Nat.succ_le_succ h.le) c.1.2) =
        (Finset.univ.erase c.1.1).erase (Fin.castLE (Nat.succ_le_succ h.le) c.1.2) := by
      ext i
      simp [and_comm]
    rw [e, Finset.card_erase_of_mem (by simpa using c.2.symm),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have h2 : Fintype.card {j : Fin (m + 1) // j ≠ c.1.2} = m := by
    simp [Fintype.card_subtype_compl]
  rw [Fintype.card_sum, h1, h2]
  omega

/-- An enumeration of the coordinates of the chart `(l, k)` by `Fin (n + m − 1)`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def coordEquiv {h : m < n} (c : ChartIndex h) : CoordIndex c ≃ Fin (n + m - 1) :=
  Fintype.equivFinOfCardEq (card_coordIndex c)

/-- The point `y ∈ ℝᵐ⁺¹` of the chart `(l, k)` at `z`: `y_k = 1`, `yⱼ = z` at `j`'s coordinate.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def yLift {h : m < n} (c : ChartIndex h) (z : EuclideanSpace ℝ (Fin (n + m - 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun j => if hj : j = c.1.2 then 1 else z (coordEquiv c (Sum.inr ⟨j, hj⟩))

/-- The free entries of `x` in the chart `(l, k)` at `z`: `xₗ = 1`, `0` at `k`, and `z` at the
coordinate of every other `i`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def xFree {h : m < n} (c : ChartIndex h) (z : EuclideanSpace ℝ (Fin (n + m - 1)))
    (i : Fin (n + 1)) : ℝ :=
  if hl : i = c.1.1 then 1 else
    if hk : i = Fin.castLE (Nat.succ_le_succ h.le) c.1.2 then 0 else
      z (coordEquiv c (Sum.inl ⟨i, hl, hk⟩))

/-- The point `x ∈ ℝⁿ⁺¹` of the chart `(l, k)` at `z`: the free entries, and at `k` the solution
`x_k = −Σ_{j ≠ k} xⱼyⱼ` of the equation.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def xLift {h : m < n} (c : ChartIndex h) (z : EuclideanSpace ℝ (Fin (n + m - 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => xFree c z i -
    if i = Fin.castLE (Nat.succ_le_succ h.le) c.1.2 then
      ∑ j : Fin (m + 1), xFree c z (Fin.castLE (Nat.succ_le_succ h.le) j) * yLift c z j
    else 0

/-- `y_k = 1` in the chart `(l, k)`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
@[simp] theorem yLift_apply_self {h : m < n} (c : ChartIndex h)
    (z : EuclideanSpace ℝ (Fin (n + m - 1))) : yLift c z c.1.2 = 1 := by
  simp [yLift]

/-- `xₗ = 1` in the chart `(l, k)`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
@[simp] theorem xLift_apply_self {h : m < n} (c : ChartIndex h)
    (z : EuclideanSpace ℝ (Fin (n + m - 1))) : xLift c z c.1.1 = 1 := by
  simp [xLift, xFree, c.2]

/-- The point of the chart `(l, k)` at `z` satisfies `x₀y₀ + ⋯ + xₘyₘ = 0`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem sum_xLift_mul_yLift {h : m < n} (c : ChartIndex h)
    (z : EuclideanSpace ℝ (Fin (n + m - 1))) :
    ∑ j : Fin (m + 1), xLift c z (Fin.castLE (Nat.succ_le_succ h.le) j) * yLift c z j = 0 := by
  simp only [xLift, PiLp.toLp_apply, sub_mul, Finset.sum_sub_distrib, Fin.castLE_inj, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, yLift_apply_self, mul_one, sub_self]

/-- The entries of the chart `(l, k)`'s points are `C^∞` in `z`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiff_yLift_apply {h : m < n} (c : ChartIndex h) (j : Fin (m + 1)) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + m - 1)) => yLift c z j := by
  by_cases hj : j = c.1.2
  · simp only [yLift, PiLp.toLp_apply, hj, dite_true]
    exact contDiff_const
  · simp only [yLift, PiLp.toLp_apply, hj, dite_false]
    exact contDiff_piLp_apply 2

/-- The free entries of `x` are `C^∞` in `z`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiff_xFree {h : m < n} (c : ChartIndex h) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + m - 1)) => xFree c z i := by
  unfold xFree
  split_ifs
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_piLp_apply 2

/-- The entries of `x` are `C^∞` (polynomial) in `z`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiff_xLift_apply {h : m < n} (c : ChartIndex h) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + m - 1)) => xLift c z i := by
  simp only [xLift, PiLp.toLp_apply]
  refine (contDiff_xFree c i).sub ?_
  split_ifs
  · exact ContDiff.sum fun j _ => (contDiff_xFree c _).mul (contDiff_yLift_apply c j)
  · exact contDiff_const

/-- `z ↦ x` is `C^∞` in the chart `(l, k)`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiff_xLift {h : m < n} (c : ChartIndex h) : ContDiff ℝ ∞ (xLift c) :=
  contDiff_piLp' 2 fun i => contDiff_xLift_apply c i

/-- `z ↦ y` is `C^∞` in the chart `(l, k)`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiff_yLift {h : m < n} (c : ChartIndex h) : ContDiff ℝ ∞ (yLift c) :=
  contDiff_piLp' 2 fun j => contDiff_yLift_apply c j

/-- `x ≠ 0` in the chart `(l, k)` (`xₗ = 1`).

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem xLift_ne_zero {h : m < n} (c : ChartIndex h) (z : EuclideanSpace ℝ (Fin (n + m - 1))) :
    xLift c z ≠ 0 := fun h0 => by
  have := xLift_apply_self c z
  rw [h0] at this
  exact zero_ne_one this

/-- `y ≠ 0` in the chart `(l, k)` (`y_k = 1`).

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem yLift_ne_zero {h : m < n} (c : ChartIndex h) (z : EuclideanSpace ℝ (Fin (n + m - 1))) :
    yLift c z ≠ 0 := fun h0 => by
  have := yLift_apply_self c z
  rw [h0] at this
  exact zero_ne_one this

/-- The domain `{xₗ ≠ 0, y_k ≠ 0}` of the chart `(l, k)` in `H_{n,m}`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def chartSource {h : m < n} (c : ChartIndex h) : Set (hypersurface n m h) :=
  {p | p.1.1 ∈ affineDomain n c.1.1 ∧ p.1.2 ∈ affineDomain m c.1.2}

/-- The domain of a chart is open in `H_{n,m}`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem isOpen_chartSource {h : m < n} (c : ChartIndex h) : IsOpen (chartSource c) :=
  ((isOpen_affineDomain _).preimage (continuous_fst.comp continuous_subtype_val)).inter
    ((isOpen_affineDomain _).preimage (continuous_snd.comp continuous_subtype_val))

/-- The coordinates `(xᵢ / xₗ)_{i ≠ l, k}`, `(yⱼ / y_k)_{j ≠ k}` of the chart `(l, k)`, enumerated
by `coordEquiv`. Off the chart's domain they are junk (Lean's `x / 0 = 0`), used by no statement.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def chartCoord {h : m < n} (c : ChartIndex h) (p : hypersurface n m h) :
    EuclideanSpace ℝ (Fin (n + m - 1)) :=
  WithLp.toLp 2 fun t => Sum.elim (fun i => ratio c.1.1 i.1 p.1.1) (fun j => ratio c.1.2 j.1 p.1.2)
    ((coordEquiv c).symm t)

/-- The inverse of the chart `(l, k)`: `z ↦ ([x], [y])` with `xₗ = y_k = 1`, the other free
entries read off `z`, and `x_k = −Σ_{j ≠ k} xⱼyⱼ`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def chartInv {h : m < n} (c : ChartIndex h) (z : EuclideanSpace ℝ (Fin (n + m - 1))) :
    hypersurface n m h :=
  ⟨(Projectivization.mk ℝ (xLift c z) (xLift_ne_zero c z),
    Projectivization.mk ℝ (yLift c z) (yLift_ne_zero c z)),
    (mk_mem_hypersurface h _ _ _ _).2 (sum_xLift_mul_yLift c z)⟩

/-- The chart's coordinates of the point at `z` are `z`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem chartCoord_chartInv {h : m < n} (c : ChartIndex h)
    (z : EuclideanSpace ℝ (Fin (n + m - 1))) : chartCoord c (chartInv c z) = z := by
  ext t
  obtain ⟨u, rfl⟩ := (coordEquiv c).surjective t
  simp only [chartCoord, chartInv, PiLp.toLp_apply, Equiv.symm_apply_apply]
  rcases u with ⟨i, hil, hik⟩ | ⟨j, hj⟩
  · simp only [Sum.elim_inl, ratio_mk, xLift_apply_self, div_one]
    simp [xLift, xFree, hil, hik]
  · simp only [Sum.elim_inr, ratio_mk, yLift_apply_self, div_one]
    simp [yLift, hj]

/-- On the chart's domain, the inverse chart undoes the coordinates.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem chartInv_chartCoord {h : m < n} {c : ChartIndex h} {p : hypersurface n m h}
    (hp : p ∈ chartSource c) : chartInv c (chartCoord c p) = p := by
  obtain ⟨hl, hk⟩ := hp
  rw [mem_affineDomain_iff_rep] at hl hk
  have hH : ∑ j : Fin (m + 1),
      Projectivization.rep (K := ℝ) p.1.1 (Fin.castLE (Nat.succ_le_succ h.le) j) *
        Projectivization.rep (K := ℝ) p.1.2 j = 0 := p.2
  have hcoord : ∀ u, chartCoord c p (coordEquiv c u) = Sum.elim
      (fun i => Projectivization.rep (K := ℝ) p.1.1 i.1 /
        Projectivization.rep (K := ℝ) p.1.1 c.1.1)
      (fun j => Projectivization.rep (K := ℝ) p.1.2 j.1 /
        Projectivization.rep (K := ℝ) p.1.2 c.1.2) u := by
    intro u
    simp only [chartCoord, PiLp.toLp_apply, Equiv.symm_apply_apply]
    rcases u with i | j
    · exact ratio_eq_rep _ _ _
    · exact ratio_eq_rep _ _ _
  have hy : yLift c (chartCoord c p) =
      (Projectivization.rep (K := ℝ) p.1.2 c.1.2)⁻¹ • Projectivization.rep (K := ℝ) p.1.2 := by
    ext j
    by_cases hj : j = c.1.2
    · subst hj
      simp [inv_mul_cancel₀ hk]
    · simp [yLift, hj, hcoord, div_eq_inv_mul]
  have hx0 : ∀ i, xFree c (chartCoord c p) i =
      if i = Fin.castLE (Nat.succ_le_succ h.le) c.1.2 then 0 else
        Projectivization.rep (K := ℝ) p.1.1 i / Projectivization.rep (K := ℝ) p.1.1 c.1.1 := by
    intro i
    by_cases hil : i = c.1.1
    · subst hil
      simp [xFree, c.2, div_self hl]
    · by_cases hik : i = Fin.castLE (Nat.succ_le_succ h.le) c.1.2
      · simp [xFree, hik, c.2.symm]
      · simp [xFree, hil, hik, hcoord]
  have hx : xLift c (chartCoord c p) =
      (Projectivization.rep (K := ℝ) p.1.1 c.1.1)⁻¹ • Projectivization.rep (K := ℝ) p.1.1 := by
    ext i
    simp only [xLift, PiLp.toLp_apply, hx0, hy, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i = Fin.castLE (Nat.succ_le_succ h.le) c.1.2
    · subst hi
      simp only [if_true, Fin.castLE_inj]
      have e : ∀ j : Fin (m + 1),
          (if j = c.1.2 then (0 : ℝ) else
            Projectivization.rep (K := ℝ) p.1.1 (Fin.castLE (Nat.succ_le_succ h.le) j) /
              Projectivization.rep (K := ℝ) p.1.1 c.1.1) *
            ((Projectivization.rep (K := ℝ) p.1.2 c.1.2)⁻¹ *
              Projectivization.rep (K := ℝ) p.1.2 j) =
          ((Projectivization.rep (K := ℝ) p.1.1 c.1.1)⁻¹ *
              (Projectivization.rep (K := ℝ) p.1.2 c.1.2)⁻¹) *
            (Projectivization.rep (K := ℝ) p.1.1 (Fin.castLE (Nat.succ_le_succ h.le) j) *
              Projectivization.rep (K := ℝ) p.1.2 j) -
          if j = c.1.2 then ((Projectivization.rep (K := ℝ) p.1.1 c.1.1)⁻¹ *
              (Projectivization.rep (K := ℝ) p.1.2 c.1.2)⁻¹) *
            (Projectivization.rep (K := ℝ) p.1.1 (Fin.castLE (Nat.succ_le_succ h.le) j) *
              Projectivization.rep (K := ℝ) p.1.2 j) else 0 := by
        intro j
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.mul_sum, hH,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      field_simp
      ring
    · simp [hi, div_eq_inv_mul]
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · show Projectivization.mk ℝ (xLift c (chartCoord c p)) _ = p.1.1
    conv_rhs => rw [← Projectivization.mk_rep (K := ℝ) p.1.1]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, hx.symm⟩
  · show Projectivization.mk ℝ (yLift c (chartCoord c p)) _ = p.1.2
    conv_rhs => rw [← Projectivization.mk_rep (K := ℝ) p.1.2]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, hy.symm⟩

/-- The chart's coordinates are continuous on its domain.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem continuousOn_chartCoord {h : m < n} (c : ChartIndex h) :
    ContinuousOn (chartCoord c) (chartSource c) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun t => ?_)
  generalize (coordEquiv c).symm t = u
  rcases u with i | j
  · exact (continuousOn_ratio _ _).comp (continuous_fst.comp continuous_subtype_val).continuousOn
      fun p hp => hp.1
  · exact (continuousOn_ratio _ _).comp (continuous_snd.comp continuous_subtype_val).continuousOn
      fun p hp => hp.2

/-- The inverse chart is continuous.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem continuous_chartInv {h : m < n} (c : ChartIndex h) : Continuous (chartInv c) :=
  Continuous.subtype_mk
    (((isQuotientMap_mk n).continuous.comp
      ((contDiff_xLift c).continuous.subtype_mk (xLift_ne_zero c))).prodMk
      ((isQuotientMap_mk m).continuous.comp
        ((contDiff_yLift c).continuous.subtype_mk (yLift_ne_zero c)))) _

/-- The chart `(l, k)` of `H_{n,m}`: a homeomorphism of the open set `{xₗ ≠ 0, y_k ≠ 0}` onto
`ℝⁿ⁺ᵐ⁻¹`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def chart {h : m < n} (c : ChartIndex h) :
    OpenPartialHomeomorph (hypersurface n m h) (EuclideanSpace ℝ (Fin (n + m - 1))) where
  toFun := chartCoord c
  invFun := chartInv c
  source := chartSource c
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := by
    refine ⟨?_, ?_⟩
    · show xLift c z c.1.1 ≠ 0
      simp
    · show yLift c z c.1.2 ≠ 0
      simp
  left_inv' _ hp := chartInv_chartCoord hp
  right_inv' z _ := chartCoord_chartInv c z
  open_source := isOpen_chartSource c
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_chartCoord c
  continuousOn_invFun := (continuous_chartInv c).continuousOn

/-- The chart domains cover `H_{n,m}`: for a point with `y_k ≠ 0`, some `xₗ ≠ 0` with `l ≠ k`,
since otherwise the equation reads `x_k y_k = 0` and `x = 0`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem exists_mem_chartSource {h : m < n} (p : hypersurface n m h) :
    ∃ c : ChartIndex h, p ∈ chartSource c := by
  obtain ⟨k, hk⟩ : ∃ k, Projectivization.rep (K := ℝ) p.1.2 k ≠ 0 := by
    by_contra h0
    push Not at h0
    exact Projectivization.rep_nonzero p.1.2 (by ext j; exact h0 j)
  obtain ⟨l, hlk, hl⟩ : ∃ l, l ≠ Fin.castLE (Nat.succ_le_succ h.le) k ∧
      Projectivization.rep (K := ℝ) p.1.1 l ≠ 0 := by
    by_contra h0
    push Not at h0
    have hH : ∑ j : Fin (m + 1),
        Projectivization.rep (K := ℝ) p.1.1 (Fin.castLE (Nat.succ_le_succ h.le) j) *
          Projectivization.rep (K := ℝ) p.1.2 j = 0 := p.2
    rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [h0 _ fun e => hj (Fin.castLE_injective _ e), zero_mul]) (by simp)] at hH
    have hK := (mul_eq_zero.1 hH).resolve_right hk
    apply Projectivization.rep_nonzero p.1.1
    ext i
    by_cases hi : i = Fin.castLE (Nat.succ_le_succ h.le) k
    · rw [hi]
      exact hK
    · exact h0 i hi
  exact ⟨⟨(l, k), hlk⟩, (mem_affineDomain_iff_rep _).2 hl, (mem_affineDomain_iff_rep _).2 hk⟩

/-- `H_{n,m}` is a charted space over `ℝⁿ⁺ᵐ⁻¹`: its atlas is the charts `(l, k)`, `l ≠ k`, and the
chart at `p` is one whose domain holds `p`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
instance instChartedSpaceHypersurface (h : m < n) :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + m - 1))) (hypersurface n m h) where
  atlas := range chart
  chartAt p := chart (Classical.choose (exists_mem_chartSource p))
  mem_chart_source p := Classical.choose_spec (exists_mem_chartSource p)
  chart_mem_atlas _ := mem_range_self _

/-- The transition from the chart `(l, k)` to the chart `(l', k')` is
`z ↦ ((xᵢ / x_{l'})_{i ≠ l', k'}, (yⱼ / y_{k'})_{j ≠ k'})` of the point `(x, y)` at `z`: rational
with non-vanishing denominators on its domain, so `C^∞`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiffOn_chartCoord_comp_chartInv {h : m < n} (c c' : ChartIndex h) :
    ContDiffOn ℝ ∞ (chartCoord c' ∘ chartInv c) {z | chartInv c z ∈ chartSource c'} := by
  have e : chartCoord c' ∘ chartInv c = fun z => WithLp.toLp 2 fun t => Sum.elim
      (fun i => xLift c z i.1 / xLift c z c'.1.1) (fun j => yLift c z j.1 / yLift c z c'.1.2)
      ((coordEquiv c').symm t) := rfl
  rw [e]
  refine contDiffOn_piLp' 2 fun t => ?_
  simp only
  generalize (coordEquiv c').symm t = u
  rcases u with i | j
  · exact (contDiff_xLift_apply c _).contDiffOn.div (contDiff_xLift_apply c _).contDiffOn
      fun z hz => hz.1
  · exact (contDiff_yLift_apply c _).contDiffOn.div (contDiff_yLift_apply c _).contDiffOn
      fun z hz => hz.2

/-- `H_{n,m}` is a smooth (`C^∞`) manifold of dimension `n + m − 1`, without boundary: its chart
transitions are `C^∞`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
instance instIsManifoldHypersurface (h : m < n) :
    IsManifold (𝓡 (n + m - 1)) ∞ (hypersurface n m h) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
  refine (contDiffOn_chartCoord_comp_chartInv c c').mono ?_
  rintro z ⟨⟨-, hz⟩, -⟩
  exact hz

/-- `H_{n,m}` is compact: it is the image of the compact set `{(x, y) ∈ Sⁿ × Sᵐ | Σ xⱼyⱼ = 0}`
under `proj × proj`, as May writes it (`x ∈ Sⁿ`, `[x]` its image in `RPⁿ`).

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem isCompact_hypersurface (h : m < n) : IsCompact (hypersurface n m h) := by
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    {q | ∑ j : Fin (m + 1),
      (q.1 : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castLE (Nat.succ_le_succ h.le) j) *
        (q.2 : EuclideanSpace ℝ (Fin (m + 1))) j = 0}
  have hS : IsClosed S := isClosed_eq (continuous_finsetSum _ fun j _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) _).comp
      (continuous_subtype_val.comp continuous_fst)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) j).comp
        (continuous_subtype_val.comp continuous_snd)))
    continuous_const
  have e : hypersurface n m h = (fun q => (proj n q.1, proj m q.2)) '' S := by
    ext ⟨P, Q⟩
    constructor
    · intro hp
      obtain ⟨x, rfl⟩ := surjective_proj n P
      obtain ⟨y, rfl⟩ := surjective_proj m Q
      exact ⟨(x, y), (mk_mem_hypersurface h _ _ _ _).1 hp, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, he⟩
      rw [← he]
      exact (mk_mem_hypersurface h _ _ _ _).2 hxy
  rw [e]
  exact hS.isCompact.image
    (((continuous_proj n).comp continuous_fst).prodMk ((continuous_proj m).comp continuous_snd))

/-- `H_{n,m}` is a compact space.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
instance instCompactSpaceHypersurface (h : m < n) : CompactSpace (hypersurface n m h) :=
  isCompact_iff_compactSpace.1 (isCompact_hypersurface h)

/-- `H_{n,m}` is Hausdorff, a subspace of the Hausdorff `RPⁿ × RPᵐ`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
instance instT2SpaceHypersurface (h : m < n) : T2Space (hypersurface n m h) :=
  inferInstance

/-- `H_{n,m}` as a closed smooth `(n + m − 1)`-manifold over a point: the compact Hausdorff `C^∞`
manifold `hypersurface n m h` without boundary, with the constant map to `PUnit`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def hypersurfaceSingularManifold (n m : ℕ) (h : m < n) :
    SingularManifold.{0} PUnit.{1} ∞ (𝓡 (n + m - 1)) where
  M := hypersurface n m h
  f _ := PUnit.unit
  hf := continuous_const

/-- `([v], [w]) ∈ H_{n,m}` (the library's `realHypersurface`, on `ℙ ℝ (Fin (n + 1) → ℝ)`) iff
`v₀w₀ + ⋯ + vₘwₘ = 0`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem projectivizationMk_mem_realHypersurface (h : m < n) (v : Fin (n + 1) → ℝ) (hv : v ≠ 0)
    (w : Fin (m + 1) → ℝ) (hw : w ≠ 0) :
    (Projectivization.mk ℝ v hv, Projectivization.mk ℝ w hw) ∈
        Projectivization.realHypersurface n m h ↔
      ∑ j : Fin (m + 1), v (Fin.castLE (Nat.succ_le_succ h.le) j) * w j = 0 := by
  obtain ⟨a, ha, ea⟩ := FinRealProjectiveSpace.exists_rep_eq_smul v hv
  obtain ⟨b, hb, eb⟩ := FinRealProjectiveSpace.exists_rep_eq_smul w hw
  show ∑ j : Fin (m + 1), _ = 0 ↔ _
  rw [ea, eb]
  simp only [Pi.smul_apply, smul_eq_mul]
  have e : ∀ j : Fin (m + 1), a * v (Fin.castLE (Nat.succ_le_succ h.le) j) * (b * w j) =
      (a * b) * (v (Fin.castLE (Nat.succ_le_succ h.le) j) * w j) := fun j => by ring
  simp only [e, ← Finset.mul_sum, mul_eq_zero, ha, hb, or_self, false_or]

/-- `H_{n,m} ⊆ RPⁿ × RPᵐ` is homeomorphic to the library's `realHypersurface n m h` in
`ℙ ℝ (Fin (n + 1) → ℝ) × ℙ ℝ (Fin (m + 1) → ℝ)`, along `homeomorphPi n × homeomorphPi m`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def homeomorphRealHypersurface (h : m < n) :
    hypersurface n m h ≃ₜ Projectivization.realHypersurface n m h :=
  ((homeomorphPi n).prodCongr (homeomorphPi m)).subtype fun x => by
    obtain ⟨P, Q⟩ := x
    induction P using Projectivization.ind with
    | h v hv =>
    induction Q using Projectivization.ind with
    | h w hw =>
    exact (mk_mem_hypersurface h v hv w hw).trans
      (projectivizationMk_mem_realHypersurface h (WithLp.ofLp v)
        (fun h0 => hv (congrArg (WithLp.toLp 2) h0)) (WithLp.ofLp w)
        (fun h0 => hw (congrArg (WithLp.toLp 2) h0))).symm

end FinRealProjectiveSpace

namespace UnorientedCobordismRing

/-- The class `[H_{n,m}] ∈ 𝔑_*` of the hypersurface `H_{n,m} ⊆ RPⁿ × RPᵐ` (`m < n`), the closed
smooth manifold `FinRealProjectiveSpace.hypersurfaceSingularManifold n m h`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
noncomputable def hypersurfaceClass (n m : ℕ) (h : m < n) : UnorientedCobordismRing.{0} :=
  @UnorientedCobordismRing.mk _ (FinRealProjectiveSpace.hypersurfaceSingularManifold n m h)
    (FinRealProjectiveSpace.instT2SpaceHypersurface h)

/-- `[H_{n,m}]` lies in degree `n + m − 1`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem hypersurfaceClass_mem_range_toRing {n m : ℕ} (h : m < n) :
    hypersurfaceClass n m h ∈ Set.range (UnorientedCobordismGroup.toRing.{0} (n + m - 1)) :=
  have : T2Space (FinRealProjectiveSpace.hypersurfaceSingularManifold n m h).M :=
    FinRealProjectiveSpace.instT2SpaceHypersurface h
  ⟨UnorientedBordismGroup.mk (FinRealProjectiveSpace.hypersurfaceSingularManifold n m h), rfl⟩

/-- Every `i` is `2^{p+1}q + 2^p − 1` with `p = v₂(i + 1)` and `q = ⌊(i + 1) / 2^{p+1}⌋`: May's
`i = 2^p(2q + 1) − 1 = 2^{p+1}q + 2^p − 1`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem two_pow_succ_mul_add_two_pow (i : ℕ) :
    2 ^ (padicValNat 2 (i + 1) + 1) * ((i + 1) / 2 ^ (padicValNat 2 (i + 1) + 1)) +
      2 ^ padicValNat 2 (i + 1) = i + 1 := by
  obtain ⟨r, hr⟩ : 2 ^ padicValNat 2 (i + 1) ∣ i + 1 := pow_padicValNat_dvd
  have hodd : ¬ 2 ∣ r := by
    rintro ⟨s, rfl⟩
    exact pow_succ_padicValNat_not_dvd (p := 2) (Nat.succ_ne_zero i)
      ⟨s, by rw [pow_succ, mul_assoc]; exact hr⟩
  obtain ⟨s, hs⟩ : ∃ s, r = 2 * s + 1 := ⟨r / 2, by omega⟩
  generalize padicValNat 2 (i + 1) = a at hr ⊢
  have h2 : 0 < 2 ^ a := by positivity
  have hq : (i + 1) / 2 ^ (a + 1) = s := by
    apply Nat.div_eq_of_lt_le
    · rw [hr, hs, pow_succ]
      nlinarith
    · rw [hr, hs, pow_succ]
      nlinarith
  rw [hq, pow_succ, hr, hs]
  ring

/-- For `q ≥ 1`, `2^p < 2^{p+1}q`: May's `H_{2^{p+1}q, 2^p}` has `m < n`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem two_pow_lt_two_pow_succ_mul {p q : ℕ} (hq : 0 < q) : 2 ^ p < 2 ^ (p + 1) * q := by
  have : 0 < 2 ^ p := by positivity
  rw [pow_succ]
  nlinarith

/-- Thom's generator `uᵢ ∈ 𝔑ᵢ` in every degree `i`, as May takes it: `u₂ⱼ = [ℝP²ʲ]` in even degree
(`evenGeneratorClass`), and `uᵢ = [H_{2^{p+1}q, 2^p}]` for odd `i = 2^p(2q + 1) − 1` with
`q ≥ 1`. In odd degrees `i = 2^r − 1` there is no generator and the value is `0`; at `i = 0` it is
`[ℝP⁰] = 1`, which is no generator: both are conventions, as in `unorientedGenerator`.
The library's `unorientedGenerator i` is a topological space only; no smooth structure or class
in `𝔑_*` is constructed there; `ℝP⁰` at `i = 0` is a convention. The class is this one.
Not shown: that the `uᵢ` are non-zero or generate `𝔑_*` (Thom's theorem).
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
noncomputable def generatorClass (i : ℕ) : UnorientedCobordismRing.{0} :=
  if Even i then evenGeneratorClass (i / 2) else
    if hq : 0 < (i + 1) / 2 ^ (padicValNat 2 (i + 1) + 1) then
      hypersurfaceClass
        (2 ^ (padicValNat 2 (i + 1) + 1) * ((i + 1) / 2 ^ (padicValNat 2 (i + 1) + 1)))
        (2 ^ padicValNat 2 (i + 1)) (two_pow_lt_two_pow_succ_mul hq)
    else 0

/-- The tie in even degree: `u₂ⱼ` is `evenGeneratorClass j = [ℝP²ʲ]`.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem generatorClass_two_mul (j : ℕ) : generatorClass (2 * j) = evenGeneratorClass j := by
  rw [generatorClass, if_pos (even_two_mul j), Nat.mul_div_cancel_left j two_pos]

/-- `uᵢ` lies in degree `i`.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem generatorClass_mem_range_toRing (i : ℕ) :
    generatorClass i ∈ Set.range (UnorientedCobordismGroup.toRing.{0} i) := by
  unfold generatorClass
  split_ifs with he hq
  · have hi : 2 * (i / 2) = i := Nat.two_mul_div_two_of_even he
    have := evenGeneratorClass_mem_range_toRing (i / 2)
    rwa [hi] at this
  · have := hypersurfaceClass_mem_range_toRing
      (two_pow_lt_two_pow_succ_mul (p := padicValNat 2 (i + 1)) hq)
    have hi := two_pow_succ_mul_add_two_pow i
    rwa [show 2 ^ (padicValNat 2 (i + 1) + 1) * ((i + 1) / 2 ^ (padicValNat 2 (i + 1) + 1)) +
      2 ^ padicValNat 2 (i + 1) - 1 = i by omega] at this
  · exact ⟨0, map_zero _⟩

/-- The tie in odd degree: for odd `i = 2^p(2q + 1) − 1` with `q ≥ 1`, `uᵢ` is the class of a
closed smooth manifold whose space is homeomorphic to the library's `unorientedGenerator i`
(`H_{2^{p+1}q, 2^p}`).
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem exists_homeomorph_unorientedGenerator_of_odd {i : ℕ} (hi : ¬ Even i)
    (hq : 0 < (i + 1) / 2 ^ (padicValNat 2 (i + 1) + 1)) :
    ∃ (s : SingularManifold.{0} PUnit.{1} ∞
        (𝓡 (2 ^ (padicValNat 2 (i + 1) + 1) * ((i + 1) / 2 ^ (padicValNat 2 (i + 1) + 1)) +
          2 ^ padicValNat 2 (i + 1) - 1))) (_ : T2Space s.M),
      generatorClass i = UnorientedCobordismRing.mk s ∧
        Nonempty (s.M ≃ₜ unorientedGenerator i) := by
  refine ⟨FinRealProjectiveSpace.hypersurfaceSingularManifold _ _
    (two_pow_lt_two_pow_succ_mul (p := padicValNat 2 (i + 1)) hq),
    FinRealProjectiveSpace.instT2SpaceHypersurface _, ?_, ?_⟩
  · rw [generatorClass, if_neg hi, dif_pos hq]
    rfl
  · unfold unorientedGenerator
    rw [if_neg hi]
    simp only
    rw [dif_pos hq]
    exact ⟨FinRealProjectiveSpace.homeomorphRealHypersurface _⟩

end UnorientedCobordismRing
