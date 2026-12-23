import Canon.Geometry.Manifold.Instances.Grassmannian.Schubert
import Mathlib.Tactic.Module

open Module Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Grassmannian

/-- The Schubert symbol `(a)` with one entry `a > 0`. -/
def symOne (a : ℕ) (ha : 0 < a) : SchubertSymbol 1 :=
  ⟨fun _ => a, Subsingleton.strictMono _, fun _ => ha⟩

/-- The Schubert symbol `(a₁, a₂)`. -/
def symTwo (a b : ℕ) (ha : 0 < a) (hab : a < b) : SchubertSymbol 2 :=
  ⟨![a, b], Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using hab,
    fun i => by fin_cases i <;> simp <;> omega⟩

/-- The line `𝕜 ∙ v` as a point of `G_1(𝕜ᵐ)`, the span of the frame `(v)`. -/
def line {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : EuclideanSpace 𝕜 (Fin m)) (hv : v ≠ 0) :
    Grassmannian 𝕜 (EuclideanSpace 𝕜 (Fin m)) 1 :=
  StiefelManifold.span ⟨fun _ => v, linearIndependent_unique_iff.2 hv⟩

theorem line_val {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : EuclideanSpace 𝕜 (Fin m)) (hv : v ≠ 0) :
    (line v hv).1 = 𝕜 ∙ v := by
  simp [line, StiefelManifold.span, Set.range_const]

end Grassmannian

namespace OrthonormalStiefelManifold

/-- The orthonormal `1`-frame `(e_{j+1})` (Lean's `single j 1`). -/
def basisFrame {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (j : Fin m) :
    OrthonormalStiefelManifold 𝕜 (EuclideanSpace 𝕜 (Fin m)) 1 :=
  ⟨fun _ => EuclideanSpace.single j 1,
    EuclideanSpace.orthonormal_single.comp _ (Function.injective_of_subsingleton _)⟩

end OrthonormalStiefelManifold

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- `x ∈ 𝕜ᵏ` iff every coordinate `x i` with `i ≥ k` (Lean indices) vanishes, i.e.
`x = (ξ₁, …, ξₖ, 0, …, 0)`.
Catalogue: ht-not-standard-coordinate-flag. -/
theorem mem_standardFlag {k : ℕ} {x : EuclideanSpace 𝕜 (Fin m)} :
    x ∈ standardFlag 𝕜 m k ↔ ∀ i : Fin m, k ≤ (i : ℕ) → x i = 0 := by
  simp [standardFlag, Submodule.mem_iInf]

/-- The basis vector `e_{i+1}` (Lean's `single i 1`) lies in `𝕜ᵏ` iff `i + 1 ≤ k`.
Catalogue: ht-not-standard-coordinate-flag. -/
theorem single_mem_standardFlag_iff (i : Fin m) (k : ℕ) :
    single i (1 : 𝕜) ∈ standardFlag 𝕜 m k ↔ (i : ℕ) < k := by
  rw [mem_standardFlag]
  refine ⟨fun h => ?_, fun hi j hj => ?_⟩
  · by_contra hk
    simpa using h i (not_lt.1 hk)
  · rw [PiLp.single_apply, if_neg]
    rintro rfl
    omega

/-- Degenerate case: `𝕜⁰ = 0`.
Catalogue: ht-not-standard-coordinate-flag. -/
theorem standardFlag_zero : standardFlag 𝕜 m 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  ext i
  simpa using mem_standardFlag.1 hx i (Nat.zero_le _)

/-- The top of the flag: `𝕜ᵐ` is the whole space.
Catalogue: ht-not-standard-coordinate-flag. -/
theorem standardFlag_self : standardFlag 𝕜 m m = ⊤ :=
  Submodule.eq_top_iff'.2 fun _ => mem_standardFlag.2 fun i hi => absurd i.2 (not_lt.2 hi)

/-- `e_k ∈ Hᵏ` (here `k = i + 1`).
Catalogue: ht-not-open-half-space. -/
theorem single_mem_openHalfSpace (i : Fin m) :
    single i (1 : 𝕜) ∈ openHalfSpace 𝕜 m ((i : ℕ) + 1) :=
  ⟨(single_mem_standardFlag_iff i _).2 (Nat.lt_succ_self _), i, rfl, by simp, by simp⟩

/-- The origin is not in the open half-space `Hᵏ`.
Catalogue: ht-not-open-half-space. -/
theorem zero_notMem_openHalfSpace (k : ℕ) :
    (0 : EuclideanSpace 𝕜 (Fin m)) ∉ openHalfSpace 𝕜 m k := by
  rintro ⟨-, i, -, h, -⟩
  simp at h

/-- `-e_k ∉ H̄ᵏ`: the half-space is the side `ξₖ ≥ 0`.
Catalogue: ht-not-open-half-space. -/
theorem neg_single_notMem_closedHalfSpace (i : Fin m) :
    -single i (1 : 𝕜) ∉ closedHalfSpace 𝕜 m ((i : ℕ) + 1) := by
  rintro ⟨-, j, hj, h, -⟩
  obtain rfl : j = i := Fin.ext (by omega)
  norm_num at h

/-- `e_j ∉ H̄ᵏ` for `j > k`: `H̄ᵏ ⊆ 𝕜ᵏ`.
Catalogue: ht-not-open-half-space. -/
theorem single_notMem_closedHalfSpace {i j : Fin m} (hij : (i : ℕ) < j) :
    single j (1 : 𝕜) ∉ closedHalfSpace 𝕜 m ((i : ℕ) + 1) := fun h =>
  absurd ((single_mem_standardFlag_iff j _).1 h.1) (by omega)

/-- Over `ℂ`, `i e_k ∉ H̄ᵏ`: `ξₖ` must be real.
Catalogue: ht-not-open-half-space. -/
theorem single_I_notMem_closedHalfSpace (i : Fin m) :
    single i Complex.I ∉ closedHalfSpace ℂ m ((i : ℕ) + 1) := by
  rintro ⟨-, j, hj, -, h⟩
  obtain rfl : j = i := Fin.ext (by omega)
  simp at h

/-- Degenerate cases: `Hᵏ = H̄ᵏ = ∅` for `k = 0` (there is no `ξ₀`) and for `k > m` (no `ξₖ`).
Catalogue: ht-not-open-half-space. -/
theorem halfSpace_eq_empty {k : ℕ} (h : k = 0 ∨ m < k) :
    openHalfSpace 𝕜 m k = ∅ ∧ closedHalfSpace 𝕜 m k = ∅ := by
  have key : ∀ i : Fin m, ¬ (i : ℕ) + 1 = k := fun i => by have := i.2; omega
  refine ⟨?_, ?_⟩ <;> ext x <;> simp [openHalfSpace, closedHalfSpace, key]

/-- Test (`Hᵢ` is a ball of dimension `2σᵢ - 2`): for `σᵢ = 1` the hemisphere of `S¹ ⊆ ℂ` is
the single point `1`.
Catalogue: ht-def-hemisphere-h-complex-grassmannian-construction. -/
theorem complexHemisphere_one : complexHemisphere 1 = {single 0 1} := by
  ext x
  have hn : ‖x‖ = ‖x 0‖ := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq (norm_nonneg _)]
  have hflag : x ∈ standardFlag ℂ 1 1 := mem_standardFlag.2 fun i hi => absurd i.2 (by omega)
  simp only [complexHemisphere, closedHalfSpace, mem_inter_iff, Metric.mem_sphere,
    dist_zero_right, mem_ofPred_eq, mem_singleton_iff, hn, hflag, true_and]
  constructor
  · rintro ⟨h1, i, -, hre, him⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hx : x 0 = ((x 0).re : ℂ) := Complex.ext (by simp) (by simpa using him)
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (by simpa using hre)] at h1
    ext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hx, h1]
    simp
  · rintro rfl
    exact ⟨by simp, 0, rfl, by simp, by simp⟩

/-- The equator point `(1, 0)` (last coordinate `0`) lies in the closed hemisphere of `S³ ⊆ ℂ²`.
Catalogue: ht-def-hemisphere-h-complex-grassmannian-construction. -/
theorem single_zero_mem_complexHemisphere_two : single 0 1 ∈ complexHemisphere 2 := by
  refine ⟨by simp, by rw [standardFlag_self]; exact Submodule.mem_top, 1, rfl, by simp, by simp⟩

end EuclideanSpace

namespace Grassmannian

open EuclideanSpace

/-- A Schubert symbol with `n = 1` is a single integer `a₁ > 0`.
Catalogue: ht-def-schubert-symbol-2. -/
theorem exists_schubertSymbol_one_iff (a : ℕ) : (∃ σ : SchubertSymbol 1, σ.1 0 = a) ↔ 0 < a :=
  ⟨fun ⟨σ, h⟩ => h ▸ σ.2.2 0, fun h => ⟨symOne a h, rfl⟩⟩

/-- Non-instance: `(1, 1)` is not a Schubert symbol (the entries increase strictly).
Catalogue: ht-def-schubert-symbol-2. -/
theorem not_exists_schubertSymbol_one_one :
    ¬ ∃ σ : SchubertSymbol 2, σ.1 0 = 1 ∧ σ.1 1 = 1 := by
  rintro ⟨σ, h0, h1⟩
  have := σ.2.1 (show (0 : Fin 2) < 1 by decide)
  omega

/-- Degenerate case: `SchubertSymbol 0` has exactly one element, the empty symbol.
Catalogue: ht-def-schubert-symbol-2. -/
theorem subsingleton_and_nonempty_schubertSymbol_zero :
    Subsingleton (SchubertSymbol 0) ∧ Nonempty (SchubertSymbol 0) :=
  ⟨⟨fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩,
    ⟨⟨Fin.elim0, fun i _ _ => i.elim0, fun i => i.elim0⟩⟩⟩

/-- `d(2, 4) = (2 - 1) + (4 - 2) = 3`, the dimension of the cell `e(2, 4)` of `G_2(ℝ⁴)`.
Catalogue: ht-def-schubert-cell. -/
theorem cellDim_two_four : (symTwo 2 4 (by decide) (by decide)).cellDim = 3 := by
  simp [SchubertSymbol.cellDim, symTwo, Fin.sum_univ_two]

/-- `d(1, 2) = 0`: the cell `e(1, 2) = {ℝ²}` of `G_2(ℝᵐ)` is a point.
Catalogue: ht-def-schubert-cell. -/
theorem cellDim_one_two : (symTwo 1 2 (by decide) (by decide)).cellDim = 0 := by
  simp [SchubertSymbol.cellDim, symTwo, Fin.sum_univ_two]

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- For `n = 1`, `e(a₁)` is the set of lines `X ⊆ 𝕜^{a₁}` with `X ∩ 𝕜^{a₁ - 1} = 0`.
Catalogue: ht-def-schubert-cell. -/
theorem mem_schubertCell_one_iff (σ : SchubertSymbol 1)
    (X : Grassmannian 𝕜 (EuclideanSpace 𝕜 (Fin m)) 1) :
    X ∈ schubertCell 𝕜 m σ ↔
      X.1 ≤ standardFlag 𝕜 m (σ.1 0) ∧ X.1 ⊓ standardFlag 𝕜 m (σ.1 0 - 1) = ⊥ := by
  have hX : finrank 𝕜 X.1 = 1 := finrank_eq_of_rank_eq X.2
  simp only [schubertCell, mem_ofPred_eq, Fin.forall_fin_one, Fin.val_zero, zero_add,
    Submodule.finrank_eq_zero]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
  · exact inf_eq_left.1 (Submodule.eq_of_le_of_finrank_eq inf_le_left (h.trans hX.symm))
  · rw [inf_eq_left.2 h]
    exact hX

/-- In `G_1(𝕜²)`, every line `𝕜 ∙ v` with `v₂ ≠ 0` lies in the top cell `e(2)`.
Catalogue: ht-def-schubert-cell. -/
theorem line_mem_schubertCell_two (v : EuclideanSpace 𝕜 (Fin 2)) (hv : v ≠ 0) (h1 : v 1 ≠ 0) :
    line v hv ∈ schubertCell 𝕜 2 (symOne 2 (by decide)) := by
  rw [mem_schubertCell_one_iff, line_val]
  refine ⟨by rw [show (symOne 2 _).1 0 = 2 from rfl, standardFlag_self]; exact le_top, ?_⟩
  refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hy).1
  have := mem_standardFlag.1 (Submodule.mem_inf.1 hy).2 1 (by decide)
  simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, h1, or_false] at this
  simp [this]

/-- The line `𝕜¹ = 𝕜 e₁` lies in the `0`-cell `e(1)` of `G_1(𝕜²)`.
Catalogue: ht-def-schubert-cell. -/
theorem line_single_mem_schubertCell_one :
    line (single 0 (1 : 𝕜)) (by simp) ∈ schubertCell 𝕜 2 (symOne 1 (by decide)) := by
  rw [mem_schubertCell_one_iff, line_val]
  refine ⟨(Submodule.span_singleton_le_iff_mem _ _).2
    ((single_mem_standardFlag_iff 0 _).2 (by decide)), ?_⟩
  rw [show (symOne 1 _).1 0 - 1 = 0 from rfl, standardFlag_zero, inf_bot_eq]

/-- Non-instance: `𝕜¹ ∉ e(2)` in `G_1(𝕜²)` (it meets `𝕜¹` nontrivially).
Catalogue: ht-def-schubert-cell. -/
theorem line_single_notMem_schubertCell_two :
    line (single 0 (1 : 𝕜)) (by simp) ∉ schubertCell 𝕜 2 (symOne 2 (by decide)) := by
  rw [mem_schubertCell_one_iff, line_val]
  rintro ⟨-, h⟩
  have hmem : single 0 (1 : 𝕜) ∈ (𝕜 ∙ single 0 (1 : 𝕜)) ⊓ standardFlag 𝕜 2 (2 - 1) :=
    Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self _,
      (single_mem_standardFlag_iff 0 _).2 (by decide)⟩
  rw [show (symOne 2 _).1 0 - 1 = 2 - 1 from rfl, h] at *
  simp at hmem

/-- The complex case: the complex line through `(i, 1)`, which contains no nonzero real vector,
lies in the cell `e(2)` of `G_1(ℂ²)` (a cell of real dimension `2 (2 - 1) = 2`).
Catalogue: ht-def-schubert-cell-2. -/
theorem line_I_one_mem_schubertCell_two :
    line (single 0 Complex.I + single 1 1 : EuclideanSpace ℂ (Fin 2))
      (fun h => by simpa using congrArg (· 1) h) ∈ schubertCell ℂ 2 (symOne 2 (by decide)) :=
  line_mem_schubertCell_two _ _ (by simp)

/-- The complex case: `ℂ¹ = ℂ e₁ ∈ e(1)` but `ℂ¹ ∉ e(2)` in `G_1(ℂ²)`.
Catalogue: ht-def-schubert-cell-2. -/
theorem line_single_complex :
    line (single 0 (1 : ℂ)) (by simp) ∈ schubertCell ℂ 2 (symOne 1 (by decide)) ∧
      line (single 0 (1 : ℂ)) (by simp) ∉ schubertCell ℂ 2 (symOne 2 (by decide)) :=
  ⟨line_single_mem_schubertCell_one, line_single_notMem_schubertCell_two⟩

/-- The Schubert variety `ē(2) ⊆ G_1(ℝ²)` contains `ℝ¹`, the limit of the lines through
`(1, t) ∈ e(2)` as `t → 0`; so `ē(2) ≠ e(2)`.
Catalogue: ht-def-schubert-variety. -/
theorem line_single_mem_schubertVariety_two :
    line (single 0 (1 : ℝ)) (by simp) ∈ schubertVariety ℝ 2 (symOne 2 (by decide)) := by
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => single 0 1 + t • single 1 1
  have hw : ∀ t, w t ≠ 0 := fun t h => by simpa [w] using congrArg (· 0) h
  let f : ℝ → Grassmannian ℝ (EuclideanSpace ℝ (Fin 2)) 1 := fun t => line (w t) (hw t)
  have hf : Continuous f := continuous_coinduced_rng.comp <|
    (continuous_pi fun _ => continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  have h0 : f 0 = line (single 0 (1 : ℝ)) (by simp) := Subtype.ext (by simp [f, w, line_val])
  rw [← h0]
  exact mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℝ))
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t ht =>
      line_mem_schubertCell_two _ _ (by simpa [w] using ht))

/-- Degenerate case: `ē(a) = ∅` in `G_n(𝕜ᵐ)` when `aₙ > m`. Already `e(a) = ∅`: then
`𝕜^{aₙ - 1} = 𝕜ᵐ`, and no `n`-plane meets it in dimension `n - 1`.
Catalogue: ht-def-schubert-variety. -/
theorem schubertVariety_eq_empty {n : ℕ} (a : SchubertSymbol (n + 1))
    (h : m < a.1 (Fin.last n)) : schubertVariety 𝕜 m a = ∅ := by
  have htop : ∀ k, m ≤ k → standardFlag 𝕜 m k = ⊤ := fun k hk =>
    Submodule.eq_top_iff'.2 fun _ => mem_standardFlag.2 fun i _ => absurd i.2 (by omega)
  rw [schubertVariety, closure_empty_iff]
  refine eq_empty_of_forall_notMem fun X hX => ?_
  have h2 := (hX (Fin.last n)).2
  rw [htop (a.1 (Fin.last n) - 1) (by omega), inf_top_eq, finrank_eq_of_rank_eq X.2,
    Fin.val_last] at h2
  omega

end Grassmannian

namespace OrthonormalStiefelManifold

open EuclideanSpace Grassmannian

/-- The frame `(e₂)` lies in `e'(2) ⊆ V_1(ℝ²)`.
Catalogue: ht-def-frame-level-schubert-cell-e-a-and-its-closure-in-the-stiefel. -/
theorem basisFrame_one_mem_schubertCell :
    basisFrame (1 : Fin 2) ∈ schubertCell ℝ 2 (symOne 2 (by decide)) :=
  fun _ => single_mem_openHalfSpace (𝕜 := ℝ) (1 : Fin 2)

/-- Non-instance: the frame `(e₁)` is not in `e'(2)` (its second coordinate is `0`, not `> 0`).
Catalogue: ht-def-frame-level-schubert-cell-e-a-and-its-closure-in-the-stiefel. -/
theorem basisFrame_zero_notMem_schubertCell :
    basisFrame (0 : Fin 2) ∉ schubertCell ℝ 2 (symOne 2 (by decide)) := by
  intro h
  obtain ⟨-, j, hj, hpos, -⟩ := h 0
  obtain rfl : j = 1 := Fin.ext (by simp only [symOne] at hj; omega)
  simp [basisFrame] at hpos

/-- The frame `(e₁)` lies in the closure `ē'(2)` (its second coordinate is `0 ≥ 0`).
Catalogue: ht-def-frame-level-schubert-cell-e-a-and-its-closure-in-the-stiefel. -/
theorem basisFrame_zero_mem_closedSchubertCell :
    basisFrame (0 : Fin 2) ∈ closedSchubertCell ℝ 2 (symOne 2 (by decide)) := fun _ =>
  ⟨by rw [show (symOne 2 _).1 _ = 2 from rfl, standardFlag_self]; exact Submodule.mem_top,
    1, rfl, by simp [basisFrame], by simp [basisFrame]⟩

/-- Degenerate case: `e'(a) = ē'(a) = ∅` in `V_n(𝕜ᵐ)` when `aₙ > m` (`H^{aₙ} = H̄^{aₙ} = ∅`).
Catalogue: ht-def-frame-level-schubert-cell-e-a-and-its-closure-in-the-stiefel. -/
theorem schubertCell_eq_empty_and_closedSchubertCell_eq_empty {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} (a : SchubertSymbol (n + 1)) (h : m < a.1 (Fin.last n)) :
    schubertCell 𝕜 m a = ∅ ∧ closedSchubertCell 𝕜 m a = ∅ := by
  obtain ⟨h1, h2⟩ := halfSpace_eq_empty (𝕜 := 𝕜) (m := m) (Or.inr h)
  refine ⟨eq_empty_of_forall_notMem fun x hx => ?_, eq_empty_of_forall_notMem fun x hx => ?_⟩
  · have := hx (Fin.last n)
    rw [h1] at this
    exact this
  · have := hx (Fin.last n)
    rw [h2] at this
    exact this

end OrthonormalStiefelManifold

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}

theorem simpleRotation_apply' (x : E) : simpleRotation u v x =
    x - (1 + ⟪u, v⟫)⁻¹ • (⟪u + v, x⟫ • (u + v)) + (2 : ℝ) • (⟪u, x⟫ • v) :=
  rfl

/-- `T(u, u)` is the identity for a unit vector `u`.
Catalogue: ht-con-the-rotation-t-u-v-carrying-u-to-v. -/
theorem simpleRotation_self (hu : ⟪u, u⟫ = 1) :
    simpleRotation u u = ContinuousLinearMap.id ℝ E := by
  ext x
  rw [simpleRotation_apply', inner_add_left, hu, ContinuousLinearMap.id_apply]
  module

/-- `T(u, v)` carries `u` to `v` (`u` a unit vector, `v ≠ -u`).
Catalogue: ht-con-the-rotation-t-u-v-carrying-u-to-v. -/
theorem simpleRotation_apply_left (hu : ⟪u, u⟫ = 1) (huv : 1 + ⟪u, v⟫ ≠ 0) :
    simpleRotation u v u = v := by
  rw [simpleRotation_apply', inner_add_left, hu, real_inner_comm u v, smul_smul,
    inv_mul_cancel₀ huv, one_smul]
  module

/-- `T(u, v)` fixes every vector orthogonal to both `u` and `v`.
Catalogue: ht-con-the-rotation-t-u-v-carrying-u-to-v. -/
theorem simpleRotation_apply_of_inner_eq_zero {x : E} (hux : ⟪u, x⟫ = 0) (hvx : ⟪v, x⟫ = 0) :
    simpleRotation u v x = x := by
  rw [simpleRotation_apply', inner_add_left, hux, hvx]
  module

/-- For orthonormal `u, v`, `T(u, v) v = -u`: `T` is the quarter-turn in the `(u, v)`-plane, not
the reflection exchanging `u` and `v`.
Catalogue: ht-con-the-rotation-t-u-v-carrying-u-to-v. -/
theorem simpleRotation_apply_right (hv : ⟪v, v⟫ = 1) (huv : ⟪u, v⟫ = 0) :
    simpleRotation u v v = -u := by
  show v - (1 + ⟪u, v⟫)⁻¹ • (⟪u + v, v⟫ • (u + v)) + (2 : ℝ) • (⟪u, v⟫ • v) = -u
  rw [inner_add_left, huv, hv]
  module

end InnerProductSpace

