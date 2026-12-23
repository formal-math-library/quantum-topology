import Canon.FurtherNotions.StronglyAmenable.Witnesses.NormGrowth

/-!
# Few closed walks bound the norm of the principal graph

In a connected graph with finitely many neighbours at each vertex the closed walks at the base
determine the norm: if there are at most `c ^ k` of length `2 * k`, for every `k`, then the square
of the norm is at most `c`. For a function `f` of finite support the numbers `‖A ^ k f‖ ^ 2` are
log-convex, and they are bounded by a multiple of `c ^ k` because `f` is below a combination of the
functions that count walks from the base.

In a Jones tower these numbers are the dimensions of the relative commutants. So an inclusion whose
relative commutants grow more slowly than the powers of the index is not amenable.

## Main results

* `ComparisonTheorems.StronglyAmenable.graphNorm_sq_le_of_walkCount_le`: closed walks bound the norm.
* `ComparisonTheorems.StronglyAmenable.not_isAmenable_of_finrank_le`: slow growth excludes amenability.
-/

namespace ComparisonTheorems.StronglyAmenable

variable {V : Type*}

open SmallNormGraph

/-- A log-convex sequence that is bounded by a multiple of `c ^ k` grows by a factor of at most `c`
in the first step. -/
theorem apply_one_le_of_sq_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hconv : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2)) {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, a k ≤ C * c ^ k) : a 1 ≤ c * a 0 := by
  by_contra! hlt
  have h1 : 0 < a 1 := (mul_nonneg hc (ha 0)).trans_lt hlt
  have h0 : 0 < a 0 := by
    refine (ha 0).lt_of_ne fun h0 => ?_
    have := hconv 0
    rw [← h0, zero_mul] at this
    exact (pow_pos h1 2).not_ge this
  have hr : c < a 1 / a 0 := (lt_div_iff₀ h0).2 hlt
  have hpos : 0 < a 1 / a 0 := div_pos h1 h0
  have key : ∀ k, 0 < a k ∧ a 1 / a 0 * a k ≤ a (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, (div_mul_cancel₀ _ h0.ne').le⟩
    | succ k ih =>
      have hk : 0 < a (k + 1) := (mul_pos hpos ih.1).trans_le ih.2
      refine ⟨hk, le_of_mul_le_mul_left ?_ ih.1⟩
      calc a k * (a 1 / a 0 * a (k + 1)) = a 1 / a 0 * a k * a (k + 1) := by ring
        _ ≤ a (k + 1) * a (k + 1) := mul_le_mul_of_nonneg_right ih.2 hk.le
        _ = a (k + 1) ^ 2 := (sq _).symm
        _ ≤ a k * a (k + 2) := hconv k
  have hgrow : ∀ k, (a 1 / a 0) ^ k * a 0 ≤ a k := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih =>
      calc (a 1 / a 0) ^ (k + 1) * a 0 = a 1 / a 0 * ((a 1 / a 0) ^ k * a 0) := by ring
        _ ≤ a 1 / a 0 * a k := mul_le_mul_of_nonneg_left ih hpos.le
        _ ≤ a (k + 1) := (key k).2
  have hC : 0 < C := by
    have := h0.trans_le (h 0)
    rwa [pow_zero, mul_one] at this
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos h0 hC) ((div_lt_one hpos).2 hr)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hpos k) hC] at hk
  have := (hgrow k).trans (h k)
  nlinarith

/-- The adjacency operator of a locally finite graph, on the real functions of finite support. -/
noncomputable def adjacencyMap (Γ : PointedGraph V) (hfin : ∀ x, {y | Γ.adj x y ≠ 0}.Finite) :
    (V →₀ ℝ) →ₗ[ℝ] V →₀ ℝ :=
  Finsupp.linearCombination ℝ fun v => Finsupp.ofSupportFinite (fun w => (Γ.adj v w : ℝ))
    ((hfin v).subset fun _ h => Nat.cast_ne_zero.1 h)

variable (Γ : PointedGraph V) (hfin : ∀ x, {y | Γ.adj x y ≠ 0}.Finite)

/-- The adjacency operator by finite sums. -/
theorem adjacencyMap_apply (f : V →₀ ℝ) {s : Finset V} (hs : f.support ⊆ s) (w : V) :
    adjacencyMap Γ hfin f w = ∑ v ∈ s, f v * Γ.adj v w := by
  rw [adjacencyMap, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset f hs _ (by simp),
    Finsupp.finsetSum_apply]
  rfl

/-- The adjacency operator keeps the order of functions. -/
theorem adjacencyMap_mono {f g : V →₀ ℝ} (h : f ≤ g) :
    adjacencyMap Γ hfin f ≤ adjacencyMap Γ hfin g := fun w => by
  classical
  rw [adjacencyMap_apply Γ hfin f Finset.subset_union_left,
    adjacencyMap_apply Γ hfin g Finset.subset_union_right]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h v) (Nat.cast_nonneg _)

/-- The adjacency operator is symmetric for the pairing of functions of finite support. -/
theorem sum_adjacencyMap_mul (f g : V →₀ ℝ) :
    (adjacencyMap Γ hfin f).sum (fun v r => r * g v) =
      f.sum fun v r => r * adjacencyMap Γ hfin g v := by
  classical
  let s := f.support ∪ g.support ∪ (adjacencyMap Γ hfin f).support
  have hf : f.support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  rw [Finsupp.sum_of_support_subset _ (s := s) Finset.subset_union_right _ (by simp),
    Finsupp.sum_of_support_subset f hf _ (by simp)]
  simp only [adjacencyMap_apply Γ hfin f hf, adjacencyMap_apply Γ hfin g hg, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Γ.adj_comm w v]
  ring

/-- The powers of the adjacency operator are symmetric for the pairing. -/
theorem sum_adjacencyMap_pow_mul (k : ℕ) (f g : V →₀ ℝ) :
    ((adjacencyMap Γ hfin ^ k) f).sum (fun v r => r * g v) =
      f.sum fun v r => r * (adjacencyMap Γ hfin ^ k) g v := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, sum_adjacencyMap_mul, ← Module.End.mul_apply,
      ← pow_succ', pow_succ]

/-- The powers of the adjacency operator count the walks from the base. -/
theorem adjacencyMap_pow_single (k : ℕ) (v : V) :
    (adjacencyMap Γ hfin ^ k) (Finsupp.single Γ.base 1) v = Γ.walkCount k v := by
  classical
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Module.End.one_apply, Γ.walkCount_zero, Finsupp.single_apply]
    simp [eq_comm]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, adjacencyMap_apply Γ hfin _ subset_rfl, Γ.walkCount_succ,
      finsum_eq_sum_of_support_subset (s := ((adjacencyMap Γ hfin ^ k)
        (Finsupp.single Γ.base 1)).support)]
    · push_cast
      exact Finset.sum_congr rfl fun w _ => by rw [ih, Γ.adj_comm]
    · intro w hw
      rw [Finset.mem_coe, Finsupp.mem_support_iff, ih]
      exact Nat.cast_ne_zero.2 (left_ne_zero_of_mul hw)

include hfin in
/-- The square sum of the numbers of walks of length `k` from the base is at most the number of
closed walks of length `2 * k`. -/
theorem sum_walkCount_sq (k : ℕ) (s : Finset V) :
    ∑ v ∈ s, (Γ.walkCount k v : ℝ) ^ 2 ≤ Γ.walkCount (2 * k) Γ.base := by
  classical
  have h := sum_adjacencyMap_pow_mul Γ hfin k (Finsupp.single Γ.base 1)
    ((adjacencyMap Γ hfin ^ k) (Finsupp.single Γ.base 1))
  rw [Finsupp.sum_single_index (by simp), one_mul, ← Module.End.mul_apply, ← pow_add, ← two_mul,
    adjacencyMap_pow_single] at h
  rw [← h, Finsupp.sum_of_support_subset _ (s := ((adjacencyMap Γ hfin ^ k)
    (Finsupp.single Γ.base 1)).support ∪ s) Finset.subset_union_left _ (by simp)]
  simp only [adjacencyMap_pow_single, ← sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => sq_nonneg _

include hfin in
/-- In a connected graph every vertex is the end of some walk from the base. -/
theorem exists_walkCount_ne_zero (hconn : (SimpleGraph.fromRel fun v w => Γ.adj v w ≠ 0).Connected)
    (v : V) : ∃ k, Γ.walkCount k v ≠ 0 := by
  have key : ∀ {u w : V}, (SimpleGraph.fromRel fun v w => Γ.adj v w ≠ 0).Walk u w →
      (∃ k, Γ.walkCount k u ≠ 0) → ∃ k, Γ.walkCount k w ≠ 0 := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons u w _ hadj q ih =>
      rintro ⟨k, hk⟩
      have hwu : Γ.adj w u ≠ 0 := ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2.elim
        (fun h => by rwa [Γ.adj_comm]) id
      refine ih ⟨k + 1, fun h0 => ?_⟩
      rw [Γ.walkCount_succ_eq_sum k w (hfin w).toFinset fun x hx => (hfin w).mem_toFinset.2 hx,
        Finset.sum_eq_zero_iff] at h0
      exact mul_ne_zero hk hwu (h0 u ((hfin w).mem_toFinset.2 hwu))
  exact key (hconn Γ.base v).some ⟨0, by rw [Γ.walkCount_zero_base]; exact one_ne_zero⟩

/-- The powers of the adjacency operator keep the order of functions. -/
theorem adjacencyMap_pow_mono {f g : V →₀ ℝ} (h : f ≤ g) (k : ℕ) :
    (adjacencyMap Γ hfin ^ k) f ≤ (adjacencyMap Γ hfin ^ k) g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact adjacencyMap_mono Γ hfin ih

include hfin in
/-- **Few closed walks bound the norm.** If a connected locally finite graph has at most `c ^ k`
closed walks of length `2 * k` at the base, for every `k`, then its norm is at most the square
root of `c`. -/
theorem normLE_of_walkCount_le
    (hconn : (SimpleGraph.fromRel fun v w => Γ.adj v w ≠ 0).Connected) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, (Γ.walkCount (2 * k) Γ.base : ℝ) ≤ c ^ k) : NormLE Γ.adj √c := by
  classical
  intro s t x
  rw [Real.sq_sqrt hc]
  let A := adjacencyMap Γ hfin
  let f : V →₀ ℝ := Finsupp.indicator s fun v _ => |x v|
  have hf : f.support ⊆ s := Finsupp.support_indicator_subset s _
  have hfx : ∀ v ∈ s, f v = |x v| := fun v hv => Finsupp.indicator_of_mem hv _
  have hf0 : 0 ≤ f := fun v => by
    by_cases hv : v ∈ s
    · rw [hfx v hv]
      exact abs_nonneg _
    · rw [Finsupp.notMem_support_iff.1 fun h' => hv (hf h')]
      exact le_rfl
  have hpos : ∀ k, 0 ≤ (A ^ k) f := fun k => by
    have := adjacencyMap_pow_mono Γ hfin hf0 k
    rwa [map_zero] at this
  choose j hj using exists_walkCount_ne_zero Γ hfin hconn
  let a : ℕ → ℝ := fun k => ((A ^ k) f).sum fun v r => r * (A ^ k) f v
  have hle : ∀ k w, (A ^ k) f w ≤ ∑ v ∈ s, |x v| * Γ.walkCount (k + j v) w := by
    intro k w
    have hfg : f ≤ ∑ v ∈ s, |x v| • (A ^ j v) (Finsupp.single Γ.base 1) := fun u => by
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, smul_eq_mul, A, adjacencyMap_pow_single]
      by_cases hu : u ∈ s
      · rw [hfx u hu]
        calc |x u| ≤ |x u| * Γ.walkCount (j u) u :=
              le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (hj u)))
          _ ≤ _ := Finset.single_le_sum (f := fun v => |x v| * (Γ.walkCount (j v) u : ℝ))
              (fun v _ => by positivity) hu
      · rw [Finsupp.notMem_support_iff.1 fun h' => hu (hf h')]
        exact Finset.sum_nonneg fun v _ => by positivity
    have h1 := adjacencyMap_pow_mono Γ hfin hfg k w
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, A,
      ← Module.End.mul_apply, ← pow_add, adjacencyMap_pow_single] at h1
    exact h1
  have hsum : ∀ (g : V →₀ ℝ) {u : Finset V}, g.support ⊆ u →
      g.sum (fun v r => r * g v) = ∑ v ∈ u, g v ^ 2 := fun g u hu => by
    rw [Finsupp.sum_of_support_subset g hu _ (by simp)]
    exact Finset.sum_congr rfl fun v _ => (sq _).symm
  have h1 := apply_one_le_of_sq_le (a := a) (c := c)
    (C := (∑ v ∈ s, x v ^ 2) * ∑ v ∈ s, c ^ j v) (fun k => ?_) (fun k => ?_) hc fun k => ?_
  · calc ∑ w ∈ t, (∑ v ∈ s, (Γ.adj w v : ℝ) * x v) ^ 2
        ≤ ∑ w ∈ t, (A ^ 1) f w ^ 2 := Finset.sum_le_sum fun w _ => by
          rw [pow_one, ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
          rw [adjacencyMap_apply Γ hfin f hf]
          refine (Finset.sum_congr rfl fun v hv => ?_).le
          rw [abs_mul, Nat.abs_cast, hfx v hv, mul_comm, Γ.adj_comm]
      _ ≤ a 1 := by
          rw [show a 1 = _ from hsum _ (u := ((A ^ 1) f).support ∪ t) Finset.subset_union_left]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
            fun _ _ _ => sq_nonneg _
      _ ≤ c * a 0 := h1
      _ = c * ∑ v ∈ s, x v ^ 2 := by
          rw [show a 0 = _ from hsum f hf]
          exact congrArg _ (Finset.sum_congr rfl fun v hv => by rw [hfx v hv, sq_abs])
  · rw [show a k = _ from hsum _ subset_rfl]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · let u := ((A ^ k) f).support ∪ ((A ^ (k + 2)) f).support
    have h2 : a (k + 1) = ∑ v ∈ u, (A ^ k) f v * (A ^ (k + 2)) f v := by
      have h3 := sum_adjacencyMap_mul Γ hfin ((A ^ k) f) ((A ^ (k + 1)) f)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ'] at h3
      exact h3.trans (Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp))
    rw [h2, show a k = _ from hsum _ (u := u) Finset.subset_union_left,
      show a (k + 2) = _ from hsum _ (u := u) Finset.subset_union_right]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · rw [show a k = _ from hsum _ subset_rfl]
    calc ∑ w ∈ ((A ^ k) f).support, (A ^ k) f w ^ 2
        ≤ ∑ w ∈ ((A ^ k) f).support,
            (∑ v ∈ s, x v ^ 2) * ∑ v ∈ s, (Γ.walkCount (k + j v) w : ℝ) ^ 2 :=
          Finset.sum_le_sum fun w _ => (pow_le_pow_left₀ (hpos k w) (hle k w) 2).trans (by
            have := Finset.sum_mul_sq_le_sq_mul_sq s (fun v => |x v|)
              fun v => (Γ.walkCount (k + j v) w : ℝ)
            simpa only [sq_abs] using this)
      _ = (∑ v ∈ s, x v ^ 2) * ∑ v ∈ s, ∑ w ∈ ((A ^ k) f).support,
            (Γ.walkCount (k + j v) w : ℝ) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (∑ v ∈ s, x v ^ 2) * ∑ v ∈ s, c ^ (k + j v) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
            (sum_walkCount_sq Γ hfin _ _).trans (h _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (∑ v ∈ s, x v ^ 2) * (∑ v ∈ s, c ^ j v) * c ^ k := by
          simp only [pow_add]
          rw [← Finset.mul_sum]
          ring

include hfin in
/-- In a connected locally finite graph with at most `c ^ k` closed walks of length `2 * k` at the
base, for every `k`, the square of the norm is at most `c`. -/
theorem graphNorm_sq_le_of_walkCount_le
    (hconn : (SimpleGraph.fromRel fun v w => Γ.adj v w ≠ 0).Connected) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, (Γ.walkCount (2 * k) Γ.base : ℝ) ≤ c ^ k) : Γ.graphNorm ^ 2 ≤ ENNReal.ofReal c := by
  refine (pow_le_pow_left' ((graphNorm_le_iff Γ (Real.sqrt_nonneg c)).2
    (normLE_of_walkCount_le Γ hfin hconn hc h)) 2).trans ?_
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc]

open Subfactor Module

/-- **Slow growth excludes amenability.** If every `(T 0)' ∩ T k` with `k ≥ 1` of a Jones tower has
dimension at most `c ^ k` for a real number `c` below the index, then the inclusion is not
amenable. -/
theorem not_isAmenable_of_finrank_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hJ : IsJonesTower N M T e tr) {c : ℝ} (hc : 0 ≤ c)
    (hlt : ENNReal.ofReal c < VonNeumannAlgebra.jonesIndex N M)
    (h : ∀ k, (finrank ℂ (relativeCommutant (T 0) (T (k + 1))) : ℝ) ≤ c ^ (k + 1)) :
    ¬ IsAmenable N M := by
  have hN := hJ.isIIOneFactor_fst
  have hM := hJ.isIIOneFactor_snd
  have hNM := hJ.le
  have hidx := hJ.index_ne_top
  obtain ⟨V, Γ, hΓ⟩ := (exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM hidx).1
  obtain ⟨hfin, hconn, hdim⟩ := finrank_relativeCommutant_eq hJ ⟨hN, hM, hNM, hidx, hΓ⟩
  refine fun ha => hlt.not_ge
    (((AmenableSanity.isAmenable_iff_jonesIndex_le hN hM hNM hidx hΓ).1 ha).trans
      (graphNorm_sq_le_of_walkCount_le Γ hfin hconn hc fun k => ?_))
  cases k with
  | zero => rw [mul_zero, Γ.walkCount_zero_base, pow_zero, Nat.cast_one]
  | succ k => exact hdim k ▸ h k

end ComparisonTheorems.StronglyAmenable
