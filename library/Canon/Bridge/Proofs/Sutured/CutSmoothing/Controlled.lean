/-
A homeomorphism of three-manifolds is corrected to a diffeomorphism by a small motion near the end.
-/
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs
import Mathlib.Data.ZMod.Basic

/-!
# Smoothing a homeomorphism by a motion that dies away at the end

A homeomorphism `G` of smooth three-manifolds becomes a local diffeomorphism after composition
with a homeomorphism `T` of the source.  Here `T` is found small at the end: given a continuous
map `e` to `ℝᵏ`, the points outside large compact sets move arbitrarily little as seen by `e`.
The shells of an exhaustion are cut by grids of mesh `2⁻ⁿ`; shells three steps apart and cells
two steps apart do not touch, so there are `3 · 2ᵏ` classes of cells and in each class the
supports are disjoint.

## Main definitions

* `Manifold3.SmoothUniqueness.TendsToIdAtEnd`: the condition on `T`.

## Main results

* `Manifold3.SmoothUniqueness.exists_regular_on_family_moving`
* `Manifold3.SmoothUniqueness.exists_regular_tendsToIdAtEnd`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SmoothUniqueness

open Canon.Smoothing

section Tends

variable {M X : Type*} [TopologicalSpace M] [PseudoMetricSpace X]

/-- Seen by `e`, the homeomorphism `T` moves little outside large compact sets. -/
def TendsToIdAtEnd (e : M → X) (T : M ≃ₜ M) : Prop :=
  ∀ ε > 0, ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, dist (e (T x)) (e x) < ε

/-- The identity moves nothing. -/
theorem tendsToIdAtEnd_refl (e : M → X) : TendsToIdAtEnd e (Homeomorph.refl M) :=
  fun ε hε => ⟨∅, isCompact_empty, fun x _ => by simpa using hε⟩

/-- Two motions that die away compose to one. -/
theorem TendsToIdAtEnd.trans {e : M → X} {H T : M ≃ₜ M} (hH : TendsToIdAtEnd e H)
    (hT : TendsToIdAtEnd e T) : TendsToIdAtEnd e (H.trans T) := by
  intro ε hε
  obtain ⟨K₁, hK₁, h₁⟩ := hH (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂, h₂⟩ := hT (ε / 2) (by positivity)
  refine ⟨K₁ ∪ H.symm '' K₂, hK₁.union (hK₂.image H.symm.continuous), fun x hx => ?_⟩
  have hx₂ : H x ∉ K₂ := fun h => hx (.inr ⟨H x, h, H.symm_apply_apply x⟩)
  calc dist (e ((H.trans T) x)) (e x) ≤ dist (e (T (H x))) (e (H x)) + dist (e (H x)) (e x) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h₂ _ hx₂) (h₁ _ fun h => hx (.inl h))
    _ = ε := add_halves ε

end Tends

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space M]

/-- As `exists_regular_on_family`, and a point which moves stays in a member of the open family
that contains it. -/
theorem exists_regular_on_family_moving {ι : Type*} (G : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet G) {R U : ι → Set M} (hR : ∀ i, IsCompact (R i))
    (hU : ∀ i, IsOpen (U i)) (hRU : ∀ i, R i ⊆ U i) (hfin : LocallyFinite U)
    (hd : Pairwise (Disjoint on U)) :
    ∃ H : M ≃ₜ M, EqOn H id P ∧ P ∪ ⋃ i, R i ⊆ regularSet (H.trans G) ∧
      ∀ x, H x = x ∨ ∃ i, x ∈ U i ∧ H x ∈ U i := by
  classical
  choose T C hC hCU hT hTP hreg _ using fun i =>
    exists_regular_on_compact G hP hPr (hR i) (hU i) (hRU i)
  have hCcl : ∀ i, IsClosed (C i) := fun i => (hC i).isClosed
  obtain ⟨H, hH, hH'⟩ := Homeomorph.exists_eq_of_disjoint_supports T hCcl (hfin.subset hCU)
    (fun i j hij => (hd hij).mono (hCU i) (hCU j)) hT
  have hsep : ∀ {i x}, x ∈ U i → ∀ j, j ≠ i → x ∉ C j := fun hx j hj hxC =>
    disjoint_left.1 (hd hj) (hCU j hxC) hx
  have hnear : ∀ i x, (∀ j, j ≠ i → x ∉ C j) → x ∈ regularSet ((T i).trans G) →
      x ∈ regularSet (H.trans G) := fun i x hx hx' => by
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq hx' ?_
    filter_upwards [(hfin.subset hCU).iInter_compl_mem_nhds hCcl x] with y hy
    exact congrArg G (hH i y fun j hj => mem_iInter₂.1 hy j (hx j hj))
  have hoff : ∀ x, (∀ i, x ∉ C i) → x ∈ regularSet G → x ∈ regularSet (H.trans G) :=
    fun x hx hx' => by
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq hx' ?_
      filter_upwards [(hfin.subset hCU).iInter_compl_mem_nhds hCcl x] with y hy
      exact congrArg G (hH' y fun j => mem_iInter₂.1 hy j (hx j))
  refine ⟨H, fun x hx => ?_, union_subset (fun x hx => ?_) (iUnion_subset fun i x hx => ?_),
    fun x => ?_⟩
  · by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := h
      rw [hH i x (hsep (hCU i hi))]
      exact hTP i hx
    · exact hH' x (not_exists.1 h)
  · by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := h
      exact hnear i x (hsep (hCU i hi)) (hreg i (.inl hx))
    · exact hoff x (not_exists.1 h) (hPr hx)
  · exact hnear i x (hsep (hRU i hx)) (hreg i (.inr hx))
  · by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := h
      refine .inr ⟨i, hCU i hi, ?_⟩
      rw [hH i x (hsep (hCU i hi))]
      exact hCU i (Homeomorph.apply_mem_of_eq_id_off (hT i) hi)
    · exact .inl (hH' x (not_exists.1 h))

/-- Cells of a grid of a given mesh in an open piece: finitely many meet a small open set. -/
theorem finite_grid_indices {k : ℕ} (c : Fin k → ℝ) (b : ℝ) :
    {z : Fin k → ℤ | ∀ j, |c j - z j| < b}.Finite := by
  refine (Set.Finite.pi fun j => Set.finite_Icc ⌊c j - b⌋ ⌈c j + b⌉).subset fun z hz j _ => ?_
  constructor
  · have := (abs_lt.1 (hz j)).2
    exact Int.floor_le_iff.2 (by linarith)
  · have := (abs_lt.1 (hz j)).1
    exact Int.le_ceil_iff.2 (by linarith)

/-- **Controlled smoothing.**  After a motion of the source that fixes a given closed set, on
which nothing needs correction, and dies away at the end, a homeomorphism of smooth
three-manifolds is a local diffeomorphism everywhere. -/
theorem exists_regular_tendsToIdAtEnd [SecondCountableTopology M] (G : M ≃ₜ N) {P : Set M}
    (hP : IsClosed P) (hPr : P ⊆ regularSet G) {k : ℕ} (e : M → Fin k → ℝ) (he : Continuous e) :
    ∃ T : M ≃ₜ M, EqOn T id P ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T.trans G) ∧
      TendsToIdAtEnd e T := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  set L : CompactExhaustion M := (CompactExhaustion.choice M).shiftr
  have hL0 : L 0 = ∅ := rfl
  let Rs : ℕ → Set M := fun n => L (n + 1) \ interior (L n)
  let Us : ℕ → Set M := fun n => interior (L (n + 2)) \ L (n - 1)
  let R : ℕ × (Fin k → ℤ) → Set M := fun i =>
    Rs i.1 ∩ {x | ∀ j, |e x j * 2 ^ i.1 - i.2 j| ≤ 1 / 2}
  let U : ℕ × (Fin k → ℤ) → Set M := fun i =>
    Us i.1 ∩ {x | ∀ j, |e x j * 2 ^ i.1 - i.2 j| < 1}
  have hcoord : ∀ (i : ℕ × (Fin k → ℤ)) (j : Fin k),
      Continuous fun x => |e x j * 2 ^ i.1 - i.2 j| := fun i j => by fun_prop
  have hRc : ∀ i, IsCompact (R i) := fun i =>
    ((L.isCompact _).diff isOpen_interior).inter_right <| by
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (hcoord i j) continuous_const
  have hUo : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_interior.sdiff (L.isCompact _).isClosed).inter <| by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt (hcoord i j) continuous_const
  have hRsU : ∀ n, Rs n ⊆ Us n := by
    rintro n x ⟨hx, hx'⟩
    refine ⟨L.subset_interior_succ _ hx, fun h => ?_⟩
    rcases n with _ | m
    · simp [hL0] at h
    · exact hx' (L.subset_interior_succ _ h)
  have hRU : ∀ i, R i ⊆ U i := fun i x hx =>
    ⟨hRsU _ hx.1, fun j => (hx.2 j).trans_lt (by norm_num)⟩
  have hcov : ∀ x, ∃ i, x ∈ R i := by
    intro x
    have hex := L.exists_mem x
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
      rcases h : Nat.find hex with _ | m
      · exact absurd (h ▸ Nat.find_spec hex) (by simp [hL0])
      · exact ⟨m, rfl⟩
    exact ⟨(m, fun j => round (e x j * 2 ^ m)), ⟨hm ▸ Nat.find_spec hex,
      fun h => Nat.find_min hex (hm ▸ m.lt_succ_self) (interior_subset h)⟩,
      fun j => abs_sub_round _⟩
  have hfin : LocallyFinite U := by
    intro x
    obtain ⟨l, hl⟩ := L.exists_mem x
    refine ⟨interior (L (l + 1)) ∩ e ⁻¹' ball (e x) 1,
      inter_mem (isOpen_interior.mem_nhds (L.subset_interior_succ _ hl))
        (he.continuousAt.preimage_mem_nhds (ball_mem_nhds _ one_pos)), ?_⟩
    refine ((finite_Iic (l + 1)).biUnion fun n _ => (finite_singleton n).prod
      (finite_grid_indices (fun j => e x j * 2 ^ n) (2 ^ n + 1))).subset ?_
    rintro ⟨n, z⟩ ⟨y, hyU, hy, hye⟩
    refine mem_iUnion₂.2 ⟨n, ?_, rfl, fun j => ?_⟩
    · by_contra h
      exact hyU.1.2 (L.subset (show l + 1 ≤ n - 1 by simp only [mem_Iic] at h; omega)
        (interior_subset hy))
    · have h₁ : |e x j - e y j| < 1 := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (dist_le_pi_dist _ _ j).trans_lt (by simpa using hye)
      have h₂ : |e x j * 2 ^ n - e y j * 2 ^ n| < 2 ^ n := by
        rw [← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ n by positivity)]
        exact mul_lt_of_lt_one_left (by positivity) h₁
      calc |e x j * 2 ^ n - z j|
          ≤ |e x j * 2 ^ n - e y j * 2 ^ n| + |e y j * 2 ^ n - z j| := abs_sub_le _ _ _
        _ < 2 ^ n + 1 := add_lt_add h₂ (hyU.2 j)
  let col : ℕ × (Fin k → ℤ) → ZMod 3 × (Fin k → ZMod 2) := fun i =>
    ((i.1 : ZMod 3), fun j => (i.2 j : ZMod 2))
  have hdis : ∀ i i', col i = col i' → i ≠ i' → Disjoint (U i) (U i') := by
    rintro ⟨n, z⟩ ⟨n', z'⟩ hc hne
    refine disjoint_left.2 fun x hx hx' => ?_
    have hn : n % 3 = n' % 3 := (ZMod.natCast_eq_natCast_iff' n n' 3).1 (congrArg Prod.fst hc)
    rcases lt_trichotomy n n' with h | rfl | h
    · exact hx'.1.2 (L.subset (show n + 2 ≤ n' - 1 by omega) (interior_subset hx.1.1))
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h : z = z' => hne (by rw [h])
      have h₂ : z j % 2 = z' j % 2 :=
        (ZMod.intCast_eq_intCast_iff' (z j) (z' j) 2).1 (congrFun (congrArg Prod.snd hc) j)
      have h₁ := hx.2 j
      have h₁' := hx'.2 j
      rw [abs_lt] at h₁ h₁'
      have hlt : |(z j : ℝ) - z' j| < 2 := abs_lt.2 ⟨by linarith [h₁.2, h₁'.1],
        by linarith [h₁.1, h₁'.2]⟩
      have hlt' : |z j - z' j| < 2 := by exact_mod_cast hlt
      rw [abs_lt] at hlt'
      omega
    · exact hx.1.2 (L.subset (show n' + 2 ≤ n - 1 by omega) (interior_subset hx'.1.1))
  have key : ∀ s : Finset (ZMod 3 × (Fin k → ZMod 2)), ∃ T : M ≃ₜ M, EqOn T id P ∧
      TendsToIdAtEnd e T ∧
      P ∪ ⋃ i ∈ {i | col i ∈ s}, R i ⊆ regularSet (T.trans G) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl M, fun _ _ => rfl, tendsToIdAtEnd_refl e, by
        simpa [show ((Homeomorph.refl M).trans G : M → N) = G from rfl] using hPr⟩
    | @insert c s _ ih =>
      obtain ⟨T, hTP, hTe, hT⟩ := ih
      have hQ : IsClosed (P ∪ ⋃ i ∈ {i | col i ∈ s}, R i) := by
        refine hP.union ?_
        rw [biUnion_eq_iUnion]
        exact ((hfin.subset hRU).comp_injective Subtype.val_injective).isClosed_iUnion
          fun i => (hRc _).isClosed
      obtain ⟨H, hHQ, hH, hHmov⟩ := exists_regular_on_family_moving (T.trans G) hQ hT
        (R := fun i : {i // col i = c} => R i.1) (U := fun i => U i.1)
        (fun _ => hRc _) (fun _ => hUo _) (fun _ => hRU _)
        (hfin.comp_injective Subtype.val_injective)
        fun i i' hii => hdis _ _ (i.2.trans i'.2.symm) fun h => hii (Subtype.ext h)
      refine ⟨H.trans T, fun x hx => (congrArg T (hHQ (.inl hx))).trans (hTP hx),
        TendsToIdAtEnd.trans ?_ hTe, fun x hx => ?_⟩
      · intro ε hε
        obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
        refine ⟨L (n₀ + 2), L.isCompact _, fun x hx => ?_⟩
        rcases hHmov x with h | ⟨⟨⟨n, z⟩, _⟩, hxU, hxU'⟩
        · rw [h, dist_self]; exact hε
        · have hn : n₀ ≤ n := by
            by_contra h
            exact hx (L.subset (show n + 2 ≤ n₀ + 2 by omega) (interior_subset hxU.1.1))
          refine (dist_pi_lt_iff hε).2 fun j => ?_
          have h₂ : |e (H x) j * 2 ^ n - e x j * 2 ^ n| < 2 := by
            calc |e (H x) j * 2 ^ n - e x j * 2 ^ n|
                ≤ |e (H x) j * 2 ^ n - z j| + |(z j : ℝ) - e x j * 2 ^ n| := abs_sub_le _ _ _
              _ < 1 + 1 := add_lt_add (hxU'.2 j) (by rw [abs_sub_comm]; exact hxU.2 j)
              _ = 2 := by norm_num
          rw [← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ n by positivity)] at h₂
          rw [Real.dist_eq]
          have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ n₀ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
          have h₃ : |e (H x) j - e x j| < 2 * (1 / 2 : ℝ) ^ n := by
            rw [div_pow, one_pow, mul_one_div, lt_div_iff₀ (by positivity)]
            exact h₂
          linarith
      · rcases hx with hx | hx
        · exact hH (.inl (.inl hx))
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
          rcases Finset.mem_insert.1 (show col i ∈ insert c s from hi) with hc | hs
          · exact hH (.inr (mem_iUnion.2 ⟨⟨i, hc⟩, hxi⟩))
          · exact hH (.inl (.inr (mem_iUnion₂.2 ⟨i, hs, hxi⟩)))
  obtain ⟨T, hTP, hTe, hT⟩ := key Finset.univ
  refine ⟨T, hTP, fun x => ?_, hTe⟩
  obtain ⟨i, hi⟩ := hcov x
  exact hT (.inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ (col i), hi⟩))

end Manifold3.SmoothUniqueness
