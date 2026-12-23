/-
Forks along coloured trees, on the sticks of a row of lollipops.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegForks
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopCount
import Canon.Bridge.Proofs.GilmerMasbaum.TreeColours

/-!
# Trees of forks

A coloured tree joins its leaves by forks.  Over a subring that holds the loop value and the
quantum integers below the order with their inverses these trees are integral, and two trees on one
bracketing and one row of leaves pair to zero unless they are equal, and then to a unit of the
subring.  So do the rows of forks from sticks to the petals of their loops, and a comb is such a row
on a path of forks.

## Main definitions

* `Canon.StrandShift.treeFork`, `Canon.StrandShift.treeMerge`
* `Canon.StrandShift.stickForks`, `Canon.StrandShift.stickMerges`

## Main results

* `Canon.TL.exists_treeMerge_mul_treeFork`
* `Canon.TL.exists_stickMerges_mul_stickForks`
* `Canon.TL.stickForks_mul_forkPath`, `Canon.TL.mergePath_mul_stickMerges`
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (petalSize bundleSize sum_range_eq_bundleSize)

namespace Canon

namespace StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)

/-- The leaves of a coloured tree joined by forks down to its root. -/
def treeFork (q : Kˣ) : ColourTree → R
  | .leaf s => S.projection q s
  | .node c l r => treeFork q l * S.sh l.root (treeFork q r) * S.forkOf q l.root r.root c

/-- The leaves of a coloured tree joined by merges to its root. -/
def treeMerge (q : Kˣ) : ColourTree → R
  | .leaf s => S.projection q s
  | .node c l r => S.mergeOf q l.root r.root c * (S.sh l.root (treeMerge q r) * treeMerge q l)

/-- The forks from a row of sticks of colours `s` to the pairs of bundles of colours `a`. -/
def stickForks (q : Kˣ) (a s : ℕ → ℕ) : ℕ → R
  | 0 => 1
  | t + 1 => stickForks q a s t *
      S.sh (∑ i ∈ range t, s i) (S.forkOf q (a t) (a t) (s t))

/-- The merges of the pairs of bundles of colours `a` to a row of sticks of colours `s`. -/
def stickMerges (q : Kˣ) (a s : ℕ → ℕ) : ℕ → R
  | 0 => 1
  | t + 1 => S.sh (∑ i ∈ range t, s i) (S.mergeOf q (a t) (a t) (s t)) * stickMerges q a s t

end StrandShift

namespace ColourTree

/-- The sum of the colours of the leaves. -/
def leafSum (T : ColourTree) : ℕ := ∑ t ∈ range T.shape.size, T.leafColour t

theorem leafSum_leaf (s : ℕ) : (ColourTree.leaf s).leafSum = s := by
  simp [leafSum, shape, Bracketing.size, leafColour]

theorem leafSum_node (c : ℕ) (l r : ColourTree) :
    (ColourTree.node c l r).leafSum = l.leafSum + r.leafSum := by
  simp only [leafSum, shape, Bracketing.size]
  rw [sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun t _ => ?_)
  · rw [leafColour, if_pos (mem_range.1 ht)]
  · rw [leafColour, if_neg (by omega), Nat.add_sub_cancel_left]

end ColourTree

namespace TL

variable {K : Type*} [Field K] {R : Subring K} {δ : K} {q : Kˣ} {r k : ℕ} {a s s' p : ℕ → ℕ}

/-- A row of forks only sees the sticks of the row, and so does a row of merges. -/
theorem stickForks_congr : ∀ {N : ℕ}, (∀ t < N, s t = s' t) →
    (stableStrands δ).stickForks q a s N = (stableStrands δ).stickForks q a s' N ∧
      (stableStrands δ).stickMerges q a s N = (stableStrands δ).stickMerges q a s' N
  | 0, _ => ⟨rfl, rfl⟩
  | N + 1, h => by
    obtain ⟨h₁, h₂⟩ := stickForks_congr (N := N) fun t ht => h t (by omega)
    simp only [StrandShift.stickForks, StrandShift.stickMerges, h₁, h₂, h N (by omega),
      sum_congr rfl fun i hi => h i (Nat.lt_succ_of_lt (mem_range.1 hi))]
    exact ⟨trivial, trivial⟩

variable (hδR : δ ∈ R) (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R)
  (hδ : δ = -qInt q 2) (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0) (hkr : k + 2 ≤ r)
include hδR hR hkr

/-- A tree of forks and its tree of merges are integral. -/
theorem treeFork_mem_stableIntegralHoms : ∀ {T : ColourTree}, T.IsAdmissible k →
    (stableStrands δ).treeFork q T ∈ stableIntegralHoms R δ T.root T.leafSum ∧
      (stableStrands δ).treeMerge q T ∈ stableIntegralHoms R δ T.leafSum T.root
  | .leaf c, (h : c ≤ k) => by
    rw [ColourTree.leafSum_leaf]
    simp only [ColourTree.root]
    exact ⟨projection_mem_stableIntegralHoms hδR hR (by omega),
      projection_mem_stableIntegralHoms hδR hR (by omega)⟩
  | .node c L M, ⟨hv, hL, hM⟩ => by
    obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex hv
    obtain ⟨hL₁, hL₂⟩ := treeFork_mem_stableIntegralHoms hL
    obtain ⟨hM₁, hM₂⟩ := treeFork_mem_stableIntegralHoms hM
    rw [ColourTree.leafSum_node, show (ColourTree.node c L M).root = c from rfl,
      StrandShift.treeFork, StrandShift.treeMerge,
      StrandShift.forkOf_eq q _ ha hb hc, StrandShift.mergeOf_eq q _ ha hb hc]
    exact ⟨mul_mem_stableIntegralHoms hδR (mul_mem_stableIntegralHoms hδR
        (pad_mem_stableIntegralHoms (k := M.leafSum) rfl rfl hL₁)
        (sh_mem_stableIntegralHoms L.root hM₁))
        (fork_mem_stableIntegralHoms hδR hR ha hb hc (by omega) (by omega) (by omega)),
      mul_mem_stableIntegralHoms hδR
        (merge_mem_stableIntegralHoms hδR hR ha hb hc (by omega) (by omega) (by omega))
        (mul_mem_stableIntegralHoms hδR (sh_mem_stableIntegralHoms L.root hM₂)
          (pad_mem_stableIntegralHoms (k := M.leafSum) rfl rfl hL₂))⟩

/-- A row of forks to petals is integral, and so is its row of merges. -/
theorem stickForks_mem_stableIntegralHoms : ∀ {N : ℕ},
    (∀ t < N, truncatedCG k (a t) (a t) (s t) = 1) →
    (stableStrands δ).stickForks q a s N ∈
        stableIntegralHoms R δ (∑ t ∈ range N, s t) (∑ t ∈ range N, (a t + a t)) ∧
      (stableStrands δ).stickMerges q a s N ∈
        stableIntegralHoms R δ (∑ t ∈ range N, (a t + a t)) (∑ t ∈ range N, s t)
  | 0, _ => ⟨one_mem_stableIntegralHoms 0, one_mem_stableIntegralHoms 0⟩
  | N + 1, h => by
    obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex (h N (by omega))
    obtain ⟨h₁, h₂⟩ := stickForks_mem_stableIntegralHoms (N := N) fun t ht => h t (by omega)
    rw [StrandShift.stickForks, StrandShift.stickMerges, StrandShift.forkOf_eq q _ ha hb hc,
      StrandShift.mergeOf_eq q _ ha hb hc]
    exact ⟨mul_mem_stableIntegralHoms hδR
        (pad_mem_stableIntegralHoms (k := a N + a N) rfl (sum_range_succ _ N).symm h₁)
        (pad_mem_stableIntegralHoms (k := 0) (by rw [sum_range_succ]; omega) rfl
          (sh_mem_stableIntegralHoms _
            (fork_mem_stableIntegralHoms hδR hR ha hb hc (by omega) (by omega) (by omega)))),
      mul_mem_stableIntegralHoms hδR
        (pad_mem_stableIntegralHoms (k := 0) rfl (by rw [sum_range_succ]; omega)
          (sh_mem_stableIntegralHoms _
            (merge_mem_stableIntegralHoms hδR hR ha hb hc (by omega) (by omega) (by omega))))
        (pad_mem_stableIntegralHoms (k := a N + a N) (sum_range_succ _ N).symm rfl h₂)⟩

include hδ hq

omit hδR hR hkr hq in
/-- The idempotents of the bundles of a row are the idempotent of all but the last and that of
the last. -/
theorem stableOf_bundleIdem_succ (s : ℕ → ℕ) (N : ℕ) :
    stableOf (bundleIdem δ fun i : Fin (N + 1) => s i) =
      (stableStrands δ).sh (∑ t ∈ range N, s t) ((stableStrands δ).projection q (s N)) *
        stableOf (bundleIdem δ fun i : Fin N => s i) := by
  rw [sum_range_eq_bundleSize (fun i : Fin N => s i) fun i => rfl,
    projection_stableStrands q hδ, ← stableOf_tensorHom]
  rfl

/-- A tree of forks absorbs the idempotents of its leaves. -/
theorem sh_projection_mul_treeFork : ∀ {T : ColourTree}, T.IsAdmissible k → ∀ t < T.shape.size,
    (stableStrands δ).sh (∑ i ∈ range t, T.leafColour i)
        ((stableStrands δ).projection q (T.leafColour t)) * (stableStrands δ).treeFork q T =
      (stableStrands δ).treeFork q T
  | .leaf c, (h : c ≤ k), t, ht => by
    obtain rfl : t = 0 := by simpa [ColourTree.shape, Bracketing.size] using ht
    simp only [sum_range_zero, StrandShift.sh_zero, ColourTree.leafColour, if_true,
      StrandShift.treeFork]
    exact (stableStrands δ).projection_mul_self hδ hq (by omega)
  | .node c L M, ⟨hv, hL, hM⟩, t, ht => by
    simp only [ColourTree.shape, Bracketing.size] at ht
    rw [StrandShift.treeFork, ← mul_assoc, ← mul_assoc]
    rcases Nat.lt_or_ge t L.shape.size with h | h
    · have hlow : ∀ i ≤ t, (ColourTree.node c L M).leafColour i = L.leafColour i := fun i hi => by
        rw [ColourTree.leafColour, if_pos (by omega)]
      rw [sum_congr rfl fun i hi => hlow i (mem_range.1 hi).le, hlow t le_rfl,
        sh_projection_mul_treeFork hL t h]
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
      have hhigh : ∀ i, (ColourTree.node c L M).leafColour (L.shape.size + i) = M.leafColour i :=
        fun i => by rw [ColourTree.leafColour, if_neg (by omega), Nat.add_sub_cancel_left]
      have hsum : ∑ i ∈ range (L.shape.size + u), (ColourTree.node c L M).leafColour i =
          L.leafSum + ∑ i ∈ range u, M.leafColour i := by
        rw [sum_range_add]
        exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by
          rw [ColourTree.leafColour, if_pos (mem_range.1 hi)]) (sum_congr rfl fun i _ => hhigh i)
      rw [hsum, hhigh, ← (stableStrands δ).sh_sh rfl, projection_stableStrands q hδ, sh_stableOf,
        sh_mul_of_mem_stableHoms (mem_stableHoms_of_mem_stableIntegralHoms
          (treeFork_mem_stableIntegralHoms hδR hR hkr hL).1),
        mul_assoc ((stableStrands δ).treeFork q L), ← map_mul, ← sh_stableOf,
        ← projection_stableStrands q hδ, sh_projection_mul_treeFork hM u (by omega)]

/-- The idempotents of the leaves fix a tree of forks. -/
theorem stableOf_bundleIdem_mul_treeFork {T : ColourTree} (hT : T.IsAdmissible k) {N : ℕ}
    (hN : T.shape.size = N) (hs : ∀ t < N, T.leafColour t = s t) :
    stableOf (bundleIdem δ fun i : Fin N => s i) * (stableStrands δ).treeFork q T =
      (stableStrands δ).treeFork q T := by
  subst hN
  have := stableOf_bundleIdem_mul (q := q) hδ (b := T.leafColour)
    (fun i : Fin T.shape.size => s i) (fun i => hs i i.isLt) 0
    ((stableStrands δ).treeFork q T) fun t ht => by
      rw [Nat.zero_add]
      exact sh_projection_mul_treeFork hδR hR hδ hq hkr hT t ht
  rwa [StrandShift.sh_zero] at this

omit hδR in
/-- Trees on one bracketing and one row of leaves pair to zero unless they are equal, and then to
a unit of the subring times the idempotent of the root. -/
theorem exists_treeMerge_mul_treeFork : ∀ {T T' : ColourTree}, T.IsAdmissible k →
    T'.IsAdmissible k → T'.shape = T.shape →
    (∀ t < T.shape.size, T'.leafColour t = T.leafColour t) →
    ∃ u : K, (stableStrands δ).treeMerge q T' * (stableStrands δ).treeFork q T =
        u • (stableStrands δ).projection q T.root ∧
      (T' ≠ T → u = 0) ∧ (T' = T → u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R)
  | .leaf c, .leaf c', (h : c ≤ k), _, _, hs => by
    obtain rfl : c' = c := by
      simpa [ColourTree.leafColour] using hs 0 (by simp [ColourTree.shape, Bracketing.size])
    refine ⟨1, ?_, fun hne => absurd rfl hne, fun _ => ⟨one_ne_zero, one_mem _, by simp⟩⟩
    rw [StrandShift.treeMerge, StrandShift.treeFork,
      (stableStrands δ).projection_mul_self hδ hq (by omega), one_smul]
    rfl
  | .leaf _, .node _ _ _, _, _, e, _ => by simp [ColourTree.shape] at e
  | .node _ _ _, .leaf _, _, _, e, _ => by simp [ColourTree.shape] at e
  | .node c L M, .node c' L' M', ⟨hv, hL, hM⟩, ⟨hv', hL', hM'⟩, e, hs => by
    simp only [ColourTree.shape, Bracketing.node.injEq] at e
    obtain ⟨u, hu, hu0, hu1⟩ := exists_treeMerge_mul_treeFork hL hL' e.1 fun t ht => by
      have := hs t (by simp only [ColourTree.shape, Bracketing.size]; omega)
      rwa [ColourTree.leafColour, ColourTree.leafColour, e.1, if_pos ht, if_pos ht] at this
    obtain ⟨v, hv'', hv0, hv1⟩ := exists_treeMerge_mul_treeFork hM hM' e.2 fun t ht => by
      have := hs (L.shape.size + t) (by simp only [ColourTree.shape, Bracketing.size]; omega)
      rwa [ColourTree.leafColour, ColourTree.leafColour, e.1, if_neg (by omega),
        if_neg (by omega), Nat.add_sub_cancel_left] at this
    obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex hv
    have hfix₁ : (stableStrands δ).projection q L.root *
        (stableStrands δ).forkOf q L.root M.root c =
          (stableStrands δ).forkOf q L.root M.root c := by
      rw [StrandShift.forkOf_eq q _ ha hb hc]
      exact (stableStrands δ).projection_mul_fork hδ hq ha (by omega)
    have hfix₂ : (stableStrands δ).sh L.root ((stableStrands δ).projection q M.root) *
        (stableStrands δ).forkOf q L.root M.root c =
          (stableStrands δ).forkOf q L.root M.root c := by
      rw [StrandShift.forkOf_eq q _ ha hb hc]
      exact (stableStrands δ).sh_projection_mul_fork hδ hq ha hb (by omega)
    have hstep : (stableStrands δ).treeMerge q (.node c' L' M') *
        (stableStrands δ).treeFork q (.node c L M) = u •
        ((stableStrands δ).mergeOf q L'.root M'.root c' *
          ((stableStrands δ).sh L'.root ((stableStrands δ).treeMerge q M') *
            ((stableStrands δ).projection q L.root *
              ((stableStrands δ).sh L.root ((stableStrands δ).treeFork q M) *
                (stableStrands δ).forkOf q L.root M.root c)))) := by
      simp only [StrandShift.treeMerge, StrandShift.treeFork, mul_assoc]
      rw [← mul_assoc ((stableStrands δ).treeMerge q L'), hu, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm]
    by_cases hLe : L' = L
    swap
    · refine ⟨0, ?_, fun _ => rfl, fun e => (hLe (ColourTree.node.inj e).2.1).elim⟩
      rw [hstep, hu0 hLe, zero_smul, zero_smul]
    subst hLe
    have hmid : (stableStrands δ).sh L'.root ((stableStrands δ).treeMerge q M') *
        ((stableStrands δ).projection q L'.root *
          ((stableStrands δ).sh L'.root ((stableStrands δ).treeFork q M) *
            (stableStrands δ).forkOf q L'.root M.root c)) =
          v • (stableStrands δ).forkOf q L'.root M.root c := by
      rw [← mul_assoc ((stableStrands δ).projection q L'.root),
        (stableStrands δ).projection_comm q _ le_rfl, mul_assoc, hfix₁, ← mul_assoc, ← map_mul,
        hv'', map_smul, smul_mul_assoc, hfix₂]
    rw [hmid, mul_smul_comm, smul_smul] at hstep
    by_cases hMe : M' = M
    swap
    · refine ⟨0, ?_, fun _ => rfl, fun e => (hMe (ColourTree.node.inj e).2.2).elim⟩
      rw [hstep, hv0 hMe, mul_zero, zero_smul, zero_smul]
    subst hMe
    obtain ⟨w, hw, hw0, hw1⟩ := exists_mergeOf_mul_forkOf hR hδ hq hkr hv hv'
    rw [hw, smul_smul] at hstep
    refine ⟨u * v * w, hstep, fun hne => ?_, fun e => ?_⟩
    · rw [hw0 fun e => hne (by rw [e]), mul_zero]
    · obtain ⟨u0, uR, uR'⟩ := hu1 rfl
      obtain ⟨v0, vR, vR'⟩ := hv1 rfl
      obtain ⟨w0, wR, wR'⟩ := hw1 (ColourTree.node.inj e).1
      exact ⟨mul_ne_zero (mul_ne_zero u0 v0) w0, mul_mem (mul_mem uR vR) wR, by
        rw [mul_inv, mul_inv]; exact mul_mem (mul_mem uR' vR') wR'⟩

omit hδR in
/-- Rows of forks and of merges to the same petals pair to zero unless the sticks agree, and then
to a unit of the subring times the idempotents of the sticks. -/
theorem exists_stickMerges_mul_stickForks : ∀ {N : ℕ},
    (∀ t < N, truncatedCG k (a t) (a t) (s t) = 1) →
    (∀ t < N, truncatedCG k (a t) (a t) (s' t) = 1) →
    ∃ u : K, (stableStrands δ).stickMerges q a s' N * (stableStrands δ).stickForks q a s N =
        u • stableOf (bundleIdem δ fun i : Fin N => s i) ∧
      ((¬∀ t < N, s' t = s t) → u = 0) ∧ ((∀ t < N, s' t = s t) → u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R)
  | 0, _, _ => by
    refine ⟨1, ?_, fun h => (h fun t ht => absurd ht t.not_lt_zero).elim,
      fun _ => ⟨one_ne_zero, one_mem _, by simp [one_mem]⟩⟩
    rw [show stableOf (bundleIdem δ fun i : Fin 0 => s i) = stableOf (𝟙 (TLCat.of δ 0)) from rfl,
      stableOf_id]
    simp [StrandShift.stickMerges, StrandShift.stickForks]
  | N + 1, hs, hs' => by
    obtain ⟨u, hu, hu0, hu1⟩ := exists_stickMerges_mul_stickForks (N := N)
      (fun t ht => hs t (by omega)) fun t ht => hs' t (by omega)
    have hstep : (stableStrands δ).stickMerges q a s' (N + 1) *
        (stableStrands δ).stickForks q a s (N + 1) = u •
        ((stableStrands δ).sh (∑ i ∈ range N, s' i)
            ((stableStrands δ).mergeOf q (a N) (a N) (s' N)) *
          (stableOf (bundleIdem δ fun i : Fin N => s i) *
            (stableStrands δ).sh (∑ i ∈ range N, s i)
              ((stableStrands δ).forkOf q (a N) (a N) (s N)))) := by
      simp only [StrandShift.stickMerges, StrandShift.stickForks, mul_assoc]
      rw [← mul_assoc ((stableStrands δ).stickMerges q a s' N), hu, smul_mul_assoc, mul_smul_comm]
    by_cases hold : ∀ t < N, s' t = s t
    swap
    · refine ⟨0, ?_, fun _ => rfl, fun e => (hold fun t ht => e t (by omega)).elim⟩
      rw [hstep, hu0 hold, zero_smul, zero_smul]
    obtain ⟨v, hv, hv0, hv1⟩ := exists_mergeOf_mul_forkOf hR hδ hq hkr (hs N (by omega))
      (hs' N (by omega))
    obtain ⟨f, hf⟩ := mergeOf_mem_stableHoms (δ := δ) (q := q) hδ (hs' N (by omega))
    have hP : stableOf (bundleIdem δ fun i : Fin N => s i) ∈
        stableHoms δ (∑ i ∈ range N, s i) (∑ i ∈ range N, s i) := by
      rw [sum_range_eq_bundleSize (fun i : Fin N => s i) fun i => rfl]
      exact stableOf_mem _
    rw [sum_congr rfl fun i hi => hold i (mem_range.1 hi), ← mul_assoc, ← hf,
      sh_mul_of_mem_stableHoms hP, hf, mul_assoc, ← map_mul, hv, map_smul, mul_smul_comm,
      smul_smul] at hstep
    refine ⟨u * v, ?_, fun hne => ?_, fun e => ?_⟩
    · rw [hstep, stableOf_bundleIdem_succ hδ s N, projection_stableStrands q hδ,
        ← sh_mul_of_mem_stableHoms hP]
    · rw [hv0 fun e => hne fun t ht => (Nat.lt_succ_iff_lt_or_eq.1 ht).elim (hold t)
        (by rintro rfl; exact e), mul_zero]
    · obtain ⟨u0, uR, uR'⟩ := hu1 hold
      obtain ⟨v0, vR, vR'⟩ := hv1 (e N (by omega))
      exact ⟨mul_ne_zero u0 v0, mul_mem uR vR, by rw [mul_inv]; exact mul_mem uR' vR'⟩

/-- The idempotent of a row of petals fixes a row of forks to them. -/
theorem stableOf_petalIdem_mul_stickForks : ∀ {g : ℕ} (b : Fin g → ℕ),
    (∀ j : Fin g, a j = b j) → (∀ t < g, truncatedCG k (a t) (a t) (s t) = 1) →
    stableOf (petalIdem δ b) * (stableStrands δ).stickForks q a s g =
      (stableStrands δ).stickForks q a s g
  | 0, b, _, _ => by
    rw [show stableOf (petalIdem δ b) = stableOf (𝟙 (TLCat.of δ 0)) from rfl, stableOf_id, one_mul]
  | g + 1, b, hb, hs => by
    have e : stableOf (petalIdem δ b) = stableOf (tensorHom δ (tensorHom δ
        (petalIdem δ fun j => b j.castSucc) (jonesWenzl δ (b (Fin.last g))).asHom)
          (jonesWenzl δ (b (Fin.last g))).asHom) := rfl
    obtain ⟨x, y, z, ha, hb', hc, hl⟩ := exists_vertex (hs g (by omega))
    have hF := mem_stableHoms_of_mem_stableIntegralHoms
      (stickForks_mem_stableIntegralHoms hδR hR hkr (N := g) (a := a) (s := s)
        fun t ht => hs t (by omega)).1
    have hsum : ∑ t ∈ range g, (a t + a t) = petalSize fun j => b j.castSucc :=
      sum_range_add_self_eq_petalSize _ fun j => hb j.castSucc
    rw [hsum] at hF
    have hg : b (Fin.last g) = a g := (hb (Fin.last g)).symm
    have hproj : (stableStrands δ).projection q (a g) = stableOf (jonesWenzl δ (a g)).asHom :=
      projection_stableStrands q hδ _
    rw [e, stableOf_tensorHom, stableOf_tensorHom, hg, ← hproj, StrandShift.stickForks,
      StrandShift.forkOf_eq q _ ha hb' hc]
    simp only [mul_assoc]
    rw [← mul_assoc (stableOf (petalIdem δ fun j => b j.castSucc)),
      stableOf_petalIdem_mul_stickForks (fun j => b j.castSucc) (fun j => hb j.castSucc)
        fun t ht => hs t (by omega),
      ← mul_assoc ((stableStrands δ).sh (petalSize _) _) ((stableStrands δ).stickForks q a s g),
      hproj, sh_mul_of_mem_stableHoms hF, mul_assoc, ← map_mul, ← hproj,
      (stableStrands δ).projection_mul_fork hδ hq ha (by omega), ← mul_assoc,
      ← (stableStrands δ).sh_sh rfl, hproj, sh_stableOf, sh_mul_of_mem_stableHoms hF, mul_assoc,
      ← map_mul, ← sh_stableOf, ← hproj,
      (stableStrands δ).sh_projection_mul_fork hδ hq ha hb' (by omega)]

omit hδR hR hkr hq in
/-- A comb of forks is a row of forks to petals on a path of forks. -/
theorem stickForks_mul_forkPath (hp0 : p 0 = 0) : ∀ {N : ℕ},
    (∀ t < N, truncatedCG k (a t) (a t) (s t) = 1) →
    (∀ t < N, truncatedCG k (p t) (s t) (p (t + 1)) = 1) →
    (stableStrands δ).stickForks q a s N * (stableStrands δ).forkPath q s p N =
      (stableStrands δ).lollipopForkPath q a s p N
  | 0, _, _ => by simp [StrandShift.stickForks, StrandShift.forkPath, StrandShift.lollipopForkPath]
  | N + 1, hs, hp => by
    obtain ⟨f, hf⟩ := forkOf_mem_stableHoms (δ := δ) (q := q) hδ (hs N (by omega))
    have hP := forkPath_mem_stableHoms (δ := δ) (q := q) (b := s) hδ hp0 (N := N)
      fun t ht => hp t (by omega)
    rw [StrandShift.stickForks, StrandShift.forkPath, StrandShift.lollipopForkPath,
      ← stickForks_mul_forkPath hp0 (N := N) (fun t ht => hs t (by omega))
        fun t ht => hp t (by omega)]
    simp only [mul_assoc]
    rw [← mul_assoc ((stableStrands δ).sh _ _), ← hf, sh_mul_of_mem_stableHoms hP, mul_assoc]

omit hδR hR hkr hq in
/-- A comb of merges is a path of merges on a row of merges of petals. -/
theorem mergePath_mul_stickMerges (hp0 : p 0 = 0) : ∀ {N : ℕ},
    (∀ t < N, truncatedCG k (a t) (a t) (s t) = 1) →
    (∀ t < N, truncatedCG k (p t) (s t) (p (t + 1)) = 1) →
    (stableStrands δ).mergePath q s p N * (stableStrands δ).stickMerges q a s N =
      (stableStrands δ).lollipopMergePath q a s p N
  | 0, _, _ => by
    simp [StrandShift.stickMerges, StrandShift.mergePath, StrandShift.lollipopMergePath]
  | N + 1, hs, hp => by
    obtain ⟨f, hf⟩ := mergeOf_mem_stableHoms (δ := δ) (q := q) hδ (hs N (by omega))
    have hP := mergePath_mem_stableHoms (δ := δ) (q := q) (b := s) hδ hp0 (N := N)
      fun t ht => hp t (by omega)
    rw [StrandShift.stickMerges, StrandShift.mergePath, StrandShift.lollipopMergePath,
      ← mergePath_mul_stickMerges hp0 (N := N) (fun t ht => hs t (by omega))
        fun t ht => hp t (by omega)]
    simp only [mul_assoc]
    rw [← mul_assoc ((stableStrands δ).mergePath q s p N), ← hf, ← sh_mul_of_mem_stableHoms hP,
      mul_assoc]

end TL

end Canon

end
