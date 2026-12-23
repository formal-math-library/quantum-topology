/-
Side functions of a closed set along a homotopy of lines.
-/
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Compact

/-!
# Side functions along a homotopy of lines

Let `L` be a set of a space `X` (a *wall*) and `f` a function on `X` which is locally
constant off `L` (a *side function* of the wall).  Let `H : ℝ × ℝ → X` be a homotopy, for
the first variable in `[0, 1]`, between the lines `K₀ = H (0, ·)` and `K₁ = H (1, ·)`.  If
only finitely many of the blocks `H ([0, 1] × [k, k + 1])`, `k : ℤ`, meet the wall, then
`K₀` and `K₁` are on the same side of the wall near both ends of the real line; if `K₀`
misses the wall near its ends and its two ends are on different sides, then `K₁` meets the
wall.  This is the case for a homotopy which is periodic under a deck transformation `g`,
`H (u, t + 1) = g • H (u, t)`, when the translates `g ^ k • L` are locally finite.

* `Separation.eq_of_continuousOn_of_notMem`: a side function takes the same value at the two
  ends of a path which misses the wall.
* `Separation.eventually_cocompact_eq_of_finite`: the two lines are on the same side of the
  wall outside a compact interval.
* `Separation.finite_setOf_exists_mem_of_smul`: for a periodic homotopy and locally finite
  translates of the wall, finitely many blocks of the homotopy meet the wall.
* `Separation.exists_mem_of_finite_of_ne`: the second line meets a wall which the first line
  crosses.
* `Separation.exists_mem_of_periodic_homotopy`: the same for a periodic homotopy and a wall
  whose translates belong to a locally finite family, with the direction of the crossing.
-/

open Set Filter Topology Pointwise

namespace Separation

variable {X β : Type*} [TopologicalSpace X] {L : Set X} {f : X → β}

/-- A function which is locally constant off a set `L` takes the same value at the two ends
of a path which misses `L`. -/
theorem eq_of_continuousOn_of_notMem (hf : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x) {c : ℝ → X}
    {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) (hL : ∀ t ∈ Icc a b, c t ∉ L) :
    f (c a) = f (c b) := by
  have hloc : IsLocallyConstant fun t : Icc a b => f (c t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have ht : Tendsto (fun t : Icc a b => c t) (𝓝 t) (𝓝 (c t)) :=
      (continuousOn_iff_continuous_domRestrict.1 hc).continuousAt
    exact ht.eventually (hf (c t) (hL t t.2))
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace ⟨a, left_mem_Icc.2 hab⟩ ⟨b, right_mem_Icc.2 hab⟩

variable {H : ℝ × ℝ → X}

/-- If only finitely many blocks `H ([0, 1] × [k, k + 1])`, `k : ℤ`, of a homotopy between
the lines `H (0, ·)` and `H (1, ·)` meet a set `L`, then a function which is locally constant
off `L` takes the same values on the two lines outside a compact interval. -/
theorem eventually_cocompact_eq_of_finite (hf : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hfin : {k : ℤ | ∃ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (k : ℝ) (k + 1), H (u, t) ∈ L}.Finite) :
    ∀ᶠ t in cocompact ℝ, f (H (0, t)) = f (H (1, t)) := by
  have hev : ∀ᶠ k : ℤ in cofinite,
      ¬ ∃ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (k : ℝ) (k + 1), H (u, t) ∈ L :=
    hfin.compl_mem_cofinite
  have hfl : Tendsto (Int.floor : ℝ → ℤ) (cocompact ℝ) cofinite := by
    rw [Int.cofinite_eq, cocompact_eq_atBot_atTop]
    exact Tendsto.sup_sup tendsto_floor_atBot tendsto_floor_atTop
  filter_upwards [hfl.eventually hev] with t ht
  refine eq_of_continuousOn_of_notMem hf zero_le_one
    (hH.comp ?_ fun u hu => ⟨hu, mem_univ _⟩)
    fun u hu hmem => ht ⟨u, hu, t, ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩, hmem⟩
  exact (Continuous.prodMk_left t).continuousOn

omit [TopologicalSpace X] in
/-- A map `H` on the plane with `H (u, t + 1) = g • H (u, t)` for an element `g` of a group
acting on the target satisfies `H (u, t + k) = g ^ k • H (u, t)` for every integer `k`. -/
theorem apply_add_intCast_of_smul {G : Type*} [Group G] [MulAction G X] {g : G}
    (hg : ∀ u t, H (u, t + 1) = g • H (u, t)) (k : ℤ) (u t : ℝ) :
    H (u, t + k) = g ^ k • H (u, t) := by
  have hnat : ∀ (n : ℕ) (t : ℝ), H (u, t + n) = g ^ n • H (u, t) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Nat.cast_succ, ← add_assoc, hg, ih, pow_succ', mul_smul]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hnat n t
  · have h := hnat n (t + ((-n : ℤ) : ℝ))
    rw [Int.cast_neg, Int.cast_natCast, neg_add_cancel_right] at h
    rw [Int.cast_neg, Int.cast_natCast, h, zpow_neg, zpow_natCast, inv_smul_smul]

/-- For a homotopy which is periodic under an element `g` of a group acting on the space,
`H (u, t + 1) = g • H (u, t)`, and a set `L` whose translates `g ^ k • L`, `k : ℤ`, are
locally finite on compact sets, only finitely many blocks `H ([0, 1] × [k, k + 1])` of the
homotopy meet `L`. -/
theorem finite_setOf_exists_mem_of_smul {G : Type*} [Group G] [MulAction G X] (g : G)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ)) (hg : ∀ u t, H (u, t + 1) = g • H (u, t))
    (hL : ∀ Q : Set X, IsCompact Q → {k : ℤ | ((g ^ k • L) ∩ Q).Nonempty}.Finite) :
    {k : ℤ | ∃ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (k : ℝ) (k + 1), H (u, t) ∈ L}.Finite := by
  have hQ : IsCompact (H '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hH.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ((hL _ hQ).preimage (neg_injective.injOn)).subset ?_
  rintro k ⟨u, hu, t, ht, hmem⟩
  refine ⟨H (u, t - k), ?_,
    mem_image_of_mem H ⟨hu, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩⟩
  refine ⟨H (u, t), hmem, ?_⟩
  have h := apply_add_intCast_of_smul hg k u (t - k)
  rw [sub_add_cancel] at h
  change g ^ (-k) • H (u, t) = H (u, t - k)
  rw [h, zpow_neg, inv_smul_smul]

/-- Let `H` be a homotopy between the lines `K₀ = H (0, ·)` and `K₁ = H (1, ·)` such that
only finitely many blocks `H ([0, 1] × [k, k + 1])` meet a set `L`, and let `f` be locally
constant off `L`.  If `K₀` misses `L` on `(-∞, a]`, then `f` is equal to `f (K₀ a)` on `K₁`
near `-∞`. -/
theorem eventually_atBot_eq_of_forall_notMem (hf : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hfin : {k : ℤ | ∃ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (k : ℝ) (k + 1), H (u, t) ∈ L}.Finite)
    {a : ℝ} (ha : ∀ t ≤ a, H (0, t) ∉ L) :
    ∀ᶠ t in atBot, f (H (1, t)) = f (H (0, a)) := by
  have h := eventually_cocompact_eq_of_finite hf hH hfin
  rw [cocompact_eq_atBot_atTop, eventually_sup] at h
  filter_upwards [h.1, eventually_le_atBot a] with t ht hta
  rw [← ht]
  refine eq_of_continuousOn_of_notMem hf hta (hH.comp ?_ fun s _ => ⟨by simp, mem_univ _⟩)
    fun s hs => ha s hs.2
  exact (Continuous.prodMk_right (0 : ℝ)).continuousOn

/-- Let `H` be a homotopy between the lines `K₀ = H (0, ·)` and `K₁ = H (1, ·)` such that
only finitely many blocks `H ([0, 1] × [k, k + 1])` meet a set `L`, and let `f` be locally
constant off `L`.  If `K₀` misses `L` on `[b, ∞)`, then `f` is equal to `f (K₀ b)` on `K₁`
near `∞`. -/
theorem eventually_atTop_eq_of_forall_notMem (hf : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hfin : {k : ℤ | ∃ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (k : ℝ) (k + 1), H (u, t) ∈ L}.Finite)
    {b : ℝ} (hb : ∀ t, b ≤ t → H (0, t) ∉ L) :
    ∀ᶠ t in atTop, f (H (1, t)) = f (H (0, b)) := by
  have h := eventually_cocompact_eq_of_finite hf hH hfin
  rw [cocompact_eq_atBot_atTop, eventually_sup] at h
  filter_upwards [h.2, eventually_ge_atTop b] with t ht hbt
  rw [← ht]
  refine (eq_of_continuousOn_of_notMem hf hbt
    (hH.comp ?_ fun s _ => ⟨by simp, mem_univ _⟩) fun s hs => hb s hs.1).symm
  exact (Continuous.prodMk_right (0 : ℝ)).continuousOn

/-- Let `H` be a homotopy between the lines `K₀ = H (0, ·)` and `K₁ = H (1, ·)` such that
only finitely many blocks `H ([0, 1] × [k, k + 1])` meet a set `L`, and let `f` be locally
constant off `L`.  If `K₀` misses `L` on `(-∞, a]` and on `[b, ∞)` and `f` takes different
values at `K₀ a` and `K₀ b` (the line `K₀` crosses the wall `L`), then `K₁` meets `L`. -/
theorem exists_mem_of_finite_of_ne (hf : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hfin : {k : ℤ | ∃ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (k : ℝ) (k + 1), H (u, t) ∈ L}.Finite)
    {a b : ℝ} (ha : ∀ t ≤ a, H (0, t) ∉ L) (hb : ∀ t, b ≤ t → H (0, t) ∉ L)
    (hab : f (H (0, a)) ≠ f (H (0, b))) : ∃ t, H (1, t) ∈ L := by
  obtain ⟨a', ha'⟩ := (eventually_atBot_eq_of_forall_notMem hf hH hfin ha).exists
  obtain ⟨b', hb', hab'⟩ := ((eventually_atTop_eq_of_forall_notMem hf hH hfin hb).and
    (eventually_ge_atTop a')).exists
  by_contra hcon
  push Not at hcon
  refine hab ?_
  rw [← ha', ← hb']
  refine eq_of_continuousOn_of_notMem hf hab' (hH.comp ?_ fun s _ => ⟨by simp, mem_univ _⟩)
    fun s _ => hcon s
  exact (Continuous.prodMk_right (1 : ℝ)).continuousOn

/-- Let `H` be a homotopy between the lines `K₀ = H (0, ·)` and `K₁ = H (1, ·)` which is
periodic under an element `g` of a group acting on the space, `H (u, t + 1) = g • H (u, t)`,
let `L` be a set whose translates `g ^ k • L` belong to a family `𝓛` of sets of which every
compact set meets only finitely many, and let `f` be locally constant off `L`.  If `K₀` misses
`L` on `(-∞, a]` and on `[b, ∞)` and `f` takes different values at `K₀ a` and `K₀ b`, then
`K₁` meets `L`, and `f` takes on `K₁` the value `f (K₀ a)` near `-∞` and the value `f (K₀ b)`
near `∞`: the line `K₁` crosses the wall `L` in the same direction as `K₀`. -/
theorem exists_mem_of_periodic_homotopy {G : Type*} [Group G] [MulAction G X] (g : G)
    (hf : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x) (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hg : ∀ u t, H (u, t + 1) = g • H (u, t)) {𝓛 : Set (Set X)} (hL : ∀ k : ℤ, g ^ k • L ∈ 𝓛)
    (h𝓛 : ∀ Q : Set X, IsCompact Q → {M ∈ 𝓛 | (M ∩ Q).Nonempty}.Finite)
    {a b : ℝ} (ha : ∀ t ≤ a, H (0, t) ∉ L) (hb : ∀ t, b ≤ t → H (0, t) ∉ L)
    (hab : f (H (0, a)) ≠ f (H (0, b))) :
    (∃ t, H (1, t) ∈ L) ∧ (∀ᶠ t in atBot, f (H (1, t)) = f (H (0, a))) ∧
      ∀ᶠ t in atTop, f (H (1, t)) = f (H (0, b)) := by
  -- the line `K₀` meets the wall
  have hK₀ : Continuous fun t : ℝ => ((0 : ℝ), t) := Continuous.prodMk_right 0
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, H (0, t₀) ∈ L := by
    by_contra hcon
    push Not at hcon
    have hle : a ≤ b := by
      by_contra hlt
      exact hab (eq_of_continuousOn_of_notMem hf (not_le.1 hlt).le
        (hH.comp hK₀.continuousOn fun s _ => ⟨by simp, mem_univ _⟩) fun s _ => hcon s).symm
    exact hab (eq_of_continuousOn_of_notMem hf hle
      (hH.comp hK₀.continuousOn fun s _ => ⟨by simp, mem_univ _⟩) fun s _ => hcon s)
  -- so no nonzero power of `g` preserves the wall
  have hstab : ∀ k : ℤ, g ^ k • L = L → k = 0 := by
    intro k hk
    by_contra hk0
    have hpow : ∀ n : ℕ, g ^ (n * k) • L = L := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, zpow_add, mul_smul, hk, ih]
    have hmem : ∀ n : ℕ, H (0, t₀ + ((n * k : ℤ) : ℝ)) ∈ L := by
      intro n
      rw [apply_add_intCast_of_smul hg, ← hpow n]
      exact smul_mem_smul_set ht₀
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · obtain ⟨n, hn⟩ := exists_nat_gt (t₀ - a)
      refine ha _ ?_ (hmem n)
      have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith
    · obtain ⟨n, hn⟩ := exists_nat_gt (b - t₀)
      refine hb _ ?_ (hmem n)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hpos
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith
  have hfin : {k : ℤ | ∃ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (k : ℝ) (k + 1), H (u, t) ∈ L}.Finite := by
    refine finite_setOf_exists_mem_of_smul g hH hg fun Q hQ => ?_
    refine Set.Finite.of_injOn (f := fun k : ℤ => g ^ k • L)
      (t := {M ∈ 𝓛 | (M ∩ Q).Nonempty}) (fun k hk => ⟨hL k, hk⟩) ?_ (h𝓛 Q hQ)
    intro k _ l _ hkl
    have h' : g ^ k • L = g ^ l • L := hkl
    have h : g ^ (k - l) • L = L := by
      rw [sub_eq_neg_add, zpow_add, mul_smul, h', zpow_neg, inv_smul_smul]
    exact sub_eq_zero.1 (hstab _ h)
  exact ⟨exists_mem_of_finite_of_ne hf hH hfin ha hb hab,
    eventually_atBot_eq_of_forall_notMem hf hH hfin ha,
    eventually_atTop_eq_of_forall_notMem hf hH hfin hb⟩

end Separation
