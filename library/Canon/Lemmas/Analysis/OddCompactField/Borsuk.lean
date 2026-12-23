/-
The Borsuk–Ulam theorem in every dimension.
-/
import Canon.Lemmas.Analysis.OddCompactField.Alternating
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Borsuk–Ulam theorem

An odd continuous map from a sphere of an `m`-dimensional space to a space of smaller dimension has
a zero.  The proof evaluates the alternating cochain on iterated subdivisions of the hemisphere
chains of the cross-polytope.
-/

open Finsupp Set Metric Filter
open scoped Topology

noncomputable section

namespace OddCompactField

variable {m n : ℕ}

/-- The `k`-th coordinate vector, zero for `k ≥ m`. -/
def axis (m k : ℕ) : Fin m → ℝ := fun i => if (i : ℕ) = k then 1 else 0

/-- The reflection in the origin. -/
def antipode (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ := -LinearMap.id

/-- The sphere chains of the cross-polytope: `sphereChain m k` is the boundary of the
`k`-dimensional one, each level being the two cones on the one below. -/
def sphereChain (m : ℕ) : ℕ → Chain (Fin m → ℝ)
  | 0 => single [] 1
  | k + 1 => cone (axis m k) (sphereChain m k) +
      pushChain (antipode m) (cone (axis m k) (sphereChain m k))

/-- The reflection squares to the identity on chains. -/
theorem pushChain_antipode_twice (X : Chain (Fin m → ℝ)) :
    pushChain (antipode m) (pushChain (antipode m) X) = X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single l c => simp [antipode, List.map_map, Function.comp_def]

/-- The sphere chains are symmetric. -/
theorem pushChain_sphereChain (m : ℕ) : ∀ k,
    pushChain (antipode m) (sphereChain m k) = sphereChain m k
  | 0 => by simp [sphereChain]
  | k + 1 => by rw [sphereChain, map_add, pushChain_antipode_twice, add_comm]

/-- The sphere chains are cycles, and the boundary of a hemisphere is the sphere below. -/
theorem bdry_sphereChain (m : ℕ) : ∀ k, bdry (sphereChain m k) = 0 ∧
    bdry (cone (axis m k) (sphereChain m k)) = sphereChain m k
  | 0 => by simp [sphereChain, bdryList]
  | k + 1 => by
    obtain ⟨-, hcone⟩ := bdry_sphereChain m k
    have h : bdry (sphereChain m (k + 1)) = 0 := by
      rw [sphereChain, map_add, bdry_pushChain, hcone, pushChain_sphereChain, chain_add_self]
    exact ⟨h, by rw [bdry_cone, h, map_zero, add_zero]⟩

/-- The closed face of the cross-polytope with the given signs. -/
def face (σ : Fin m → ℝ) : Set (Fin m → ℝ) := {x | (∀ i, 0 ≤ σ i * x i) ∧ ∑ i, σ i * x i = 1}

/-- A face is convex. -/
theorem convex_face (σ : Fin m → ℝ) : Convex ℝ (face σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have : σ i * (a • x + b • y) i = a * (σ i * x i) + b * (σ i * y i) := by simp; ring
    rw [this]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · have : ∀ i, σ i * (a • x + b • y) i = a * (σ i * x i) + b * (σ i * y i) := fun i => by
      simp; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, mul_one, hab]

/-- The boundary of the cross-polytope. -/
def crossSphere (m : ℕ) : Set (Fin m → ℝ) := {x | ∑ i, |x i| = 1}

/-- A face with signs `±1` lies on the boundary of the cross-polytope. -/
theorem face_subset {σ : Fin m → ℝ} (hσ : ∀ i, |σ i| = 1) : face σ ⊆ crossSphere m := by
  intro x hx
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hx.2
  rw [← one_mul |x i|, ← hσ i, ← abs_mul, abs_of_nonneg (hx.1 i)]

/-- A point of the boundary of the cross-polytope is not the origin. -/
theorem ne_zero_of_mem_crossSphere {x : Fin m → ℝ} (hx : x ∈ crossSphere m) : x ≠ 0 := fun h => by
  simp [crossSphere, h] at hx

/-- The boundary of the cross-polytope is compact. -/
theorem isCompact_crossSphere : IsCompact (crossSphere m) := by
  refine (isCompact_closedBall (0 : Fin m → ℝ) 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans
    (le_of_eq hx)

/-- Coning a list of a face from the next coordinate vector stays in a face. -/
theorem mem_support_cone_axis {k : ℕ} (hk : k < m) {X : Chain (Fin m → ℝ)}
    (hX : ∀ l ∈ X.support, l.length = k ∧ ∃ σ : Fin m → ℝ, (∀ i, |σ i| = 1) ∧
      ∀ x ∈ l, x ∈ face σ ∧ ∀ i : Fin m, k ≤ (i : ℕ) → x i = 0) :
    ∀ l ∈ (cone (axis m k) X).support, l.length = k + 1 ∧ ∃ σ : Fin m → ℝ, (∀ i, |σ i| = 1) ∧
      ∀ x ∈ l, x ∈ face σ ∧ ∀ i : Fin m, k + 1 ≤ (i : ℕ) → x i = 0 := by
  classical
  intro l hl
  obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (mapDomain_support hl)
  obtain ⟨hlen, σ, hσ, hl'face⟩ := hX l' hl'
  refine ⟨by simp [hlen], fun i => if (i : ℕ) = k then 1 else σ i, fun i => ?_, fun x hx => ?_⟩
  · beta_reduce
    split_ifs <;> simp [hσ]
  rcases List.mem_cons.1 hx with rfl | hx
  · refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · simp only [axis]
      split_ifs <;> simp
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
      · simp [axis]
      · intro i _ hi
        have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        simp [axis, this]
      · simp
    · simp only [axis]
      rw [if_neg (by omega)]
  · obtain ⟨hxf, hxz⟩ := hl'face x hx
    have he : ∀ i : Fin m, (if (i : ℕ) = k then 1 else σ i) * x i = σ i * x i := fun i => by
      split_ifs with h
      · simp [hxz i h.ge]
      · rfl
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => hxz i (by omega)⟩
    · rw [he]; exact hxf.1 i
    · rw [Finset.sum_congr rfl fun i _ => he i]; exact hxf.2

/-- The lists of the sphere chains lie in faces and vanish in the higher coordinates. -/
theorem mem_support_sphereChain : ∀ k, k ≤ m → ∀ l ∈ (sphereChain m k).support,
    l.length = k ∧ ∃ σ : Fin m → ℝ, (∀ i, |σ i| = 1) ∧
      ∀ x ∈ l, x ∈ face σ ∧ ∀ i : Fin m, k ≤ (i : ℕ) → x i = 0
  | 0 => fun _ l hl => by
    obtain rfl := Finset.mem_singleton.1 (support_single_subset hl)
    exact ⟨rfl, 1, by simp, by simp⟩
  | k + 1 => fun hk l hl => by
    classical
    have hcone := mem_support_cone_axis hk (mem_support_sphereChain k (Nat.le_of_succ_le hk))
    rw [sphereChain] at hl
    rcases Finset.mem_union.1 (Finsupp.support_add hl) with hl | hl
    · exact hcone l hl
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (mapDomain_support hl)
      obtain ⟨hlen, σ, hσ, hl'face⟩ := hcone l' hl'
      refine ⟨by simp [hlen], -σ, fun i => by simp [hσ], fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hyf, hyz⟩ := hl'face y hy
      refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [antipode, hyz i hi]⟩
      · simpa [antipode] using hyf.1 i
      · simpa [antipode] using hyf.2

open Classical in
/-- The label of a vector: the least index at which the absolute value is largest, and whether
that entry is positive. -/
def topLabel (v : Fin (n + 1) → ℝ) : Fin (n + 1) × Bool :=
  let i := (Finset.univ.filter fun i => ∀ j, |v j| ≤ |v i|).min'
    ((Finset.univ.exists_max_image (fun i => |v i|) Finset.univ_nonempty).elim fun i hi =>
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, fun j => hi.2 j (Finset.mem_univ j)⟩⟩)
  (i, decide (0 < v i))

/-- The labelled entry has the largest absolute value. -/
theorem le_abs_topLabel (v : Fin (n + 1) → ℝ) : ‖v‖ ≤ |v (topLabel v).1| := by
  classical
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro j
  have h : (topLabel v).1 ∈ Finset.univ.filter fun i => ∀ j, |v j| ≤ |v i| := by
    dsimp only [topLabel]
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.1 h).2 j

/-- The label of the opposite vector is the opposite label. -/
theorem topLabel_neg {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    topLabel (-v) = ((topLabel v).1, !(topLabel v).2) := by
  classical
  have hi : (topLabel (-v)).1 = (topLabel v).1 := by
    simp only [topLabel, Pi.neg_apply, abs_neg]
  have hne : v (topLabel v).1 ≠ 0 := fun h => by
    have := le_abs_topLabel v
    rw [h, abs_zero] at this
    exact hv (norm_le_zero_iff.1 this)
  refine Prod.ext hi ?_
  change decide (0 < -v (topLabel (-v)).1) = !decide (0 < v (topLabel v).1)
  rw [hi]
  rcases hne.lt_or_gt with h | h
  · simp [h, h.le.not_gt]
  · simp [h, h.le.not_gt]

/-- The sign of the label says whether the labelled entry is positive. -/
theorem topLabel_snd (v : Fin (n + 1) → ℝ) :
    (topLabel v).2 = decide (0 < v (topLabel v).1) := rfl

/-- **Borsuk–Ulam on the boundary of the cross-polytope.**  A continuous map to a space of smaller
dimension that is odd on the boundary of the cross-polytope vanishes somewhere on it. -/
theorem exists_eq_zero_crossSphere {n m : ℕ} (hnm : n < m) {f : (Fin m → ℝ) → Fin n → ℝ}
    (hc : ContinuousOn f (crossSphere m)) (hodd : ∀ x ∈ crossSphere m, f (-x) = -f x) :
    ∃ x ∈ crossSphere m, f x = 0 := by
  classical
  rcases n with _ | n
  · refine ⟨axis m 0, ?_, Subsingleton.elim _ _⟩
    have : ∑ i : Fin m, |axis m 0 i| = 1 := by
      rw [Finset.sum_eq_single (⟨0, hnm⟩ : Fin m)]
      · simp [axis]
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [axis, this]
      · simp
    exact this
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  -- a lower bound for `f` and a scale on which `f` moves less
  obtain ⟨η, hη, hlow⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ crossSphere m, η ≤ ‖f x‖ :=
    isCompact_crossSphere.exists_forall_le' hc.norm fun x hx => norm_pos_iff.2 (hcon x hx)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_crossSphere.uniformContinuousOn_of_continuous hc) η hη
  set lab : (Fin m → ℝ) → Fin (n + 1) × Bool := fun x => topLabel (f x)
  set val : Chain (Fin m → ℝ) →ₗ[ZMod 2] ZMod 2 :=
    linearCombination (ZMod 2) fun l : List (Fin m → ℝ) =>
      altValue true ((l : Multiset (Fin m → ℝ)).map lab)
  -- on short lists in the sphere the value of the boundary is that of the list and its antipode
  have hlocal : ∀ l : List (Fin m → ℝ), l ≠ [] → (∀ x ∈ l, x ∈ crossSphere m) →
      (∀ x ∈ l, ∀ y ∈ l, dist x y < δ) →
        val (bdryList l) = val (single l 1) + val (pushChain (antipode m) (single l 1)) := by
    intro l hne hsph hdiam
    simp only [val, pushChain_single, linearCombination_single, one_smul]
    rw [linearCombination_bdryList (fun s => altValue true (s.map lab))]
    have hflip : ((l.map (antipode m) : List (Fin m → ℝ)) : Multiset (Fin m → ℝ)).map lab =
        ((l : Multiset (Fin m → ℝ)).map lab).map fun p => (p.1, !p.2) := by
      rw [← Multiset.map_coe, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun x hx => ?_
      change topLabel (f (-x)) = _
      rw [hodd x (hsph x hx), topLabel_neg (hcon x (hsph x hx))]
      rfl
    rw [hflip]
    set M := (l : Multiset (Fin m → ℝ)).map lab
    have halt : altValue true (M.map fun p => (p.1, !p.2)) = altValue false M := by
      have hS : (M.map fun p : Fin (n + 1) × Bool => (p.1, !p.2)).toFinset =
          M.toFinset.image fun p => (p.1, !p.2) := Multiset.toFinset_map _ _
      have hinj : Function.Injective fun p : Fin (n + 1) × Bool => (p.1, !p.2) := fun p q h => by
        simp at h; exact Prod.ext h.1 h.2
      have hA : IsAlternating true (M.map fun p => (p.1, !p.2)).toFinset ↔
          IsAlternating false M.toFinset := by
        rw [hS, IsAlternating, IsAlternating, Finset.forall_mem_image]
        refine forall₂_congr fun p _ => ?_
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
        split_ifs <;> simp
      simp only [altValue, Multiset.map_map, Function.comp_def, hA]
    rw [halt]
    have hno : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q := by
      intro p hp q hq hpq
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hq
      refine Prod.ext hpq ?_
      have hd : ‖f x - f y‖ < η := by
        rw [← dist_eq_norm]
        exact huc x (hsph x hx) y (hsph y hy) (hdiam x hx y hy)
      have h1 := (hlow x (hsph x hx)).trans (le_abs_topLabel (f x))
      have h2 := (hlow y (hsph y hy)).trans (le_abs_topLabel (f y))
      have h3' : |f x (lab x).1 - f y (lab x).1| < η := by
        refine lt_of_le_of_lt ?_ hd
        exact norm_le_pi_norm (f x - f y) (lab x).1
      simp only [lab] at hpq h3' ⊢
      rw [topLabel_snd, topLabel_snd]
      rw [← hpq] at h2 ⊢
      rw [decide_eq_decide]
      rw [abs_lt] at h3'
      rcases abs_cases (f x (topLabel (f x)).1) with hx' | hx' <;>
        rcases abs_cases (f y (topLabel (f x)).1) with hy' | hy' <;>
        constructor <;> intro <;> linarith
    have hsum := sum_altValue_erase true hno (by simpa [M] using hne)
    rw [Bool.not_true] at hsum
    rw [← hsum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => ?_)
    rw [Function.comp_apply, Multiset.map_erase_of_mem lab _ ha]
  -- a fine subdivision
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 - (m : ℝ)⁻¹) ^ N * 2 < δ := by
    have h0 : 0 ≤ 1 - (m : ℝ)⁻¹ := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_of_lt hnm
      linarith [inv_le_one_of_one_le₀ this]
    have h1 : 1 - (m : ℝ)⁻¹ < 1 := by
      have : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hnm
      linarith [inv_pos.2 this]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ) h1
    exact ⟨N, by linarith⟩
  set S : Chain (Fin m → ℝ) → Chain (Fin m → ℝ) := (sd : Chain (Fin m → ℝ) →ₗ[ZMod 2] _)^[N]
  have hSlin : ∀ X Y, S (X + Y) = S X + S Y := fun X Y => by
    simp only [S, ← Module.End.coe_pow, map_add]
  have hSbd : ∀ X, bdry (S X) = S (bdry X) := fun X => by
    simp only [S]
    exact Function.Semiconj.iterate_right (f := bdry) (ga := sd) (gb := sd) bdry_sd N X
  have hSpush : ∀ X, pushChain (antipode m) (S X) = S (pushChain (antipode m) X) := fun X => by
    simp only [S]
    exact Function.Semiconj.iterate_right (f := pushChain (antipode m)) (ga := sd) (gb := sd)
      (pushChain_sd (antipode m)) N X
  -- the value on the subdivided sphere chains is one in every dimension
  have hgood : ∀ k, k ≤ m → ∀ X : Chain (Fin m → ℝ),
      (∀ l ∈ X.support, l.length = k ∧ ∃ σ : Fin m → ℝ, (∀ i, |σ i| = 1) ∧ ∀ x ∈ l, x ∈ face σ) →
      ∀ l' ∈ (S X).support, l'.length = k ∧ (∀ x ∈ l', x ∈ crossSphere m) ∧
        ∀ x ∈ l', ∀ y ∈ l', dist x y < δ := by
    intro k hk X hX l' hl'
    obtain ⟨l, hl, hlen, hhull, hdiam⟩ := mem_support_iterate_sd (M := m) (r := 2) (X := X)
      (fun l hl => by
        obtain ⟨hlen, σ, hσ, hf⟩ := hX l hl
        refine ⟨hlen ▸ hk, fun x hx y hy => ?_⟩
        have hb : ∀ z ∈ l, ‖z‖ ≤ 1 := fun z hz => by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          exact fun i => (Finset.single_le_sum (fun j _ => abs_nonneg (z j))
            (Finset.mem_univ i)).trans (le_of_eq (face_subset hσ (hf z hz)))
        linarith [norm_sub_le x y, hb x hx, hb y hy]) N l' hl'
    obtain ⟨hlk, σ, hσ, hf⟩ := hX l hl
    refine ⟨hlen.trans hlk, fun x hx => face_subset hσ
      (convexHull_min (fun z hz => hf z hz) (convex_face σ) (hhull x hx)), fun x hx y hy => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hdiam x hx y hy) hN
  have hval : ∀ k, k ≤ m → val (S (sphereChain m k)) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      have : S (single [] 1) = single [] 1 := by
        simp only [S]
        exact Function.iterate_fixed (by simp [sd, sdList]) N
      rw [sphereChain, this]
      simp [val, altValue_zero]
    | succ k ih =>
      intro hk
      set H := cone (axis m k) (sphereChain m k)
      have hH : ∀ l ∈ H.support, l.length = k + 1 ∧
          ∃ σ : Fin m → ℝ, (∀ i, |σ i| = 1) ∧ ∀ x ∈ l, x ∈ face σ := fun l hl => by
        obtain ⟨hlen, σ, hσ, hf⟩ :=
          mem_support_cone_axis hk (mem_support_sphereChain k (Nat.le_of_succ_le hk)) l hl
        exact ⟨hlen, σ, hσ, fun x hx => (hf x hx).1⟩
      have hsplit : val (S H) + val (pushChain (antipode m) (S H)) = val (bdry (S H)) := by
        have key : ∀ X : Chain (Fin m → ℝ), (∀ l ∈ X.support, l ≠ [] ∧
            (∀ x ∈ l, x ∈ crossSphere m) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < δ) →
            val X + val (pushChain (antipode m) X) = val (bdry X) := by
          intro X
          induction X using Finsupp.induction with
          | zero => simp
          | single_add l c Y hl hc ih =>
            intro hX
            rw [Finsupp.support_single_add hl hc] at hX
            obtain ⟨h1, h2, h3⟩ := hX l (Finset.mem_cons_self _ _)
            have hc1 : c = 1 := by
              revert hc
              revert c
              decide
            subst hc1
            have hY := ih fun l' hl' => hX l' (Finset.mem_cons_of_mem hl')
            simp only [map_add]
            rw [bdry_single, hlocal l h1 h2 h3, ← hY]
            abel
        refine key _ fun l hl => ?_
        obtain ⟨h1, h2, h3⟩ := hgood (k + 1) hk H hH l hl
        exact ⟨fun h => by simp [h] at h1, h2, h3⟩
      rw [sphereChain, hSlin, map_add, ← hSpush, hsplit, hSbd, (bdry_sphereChain m k).2]
      exact ih (Nat.le_of_succ_le hk)
  -- some list of length `m` gets distinct indices
  have hne : ∃ l ∈ (S (sphereChain m m)).support,
      altValue true ((l : Multiset (Fin m → ℝ)).map lab) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have h0 : val (S (sphereChain m m)) = 0 := by
      simp only [val, linearCombination_apply]
      exact Finset.sum_eq_zero fun l hl => by simp only [h l hl, smul_zero]
    rw [hval m le_rfl] at h0
    exact one_ne_zero h0
  obtain ⟨l, hl, hl0⟩ := hne
  have hlen := (hgood m le_rfl _ (fun l hl => by
    obtain ⟨hlen, σ, hσ, hf⟩ := mem_support_sphereChain m le_rfl l hl
    exact ⟨hlen, σ, hσ, fun x hx => (hf x hx).1⟩) l hl).1
  rw [altValue] at hl0
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hl0
  have hcard := hl0.1
  rw [Multiset.map_map, Multiset.map_coe, Multiset.coe_nodup] at hcard
  have := hcard.length_le_card
  rw [List.length_map, hlen, Fintype.card_fin] at this
  omega

/-- **The Borsuk–Ulam theorem.**  A continuous odd map from a sphere of a finite dimensional
normed space to one of smaller dimension has a zero. -/
theorem exists_eq_zero_sphere {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ F < Module.finrank ℝ E) {R : ℝ} (hR : 0 < R) {f : E → F}
    (hc : ContinuousOn f (sphere 0 R)) (hodd : ∀ x ∈ sphere (0 : E) R, f (-x) = -f x) :
    ∃ x, ‖x‖ = R ∧ f x = 0 := by
  set e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  set d : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  set p : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x => (R / ‖e.symm x‖) • e.symm x
  have hne : ∀ x ∈ crossSphere (Module.finrank ℝ E), e.symm x ≠ 0 := fun x hx h =>
    ne_zero_of_mem_crossSphere hx (e.symm.map_eq_zero_iff.1 h)
  have hp : ∀ x ∈ crossSphere (Module.finrank ℝ E), ‖p x‖ = R := fun x hx => by
    have := norm_pos_iff.2 (hne x hx)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ this.ne']
  have hpc : ContinuousOn p (crossSphere (Module.finrank ℝ E)) := by
    refine ContinuousOn.smul (continuousOn_const.div e.symm.continuous.norm.continuousOn
      fun x hx => norm_ne_zero_iff.2 (hne x hx)) e.symm.continuous.continuousOn
  obtain ⟨x, hx, hx0⟩ := exists_eq_zero_crossSphere hdim (f := fun x => d (f (p x)))
    (d.continuous.comp_continuousOn (hc.comp hpc fun x hx => mem_sphere_zero_iff_norm.2 (hp x hx)))
    fun x hx => by
      have : p (-x) = -p x := by simp [p]
      rw [this, hodd _ (mem_sphere_zero_iff_norm.2 (hp x hx)), map_neg]
  exact ⟨p x, hp x hx, d.map_eq_zero_iff.1 hx0⟩

end OddCompactField
