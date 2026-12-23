import Canon.Geometry.Metric.CATZero
import Canon.Lemmas.Geometry.CATZero.Contractible
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.GroupTheory.Finiteness
import Mathlib.Analysis.InnerProductSpace.Convex
import Canon.Lemmas.Geometry.Metric.TreeCATZero
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.EMetricSpace.Basic

/-!
# Tests for CAT(0) spaces and CAT(0) groups

Euclidean spaces are CAT(0); geodesics in a CAT(0) space are unique and midpoints of two sides
are at most half the third side apart, in general points at one fraction of two sides at most that
fraction of the third apart, so a non-empty CAT(0) space is contractible; a circle, two isolated points and two points at distance
`0` are not CAT(0). The integers act geometrically on the line, non-isometric permutations of three points do
not act geometrically, and a group that is not finitely generated is not a CAT(0) group. The tripod, a tree that branches, is CAT(0) though its triangles are thinner than
Euclidean ones. For a locally compact space properness by balls is finiteness for compact sets,
and the universe of the space makes no difference to being a CAT(0) group.
-/

namespace EMetric.CATZeroSanity

open Set

section Geodesic

variable {X : Type*} [PseudoEMetricSpace X]

/-- A geodesic run backwards is a geodesic. -/
theorem isGeodesic_reverse {γ : ℝ → X} {L : ℝ} {x y : X} (h : IsGeodesic γ L x y) :
    IsGeodesic (fun t => γ (L - t)) L y x := by
  refine ⟨h.1, by simpa using h.2.2.1, by simpa using h.2.1, fun s hs t ht => ?_⟩
  rw [h.2.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  congr 1
  rw [show L - s - (L - t) = t - s by ring, abs_sub_comm]

/-- The constant path is a geodesic of length `0`. -/
theorem isGeodesic_const (x : X) : IsGeodesic (fun _ => x) 0 x x := by
  refine ⟨le_rfl, rfl, rfl, fun s hs t ht => ?_⟩
  rw [Icc_self, mem_singleton_iff] at hs ht
  simp [hs, ht]

/-- The length of a geodesic is the distance of its ends. -/
theorem edist_ends {γ : ℝ → X} {L : ℝ} {x y : X} (h : IsGeodesic γ L x y) :
    edist x y = ENNReal.ofReal L := by
  have := h.2.2.2 0 (left_mem_Icc.2 h.1) L (right_mem_Icc.2 h.1)
  rw [h.2.1, h.2.2.1, zero_sub, abs_neg, abs_of_nonneg h.1] at this
  exact this

/-- In a CAT(0) space two geodesics of one length with the same ends are equal. -/
theorem geodesic_unique (hX : IsCATZero X) {α β : ℝ → X} {L : ℝ} {x y : X}
    (hα : IsGeodesic α L x y) (hβ : IsGeodesic β L x y) {s : ℝ} (hs : s ∈ Icc 0 L) :
    α s = β s := by
  have hy := isGeodesic_const y
  let o : EuclideanSpace ℝ (Fin 2) := 0
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 L
  have he : dist o e = L := by simp [o, e, dist_eq_norm, abs_of_nonneg hα.1]
  have he' : dist e o = L := by rw [dist_comm]; exact he
  have h := hX.2.2 ![x, y, y] ![α, fun _ => y, fun t => β (L - t)] ![L, 0, L] ![o, e, e]
    (by intro i; fin_cases i
        · exact hα
        · exact hy
        · exact isGeodesic_reverse hβ)
    (by intro i; fin_cases i
        · exact he
        · exact dist_self e
        · exact he')
    0 2 s hs (L - s) ⟨by simp [hs.2], by simp [hs.1]⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val, sub_sub_cancel] at h
  apply hX.1
  refine le_antisymm (h.trans ?_) bot_le
  rcases eq_or_lt_of_le hα.1 with hL | hL
  · subst hL
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    simp [o, e]
  · rw [show ((0 : Fin 3) + 1) = 1 from rfl, show ((2 : Fin 3) + 1) = 0 from rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_div, div_self hL.ne', AffineMap.lineMap_apply_one_sub, edist_self]

/-- In a CAT(0) space the midpoints of two sides of a triangle with sides `4`, `5`, `3` are at
most `3 / 2` apart, half of the third side. -/
theorem midpoints_le (hX : IsCATZero X) {x y z : X} {α β γ : ℝ → X}
    (hα : IsGeodesic α 4 x y) (hβ : IsGeodesic β 5 y z) (hγ : IsGeodesic γ 3 z x) :
    edist (α 2) (β (5 / 2)) ≤ ENNReal.ofReal (3 / 2) := by
  let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[4, 0], !₂[0, 3]]
  have h := hX.2.2 ![x, y, z] ![α, β, γ] ![4, 5, 3] b
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;>
        simp [b, EuclideanSpace.dist_eq, Fin.sum_univ_two] <;>
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num)
    0 1 2 ⟨by norm_num, by norm_num⟩ (5 / 2) ⟨by norm_num, by norm_num⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine h.trans ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [show ((0 : Fin 3) + 1) = 1 from rfl, show ((1 : Fin 3) + 1) = 2 from rfl]
  simp [b, EuclideanSpace.dist_eq, Fin.sum_univ_two, AffineMap.lineMap_apply]
  rw [Real.sqrt_le_iff]
  norm_num

/-- **Convexity at a common origin**: in a CAT(0) space the points at the fraction `u` of two
geodesics from one point are at most `u` times the distance of their ends apart. -/
theorem edist_fraction_le (hX : IsCATZero X) {α β : ℝ → X} {c b : ℝ} {x y z : X}
    (hα : IsGeodesic α c x y) (hβ : IsGeodesic β b x z) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    edist (α (u * c)) (β (u * b)) ≤ ENNReal.ofReal u * edist y z :=
  hX.edist_geodesic_le hα hβ hu

/-- **A non-empty CAT(0) space is contractible.** -/
theorem contractibleSpace_of_isCATZero [Nonempty X] (hX : IsCATZero X) : ContractibleSpace X :=
  hX.contractibleSpace

end Geodesic

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The segment from `x` to `y`, run at unit speed, is a geodesic. -/
theorem isGeodesic_segment (x y : E) :
    IsGeodesic (fun t : ℝ => AffineMap.lineMap x y (t / dist x y)) (dist x y) x y := by
  refine ⟨dist_nonneg, by simp, ?_, fun s hs t ht => ?_⟩
  · rcases eq_or_ne x y with rfl | h
    · simp
    · simp [div_self (dist_ne_zero.2 h)]
  · rw [edist_dist, dist_lineMap_lineMap]
    congr 1
    rcases eq_or_ne x y with rfl | h
    · rw [dist_self, Icc_self, mem_singleton_iff] at hs ht
      simp [hs, ht]
    · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (dist_nonneg (x := x) (y := y)),
        div_mul_cancel₀ _ (dist_ne_zero.2 h)]

/-- Geodesics of an inner product space are straight. -/
theorem geodesic_eq_lineMap {γ : ℝ → E} {L : ℝ} {x y : E} (h : IsGeodesic γ L x y) {s : ℝ}
    (hs : s ∈ Icc 0 L) : γ s = AffineMap.lineMap x y (s / L) := by
  have hd : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, dist (γ u) (γ v) = |u - v| := fun u hu v hv => by
    have := h.2.2.2 u hu v hv
    rwa [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)] at this
  have hL : dist x y = L := by
    have := hd 0 (left_mem_Icc.2 h.1) L (right_mem_Icc.2 h.1)
    rwa [h.2.1, h.2.2.1, zero_sub, abs_neg, abs_of_nonneg h.1] at this
  rcases eq_or_lt_of_le h.1 with hz | hz
  · subst hz
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    simp [h.2.1]
  · apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
    · have := hd 0 (left_mem_Icc.2 h.1) s hs
      rw [h.2.1, zero_sub, abs_neg, abs_of_nonneg hs.1] at this
      rw [this, hL, div_mul_cancel₀ _ hz.ne']
    · have := hd s hs L (right_mem_Icc.2 h.1)
      rw [h.2.2.1, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at this
      rw [this, hL]
      field_simp

/-- Two affine combinations of three points are as far apart as the distances of the points
say: the squared distance is minus the sum of the products of the coefficient differences with
the squared distances. -/
theorem sq_norm_combination {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x y z : F) (p q r : ℝ) (h : p + q + r = 0) :
    ‖p • x + q • y + r • z‖ ^ 2 =
      -(p * q * dist x y ^ 2 + q * r * dist y z ^ 2 + r * p * dist z x ^ 2) := by
  obtain rfl : r = -p - q := by linarith
  rw [show p • x + q • y + (-p - q) • z = p • (x - z) + q • (y - z) by module]
  simp only [dist_eq_norm]
  rw [show x - y = (x - z) - (y - z) by abel, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, norm_sub_rev z x]
  ring

/-- The coefficient of the corner `m` in the point at position `u` of the side from the corner
`k` to the next one. -/
def sideWeight (k : Fin 3) (u : ℝ) (m : Fin 3) : ℝ :=
  (if m = k then 1 - u else 0) + if m = k + 1 then u else 0

/-- The squared distance of two points on the sides of a triangle depends only on the sides. -/
theorem sq_dist_sidePoints {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : Fin 3 → F) (i j : Fin 3) (u v : ℝ) :
    dist (AffineMap.lineMap (c i) (c (i + 1)) u) (AffineMap.lineMap (c j) (c (j + 1)) v) ^ 2 =
      -((sideWeight i u 0 - sideWeight j v 0) * (sideWeight i u 1 - sideWeight j v 1) *
            dist (c 0) (c 1) ^ 2 +
          (sideWeight i u 1 - sideWeight j v 1) * (sideWeight i u 2 - sideWeight j v 2) *
            dist (c 1) (c 2) ^ 2 +
          (sideWeight i u 2 - sideWeight j v 2) * (sideWeight i u 0 - sideWeight j v 0) *
            dist (c 2) (c 0) ^ 2) := by
  have key : ∀ (k : Fin 3) (u : ℝ), AffineMap.lineMap (c k) (c (k + 1)) u =
      sideWeight k u 0 • c 0 + sideWeight k u 1 • c 1 + sideWeight k u 2 • c 2 := by
    intro k u
    fin_cases k <;> simp [sideWeight, AffineMap.lineMap_apply_module] <;> abel
  have wsum : ∀ k u, sideWeight k u 0 + sideWeight k u 1 + sideWeight k u 2 = 1 := fun k u => by
    fin_cases k <;> simp [sideWeight]
  rw [key, key, ← sq_norm_combination (c 0) (c 1) (c 2), dist_eq_norm]
  · congr 2
    module
  · linarith [wsum i u, wsum j v]

/-- Every inner product space, the line and the plane among them, is CAT(0). -/
theorem isCATZero_innerProductSpace : IsCATZero E := by
  refine ⟨fun x y h => edist_eq_zero.1 h, fun x y => ⟨_, _, isGeodesic_segment x y⟩, ?_⟩
  intro a γ L b hγ hb i j s hs t ht
  rw [geodesic_eq_lineMap (hγ i) hs, geodesic_eq_lineMap (hγ j) ht, edist_dist, edist_dist]
  apply le_of_eq
  congr 1
  have hd : ∀ k, dist (a k) (a (k + 1)) = dist (b k) (b (k + 1)) := fun k => by
    have := edist_ends (hγ k)
    rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (hγ k).1] at this
    rw [this, hb]
  have h0 : dist (a 0) (a 1) = dist (b 0) (b 1) := hd 0
  have h1 : dist (a 1) (a 2) = dist (b 1) (b 2) := hd 1
  have h2 : dist (a 2) (a 0) = dist (b 2) (b 0) := hd 2
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sq_dist_sidePoints, sq_dist_sidePoints, h0, h1, h2]

end InnerProduct

/-- The plane is CAT(0). -/
theorem isCATZero_plane : IsCATZero (EuclideanSpace ℝ (Fin 2)) := isCATZero_innerProductSpace

/-- The real line is CAT(0). -/
theorem isCATZero_real : IsCATZero ℝ := isCATZero_innerProductSpace

/-- A circle is not CAT(0): opposite points are joined by two geodesics. -/
theorem not_isCATZero_circle : ¬ IsCATZero (AddCircle (4 : ℝ)) := by
  intro hX
  have arc : ∀ σ : ℝ, |σ| = 1 → IsGeodesic (fun t : ℝ => ((σ * t : ℝ) : AddCircle (4 : ℝ))) 2 0
      ((2 : ℝ) : AddCircle (4 : ℝ)) := by
    intro σ hσ
    refine ⟨by norm_num, by simp, ?_, fun s hs t ht => ?_⟩
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hσ with rfl | rfl
      · simp
      · show ((-1 * 2 : ℝ) : AddCircle (4 : ℝ)) = _
        rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        exact ⟨-1, by norm_num⟩
    · rw [edist_dist, dist_eq_norm, ← AddCircle.coe_sub]
      congr 1
      have : ‖((σ * s - σ * t : ℝ) : AddCircle (4 : ℝ))‖ = |σ * s - σ * t| := by
        rw [AddCircle.norm_coe_eq_abs_iff _ (by norm_num), ← mul_sub, abs_mul, hσ, one_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_le]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rw [this, ← mul_sub, abs_mul, hσ, one_mul]
  have h := geodesic_unique hX (arc 1 (by norm_num)) (arc (-1) (by norm_num))
    (s := 1) ⟨by norm_num, by norm_num⟩
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  norm_num at hm
  have : (4 * m : ℤ) = 2 := by exact_mod_cast (by linarith : (4 * m : ℝ) = 2)
  omega

/-- Two points one apart are not CAT(0): no geodesic joins them. -/
theorem not_isCATZero_pair : ¬ IsCATZero ↥({0, 1} : Set ℝ) := by
  rintro ⟨-, h, -⟩
  obtain ⟨γ, L, hγ⟩ := h ⟨0, by simp⟩ ⟨1, by simp⟩
  have hd : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, dist (γ u) (γ v) = |u - v| := fun u hu v hv => by
    have := hγ.2.2.2 u hu v hv
    rwa [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)] at this
  have hL : L = 1 := by
    have := hd 0 (left_mem_Icc.2 hγ.1) L (right_mem_Icc.2 hγ.1)
    rw [hγ.2.1, hγ.2.2.1, Subtype.dist_eq, Real.dist_eq] at this
    norm_num [abs_of_nonneg hγ.1] at this
    linarith
  subst hL
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 := hd _ hm 0 (left_mem_Icc.2 hγ.1)
  rw [hγ.2.1, Subtype.dist_eq, Real.dist_eq] at h0
  rcases (γ (1 / 2)).2 with h | h
  · rw [h] at h0; norm_num at h0
  · rw [mem_singleton_iff] at h
    rw [h] at h0; norm_num at h0

/-- Two points at distance `0` are not CAT(0): a CAT(0) space is a metric space. -/
theorem not_isCATZero_of_glued {X : Type*} [PseudoEMetricSpace X] (x y : X)
    (h : edist x y = 0) (hne : x ≠ y) : ¬ IsCATZero X :=
  fun hX => hne (hX.1 x y h)

/-- The tripod is CAT(0). Its triangle through the ends of three legs of length `1` has the
centre as the midpoint of all three sides, where a Euclidean triangle has three points `1` apart. -/
theorem isCATZero_tripod : IsCATZero Tripod := Tripod.isCATZero

section Groups

/-- The trivial group acts geometrically on a point and is a CAT(0) group. -/
theorem isCATZeroGroup_unit : IsCATZeroGroup Unit := by
  let _ : MulAction Unit (EuclideanSpace ℝ (Fin 0)) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  refine ⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, ⟨0⟩, inferInstance,
    isCATZero_innerProductSpace, fun _ => isometry_id, fun _ => ⟨1, one_pos, toFinite _⟩,
    {0}, isCompact_singleton, eq_univ_of_forall fun x => mem_iUnion.2 ⟨(), 0, rfl, ?_⟩⟩
  exact Subsingleton.elim _ _

/-- The translations of the line by the integers are a geometric action. -/
theorem isGeometricAction_intTranslation [MulAction (Multiplicative ℤ) ℝ]
    (h : ∀ (g : Multiplicative ℤ) (x : ℝ), g • x = (Multiplicative.toAdd g : ℤ) + x) :
    IsGeometricAction (Multiplicative ℤ) ℝ := by
  refine ⟨fun g => ?_, fun x => ⟨1 / 4, by norm_num, ?_⟩, Icc 0 1, isCompact_Icc, ?_⟩
  · exact Isometry.of_dist_eq fun a b => by simp only [h, dist_add_left]
  · refine (finite_singleton (1 : Multiplicative ℤ)).subset ?_
    rintro g ⟨z, ⟨y, hy, rfl⟩, hz⟩
    simp only [h] at hz
    rw [Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, abs_lt] at hy hz
    have h1 : ((Multiplicative.toAdd g : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
    have h2 : ((-1 : ℤ) : ℝ) < (Multiplicative.toAdd g : ℤ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    exact mem_singleton_iff.2 (toAdd_eq_zero.1 (by omega))
  · refine eq_univ_of_forall fun x => mem_iUnion.2
      ⟨Multiplicative.ofAdd ⌊x⌋, Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
    simp only [h, toAdd_ofAdd, Int.floor_add_fract]

/-- The integers are a CAT(0) group: they act geometrically on the line by translations. -/
theorem isCATZeroGroup_int : IsCATZeroGroup (Multiplicative ℤ) := by
  let _ : MulAction (Multiplicative ℤ) ℝ :=
    { smul := fun g x => (Multiplicative.toAdd g : ℤ) + x
      one_smul := fun x => by
        show ((0 : ℤ) : ℝ) + x = x
        rw [Int.cast_zero, zero_add]
      mul_smul := fun g h x => by
        show ((Multiplicative.toAdd (g * h) : ℤ) : ℝ) + x = _ + (_ + x)
        rw [toAdd_mul, Int.cast_add, add_assoc] }
  exact ⟨ℝ, inferInstance, inferInstance, ⟨0⟩, inferInstance, isCATZero_real,
    isGeometricAction_intTranslation fun _ _ => rfl⟩

/-- A finite group acting by homeomorphisms on a compact space need not act geometrically: a
permutation of the three points `0, 1, 3` of the line that exchanges `0` and `1` changes the
distance to `3`. -/
theorem not_isGeometricAction_perm_three_points :
    ¬ IsGeometricAction (Equiv.Perm ↥({0, 1, 3} : Set ℝ)) ↥({0, 1, 3} : Set ℝ) := by
  rintro ⟨h, -⟩
  let a : ↥({0, 1, 3} : Set ℝ) := ⟨0, by simp⟩
  let b : ↥({0, 1, 3} : Set ℝ) := ⟨1, by simp⟩
  let c : ↥({0, 1, 3} : Set ℝ) := ⟨3, by simp⟩
  have hd := (h (Equiv.swap a b)).dist_eq a c
  have ha : c ≠ a := fun e => by simpa [a, c] using congrArg Subtype.val e
  have hb : c ≠ b := fun e => by simpa [b, c] using congrArg Subtype.val e
  simp only [Equiv.Perm.smul_def, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne ha hb] at hd
  simp only [Subtype.dist_eq, Real.dist_eq, a, b, c] at hd
  norm_num at hd

/-- An infinite group acting trivially does not act geometrically on a non-empty space. -/
theorem not_isGeometricAction_trivial {G X : Type*} [Group G] [Infinite G] [PseudoEMetricSpace X]
    [MulAction G X] (h : ∀ (g : G) (x : X), g • x = x) (x : X) : ¬ IsGeometricAction G X := by
  rintro ⟨-, hp, -⟩
  obtain ⟨r, hr, hfin⟩ := hp x
  refine infinite_univ (hfin.subset fun g _ => ⟨x, ⟨x, ?_, h g x⟩, ?_⟩) <;>
    simpa using hr

/-- No action of the integers on a point is geometric: it is not proper. -/
theorem not_isGeometricAction_int_point
    [MulAction (Multiplicative ℤ) (EuclideanSpace ℝ (Fin 0))] :
    ¬ IsGeometricAction (Multiplicative ℤ) (EuclideanSpace ℝ (Fin 0)) :=
  not_isGeometricAction_trivial (fun _ _ => Subsingleton.elim _ _) 0

/-- The trivial group does not act geometrically on the line: no compact set is the whole line. -/
theorem not_isGeometricAction_unit_real [MulAction Unit ℝ] : ¬ IsGeometricAction Unit ℝ := by
  rintro ⟨-, -, K, hK, hcov⟩
  refine noncompact_univ ℝ ?_
  have : K = univ := by
    rw [← hcov]
    ext x
    refine ⟨fun h => mem_iUnion.2 ⟨1, x, h, one_smul _ x⟩, fun h => ?_⟩
    obtain ⟨u, y, hy, rfl⟩ := mem_iUnion.1 h
    obtain rfl : u = 1 := Subsingleton.elim _ _
    simpa only [one_smul] using hy
  rwa [← this]

/-- A geometric action moves no point off by a non-isometry: every element is an isometry. -/
theorem isometry_of_isGeometricAction {G X : Type*} [Group G] [PseudoEMetricSpace X]
    [MulAction G X] (h : IsGeometricAction G X) (g : G) : Isometry fun x : X => g • x :=
  h.1 g

/-- A geometric action has finite stabilisers at every point. -/
theorem finite_stabilizer_of_isGeometricAction {G X : Type*} [Group G] [PseudoEMetricSpace X]
    [MulAction G X] (h : IsGeometricAction G X) (x : X) : {g : G | g • x = x}.Finite := by
  obtain ⟨r, hr, hfin⟩ := h.2.1 x
  have hx : x ∈ Metric.eball x (ENNReal.ofReal r) :=
    Metric.mem_eball_self (ENNReal.ofReal_pos.2 hr)
  exact hfin.subset fun g (hg : g • x = x) => ⟨x, ⟨x, hx, hg⟩, hx⟩

/-- For a proper isometric action only finitely many elements carry a point of one small ball
into another. -/
theorem finite_small_balls {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X]
    (hiso : ∀ g : G, Isometry fun x : X => g • x) (r : X → ℝ) (hr : ∀ x, 0 < r x)
    (hfin : ∀ x, {g : G | ((fun y : X => g • y) '' Metric.eball x (ENNReal.ofReal (r x)) ∩
      Metric.eball x (ENNReal.ofReal (r x))).Nonempty}.Finite) (x y : X) :
    {g : G | ∃ z ∈ Metric.eball x (ENNReal.ofReal (r x / 4)),
      g • z ∈ Metric.eball y (ENNReal.ofReal (r y / 4))}.Finite := by
  let B : X → Set X := fun x => Metric.eball x (ENNReal.ofReal (r x / 4))
  show {g : G | ∃ z ∈ B x, g • z ∈ B y}.Finite
  rcases eq_empty_or_nonempty {g : G | ∃ z ∈ B x, g • z ∈ B y} with he | ⟨g₀, z₀, hz₀, hy₀⟩
  · rw [he]; exact finite_empty
  · rcases le_total (r x) (r y) with hle | hle
    · refine ((hfin y).image fun g => g * g₀).subset ?_
      rintro g ⟨z, hz, hzy⟩
      refine ⟨g * g₀⁻¹, ⟨g • z₀, ⟨g₀ • z₀, ?_, by simp [mul_smul]⟩, ?_⟩, by simp⟩
      · exact lt_of_lt_of_le hy₀ (ENNReal.ofReal_le_ofReal (by linarith [hr y]))
      · calc edist (g • z₀) y ≤ edist (g • z₀) (g • z) + edist (g • z) y :=
              edist_triangle _ _ _
          _ = edist z₀ z + edist (g • z) y := by rw [(hiso g).edist_eq]
          _ ≤ edist z₀ x + edist z x + edist (g • z) y := by
              gcongr; exact edist_triangle_right _ _ _
          _ < ENNReal.ofReal (r x / 4) + ENNReal.ofReal (r x / 4) + ENNReal.ofReal (r y / 4) :=
              ENNReal.add_lt_add (ENNReal.add_lt_add hz₀ hz) hzy
          _ ≤ ENNReal.ofReal (r y) := by
              rw [← ENNReal.ofReal_add (by linarith [hr x]) (by linarith [hr x]),
                ← ENNReal.ofReal_add (by linarith [hr x]) (by linarith [hr y])]
              exact ENNReal.ofReal_le_ofReal (by linarith [hr y])
    · refine ((hfin x).image fun g => g₀ * g).subset ?_
      rintro g ⟨z, hz, hzy⟩
      refine ⟨g₀⁻¹ * g, ⟨(g₀⁻¹ * g) • z, ⟨z, ?_, rfl⟩, ?_⟩, by simp⟩
      · exact lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal (by linarith [hr x]))
      · calc edist ((g₀⁻¹ * g) • z) x ≤ edist ((g₀⁻¹ * g) • z) z₀ + edist z₀ x :=
              edist_triangle _ _ _
          _ = edist (g • z) (g₀ • z₀) + edist z₀ x := by
              rw [← (hiso g₀).edist_eq ((g₀⁻¹ * g) • z) z₀]
              simp [smul_smul]
          _ ≤ edist (g • z) y + edist (g₀ • z₀) y + edist z₀ x := by
              gcongr; exact edist_triangle_right _ _ _
          _ < ENNReal.ofReal (r y / 4) + ENNReal.ofReal (r y / 4) + ENNReal.ofReal (r x / 4) :=
              ENNReal.add_lt_add (ENNReal.add_lt_add hzy hy₀) hz₀
          _ ≤ ENNReal.ofReal (r x) := by
              rw [← ENNReal.ofReal_add (by linarith [hr y]) (by linarith [hr y]),
                ← ENNReal.ofReal_add (by linarith [hr y]) (by linarith [hr x])]
              exact ENNReal.ofReal_le_ofReal (by linarith [hr x])

/-- **Properness by balls is finiteness for compact sets** when the space is locally compact. -/
theorem isGeometricAction_iff_finite_compact {G X : Type*} [Group G] [PseudoEMetricSpace X]
    [LocallyCompactSpace X] [MulAction G X] :
    IsGeometricAction G X ↔ (∀ g : G, Isometry fun x : X => g • x) ∧
      (∀ K : Set X, IsCompact K → {g : G | ((fun y : X => g • y) '' K ∩ K).Nonempty}.Finite) ∧
      ∃ K : Set X, IsCompact K ∧ ⋃ g : G, (fun y : X => g • y) '' K = univ := by
  constructor
  · rintro ⟨hiso, hp, hK⟩
    refine ⟨hiso, fun K hKc => ?_, hK⟩
    choose r hr hfin using hp
    obtain ⟨c, -, hcfin, hc⟩ := hKc.elim_finite_subcover_image (b := univ)
      (c := fun x => Metric.eball x (ENNReal.ofReal (r x / 4))) (fun x _ => Metric.isOpen_eball)
      (fun x _ => mem_iUnion₂.2 ⟨x, mem_univ x, by simpa using hr x⟩)
    refine (hcfin.biUnion fun x _ => hcfin.biUnion fun y _ =>
      finite_small_balls hiso r hr hfin x y).subset ?_
    rintro g ⟨w, ⟨z, hz, rfl⟩, hw⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hc hz)
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hc hw)
    exact mem_biUnion hx (mem_biUnion hy ⟨z, hzx, hwy⟩)
  · rintro ⟨hiso, hfin, hK⟩
    refine ⟨hiso, fun x => ?_, hK⟩
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds x
    obtain ⟨ε, hε, hsub⟩ := EMetric.mem_nhds_iff.1 hKn
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos (lt_min hε one_pos).ne' (by simp),
      (hfin K hKc).subset ?_⟩
    rintro g ⟨w, ⟨z, hz, rfl⟩, hw⟩
    rw [ENNReal.ofReal_toReal (by simp)] at hz hw
    exact ⟨g • z,
      ⟨z, hsub (Metric.mem_eball.2 (lt_of_lt_of_le (Metric.mem_eball.1 hz) (min_le_left _ _))), rfl⟩,
      hsub (Metric.mem_eball.2 (lt_of_lt_of_le (Metric.mem_eball.1 hw) (min_le_left _ _)))⟩

/-- A group with a geometric action on a non-empty CAT(0) space is finitely generated. -/
theorem fg_of_isGeometricAction {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X]
    [Nonempty X] (hX : IsCATZero X) (h : IsGeometricAction G X) : Group.FG G := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨hiso, hp, K, hK, hcov⟩ := h
  choose r hr hfin using hp
  let B : X → Set X := fun x => Metric.eball x (ENNReal.ofReal (r x / 4))
  obtain ⟨c, -, hcfin, hc⟩ := hK.elim_finite_subcover_image (b := univ) (c := B)
    (fun x _ => Metric.isOpen_eball)
    (fun x _ => mem_iUnion₂.2 ⟨x, mem_univ x, by simpa [B] using hr x⟩)
  let U := ⋃ x ∈ c, B x
  let S : Set G := {g | ∃ z ∈ U, g • z ∈ U}
  have hpair := finite_small_balls hiso r hr hfin
  have hS : S.Finite := by
    refine (hcfin.biUnion fun x _ => hcfin.biUnion fun y _ => hpair x y).subset ?_
    rintro g ⟨z, hz, hw⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hw
    exact mem_biUnion hx (mem_biUnion hy ⟨z, hzx, hwy⟩)
  have hUcov : ∀ x : X, ∃ g : G, g⁻¹ • x ∈ U := fun x => by
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 (hcov ▸ mem_univ x : x ∈ ⋃ g : G, (g • ·) '' K)
    exact ⟨g, by simpa [U] using hc hy⟩
  let A : Set X := {x | ∃ g ∈ Subgroup.closure S, g⁻¹ • x ∈ U}
  have hUopen : IsOpen U := isOpen_biUnion fun x _ => Metric.isOpen_eball
  have key : ∀ g k : G, ∀ x : X, g ∈ Subgroup.closure S → g⁻¹ • x ∈ U → k⁻¹ • x ∈ U →
      k ∈ Subgroup.closure S := fun g k x hg hgx hkx => by
    have : g⁻¹ * k ∈ S := ⟨k⁻¹ • x, hkx, by rwa [smul_smul, mul_inv_cancel_right]⟩
    simpa using mul_mem hg (Subgroup.subset_closure this)
  have hA : IsClopen A := by
    constructor
    · rw [← isOpen_compl_iff, show Aᶜ = {x | ∃ g ∉ Subgroup.closure S, g⁻¹ • x ∈ U} by
        ext x
        refine ⟨fun hx => ?_, ?_⟩
        · obtain ⟨g, hg⟩ := hUcov x
          exact ⟨g, fun h => hx ⟨g, h, hg⟩, hg⟩
        · rintro ⟨k, hk, hkx⟩ ⟨g, hg, hgx⟩
          exact hk (key g k x hg hgx hkx)]
      simp only [ofPred_exists, ofPred_and]
      exact isOpen_iUnion fun g => isOpen_const.inter (hUopen.preimage (hiso g⁻¹).continuous)
    · simp only [A, ofPred_exists, ofPred_and]
      exact isOpen_iUnion fun g => isOpen_const.inter (hUopen.preimage (hiso g⁻¹).continuous)
  have : PreconnectedSpace X := ⟨isPreconnected_of_forall_pair fun x _ y _ => by
    obtain ⟨γ, L, hγ⟩ := hX.2.1 x y
    refine ⟨γ '' Icc 0 L, subset_univ _, ⟨0, left_mem_Icc.2 hγ.1, hγ.2.1⟩,
      ⟨L, right_mem_Icc.2 hγ.1, hγ.2.2.1⟩, isPreconnected_Icc.image _ ?_⟩
    refine LipschitzOnWith.continuousOn (K := 1) fun s hs t ht => ?_
    rw [hγ.2.2.2 s hs t ht, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]⟩
  obtain ⟨g₁, hg₁⟩ := hUcov x₀
  have hAne : A.Nonempty := ⟨g₁⁻¹ • x₀, 1, one_mem _, by simpa using hg₁⟩
  have hAuniv : A = univ := hA.eq_univ hAne
  refine Group.fg_iff.2 ⟨S, eq_top_iff.2 fun k _ => ?_, hS⟩
  obtain ⟨g, hg, hgx⟩ : k • (g₁⁻¹ • x₀) ∈ A := hAuniv ▸ mem_univ _
  exact key g k _ hg hgx (by simpa using hg₁)

/-- A CAT(0) group is finitely generated. -/
theorem fg_of_isCATZeroGroup {G : Type*} [Group G] (h : IsCATZeroGroup G) : Group.FG G := by
  obtain ⟨X, _, _, hne, -, hX, hgeo⟩ := h
  exact fg_of_isGeometricAction hX hgeo

/-- A finitely generated group is countable. -/
theorem countable_of_fg {G : Type*} [Group G] (h : Group.FG G) : Countable G := by
  obtain ⟨S, hS, hfin⟩ := Monoid.fg_iff.1 (Group.fg_iff_monoid_fg.1 h)
  have := hfin.to_subtype
  refine Function.Surjective.countable (f := fun l : List S => (l.map Subtype.val).prod) fun x => ?_
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure (hS ▸ Submonoid.mem_top x)
  exact ⟨l.attach.map fun y => ⟨y.1, hl _ y.2⟩, by
    simp [List.map_map, Function.comp_def]⟩

open scoped Topology in
/-- **The universe of the space makes no difference**: a group acting geometrically on a
non-empty complete CAT(0) space in any universe is a CAT(0) group, the space being separable. -/
theorem isCATZeroGroup_of_isGeometricAction {G : Type*} [Group G] {X : Type*}
    [PseudoEMetricSpace X] [MulAction G X] [Nonempty X] [CompleteSpace X] (hX : IsCATZero X)
    (h : IsGeometricAction G X) : IsCATZeroGroup G := by
  have := countable_of_fg (fg_of_isGeometricAction hX h)
  obtain ⟨K, hK, hcov⟩ := h.2.2
  have hsep : TopologicalSpace.IsSeparable (univ : Set X) := by
    rw [← hcov]
    exact TopologicalSpace.IsSeparable.iUnion fun g =>
      (hK.isSeparable).image (h.1 g).continuous
  obtain ⟨c, hcc, hcd⟩ := hsep
  have hsmall : Small.{0} X := by
    obtain ⟨f, hf⟩ := hcc.exists_eq_range (by
      by_contra he
      rw [not_nonempty_iff_eq_empty.1 he, closure_empty] at hcd
      exact (hcd (mem_univ ‹Nonempty X›.some)).elim)
    refine small_of_injective (β := ℕ → ENNReal) (f := fun x n => edist x (f n)) fun x y hxy => ?_
    refine hX.1 x y (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le)
    obtain ⟨z, hz, hzx⟩ := EMetric.mem_closure_iff.1 (hcd (mem_univ x)) ((ε : ENNReal) / 2)
      (ENNReal.half_pos (by exact_mod_cast hε.ne'))
    obtain ⟨n, rfl⟩ : z ∈ range f := hf ▸ hz
    have hn : edist x (f n) = edist y (f n) := congrFun hxy n
    calc edist x y ≤ edist x (f n) + edist (f n) y := edist_triangle _ _ _
      _ = edist x (f n) + edist x (f n) := by rw [edist_comm (f n), hn]
      _ ≤ (ε : ENNReal) / 2 + (ε : ENNReal) / 2 := add_le_add hzx.le hzx.le
      _ = 0 + ε := by rw [ENNReal.add_halves, zero_add]
  let e : X ≃ Shrink.{0} X := equivShrink X
  let _ : PseudoEMetricSpace (Shrink.{0} X) := PseudoEMetricSpace.induced e.symm inferInstance
  let _ : MulAction G (Shrink.{0} X) :=
    { smul := fun g y => e (g • e.symm y)
      one_smul := fun y => by
        show e ((1 : G) • e.symm y) = y
        rw [one_smul, e.apply_symm_apply]
      mul_smul := fun g k y => by
        show e ((g * k) • e.symm y) = e (g • e.symm (e (k • e.symm y)))
        rw [e.symm_apply_apply, mul_smul] }
  have hie : Isometry e.symm := fun _ _ => rfl
  let ie : Shrink.{0} X ≃ᵢ X := ⟨e.symm, hie⟩
  refine ⟨Shrink.{0} X, inferInstance, inferInstance, ⟨e (Nonempty.some ‹Nonempty X›)⟩,
    ie.completeSpace, ⟨fun x y hxy => e.symm.injective (hX.1 _ _ hxy), fun x y => ?_, ?_⟩,
    fun g => ?_, fun y => ?_, ?_⟩
  · obtain ⟨γ, L, h0, h1, h2, h3⟩ := hX.2.1 (e.symm x) (e.symm y)
    exact ⟨fun t => e (γ t), L, h0, by simp [h1], by simp [h2], fun s hs t ht => by
      rw [← hie.edist_eq, e.symm_apply_apply, e.symm_apply_apply, h3 s hs t ht]⟩
  · intro a γ L b hγ hb i j s hs t ht
    rw [← hie.edist_eq]
    refine hX.2.2 (fun k => e.symm (a k)) (fun k u => e.symm (γ k u)) L b (fun k => ?_) hb i j s hs
      t ht
    exact ⟨(hγ k).1, congrArg e.symm (hγ k).2.1, congrArg e.symm (hγ k).2.2.1,
      fun u hu v hv => by rw [hie.edist_eq]; exact (hγ k).2.2.2 u hu v hv⟩
  · intro x y
    rw [← hie.edist_eq, ← hie.edist_eq x y]
    show edist (e.symm (e (g • e.symm x))) (e.symm (e (g • e.symm y))) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact h.1 g _ _
  · obtain ⟨r, hr, hfin⟩ := h.2.1 (e.symm y)
    refine ⟨r, hr, hfin.subset ?_⟩
    rintro g ⟨w, ⟨z, hz, rfl⟩, hw⟩
    refine ⟨g • e.symm z, ⟨e.symm z, hz, rfl⟩, ?_⟩
    have : edist (e.symm (e (g • e.symm z))) (e.symm y) < ENNReal.ofReal r := hw
    rwa [e.symm_apply_apply] at this
  · refine ⟨e '' K, ?_, eq_univ_of_forall fun y => ?_⟩
    · exact hK.image ie.symm.continuous
    · obtain ⟨g, k, hk, hgk⟩ := mem_iUnion.1 (hcov ▸ mem_univ (e.symm y) :
        e.symm y ∈ ⋃ g : G, (fun z : X => g • z) '' K)
      refine mem_iUnion.2 ⟨g, e k, ⟨k, hk, rfl⟩, ?_⟩
      show e (g • e.symm (e k)) = y
      rw [e.symm_apply_apply, show g • k = e.symm y from hgk, e.apply_symm_apply]

/-- The real numbers, as a group, are not a CAT(0) group. -/
theorem not_isCATZeroGroup_real : ¬ IsCATZeroGroup (Multiplicative ℝ) := by
  intro h
  have hc := countable_of_fg (fg_of_isCATZeroGroup h)
  exact not_countable (α := ℝ) (Multiplicative.ofAdd.injective.countable)

end Groups

end EMetric.CATZeroSanity
