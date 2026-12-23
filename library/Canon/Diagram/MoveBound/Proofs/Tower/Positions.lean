/-
Polygons with their vertices at given places on other polygons.
-/
import Canon.Lemmas.Reidemeister.PolyCurve
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Ray

/-!
# Vertices on polygons

Let `v` be embedded polygons with curves `polyCurve v i`.  Increasing sequences of parameters
`P i`, periodic modulo the period, give polygons `poly v P` with vertices on those of `v`.  If no
corner of `v` lies strictly between two consecutive parameters, these polygons run along those of
`v` and are embedded.

## Main definitions

* `LowDimensionalTopology.Tower.stepVec`: the edge vectors, numbered by integers.
* `LowDimensionalTopology.Tower.IsCorner`: the parameters where the direction changes.
* `LowDimensionalTopology.Tower.IsPlaces`: the parameters of the vertices.
* `LowDimensionalTopology.Tower.poly`: the polygons through them.

## Main results

* `LowDimensionalTopology.Tower.exists_polyCurve_eq_combo`: between corners the polygons are straight.
* `LowDimensionalTopology.Tower.isEmbedded_poly`: the new polygons are embedded.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m m' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : Fin k × ZMod m → E}

/-- The vector of the edge from the vertex number `n` of the component `i`. -/
def stepVec (v : Fin k × ZMod m → E) (i : Fin k) (n : ℤ) : E :=
  v (i, ((n + 1 : ℤ) : ZMod m)) - v (i, (n : ZMod m))

/-- The parameter `x` is a vertex at which the direction of the component `i` changes. -/
def IsCorner (v : Fin k × ZMod m → E) (i : Fin k) (x : ℝ) : Prop :=
  ∃ n : ℤ, x = n ∧ ¬ SameRay ℝ (stepVec v i (n - 1)) (stepVec v i n)

/-- On one edge the curve is affine. -/
theorem polyCurve_eq_add_stepVec (v : Fin k × ZMod m → E) (i : Fin k) {n : ℤ} {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) (n + 1)) :
    polyCurve v i x = v (i, (n : ZMod m)) + (x - n) • stepVec v i n := by
  rw [polyCurve, polyPath_of_mem _ hx.1 hx.2, stepVec]

/-- The difference of two points of one edge. -/
theorem polyCurve_sub_eq (v : Fin k × ZMod m → E) (i : Fin k) {n : ℤ} {x y : ℝ}
    (hx : x ∈ Icc (n : ℝ) (n + 1)) (hy : y ∈ Icc (n : ℝ) (n + 1)) :
    polyCurve v i y - polyCurve v i x = (y - x) • stepVec v i n := by
  rw [polyCurve_eq_add_stepVec v i hx, polyCurve_eq_add_stepVec v i hy,
    add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]

/-- The curve has period `m`. -/
theorem polyCurve_add_mul (v : Fin k × ZMod m → E) (i : Fin k) (x : ℝ) (z : ℤ) :
    polyCurve v i (x + z * m) = polyCurve v i x :=
  (periodic_polyCurve v i).int_mul z x

/-- The curves of embedded polygons meet nowhere. -/
theorem eq_of_polyCurve_eq (hv : IsEmbedded (cyclicNext (Fin k) m) v) {i j : Fin k}
    {x y : ℝ} (h : polyCurve v i x = polyCurve v j y) :
    i = j ∧ ∃ z : ℤ, y = x + z * m := by
  rw [polyCurve_eq_edgePoint, polyCurve_eq_edgePoint] at h
  obtain ⟨he, hs⟩ := hv _ _ _ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ _
    ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ h
  obtain ⟨rfl, hf⟩ := Prod.mk.inj he
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hf
  refine ⟨rfl, z, ?_⟩
  have : (⌊y⌋ : ℝ) - ⌊x⌋ = m * z := by exact_mod_cast hz
  rw [← Int.floor_add_fract x, ← Int.floor_add_fract y, hs]
  linarith

/-- Parameters less than a period apart give different points. -/
theorem polyCurve_ne [NeZero m] (hv : IsEmbedded (cyclicNext (Fin k) m) v) {i : Fin k} {x y : ℝ}
    (hxy : x < y) (hyx : y < x + m) : polyCurve v i x ≠ polyCurve v i y := by
  intro h
  obtain ⟨-, z, hz⟩ := eq_of_polyCurve_eq hv h
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have h1 : (0 : ℝ) < z := by nlinarith
  have h2 : (z : ℝ) < 1 := by nlinarith
  have h1' : (0 : ℤ) < z := by exact_mod_cast h1
  have h2' : z < 1 := by exact_mod_cast h2
  omega

/-- Edge vectors are not zero. -/
theorem stepVec_ne_zero (hv : IsEmbedded (cyclicNext (Fin k) m) v) (i : Fin k) (n : ℤ) :
    stepVec v i n ≠ 0 := by
  have h := hv.ne_next (i, (n : ZMod m))
  rw [stepVec, sub_ne_zero]
  simpa [cyclicNext] using h.symm

/-- Across a stretch without corners all edges have the direction of the first. -/
theorem sameRay_of_not_isCorner (hv : IsEmbedded (cyclicNext (Fin k) m) v) {i : Fin k} (n : ℤ)
    (N : ℕ) (h : ∀ l : ℤ, n < l → l ≤ n + N → ¬ IsCorner v i l) :
    SameRay ℝ (stepVec v i n) (stepVec v i (n + N)) := by
  induction N with
  | zero => simpa using SameRay.refl (stepVec v i n)
  | succ N ih =>
    have h1 := ih fun l hl hl' => h l hl (by push_cast; omega)
    have h2 : SameRay ℝ (stepVec v i (n + N)) (stepVec v i (n + N + 1)) := by
      by_contra hc
      refine h (n + N + 1) (by omega) (by push_cast; omega) ⟨n + N + 1, rfl, ?_⟩
      rwa [add_sub_cancel_right]
    rw [Nat.cast_succ, ← add_assoc]
    exact h1.trans h2 fun h0 => absurd h0 (stepVec_ne_zero hv i _)

/-- Between two corners a component stays on a line through the first point. -/
theorem exists_smul_stepVec (hv : IsEmbedded (cyclicNext (Fin k) m) v) {i : Fin k} {a b : ℝ}
    (hfree : ∀ c ∈ Ioo a b, ¬ IsCorner v i c) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ r : ℝ, polyCurve v i x - polyCurve v i a = r • stepVec v i ⌊a⌋ := by
  suffices H : ∀ (N : ℕ) (x : ℝ), a ≤ x → x ≤ b → x ≤ ⌊a⌋ + 1 + N →
      ∃ r : ℝ, polyCurve v i x - polyCurve v i a = r • stepVec v i ⌊a⌋ by
    obtain ⟨N, hN⟩ := exists_nat_ge (x - ⌊a⌋ - 1)
    exact H N x hx.1 hx.2 (by linarith)
  intro N
  induction N with
  | zero =>
    intro x hax _ hxN
    exact ⟨x - a, polyCurve_sub_eq v i ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩
      ⟨(Int.floor_le a).trans hax, by simpa using hxN⟩⟩
  | succ N ih =>
    intro x hax hxb hxN
    rcases le_or_gt x (⌊a⌋ + 1 + N) with hle | hgt
    · exact ih x hax hxb hle
    set n : ℤ := ⌊a⌋ + (N + 1 : ℕ) with hn
    have hnR : (n : ℝ) = ⌊a⌋ + 1 + N := by push_cast [hn]; ring
    have han : a < n := by
      rw [hnR]
      linarith [Int.lt_floor_add_one a, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    obtain ⟨r, hr⟩ := ih n han.le (by linarith) (by rw [hnR])
    have hray : SameRay ℝ (stepVec v i ⌊a⌋) (stepVec v i n) :=
      sameRay_of_not_isCorner hv _ _ fun l hl hl' => hfree l
        ⟨(Int.floor_lt.1 hl), by
          have : (l : ℝ) ≤ n := by exact_mod_cast hl'
          linarith⟩
    obtain ⟨t, -, ht⟩ := hray.exists_pos_left (stepVec_ne_zero hv i _) (stepVec_ne_zero hv i _)
    refine ⟨r + (x - n) * t, ?_⟩
    rw [add_smul, mul_smul, ht, ← hr, ← polyCurve_sub_eq v i ⟨le_rfl, by linarith⟩
      ⟨by linarith, by push_cast at hxN; linarith⟩]
    abel

/-- Between two corners a component runs through the whole segment between its ends. -/
theorem exists_polyCurve_eq_combo (hv : IsEmbedded (cyclicNext (Fin k) m) v) {i : Fin k} {a b : ℝ}
    (hab : a ≤ b) (hfree : ∀ c ∈ Ioo a b, ¬ IsCorner v i c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc a b, polyCurve v i x = (1 - s) • polyCurve v i a + s • polyCurve v i b := by
  set d := stepVec v i ⌊a⌋
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ d
    (norm_ne_zero_iff.2 (stepVec_ne_zero hv i _))
  have hfd : f d ≠ 0 := by rw [hf]; simpa using stepVec_ne_zero hv i _
  set g : ℝ → ℝ := fun x => f (polyCurve v i x - polyCurve v i a) / f d with hg
  have hval : ∀ x ∈ Icc a b, polyCurve v i x - polyCurve v i a = g x • d := fun x hx => by
    obtain ⟨r, hr⟩ := exists_smul_stepVec hv hfree hx
    have : g x = r := by
      simp only [hg, hr, map_smul, smul_eq_mul]
      exact mul_div_cancel_right₀ r hfd
    rw [this, hr]
  have hga : g a = 0 := by simp [hg]
  have hgc : Continuous g :=
    (f.continuous.comp ((continuous_polyCurve v i).sub continuous_const)).div_const _
  obtain ⟨x, hx, hgx⟩ := intermediate_value_uIcc hgc.continuousOn
    (show s * g b ∈ uIcc (g a) (g b) by
      rw [hga]
      rcases le_total 0 (g b) with h | h
      · rw [uIcc_of_le h]; exact ⟨mul_nonneg hs.1 h, mul_le_of_le_one_left h hs.2⟩
      · rw [uIcc_of_ge h]; exact ⟨by nlinarith [hs.2], mul_nonpos_of_nonneg_of_nonpos hs.1 h⟩)
  rw [uIcc_of_le hab] at hx
  refine ⟨x, hx, ?_⟩
  rw [← sub_eq_zero]
  calc _ = (polyCurve v i x - polyCurve v i a) - s • (polyCurve v i b - polyCurve v i a) := by
        module
    _ = 0 := by rw [hval x hx, hval b ⟨hab, le_rfl⟩, hgx, mul_smul, sub_self]

/-! ### Places of vertices -/

/-- The parameters `p` are those of the vertices of a polygon with `m'` vertices per period:
increasing and periodic. -/
structure IsPlaces (m m' : ℕ) (p : ℤ → ℝ) : Prop where
  /-- The parameters increase. -/
  strictMono : StrictMono p
  /-- One period further the parameter is one period further. -/
  add_period : ∀ j, p (j + m') = p j + m

variable {p : ℤ → ℝ}

/-- Whole periods further. -/
theorem IsPlaces.add_mul (hp : IsPlaces m m' p) (j z : ℤ) : p (j + z * m') = p j + z * m := by
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih =>
    rw [show j + ((z : ℤ) + 1) * m' = j + (z : ℤ) * m' + m' by ring, hp.add_period, ih]
    push_cast
    ring
  | pred z ih =>
    have h := hp.add_period (j + (-(z : ℤ) - 1) * m')
    rw [show j + (-(z : ℤ) - 1) * m' + m' = j + (-(z : ℤ)) * m' by ring, ih] at h
    push_cast at h ⊢
    linarith

/-- The polygons through the points with parameters `P`. -/
def poly (v : Fin k × ZMod m → E) (P : Fin k → ℤ → ℝ) : Fin k × ZMod m' → E :=
  fun a => polyCurve v a.1 (P a.1 (a.2.val : ℤ))

/-- The vertex with an integer number. -/
theorem poly_intCast [NeZero m'] {P : Fin k → ℤ → ℝ} (hP : ∀ i, IsPlaces m m' (P i)) (i : Fin k)
    (j : ℤ) :
    poly (m' := m') v P (i, (j : ZMod m')) = polyCurve v i (P i j) := by
  have h : ((j : ZMod m').val : ℤ) + (j / m') * m' = j := by
    rw [ZMod.val_intCast, mul_comm]
    exact Int.emod_add_mul_ediv j m'
  rw [poly]
  conv_rhs => rw [← h, (hP i).add_mul, polyCurve_add_mul]

/-- An edge, by the parameters of its ends. -/
theorem edgePoint_poly [NeZero m'] {P : Fin k → ℤ → ℝ} (hP : ∀ i, IsPlaces m m' (P i)) (i : Fin k)
    (j : ℤ) (s : ℝ) :
    edgePoint (cyclicNext (Fin k) m') (poly v P) (i, (j : ZMod m')) s =
      (1 - s) • polyCurve v i (P i j) + s • polyCurve v i (P i (j + 1)) := by
  have h : cyclicNext (Fin k) m' (i, (j : ZMod m')) = (i, ((j + 1 : ℤ) : ZMod m')) := by
    simp [cyclicNext]
  rw [edgePoint, h, poly_intCast hP, poly_intCast hP]

/-- Consecutive parameters are less than a period apart. -/
theorem IsPlaces.lt_add (hp : IsPlaces m m' p) (hm' : 2 ≤ m') (j : ℤ) : p (j + 1) < p j + m := by
  rw [← hp.add_period]
  exact hp.strictMono (by omega)

/-- **Polygons along embedded polygons are embedded.**  Every point of a new edge is either the
point of the old polygons with a parameter between the ends of the edge, or off the old polygons
but for such parameters. -/
theorem isEmbedded_poly_of_separated [NeZero m] [NeZero m'] (hm' : 2 ≤ m')
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) {P : Fin k → ℤ → ℝ}
    (hP : ∀ i, IsPlaces m m' (P i)) {i₀ : Fin k} {j₀ : ℤ}
    (hon : ∀ i j, (i ≠ i₀ ∨ ¬ (m' : ℤ) ∣ j - j₀) → ∀ c ∈ Ioo (P i j) (P i (j + 1)),
      ¬ IsCorner v i c)
    (hoff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i x, polyCurve v i x =
        (1 - s) • polyCurve v i₀ (P i₀ j₀) + s • polyCurve v i₀ (P i₀ (j₀ + 1)) →
      i = i₀ ∧ ∃ z : ℤ, x + z * m ∈ Ioo (P i₀ j₀) (P i₀ (j₀ + 1))) :
    IsEmbedded (cyclicNext (Fin k) m') (poly v P) := by
  -- the parameter of a point on an edge that is not special
  have hparam : ∀ i j, (i ≠ i₀ ∨ ¬ (m' : ℤ) ∣ j - j₀) → ∀ s ∈ Ico (0 : ℝ) 1,
      ∃ x ∈ Ico (P i j) (P i (j + 1)), polyCurve v i x =
        (1 - s) • polyCurve v i (P i j) + s • polyCurve v i (P i (j + 1)) := by
    intro i j hij s hs
    obtain ⟨x, hx, he⟩ := exists_polyCurve_eq_combo hv ((hP i).strictMono (by omega)).le
      (hon i j hij) (Ico_subset_Icc_self hs)
    refine ⟨x, ⟨hx.1, hx.2.lt_of_ne ?_⟩, he⟩
    rintro rfl
    have h0 : (1 - s) • (polyCurve v i (P i j) - polyCurve v i (P i (j + 1))) = 0 := by
      calc _ = ((1 - s) • polyCurve v i (P i j) + s • polyCurve v i (P i (j + 1))) -
            polyCurve v i (P i (j + 1)) := by module
        _ = 0 := by rw [← he, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · linarith [hs.2]
    · exact polyCurve_ne hv ((hP i).strictMono (by omega)) ((hP i).lt_add hm' j)
        (sub_eq_zero.1 h)
  -- equal points have equal edges
  have hedge : ∀ i j i' j' (x x' : ℝ), x ∈ Ico (P i j) (P i (j + 1)) →
      x' ∈ Ico (P i' j') (P i' (j' + 1)) → i = i' → (∃ z : ℤ, x' = x + z * m) →
      (m' : ℤ) ∣ j' - j := by
    rintro i j _ j' x x' hx hx' rfl ⟨z, rfl⟩
    have e1 := (hP i).add_mul j z
    have e2 := (hP i).add_mul (j + 1) z
    have h1 : P i j' < P i (j + 1 + z * m') := by rw [e2]; linarith [hx'.1, hx.2]
    have h2 : P i (j + z * m') < P i (j' + 1) := by rw [e1]; linarith [hx'.2, hx.1]
    have h1' := (hP i).strictMono.lt_iff_lt.1 h1
    have h2' := (hP i).strictMono.lt_iff_lt.1 h2
    exact ⟨z, by rw [mul_comm]; omega⟩
  -- the parameter of any point of the old polygons on a new edge
  have hkey : ∀ i j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ i' y, polyCurve v i' y =
      (1 - s) • polyCurve v i (P i j) + s • polyCurve v i (P i (j + 1)) →
      ∃ x ∈ Ico (P i j) (P i (j + 1)), i' = i ∧ ∃ z : ℤ, x = y + z * m := by
    intro i j s hs i' y hy
    by_cases hsp : i = i₀ ∧ (m' : ℤ) ∣ j - j₀
    · obtain ⟨rfl, z, hz⟩ := hsp
      have ej : j = j₀ + z * m' := by linarith [mul_comm (m' : ℤ) z]
      rcases hs.1.eq_or_lt with h0 | h0
      · subst h0
        obtain ⟨hi, z', hz'⟩ := eq_of_polyCurve_eq hv
          (show polyCurve v i' y = polyCurve v i (P i j) by simpa using hy)
        exact ⟨_, ⟨le_rfl, (hP i).strictMono (by omega)⟩, hi, z', hz'⟩
      · subst ej
        rw [show j₀ + z * m' + 1 = j₀ + 1 + z * m' by ring, (hP i).add_mul, (hP i).add_mul,
          polyCurve_add_mul, polyCurve_add_mul] at hy
        obtain ⟨hi, w, hw⟩ := hoff s ⟨h0, hs.2⟩ i' y hy
        refine ⟨y + w * m + z * m, ⟨?_, ?_⟩, hi, w + z, by push_cast; ring⟩
        · rw [(hP i).add_mul]; linarith [hw.1]
        · rw [show j₀ + z * m' + 1 = j₀ + 1 + z * m' by ring, (hP i).add_mul]; linarith [hw.2]
    · obtain ⟨x, hx, he⟩ := hparam i j (not_and_or.1 hsp) s hs
      obtain ⟨hi, z, hz⟩ := eq_of_polyCurve_eq hv (hy.trans he.symm)
      exact ⟨x, hx, hi, z, hz⟩
  intro a b s hs t ht hst
  obtain ⟨i, a⟩ := a
  obtain ⟨i', b⟩ := b
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨j', rfl⟩ := ZMod.intCast_surjective b
  rw [edgePoint_poly hP, edgePoint_poly hP] at hst
  have hsame : i = i' ∧ (m' : ℤ) ∣ j' - j := by
    by_cases hsp : i = i₀ ∧ (m' : ℤ) ∣ j - j₀
    · by_cases hsp' : i' = i₀ ∧ (m' : ℤ) ∣ j' - j₀
      · exact ⟨hsp.1.trans hsp'.1.symm, by simpa using dvd_sub hsp'.2 hsp.2⟩
      · obtain ⟨x', hx', he'⟩ := hparam i' j' (not_and_or.1 hsp') t ht
        obtain ⟨x, hx, hi, z, hz⟩ := hkey i j s hs i' x' (he'.trans hst.symm)
        exact ⟨hi.symm, hedge i j i' j' x x' hx hx' hi.symm ⟨-z, by push_cast; linarith⟩⟩
    · obtain ⟨x, hx, he⟩ := hparam i j (not_and_or.1 hsp) s hs
      obtain ⟨x', hx', hi, hz⟩ := hkey i' j' t ht i x (he.trans hst)
      exact ⟨hi, hedge i j i' j' x x' hx hx' hi hz⟩
  obtain ⟨rfl, w, hw⟩ := hsame
  have hj : j' = j + w * m' := by linarith [mul_comm (m' : ℤ) w]
  refine ⟨Prod.ext rfl ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨w, hw⟩), ?_⟩
  rw [hj, show j + w * m' + 1 = j + 1 + w * m' by ring, (hP i).add_mul, (hP i).add_mul,
    polyCurve_add_mul, polyCurve_add_mul] at hst
  have h0 : (s - t) • (polyCurve v i (P i (j + 1)) - polyCurve v i (P i j)) = 0 := by
    calc _ = ((1 - s) • polyCurve v i (P i j) + s • polyCurve v i (P i (j + 1))) -
          ((1 - t) • polyCurve v i (P i j) + t • polyCurve v i (P i (j + 1))) := by module
      _ = 0 := by rw [hst, sub_self]
  rcases smul_eq_zero.1 h0 with h | h
  · linarith
  · exact absurd (sub_eq_zero.1 h).symm
      (polyCurve_ne hv ((hP i).strictMono (by omega)) ((hP i).lt_add hm' j))

/-- Every corner is a parameter of a vertex. -/
def HasCorners (v : Fin k × ZMod m → E) (P : Fin k → ℤ → ℝ) : Prop :=
  ∀ i x, IsCorner v i x → x ∈ range (P i)

/-- Between consecutive vertices there are no corners. -/
theorem HasCorners.not_isCorner {P : Fin k → ℤ → ℝ} (hP : ∀ i, IsPlaces m m' (P i))
    (hC : HasCorners v P) (i : Fin k) (j : ℤ) : ∀ c ∈ Ioo (P i j) (P i (j + 1)),
    ¬ IsCorner v i c := by
  intro c hc hcorner
  obtain ⟨l, rfl⟩ := hC i c hcorner
  have h1 := (hP i).strictMono.lt_iff_lt.1 hc.1
  have h2 := (hP i).strictMono.lt_iff_lt.1 hc.2
  omega

/-- **The polygons through places that contain all corners are embedded.** -/
theorem isEmbedded_poly [NeZero m] [NeZero m'] (hm' : 2 ≤ m')
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) {P : Fin k → ℤ → ℝ}
    (hP : ∀ i, IsPlaces m m' (P i)) (hC : HasCorners v P) :
    IsEmbedded (cyclicNext (Fin k) m') (poly v P) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact fun a => a.1.elim0
  refine isEmbedded_poly_of_separated hm' hv hP (i₀ := ⟨0, hk⟩) (j₀ := 0)
    (fun i j _ => hC.not_isCorner hP i j) fun s hs i x hx => ?_
  obtain ⟨y, hy, he⟩ := exists_polyCurve_eq_combo hv ((hP _).strictMono zero_lt_one).le
    (hC.not_isCorner hP _ 0) (Ioo_subset_Icc_self hs)
  obtain ⟨hi, z, hz⟩ := eq_of_polyCurve_eq hv (hx.trans he.symm)
  refine ⟨hi, z, ?_⟩
  rw [← hz]
  have hne := polyCurve_ne hv (i := ⟨0, hk⟩) ((hP ⟨0, hk⟩).strictMono zero_lt_one)
    (by simpa using (hP ⟨0, hk⟩).lt_add hm' 0)
  refine ⟨hy.1.lt_of_ne ?_, hy.2.lt_of_ne ?_⟩ <;> rintro rfl <;>
    rw [← sub_eq_zero] at he
  · refine hne (sub_eq_zero.1 ((smul_eq_zero.1 (?_ : s • _ = (0 : E))).resolve_left hs.1.ne'))
    rw [← he]; module
  · refine hne (sub_eq_zero.1 ((smul_eq_zero.1 (?_ : (1 - s) • _ = (0 : E))).resolve_left
      (by linarith [hs.2])))
    rw [← neg_eq_zero, ← he]; module

end LowDimensionalTopology.Tower
