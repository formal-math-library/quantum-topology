/-
The one holomorphic triangle on two disjoint quarters of discs, in the symmetric square of the
plane.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.DiscEscape
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.VietaTriangle
import Canon.Lemmas.HeegaardFloer.VietaCap

/-!
# Two disjoint quarter discs

The three arcs of `QuarterDisc` and their translates by `5` are three families of two arcs of the
plane.  In the symmetric square, with the complex structure, there is exactly one holomorphic
triangle connecting the pairs of the vertices `0`, `i` and `1` with their translates, over all
classes: the product of the triangles on the two quarters.  Its class avoids the basepoints outside
both quarters, and every class has Maslov index zero.

## Main results

* `FloerAnalysis.QuarterPair.exists_wFree_pairTriangle`: the triangle, in a class that avoids the
  basepoints outside.
* `FloerAnalysis.QuarterPair.eq_pairTriangle`: it is the only one, over all classes.
* `FloerAnalysis.QuarterPair.isTriangleIndex_iff`: every class has index zero.
-/

noncomputable section

namespace FloerAnalysis

namespace QuarterPair

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.PlaneModel
open HeegaardFloer.ModelDisk HeegaardFloer.VietaModel QuarterDisc
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Real

/-- The centres of the two copies. -/
def centre (k : Fin 2) : ℂ := 5 * (k : ℕ)

/-- A subset of the plane and its translate by `5`. -/
def copies (A : Set ℂ) (k : Fin 2) : Set ℂ := {p | p - centre k ∈ A}

/-- A point of the plane and its translate by `5`, as an unordered pair. -/
def pair (p : ℂ) : SymmetricProductSpace ℂ 2 :=
  SymmetricProductSpace.mk fun k => p + centre k

theorem centre_values : centre 0 = 0 ∧ centre 1 = 5 := by simp [centre]

/-- The quarter and the arcs are narrow. -/
theorem re_mem {p : ℂ} (hp : p ∈ quarter ∪ (realArc ∪ imagArc ∪ roundArc)) :
    p.re ∈ Ioo (-1) 2 := by
  rcases hp with h | ((h | h) | h)
  · exact ⟨by linarith [h.2.1], by linarith [(re_le_norm p).trans h.1]⟩
  · exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  · rw [h.1]; norm_num
  · exact ⟨by linarith [h.2.1], by linarith [(re_le_norm p).trans h.1.le]⟩

/-- Points of the copies of narrow sets determine the copy. -/
theorem eq_of_mem_copies {A B : Set ℂ} (hA : ∀ p ∈ A, p.re ∈ Ioo (-1) 2)
    (hB : ∀ p ∈ B, p.re ∈ Ioo (-1) 2) {j k : Fin 2} {p : ℂ} (hj : p ∈ copies A j)
    (hk : p ∈ copies B k) : j = k := by
  have h1 := hA _ hj
  have h2 := hB _ hk
  rw [sub_re, mem_Ioo] at h1 h2
  fin_cases j <;> fin_cases k <;> first | rfl | simp [centre] at h1 h2; linarith

/-! ### The triangle -/

/-- The copies of the quarter with the translated conformal maps are triangular regions. -/
theorem isTriangleRegion_copies (k : Fin 2) :
    IsTriangleRegion (copies quarter k) (⋃ j, copies realArc j)
      ((⋃ j, copies imagArc j) ∪ ⋃ j, copies roundArc j) (fun p => toDisc (p - centre k))
      fun z => fromDisc z + centre k where
  continuousOn := continuousOn_toDisc.comp (by fun_prop) fun _ h => h
  mapsTo _ hp := toDisc_mem hp
  left_inv p hp := by rw [fromDisc_toDisc hp, sub_add_cancel]
  inv_continuousOn := continuousOn_fromDisc.add continuousOn_const
  inv_mapsTo z hz := by
    show fromDisc z + centre k - centre k ∈ quarter
    rw [add_sub_cancel_right]
    exact (fromDisc_mem hz).1
  right_inv z hz := by rw [add_sub_cancel_right, (fromDisc_mem hz).2]
  mdifferentiable p hp := mdifferentiableAt_iff_differentiableAt.2
    (DifferentiableAt.comp (g := toDisc) (f := fun p => p - centre k) p
      (differentiableAt_toDisc (interior_subset hp : p ∈ copies quarter k)) (by fun_prop))
  inv_mdifferentiable z hz :=
    mdifferentiableAt_iff_differentiableAt.2 ((differentiableAt_fromDisc hz).add_const _)
  side_right p hp hA := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hA
    obtain rfl := eq_of_mem_copies (fun p h => re_mem (Or.inl h))
      (fun p h => re_mem (Or.inr (Or.inl (Or.inl h)))) hp hj
    exact isTriangleRegion.side_right _ hp hj
  side_left p hp hB := by
    rcases hB with hB | hB
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hB
      obtain rfl := eq_of_mem_copies (fun p h => re_mem (Or.inl h))
        (fun p h => re_mem (Or.inr (Or.inl (Or.inr h)))) hp hj
      exact isTriangleRegion.side_left _ hp (Or.inl hj)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hB
      obtain rfl := eq_of_mem_copies (fun p h => re_mem (Or.inl h))
        (fun p h => re_mem (Or.inr (Or.inr h))) hp hj
      exact isTriangleRegion.side_left _ hp (Or.inr hj)

/-- A pair of translates lies on the torus of the copies. -/
theorem pair_mem_torus {A : Set ℂ} {p : ℂ} (hp : p ∈ A) : pair p ∈ torus (copies A) :=
  ⟨fun k => p + centre k, fun k => by simpa [copies] using hp, rfl⟩

/-- The triangle exists, is holomorphic and misses the points off both quarters. -/
theorem exists_pairTriangle :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 2))
      (h : IsWhitneyTriangle (torus (copies realArc)) (torus (copies imagArc))
        (torus (copies roundArc)) (pair 0) (pair I) (pair 1) u),
      (∀ z, u z = pair (fromDisc z)) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin 2 → ℂ) (fun _ => StandardDisk.smulI 0)
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (copies realArc)) (torus (copies imagArc))
          (torus (copies roundArc)) (pair 0) (pair I) (pair 1)) ∧
      ∀ p : ℂ, (∀ k, p - centre k ∉ quarter) → IsTriangleMultiplicity p
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (copies realArc)) (torus (copies imagArc))
          (torus (copies roundArc)) (pair 0) (pair I) (pair 1)) 0 := by
  obtain ⟨v0, vI, v1⟩ := fromDisc_vertices
  exact exists_smallTriangle
    (fun z h1 h2 => pair_mem_torus ((fromDisc_mem_arcs h1).1 h2))
    (fun z h1 h2 h3 => pair_mem_torus ((fromDisc_mem_arcs h1).2.1 h2 h3))
    (fun z h1 h2 h3 => pair_mem_torus ((fromDisc_mem_arcs h1).2.2 h2 h3))
    (by rw [v0]; rfl) (by rw [vI]; rfl) (by rw [v1]; rfl) isTriangleRegion_copies

/-! ### Uniqueness -/

/-- The points outside one copy of the quarter and its lines that are far from the other one. -/
def farOutside : Set ℂ := {p | p.re < 4 ∧ p ∈ outside} ∪ {p | 2 < p.re ∧ p - 5 ∈ outside}

theorem compl_iUnion_subset_closure : (⋃ k, copies quarter k)ᶜ ⊆ closure farOutside := by
  intro p hp
  have hp' : ∀ k, p - centre k ∈ closure outside := fun k =>
    compl_quarter_subset_closure fun h => hp (mem_iUnion.2 ⟨k, h⟩)
  rcases lt_or_ge p.re 4 with h | h
  · have h0 : p ∈ closure outside := by simpa [centre_values.1] using hp' 0
    exact closure_mono subset_union_left
      ((isOpen_lt continuous_re continuous_const).inter_closure ⟨h, h0⟩)
  · have h1 : p ∈ Homeomorph.subRight (5 : ℂ) ⁻¹' closure outside := by
      simpa [centre_values.2] using hp' 1
    rw [Homeomorph.preimage_closure] at h1
    exact closure_mono subset_union_right
      ((isOpen_lt continuous_const continuous_re).inter_closure
        ⟨show (2 : ℝ) < p.re by linarith, h1⟩)

/-- From such a point a connected set off all arcs leads to infinity. -/
theorem exists_escape_copies {p : ℂ} (hp : p ∈ farOutside) :
    ∃ C : Set ℂ, p ∈ C ∧ IsPreconnected C ∧
      (∀ q ∈ C, ∀ k, q - centre k ∉ realArc ∪ imagArc ∪ roundArc) ∧
      ∀ R : ℝ, ∃ q ∈ C, R < ‖q‖ := by
  rcases hp with ⟨h, hp⟩ | ⟨h, hp⟩
  · obtain ⟨C, hpC, hC, hCA, hbig, hCre⟩ := exists_escape hp
    refine ⟨C, hpC, hC, fun q hq => Fin.forall_fin_two.2 ⟨?_, fun hA => ?_⟩, hbig⟩
    · rw [centre_values.1, sub_zero]
      exact disjoint_left.1 hCA hq
    · have h1 := (re_mem (Or.inr hA)).1
      rw [centre_values.2, sub_re, re_ofNat] at h1
      have h2 := (hCre q hq).2
      rcases le_max_iff.1 h2 with h2 | h2 <;> linarith
  · obtain ⟨C, hpC, hC, hCA, hbig, hCre⟩ := exists_escape hp
    refine ⟨(fun q => q + 5) '' C, ⟨_, hpC, by simp⟩, hC.image _ (by fun_prop), ?_, fun R => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine Fin.forall_fin_two.2 ⟨fun hA => ?_, ?_⟩
      · have h1 := (re_mem (Or.inr hA)).2
        rw [centre_values.1, sub_zero, add_re, re_ofNat] at h1
        have h2 := (hCre q hq).1
        rw [sub_re, re_ofNat] at h2
        rcases min_le_iff.1 h2 with h2 | h2 <;> linarith
      · rw [centre_values.2, add_sub_cancel_right]
        exact disjoint_left.1 hCA hq
    · obtain ⟨q, hq, hqR⟩ := hbig (R + 5)
      refine ⟨_, mem_image_of_mem _ hq, ?_⟩
      have := norm_sub_norm_le q (-5)
      rw [sub_neg_eq_add, norm_neg, norm_ofNat] at this
      show R < ‖q + 5‖
      linarith

/-- **Uniqueness in all classes.** -/
theorem eq_pairTriangle
    {ψ : TriangleClass (torus (copies realArc)) (torus (copies imagArc))
      (torus (copies roundArc)) (pair 0) (pair I) (pair 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 2)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin 2 → ℂ) (fun _ => StandardDisk.smulI 0) ψ) (z) :
    u z = pair (fromDisc z) := by
  obtain ⟨h, -, hsm, hhol⟩ := hu
  obtain ⟨v0, vI, v1⟩ := fromDisc_vertices
  have hA : ∀ t : closedBall (0 : ℂ) 1, ‖(t : ℂ)‖ = 1 → 0 ≤ (t : ℂ).re →
      ∀ p ∈ points (u t), p ∈ ⋃ j, copies realArc j := fun t h1 h2 p hp =>
    mem_iUnion_of_mem_points (h.2.2.2.1 t h1 h2) hp
  have hB : ∀ t : closedBall (0 : ℂ) 1, ‖(t : ℂ)‖ = 1 → (t : ℂ).re ≤ 0 →
      ∀ p ∈ points (u t), p ∈ (⋃ j, copies imagArc j) ∪ ⋃ j, copies roundArc j := by
    intro t h1 h2 p hp
    rcases le_total (t : ℂ).im 0 with h3 | h3
    · exact Or.inl (mem_iUnion_of_mem_points (h.2.2.2.2.1 t h1 h2 h3) hp)
    · exact Or.inr (mem_iUnion_of_mem_points (h.2.2.2.2.2 t h1 h2 h3) hp)
  refine eq_productTriangle isTriangleRegion_copies (fun i j hij => disjoint_left.2 fun p hi hj =>
    hij (eq_of_mem_copies (fun p h => re_mem (Or.inl h))
      (fun p h => re_mem (Or.inl h)) hi hj)) ⟨hsm, hhol⟩ hA hB (fun t ht => ?_)
    compl_iUnion_subset_closure (fun t ht p hp => ?_) z
  · rcases ht with ht | ht | ht
    · rw [h.1 t ht, ht, v0]; rfl
    · rw [h.2.1 t ht, ht, vI]; rfl
    · rw [h.2.2.1 t ht, ht, v1]; rfl
  · obtain ⟨C, hpC, hC, hCA, hbig⟩ := exists_escape_copies hp
    refine notMem_points_of_escape ⟨hsm, hhol⟩ hC (fun t h1 q hq hqt => ?_) hbig t hpC
    rcases le_total 0 (t : ℂ).re with h2 | h2
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hA t h1 h2 q hqt)
      exact hCA q hq k (Or.inl (Or.inl hk))
    · rcases hB t h1 h2 q hqt with hk | hk <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hk
      exacts [hCA q hq k (Or.inl (Or.inr hk)), hCA q hq k (Or.inr hk)]

/-! ### The index -/

/-- The second point of a pair minus the first, from their sum and product, when the second is to
the right. -/
def gap (e : Fin 2 → ℂ) : ℂ := (e 0 ^ 2 - 4 * e 1) ^ (2⁻¹ : ℂ)

theorem gap_vieta {P : Fin 2 → ℂ} (h : 0 < (P 1 - P 0).re) :
    gap (vieta P) = P 1 - P 0 ∧ ContinuousAt gap (vieta P) := by
  have e : vieta P 0 ^ 2 - 4 * vieta P 1 = (P 1 - P 0) ^ 2 := by
    rw [vieta_zero, vieta_one]; ring
  refine ⟨by rw [gap, e, sq_cpow_two_inv h], ?_⟩
  have hs : (P 1 - P 0) ^ 2 ∈ slitPlane := by
    have h0 : P 1 - P 0 ≠ 0 := fun h0 => by simp [h0] at h
    have habs := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
    rw [mem_slitPlane_iff_arg, arg_sq_of_re_pos h]
    exact ⟨by linarith, pow_ne_zero 2 h0⟩
  exact ContinuousAt.comp_of_eq (g := fun z : ℂ => z ^ (2⁻¹ : ℂ)) (continuousAt_cpow_const hs)
    (by fun_prop) e

/-- The tangent vectors of a copy are those of the set. -/
theorem isTangentVector_copies_iff {A : Set ℂ} {k : Fin 2} {p τ : ℂ} :
    IsTangentVector (copies A k) p τ ↔ IsTangentVector A (p - centre k) τ := by
  rw [isTangentVector_plane_iff, isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, rfl, h, hc, hd⟩
    exact ⟨fun t => γ t - centre k, rfl, h, hc.sub continuousAt_const, hd.sub_const _⟩
  · rintro ⟨γ, h0, h, hc, hd⟩
    exact ⟨fun t => γ t + centre k, by simp [h0], fun t => by simpa [copies] using h t,
      hc.add continuousAt_const, hd.add_const _⟩

/-- **The angle function of the torus of the copies** of an arc whose tangent lines are spanned by
the unit vectors `v p`, with the continuous double arguments `g p`. -/
theorem isTorusAngle_copies {A : Set ℂ} {v : ℂ → ℂ} {g : ℂ → ℝ} (hA : ∀ p ∈ A, p.re ∈ Ioo (-1) 2)
    (hg : ∀ p ∈ A, ContinuousAt g p)
    (ht : ∀ p ∈ A, ∀ τ, IsTangentVector A p τ ↔ ∃ r : ℝ, τ = r * v p)
    (hv : ∀ p ∈ A, v p ^ 2 = Complex.exp (g p * I)) :
    IsTorusAngle (copies A) fun e =>
      g ((e 0 - gap e) / 2) + g ((e 0 + gap e) / 2 - 5) + 2 * arg (gap e) := by
  intro P hP
  have h0 : P 0 ∈ A := by simpa [copies, centre] using hP 0
  have h1 : P 1 - 5 ∈ A := by simpa [copies, centre] using hP 1
  have hre : 0 < (P 1 - P 0).re := by
    have h2 := (hA _ h0).2
    have h3 := (hA _ h1).1
    rw [sub_re, re_ofNat] at h3
    rw [sub_re]
    linarith
  obtain ⟨hgap, hgc⟩ := gap_vieta hre
  have e0 : (vieta P 0 - gap (vieta P)) / 2 = P 0 := by rw [hgap, vieta_zero]; ring
  have e1 : (vieta P 0 + gap (vieta P)) / 2 - 5 = P 1 - 5 := by rw [hgap, vieta_zero]; ring
  have hG : g ((vieta P 0 - gap (vieta P)) / 2) + g ((vieta P 0 + gap (vieta P)) / 2 - 5) +
      2 * arg (gap (vieta P)) = g (P 0) + g (P 1 - 5) + 2 * arg (P 1 - P 0) := by
    rw [e0, e1, hgap]
  have hc0 : ContinuousAt (fun e : Fin 2 → ℂ => e 0) (vieta P) := (continuous_apply 0).continuousAt
  have key : ∀ r₀ r₁ : ℝ, (r₀ * v (P 0) * (r₁ * v (P 1 - 5)) * (P 0 - P 1)) ^ 2 =
      ((r₀ * r₁ * ‖P 1 - P 0‖) ^ 2 : ℝ) *
        Complex.exp ((g (P 0) + g (P 1 - 5) + 2 * arg (P 1 - P 0) : ℝ) * I) := by
    intro r₀ r₁
    rw [show ((g (P 0) + g (P 1 - 5) + 2 * arg (P 1 - P 0) : ℝ) : ℂ) * I =
      g (P 0) * I + g (P 1 - 5) * I + (2 : ℕ) * (arg (P 1 - P 0) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, ← hv _ h0, ← hv _ h1]
    have hw := norm_mul_exp_arg_mul_I (P 1 - P 0)
    push_cast
    linear_combination (r₀ * v (P 0) * (r₁ * v (P 1 - 5))) ^ 2 *
      (-(P 1 - P 0) - ‖P 1 - P 0‖ * Complex.exp (arg (P 1 - P 0) * I)) * hw
  refine ⟨(((hg _ h0).comp_of_eq ((hc0.sub hgc).div_const 2) e0).add ((hg _ h1).comp_of_eq
    (((hc0.add hgc).div_const 2).sub continuousAt_const) e1)).add (continuousAt_const.mul
      ((continuousAt_arg (Or.inl hre)).comp_of_eq hgc hgap)), fun τ hτ => ?_, ?_⟩ <;>
    simp only [hG]
  · obtain ⟨r₀, hr₀⟩ := (ht _ h0 (τ 0)).1 (by simpa [isTangentVector_copies_iff, centre] using hτ 0)
    obtain ⟨r₁, hr₁⟩ := (ht _ h1 (τ 1)).1 (by simpa [isTangentVector_copies_iff, centre] using hτ 1)
    exact ⟨_, sq_nonneg _, by rw [hr₀, hr₁, key]⟩
  · have hne : P 1 - P 0 ≠ 0 := fun h => by simp [h] at hre
    refine ⟨![v (P 0), v (P 1 - 5)], Fin.forall_fin_two.2 ⟨?_, ?_⟩, ‖P 1 - P 0‖ ^ 2,
      pow_pos (norm_pos_iff.2 hne) 2, by simpa using key 1 1⟩
    · simpa [isTangentVector_copies_iff, centre] using (ht _ h0 (v (P 0))).2 ⟨1, by simp⟩
    · simpa [isTangentVector_copies_iff, centre] using (ht _ h1 (v (P 1 - 5))).2 ⟨1, by simp⟩

/-- **The corner angle of the tori of the copies** at a pair of translates is twice the angle of
the two arcs. -/
theorem isCornerAngle_copies_iff {A B : Set ℂ} {p va vb : ℂ} (hA : ∀ p ∈ A, p.re ∈ Ioo (-1) 2)
    (hB : ∀ p ∈ B, p.re ∈ Ioo (-1) 2) (hpA : p ∈ A) (hpB : p ∈ B)
    (htA : ∀ τ, IsTangentVector A p τ ↔ ∃ r : ℝ, τ = r * va)
    (htB : ∀ τ, IsTangentVector B p τ ↔ ∃ r : ℝ, τ = r * vb) (hne : (vb / va).im ≠ 0) {Θ : ℝ} :
    IsCornerAngle vieta (copies A) (copies B) (vieta fun k => p + centre k) Θ ↔
      Θ = 2 * lineAngle va vb := by
  have hmem : ∀ {C : Set ℂ}, p ∈ C → ∀ k, p + centre k ∈ copies C k := fun h k => by
    simpa [copies] using h
  have hcl : ∀ j k : Fin 2, j ≠ k → p + centre k ∉ closure (copies B j) := fun j k hjk h => by
    have h' : (p + centre k - centre j).re ∈ Icc (-1) 2 :=
      closure_minimal (t := {q | (q - centre j).re ∈ Icc (-1 : ℝ) 2})
        (fun q hq => Ioo_subset_Icc_self (hB _ hq)) (isClosed_Icc.preimage (by fun_prop)) h
    have hp := hA p hpA
    rw [mem_Ioo] at hp
    rw [sub_re, add_re, mem_Icc] at h'
    fin_cases j <;> fin_cases k <;> first | exact hjk rfl | simp [centre] at h'; linarith
  have htB' : ∀ k τ, IsTangentVector (copies B k) (p + centre k) τ ↔ ∃ r : ℝ, τ = r * vb :=
    fun k τ => by rw [isTangentVector_copies_iff, add_sub_cancel_right]; exact htB τ
  rw [isCornerAngle_vieta_iff_of (va := fun _ => va) (vb := fun _ => vb) (hmem hpA)
    (fun p' hp' he => ?_)
    (fun k τ => by rw [isTangentVector_copies_iff, add_sub_cancel_right]; exact htA τ)
    (Fin.forall_fin_two.2
      ⟨fun τ => (isTangentVector_iUnion_iff_zero (hmem hpB 0) (hcl 1 0 (by decide))).trans
          (htB' 0 τ),
        fun τ => (isTangentVector_iUnion_iff_one (hmem hpB 1) (hcl 0 1 (by decide))).trans
          (htB' 1 τ)⟩) fun _ => hne, Fin.sum_univ_two, two_mul]
  rcases eq_or_eq_of_vieta_eq he with ⟨h0, h1⟩ | ⟨h0, -⟩
  · exact funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  · exact absurd (eq_of_mem_copies hA hA (hp' 0) (h0 ▸ hmem hpA 1)) (by decide)

/-- In the coordinates of the sum and the product every triangle on the copies has index zero. -/
theorem hasTriangleIndex_vieta_iff {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyTriangle (torus.model vieta (copies realArc))
      (torus.model vieta (copies imagArc)) (torus.model vieta (copies roundArc))
      (vieta fun k => 0 + centre k) (vieta fun k => I + centre k)
      (vieta fun k => 1 + centre k) U) {μ : ℤ} :
    HasTriangleIndex vieta (copies realArc) (copies imagArc) (copies roundArc)
      (vieta fun k => 0 + centre k) (vieta fun k => I + centre k)
      (vieta fun k => 1 + centre k) U μ ↔ μ = 0 := by
  have h0a : (0 : ℂ) ∈ realArc := by norm_num [realArc]
  have h0b : (0 : ℂ) ∈ imagArc := by norm_num [imagArc]
  have hIb : I ∈ imagArc := by norm_num [imagArc]
  have hIc : I ∈ roundArc := by norm_num [roundArc]
  have h1a : (1 : ℂ) ∈ realArc := by norm_num [realArc]
  have h1c : (1 : ℂ) ∈ roundArc := by norm_num [roundArc]
  have ra : ∀ p ∈ realArc, p.re ∈ Ioo (-1) 2 := fun p h => re_mem (Or.inr (Or.inl (Or.inl h)))
  have rb : ∀ p ∈ imagArc, p.re ∈ Ioo (-1) 2 := fun p h => re_mem (Or.inr (Or.inl (Or.inr h)))
  have rc : ∀ p ∈ roundArc, p.re ∈ Ioo (-1) 2 := fun p h => re_mem (Or.inr (Or.inr h))
  have hval : ∀ (g : ℂ → ℝ) (p : ℂ), g ((vieta (fun k => p + centre k) 0 -
      gap (vieta fun k => p + centre k)) / 2) + g ((vieta (fun k => p + centre k) 0 +
        gap (vieta fun k => p + centre k)) / 2 - 5) +
      2 * arg (gap (vieta fun k => p + centre k)) = 2 * g p := by
    intro g p
    have h5 : p + centre 1 - (p + centre 0) = 5 := by
      rw [centre_values.1, centre_values.2]; ring
    rw [(gap_vieta (by rw [h5]; norm_num)).1, h5, vieta_zero, centre_values.1, centre_values.2,
      show (p + 0 + (p + 5) - 5) / 2 = p by ring, show (p + 0 + (p + 5) + 5) / 2 - 5 = p by ring]
    simp [two_mul]
  rw [hasTriangleIndex_iff_of_isTorusAngle
    (isTorusAngle_copies (v := fun _ => 1) (g := fun _ => 0) ra (fun _ _ => continuousAt_const)
      (fun p hp τ => isTangentVector_realArc_iff hp) fun _ _ => by simp)
    (isTorusAngle_copies (v := fun _ => I) (g := fun _ => π) rb (fun _ _ => continuousAt_const)
      (fun p hp τ => isTangentVector_imagArc_iff hp) fun _ _ => by simp)
    (isTorusAngle_copies (v := fun p => I * p) (g := fun p => π + 2 * arg p) rc
      (fun p hp => continuousAt_const.add (continuousAt_const.mul
        (continuousAt_arg (mem_slitPlane_of_roundArc hp))))
      (fun p hp τ => isTangentVector_roundArc_iff hp) fun p hp => ?_)
    (fun Θ => isCornerAngle_copies_iff ra rb h0a h0b (fun τ => isTangentVector_realArc_iff h0a)
      (fun τ => isTangentVector_imagArc_iff h0b) (by simp))
    (fun Θ => isCornerAngle_copies_iff rb rc hIb hIc (fun τ => isTangentVector_imagArc_iff hIb)
      (fun τ => isTangentVector_roundArc_iff hIc) (by simp))
    (fun Θ => isCornerAngle_copies_iff ra rc h1a h1c (fun τ => isTangentVector_realArc_iff h1a)
      (fun τ => isTangentVector_roundArc_iff h1c) (by simp)) hU]
  · rw [hval (fun _ => 0), hval (fun _ => 0), hval (fun _ => π), hval (fun _ => π),
      hval (fun p => π + 2 * arg p), hval (fun p => π + 2 * arg p), lineAngle_one_I, I_mul_I,
      mul_one, lineAngle_one_I, show lineAngle I (-1) = π / 2 by simp [lineAngle], arg_I, arg_one]
    have hπ := Real.pi_pos
    constructor
    · intro h
      have : (μ : ℝ) = 0 := by nlinarith
      exact_mod_cast this
    · rintro rfl
      push_cast
      ring
  · have e := norm_mul_exp_arg_mul_I p
    rw [hp.1, ofReal_one, one_mul] at e
    rw [show ((π + 2 * arg p : ℝ) : ℂ) * I = (π : ℂ) * I + (2 : ℕ) * (arg p * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, e]
    linear_combination p ^ 2 * Complex.I_sq

/-- **The index is zero**, for every class with these vertices and from every representative. -/
theorem hasTriangleIndex_iff {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 2)}
    (h : IsWhitneyTriangle (torus (copies realArc)) (torus (copies imagArc))
      (torus (copies roundArc)) (pair 0) (pair I) (pair 1) u) {μ : ℤ} :
    HasTriangleIndex SymmetricProductSpace.mk (copies realArc) (copies imagArc) (copies roundArc)
      (pair 0) (pair I) (pair 1) u μ ↔ μ = 0 := by
  set Φ := CoefficientDiffeomorph.square 1
  have hΦ : ∀ P : Fin 2 → ℂ, Φ.symm (SymmetricProductSpace.mk P) = vieta P := fun P => by
    rw [← CoefficientDiffeomorph.square_vieta 1 P]
    exact Φ.symm_apply_apply _
  have e1 : (Φ.symm : _ → Fin 2 → ℂ) ∘ SymmetricProductSpace.mk = vieta := funext hΦ
  have e2 : (Φ : _ → SymmetricProductSpace ℂ 2) ∘ vieta = SymmetricProductSpace.mk :=
    funext (CoefficientDiffeomorph.square_vieta 1)
  set U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ) :=
    (Φ.symm.toHomeomorph : C(SymmetricProductSpace ℂ 2, Fin 2 → ℂ)).comp u
  have hUu : (Φ.toHomeomorph : C(Fin 2 → ℂ, SymmetricProductSpace ℂ 2)).comp U = u :=
    ContinuousMap.ext fun z => Φ.apply_symm_apply (u z)
  have hT : ∀ {A : Fin 2 → Set ℂ} {s}, s ∈ torus A → Φ.symm s ∈ torus.model vieta A := by
    rintro A _ ⟨P, hP, rfl⟩
    exact ⟨P, hP, (hΦ P).symm⟩
  have hU : IsWhitneyTriangle (torus.model vieta (copies realArc))
      (torus.model vieta (copies imagArc)) (torus.model vieta (copies roundArc))
      (vieta fun k => 0 + centre k) (vieta fun k => I + centre k) (vieta fun k => 1 + centre k) U :=
    ⟨fun z hz => (congrArg Φ.symm (h.1 z hz)).trans (hΦ _),
      fun z hz => (congrArg Φ.symm (h.2.1 z hz)).trans (hΦ _),
      fun z hz => (congrArg Φ.symm (h.2.2.1 z hz)).trans (hΦ _),
      fun z h1 h2 => hT (h.2.2.2.1 z h1 h2), fun z h1 h2 h3 => hT (h.2.2.2.2.1 z h1 h2 h3),
      fun z h1 h2 h3 => hT (h.2.2.2.2.2 z h1 h2 h3)⟩
  rw [← hasTriangleIndex_vieta_iff hU]
  constructor
  · intro hμ
    have h' := hasTriangleIndex_comp Φ.symm hμ
    rwa [e1, pair, pair, pair, hΦ, hΦ, hΦ] at h'
  · intro hμ
    have h' := hasTriangleIndex_comp Φ hμ
    rwa [e2, CoefficientDiffeomorph.square_vieta, CoefficientDiffeomorph.square_vieta,
      CoefficientDiffeomorph.square_vieta, hUu] at h'

/-- Every class of triangles on the copies has index zero and no other. -/
theorem isTriangleIndex_iff
    (ψ : TriangleClass (torus (copies realArc)) (torus (copies imagArc)) (torus (copies roundArc))
      (pair 0) (pair I) (pair 1)) (μ : ℤ) :
    IsTriangleIndex (copies realArc) (copies imagArc) (copies roundArc) ψ μ ↔ μ = 0 := by
  induction ψ using Quot.ind with
  | _ u =>
  exact ⟨fun ⟨_, h, _, hμ⟩ => (hasTriangleIndex_iff h).1 hμ,
    fun hμ => ⟨u.1, u.2, rfl, (hasTriangleIndex_iff u.2).2 hμ⟩⟩

/-! ### Basepoints -/

/-- Basepoints outside both copies are avoided by the class of the triangle. -/
theorem exists_wFree_pairTriangle {n : ℕ} {w : Fin n → ℂ} (hw : ∀ i k, w i - centre k ∈ outside) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 2))
      (ψ : TriangleClass (torus (copies realArc)) (torus (copies imagArc))
        (torus (copies roundArc)) (pair 0) (pair I) (pair 1)),
      (∀ z : closedBall (0 : ℂ) 1, u z = pair (fromDisc z)) ∧ IsWFreeTriangle w ψ ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin 2 → ℂ) (fun _ => StandardDisk.smulI 0) ψ := by
  obtain ⟨u, h, hu, hmem, hmult⟩ := exists_pairTriangle
  refine ⟨u, _, hu, fun i n => ?_, hmem⟩
  have h0 := hmult (w i) fun k hq => hw i k (Or.inl (Or.inl (Or.inl hq)))
  refine ⟨fun hn => ?_, fun e => e ▸ h0⟩
  have hoff := fun k => notMem_arcs (hw i k)
  simp only [mem_union, not_or] at hoff
  exact isTriangleMultiplicity_unique (fun k => ⟨(hoff k).1.1, (hoff k).1.2, (hoff k).2⟩) hn h0

end QuarterPair

end FloerAnalysis
