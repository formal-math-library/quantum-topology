/-
The explicit saddle is contractible.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Hyperbola
import Mathlib.Topology.Homotopy.Contractible

/-!
# The explicit saddle is contractible

In the coordinates `x |x|` and `y |y|` of the plane the arcs of the hyperbolas become broken lines.
Each level of the saddle contracts along these lines to its two vertices, and then the vertices of
all levels run into the centre of the saddle.

## Main definitions and results

* `RefinedNotions.signedSq`: the homeomorphism `x ↦ x |x|` of the line.
* `RefinedNotions.flatSaddle c`: the saddle in the coordinates `x |x|` and `y |y|`.
* `RefinedNotions.contractibleSpace_saddleSurface`: the saddle is contractible.
-/

open Set

noncomputable section

namespace RefinedNotions

/-- The homeomorphism `x ↦ x |x|` of the line. -/
def signedSq : ℝ ≃ₜ ℝ where
  toFun x := x * |x|
  invFun x := √x - √(-x)
  left_inv x := by
    rcases le_total 0 x with h | h
    · simp only [abs_of_nonneg h]
      rw [Real.sqrt_mul_self h, Real.sqrt_eq_zero_of_nonpos (by nlinarith), sub_zero]
    · simp only [abs_of_nonpos h]
      rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), show -(x * -x) = -x * -x by ring,
        Real.sqrt_mul_self (by linarith), zero_sub, neg_neg]
  right_inv x := by
    rcases le_total 0 x with h | h
    · simp only [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h), sub_zero,
        abs_of_nonneg (Real.sqrt_nonneg x), Real.mul_self_sqrt h]
    · simp only [Real.sqrt_eq_zero_of_nonpos h, zero_sub, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg (-x)), neg_mul, Real.mul_self_sqrt (neg_nonneg.2 h),
        neg_neg]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The size of the signed square is the square. -/
theorem abs_signedSq (x : ℝ) : |signedSq x| = x ^ 2 := by
  rw [show signedSq x = x * |x| from rfl, abs_mul, abs_abs, abs_mul_abs_self, pow_two]

/-- The saddle in the coordinates `x |x|` and `y |y|`. -/
def flatSaddle (c : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (1 + c p.2.2) * |p.1| - (1 - c p.2.2) * |p.2.1| = c p.2.2 ∧ |p.1| + |p.2.1| ≤ 1 ∧
    p.2.2 ∈ Icc (0 : ℝ) 1}

/-- The two forms of the saddle are homeomorphic. -/
theorem nonempty_homeomorph_flatSaddle (c : ℝ → ℝ) :
    Nonempty (saddleSurface c ≃ₜ flatSaddle c) := by
  refine ⟨(((Complex.equivRealProdCLM.toHomeomorph.trans (signedSq.prodCongr signedSq)).prodCongr
    (Homeomorph.refl ℝ)).trans (Homeomorph.prodAssoc ℝ ℝ ℝ)).subtype fun p => ?_⟩
  change p ∈ saddleSurface c ↔ (signedSq p.1.re, signedSq p.1.im, p.2) ∈ flatSaddle c
  have h1 : ‖p.1‖ ≤ 1 ↔ p.1.re ^ 2 + p.1.im ^ 2 ≤ 1 := by
    rw [← sq_norm_eq, sq_le_one_iff₀ (norm_nonneg _)]
  simp only [saddleSurface, flatSaddle, mem_ofPred_eq, abs_signedSq, mem_hyperbola_iff, h1,
    sub_eq_zero]
  tauto

/-! ### Vertices -/

/-- The number `x` moved into the interval `[-a, a]`. -/
def clamp (a x : ℝ) : ℝ := max (-a) (min a x)

/-- A point outside the interval runs along a segment to the end of the interval on its side. -/
theorem abs_lineMap_clamp {a x s : ℝ} (ha : 0 ≤ a) (hx : a ≤ |x|) (hs : s ∈ Icc (0 : ℝ) 1) :
    |(1 - s) * x + s * clamp a x| = (1 - s) * |x| + s * a := by
  have h1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have h0 : 0 ≤ s := hs.1
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [clamp, min_eq_left hx, max_eq_right (by linarith), abs_of_nonneg (by positivity)]
  · rw [abs_of_nonpos h] at hx ⊢
    rw [clamp, min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by nlinarith)]
    ring

/-- The coordinate of the vertices on the real axis. -/
def vertex (c : ℝ) : ℝ := max c 0 / (1 + max c 0)

/-- The coordinate of a vertex is not negative. -/
theorem vertex_nonneg (c : ℝ) : 0 ≤ vertex c := by
  unfold vertex
  positivity

/-- The vertices move outwards with the parameter. -/
theorem vertex_mono {c d : ℝ} (h : max c 0 ≤ max d 0) : vertex c ≤ vertex d := by
  unfold vertex
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The vertices lie on the broken lines. -/
theorem vertex_eq {c : ℝ} (h : |c| < 1) :
    (1 + c) * vertex c - (1 - c) * vertex (-c) = c ∧ vertex c + vertex (-c) ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  unfold vertex
  rcases le_total 0 c with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -c ≤ 0), zero_div, add_zero,
      div_le_one (by linarith)]
    exact ⟨by field_simp; ring, by linarith⟩
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -c), zero_div, zero_add,
      div_le_one (by linarith), ← sub_eq_add_neg, mul_div_cancel₀ _ (by linarith)]
    exact ⟨by ring, by linarith⟩

/-- The points of the broken lines are at least as far from the axes as the vertices. -/
theorem vertex_le {c x y : ℝ} (h : |c| < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : (1 + c) * x - (1 - c) * y = c) : vertex c ≤ x ∧ vertex (-c) ≤ y := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  unfold vertex
  rcases le_total 0 c with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -c ≤ 0), zero_div]
    exact ⟨(div_le_iff₀ (by linarith)).2 (by nlinarith), hy⟩
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -c), zero_div]
    exact ⟨hx, (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩

/-! ### The contraction -/

/-- The saddle contracts if the vertices of all levels run into a level `t₀` without vertices. -/
theorem contractibleSpace_flatSaddle {c : ℝ → ℝ} (hc : Continuous c) (h1 : ∀ t, |c t| < 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h0 : c t₀ = 0) (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      max (c (t₀ + s * (t - t₀))) 0 ≤ max (c t) 0 ∧
        max (-c (t₀ + s * (t - t₀))) 0 ≤ max (-c t) 0) : ContractibleSpace (flatSaddle c) := by
  have hv : Continuous vertex := by
    unfold vertex
    exact (by fun_prop : Continuous fun c : ℝ => max c 0).div (by fun_prop) fun c => by positivity
  have hle : ∀ p ∈ flatSaddle c, vertex (c p.2.2) ≤ |p.1| ∧ vertex (-c p.2.2) ≤ |p.2.1| :=
    fun p hp => vertex_le (h1 _) (abs_nonneg _) (abs_nonneg _) hp.1
  have hclamp : ∀ {a x : ℝ}, 0 ≤ a → a ≤ |x| → |clamp a x| = a := fun {a x} ha hx => by
    simpa using abs_lineMap_clamp (s := 1) ha hx (by simp)
  -- the vertices of the level `t` run into the level `t₀`
  have hmem : ∀ p ∈ flatSaddle c, ∀ s ∈ Icc (0 : ℝ) 1,
      (clamp (vertex (c (t₀ + s * (p.2.2 - t₀)))) p.1,
        clamp (vertex (-c (t₀ + s * (p.2.2 - t₀)))) p.2.1, t₀ + s * (p.2.2 - t₀)) ∈
          flatSaddle c := by
    intro p hp s hs
    have h2 := hm p.2.2 hp.2.2 s hs
    have h3 := hle p hp
    have h4 := vertex_eq (h1 (t₀ + s * (p.2.2 - t₀)))
    simp only [flatSaddle, mem_ofPred_eq]
    rw [hclamp (vertex_nonneg _) ((vertex_mono h2.1).trans h3.1),
      hclamp (vertex_nonneg _) ((vertex_mono h2.2).trans h3.2)]
    exact ⟨h4.1, h4.2, (convex_Icc 0 1).add_smul_sub_mem ht₀ hp.2.2 hs⟩
  -- the points of a level run into its vertices
  have hmem' : ∀ p ∈ flatSaddle c, ∀ s ∈ Icc (0 : ℝ) 1,
      ((1 - s) * p.1 + s * clamp (vertex (c p.2.2)) p.1,
        (1 - s) * p.2.1 + s * clamp (vertex (-c p.2.2)) p.2.1, p.2.2) ∈ flatSaddle c := by
    intro p hp s hs
    have h3 := hle p hp
    have h4 := vertex_eq (h1 p.2.2)
    obtain ⟨h5, h6, h7⟩ := hp
    simp only [flatSaddle, mem_ofPred_eq]
    rw [abs_lineMap_clamp (vertex_nonneg _) h3.1 hs, abs_lineMap_clamp (vertex_nonneg _) h3.2 hs]
    exact ⟨by linear_combination (1 - s) * h5 + s * h4.1, by nlinarith [h4.2, hs.1, hs.2], h7⟩
  have hcl : Continuous fun p : ℝ × ℝ => clamp p.1 p.2 := by unfold clamp; fun_prop
  let F : C(unitInterval × flatSaddle c, flatSaddle c) :=
    ⟨fun x => ⟨_, hmem x.2 x.2.2 x.1 x.1.2⟩, Continuous.subtype_mk
      ((hcl.comp (f := fun x : unitInterval × flatSaddle c =>
        (vertex (c (t₀ + x.1 * (x.2.1.2.2 - t₀))), x.2.1.1)) (by fun_prop)).prodMk
      ((hcl.comp (f := fun x : unitInterval × flatSaddle c =>
        (vertex (-c (t₀ + x.1 * (x.2.1.2.2 - t₀))), x.2.1.2.1)) (by fun_prop)).prodMk
          (by fun_prop))) _⟩
  have H1 : (ContinuousMap.id (flatSaddle c)).Homotopic
      (F.comp (.prodMk (.const _ 1) (.id _))) := ⟨{
    toFun := fun x => ⟨_, hmem' x.2 x.2.2 x.1 x.1.2⟩
    continuous_toFun := by
      have a1 := hcl.comp (f := fun x : unitInterval × flatSaddle c =>
        (vertex (c x.2.1.2.2), x.2.1.1)) (by fun_prop)
      have a2 := hcl.comp (f := fun x : unitInterval × flatSaddle c =>
        (vertex (-c x.2.1.2.2), x.2.1.2.1)) (by fun_prop)
      simp only [Function.comp_def] at a1 a2
      exact Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun p => Subtype.ext (by simp)
    map_one_left := fun p => Subtype.ext (by simp [F]) }⟩
  have H2 : (F.comp (.prodMk (.const _ 1) (.id _))).Homotopic
      (.const _ (⟨(0, 0, t₀), by simp [h0], by simp, ht₀⟩ : flatSaddle c)) := ⟨{
    toFun := fun x => F (unitInterval.symm x.1, x.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => by simp
    map_one_left := fun p => Subtype.ext (by simp [F, h0, vertex, clamp]) }⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, H1.trans H2⟩

/-- **The saddle is contractible**, if its parameter is monotone and changes the sign. -/
theorem contractibleSpace_saddleSurface {c : ℝ → ℝ} (hc : Continuous c) (h1 : ∀ t, |c t| < 1)
    (h0 : c 0 * c 1 ≤ 0) (hm : MonotoneOn c (Icc 0 1) ∨ AntitoneOn c (Icc 0 1)) :
    ContractibleSpace (saddleSurface c) := by
  obtain ⟨t₀, ht₀, hct⟩ : ∃ t ∈ Icc (0 : ℝ) 1, c t = 0 := by
    rcases mul_nonpos_iff.1 h0 with h | h
    · exact intermediate_value_Icc' zero_le_one hc.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Icc zero_le_one hc.continuousOn ⟨h.1, h.2⟩
  -- `c` at a level between `t₀` and `t` lies between `0` and `c t`
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ c (t₀ + s * (t - t₀)) ∧ c (t₀ + s * (t - t₀)) ≤ c t ∨
        c t ≤ c (t₀ + s * (t - t₀)) ∧ c (t₀ + s * (t - t₀)) ≤ 0 := fun t ht s hs => by
    have hu := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht₀ ht hs
    simp only [smul_eq_mul] at hu
    rw [← hct]
    rcases le_total t₀ t with h | h
    · have h2 : t₀ ≤ t₀ + s * (t - t₀) := by nlinarith [hs.1]
      have h3 : t₀ + s * (t - t₀) ≤ t := by nlinarith [hs.2]
      exact hm.imp (fun hm => ⟨hm ht₀ hu h2, hm hu ht h3⟩) fun hm => ⟨hm hu ht h3, hm ht₀ hu h2⟩
    · have h2 : t₀ + s * (t - t₀) ≤ t₀ := by nlinarith [hs.1]
      have h3 : t ≤ t₀ + s * (t - t₀) := by nlinarith [hs.2]
      exact hm.symm.imp (fun hm => ⟨hm hu ht₀ h2, hm ht hu h3⟩)
        fun hm => ⟨hm ht hu h3, hm hu ht₀ h2⟩
  obtain ⟨e⟩ := nonempty_homeomorph_flatSaddle c
  have := contractibleSpace_flatSaddle hc h1 ht₀ hct fun t ht s hs => by
    rcases key t ht s hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨max_le_max_right 0 b, by
        rw [max_eq_right (neg_nonpos.2 a), max_eq_right (neg_nonpos.2 (a.trans b))]⟩
    · exact ⟨by rw [max_eq_right b, max_eq_right (a.trans b)], max_le_max_right 0 (neg_le_neg a)⟩
  exact e.contractibleSpace

end RefinedNotions

end
