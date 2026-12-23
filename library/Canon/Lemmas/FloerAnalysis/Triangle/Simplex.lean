/-
Whitney triangles and holomorphic triangles over a triangle of the plane instead of the disk.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.BorderedFloer.ConformalTriangle
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain

/-!
# Triangles over the two-simplex

Whitney triangles are maps of the closed unit disk with the vertices `-1`, `i`, `-i`.  By the
theorem of Riemann and Carathéodory the disk with these vertices is any closed triangle `a`, `b`,
`c` of the plane whose vertices follow one another clockwise.  So Whitney triangles, their classes
and the holomorphic triangles of a class may be read as maps of such a triangle.

## Main results

* `FloerAnalysis.exists_simplexMap`: the conformal map of the disk onto the triangle.
* `FloerAnalysis.exists_triangleClass_equiv_simplex`: Whitney triangles and their classes.
* `FloerAnalysis.exists_forall_mem_triangleModuli_iff`: holomorphic triangles.
-/

open Complex HeegaardFloer Metric Set
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis

/-- The coordinates of a point of the plane in the frame `a`, `b` are unique. -/
theorem eq_and_eq_of_smul_add_smul_eq {a b : ℂ} (h : (conj a * b).im < 0) {s t s' t' : ℝ}
    (e : s • a + t • b = s' • a + t' • b) : s = s' ∧ t = t' := by
  have h1 : (s - s') * a.re + (t - t') * b.re = 0 := by
    have := congrArg re e
    simp at this
    linarith
  have h2 : (s - s') * a.im + (t - t') * b.im = 0 := by
    have := congrArg im e
    simp at this
    linarith
  have hd : a.re * b.im - a.im * b.re ≠ 0 := by
    simp at h
    intro h0
    linarith
  constructor
  · have : (s - s') * (a.re * b.im - a.im * b.re) = 0 := by
      linear_combination b.im * h1 - b.re * h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)
  · have : (t - t') * (a.re * b.im - a.im * b.re) = 0 := by
      linear_combination a.re * h2 - a.im * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)

/-- Every point of the plane has coordinates in the frame `a`, `b`. -/
theorem exists_frame_coordinates {a b : ℂ} (h : (conj a * b).im < 0) :
    ∃ S T : ℂ → ℝ, Continuous S ∧ Continuous T ∧ ∀ w, w = S w • a + T w • b := by
  refine ⟨fun w => (conj w * b).im / (conj a * b).im, fun w => (conj a * w).im / (conj a * b).im,
    by fun_prop, by fun_prop, fun w => ?_⟩
  have hd := h.ne
  simp only [mul_im, conj_re, conj_im, neg_mul, ← sub_eq_add_neg] at hd ⊢
  apply Complex.ext <;> simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd] <;> ring

/-- The points of a closed triangle of the plane. -/
theorem convexHull_triangle (a b c : ℂ) : convexHull ℝ {a, b, c} =
    {w | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ w = a + (s • (b - a) + t • (c - a))} := by
  ext w
  simp only [convexHull_insert (insert_nonempty b {c}), convexHull_pair, mem_convexJoin,
    mem_singleton_iff, exists_eq_left, segment_eq_image_lineMap, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, r, hr, rfl⟩
    refine ⟨r * (1 - q), r * q, mul_nonneg hr.1 (by linarith [hq.2]), mul_nonneg hr.1 hq.1,
      by nlinarith [hr.2], ?_⟩
    simp only [AffineMap.lineMap_apply_module']
    module
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    rcases (add_nonneg hs ht).eq_or_lt with h0 | h0
    · refine ⟨b, ⟨0, by simp, by simp⟩, 0, by simp, ?_⟩
      have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      simp [hs0, ht0]
    · refine ⟨_, ⟨t / (s + t), ⟨div_nonneg ht h0.le, (div_le_one h0).2 (by linarith)⟩, rfl⟩, s + t,
        ⟨h0.le, hst⟩, ?_⟩
      have hq : (s + t) * (t / (s + t)) = t := mul_div_cancel₀ _ h0.ne'
      simp only [AffineMap.lineMap_apply_module']
      rw [add_sub_assoc, smul_add, smul_smul, hq]
      module

/-- The points of the sides of a triangle of the plane. -/
theorem mem_segment_triangle (a b c w : ℂ) :
    (w ∈ segment ℝ b c → ∃ s t : ℝ, s + t = 1 ∧ w = a + (s • (b - a) + t • (c - a))) ∧
    (w ∈ segment ℝ a c → ∃ t : ℝ, w = a + ((0 : ℝ) • (b - a) + t • (c - a))) ∧
    (w ∈ segment ℝ a b → ∃ s : ℝ, w = a + (s • (b - a) + (0 : ℝ) • (c - a))) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨s, t, -, -, hst, rfl⟩
  · refine ⟨s, t, hst, ?_⟩
    obtain rfl : s = 1 - t := by linarith
    module
  · refine ⟨t, ?_⟩
    obtain rfl : s = 1 - t := by linarith
    module
  · refine ⟨t, ?_⟩
    obtain rfl : s = 1 - t := by linarith
    module

/-- **The triangle and the disk.**  A closed triangle of the plane with vertices `a`, `b`, `c` in
clockwise order is the image of the closed disk under a homeomorphism that is holomorphic inside and
sends `-1`, `i`, `-i` to the vertices. -/
theorem exists_simplexMap {a b c : ℂ} (h : (conj (b - a) * (c - a)).im < 0) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧ Φ '' ball 0 1 = interior (convexHull ℝ {a, b, c}) ∧
      Φ '' closedBall 0 1 = convexHull ℝ {a, b, c} ∧ Φ (-1) = a ∧ Φ I = b ∧ Φ (-I) = c ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Φ z ∈ segment ℝ b c ↔ ‖z‖ = 1 ∧ 0 ≤ z.re) ∧
        (Φ z ∈ segment ℝ a c ↔ ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0) ∧
        (Φ z ∈ segment ℝ a b ↔ ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im) := by
  obtain ⟨F, hFc, hFi, hFd, hFb, hFcl, hup, hlow, h1, hI, hm1⟩ :=
    BorderedFloer.ConformalTriangle.exists_conformal_triangle h
  have hrot : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → -I * z ∈ closedBall (0 : ℂ) 1 := fun hz => by
    simpa using hz
  have hrotb : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → -I * z ∈ ball (0 : ℂ) 1 := fun hz => by
    simpa using hz
  have hinv : ∀ z : ℂ, -I * (I * z) = z := fun z => by rw [← mul_assoc]; simp
  have hi : InjOn (fun z => a + F (-I * z)) (closedBall 0 1) := fun z hz w hw e => by
    have := hFi (hrot hz) (hrot hw) (add_left_cancel e)
    exact mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) this
  have hd : DifferentiableOn ℂ (fun z => a + F (-I * z)) (ball 0 1) :=
    (hFd.comp (by fun_prop) fun z hz => hrotb hz).const_add a
  have himb : (fun z => a + F (-I * z)) '' ball 0 1 =
      {w | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ w = a + (s • (b - a) + t • (c - a))} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, t, hs, ht, hst, e⟩ := hFb.le (mem_image_of_mem F (hrotb hz))
      exact ⟨s, t, hs, ht, hst, congrArg (a + ·) e⟩
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      obtain ⟨z, hz, e⟩ := hFb.ge ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨I * z, by simpa using hz, congrArg (a + ·) ((congrArg F (hinv z)).trans e)⟩
  have himc : (fun z => a + F (-I * z)) '' closedBall 0 1 = convexHull ℝ {a, b, c} := by
    rw [convexHull_triangle]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, t, hs, ht, hst, e⟩ := hFcl.le (mem_image_of_mem F (hrot hz))
      exact ⟨s, t, hs, ht, hst, congrArg (a + ·) e⟩
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      obtain ⟨z, hz, e⟩ := hFcl.ge ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨I * z, by simpa using hz, congrArg (a + ·) ((congrArg F (hinv z)).trans e)⟩
  set Φ : ℂ → ℂ := fun z => a + F (-I * z) with hΦ
  have hΦc : ContinuousOn Φ (closedBall 0 1) :=
    continuousOn_const.add (hFc.comp (by fun_prop) fun z hz => hrot hz)
  have v1 : Φ (-1) = a := by simp [hΦ, hI]
  have v2 : Φ I = b := by simp [hΦ, h1]
  have v3 : Φ (-I) = c := by simp [hΦ, hm1]
  have huniq := fun {s t s' t' : ℝ} (e : a + (s • (b - a) + t • (c - a)) =
    a + (s' • (b - a) + t' • (c - a))) => eq_and_eq_of_smul_add_smul_eq h (add_left_cancel e)
  obtain ⟨S, T, hS, hT, hST⟩ := exists_frame_coordinates h
  have hpt : ∀ w, w = a + (S (w - a) • (b - a) + T (w - a) • (c - a)) := fun w => by
    rw [← hST, add_sub_cancel]
  refine ⟨Φ, hΦc, hi, hd, ?_, himc, v1, v2, v3, fun z hz => ?_⟩
  · rw [himb]
    refine Subset.antisymm (interior_maximal ?_ ?_) fun w hw => ?_
    · rw [convexHull_triangle]
      rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨s, t, hs.le, ht.le, hst.le, rfl⟩
    · have e : {w : ℂ | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧
          w = a + (s • (b - a) + t • (c - a))} =
          {w | 0 < S (w - a)} ∩ ({w | 0 < T (w - a)} ∩ {w | S (w - a) + T (w - a) < 1}) := by
        ext w
        constructor
        · rintro ⟨s, t, hs, ht, hst, rfl⟩
          obtain ⟨e1, e2⟩ := huniq ((hpt _).symm.trans rfl : a + (S _ • (b - a) + T _ • (c - a)) =
            a + (s • (b - a) + t • (c - a)))
          exact ⟨by rwa [mem_ofPred_eq, e1], by rwa [mem_ofPred_eq, e2],
            by rwa [mem_ofPred_eq, e1, e2]⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨_, _, h1, h2, h3, hpt w⟩
      rw [e]
      have hS' : Continuous fun w => S (w - a) := hS.comp (by fun_prop)
      have hT' : Continuous fun w => T (w - a) := hT.comp (by fun_prop)
      exact (isOpen_lt continuous_const hS').inter ((isOpen_lt continuous_const hT').inter
        (isOpen_lt (hS'.add hT') continuous_const))
    · -- a point near `w` on the far side of the centre still lies in the triangle
      let m : ℂ := a + ((1 / 3 : ℝ) • (b - a) + (1 / 3 : ℝ) • (c - a))
      have hlim : Filter.Tendsto (fun r : ℝ => w + r • (w - m)) (nhdsWithin 0 (Ioi 0))
          (nhds w) := by
        have h : Continuous fun r : ℝ => w + r • (w - m) := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨r, hr, hr0⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hw)).and
        self_mem_nhdsWithin).exists
      have hr0 : (0 : ℝ) < r := hr0
      rw [convexHull_triangle] at hr
      obtain ⟨s, t, hs, ht, hst, e⟩ := hr
      have hr1 : (0 : ℝ) < 1 + r := by linarith
      refine ⟨(s + r / 3) / (1 + r), (t + r / 3) / (1 + r), by positivity, by positivity, ?_, ?_⟩
      · rw [← add_div, div_lt_one hr1]
        linarith
      · have hw' : (1 + r) • w = w + r • (w - m) + r • m := by module
        have hx : ∀ x : ℝ, (1 + r) * (x / (1 + r)) = x := fun x => mul_div_cancel₀ x hr1.ne'
        refine smul_right_injective ℂ hr1.ne' ?_
        simp only [hw', e, smul_add, smul_smul, hx, m]
        module
  · have hz1 := mem_closedBall_zero_iff.1 hz
    have hseg : ∀ p q x : ℂ, x ∈ segment ℝ (p - a) (q - a) → a + x ∈ segment ℝ p q :=
      fun p q x hx => by
        have := (mem_segment_translate ℝ a).2 hx
        rwa [add_sub_cancel, add_sub_cancel] at this
    have hre : (-I * z).re = z.im := by simp
    have him : (-I * z).im = -z.re := by simp
    have hn : ‖-I * z‖ = ‖z‖ := by simp
    have r1 : ‖z‖ = 1 → 0 ≤ z.re → Φ z ∈ segment ℝ b c := fun h0 hx =>
      hseg b c _ (hlow _ (hn.trans h0) (by rw [him]; linarith))
    have r2 : ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Φ z ∈ segment ℝ a c := fun h0 hx hy =>
      hseg a c _ (by
        rw [sub_self]
        exact (hup _ (hn.trans h0) (by rw [him]; linarith)).2 (hre.le.trans hy))
    have r3 : ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Φ z ∈ segment ℝ a b := fun h0 hx hy =>
      hseg a b _ (by
        rw [sub_self]
        exact (hup _ (hn.trans h0) (by rw [him]; linarith)).1 (hy.trans hre.ge))
    have m1 : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have m2 : I ∈ closedBall (0 : ℂ) 1 := by simp
    have m3 : -I ∈ closedBall (0 : ℂ) 1 := by simp
    have hin : ‖z‖ ≠ 1 → ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧
        Φ z = a + (s • (b - a) + t • (c - a)) := fun h0 =>
      himb.le (mem_image_of_mem Φ (mem_ball_zero_iff.2 (hz1.lt_of_ne h0)))
    have w1 : ∀ {s t : ℝ}, Φ z = a + (s • (b - a) + t • (c - a)) → s = 0 → t = 0 → z = -1 :=
      fun e hs ht => hi hz m1 (by rw [e, v1, hs, ht]; module)
    have w2 : ∀ {s t : ℝ}, Φ z = a + (s • (b - a) + t • (c - a)) → s = 1 → t = 0 → z = I :=
      fun e hs ht => hi hz m2 (by rw [e, v2, hs, ht]; module)
    have w3 : ∀ {s t : ℝ}, Φ z = a + (s • (b - a) + t • (c - a)) → s = 0 → t = 1 → z = -I :=
      fun e hs ht => hi hz m3 (by rw [e, v3, hs, ht]; module)
    refine ⟨⟨fun hs => ?_, fun hs => r1 hs.1 hs.2⟩, ⟨fun hs => ?_, fun hs => r2 hs.1 hs.2.1 hs.2.2⟩,
      fun hs => ?_, fun hs => r3 hs.1 hs.2.1 hs.2.2⟩
    · obtain ⟨s, t, hst, e⟩ := (mem_segment_triangle a b c _).1 hs
      have h0 : ‖z‖ = 1 := by
        by_contra h0
        obtain ⟨s', t', -, -, h', e'⟩ := hin h0
        obtain ⟨rfl, rfl⟩ := huniq (e.symm.trans e')
        exact h'.ne hst
      refine ⟨h0, not_lt.1 fun hx => ?_⟩
      rcases le_total z.im 0 with hy | hy
      · obtain ⟨t', e'⟩ := (mem_segment_triangle a b c _).2.1 (r2 h0 hx.le hy)
        obtain ⟨h1, -⟩ := huniq (e.symm.trans e')
        simp [w3 e h1 (by linarith)] at hx
      · obtain ⟨s', e'⟩ := (mem_segment_triangle a b c _).2.2 (r3 h0 hx.le hy)
        obtain ⟨-, h1⟩ := huniq (e.symm.trans e')
        simp [w2 e (by linarith) h1] at hx
    · obtain ⟨t, e⟩ := (mem_segment_triangle a b c _).2.1 hs
      have h0 : ‖z‖ = 1 := by
        by_contra h0
        obtain ⟨s', t', h', -, -, e'⟩ := hin h0
        exact h'.ne (huniq (e.symm.trans e')).1
      refine ⟨h0, not_lt.1 fun hx => ?_, not_lt.1 fun hy => ?_⟩
      · obtain ⟨s', t', hst, e'⟩ := (mem_segment_triangle a b c _).1 (r1 h0 hx.le)
        obtain ⟨h1, h2⟩ := huniq (e.symm.trans e')
        simp [w3 e rfl (by linarith)] at hx
      · rcases le_total z.re 0 with hx | hx
        · obtain ⟨s', e'⟩ := (mem_segment_triangle a b c _).2.2 (r3 h0 hx hy.le)
          simp [w1 e rfl (huniq (e.symm.trans e')).2] at hy
        · obtain ⟨s', t', hst, e'⟩ := (mem_segment_triangle a b c _).1 (r1 h0 hx)
          obtain ⟨h1, h2⟩ := huniq (e.symm.trans e')
          simp [w3 e rfl (by linarith), zero_le_one.not_gt] at hy
    · obtain ⟨s, e⟩ := (mem_segment_triangle a b c _).2.2 hs
      have h0 : ‖z‖ = 1 := by
        by_contra h0
        obtain ⟨s', t', -, h', -, e'⟩ := hin h0
        exact h'.ne (huniq (e.symm.trans e')).2
      refine ⟨h0, not_lt.1 fun hx => ?_, not_lt.1 fun hy => ?_⟩
      · obtain ⟨s', t', hst, e'⟩ := (mem_segment_triangle a b c _).1 (r1 h0 hx.le)
        obtain ⟨h1, h2⟩ := huniq (e.symm.trans e')
        simp [w2 e (by linarith) rfl] at hx
      · rcases le_total z.re 0 with hx | hx
        · obtain ⟨t', e'⟩ := (mem_segment_triangle a b c _).2.1 (r2 h0 hx hy.le)
          simp [w1 e (huniq (e.symm.trans e')).1 rfl] at hy
        · obtain ⟨s', t', hst, e'⟩ := (mem_segment_triangle a b c _).1 (r1 h0 hx)
          obtain ⟨h1, h2⟩ := huniq (e.symm.trans e')
          simp [w2 e (by linarith) rfl, zero_le_one.not_gt] at hy

/-- Homotopy classes of maps with a property are carried over by a homeomorphism of the sources. -/
theorem exists_homotopyClasses_equiv {K L X : Type*} [TopologicalSpace K] [TopologicalSpace L]
    [TopologicalSpace X] (φ : K ≃ₜ L) {Q : C(K, X) → Prop} {P : C(L, X) → Prop}
    (h : ∀ u : C(L, X), Q (u.comp φ) ↔ P u) :
    ∃ e : (Quot fun f f' : {f : C(K, X) // Q f} => f.1.HomotopicWith f'.1 Q) ≃
        Quot fun u u' : {u : C(L, X) // P u} => u.1.HomotopicWith u'.1 P,
      ∀ (u : C(L, X)) (hu : P u) (hu' : Q (u.comp φ)),
        e (Quot.mk _ ⟨u.comp φ, hu'⟩) = Quot.mk _ ⟨u, hu⟩ := by
  have hφ : ∀ f : C(K, X), (f.comp (φ.symm : C(L, K))).comp (φ : C(K, L)) = f := fun f =>
    ContinuousMap.ext fun z => congrArg f (φ.symm_apply_apply z)
  have hφ' : ∀ u : C(L, X), (u.comp (φ : C(K, L))).comp (φ.symm : C(L, K)) = u := fun u =>
    ContinuousMap.ext fun z => congrArg u (φ.apply_symm_apply z)
  have h' : ∀ f : C(K, X), Q f ↔ P (f.comp (φ.symm : C(L, K))) := fun f => by rw [← h, hφ]
  let E : {f : C(K, X) // Q f} ≃ {u : C(L, X) // P u} :=
    { toFun := fun f => ⟨f.1.comp (φ.symm : C(L, K)), (h' _).1 f.2⟩
      invFun := fun u => ⟨u.1.comp (φ : C(K, L)), (h _).2 u.2⟩
      left_inv := fun f => Subtype.ext (hφ f.1)
      right_inv := fun u => Subtype.ext (hφ' u.1) }
  refine ⟨Quot.congr E fun f f' => ⟨fun ⟨F⟩ => ⟨?_⟩, fun ⟨F⟩ => ?_⟩, fun u hu hu' => ?_⟩
  · exact
      { toHomotopy := F.toHomotopy.comp (ContinuousMap.Homotopy.refl (φ.symm : C(L, K)))
        prop' := fun t => (h' _).1 (F.prop t) }
  · have G : ContinuousMap.HomotopicWith ((E f).1.comp (φ : C(K, L)))
        ((E f').1.comp (φ : C(K, L))) Q :=
      ⟨{ toHomotopy := F.toHomotopy.comp (ContinuousMap.Homotopy.refl (φ : C(K, L)))
         prop' := fun t => (h _).2 (F.prop t) }⟩
    rwa [show (E f).1.comp (φ : C(K, L)) = f.1 from hφ f.1,
      show (E f').1.comp (φ : C(K, L)) = f'.1 from hφ f'.1] at G
  · exact congrArg (Quot.mk _) (Subtype.ext (hφ' u))

/-- Whitney triangles and their classes are those of the source: maps of a triangle of the plane
with vertices `a`, `b`, `c` in clockwise order that send the vertices to the three points and the
opposite sides into the three subsets, up to homotopy through such maps. -/
theorem exists_triangleClass_equiv_simplex {a b c : ℂ} (h : (conj (b - a) * (c - a)).im < 0) :
    ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ convexHull ℝ {a, b, c},
      ∀ {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}
        {P : C(convexHull ℝ {a, b, c}, X) → Prop},
        (∀ u, P u ↔ ∀ z : convexHull ℝ {a, b, c},
          (z.1 = c → u z = x) ∧ (z.1 = a → u z = y) ∧ (z.1 = b → u z = v) ∧
            (z.1 ∈ segment ℝ b c → u z ∈ Tα) ∧ (z.1 ∈ segment ℝ a c → u z ∈ Tβ) ∧
            (z.1 ∈ segment ℝ a b → u z ∈ Tγ)) →
        (∀ u : C(convexHull ℝ {a, b, c}, X),
          IsWhitneyTriangle Tα Tβ Tγ x y v (u.comp φ) ↔ P u) ∧
        ∃ e : TriangleClass Tα Tβ Tγ x y v ≃
            Quot fun u u' : {u : C(convexHull ℝ {a, b, c}, X) // P u} => u.1.HomotopicWith u'.1 P,
          ∀ (u : C(convexHull ℝ {a, b, c}, X)) (hu : P u)
            (hu' : IsWhitneyTriangle Tα Tβ Tγ x y v (u.comp φ)),
            e (Quot.mk _ ⟨u.comp φ, hu'⟩) = Quot.mk _ ⟨u, hu⟩ := by
  obtain ⟨Φ, hc, hi, -, -, hcl, ha, hb, hc', hside⟩ := exists_simplexMap h
  have hbij : BijOn Φ (closedBall 0 1) (convexHull ℝ {a, b, c}) :=
    ⟨fun z hz => hcl.le (mem_image_of_mem _ hz), hi, hcl.ge⟩
  have hcont : Continuous (hbij.equiv Φ) := hc.domRestrict.subtype_mk _
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let φ : closedBall (0 : ℂ) 1 ≃ₜ convexHull ℝ {a, b, c} := hcont.homeoOfEquivCompactToT2
  have hφ : ∀ z, (φ z : ℂ) = Φ z := fun z => rfl
  refine ⟨φ, ?_⟩
  intro X _ Tα Tβ Tγ x y v P hP
  have key : ∀ u : C(convexHull ℝ {a, b, c}, X),
      IsWhitneyTriangle Tα Tβ Tγ x y v (u.comp φ) ↔ P u := fun u => by
    have hv : ∀ {p : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1) (z : closedBall (0 : ℂ) 1),
        (φ z : ℂ) = Φ p ↔ (z : ℂ) = p := fun hp z => hi.eq_iff z.2 hp
    have v1 := fun z => (hv (p := -I) (by simp) z).symm.trans (by rw [hc'])
    have v2 := fun z => (hv (p := -1) (by simp) z).symm.trans (by rw [ha])
    have v3 := fun z => (hv (p := I) (by simp) z).symm.trans (by rw [hb])
    rw [hP, φ.surjective.forall]
    refine ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ z => ?_, fun H => ⟨fun z hz => ?_, fun z hz => ?_,
      fun z hz => ?_, fun z hz hx => ?_, fun z hz hx hy => ?_, fun z hz hx hy => ?_⟩⟩
    · obtain ⟨s1, s2, s3⟩ := hside z z.2
      exact ⟨fun e => h1 z ((v1 z).2 e), fun e => h2 z ((v2 z).2 e), fun e => h3 z ((v3 z).2 e),
        fun e => h4 z (s1.1 e).1 (s1.1 e).2, fun e => h5 z (s2.1 e).1 (s2.1 e).2.1 (s2.1 e).2.2,
        fun e => h6 z (s3.1 e).1 (s3.1 e).2.1 (s3.1 e).2.2⟩
    · exact (H z).1 ((v1 z).1 hz)
    · exact (H z).2.1 ((v2 z).1 hz)
    · exact (H z).2.2.1 ((v3 z).1 hz)
    · exact (H z).2.2.2.1 ((hside z z.2).1.2 ⟨hz, hx⟩)
    · exact (H z).2.2.2.2.1 ((hside z z.2).2.1.2 ⟨hz, hx, hy⟩)
    · exact (H z).2.2.2.2.2 ((hside z z.2).2.2.2 ⟨hz, hx, hy⟩)
  exact ⟨key, exists_homotopyClasses_equiv φ key⟩

/-- The Cauchy-Riemann equation in one direction and in every direction. -/
theorem forall_apply_I_mul_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (D : ℂ →ₗ[ℝ] E)
    (J : E →ₗ[ℝ] E) (hJ : ∀ w, J (J w) = -w) {q : ℂ} (hq : q ≠ 0) :
    (∀ w, D (I * w) = J (D w)) ↔ D (q * I) = J (D (q * 1)) := by
  refine ⟨fun h => by rw [mul_comm, h, mul_one], fun h w => ?_⟩
  rw [mul_one] at h
  obtain ⟨s, t, rfl⟩ : ∃ s t : ℝ, w = s • q + t • (q * I) := ⟨(w / q).re, (w / q).im, by
    have := re_add_im (w / q)
    rw [eq_div_iff hq] at this
    simp only [real_smul]
    linear_combination -this⟩
  have e : I * (s • q + t • (q * I)) = s • (q * I) - t • q := by
    simp only [real_smul]
    linear_combination (t : ℂ) * q * I_mul_I
  rw [e, map_sub, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, h,
    hJ, smul_neg, sub_eq_add_neg]

/-- **Holomorphic triangles over the two-simplex.**  A closed triangle with vertices `a`, `b`, `c`
in clockwise order is the image of the disk under a map `Φ` that is conformal inside and respects
the vertices.  For a family `J` of almost complex structures over the triangle, the members `u ∘ Φ`
of the moduli space of a class are the Whitney triangles `u` of that class that are smooth and
`J`-holomorphic in every direction at every interior point. -/
theorem exists_forall_mem_triangleModuli_iff {a b c : ℂ} (h : (conj (b - a) * (c - a)).im < 0) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ContinuousOn Φ (closedBall 0 1) ∧
      BijOn Φ (closedBall 0 1) (convexHull ℝ {a, b, c}) ∧ Φ (-1) = a ∧ Φ I = b ∧ Φ (-I) = c ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
        (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
        {Tα Tβ Tγ : Set X} {x y v : X} {u : ℂ → X} {f : C(closedBall (0 : ℂ) 1, X)},
        (∀ z, f z = u (Φ z)) →
        (IsWhitneyTriangle Tα Tβ Tγ x y v f ↔ u c = x ∧ u a = y ∧ u b = v ∧
          MapsTo u (segment ℝ b c) Tα ∧ MapsTo u (segment ℝ a c) Tβ ∧
          MapsTo u (segment ℝ a b) Tγ) ∧
        ∀ J : ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p,
          (∀ z p w, J z p (J z p w) = -w) → ∀ ψ : TriangleClass Tα Tβ Tγ x y v,
          (f ∈ triangleModuli I (fun z => J (Φ z)) ψ ↔
            (∃ hf : IsWhitneyTriangle Tα Tβ Tγ x y v f, Quot.mk _ ⟨f, hf⟩ = ψ) ∧
              ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u (interior (convexHull ℝ {a, b, c})) ∧
              ∀ z ∈ interior (convexHull ℝ {a, b, c}), ∀ w : ℂ,
                mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I * w) =
                  J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z w)) := by
  obtain ⟨Φ, hc, hi, hd, hb, hcl, ha, hb', hc', hside⟩ := exists_simplexMap h
  refine ⟨Φ, hd, hc, ⟨fun z hz => hcl.le (mem_image_of_mem _ hz), hi, hcl.ge⟩, ha, hb', hc', ?_⟩
  intro E _ _ H _ K X _ _ Tα Tβ Tγ x y v u f hf
  have hm : ∀ z : ℂ, z ∈ segment ℝ b c ∨ z ∈ segment ℝ a c ∨ z ∈ segment ℝ a b →
      z ∈ Φ '' closedBall 0 1 := fun z hz => by
    rw [hcl]
    have hsub : ∀ p ∈ ({a, b, c} : Set ℂ), ∀ q ∈ ({a, b, c} : Set ℂ), segment ℝ p q ⊆
        convexHull ℝ {a, b, c} := fun p hp q hq =>
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
    rcases hz with hz | hz | hz <;> exact hsub _ (by simp) _ (by simp) hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · rw [← hc', ← hf ⟨-I, by simp⟩]
      exact h1 _ rfl
    · rw [← ha, ← hf ⟨-1, by simp⟩]
      exact h2 _ rfl
    · rw [← hb', ← hf ⟨I, by simp⟩]
      exact h3 _ rfl
    · obtain ⟨z, hz, rfl⟩ := hm w (Or.inl hw)
      have := (hside z hz).1.1 hw
      exact hf ⟨z, hz⟩ ▸ h4 _ this.1 this.2
    · obtain ⟨z, hz, rfl⟩ := hm w (Or.inr (Or.inl hw))
      have := (hside z hz).2.1.1 hw
      exact hf ⟨z, hz⟩ ▸ h5 _ this.1 this.2.1 this.2.2
    · obtain ⟨z, hz, rfl⟩ := hm w (Or.inr (Or.inr hw))
      have := (hside z hz).2.2.1 hw
      exact hf ⟨z, hz⟩ ▸ h6 _ this.1 this.2.1 this.2.2
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hx => ?_, fun z hz hx hy => ?_,
      fun z hz hx hy => ?_⟩ <;> rw [hf]
    · rw [hz, hc', h1]
    · rw [hz, ha, h2]
    · rw [hz, hb', h3]
    · exact h4 ((hside z z.2).1.2 ⟨hz, hx⟩)
    · exact h5 ((hside z z.2).2.1.2 ⟨hz, hx, hy⟩)
    · exact h6 ((hside z z.2).2.2.2 ⟨hz, hx, hy⟩)
  intro J hJ ψ
  have hib := hi.mono ball_subset_closedBall
  have hΩ : IsOpen (interior (convexHull ℝ {a, b, c})) := isOpen_interior
  set Ω := interior (convexHull ℝ {a, b, c})
  set Ψ := Function.invFunOn Φ (ball 0 1)
  have hΨd : DifferentiableOn ℂ Ψ Ω :=
    hb ▸ Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball hd hib
  have hΨ : ∀ w ∈ Ω, Ψ w ∈ ball (0 : ℂ) 1 ∧ Φ (Ψ w) = w := fun w hw =>
    ⟨Function.invFunOn_mem (hb.ge hw), Function.invFunOn_eq (hb.ge hw)⟩
  have hΦ : MapsTo Φ (ball 0 1) Ω := fun z hz => hb.le (mem_image_of_mem _ hz)
  have hsm : ∀ {g : ℂ → ℂ} {U : Set ℂ}, IsOpen U → DifferentiableOn ℂ g U →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g U := fun hU hg =>
    contMDiffOn_iff_contDiffOn.2 ((hg.contDiffOn hU).restrict_scalars ℝ)
  have hext : EqOn (diskExtension f) (u ∘ Φ) (ball 0 1) := fun z hz => by
    rw [diskExtension, dif_pos (ball_subset_closedBall hz), hf]
    rfl
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) K ∞ (diskExtension f) (ball 0 1) ↔ ContMDiffOn 𝓘(ℝ, ℂ) K ∞ u Ω := by
    refine ⟨fun hu => ?_, fun hu => (hu.comp (hsm isOpen_ball hd) hΦ).congr hext⟩
    refine (hu.comp (hsm hΩ hΨd) fun w hw => (hΨ w hw).1).congr fun w hw => ?_
    rw [Function.comp_apply, hext (hΨ w hw).1, Function.comp_apply, (hΨ w hw).2]
  have hcr : ContMDiffOn 𝓘(ℝ, ℂ) K ∞ u Ω → ∀ z ∈ ball (0 : ℂ) 1,
      (mfderiv 𝓘(ℝ, ℂ) K (diskExtension f) z Complex.I =
        J (Φ z) (diskExtension f z) (mfderiv 𝓘(ℝ, ℂ) K (diskExtension f) z (1 : ℂ)) ↔
      ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) K u (Φ z) (Complex.I * w) =
        J (Φ z) (u (Φ z)) (mfderiv 𝓘(ℝ, ℂ) K u (Φ z) w)) := by
    intro hu z hz
    have hU : MDifferentiableAt 𝓘(ℝ, ℂ) K u (Φ z) :=
      (hu.contMDiffAt (hΩ.mem_nhds (hΦ hz))).mdifferentiableAt (by simp)
    have hP : DifferentiableAt ℂ Φ z := hd.differentiableAt (isOpen_ball.mem_nhds hz)
    have hq : deriv Φ z ≠ 0 :=
      StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hd hib hz
    have hD : ∀ ξ : ℂ, (mfderiv 𝓘(ℝ, ℂ) K (diskExtension f) z ξ : E) =
        mfderiv 𝓘(ℝ, ℂ) K u (Φ z) (deriv Φ z * ξ : ℂ) := fun ξ => by
      rw [(hext.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).mfderiv_eq,
        mfderiv_comp (I' := 𝓘(ℝ, ℂ)) z hU (hP.restrictScalars ℝ).mdifferentiableAt]
      have : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z ξ = deriv Φ z * ξ := by
        rw [mfderiv_eq_fderiv, hP.fderiv_restrictScalars ℝ]
        show fderiv ℂ Φ z ξ = deriv Φ z * ξ
        rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
      exact congrArg (mfderiv 𝓘(ℝ, ℂ) K u (Φ z)) this
    have hJz : ∀ w : E, (J (Φ z) (diskExtension f z) w : E) = J (Φ z) (u (Φ z)) w := fun w => by
      rw [hext hz]
      rfl
    refine Iff.trans ?_ (forall_apply_I_mul_iff
      (mfderiv 𝓘(ℝ, ℂ) K u (Φ z) : ℂ →L[ℝ] E).toLinearMap
      (J (Φ z) (u (Φ z)) : E →L[ℝ] E).toLinearMap (hJ _ _) hq).symm
    exact ⟨fun e => (hD _).symm.trans (e.trans ((hJz _).trans (congrArg _ (hD _)))),
      fun e => (hD _).trans (e.trans ((congrArg _ (hD _).symm).trans (hJz _).symm))⟩
  constructor
  · rintro ⟨hW, hψ, h1, h2⟩
    refine ⟨⟨hW, hψ⟩, hs.1 h1, fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hΨ w hw
    rw [← hw2]
    exact (hcr (hs.1 h1) _ hw1).1 (h2 _ hw1)
  · rintro ⟨⟨hW, hψ⟩, h1, h2⟩
    exact ⟨hW, hψ, hs.2 h1, fun z hz => (hcr h1 z hz).2 (h2 _ (hΦ hz))⟩

end FloerAnalysis
