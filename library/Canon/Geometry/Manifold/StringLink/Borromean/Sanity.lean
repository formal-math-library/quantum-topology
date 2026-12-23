import Canon.Geometry.Manifold.StringLink.Borromean
import Canon.Lemmas.ComplementaryLemmas.StringLink.LongBorromean
import Canon.Lemmas.ComplementaryLemmas.StringLink.OrientationPreserving
import Canon.Lemmas.Surface.PlaneIsotopy

open Metric Set ContDiff

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

noncomputable section

namespace BorromeanRings

variable (a b c : ℕ)

private lemma norm_two_smul_sq_div_four {n : ℕ} (u : 𝔼 n) : ‖(2 : ℝ) • u‖ ^ 2 / 4 = ‖u‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma norm_half_smul_sq {n : ℕ} (u : 𝔼 n) : ‖(2⁻¹ : ℝ) • u‖ ^ 2 = ‖u‖ ^ 2 / 4 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; ring

private lemma two_smul_half_smul {n : ℕ} (u : 𝔼 n) : (2 : ℝ) • (2⁻¹ : ℝ) • u = u := by
  rw [smul_smul]; norm_num

/-- The three source ellipsoids `x = 0, |y|²/4 + |z|² = 1`; `y = 0, |z|²/4 + |x|² = 1`;
`z = 0, |x|²/4 + |y|² = 1`. -/
def Ellipsoid : Fin 3 → Set (Ambient a b c) :=
  ![{P | P.1 = 0 ∧ ‖P.2.1‖ ^ 2 / 4 + ‖P.2.2‖ ^ 2 = 1},
    {P | P.2.1 = 0 ∧ ‖P.2.2‖ ^ 2 / 4 + ‖P.1‖ ^ 2 = 1},
    {P | P.2.2 = 0 ∧ ‖P.1‖ ^ 2 / 4 + ‖P.2.1‖ ^ 2 = 1}]

/-- Characterisation (the source's equations): the image of `B(p,q,r)_d` is exactly the union of
the three ellipsoids `x = 0, |y|²/4 + |z|² = 1`, `y = 0, |z|²/4 + |x|² = 1`,
`z = 0, |x|²/4 + |y|² = 1`;
for `a = b = c = 1` these are the three classical Borromean ellipses in `ℝ³`.
Catalogue: ht-def-borromean-rings. -/
theorem range_link :
    range (link a b c) = Ellipsoid a b c 0 ∪ Ellipsoid a b c 1 ∪ Ellipsoid a b c 2 := by
  ext ⟨x, y, z⟩
  simp only [Ellipsoid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mem_union, mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨(⟨⟨u, v⟩, h⟩ | ⟨⟨u, v⟩, h⟩ | ⟨⟨u, v⟩, h⟩), hw⟩ <;>
      simp only [link, Prod.mk.injEq] at hw <;> obtain ⟨rfl, rfl, rfl⟩ := hw <;>
      simp only [sphere, mem_ofPred_eq] at h
    · exact Or.inl (Or.inl ⟨rfl, by rw [norm_two_smul_sq_div_four]; exact h⟩)
    · exact Or.inl (Or.inr ⟨rfl, by rw [norm_two_smul_sq_div_four]; linarith⟩)
    · exact Or.inr ⟨rfl, by rw [norm_two_smul_sq_div_four]; exact h⟩
  · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩)
    · refine ⟨.inl ⟨((2⁻¹ : ℝ) • y, z), ?_⟩, ?_⟩
      · show ‖(2⁻¹ : ℝ) • y‖ ^ 2 + ‖z‖ ^ 2 = 1
        rw [norm_half_smul_sq]; exact h
      · simp only [link, two_smul_half_smul]
    · refine ⟨.inr (.inl ⟨((2⁻¹ : ℝ) • z, x), ?_⟩), ?_⟩
      · show ‖(2⁻¹ : ℝ) • z‖ ^ 2 + ‖x‖ ^ 2 = 1
        rw [norm_half_smul_sq]; exact h
      · simp only [link, two_smul_half_smul]
    · refine ⟨.inr (.inr ⟨((2⁻¹ : ℝ) • x, y), ?_⟩), ?_⟩
      · show ‖(2⁻¹ : ℝ) • x‖ ^ 2 + ‖y‖ ^ 2 = 1
        rw [norm_half_smul_sq]; exact h
      · simp only [link, two_smul_half_smul]

/-- The three components of `B(p,q,r)_d` are pairwise disjoint, so `B(p,q,r)_d` is a link
(with the coefficients `1/4` misplaced, two ellipsoids would meet on a coordinate axis).
Catalogue: ht-def-borromean-rings. -/
theorem pairwise_disjoint_component :
    Pairwise fun i j => Disjoint (component a b c i) (component a b c j) := by
  have k0 : component a b c 0 ⊆ Ellipsoid a b c 0 := by
    intro P hP
    obtain ⟨⟨⟨u, v⟩, h⟩, rfl⟩ := hP
    exact show (0 : 𝔼 a) = 0 ∧ ‖(2 : ℝ) • u‖ ^ 2 / 4 + ‖v‖ ^ 2 = 1 from
      ⟨rfl, by rw [norm_two_smul_sq_div_four]; exact h⟩
  have k1 : component a b c 1 ⊆ Ellipsoid a b c 1 := by
    intro P hP
    obtain ⟨⟨⟨u, v⟩, h⟩, rfl⟩ := hP
    exact show (0 : 𝔼 b) = 0 ∧ ‖(2 : ℝ) • u‖ ^ 2 / 4 + ‖v‖ ^ 2 = 1 from
      ⟨rfl, by rw [norm_two_smul_sq_div_four]; exact h⟩
  have k2 : component a b c 2 ⊆ Ellipsoid a b c 2 := by
    intro P hP
    obtain ⟨⟨⟨u, v⟩, h⟩, rfl⟩ := hP
    exact show (0 : 𝔼 c) = 0 ∧ ‖(2 : ℝ) • u‖ ^ 2 / 4 + ‖v‖ ^ 2 = 1 from
      ⟨rfl, by rw [norm_two_smul_sq_div_four]; exact h⟩
  intro i j hij
  refine Set.disjoint_left.2 fun P hi hj => ?_
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (first | have hi' := k0 hi | have hi' := k1 hi | have hi' := k2 hi
       first | have hj' := k0 hj | have hj' := k1 hj | have hj' := k2 hj
       obtain ⟨e1, e2⟩ := hi'
       obtain ⟨f1, f2⟩ := hj'
       simp only [e1, f1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
         zero_div, zero_add, add_zero] at e2 f2
       linarith)

/-- Transversality: the standard framing of the first ring meets its tangent space only in `0`.
A tangent vector at `(0, 2u, v)` is `(0, 2α, β)` with `⟪u, α⟫ + ⟪v, β⟫ = 0`.
Catalogue: ht-def-standard-normal-framing-of-the-borromean-rings. -/
theorem standardFraming_fst_transverse (w : sphere b c) (s : 𝔼 a) (t : ℝ) (α : 𝔼 b) (β : 𝔼 c)
    (hαβ : inner ℝ w.1.1 α + inner ℝ w.1.2 β = 0)
    (h : (standardFraming a b c).1 w (s, t) = (0, (2 : ℝ) • α, β)) : s = 0 ∧ t = 0 := by
  simp only [standardFraming, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, Prod.mk.injEq] at h
  obtain ⟨hs, hu, hv⟩ := h
  refine ⟨hs, ?_⟩
  have hα : α = (2⁻¹ * t) • w.1.1 := by
    rw [mul_smul, hu, smul_smul]; norm_num
  have hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 = 1 := w.2
  rw [hα, ← hv, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hαβ
  have hpos : 0 < 2⁻¹ * ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.1.2‖]
  have h0 : t * (2⁻¹ * ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2) = 0 := by linear_combination hαβ
  exact (mul_eq_zero.1 h0).resolve_right hpos.ne'

/-- The last framing vector `n₁` of the first ring points outward: its pairing with the
position vector `(0, 2u, v)` is `2‖u‖² + ‖v‖² > 0`.
Catalogue: ht-def-standard-normal-framing-of-the-borromean-rings. -/
theorem standardFraming_fst_outward (w : sphere b c) :
    0 < inner ℝ ((standardFraming a b c).1 w (0, 1)).2.1 (link a b c (.inl w)).2.1 +
      inner ℝ ((standardFraming a b c).1 w (0, 1)).2.2 (link a b c (.inl w)).2.2 := by
  have hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 = 1 := w.2
  simp only [standardFraming, link, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, one_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖w.1.1‖]

/-- The last framing vectors `n₂`, `n₃` of the second and third rings point outward: their
pairings with the position vectors `(v, 0, 2u)` and `(2u, v, 0)` are `‖v‖² + 2‖u‖² > 0`.
Catalogue: ht-def-standard-normal-framing-of-the-borromean-rings. -/
theorem standardFraming_snd_thd_outward (w : sphere c a) (w' : sphere a b) :
    0 < inner ℝ ((standardFraming a b c).2.1 w (0, 1)).1 (link a b c (.inr (.inl w))).1 +
      inner ℝ ((standardFraming a b c).2.1 w (0, 1)).2.2 (link a b c (.inr (.inl w))).2.2 ∧
    0 < inner ℝ ((standardFraming a b c).2.2 w' (0, 1)).1 (link a b c (.inr (.inr w'))).1 +
      inner ℝ ((standardFraming a b c).2.2 w' (0, 1)).2.1 (link a b c (.inr (.inr w'))).2.1 := by
  have hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 = 1 := w.2
  have hw' : ‖w'.1.1‖ ^ 2 + ‖w'.1.2‖ ^ 2 = 1 := w'.2
  simp only [standardFraming, link, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, one_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  constructor <;> nlinarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w'.1.1‖]

/-- Degenerate case `a = 0` (`p = d - 1`): the framing of the first ring is the outward normal
alone, injective with image the line through `n₁(w) = w`.
Catalogue: ht-def-standard-normal-framing-of-the-borromean-rings. -/
theorem standardFraming_fst_zero (w : sphere b c) :
    Function.Injective ((standardFraming 0 b c).1 w) ∧ range ((standardFraming 0 b c).1 w) =
      range fun t : ℝ => ((0 : 𝔼 0), t • w.1.1, t • w.1.2) := by
  have hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 = 1 := w.2
  constructor
  · rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [standardFraming, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, Prod.mk.injEq] at h
    obtain ⟨-, h1, h2⟩ := h
    refine Prod.ext (Subsingleton.elim _ _) ?_
    by_contra hne
    have hne' : t - t' ≠ 0 := sub_ne_zero.2 hne
    have e1 : (t - t') • w.1.1 = 0 := by rw [sub_smul, h1, sub_self]
    have e2 : (t - t') • w.1.2 = 0 := by rw [sub_smul, h2, sub_self]
    rw [smul_eq_zero] at e1 e2
    rw [e1.resolve_left hne', e2.resolve_left hne'] at hw
    simp at hw
  · ext P
    simp only [mem_range, standardFraming, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, Prod.exists]
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨t, by rw [Subsingleton.elim s 0]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩

/-- Degenerate case `b + c = 0`: the first sphere `S^{-1}` is empty, so the first ring is empty,
while `dims` truncates `b + c - 1` to `0`.
Catalogue: ht-def-borromean-rings. -/
theorem component_zero_zero_zero : component a 0 0 0 = ∅ ∧ dims a 0 0 0 = 0 := by
  refine ⟨?_, rfl⟩
  ext P
  simp only [component, Matrix.cons_val_zero, mem_range, mem_empty_iff_false, iff_false,
    not_exists]
  intro w _
  have h : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 = 1 := w.2
  simp [Subsingleton.elim w.1.1 0, Subsingleton.elim w.1.2 0] at h

/-- The dimensions are those of the spheres: `dims a b c 0 + 1 = b + c` (the unit sphere of
`ℝ^b × ℝ^c`) whenever `1 ≤ b + c`, and cyclically.
Catalogue: ht-def-borromean-rings. -/
theorem dims_add_one : (1 ≤ b + c → dims a b c 0 + 1 = b + c) ∧
    (1 ≤ c + a → dims a b c 1 + 1 = c + a) ∧ (1 ≤ a + b → dims a b c 2 + 1 = a + b) := by
  simp only [dims, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  omega

section ConnectedSum

open ComplementaryLemmas.BorromeanRings
open scoped Manifold Topology

variable {a b c} {s : ∀ i, Set (𝔼 (dims a b c i))} {F F' : ∀ i, s i → 𝔼 (a + b + c)}

/-- Degenerate case `a = b = c = 0`: the spheres are empty, and there is no connected sum.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.isEmpty_zero {s : ∀ i, Set (𝔼 (dims 0 0 0 i))} (F : ∀ i, s i → 𝔼 (0 + 0 + 0)) :
    IsEmpty (BandSum 0 0 0 F) :=
  ⟨fun B => lt_irrefl 0 B.pos.1⟩

/-- A connected sum is embedded, also in the tubes: no component meets itself or another one.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.eq_of_apply_eq (B : BandSum a b c F) {i j : Fin 3} (x : s i) (y : s j)
    (h : F i x = F j y) : i = j ∧ HEq x y := by
  rw [B.eq_chart, B.eq_chart] at h
  have h1 := B.chart.injective h
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, heq_of_eq (Subtype.ext (standardSum_injective B.pos i h1))⟩
  · exact absurd h1 (standardSum_ne B.pos i j hij _ _)

/-- The tube joins the plane to the ring: every component is in one piece.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.isPreconnected_range (B : BandSum a b c F) (i : Fin 3)
    (hs : IsPreconnected (s i)) : IsPreconnected (range (F i)) := by
  have := Subtype.preconnectedSpace hs
  have h : F i = fun x : s i => B.chart (standardSum a b c i x) := funext (B.eq_chart i)
  rw [h]
  exact _root_.isPreconnected_range (B.chart.continuous.comp
    ((contDiff_standardSum B.pos i).continuous.comp continuous_subtype_val))

private theorem injective_of_eventuallyEq {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E → E'} (hf : Function.Injective f)
    (A : E →ᵃ[ℝ] E') {P : E} (h : f =ᶠ[𝓝 P] A) : Function.Injective A := by
  intro x y hxy
  have h0 : A.linear (y - x) = 0 := by
    rw [← vsub_eq_sub, AffineMap.linearMap_vsub, hxy, vsub_self]
  have hc : Filter.Tendsto (fun t : ℝ => t • (y - x) + P) (𝓝[≠] 0) (𝓝 P) := by
    have : Continuous fun t : ℝ => t • (y - x) + P := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
  have h1 : A (t • (y - x) + P) = A P := by
    rw [← vadd_eq_add, AffineMap.map_vadd, map_smul, h0, smul_zero, zero_vadd]
  have h2 := hf (ht.trans (h1.trans h.self_of_nhds.symm))
  have h3 : t • (y - x) = 0 := by simpa using h2
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left ht0)).symm

/-- What is left of the rings lies on one affine copy of `B(p,q,r)_d`.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.exists_ring (B : BandSum a b c F) : ∃ A : Ambient a b c →ᵃ[ℝ] 𝔼 (a + b + c),
    Function.Injective A ∧ ∀ i (x : s i), ‖x.1‖ ≤ 2 / 3 → F i x ∈ A '' component a b c i := by
  obtain ⟨A, hA⟩ := B.ring
  have h0 := hA 0 0 (standardSum_mem_component B.pos 0 0 (by rw [norm_zero]; norm_num))
  refine ⟨A, injective_of_eventuallyEq B.chart.injective A h0, fun i x hx => ?_⟩
  have h1 := standardSum_mem_component B.pos i x.1 hx
  exact ⟨_, h1, (hA i x h1).self_of_nhds.symm.trans (B.eq_chart i x).symm⟩

/-- What is left of the `i`-th plane is the image of an affine map.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.exists_plane (B : BandSum a b c F) (i : Fin 3) :
    ∃ L : 𝔼 (dims a b c i) →ᵃ[ℝ] 𝔼 (a + b + c), ∀ x : s i, 3 / 4 ≤ ‖x.1‖ → F i x = L x := by
  obtain ⟨A, hA⟩ := B.plane i
  obtain ⟨T, hT⟩ := exists_affine_standardSum B.pos i
  refine ⟨A.comp T, fun x hx => ?_⟩
  rw [B.eq_chart, (hA x hx).self_of_nhds, hT _ hx]
  rfl

private theorem fderiv_affine {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (A : E →ᵃ[ℝ] E') (P v : E) :
    fderiv ℝ A P v = A.linear v := by
  have h : (A : E → E') = fun x => LinearMap.toContinuousLinearMap A.linear x + A 0 := by
    funext x
    simpa using A.map_vadd 0 x
  rw [h, fderiv_add_const, ContinuousLinearMap.fderiv]
  rfl

/-- On what is left of the rings the natural framing is the standard framing of the Borromean
rings, carried over by the affine map that places them.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.IsNaturallyFramed.exists_ring {B : BandSum a b c F}
    {ν : ∀ i, s i → 𝔼 (a + b + c - dims a b c i) →L[ℝ] 𝔼 (a + b + c)}
    (h : B.IsNaturallyFramed ν) : ∃ A : Ambient a b c →ᵃ[ℝ] 𝔼 (a + b + c),
    (∀ x : s 0, ‖x.1‖ ≤ 2 / 3 → ∃ w, F 0 x = A (link a b c (.inl w)) ∧
      ∀ u, ν 0 x u = A.linear ((standardFraming a b c).1 w (normalCoords a _ u))) ∧
    (∀ x : s 1, ‖x.1‖ ≤ 2 / 3 → ∃ w, F 1 x = A (link a b c (.inr (.inl w))) ∧
      ∀ u, ν 1 x u = A.linear ((standardFraming a b c).2.1 w (normalCoords b _ u))) ∧
    ∀ x : s 2, ‖x.1‖ ≤ 2 / 3 → ∃ w, F 2 x = A (link a b c (.inr (.inr w))) ∧
      ∀ u, ν 2 x u = A.linear ((standardFraming a b c).2.2 w (normalCoords c _ u)) := by
  obtain ⟨A, hA⟩ := B.ring
  have key : ∀ i (x : s i), ‖x.1‖ ≤ 2 / 3 → F i x = A (standardSum a b c i x) ∧
      ∀ u, ν i x u = A.linear (standardFrame a b c i x u) := by
    intro i x hx
    have h1 := hA i x (standardSum_mem_component B.pos i x hx)
    exact ⟨(B.eq_chart i x).trans h1.self_of_nhds, fun u => by
      rw [h, h1.fderiv_eq, fderiv_affine]⟩
  obtain ⟨h0, h1, h2⟩ := standardSum_ring B.pos
  refine ⟨A, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, hu⟩ := h0 x hx
    exact ⟨w, by rw [(key 0 x hx).1, hw], fun u => by rw [(key 0 x hx).2, hu]⟩
  · obtain ⟨w, hw, hu⟩ := h1 x hx
    exact ⟨w, by rw [(key 1 x hx).1, hw], fun u => by rw [(key 1 x hx).2, hu]⟩
  · obtain ⟨w, hw, hu⟩ := h2 x hx
    exact ⟨w, by rw [(key 2 x hx).1, hw], fun u => by rw [(key 2 x hx).2, hu]⟩

/-- On what is left of a plane the natural framing is constant.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.IsNaturallyFramed.eq_of_plane {B : BandSum a b c F}
    {ν : ∀ i, s i → 𝔼 (a + b + c - dims a b c i) →L[ℝ] 𝔼 (a + b + c)}
    (h : B.IsNaturallyFramed ν) (i : Fin 3) (x y : s i) (hx : 3 / 4 ≤ ‖x.1‖)
    (hy : 3 / 4 ≤ ‖y.1‖) : ν i x = ν i y := by
  obtain ⟨A, hA⟩ := B.plane i
  have key : ∀ z : s i, 3 / 4 ≤ ‖z.1‖ → ∀ u, ν i z u = A.linear (standardFrame a b c i z u) :=
    fun z hz u => by rw [h i z u, (hA z hz).fderiv_eq, fderiv_affine]
  refine ContinuousLinearMap.ext fun u => ?_
  rw [key x hx, key y hy]
  exact congrArg A.linear (congrFun (standardFrame_plane i x.1 y.1 hx hy) u)

private theorem change_chart (B : BandSum a b c F) (B' : BandSum a b c F') (P : Ambient a b c) :
    B.chart.symm.trans B'.chart (B.chart P) = B'.chart P :=
  congrArg B'.chart (B.chart.symm_apply_apply P)

private theorem fderiv_change (B : BandSum a b c F) (B' : BandSum a b c F') (P v : Ambient a b c) :
    fderiv ℝ (B.chart.symm.trans B'.chart) (B.chart P) (fderiv ℝ B.chart P v) =
      fderiv ℝ B'.chart P v := by
  have h1 := (((B.chart.symm.trans B'.chart).contDiff.differentiable (by simp))
    (B.chart P)).hasFDerivAt.comp P ((B.chart.contDiff.differentiable (by simp)) P).hasFDerivAt
  have h2 : (B.chart.symm.trans B'.chart) ∘ B.chart = B'.chart := funext (change_chart B B')
  rw [h2] at h1
  rw [h1.fderiv]
  rfl

/-- The diffeomorphism that carries one connected sum to another preserves the orientation, so
mirror images are excluded.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.det_pos (B : BandSum a b c F) (B' : BandSum a b c F') (Q : 𝔼 (a + b + c)) :
    0 < LinearMap.det
      (fderiv ℝ (B.chart.symm.trans B'.chart) Q : 𝔼 (a + b + c) →ₗ[ℝ] 𝔼 (a + b + c)) := by
  obtain ⟨P, rfl⟩ := B.chart.surjective Q
  have h1 := B'.orientation P
  simp only [← fderiv_change B B'] at h1
  have h2 := (EuclideanSpace.basisFun (Fin (a + b + c)) ℝ).toBasis.det_comp
    (fderiv ℝ (B.chart.symm.trans B'.chart) (B.chart P) : 𝔼 (a + b + c) →ₗ[ℝ] 𝔼 (a + b + c))
    fun k => fderiv ℝ B.chart P (stdBasis a b c k)
  exact (pos_iff_pos_of_mul_pos (h1.trans_eq h2)).2 (B.orientation P)

/-- The diffeomorphism from the standard picture determines the parametrisation, so the direction
of the components is fixed.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.eq_of_chart_eq (B : BandSum a b c F) (B' : BandSum a b c F')
    (h : B.chart = B'.chart) : F = F' := by
  funext i x
  rw [B.eq_chart, B'.eq_chart, h]

/-- A connected sum has one natural framing, also in the tubes.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem BandSum.IsNaturallyFramed.unique {B : BandSum a b c F}
    {ν ν' : ∀ i, s i → 𝔼 (a + b + c - dims a b c i) →L[ℝ] 𝔼 (a + b + c)}
    (h : B.IsNaturallyFramed ν) (h' : B.IsNaturallyFramed ν') : ν = ν' := by
  funext i x
  ext1 u
  rw [h, h']

private theorem frame_change {B : BandSum a b c F} {B' : BandSum a b c F'}
    {ν ν' : ∀ i, s i → 𝔼 (a + b + c - dims a b c i) →L[ℝ] 𝔼 (a + b + c)}
    (h : B.IsNaturallyFramed ν) (h' : B'.IsNaturallyFramed ν') (i : Fin 3) (x : s i) :
    F' i x = B.chart.symm.trans B'.chart (F i x) ∧
      ∀ u, ν' i x u = fderiv ℝ (B.chart.symm.trans B'.chart) (F i x) (ν i x u) := by
  refine ⟨?_, fun u => ?_⟩
  · rw [B.eq_chart, B'.eq_chart, change_chart B B']
  · rw [h, h', B.eq_chart, fderiv_change B B']

/-- The long Borromean rings are one definite link up to isotopy: a smooth isotopy of `ℝᵈ` carries
any one of them to any other, with the parametrisations and the framings.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem LongLink.exists_isotopy (L L' : LongLink a b c) :
    ∃ G : ℝ → 𝔼 (a + b + c) ≃ₜ 𝔼 (a + b + c),
      (∀ t, ContDiff ℝ ∞ (G t) ∧ ContDiff ℝ ∞ (G t).symm) ∧
      ContDiff ℝ ∞ (fun p : ℝ × 𝔼 (a + b + c) => G p.1 p.2) ∧ G 0 = Homeomorph.refl _ ∧
      ∀ i x, (L'.toLink.comp i).toFun x = G 1 ((L.toLink.comp i).toFun x) ∧
        ∀ u, (L'.toLink.comp i).frame x u =
          fderiv ℝ (G 1) ((L.toLink.comp i).toFun x) ((L.toLink.comp i).frame x u) := by
  set Ψ := L.bandSum.chart.symm.trans L'.bandSum.chart
  obtain ⟨G, hG, hGs, hG0, hG1⟩ := Surface.Plane.exists_smooth_isotopy_refl Ψ.toHomeomorph
    Ψ.contDiff Ψ.symm.contDiff (L.bandSum.det_pos L'.bandSum)
  have h1 : ContDiff ℝ ∞ fun p : ℝ × 𝔼 (a + b + c) => ((1 : ℝ) - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨fun t => G (1 - t), fun t => ⟨(hG _).1, (hG _).2.1⟩, hGs.comp h1, ?_, ?_⟩
  · simpa using hG1
  · simp only [sub_self, hG0]
    exact frame_change L.naturallyFramed L'.naturallyFramed

/-- The long Borromean embeddings of disks are one definite link: any two of them differ by an
orientation preserving diffeomorphism of `Dᵈ`, which also carries the maps and the framings to each
other.
Catalogue: ht-def-long-borromean-embeddings-of-disks-d-p-d-q-d-r-d-d. -/
theorem DiskLink.exists_diffeomorph (L L' : DiskLink a b c) :
    ∃ Ψ : 𝔼 (a + b + c) ≃ₘ[ℝ] 𝔼 (a + b + c),
      (∀ Q, 0 < LinearMap.det (fderiv ℝ Ψ Q : 𝔼 (a + b + c) →ₗ[ℝ] 𝔼 (a + b + c))) ∧
      Ψ '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ i x, (L'.toLink.comp i).toFun x = Ψ ((L.toLink.comp i).toFun x) ∧
        ∀ u, (L'.toLink.comp i).frame x u =
          fderiv ℝ Ψ ((L.toLink.comp i).toFun x) ((L.toLink.comp i).frame x u) := by
  refine ⟨L.bandSum.chart.symm.trans L'.bandSum.chart, L.bandSum.det_pos L'.bandSum, ?_,
    frame_change L.naturallyFramed L'.naturallyFramed⟩
  conv_lhs => rw [← L.image_ball, ← image_comp]
  rw [← L'.image_ball]
  exact congrArg (· '' _) (funext (change_chart L.bandSum L'.bandSum))

/-- The long Borromean embeddings of disks are one definite link up to isotopy: any two of them are
joined by a path of framed links of disks.
Catalogue: ht-def-long-borromean-embeddings-of-disks-d-p-d-q-d-r-d-d. -/
theorem DiskLink.joined (L L' : DiskLink a b c) : Joined L.toLink L'.toLink := by
  obtain ⟨Ψ, hdet, hball, h⟩ := L.exists_diffeomorph L'
  have hd : ∀ i, dims a b c i < a + b + c := fun i => by
    have h0 := L.bandSum.pos
    have h1 := add_eq_dims h0
    fin_cases i <;> simp at h1 ⊢ <;> omega
  exact ComplementaryLemmas.StringLink.joined_of_diffeomorph hd Ψ hdet hball (fun i x => (h i x).1)
    fun i x => ContinuousLinearMap.ext (h i x).2

private theorem exists_height (h : 0 < a ∧ 0 < b ∧ 0 < c) (i : Fin 3) :
    ∃ l : Ambient a b c →ₗ[ℝ] ℝ, ∀ x, l (standardSum a b c i x) = height (‖(3 : ℝ) • x‖ ^ 2) :=
  match i with
  | 0 => ⟨⟨⟨fun P => P.2.1 ⟨0, h.2.1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun _ => sumPoint_fst_zero h.2.1 _⟩
  | 1 => ⟨⟨⟨fun P => P.2.2 ⟨0, h.2.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun _ => sumPoint_fst_zero h.2.2 _⟩
  | 2 => ⟨⟨⟨fun P => P.1 ⟨0, h.1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun _ => sumPoint_fst_zero h.1 _⟩

/-- Non-instance: no component of the long Borromean rings is a standard inclusion, so the long
unlink is excluded.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem LongLink.not_affine (L : LongLink a b c) (i : Fin 3) :
    ¬ ∃ A : 𝔼 (dims a b c i) →ᵃ[ℝ] 𝔼 (a + b + c), ∀ x, (L.toLink.comp i).toFun x = A x.1 := by
  rintro ⟨A, hA⟩
  have h := L.bandSum.pos
  obtain ⟨R, hR⟩ := L.bandSum.ring
  obtain ⟨l, hl⟩ := exists_height h i
  have hp : 0 < dims a b c i := by
    have := add_eq_dims h
    fin_cases i <;> simp at this ⊢ <;> omega
  set v : 𝔼 (dims a b c i) := EuclideanSpace.single ⟨0, hp⟩ (2 / 3)
  have hv : ‖v‖ = 2 / 3 := by simp [v]
  have key : ∀ x, ‖x‖ ≤ 2 / 3 → R (standardSum a b c i x) = A x := fun x hx =>
    (hR i x (standardSum_mem_component h i x hx)).self_of_nhds.symm.trans
      ((L.bandSum.eq_chart i ⟨x, trivial⟩).symm.trans (hA ⟨x, trivial⟩))
  have hinj := injective_of_eventuallyEq L.bandSum.chart.injective R
    (hR i v (standardSum_mem_component h i v hv.le))
  have h1 : midpoint ℝ (standardSum a b c i v) (standardSum a b c i (-v)) =
      standardSum a b c i 0 := by
    refine hinj ?_
    rw [AffineMap.map_midpoint, key v hv.le, key (-v) (by rw [norm_neg, hv]), key 0 (by simp; norm_num),
      ← AffineMap.map_midpoint]
    simp
  have h2 := congrArg l h1
  have h3 : ‖(3 : ℝ) • v‖ ^ 2 = 4 := by
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos three_pos]; norm_num
  rw [midpoint_eq_smul_add, map_smul, map_add, hl, hl, hl, smul_neg, norm_neg, h3, smul_zero,
    norm_zero] at h2
  norm_num [height, cut_eq_zero (le_refl (4 : ℝ)), cut_eq_zero (show (0 : ℝ) ≤ 4 by norm_num)] at h2

/-- The long Borromean rings exist exactly when `a`, `b` and `c` are positive.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem LongLink.nonempty_iff : Nonempty (LongLink a b c) ↔ 0 < a ∧ 0 < b ∧ 0 < c :=
  ⟨fun ⟨L⟩ => L.bandSum.pos, fun h => ⟨longLink h⟩⟩

/-- The long Borromean embeddings of disks exist exactly when `a`, `b` and `c` are positive.
Catalogue: ht-def-long-borromean-embeddings-of-disks-d-p-d-q-d-r-d-d. -/
theorem DiskLink.nonempty_iff : Nonempty (DiskLink a b c) ↔ 0 < a ∧ 0 < b ∧ 0 < c :=
  ⟨fun ⟨L⟩ => L.bandSum.pos, fun h => ⟨diskLink h⟩⟩

end ConnectedSum

end BorromeanRings

/-- Dimension: there is no framed embedding of a nonempty `s ⊆ ℝᵖ` in `ℝᵈ` when `d < p`
(the derivative plus the frame must be an isomorphism `ℝᵖ × ℝ^{d-p} ≅ ℝᵈ`).
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
theorem FramedEmbedding.isEmpty_of_lt {p d : ℕ} {s : Set (𝔼 p)} (hs : s.Nonempty) (h : d < p) :
    IsEmpty (FramedEmbedding s d) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨x, hx⟩ := hs
  have hinj := (F.bijective ⟨x, hx⟩).1
  let T : 𝔼 p × 𝔼 (d - p) →ₗ[ℝ] 𝔼 d :=
    ((fderivWithin ℝ (Function.extend Subtype.val F.toFun 0) s x).coprod (F.frame ⟨x, hx⟩) :
      𝔼 p × 𝔼 (d - p) →L[ℝ] 𝔼 d)
  have := LinearMap.finrank_le_finrank_of_injective (f := T) hinj
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at this
  omega

section Neat

/-- The derivative of the restriction of a differentiable map to the disk. -/
private theorem fderivWithin_disk {p d : ℕ} {g : 𝔼 p → 𝔼 d} {g' : 𝔼 p →L[ℝ] 𝔼 d}
    (x : closedBall (0 : 𝔼 p) 1) (hg : HasFDerivAt g g' x) : fderivWithin ℝ
      (Function.extend Subtype.val (fun x : closedBall (0 : 𝔼 p) 1 => g x) 0) (closedBall 0 1) x =
        g' := by
  have heq : EqOn (Function.extend Subtype.val (fun x : closedBall (0 : 𝔼 p) 1 => g x) 0) g
      (closedBall 0 1) := fun y hy =>
    Subtype.val_injective.extend_apply (fun x : closedBall (0 : 𝔼 p) 1 => g x) 0 ⟨y, hy⟩
  rw [fderivWithin_congr' heq x.2]
  exact hg.hasFDerivWithinAt.fderivWithin
    (ComplementaryLemmas.BorromeanRings.uniqueDiffOn_disk p x x.2)

/-- The inclusion `D² ⊂ ℝ²` is neat (it is the identity of `D²`).
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
theorem isNeat_subtype_val : IsNeat fun x : closedBall (0 : 𝔼 2) 1 => (x : 𝔼 2) := by
  refine fun x => ⟨mem_closedBall_zero_iff.1 x.2, Iff.rfl, fun hx => ⟨x, ?_⟩⟩
  have h := fderivWithin_disk (g := fun y => y) x (hasFDerivAt_id _)
  rw [h]
  simp [hx]

/-- Non-instance: `x ↦ x/2` maps `D²` into the interior of `D²`, so it is not neat.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
theorem not_isNeat_half : ¬ IsNeat fun x : closedBall (0 : 𝔼 2) 1 => (2⁻¹ : ℝ) • (x : 𝔼 2) := by
  intro h
  have hx : (EuclideanSpace.single 0 1 : 𝔼 2) ∈ closedBall (0 : 𝔼 2) 1 := by
    simp
  have h1 := (h ⟨_, hx⟩).2.1.2 (by simp)
  norm_num [norm_smul] at h1

/-- Non-instance: the arc `t ↦ ((33t - 17t³)/20, 3t²/5)` lies in `D²` and meets the circle in its
ends alone, as `|f(t)|² = 1 - (1 - t²)²(1 - 289t²/400)`, but it is tangent to the circle there. So
it is not neat.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
theorem not_isNeat_tangent_arc : ¬ IsNeat fun x : closedBall (0 : 𝔼 1) 1 =>
    ((33 * x.1 0 - 17 * x.1 0 ^ 3) / 20) • (EuclideanSpace.single 0 1 : 𝔼 2) +
      (3 * x.1 0 ^ 2 / 5) • EuclideanSpace.single 1 1 := by
  intro h
  have hx : (EuclideanSpace.single 0 1 : 𝔼 1) ∈ closedBall (0 : 𝔼 1) 1 := by simp
  obtain ⟨v, hv⟩ := (h ⟨_, hx⟩).2.2 (by simp)
  have h1 : HasFDerivAt (fun y : 𝔼 1 => ((33 * y 0 - 17 * y 0 ^ 3) / 20) •
      (EuclideanSpace.single 0 1 : 𝔼 2) + (3 * y 0 ^ 2 / 5) • EuclideanSpace.single 1 1)
      ((EuclideanSpace.proj 0 : 𝔼 1 →L[ℝ] ℝ).smulRight
        ((-(9 / 10) : ℝ) • (EuclideanSpace.single 0 1 : 𝔼 2) +
          (6 / 5 : ℝ) • EuclideanSpace.single 1 1)) (EuclideanSpace.single 0 1) := by
    have hp := (EuclideanSpace.proj 0 : 𝔼 1 →L[ℝ] ℝ).hasFDerivAt (x := EuclideanSpace.single 0 1)
    have ha : HasDerivAt (fun t : ℝ => (33 * t - 17 * t ^ 3) / 20) (-(9 / 10)) 1 :=
      ((((hasDerivAt_id' (1 : ℝ)).const_mul 33).sub
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 17)).div_const 20).congr_deriv (by norm_num)
    have hb : HasDerivAt (fun t : ℝ => 3 * t ^ 2 / 5) (6 / 5) 1 :=
      (((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).div_const 5).congr_deriv (by norm_num)
    have h0 : (EuclideanSpace.proj 0 : 𝔼 1 →L[ℝ] ℝ) (EuclideanSpace.single 0 1) = 1 := by simp
    rw [← h0] at ha hb
    refine (((ha.comp_hasFDerivAt _ hp).smul_const (EuclideanSpace.single 0 1 : 𝔼 2)).add
      ((hb.comp_hasFDerivAt _ hp).smul_const (EuclideanSpace.single 1 1 : 𝔼 2))).congr_fderiv ?_
    ext v k
    simp
    ring_nf
  refine hv ((congrArg (Inner.inner ℝ _)
    (DFunLike.congr_fun (fderivWithin_disk ⟨_, hx⟩ h1) v)).trans ?_)
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

end Neat

namespace FramedDiskLink

/-- Non-instance: the arc of `not_isNeat_tangent_arc` is no component of a framed link of disks.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
theorem toFun_ne_tangent_arc (L : FramedDiskLink (fun _ : Fin 1 => 1) 2) :
    (L.comp 0).toFun ≠ fun x : closedBall (0 : 𝔼 1) 1 =>
      ((33 * x.1 0 - 17 * x.1 0 ^ 3) / 20) • (EuclideanSpace.single 0 1 : 𝔼 2) +
        (3 * x.1 0 ^ 2 / 5) • EuclideanSpace.single 1 1 :=
  fun h => not_isNeat_tangent_arc (h ▸ L.isNeat 0)

variable {ι : Type*} {p : ι → ℕ} {d : ℕ}

/-- The topology of `Emb^f` is at least the C^∞ one: every jet `L ↦ D^k(Lᵢ)(x)` is continuous.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
theorem continuous_iteratedFDerivWithin (i : ι) (k : ℕ) (x : closedBall (0 : 𝔼 (p i)) 1) :
    Continuous fun L : FramedDiskLink p d => iteratedFDerivWithin ℝ k
      (Function.extend Subtype.val (L.comp i).toFun 0) (closedBall (0 : 𝔼 (p i)) 1) x := by
  have h1 : Continuous fun L : FramedDiskLink p d => L.comp i :=
    (continuous_apply i).comp continuous_induced_dom
  have h2 : Continuous fun F : FramedEmbedding (closedBall (0 : 𝔼 (p i)) 1) d =>
      smoothJetsOn (closedBall (0 : 𝔼 (p i)) 1) (Function.extend Subtype.val F.toFun 0) k :=
    (continuous_apply k).comp (continuous_fst.comp (continuous_induced_dom
      (f := fun F : FramedEmbedding (closedBall (0 : 𝔼 (p i)) 1) d =>
        (smoothJetsOn _ (Function.extend Subtype.val F.toFun 0),
          smoothJetsOn _ (Function.extend Subtype.val F.frame 0)))))
  exact ((UniformFun.uniformContinuous_eval _ x).continuous.comp h2).comp h1

/-- `Emb^f₀` is the set of links joined to `L₀` by a path (a proper isotopy), not merely those in
its connected component.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
theorem mem_standardComponent_iff {L₀ L : FramedDiskLink p d} :
    L ∈ standardComponent L₀ ↔ Joined L₀ L :=
  Iff.rfl

/-- A link whose `i`-th component is standard near the boundary agrees with `L₀` on `∂D^{pᵢ}`.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
theorem StandardNear.toFun_eq_of_norm_eq_one {L₀ L : FramedDiskLink p d} {S : Set ι}
    (h : StandardNear L₀ S L) {i : ι} (hi : i ∈ S) (x : closedBall (0 : 𝔼 (p i)) 1)
    (hx : ‖x.1‖ = 1) : (L.comp i).toFun x = (L₀.comp i).toFun x := by
  obtain ⟨ε, hε, h⟩ := h i hi
  exact (h x (by linarith)).1

/-- The graph of a loop of framed embeddings is injective (it is an embedding
`D^{pᵢ} × I → Dᵈ × I`).
Catalogue: ht-def-graphing-construction. -/
theorem loopGraph_injective {L₀ : FramedDiskLink p d} (γ : Path L₀ L₀) (i : ι) :
    Function.Injective (loopGraph γ i) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  simp only [loopGraph, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  exact Prod.ext (((γ t).comp i).injective h1) rfl

/-- At time `0` the graph of a loop based at `L₀` is `L₀`.
Catalogue: ht-def-graphing-construction. -/
theorem loopGraph_zero {L₀ : FramedDiskLink p d} (γ : Path L₀ L₀) (i : ι)
    (x : closedBall (0 : 𝔼 (p i)) 1) :
    ((loopGraph γ i (x, 0)).1 : 𝔼 d) = (L₀.comp i).toFun x := by
  simp [loopGraph]

/-- The constant loop at any `L₀` is a smooth loop (degenerate case of `IsSmoothLoop`): the
isotopy `(x, t) ↦ L₀(x)` is C^∞ in `(x, t)` and equals `L₀` at every time.
Catalogue: ht-def-graphing-construction. -/
theorem isSmoothLoop_refl (L₀ : FramedDiskLink p d) : IsSmoothLoop (Path.refl L₀) := by
  refine ⟨fun i => ⟨?_, ?_⟩, 1, one_pos, fun _ _ => rfl⟩
  · simp only [Path.refl_extend, ContinuousMap.const_apply]
    exact (L₀.comp i).contDiffOn_toFun.comp contDiffOn_fst fun z hz => hz.1
  · simp only [Path.refl_extend, ContinuousMap.const_apply]
    exact (L₀.comp i).contDiffOn_frame.comp contDiffOn_fst fun z hz => hz.1

/-- The graph is level preserving: a link `L` that is the graph of a loop under `φ`, `ψ` sends
the slice `φᵢ⁻¹(D^{pᵢ} × {t})` into the slice `ψ⁻¹(Dᵈ × {t})`.
Catalogue: ht-def-graphing-construction. -/
theorem IsGraph.exists_snd_eq {L₀ : FramedDiskLink p d}
    {φ : ∀ i, closedBall (0 : 𝔼 (p i + 1)) 1 ≃ₜ closedBall (0 : 𝔼 (p i)) 1 × unitInterval}
    {ψ : closedBall (0 : 𝔼 (d + 1)) 1 ≃ₜ closedBall (0 : 𝔼 d) 1 × unitInterval}
    {γ : Path L₀ L₀} {L : FramedDiskLink (fun i => p i + 1) (d + 1)} (h : IsGraph φ ψ γ L)
    (i : ι) (y : closedBall (0 : 𝔼 (p i + 1)) 1) :
    ∃ z : closedBall (0 : 𝔼 (d + 1)) 1, (L.comp i).toFun y = z ∧ (ψ z).2 = (φ i y).2 :=
  ⟨_, (h i y).1, by rw [Homeomorph.apply_symm_apply]; rfl⟩

end FramedDiskLink

/-- The affine end of a framed long link is injective: each component agrees, outside a compact
set, with an injective affine map (two points with the same image would give two far-out
points of the component with the same image).
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
theorem FramedLongLink.exists_injective_affine_eq {ι : Type*} {p : ι → ℕ} {d : ℕ}
    (L : FramedLongLink p d) (i : ι) : ∃ A : 𝔼 (p i) →ᵃ[ℝ] 𝔼 d, Function.Injective A ∧
      ∃ R : ℝ, ∀ x : (univ : Set (𝔼 (p i))), R < ‖x.1‖ → (L.comp i).toFun x = A x := by
  obtain ⟨A, _, R, h⟩ := L.eventually_affine i
  refine ⟨A, fun x y hxy => ?_, R, fun x hx => (h x hx).1⟩
  by_contra hne
  have hv : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hnv : 0 < ‖y - x‖ := norm_pos_iff.2 hv
  have hlin : A.linear (y - x) = 0 := by
    rw [← vsub_eq_sub, AffineMap.linearMap_vsub, hxy, vsub_self]
  have hshift : ∀ z, A (y - x + z) = A z := fun z => by
    rw [← vadd_eq_add, AffineMap.map_vadd, hlin, zero_vadd]
  set t : ℝ := (|R| + 1) / ‖y - x‖
  have ht0 : 0 ≤ t := by positivity
  have htv : t * ‖y - x‖ = |R| + 1 := div_mul_cancel₀ _ hnv.ne'
  have h1 : R < ‖t • (y - x)‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht0, htv]; linarith [le_abs_self R]
  have h2 : R < ‖y - x + t • (y - x)‖ := by
    rw [show y - x + t • (y - x) = (1 + t) • (y - x) by rw [add_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (by linarith), add_mul, one_mul, htv]
    linarith [le_abs_self R]
  have e1 := (h ⟨t • (y - x), trivial⟩ h1).1
  have e2 := (h ⟨y - x + t • (y - x), trivial⟩ h2).1
  have he := congrArg Subtype.val
    ((L.comp i).injective (e1.trans ((hshift (t • (y - x))).symm.trans e2.symm)))
  exact hv (by simpa using he)

namespace BorromeanWitness

/-- The affine framed embedding `x ↦ L x + v` of `s ⊆ ℝᵖ` in `ℝᵈ`, with constant frame `N`,
when `L ⊕ N : ℝᵖ × ℝ^{d-p} → ℝᵈ` is bijective. -/
def affineFramed {p d : ℕ} (s : Set (𝔼 p)) (hs : UniqueDiffOn ℝ s) (L : 𝔼 p →L[ℝ] 𝔼 d)
    (N : 𝔼 (d - p) →L[ℝ] 𝔼 d) (v : 𝔼 d) (hLN : Function.Bijective (L.coprod N)) :
    FramedEmbedding s d where
  toFun x := L x + v
  frame _ := N
  contDiffOn_toFun := by
    refine (ContDiff.add (L.contDiff (n := ∞)) (contDiff_const (c := v))).contDiffOn.congr
      fun y hy => ?_
    exact Subtype.val_injective.extend_apply (fun x : s => L x + v) 0 ⟨y, hy⟩
  contDiffOn_frame := by
    refine contDiffOn_const (c := N).congr fun y hy => ?_
    exact Subtype.val_injective.extend_apply (fun _ : s => N) 0 ⟨y, hy⟩
  injective x y h := by
    have h' : L.coprod N (x.1, 0) = L.coprod N (y.1, 0) := by simpa using h
    exact Subtype.ext (congrArg Prod.fst (hLN.1 h'))
  bijective x := by
    have heq : EqOn (Function.extend Subtype.val (fun x : s => L x + v) 0) (fun y => L y + v) s :=
      fun y hy => Subtype.val_injective.extend_apply (fun x : s => L x + v) 0 ⟨y, hy⟩
    rw [fderivWithin_congr' heq x.2,
      (L.hasFDerivAt.add_const v).hasFDerivWithinAt.fderivWithin (hs x x.2)]
    exact hLN

theorem affineFramed_toFun {p d : ℕ} (s : Set (𝔼 p)) (hs : UniqueDiffOn ℝ s)
    (L : 𝔼 p →L[ℝ] 𝔼 d) (N : 𝔼 (d - p) →L[ℝ] 𝔼 d) (v : 𝔼 d)
    (hLN : Function.Bijective (L.coprod N)) (x : s) :
    (affineFramed s hs L N v hLN).toFun x = L x + v := rfl

/-- A linear identification `ℝ¹ × ℝ² ≅ ℝ³`. -/
def splitR3 : (𝔼 1 × 𝔼 (3 - 1)) ≃L[ℝ] 𝔼 3 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

/-- The tangent part `x ↦ splitR3 (x, 0)`. -/
def splitL : 𝔼 1 →L[ℝ] 𝔼 3 :=
  (splitR3 : (𝔼 1 × 𝔼 (3 - 1)) →L[ℝ] 𝔼 3).comp (ContinuousLinearMap.inl ℝ _ _)

/-- The normal part `t ↦ splitR3 (0, t)`. -/
def splitN : 𝔼 (3 - 1) →L[ℝ] 𝔼 3 :=
  (splitR3 : (𝔼 1 × 𝔼 (3 - 1)) →L[ℝ] 𝔼 3).comp (ContinuousLinearMap.inr ℝ _ _)

theorem bijective_coprod_splitR3 : Function.Bijective (splitL.coprod splitN) := by
  convert splitR3.bijective using 1
  ext ⟨x, y⟩
  simp [splitL, splitN]

/-- The linear long knot `ℝ ⊂ ℝ³` (a line through the origin) with its constant normal
framing. -/
def longLine (v : 𝔼 3) : FramedEmbedding (univ : Set (𝔼 1)) 3 :=
  affineFramed univ uniqueDiffOn_univ splitL splitN v bijective_coprod_splitR3

/-- The trivial long knot: the line `ℝ ⊂ ℝ³` through the origin, normally framed.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
def trivialLongKnot : FramedEmbedding (univ : Set (𝔼 1)) 3 := longLine 0

/-- The offsets of the three parallel lines: `splitR3 (0, k e₀)`, `k = 0, 1, 2`. -/
def lineOffset (i : Fin 3) : 𝔼 3 := splitR3 (0, ((i : ℕ) : ℝ) • EuclideanSpace.single 0 1)

/-- The long unlink `ℝ ⊔ ℝ ⊔ ℝ → ℝ³`: three parallel lines, framed by the constant normal
frame; it is affine everywhere.
Catalogue: ht-con-long-framed-borromean-rings-by-connected-sum-with-standard-i. -/
def longUnlink : FramedLongLink (fun _ : Fin 3 => 1) 3 where
  comp i := longLine (lineOffset i)
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    simp only [longLine, affineFramed_toFun, lineOffset, splitL, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe, Function.comp_apply, ContinuousLinearMap.inl_apply,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add] at hy
    have h := congrArg Prod.snd (splitR3.injective hy)
    have h0 := congrArg (fun w : 𝔼 (3 - 1) => w 0) h
    simp at h0
    exact hij (Fin.ext (by exact_mod_cast h0.symm))
  eventually_affine i := by
    refine ⟨⟨fun x => splitL x + lineOffset i, splitL.toLinearMap, ?_⟩, splitN, 0,
      fun x _ => ⟨rfl, rfl⟩⟩
    intro x y
    simp only [vadd_eq_add, splitL, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply]
    rw [← add_assoc, ← map_add, Prod.mk_add_mk, add_zero]

theorem uniqueDiffOn_closedBall_one (n : ℕ) : UniqueDiffOn ℝ (closedBall (0 : 𝔼 n) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

/-- The derivative `x ↦ (4x/5, 0)` of a chord of `D²`. -/
def chordDir : 𝔼 1 →L[ℝ] 𝔼 2 :=
  (EuclideanSpace.proj 0 : 𝔼 1 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 (4 / 5 : ℝ) : 𝔼 2)

/-- The normal frame `t ↦ (0, t)` of a horizontal chord of `D²`. -/
def chordNormal : 𝔼 (2 - 1) →L[ℝ] 𝔼 2 :=
  (EuclideanSpace.proj 0 : 𝔼 1 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ) : 𝔼 2)

theorem bijective_chord : Function.Bijective (chordDir.coprod chordNormal) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h0 := congrArg (fun w : 𝔼 2 => w 0) h
    have h1 := congrArg (fun w : 𝔼 2 => w 1) h
    simp [chordDir, chordNormal] at h0 h1
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i
    · simpa using h0
    · simpa using h1
  · intro y
    refine ⟨(EuclideanSpace.single 0 (5 / 4 * y 0), EuclideanSpace.single 0 (y 1)), ?_⟩
    ext i
    fin_cases i <;> simp [chordDir, chordNormal]
    ring

/-- The heights `±3/5` of the two chords. -/
def chordHeight : Fin 2 → ℝ := ![3 / 5, -(3 / 5)]

/-- The chord `x ↦ (4x/5, h)` of `D²` at height `h = ±3/5`, normally framed by `∂/∂y`. -/
def chord (i : Fin 2) : FramedEmbedding (closedBall (0 : 𝔼 1) 1) 2 :=
  affineFramed _ (uniqueDiffOn_closedBall_one 1) chordDir chordNormal
    (EuclideanSpace.single 1 (chordHeight i)) bijective_chord

theorem norm_sq_chord (i : Fin 2) (x : closedBall (0 : 𝔼 1) 1) :
    ‖(chord i).toFun x‖ ^ 2 = 16 / 25 * ‖x.1‖ ^ 2 + 9 / 25 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [chord, affineFramed_toFun, chordDir, chordHeight, Fin.sum_univ_two] <;> ring

theorem isNeat_chord (i : Fin 2) : IsNeat (chord i).toFun := by
  intro x
  have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  have h := norm_sq_chord i x
  have h0 := norm_nonneg ((chord i).toFun x)
  have h0' := norm_nonneg x.1
  refine ⟨?_, ⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 => ⟨x, ?_⟩⟩
  · nlinarith
  · nlinarith
  · rw [h1] at h; nlinarith
  · have h2 := fderivWithin_disk
      (g := fun y => chordDir y + EuclideanSpace.single 1 (chordHeight i)) x
      (chordDir.hasFDerivAt.add_const _)
    change inner ℝ (chordDir x + EuclideanSpace.single 1 (chordHeight i)) (fderivWithin ℝ
      (Function.extend Subtype.val (fun x : closedBall (0 : 𝔼 1) 1 =>
        chordDir x + EuclideanSpace.single 1 (chordHeight i)) 0) (closedBall 0 1) x x) ≠ 0
    rw [h2]
    have h3 : x.1 0 ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq x.1
      rw [h1] at this
      simpa using this.symm
    simp [chordDir, PiLp.inner_apply]
    intro h4
    rw [h4] at h3
    norm_num at h3

/-- The trivial string link of two disks `D¹ ⊔ D¹ → D²`: the parallel neat chords
`x ↦ (4x/5, ±3/5)`, normally framed by `∂/∂y`.
Catalogue: ht-def-space-of-framed-long-borromean-embeddings-embf-d-p-d-q-d-r-d. -/
def twoChords : FramedDiskLink (fun _ : Fin 2 => 1) 2 where
  comp := chord
  isNeat := isNeat_chord
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h1 := congrArg (fun w : 𝔼 2 => w 1) hy
    fin_cases i <;> fin_cases j <;>
      simp [chord, affineFramed_toFun, chordDir, chordHeight] at h1 hij
      <;> norm_num at h1

/-- The empty link of no disks in `Dᵈ`. -/
def emptyLink (p : Empty → ℕ) (d : ℕ) : FramedDiskLink p d where
  comp i := i.elim
  isNeat i := i.elim
  disjoint i := i.elim

instance instUniqueClosedBallZero : Unique (closedBall (0 : 𝔼 0) 1) where
  default := ⟨0, mem_closedBall_self zero_le_one⟩
  uniq x := Subtype.ext (by ext i; exact i.elim0)

/-- `D¹ ≅ I`, `x ↦ (x + 1)/2`. -/
def diskOneHomeo : closedBall (0 : 𝔼 1) 1 ≃ₜ unitInterval where
  toFun x := ⟨(x.1 0 + 1) / 2, by
    have h : |x.1 0| ≤ 1 := by
      have := PiLp.norm_apply_le x.1 0
      rw [Real.norm_eq_abs] at this
      exact this.trans (mem_closedBall_zero_iff.1 x.2)
    rw [abs_le] at h
    constructor <;> linarith⟩
  invFun t := ⟨(2 * t.1 - 1) • EuclideanSpace.single 0 1, by
    rw [mem_closedBall_zero_iff, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]⟩
  left_inv x := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    simp
    ring
  right_inv t := by
    refine Subtype.ext ?_
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (((EuclideanSpace.proj 0 : 𝔼 1 →L[ℝ] ℝ).continuous.comp continuous_subtype_val).add
      continuous_const).div_const _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.mul continuous_subtype_val).sub continuous_const).smul
      continuous_const

/-- `D¹ ≅ D⁰ × I`. -/
def diskOneHomeoProd : closedBall (0 : 𝔼 (0 + 1)) 1 ≃ₜ closedBall (0 : 𝔼 0) 1 × unitInterval :=
  diskOneHomeo.trans ((Homeomorph.prodUnique unitInterval (closedBall (0 : 𝔼 0) 1)).symm.trans
    (Homeomorph.prodComm _ _))

theorem subsingleton_emptyLink {d : ℕ} :
    Subsingleton (FramedDiskLink (fun e : Empty => e.elim) d) :=
  ⟨fun L L' => by
    obtain ⟨c, _, _⟩ := L
    obtain ⟨c', _, _⟩ := L'
    obtain rfl : c = c' := funext fun i => i.elim
    rfl⟩

/-- `D¹ ≅ D⁰ × I`, `x ↦ (0, (x + 1)/2)`, is affine, hence a diffeomorphism (off the corners).
Catalogue: ht-def-graphing-construction. -/
theorem isCornerDiffeo_diskOneHomeoProd : IsCornerDiffeo diskOneHomeoProd := by
  have hj : Function.Injective fun z : closedBall (0 : 𝔼 0) 1 × unitInterval =>
      ((z.1 : 𝔼 0), (z.2 : ℝ)) := fun z z' h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  constructor
  · refine (show ContDiff ℝ ∞ fun y : 𝔼 1 =>
        ((0 : 𝔼 0), ((EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ) y + 1) / 2) by
      fun_prop).contDiffOn.congr ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subtype.val_injective.extend_apply]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  · refine (show ContDiff ℝ ∞ fun z : 𝔼 0 × ℝ =>
      (2 * z.2 - 1) • (EuclideanSpace.single 0 1 : 𝔼 1) by fun_prop).contDiffOn.congr ?_
    rintro _ ⟨z, -, rfl⟩
    rw [hj.extend_apply]
    rfl

/-- The time flip `(x, t) ↦ (x, 1 - t)` of `Dⁿ × I`. -/
def cylinderFlip (n : ℕ) :
    closedBall (0 : 𝔼 n) 1 × unitInterval ≃ₜ closedBall (0 : 𝔼 n) 1 × unitInterval :=
  (Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph

/-- Non-instance: flipping the interval of a standard slicing gives no standard slicing, so the
identifications of `G(γ⁻¹)` (`ψ` and `φᵢ` composed with the flip) are excluded.
Catalogue: ht-def-graphing-construction. -/
theorem not_isStandardSlicing_trans_cylinderFlip {n : ℕ}
    (e : closedBall (0 : 𝔼 (n + 1)) 1 ≃ₜ closedBall (0 : 𝔼 n) 1 × unitInterval)
    (he : IsStandardSlicing e) : ¬ IsStandardSlicing (e.trans (cylinderFlip n)) := by
  rintro ⟨-, h, -⟩
  have key : (cylinderFlip n).symm (⟨0, mem_closedBall_self zero_le_one⟩, 0) =
      (⟨0, mem_closedBall_self zero_le_one⟩, 1) :=
    (cylinderFlip n).symm_apply_eq.2
      (Prod.ext rfl (by simp [cylinderFlip, unitInterval.symmHomeomorph]))
  rw [Homeomorph.symm_trans_apply, key] at h
  exact absurd he.2.2 (not_lt.2 h.le)

/-- Non-instance: a standard slicing precomposed with `x ↦ -x` on `Dⁿ⁺¹` is no standard slicing,
since the bottom centre is then sent into the upper hemisphere. For `n + 1` even, `x ↦ -x`
preserves orientation, so only the hemisphere clauses reject it.
Catalogue: ht-def-graphing-construction. -/
theorem not_isStandardSlicing_neg_trans {n : ℕ}
    (e : closedBall (0 : 𝔼 (n + 1)) 1 ≃ₜ closedBall (0 : 𝔼 n) 1 × unitInterval)
    (ρ : closedBall (0 : 𝔼 (n + 1)) 1 ≃ₜ closedBall (0 : 𝔼 (n + 1)) 1)
    (hρ : ∀ x, (ρ x : 𝔼 (n + 1)) = -x) (he : IsStandardSlicing e) :
    ¬ IsStandardSlicing (ρ.trans e) := by
  rintro ⟨-, h, -⟩
  have hs : ∀ y, (ρ.symm y : 𝔼 (n + 1)) = -y := fun y => by
    have := hρ (ρ.symm y)
    rw [Homeomorph.apply_symm_apply] at this
    rw [← neg_neg (ρ.symm y : 𝔼 (n + 1)), ← this]
  rw [Homeomorph.symm_trans_apply, hs] at h
  have h2 := he.2.1
  simp only [PiLp.neg_apply] at h
  linarith

/-- `D¹ ≅ D⁰ × I`, `x ↦ (0, (x + 1)/2)`, is a standard slicing: its derivative is `1/2 > 0`,
and `(0, 0) ↦ -1`, `(0, 1) ↦ 1`.
Catalogue: ht-def-graphing-construction. -/
theorem isStandardSlicing_diskOneHomeoProd : IsStandardSlicing diskOneHomeoProd := by
  let A : 𝔼 1 →L[ℝ] 𝔼 0 × ℝ :=
    (0 : 𝔼 1 →L[ℝ] 𝔼 0).prod ((2⁻¹ : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ))
  have heq : EqOn (Function.extend Subtype.val (fun y => (((diskOneHomeoProd y).1 : 𝔼 0),
      ((diskOneHomeoProd y).2 : ℝ))) 0) (fun y => A y + ((0 : 𝔼 0), (2⁻¹ : ℝ)))
      (closedBall 0 1) := by
    intro y hy
    rw [show y = ((⟨y, hy⟩ : closedBall (0 : 𝔼 1) 1) : 𝔼 1) from rfl,
      Subtype.val_injective.extend_apply]
    refine Prod.ext (Subsingleton.elim _ _) ?_
    change ((y 0 + 1) / 2 : ℝ) = 2⁻¹ * y 0 + 2⁻¹
    ring
  have hD : fderivWithin ℝ (Function.extend Subtype.val (fun y => (((diskOneHomeoProd y).1 :
      𝔼 0), ((diskOneHomeoProd y).2 : ℝ))) 0) (closedBall 0 1) 0 = A := by
    rw [fderivWithin_congr' heq (mem_closedBall_self zero_le_one),
      fderivWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos)]
    exact (A.hasFDerivAt.add_const _).fderiv
  have hA : ((cylinderCoords 0).comp A : 𝔼 1 →ₗ[ℝ] 𝔼 1) = (2⁻¹ : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    ext k
    fin_cases k
    simp only [A, cylinderCoords]
    simp
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.lastCases_last]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hD, hA, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  · simp [diskOneHomeoProd, diskOneHomeo]
  · simp [diskOneHomeoProd, diskOneHomeo]

/-- DEGENERATE: the graphing map for the empty link in `D⁰` (no components, `d = 0`): every
loop is sent to the class of the empty link of `D¹`.
Catalogue: ht-def-graphing-construction. -/
def graphingMapEmpty : FramedDiskLink.GraphingMap (emptyLink (fun e => e.elim) 0) where
  toFun _ := ZerothHomotopy.mk (emptyLink _ _)
  φ i := i.elim
  ψ := diskOneHomeoProd
  isCornerDiffeo_φ i := i.elim
  isCornerDiffeo_ψ := isCornerDiffeo_diskOneHomeoProd
  isStandardSlicing_φ i := i.elim
  isStandardSlicing_ψ := isStandardSlicing_diskOneHomeoProd
  exists_graph γ := ⟨γ, Path.Homotopic.refl γ,
    ⟨fun i => i.elim, 1, one_pos, fun _ _ => subsingleton_emptyLink.elim _ _⟩,
    emptyLink _ _, rfl, fun i => i.elim⟩

end BorromeanWitness

