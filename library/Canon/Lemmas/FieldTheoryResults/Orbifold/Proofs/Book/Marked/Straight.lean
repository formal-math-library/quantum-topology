/-
A polygon near a link that crosses a marked rectangle in straight segments.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Inscribed
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Column

/-!
# The input of Alexander's argument with a marked rectangle

A link meets a box about a rectangle of the half-plane at the angle `0` only in segments that
cross it at right angles at marked points.  An isotopy that fixes a part of the rectangle off
these points carries it to the smoothings of a polygonal link in general position: no clockwise
edge of this link lies over or under the rectangle, and it meets the rectangle once near every
marked point and nowhere else.  So Alexander's moves can leave the rectangle at rest
(`FieldTheoryResults.Orbifold.exists_restEquiv_braided`).

## Main results

* `FieldTheoryResults.Orbifold.exists_straightPolygon`: the polygonal link and the isotopy.
-/

open Set Function
open PolyLink Knot IsotopyExtension
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g : ℕ}

/-- A coordinate of a difference is bounded by its norm. -/
theorem abs_apply_sub_le (p q : R3) (k : Fin 3) : |p k - q k| ≤ ‖p - q‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) k

/-- Near a parameter over the rectangle a link with a clean column runs along one segment, at a
speed bounded below. -/
theorem exists_straight_near (L : Knot.Link 𝓘(ℝ, R3) R3 n) {a b δ : ℝ} (hδ : 0 < δ)
    (x : Fin g → ℝ)
    (hcol : ∀ i t, L i t 0 ∈ Icc (a - δ) (b + δ) → |L i t 1| ≤ δ →
      L i t 2 = 0 ∧ (∃ j, L i t 0 = x j) ∧ 0 < deriv (L i) t 1) :
    ∃ m, 0 < m ∧ ∃ η, 0 < η ∧ ∀ i c, L i c 0 ∈ Icc (a - δ / 2) (b + δ / 2) →
      |L i c 1| ≤ δ / 2 → ∀ s ∈ Ioo (c - η) (c + η),
        L i s 2 = 0 ∧ |L i s 1| ≤ δ ∧ L i s 0 = L i c 0 ∧
          ∀ t ∈ Ioo (c - η) (c + η), s ≤ t → m * (t - s) ≤ L i t 1 - L i s 1 := by
  obtain ⟨m, hm, -, -, hspeed, -, -⟩ := L.exists_speed_rate
  have hmod : ∀ i, ∃ η, 0 < η ∧ ∀ s t, |t - s| < η → ‖L i t - L i s‖ ≤ δ / 3 := fun i =>
    exists_forall_norm_sub_le_of_periodic (L.contDiff i).continuous (L.periodic i) (by linarith)
  choose η hη hηle using hmod
  obtain ⟨η₀, hη₀, hη₀le⟩ := Knot.exists_pos_forall_le_of_finite η hη
  refine ⟨m, hm, η₀, hη₀, fun i c h0 h1 => ?_⟩
  have hd : ∀ k τ, HasDerivAt (fun t => L i t k) (deriv (L i) τ k) τ := fun k τ =>
    (EuclideanSpace.proj (k : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ
      ((L.contDiff i).differentiable (by simp) τ).hasDerivAt
  -- all of the interval lies in the column
  have hin : ∀ τ ∈ Ioo (c - η₀) (c + η₀),
      L i τ 0 ∈ Ioo (a - δ) (b + δ) ∧ |L i τ 1| < δ := fun τ hτ => by
    have h := hηle i c τ ((abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).trans_le (hη₀le i))
    have k0 := abs_le.1 ((abs_apply_sub_le _ _ 0).trans h)
    have k1 := abs_le.1 ((abs_apply_sub_le _ _ 1).trans h)
    rw [abs_le] at h1
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hc' : ∀ τ ∈ Ioo (c - η₀) (c + η₀),
      L i τ 2 = 0 ∧ (∃ j, L i τ 0 = x j) ∧ 0 < deriv (L i) τ 1 := fun τ hτ =>
    hcol i τ (Ioo_subset_Icc_self (hin τ hτ).1) (hin τ hτ).2.le
  -- there the first and the last coordinate are constant
  have hd0 : ∀ τ ∈ Ioo (c - η₀) (c + η₀), deriv (L i) τ 0 = 0 := fun τ hτ => by
    have hF : IsClosed (range x \ {L i τ 0}) := ((finite_range x).sdiff).isClosed
    have hev : (fun t => L i t 0) =ᶠ[𝓝 τ] fun _ => L i τ 0 := by
      filter_upwards [(hd 0 τ).continuousAt.eventually (hF.isOpen_compl.mem_nhds (by simp)),
        Ioo_mem_nhds hτ.1 hτ.2] with t ht ht'
      obtain ⟨j, hj⟩ := (hc' t ht').2.1
      by_contra hne
      exact ht ⟨⟨j, hj.symm⟩, hne⟩
    exact (hd 0 τ).unique ((hasDerivAt_const τ _).congr_of_eventuallyEq hev)
  have hd2 : ∀ τ ∈ Ioo (c - η₀) (c + η₀), deriv (L i) τ 2 = 0 := fun τ hτ => by
    refine (hd 2 τ).unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    exact (hc' t ht).1
  have hrate : ∀ τ ∈ Ioo (c - η₀) (c + η₀), m ≤ deriv (L i) τ 1 := fun τ hτ => by
    have he : deriv (L i) τ = EuclideanSpace.single (1 : Fin 3) (deriv (L i) τ 1) := by
      ext k
      fin_cases k <;> simp [hd0 τ hτ, hd2 τ hτ]
    have h := hspeed i τ
    rwa [he, PiLp.norm_single, Real.norm_of_nonneg (hc' τ hτ).2.2.le] at h
  intro s hs
  refine ⟨(hc' s hs).1, (hin s hs).2.le, ?_, fun t ht hst => ?_⟩
  · exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ _ => (hd 0 τ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hd 0 τ).deriv.trans (hd0 τ hτ)) hs ⟨by linarith, by linarith⟩
  · exact (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv
      (fun τ _ => (hd 1 τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hd 1 τ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [interior_Ioo] at hτ
        rw [(hd 1 τ).deriv]
        exact hrate τ hτ) s hs t ht hst

/-- A generic inscribed polygon, close to a link with a clean column: its edges over the column
turn counterclockwise and go up along the segments, and the curves near it are joined to the link
by straight segments. -/
theorem exists_nearPolygon (L : Knot.Link 𝓘(ℝ, R3) R3 n) {a b δ m η e : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hm : 0 < m) (hη : 0 < η) (he : 0 < e) (heδ : e ≤ δ / 4)
    (x : Fin g → ℝ)
    (hx : ∀ j, a < x j)
    (hcol : ∀ i t, L i t 0 ∈ Icc (a - δ) (b + δ) → |L i t 1| ≤ δ →
      L i t 2 = 0 ∧ (∃ j, L i t 0 = x j) ∧ 0 < deriv (L i) t 1)
    (hst : ∀ i c, L i c 0 ∈ Icc (a - δ / 2) (b + δ / 2) → |L i c 1| ≤ δ / 2 →
      ∀ s ∈ Ioo (c - η) (c + η), L i s 2 = 0 ∧ |L i s 1| ≤ δ ∧ L i s 0 = L i c 0 ∧
        ∀ t ∈ Ioo (c - η) (c + η), s ≤ t → m * (t - s) ≤ L i t 1 - L i s 1) :
    ∃ (P : PolyLink n) (Bk : Fin n → Set ℝ) (γ : ℝ) (q : Fin n → ℝ → R3),
      Realises P Bk γ q ∧ P.Embedded ∧ P.Generic ∧ (∀ i t, ‖q i t - L i t‖ ≤ e) ∧
        (∀ e ∈ P.edges, cross2 e.1 e.2 < 0 → ∀ p ∈ segment ℝ e.1 e.2,
          p 0 ∈ Icc (a - δ / 8) (b + δ / 8) → δ / 8 < |p 1|) ∧
        (∀ i c, L i c 0 ∈ Icc (a - δ / 2) (b + δ / 2) → |L i c 1| ≤ δ / 2 →
          ∀ y z, c - η / 4 ≤ y → y ≤ z → z ≤ c + η / 4 →
            m / 2 * (z - y) ≤ q i z 1 - q i y 1 ∧ ∀ X : R3, a / 2 ≤ X 0 → |X 1| ≤ δ + 1 →
              a * m / 8 * (z - y) ≤ ⟪q i z - q i y, quarterTurn X⟫_ℝ) ∧
        ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ M : Fin n → ℝ → R3, (∀ i, Differentiable ℝ (M i)) →
          (∀ i, Periodic (M i) (2 * Real.pi)) → IsNear q ρ ε M → ∀ u ∈ Icc (0 : ℝ) 1,
            (∀ i t, (1 - u) • deriv (M i) t + u • deriv (L i) t ≠ 0) ∧
            ∀ i j s t, (1 - u) • M i s + u • L i s = (1 - u) • M j t + u • L j t →
              i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hLc : ∀ i, Continuous (L i) := fun i => (L.contDiff i).continuous
  obtain ⟨κ, hκ, Hseg⟩ := exists_segment_inscribed L
  have he' : 0 < min e κ := lt_min he hκ
  have hmod : ∀ i, ∃ η', 0 < η' ∧ ∀ s t, |t - s| < η' → ‖L i t - L i s‖ ≤ min e κ / 2 :=
    fun i => exists_forall_norm_sub_le_of_periodic (hLc i) (L.periodic i) (half_pos he')
  choose ηe hηe hηele using hmod
  obtain ⟨η₁, hη₁, hη₁le⟩ := Knot.exists_pos_forall_le_of_finite ηe hηe
  have hsmall : ∀ {l : ℝ}, 0 < l → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < l := fun hl =>
    nhdsWithin_le_nhds (Iio_mem_nhds hl)
  obtain ⟨N₀, ε₁, hε₁, H⟩ := L.exists_nearIso_polyPath
  obtain ⟨ε, hε, hεε₁, hεm, hεa, hεe, hεa2, hεκ, hε1⟩ :=
    (eventually_mem_nhdsWithin.and ((hsmall hε₁).and
      ((hsmall (show 0 < Real.pi * m / 2 by positivity)).and
        ((hsmall (show 0 < a * (Real.pi * m) / (8 * (δ + 1)) by positivity)).and
          ((hsmall (half_pos he')).and ((hsmall (half_pos ha)).and ((hsmall hκ).and
            (hsmall one_pos)))))))).exists
  rw [mem_Ioi] at hε
  rw [lt_div_iff₀ (by positivity)] at hεa
  obtain ⟨N, hN₀, hN3, hNη, hNη₁, hNκ⟩ : ∃ N : ℕ, N₀ ≤ N ∧ 3 ≤ N ∧
      2 * Real.pi / N < η / 4 ∧ 2 * Real.pi / N < η₁ ∧ 2 * Real.pi / N < κ := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / min (η / 4) (min η₁ κ))
    refine ⟨max (max N₀ 3) (K + 1), le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), (lt_min_iff.trans (and_congr_right' lt_min_iff)).1 ?_⟩
    have h1 : (K : ℝ) < (max (max N₀ 3) (K + 1) : ℕ) := by
      exact_mod_cast lt_max_of_lt_right K.lt_succ_self
    exact div_lt_comm₀ (lt_min (by positivity) (lt_min hη₁ hκ))
      (lt_of_le_of_lt K.cast_nonneg h1) |>.1 (hK.trans h1)
  have hN0 : 0 < N := by omega
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hεN : ε / N ≤ ε := div_le_self hε.le hN'
  obtain ⟨P, hgen, hlen, hclose⟩ :=
    exists_generic_inscribed L hN3 (show 0 < ε / N by positivity)
  have hinj := (H N hN₀ (fun i => listCycle (P i))
    (fun i k => by
      have h1 := listCycle_add_length (P i) k
      rwa [hlen i] at h1)
    fun i k => (hclose i k).trans (div_le_div_of_nonneg_right hεε₁.le (by linarith))).2
  let q : Fin n → ℝ → R3 := fun i => polyPath N (listCycle (P i))
  let T : ℤ → ℝ := fun k => 2 * Real.pi * k / N
  have hT : ∀ k : ℤ, T (k + 1) = T k + 2 * Real.pi / N := fun k => by
    simp only [T, Int.cast_add, Int.cast_one]
    ring
  have hT' : ∀ k : ℤ, 2 * Real.pi * (k + 1) / N = T (k + 1) := fun k => by simp [T]
  have hR := realises_polyPath hN3 P hlen hinj
  -- the polygon is close to the link
  have hclose' : ∀ i t, ‖q i t - L i t‖ ≤ min e κ := fun i t => by
    obtain ⟨k, hk1, hk2⟩ := exists_vertex_le_lt hN0 t
    rw [hT'] at hk2
    have hv : ∀ l : ℤ, |T l - t| ≤ 2 * Real.pi / N →
        listCycle (P i) l ∈ Metric.closedBall (L i t) (min e κ) := fun l hl => by
      rw [Metric.mem_closedBall, dist_eq_norm, ← sub_add_sub_cancel _ (L i (T l)) (L i t)]
      refine (norm_add_le _ _).trans ?_
      linarith [hclose i l, hηele i t (T l) ((hl.trans_lt hNη₁).trans_le (hη₁le i))]
    have := (convex_closedBall (L i t) (min e κ)).add_smul_sub_mem
      (hv k (by rw [abs_le]; constructor <;> linarith [hT k]))
      (hv (k + 1) (by rw [abs_le]; constructor <;> linarith [hT k]))
      (t := (t - T k) / (2 * Real.pi / N))
      ⟨div_nonneg (sub_nonneg.2 hk1) (by positivity),
        (div_le_one (by positivity)).2 (by linarith [hT k])⟩
    rw [← dist_eq_norm, ← Metric.mem_closedBall]
    show polyPath N (listCycle (P i)) t ∈ _
    rwa [polyPath_of_mem_Icc hN0 _ k hk1 (by rw [hT']; exact hk2.le)]
  have hnear : ∀ i t, ‖q i t - L i t‖ ≤ e := fun i t => (hclose' i t).trans (min_le_left _ _)
  have hcoord : ∀ i t k, |q i t k - L i t k| ≤ e := fun i t k =>
    (abs_apply_sub_le _ _ k).trans (hnear i t)
  have hzone : ∀ i t, q i t 0 ∈ Icc (a - δ / 8) (b + δ / 8) → |q i t 1| ≤ δ / 8 →
      L i t 0 ∈ Icc (a - δ / 2) (b + δ / 2) ∧ |L i t 1| ≤ δ / 2 := fun i t h0 h1 => by
    have k0 := abs_le.1 (hcoord i t 0)
    have k1 := abs_le.1 (hcoord i t 1)
    rw [abs_le] at h1 ⊢
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith, by linarith⟩
  -- the edges near the segments
  have hedge : ∀ i t, L i t 0 ∈ Icc (a - δ / 2) (b + δ / 2) → |L i t 1| ≤ δ / 2 → ∀ k,
      T k ∈ Ioo (t - η) (t + η) → T (k + 1) ∈ Ioo (t - η) (t + η) →
        Real.pi * m / N ≤ listCycle (P i) (k + 1) 1 - listCycle (P i) k 1 ∧
        |listCycle (P i) (k + 1) 0 - listCycle (P i) k 0| ≤ 2 * (ε / N) ∧
        |listCycle (P i) k 1| ≤ δ + 1 ∧ L i t 0 - ε ≤ listCycle (P i) k 0 := by
    intro i t h0 h1 k hk hk'
    obtain ⟨-, hA1, hA0, hmono⟩ := hst i t h0 h1 _ hk
    obtain ⟨-, -, hB0, -⟩ := hst i t h0 h1 _ hk'
    have hdiff := hmono _ hk' (by linarith [hT k, show 0 < 2 * Real.pi / (N : ℝ) by positivity])
    rw [show T (k + 1) - T k = 2 * Real.pi / N by linarith [hT k]] at hdiff
    have v : ∀ l j, |listCycle (P i) l j - L i (T l) j| ≤ ε / N := fun l j =>
      (abs_apply_sub_le _ _ j).trans (hclose i l)
    have vA0 := abs_le.1 (v k 0)
    have vA1 := abs_le.1 (v k 1)
    have vB0 := abs_le.1 (v (k + 1) 0)
    have vB1 := abs_le.1 (v (k + 1) 1)
    have h2 : 2 * (ε / N) ≤ Real.pi * m / N := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h3 : m * (2 * Real.pi / N) = Real.pi * m / N + Real.pi * m / N := by ring
    rw [abs_le] at hA1 ⊢
    rw [abs_le]
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  -- no clockwise edge over or under the rectangle
  have hneg : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 → ∀ p ∈ segment ℝ e.1 e.2,
      p 0 ∈ Icc (a - δ / 8) (b + δ / 8) → δ / 8 < |p 1| := by
    rintro E ⟨i, hE⟩ hcross p hp hp0
    by_contra! hp1
    obtain ⟨a', b', hg, hqa, hqb⟩ := hR.edge_mem i E hE
    obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices hN0 hg
    obtain ⟨θ, hθ0, hθ1, hpθ⟩ := mem_segment_iff.1 hp
    have hN2 : 0 < 2 * Real.pi / (N : ℝ) := by positivity
    have hA : E.1 = listCycle (P i) k := hqa.symm.trans (polyPath_vertex hN0 _ k)
    have hB' : E.2 = listCycle (P i) (k + 1) := by
      rw [← hqb, hT']
      exact polyPath_vertex hN0 _ _
    have hθl : 0 ≤ θ * (2 * Real.pi / N) := mul_nonneg hθ0 hN2.le
    have hθu : θ * (2 * Real.pi / N) ≤ 2 * Real.pi / N := mul_le_of_le_one_left hN2.le hθ1
    have hqt : q i (T k + θ * (2 * Real.pi / N)) = p := by
      show polyPath N (listCycle (P i)) _ = p
      rw [polyPath_of_mem_Icc hN0 _ k (le_add_of_nonneg_right hθl)
        (by rw [hT', hT]; exact add_le_add_right hθu _), hpθ, hA, hB', add_sub_cancel_left,
        mul_div_assoc, div_self hN2.ne', mul_one]
    obtain ⟨z0, z1⟩ := hzone i _ (by rw [hqt]; exact hp0) (by rw [hqt]; exact hp1)
    have hlt : 2 * Real.pi / N < η := by linarith
    obtain ⟨d1, d0, dA1, dA0⟩ := hedge i _ z0 z1 k
      ⟨by linarith, by linarith⟩ ⟨by linarith [hT k], by linarith [hT k]⟩
    obtain ⟨j, hj⟩ := (hcol i _ ⟨by linarith [z0.1], by linarith [z0.2]⟩ (by linarith)).2.1
    have hA0 : a / 2 ≤ listCycle (P i) k 0 := by
      rw [hj] at dA0
      linarith [hx j]
    have hlow : a / 2 * (Real.pi * m / N) ≤
        listCycle (P i) k 0 * (listCycle (P i) (k + 1) 1 - listCycle (P i) k 1) :=
      mul_le_mul hA0 d1 (by positivity) (by linarith)
    have hup : listCycle (P i) k 1 * (listCycle (P i) (k + 1) 0 - listCycle (P i) k 0) ≤
        (δ + 1) * (2 * (ε / N)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul dA1 d0 (abs_nonneg _) (by linarith)
    have hgap : (δ + 1) * (2 * (ε / N)) < a / 2 * (Real.pi * m / N) := by
      rw [show (δ + 1) * (2 * (ε / N)) = (δ + 1) * (2 * ε) / N by ring,
        show a / 2 * (Real.pi * m / N) = a / 2 * (Real.pi * m) / N by ring,
        div_lt_div_iff_of_pos_right (by linarith)]
      linarith [show 0 < a * (Real.pi * m) by positivity]
    simp only [hA, hB', cross2] at hcross
    linarith
  -- near the segments it advances upwards and counterclockwise
  have hrate : ∀ i c, L i c 0 ∈ Icc (a - δ / 2) (b + δ / 2) → |L i c 1| ≤ δ / 2 →
      ∀ (w : R3) (κ : ℝ), (∀ A B : R3, Real.pi * m / N ≤ B 1 - A 1 →
        |B 0 - A 0| ≤ 2 * (ε / N) → κ * (2 * Real.pi / N) ≤ ⟪B - A, w⟫_ℝ) →
      MonoRate (q i) w κ (c - η / 4) (c + η / 4) := fun i c h0 h1 w κ hw => by
    refine monoRate_of_local (hR.continuous _) fun y hy hy' => ?_
    obtain ⟨k, hk1, hk2⟩ := exists_vertex_le_lt hN0 y
    rw [hT'] at hk2
    refine ⟨T (k + 1) - y, by linarith, fun z hyz hz => ?_⟩
    have hk3 := hT k
    obtain ⟨hd1, hd0, -, -⟩ := hedge i c h0 h1 k ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    show _ ≤ ⟪polyPath N (listCycle (P i)) z - polyPath N (listCycle (P i)) y, w⟫_ℝ
    rw [polyPath_of_mem_Icc hN0 _ k (hk1.trans hyz) (by rw [hT']; linarith),
      polyPath_of_mem_Icc hN0 _ k hk1 (by rw [hT']; exact hk2.le), add_sub_add_left_eq_sub,
      ← sub_smul, real_inner_smul_left, ← sub_div, sub_sub_sub_cancel_right]
    calc κ * (z - y) = (z - y) / (2 * Real.pi / N) * (κ * (2 * Real.pi / N)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw _ _ hd1 hd0)
        (div_nonneg (by linarith) (by positivity))
  have hup : ∀ i c, L i c 0 ∈ Icc (a - δ / 2) (b + δ / 2) → |L i c 1| ≤ δ / 2 →
      ∀ y z, c - η / 4 ≤ y → y ≤ z → z ≤ c + η / 4 →
        m / 2 * (z - y) ≤ q i z 1 - q i y 1 ∧ ∀ X : R3, a / 2 ≤ X 0 → |X 1| ≤ δ + 1 →
          a * m / 8 * (z - y) ≤ ⟪q i z - q i y, quarterTurn X⟫_ℝ := fun i c h0 h1 y z hy hyz hz => by
    refine ⟨?_, fun X hX0 hX1 => hrate i c h0 h1 _ _ (fun A B hA1 hA0 => ?_) y z hy hyz hz⟩
    · have := hrate i c h0 h1 (EuclideanSpace.single 1 1) (m / 2) (fun A B hA1 _ => by
        rw [show m / 2 * (2 * Real.pi / N) = Real.pi * m / N by ring]
        simpa [EuclideanSpace.inner_single_right] using hA1) y z hy hyz hz
      simpa [EuclideanSpace.inner_single_right] using this
    · rw [inner_quarterTurn, PiLp.sub_apply, PiLp.sub_apply]
      have hlow : a / 2 * (Real.pi * m / N) ≤ X 0 * (B 1 - A 1) :=
        mul_le_mul hX0 hA1 (by positivity) (by linarith)
      have hupX : X 1 * (B 0 - A 0) ≤ (δ + 1) * (2 * (ε / N)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hX1 hA0 (abs_nonneg _) (by linarith)
      have hgap : (δ + 1) * (2 * (ε / N)) ≤ a / 4 * (Real.pi * m / N) := by
        rw [show (δ + 1) * (2 * (ε / N)) = (δ + 1) * (2 * ε) / N by ring,
          show a / 4 * (Real.pi * m / N) = a / 4 * (Real.pi * m) / N by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith [show a * m / 8 * (2 * Real.pi / N) = a / 4 * (Real.pi * m / N) by ring]
  exact ⟨P, _, _, q, hR, embedded_of_polyPath hN3 P hlen hinj, hgen, hnear, hneg, hup, κ, hκ,
    κ, hκ, Hseg N hN0 hNκ.le _
      (fun i k => (hclose i k).trans (div_le_div_of_nonneg_right hεκ.le (by linarith)))
      fun i t => (hclose' i t).trans (min_le_right _ _)⟩

/-- A closed path close to a link with a clean column and going up along the segments meets the
rectangle once near every centre and nowhere else. -/
theorem exists_crossings (L : Knot.Link 𝓘(ℝ, R3) R3 n) {a b h δ m η c e r μ : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hη : 0 < η) (x : Fin g → ℝ) (hx : ∀ j, x j ∈ Ioo a b)
    (hcol : ∀ i t, L i t 0 ∈ Icc (a - δ) (b + δ) → |L i t 1| ≤ δ →
      L i t 2 = 0 ∧ (∃ j, L i t 0 = x j) ∧ 0 < deriv (L i) t 1)
    (hst : ∀ i c, L i c 0 ∈ Icc (a - δ / 2) (b + δ / 2) → |L i c 1| ≤ δ / 2 →
      ∀ s ∈ Ioo (c - η) (c + η), L i s 2 = 0 ∧ |L i s 1| ≤ δ ∧ L i s 0 = L i c 0 ∧
        ∀ t ∈ Ioo (c - η) (c + η), s ≤ t → m * (t - s) ≤ L i t 1 - L i s 1)
    (i₀ : Fin g → Fin n) (t₀ : Fin g → ℝ) (ht₀ : ∀ j, L (i₀ j) (t₀ j) = !₂[x j, 0, 0])
    (hfar : FarSep (fun i t => L i t) (η / 4) c)
    (q : Fin n → ℝ → R3) (hqc : ∀ i, Continuous (q i))
    (hqp : ∀ i, Periodic (q i) (2 * Real.pi)) (hnear : ∀ i t, ‖q i t - L i t‖ ≤ e)
    (hup : ∀ i c, L i c 0 ∈ Icc (a - δ / 2) (b + δ / 2) → |L i c 1| ≤ δ / 2 →
      ∀ y z, c - η / 4 ≤ y → y ≤ z → z ≤ c + η / 4 → m / 2 * (z - y) ≤ q i z 1 - q i y 1)
    (heδ : e ≤ δ / 4) (hec : e < c) (her : 2 * e < r) (hew : e < m * (η / 4))
    (heμ : 2 * e ≤ μ) (hμle : ∀ j, μ ≤ min (x j - a) (b - x j)) (heh : 2 * e ≤ h) :
    ∃ F : Fin g → Fin n × ℝ,
      (∀ j, (F j).1 = i₀ j ∧ q (F j).1 (F j).2 ∈ pageSet (Icc a b ×ˢ Icc (-h) h) ∧
        ‖q (F j).1 (F j).2 - !₂[x j, 0, 0]‖ < r) ∧
      ∀ i t, q i t ∈ pageSet (Icc a b ×ˢ Icc (-h) h) → ∃ j, q i t = q (F j).1 (F j).2 := by
  have hzone₀ : ∀ j, L (i₀ j) (t₀ j) 0 ∈ Icc (a - δ / 2) (b + δ / 2) ∧
      |L (i₀ j) (t₀ j) 1| ≤ δ / 2 := fun j => by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [ht₀] <;> linarith [(hx j).1, (hx j).2]
  have hcoord : ∀ i t k, |q i t k - L i t k| ≤ e := fun i t k =>
    (abs_apply_sub_le _ _ k).trans (hnear i t)
  have hzone : ∀ i t, q i t 0 ∈ Icc a b → q i t 1 = 0 →
      L i t 0 ∈ Icc (a - δ / 2) (b + δ / 2) ∧ |L i t 1| ≤ δ / 2 := fun i t h0 h1 => by
    have k0 := abs_le.1 (hcoord i t 0)
    have k1 := hcoord i t 1
    rw [h1, zero_sub, abs_neg] at k1
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith⟩
  have hmono : ∀ j y z, t₀ j - η / 4 ≤ y → y ≤ z → z ≤ t₀ j + η / 4 →
      m / 2 * (z - y) ≤ q (i₀ j) z 1 - q (i₀ j) y 1 := fun j =>
    hup _ _ (hzone₀ j).1 (hzone₀ j).2
  have hcross : ∀ j, ∃ s ∈ Icc (t₀ j - η / 4) (t₀ j + η / 4), q (i₀ j) s 1 = 0 := fun j => by
    obtain ⟨z0, z1⟩ := hzone₀ j
    have h0 : L (i₀ j) (t₀ j) 1 = 0 := by simp [ht₀]
    have hup' := (hst _ _ z0 z1 (t₀ j) ⟨by linarith, by linarith⟩).2.2.2 (t₀ j + η / 4)
      ⟨by linarith, by linarith⟩ (by linarith)
    have hdown := (hst _ _ z0 z1 (t₀ j - η / 4) ⟨by linarith, by linarith⟩).2.2.2 (t₀ j)
      ⟨by linarith, by linarith⟩ (by linarith)
    have k1 := abs_le.1 (hcoord (i₀ j) (t₀ j + η / 4) 1)
    have k2 := abs_le.1 (hcoord (i₀ j) (t₀ j - η / 4) 1)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun s => q (i₀ j) s 1) (by linarith)
      ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous.comp
        (hqc (i₀ j))).continuousOn
      (show (0 : ℝ) ∈ Icc (q (i₀ j) (t₀ j - η / 4) 1) (q (i₀ j) (t₀ j + η / 4) 1) from
        ⟨by nlinarith, by nlinarith⟩)
    exact ⟨s, hs, hs0⟩
  choose s₀ hs₀ hs₀0 using hcross
  have hcentre : ∀ i t j, L i t 2 = 0 → L i t 0 = x j → |L i t 1| ≤ e →
      ‖L i t - !₂[x j, 0, 0]‖ ≤ e := fun i t j h2 h0 h1 => by
    rw [show L i t - !₂[x j, 0, 0] = EuclideanSpace.single (1 : Fin 3) (L i t 1) by
      ext l; fin_cases l <;> simp [h0, h2]]
    simpa using h1
  refine ⟨fun j => (i₀ j, s₀ j), fun j => ?_, fun i t ht => ?_⟩
  · obtain ⟨z0, z1⟩ := hzone₀ j
    obtain ⟨h2, -, h0, -⟩ := hst _ _ z0 z1 (s₀ j)
      ⟨by linarith [(hs₀ j).1], by linarith [(hs₀ j).2]⟩
    have k1 := hcoord (i₀ j) (s₀ j) 1
    rw [hs₀0 j, zero_sub, abs_neg] at k1
    have hq : ‖q (i₀ j) (s₀ j) - !₂[x j, 0, 0]‖ ≤ 2 * e := by
      rw [← sub_add_sub_cancel _ (L (i₀ j) (s₀ j)) _]
      refine (norm_add_le _ _).trans ?_
      linarith [hnear (i₀ j) (s₀ j),
        hcentre _ _ j h2 (h0.trans (by simp [ht₀])) k1]
    refine ⟨rfl, mem_pageSet.2 ⟨hs₀0 j, ?_, ?_⟩, hq.trans_lt her⟩
    · have := abs_le.1 ((abs_apply_sub_le _ _ 0).trans hq)
      have hμj := hμle j
      simp only [le_min_iff] at hμj
      simp at this ⊢
      constructor <;> linarith
    · have := abs_le.1 ((abs_apply_sub_le _ _ 2).trans hq)
      simp at this ⊢
      constructor <;> linarith
  · obtain ⟨hq1, hq0, -⟩ := mem_pageSet.1 ht
    obtain ⟨z0, z1⟩ := hzone i t hq0 hq1
    obtain ⟨h2, ⟨j, h0⟩, -⟩ :=
      hcol i t ⟨by linarith [z0.1], by linarith [z0.2]⟩ (by linarith)
    have k1 := hcoord i t 1
    rw [hq1, zero_sub, abs_neg] at k1
    have hlt : ‖L i t - L (i₀ j) (t₀ j)‖ < c := by
      rw [ht₀]
      exact (hcentre i t j h2 h0 k1).trans_lt hec
    have hno : ¬ (i ≠ i₀ j ∨ ∀ k : ℤ, η / 4 ≤ |t - t₀ j - k * (2 * Real.pi)|) := fun h =>
      not_le.2 hlt (hfar i (i₀ j) t (t₀ j) h)
    push Not at hno
    obtain ⟨rfl, k, hk⟩ := hno
    rw [abs_lt] at hk
    have hper : q (i₀ j) (t - k * (2 * Real.pi)) = q (i₀ j) t :=
      (hqp (i₀ j)).sub_int_mul_eq k
    refine ⟨j, ?_⟩
    show q (i₀ j) t = q (i₀ j) (s₀ j)
    rw [← hper]
    congr 1
    have hz : q (i₀ j) (t - k * (2 * Real.pi)) 1 = 0 := by rw [hper, hq1]
    rcases le_total (t - k * (2 * Real.pi)) (s₀ j) with hle | hle
    · have := hmono j _ _ (by linarith) hle (hs₀ j).2
      rw [hz, hs₀0] at this
      nlinarith
    · have := hmono j _ _ (hs₀ j).1 hle (by linarith)
      rw [hz, hs₀0] at this
      nlinarith

/-- A link off `B` is carried to the small smoothings of a close family of closed paths by an
isotopy that fixes `B`, if the straight segments from the curves near the paths are links. -/
theorem exists_isotopyRel_near (L₁ : Knot.Link 𝓘(ℝ, R3) R3 n) {B : Set R3} (hBc : IsClosed B)
    {dB : ℝ} (hdB : 0 < dB) (hdBsub : Metric.cthickening dB (⋃ i, range (L₁ i)) ⊆ Bᶜ)
    (q : Fin n → ℝ → R3) (hqc : ∀ i, Continuous (q i))
    (hqp : ∀ i, Periodic (q i) (2 * Real.pi)) (hnear : ∀ i t, ‖q i t - L₁ i t‖ ≤ dB / 2)
    {ρ ε₂ : ℝ} (hρ : 0 < ρ) (hε₂ : 0 < ε₂)
    (hsegm : ∀ M : Fin n → ℝ → R3, (∀ i, Differentiable ℝ (M i)) →
      (∀ i, Periodic (M i) (2 * Real.pi)) → IsNear q ρ ε₂ M → ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ i t, (1 - u) • deriv (M i) t + u • deriv (L₁ i) t ≠ 0) ∧
        ∀ i j s t, (1 - u) • M i s + u • L₁ i s = (1 - u) • M j t + u • L₁ j t →
          i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < η → ∃ ψ : ℝ → R3 → R3,
      IsAmbientIsotopyRel B ψ ∧ ∀ i t, ψ 1 (L₁ i t) = mollify φ (q i) t := by
  obtain ⟨η₂, hη₂, hmoll⟩ := exists_forall_norm_mollify_sub_le hqc
    hqp (lt_min hε₂ (half_pos hdB))
  refine ⟨min η₂ ρ, lt_min hη₂ hρ, fun φ hφ => ?_⟩
  rw [lt_min_iff] at hφ
  have hMs : ∀ i, ContDiff ℝ ∞ (mollify φ (q i)) := fun i => contDiff_mollify φ (hqc i)
  have hS := hsegm (fun i => mollify φ (q i)) (fun i => (hMs i).differentiable (by simp))
    (fun i => periodic_mollify φ (hqp i))
    (isNear_mollify φ hqc hφ.2
      fun i t => (hmoll φ hφ.1.le i t).trans (min_le_left _ _))
  let α : ℝ → ℝ := fun u => 1 - Real.smoothTransition u
  have hα : ∀ u, α u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one u),
      sub_le_self _ (Real.smoothTransition.nonneg u)⟩
  let G : Fin n → ℝ → ℝ → R3 := fun i u t => (1 - α u) • mollify φ (q i) t + α u • L₁ i t
  have hαs : ContDiff ℝ ∞ fun y : ℝ × ℝ => α y.1 :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)
  obtain ⟨ψ₂, hψ₂, hψ₂1⟩ := exists_isotopyRel_of_closedFamily hBc (g := G)
    (fun i => ((contDiff_const.sub hαs).smul ((hMs i).comp contDiff_snd)).add
      (hαs.smul ((L₁.contDiff i).comp contDiff_snd)))
    (fun i u t => by simp only [G, periodic_mollify φ (hqp i) t, L₁.periodic i t])
    (fun u => (hS _ (hα u)).2)
    (fun i u t => by
      show deriv (fun t => (1 - α u) • mollify φ (q i) t + α u • L₁ i t) t ≠ 0
      rw [show deriv (fun t => (1 - α u) • mollify φ (q i) t + α u • L₁ i t) t = _ from
        ((((hMs i).differentiable (by simp) t).hasDerivAt.const_smul (1 - α u)).add
          (((L₁.contDiff i).differentiable (by simp) t).hasDerivAt.const_smul (α u))).deriv]
      exact (hS _ (hα u)).1 i t)
    (fun i u t => hdBsub (Metric.mem_cthickening_of_dist_le _ (L₁ i t) _ _
      (mem_iUnion.2 ⟨i, t, rfl⟩) (by
        rw [dist_eq_norm, show G i u t - L₁ i t = (1 - α u) • (mollify φ (q i) t - L₁ i t) by
          simp only [G]; module, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hα u).2)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hα u).1])).trans ?_
        rw [← sub_add_sub_cancel _ (q i t) (L₁ i t)]
        refine (norm_add_le _ _).trans ?_
        linarith [hnear i t, (hmoll φ hφ.1.le i t).trans (min_le_right _ _)])))
  refine ⟨ψ₂, hψ₂, fun i t => ?_⟩
  simpa [G, α, Real.smoothTransition.zero, Real.smoothTransition.one] using hψ₂1 i t

/-- **From straight crossings to a polygon.**  Let the link `L` meet the box
`[a - d, b + d] × [-d, d] × [-h-d, h+d]` only in segments at the height `0` along the second axis
at the abscissae `x j`, one through each centre, and let `B` be a closed part of the rectangle
`Q = [a, b] × {0} × [-h, h]` off the centres.  An isotopy that fixes `B` carries `L` to the small
smoothings of an embedded polygonal link in general position without clockwise edges over or
under `Q`; it meets `Q` once within `r` of every centre and nowhere else. -/
theorem exists_straightPolygon (L : Knot.Link 𝓘(ℝ, R3) R3 n) {a b h d : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hh : 0 < h) (hd : 0 < d) (x : Fin g → ℝ) (hx : ∀ j, x j ∈ Ioo a b)
    (hL : ∀ i t, L i t 0 ∈ Icc (a - d) (b + d) → |L i t 1| ≤ d → |L i t 2| ≤ h + d →
      L i t 2 = 0 ∧ (∃ j, L i t 0 = x j) ∧ 0 < deriv (L i) t 1)
    (hseg : ∀ j, ∃ i t, L i t = !₂[x j, 0, 0])
    {B : Set R3} (hBc : IsClosed B) (hB : B ⊆ pageSet (Icc a b ×ˢ Icc (-h) h))
    (hBx : ∀ j, !₂[x j, 0, 0] ∉ B) {r : ℝ} (hr : 0 < r) :
    ∃ (P : PolyLink n) (Bk : Fin n → Set ℝ) (γ : ℝ) (q : Fin n → ℝ → R3),
      Realises P Bk γ q ∧ P.Embedded ∧ P.Generic ∧
        (∀ e ∈ P.edges, cross2 e.1 e.2 < 0 → ∀ p ∈ segment ℝ e.1 e.2,
          ∀ y ∈ pageSet (Icc a b ×ˢ Icc (-h) h), ¬ SameProj p y) ∧
        (∀ i t, q i t ∉ B) ∧
        (∃ F : Fin g → Fin n × ℝ,
          (∀ j, (∀ i t, L i t = !₂[x j, 0, 0] → (F j).1 = i) ∧
            q (F j).1 (F j).2 ∈ pageSet (Icc a b ×ˢ Icc (-h) h) ∧
            ‖q (F j).1 (F j).2 - !₂[x j, 0, 0]‖ < r) ∧
          ∀ i t, q i t ∈ pageSet (Icc a b ×ˢ Icc (-h) h) → ∃ j, q i t = q (F j).1 (F j).2) ∧
        ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < η → ∃ ψ : ℝ → R3 → R3,
          IsAmbientIsotopyRel B ψ ∧ ∀ i t, ψ 1 (L i t) = mollify φ (q i) t := by
  -- the column is cleared
  obtain ⟨L₁, hcol, hfix, hoff, -, ψ₁, hψ₁, hψ₁L⟩ :=
    exists_isotopy_offColumn L hab hh hd x hL hBc hB hBx
  have hseg₁ : ∀ j, ∃ i t, L₁ i t = !₂[x j, 0, 0] := fun j => by
    obtain ⟨i, t, ht⟩ := hseg j
    exact ⟨i, t, (hfix i t (by rw [ht]; simpa using hh.le)).trans ht⟩
  choose i₀ t₀ ht₀ using hseg₁
  obtain ⟨m, hm, η, hη, hst⟩ := exists_straight_near L₁ hd x hcol
  -- how close the polygon is to be
  have hLc : ∀ i, Continuous (L₁ i) := fun i => (L₁.contDiff i).continuous
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ i t => L₁ i t)
    (fun i => (hLc i).comp continuous_snd) (fun _ i => L₁.periodic i)
    (fun _ i j s t he => L₁.injective he) (show 0 < η / 4 by positivity)
  obtain ⟨dB, hdB, hdBsub⟩ := IsCompact.exists_cthickening_subset_open
    (isCompact_iUnion fun i => (L₁.periodic i).compact_of_continuous Real.two_pi_pos.ne' (hLc i))
    hBc.isOpen_compl (iUnion_subset fun i => range_subset_iff.2 fun t => hoff i t)
  obtain ⟨μ, hμ, hμle⟩ := Knot.exists_pos_forall_le_of_finite
    (fun j => min (x j - a) (b - x j)) fun j => lt_min (sub_pos.2 (hx j).1) (sub_pos.2 (hx j).2)
  have hsmall : ∀ {l : ℝ}, 0 < l → ∀ᶠ e in 𝓝[>] (0 : ℝ), e < l := fun hl =>
    nhdsWithin_le_nhds (Iio_mem_nhds hl)
  obtain ⟨e, he, hed, hedB, hec, her, hew, heμ, heh⟩ :=
    (eventually_mem_nhdsWithin.and ((hsmall (show 0 < d / 4 by positivity)).and
      ((hsmall (half_pos hdB)).and ((hsmall hc).and ((hsmall (half_pos hr)).and
        ((hsmall (show 0 < m * (η / 4) by positivity)).and
          ((hsmall (half_pos hμ)).and (hsmall (half_pos hh))))))))).exists
  rw [mem_Ioi] at he
  obtain ⟨P, Bk, γ, q, hR, hE, hG, hnear, hneg, hup, ρ, hρ, ε₂, hε₂, hsegm⟩ :=
    exists_nearPolygon L₁ ha hd hm hη he hed.le x (fun j => (hx j).1) hcol hst
  obtain ⟨F, hF, hFall⟩ := exists_crossings (r := r) (h := h) L₁ hd hm hη x hx hcol hst i₀ t₀ ht₀
    (hfar ()) q
    (fun i => hR.continuous i) hR.periodic hnear
    (fun i c h0 h1 y z hy hyz hz => (hup i c h0 h1 y z hy hyz hz).1) hed.le hec (by linarith) hew (by linarith)
    hμle (by linarith)
  refine ⟨P, Bk, γ, q, hR, hE, hG, fun e he hc' p hp y hy hpy => ?_, fun i t => ?_,
    ⟨F, fun j => ⟨fun i t ht => (hF j).1.trans (L₁.injective ((ht₀ j).trans
      ((hfix i t (by rw [ht]; simpa using hh.le)).trans ht).symm)).1, (hF j).2⟩, hFall⟩, ?_⟩
  · obtain ⟨hy1, hy0, -⟩ := mem_pageSet.1 hy
    have hp0 : p 0 ∈ Icc a b := hpy.1 ▸ hy0
    have hlt := hneg e he hc' p hp ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
    rw [hpy.2.trans hy1, abs_zero] at hlt
    linarith
  · exact hdBsub (Metric.mem_cthickening_of_dist_le _ (L₁ i t) _ _ (mem_iUnion.2 ⟨i, t, rfl⟩)
      (by rw [dist_eq_norm]; linarith [hnear i t]))
  obtain ⟨η', hη', H'⟩ := exists_isotopyRel_near L₁ hBc hdB hdBsub q (fun i => hR.continuous i)
    hR.periodic (fun i t => (hnear i t).trans hedB.le) hρ hε₂ hsegm
  refine ⟨η', hη', fun φ hφ => ?_⟩
  obtain ⟨ψ₂, hψ₂, hψ₂1⟩ := H' φ hφ
  exact ⟨_, hψ₁.comp hψ₂, fun i t => by simp [hψ₁L, hψ₂1]⟩

end FieldTheoryResults.Orbifold

end
