/-
Continuity, invariance and genericity of developed cusp vectors.
-/
import Canon.Lemmas.Hyperbolic.CuspLink.Generic
import Canon.Lemmas.Hyperbolic.CuspLink.Piercing
import Canon.Lemmas.FareySet.FlipAdjacency
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Varying the parameters of a developed triangulation

The developing vectors of a triangulation depend polynomially on the parameters.  Cross-ratios
and the shape of the link of a cusp do not depend on the choice of a developing family, so they
are invariant under the group.  Cross-ratios of pairs of edges without a common end are not
negative real numbers at suitable parameters arbitrarily near any given ones.

## Main results

* `FareySet.Developing.exists_hdet_eq`: two developing families for the same parameters.
* `FareySet.Developing.frequently_generic`: genericity.
-/

open Complex Filter Polynomial
open PlanarPolygon (cr chordAt Pierces LinkCrosses CellCross wedge angle)
open scoped Real Topology

namespace FareySet

namespace Developing

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  {B : BaseFace T}

/-- The developing vectors depend continuously on complex parameters. -/
theorem continuous_vec (c : C) : Continuous fun x : ι → ℂ => vec B x c := by
  let X : ι → C(ι → ℂ, ℂ) := fun i => ⟨fun x => x i, continuous_apply i⟩
  have e : (fun x : ι → ℂ => vec B x c) = fun x => ((vec B X c).1 x, (vec B X c).2 x) := by
    funext x
    exact (map_vec B ((Pi.evalRingHom (fun _ : ι → ℂ => ℂ) x).comp
      ContinuousMap.coeFnRingHom) X c).symm
  rw [e]
  exact (map_continuous _).prodMk (map_continuous _)

/-- Along the segment from `x₀` to the parameters `1` the determinants of developing vectors are
polynomials. -/
theorem exists_polynomial (x₀ : ι → ℂ) (a b : C) :
    ∃ P : ℂ[X], ∀ t : ℂ, P.eval t =
      hdet (vec B (fun i => x₀ i + t * (1 - x₀ i)) a) (vec B (fun i => x₀ i + t * (1 - x₀ i)) b) := by
  refine ⟨hdet (vec B (fun i => Polynomial.C (x₀ i) + X * Polynomial.C (1 - x₀ i)) a)
    (vec B (fun i => Polynomial.C (x₀ i) + X * Polynomial.C (1 - x₀ i)) b), fun t => ?_⟩
  have e : ∀ c : C, vec B (fun i => x₀ i + t * (1 - x₀ i)) c =
      (Polynomial.eval t (vec B (fun i => Polynomial.C (x₀ i) + X * Polynomial.C (1 - x₀ i)) c).1,
        Polynomial.eval t
          (vec B (fun i => Polynomial.C (x₀ i) + X * Polynomial.C (1 - x₀ i)) c).2) := by
    intro c
    have := map_vec B (evalRingHom t)
      (fun i => Polynomial.C (x₀ i) + X * Polynomial.C (1 - x₀ i)) c
    simp only [coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X] at this
    exact this.symm
  simp only [e, hdet, eval_sub, eval_mul]

/-- Two developing families for the same parameters have the same determinants up to a factor
for each cusp and a common one. -/
theorem exists_hdet_eq {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) {Z Z' : C → ℂ × ℂ}
    (hZ : IsDeveloping T x Z) (hZ' : IsDeveloping T x Z') :
    ∃ (μ : ℂ) (l : C → ℂ), μ ≠ 0 ∧ (∀ c, l c ≠ 0) ∧
      ∀ a b, hdet (Z' a) (Z' b) = μ * l a * l b * hdet (Z a) (Z b) := by
  obtain ⟨B⟩ := nonempty_baseFace T
  obtain ⟨m₁, m₂, hm, h⟩ := exists_linear_eq (B := B) hx hZ
  obtain ⟨n₁, n₂, hn, h'⟩ := exists_linear_eq (B := B) hx hZ'
  choose l hl e using h
  choose l' hl' e' using h'
  have key : ∀ (u v p q : ℂ × ℂ), hdet (u.1 • p + u.2 • q) (v.1 • p + v.2 • q) =
      hdet p q * hdet u v := fun u v p q => by
    simp only [hdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have sc : ∀ (s t : ℂ) (u v : ℂ × ℂ), hdet (s • u) (t • v) = s * t * hdet u v := fun s t u v => by
    simp only [hdet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨hdet n₁ n₂ / hdet m₁ m₂, fun c => l c / l' c, div_ne_zero hn hm,
    fun c => div_ne_zero (hl c) (hl' c), fun a b => ?_⟩
  have e1 := key (vec B x a) (vec B x b) m₁ m₂
  have e2 := key (vec B x a) (vec B x b) n₁ n₂
  rw [e, e, sc] at e1
  rw [e', e', sc] at e2
  have := hl' a
  have := hl' b
  field_simp
  linear_combination (hdet m₁ m₂) * e2 - (hdet n₁ n₂) * e1

section Compare

variable {Z Z' : C → ℂ × ℂ} {μ : ℂ} {l : C → ℂ} (hμ : μ ≠ 0) (hl : ∀ c, l c ≠ 0)
  (h : ∀ a b, hdet (Z' a) (Z' b) = μ * l a * l b * hdet (Z a) (Z b))

include hμ hl h

omit [CircularOrder C] in
/-- Cross-ratios are the same for the two families. -/
theorem cr_eq (p q a b : C) : cr (Z' p) (Z' q) (Z' a) (Z' b) = cr (Z p) (Z q) (Z a) (Z b) := by
  simp only [cr, h]
  rw [show μ * l p * l a * hdet (Z p) (Z a) * (μ * l q * l b * hdet (Z q) (Z b)) =
      (μ * μ * l p * l q * l a * l b) * (hdet (Z p) (Z a) * hdet (Z q) (Z b)) by ring,
    show μ * l p * l b * hdet (Z p) (Z b) * (μ * l q * l a * hdet (Z q) (Z a)) =
      (μ * μ * l p * l q * l a * l b) * (hdet (Z p) (Z b) * hdet (Z q) (Z a)) by ring,
    mul_div_mul_left _ _ (by simp [hμ, hl])]

omit [CircularOrder C] in
/-- Piercing is the same for the two families. -/
theorem pierces_iff (p q a b c : C) :
    Pierces (Z' p) (Z' q) (Z' a) (Z' b) (Z' c) ↔ Pierces (Z p) (Z q) (Z a) (Z b) (Z c) := by
  simp only [Pierces, cr_eq hμ hl h]

omit [CircularOrder C] in
/-- The links differ by a similarity. -/
theorem chordAt_eq (v a b : C) :
    chordAt (Z' v) (Z' a) (Z' b) = (μ * l v ^ 2)⁻¹ * chordAt (Z v) (Z a) (Z b) := by
  simp only [chordAt, h]
  rw [show μ * l v * l a * hdet (Z v) (Z a) * (μ * l v * l b * hdet (Z v) (Z b)) =
      (μ * l a * l b) * ((μ * l v ^ 2) * (hdet (Z v) (Z a) * hdet (Z v) (Z b))) by ring,
    mul_div_mul_left _ _ (by simp [hμ, hl]), ← div_div, div_eq_mul_inv _ (μ * l v ^ 2)]
  ring

omit [CircularOrder C] in
/-- Angles in the links are the same for the two families. -/
theorem angle_eq (v a b c d : C) :
    angle (chordAt (Z' v) (Z' a) (Z' b)) (chordAt (Z' v) (Z' c) (Z' d)) =
      angle (chordAt (Z v) (Z a) (Z b)) (chordAt (Z v) (Z c) (Z d)) := by
  rw [angle, angle, chordAt_eq hμ hl h, chordAt_eq hμ hl h,
    mul_div_mul_left _ _ (by simp [hμ, hl])]

omit [CircularOrder C] in
/-- Crossing in a link is the same for the two families. -/
theorem linkCrosses_iff (v a b c d : C) :
    LinkCrosses (Z' v) (Z' a) (Z' b) (Z' c) (Z' d) ↔
      LinkCrosses (Z v) (Z a) (Z b) (Z c) (Z d) := by
  have hw : ∀ u w : ℂ, wedge ((μ * l v ^ 2)⁻¹ * u) ((μ * l v ^ 2)⁻¹ * w) =
      normSq (μ * l v ^ 2)⁻¹ * wedge u w := fun u w => by
    simp only [wedge, normSq_apply, mul_re, mul_im]
    ring
  have hpos : 0 < normSq (μ * l v ^ 2)⁻¹ := normSq_pos.mpr (by simp [hμ, hl])
  simp only [LinkCrosses, CellCross, chordAt_eq hμ hl h, hw, mul_pos_iff_of_pos_left hpos,
    mul_neg_iff, hpos, hpos.not_gt, false_and, or_false, true_and]

end Compare

/-- A developing family moved by the group is developing. -/
theorem isDeveloping_comp_smul {R : Type*} [CommRing R] {x : ι → R} {Z : C → R × R}
    (hZ : IsDeveloping T x Z) (g : G) : IsDeveloping T x fun c => Z (g • c) := by
  have := T.isFareyAction
  refine ⟨fun a b he => hZ.1 _ _ ((T.isEdge_smul_iff g).mpr he), fun v₁ v₂ v₃ v₄ i hsq hi => ?_⟩
  obtain ⟨q1, q2, e12, e23, e34, e41, e24⟩ := hsq
  refine hZ.2 _ _ _ _ i ⟨(sbtw_smul_iff g).mpr q1, (sbtw_smul_iff g).mpr q2,
    (T.isEdge_smul_iff g).mpr e12, (T.isEdge_smul_iff g).mpr e23, (T.isEdge_smul_iff g).mpr e34,
    (T.isEdge_smul_iff g).mpr e41, (T.isEdge_smul_iff g).mpr e24⟩ ?_
  rw [← hi, ← T.label_smul g s(v₂, v₄)]
  rfl

/-- For the parameters `1` two edges without a common end have a cross-ratio that is not a
negative real number. -/
theorem arg_cr_one_ne_pi {a b c d : C} (h1 : T.IsEdge s(a, b)) (h2 : T.IsEdge s(c, d))
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    hdet (vec B (fun _ => (1 : ℂ)) a) (vec B (fun _ => (1 : ℂ)) d) *
        hdet (vec B (fun _ => (1 : ℂ)) b) (vec B (fun _ => (1 : ℂ)) c) ≠ 0 ∧
      arg (cr (vec B (fun _ => (1 : ℂ)) a) (vec B (fun _ => (1 : ℂ)) b)
        (vec B (fun _ => (1 : ℂ)) c) (vec B (fun _ => (1 : ℂ)) d)) ≠ π := by
  have h := cross_mul_pos (B := B) (x := fun _ => (1 : ℝ)) (fun _ => one_pos) h1 h2 hac had hbc hbd
  have e : ∀ u : C, vec B (fun _ => (1 : ℂ)) u =
      (((vec B (fun _ => (1 : ℝ)) u).1 : ℂ), ((vec B (fun _ => (1 : ℝ)) u).2 : ℂ)) := fun u => by
    have := map_vec B Complex.ofRealHom (fun _ => (1 : ℝ)) u
    simp only [ofRealHom_eq_coe, ofReal_one] at this
    exact this.symm
  set r : C → ℝ × ℝ := vec B (fun _ => (1 : ℝ))
  have e' : ∀ u w : C, hdet (vec B (fun _ => (1 : ℂ)) u) (vec B (fun _ => (1 : ℂ)) w) =
      ((hdet (r u) (r w) : ℝ) : ℂ) := fun u w => by
    simp only [e, hdet]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [e', e', ← ofReal_mul, ofReal_ne_zero]
    intro h0
    rw [h0, mul_zero] at h
    exact lt_irrefl 0 h
  · simp only [cr, e', ← ofReal_mul, ← ofReal_div]
    rw [arg_ofReal_of_nonneg]
    · exact Real.pi_ne_zero.symm
    · rcases mul_pos_iff.mp h with ⟨s, t⟩ | ⟨s, t⟩
      · exact (div_pos s t).le
      · exact (div_pos_of_neg_of_neg s t).le

/-- **Genericity.**  Arbitrarily near `x₀` there are parameters, none of them a negative real
number, at which finitely many pairs of edges without a common end have cross-ratios that are
not negative real numbers. -/
theorem frequently_generic [Finite ι] {x₀ : ι → ℂ}
    (s : Finset (C × C × C × C))
    (hs : ∀ q ∈ s, T.IsEdge s(q.1, q.2.1) ∧ T.IsEdge s(q.2.2.1, q.2.2.2) ∧ q.1 ≠ q.2.2.1 ∧
      q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2)
    (h0 : ∀ q ∈ s, hdet (vec B x₀ q.1) (vec B x₀ q.2.2.2) *
      hdet (vec B x₀ q.2.1) (vec B x₀ q.2.2.1) ≠ 0) :
    ∃ᶠ x in 𝓝 x₀, (∀ i, arg (x i) ≠ π) ∧
      ∀ q ∈ s, arg (cr (vec B x q.1) (vec B x q.2.1) (vec B x q.2.2.1) (vec B x q.2.2.2)) ≠ π := by
  classical
  have := Fintype.ofFinite ι
  choose P hP using fun a b => exists_polynomial (B := B) x₀ a b
  let line : ℂ → ι → ℂ := fun t i => x₀ i + t * (1 - x₀ i)
  have l0 : line 0 = x₀ := by funext i; simp [line]
  have l1 : line 1 = fun _ => (1 : ℂ) := by funext i; simp [line]
  let N : ι ⊕ (C × C × C × C) → ℂ[X] := Sum.elim
    (fun i => Polynomial.C (x₀ i) + X * Polynomial.C (1 - x₀ i))
    (fun q => P q.1 q.2.2.1 * P q.2.1 q.2.2.2)
  let D : ι ⊕ (C × C × C × C) → ℂ[X] := Sum.elim (fun _ => 1)
    (fun q => P q.1 q.2.2.2 * P q.2.1 q.2.2.1)
  have hval : ∀ (t : ℂ) (q : C × C × C × C),
      (N (Sum.inr q)).eval t / (D (Sum.inr q)).eval t = cr (vec B (line t) q.1)
        (vec B (line t) q.2.1) (vec B (line t) q.2.2.1) (vec B (line t) q.2.2.2) := fun t q => by
    simp only [N, D, Sum.elim_inr, eval_mul, hP, cr, line]
  have key := PlanarPolygon.frequently_arg_ne_pi (Finset.univ.disjSum s) N D ?_ ?_ ?_
  · have hl : Tendsto line (𝓝 0) (𝓝 x₀) := l0 ▸ (continuous_pi fun i =>
      continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    refine hl.frequently (key.mono fun t ht => ⟨fun i => ?_, fun q hq => ?_⟩)
    · simpa [N, D, line] using ht (Sum.inl i) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ i))
    · rw [← hval]
      exact ht (Sum.inr q) (Finset.inr_mem_disjSum.mpr hq)
  · rintro (i | q) hk
    · simp [D]
    · have := h0 q (Finset.inr_mem_disjSum.mp hk)
      simpa [D, hP, line] using this
  · rintro (i | q) hk
    · simp [D]
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs q (Finset.inr_mem_disjSum.mp hk)
      have := (arg_cr_one_ne_pi (B := B) h1 h2 h3 h4 h5 h6).1
      simpa [D, hP] using this
  · rintro (i | q) hk
    · simp [N, D, Real.pi_ne_zero.symm]
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs q (Finset.inr_mem_disjSum.mp hk)
      rw [hval, l1]
      exact (arg_cr_one_ne_pi (B := B) h1 h2 h3 h4 h5 h6).2

end Developing

end FareySet
