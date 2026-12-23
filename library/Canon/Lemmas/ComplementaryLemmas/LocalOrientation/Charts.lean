import Canon.Lemmas.Manifold.LocalCycleAffine

/-!
# The local class of an oriented frame in two charts

Let `e` and `e'` be two charts of a space `X` at a point `x`, with values in real normed spaces of
dimension `n`, whose change of coordinates is differentiable at `e x` with the invertible derivative
`L`.  An affine simplex around `e x` and an affine simplex around `e' x` give homologous singular
simplices of `X` relative to the complement of `x` if `L` carries the orientation of the first frame
of edge vectors to the orientation of the second.
-/

universe u

open CategoryTheory Module AlgebraicTopology Manifold Filter
open scoped Topology

noncomputable section

namespace ComplementaryLemmas

variable {X : Type u} [TopologicalSpace X] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ}

/-- The points of an affine simplex stay within a bounded distance of a given point. -/
theorem exists_norm_affine_sub_le (a : Fin (n + 1) → E) (p : E) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : stdSimplex ℝ (Fin (n + 1)), ‖SingularSimplex.affine a t - p‖ ≤ R := by
  refine ⟨∑ k, ‖a k - p‖ + 1, by positivity, fun t => ?_⟩
  rw [affine_sub_const_eq_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (le_add_of_nonneg_right zero_le_one))
  rw [norm_smul, Real.norm_of_nonneg (stdSimplex.zero_le t k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (stdSimplex.le_one t k)

/-- The boundary of an affine simplex whose edge vectors form a basis avoids the inner points of the
simplex. -/
theorem affine_ne_of_exists_eq_zero {a : Fin (n + 1) → E} {b : Basis (Fin n) ℝ E}
    (hb : ∀ i, b i = a i.succ - a 0) {t₀ : stdSimplex ℝ (Fin (n + 1))} (ht₀ : ∀ k, 0 < t₀ k)
    {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∃ i, t i = 0) :
    SingularSimplex.affine a t ≠ SingularSimplex.affine a t₀ := by
  obtain ⟨i, hi⟩ := ht
  intro h
  have hli : LinearIndependent ℝ fun j : Fin n => a j.succ - a 0 := by
    rw [← funext hb]
    exact b.linearIndependent
  exact (ht₀ i).ne (hi.symm.trans (eq_of_affine_eq_of_linearIndependent hli h i))

omit [NormedSpace ℝ E] in
/-- If `v` and `w` are within the distance `ε ‖u‖` of each other, where `‖u‖ ≤ N ‖v‖` and `ε N < 1`,
then a point of the segment from `w` to `v` vanishes only for `u = 0`. -/
theorem eq_zero_of_segment_eq_zero {u : E} {v w : E'} {ε N r : ℝ} (hε : 0 ≤ ε) (hN : ‖u‖ ≤ N * ‖v‖)
    (hεN : ε * N < 1) (h : ‖w - v‖ ≤ ε * ‖u‖) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h0 : (1 - r) • w + r • v = 0) : u = 0 := by
  have h1 : v = -((1 - r) • (w - v)) := by
    rw [eq_neg_iff_add_eq_zero, ← h0]
    module
  have h2 : ‖v‖ ≤ ε * ‖u‖ := by
    rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h
  have h3 : ‖v‖ ≤ ε * N * ‖v‖ := by
    rw [mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left hN hε)
  have h4 : ‖v‖ = 0 := le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v)
  rw [h4, mul_zero] at hN
  exact norm_le_zero_iff.1 hN

/-- **Simplices of equal orientation in two charts are homologous.**  Let the change of coordinates
from the chart `e` to the chart `e'` have the invertible derivative `L` at the point `e x`.  The
affine simplex with the vertices `a` around `e x`, read through `e`, and the affine simplex with the
vertices `a'` around `e' x`, read through `e'`, are homologous relative to the complement of `x` if
`L` carries the orientation of the frame `a 1 - a 0, …, a n - a 0` to that of `a' 1 - a' 0, …`. -/
theorem homologousRel_affineSimplexOn_charts [FiniteDimensional ℝ E']
    (e : OpenPartialHomeomorph X E) (e' : OpenPartialHomeomorph X E') {x : X} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (L : E ≃L[ℝ] E')
    (hL : HasFDerivAt (fun q => e' (e.symm q)) (L : E →L[ℝ] E') (e x))
    {a : Fin (n + 1) → E} {a' : Fin (n + 1) → E'}
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ e.target)
    (ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a' t ∈ e'.target)
    {t₀ t₀' : stdSimplex ℝ (Fin (n + 1))} (ht₀ : ∀ k, 0 < t₀ k) (ht₀' : ∀ k, 0 < t₀' k)
    (h₀ : SingularSimplex.affine a t₀ = e x) (h₀' : SingularSimplex.affine a' t₀' = e' x)
    {b : Basis (Fin n) ℝ E} {b' : Basis (Fin n) ℝ E'} (hb : ∀ i, b i = a i.succ - a 0)
    (hb' : ∀ i, b' i = a' i.succ - a' 0)
    (hor : (b.map L.toLinearEquiv).orientation = b'.orientation) :
    HomologousRel {x}ᶜ (Finsupp.single (affineSimplexOn e.continuousOn_symm a ha) (1 : ℤ))
      (Finsupp.single (affineSimplexOn e'.continuousOn_symm a' ha') 1) := by
  set p := e x with hp
  have hsymm : e.symm p = x := e.left_inv hx
  have hxp : e' (e.symm p) = e' x := by rw [hsymm]
  obtain ⟨R, hR0, hR⟩ := exists_norm_affine_sub_le a p
  have hbd : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) →
      SingularSimplex.affine a t - p ≠ 0 := fun t ht =>
    sub_ne_zero.2 (h₀ ▸ affine_ne_of_exists_eq_zero hb ht₀ ht)
  -- the derivative controls the change of coordinates near `p`
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ v : E, ‖v‖ ≤ N * ‖L v‖ :=
    ⟨‖(L.symm : E' →L[ℝ] E)‖, norm_nonneg _, fun v => by
      simpa using (L.symm : E' →L[ℝ] E).le_opNorm (L v)⟩
  obtain ⟨ε, hε0, hεN⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * N < 1 :=
    ⟨1 / (N + 1), by positivity, by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith⟩
  have hnear : ∀ᶠ q in 𝓝 p, (‖e' (e.symm q) - e' x - L (q - p)‖ ≤ ε * ‖q - p‖ ∧
      e.symm q ∈ e'.source) ∧ q ∈ e.target := by
    refine ((?_ : ∀ᶠ q in 𝓝 p, _).and ?_).and (e.open_target.mem_nhds (e.map_source hx))
    · have h := hL.isLittleO.def hε0
      rwa [hxp] at h
    · exact (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
        (e'.open_source.mem_nhds (by rwa [hsymm]))
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 (e'.open_target.mem_nhds (e'.map_source hx'))
  -- a scale `s` at which all this applies to the simplex
  obtain ⟨s, hs0, hs1, hsδ, hsρ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * R < δ ∧
      s * ((‖(L : E →L[ℝ] E')‖ + ε) * R) < ρ := by
    have h (C r : ℝ) (hr : 0 < r) : ∀ᶠ s : ℝ in 𝓝[>] 0, s * C < r :=
      ((continuous_mul_const C).tendsto' 0 0 (zero_mul C)).eventually_lt_const hr |>.filter_mono
        nhdsWithin_le_nhds
    obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, hs0⟩ := (((h 1 1 one_pos).and (h R δ hδ)).and
      (h ((‖(L : E →L[ℝ] E')‖ + ε) * R) ρ hρ)).and self_mem_nhdsWithin |>.exists
    exact ⟨s, hs0, by simpa using h1.le, h2, h3⟩
  have hnear' (t : stdSimplex ℝ (Fin (n + 1))) :=
    hδp (y := p + s • (SingularSimplex.affine a t - p)) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
      exact (mul_le_mul_of_nonneg_left (hR t) hs0.le).trans_lt hsδ)
  have hrem (t : stdSimplex ℝ (Fin (n + 1))) :
      ‖e' (e.symm (p + s • (SingularSimplex.affine a t - p))) - e' x -
        L (s • (SingularSimplex.affine a t - p))‖ ≤ ε * ‖s • (SingularSimplex.affine a t - p)‖ := by
    have h := (hnear' t).1.1
    rwa [add_sub_cancel_left] at h
  -- the simplex shrinks towards `p` by the factor `s`
  have has : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (fun k => p + s • (a k - p)) t ∈ e.target := fun t => by
    have h := affine_add_smul_map_sub a p LinearMap.id p s t
    simp only [LinearMap.id_apply] at h
    rw [h]
    exact (hnear' t).2
  have step₁ := homologousRel_affineSimplexOn_shrink e.continuousOn_symm (x := x) (p := p)
    (fun q hq hqx => by rw [← e.right_inv hq, hqx]) a ha
    (by rw [← funext hb]; exact b.linearIndependent) t₀ ht₀ h₀ hs0 hs1 has
  -- in the second chart it moves straight to the affine simplex of the derivative
  let G : stdSimplex ℝ (Fin (n + 1)) → E' := fun t =>
    e' (e.symm (p + s • (SingularSimplex.affine a t - p)))
  have hG : Continuous G := e'.continuousOn.comp_continuous
    (e.continuousOn_symm.comp_continuous (by fun_prop) fun t => (hnear' t).2)
    fun t => (hnear' t).1.2
  have htgt (q : stdSimplex ℝ (Fin (n + 1)) × unitInterval) : (1 - (q.2 : ℝ)) • G q.1 +
      (q.2 : ℝ) • (e' x + L (s • (SingularSimplex.affine a q.1 - p))) ∈ e'.target := by
    refine hρt ?_
    have h1 : ‖s • (SingularSimplex.affine a q.1 - p)‖ ≤ s * R := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact mul_le_mul_of_nonneg_left (hR q.1) hs0.le
    have h2 : ‖(1 - (q.2 : ℝ)) • (G q.1 - e' x - L (s • (SingularSimplex.affine a q.1 - p)))‖ ≤
        ε * (s * R) := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 q.2.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [q.2.2.1])).trans
        ((hrem q.1).trans (mul_le_mul_of_nonneg_left h1 hε0.le))
    have h3 : ‖L (s • (SingularSimplex.affine a q.1 - p))‖ ≤ ‖(L : E →L[ℝ] E')‖ * (s * R) :=
      ((L : E →L[ℝ] E').le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    rw [Metric.mem_ball, dist_eq_norm]
    calc _ = ‖(1 - (q.2 : ℝ)) • (G q.1 - e' x - L (s • (SingularSimplex.affine a q.1 - p))) +
          L (s • (SingularSimplex.affine a q.1 - p))‖ := by congr 1; module
      _ ≤ ε * (s * R) + ‖(L : E →L[ℝ] E')‖ * (s * R) := (norm_add_le _ _).trans (add_le_add h2 h3)
      _ = s * ((‖(L : E →L[ℝ] E')‖ + ε) * R) := by ring
      _ < ρ := hsρ
  let H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, X) :=
    ⟨fun q => e'.symm ((1 - (q.2 : ℝ)) • G q.1 +
      (q.2 : ℝ) • (e' x + L (s • (SingularSimplex.affine a q.1 - p)))),
      e'.continuousOn_symm.comp_continuous (by fun_prop) htgt⟩
  have hH (t : stdSimplex ℝ (Fin (n + 1))) (ht : ∃ i, t i = 0) (r : unitInterval) :
      H (t, r) ∈ ({x}ᶜ : Set X) := by
    intro hr
    have h1 : (1 - (r : ℝ)) • G t + (r : ℝ) • (e' x + L (s • (SingularSimplex.affine a t - p))) =
        e' x := by
      rw [← e'.right_inv (htgt (t, r))]
      exact congrArg e' hr
    have h2 := eq_zero_of_segment_eq_zero (w := G t - e' x)
      (v := L (s • (SingularSimplex.affine a t - p))) hε0.le (hN _) hεN (hrem t) r.2.1 r.2.2 (by
        rw [← sub_eq_zero.2 h1]
        module)
    exact hbd t ht ((smul_eq_zero.1 h2).resolve_left hs0.ne')
  let c : Fin (n + 1) → E' := fun k => e' x + s • L (a k - p)
  have hc (t : stdSimplex ℝ (Fin (n + 1))) : SingularSimplex.affine c t =
      e' x + L (s • (SingularSimplex.affine a t - p)) :=
    (affine_add_smul_map_sub a p ((L : E →L[ℝ] E') : E →ₗ[ℝ] E') (e' x) s t).trans
      (by rw [map_smul]; rfl)
  have hct (t : stdSimplex ℝ (Fin (n + 1))) : SingularSimplex.affine c t ∈ e'.target := by
    have h := htgt (t, 1)
    rwa [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul, ← hc] at h
  have step₂ : HomologousRel {x}ᶜ
      (Finsupp.single (affineSimplexOn e.continuousOn_symm (fun k => p + s • (a k - p)) has) 1)
      (Finsupp.single (affineSimplexOn e'.continuousOn_symm c hct) 1) := by
    refine homologousRel_single_ofMap_of_homotopy _ H hH (fun t => ?_) fun t => ?_
    · have h := affine_add_smul_map_sub a p LinearMap.id p s t
      simp only [LinearMap.id_apply] at h
      change e.symm (SingularSimplex.affine (fun k => p + s • (a k - p)) t) =
        e'.symm ((1 - ((0 : unitInterval) : ℝ)) • G t + ((0 : unitInterval) : ℝ) • _)
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, h]
      exact (e'.left_inv (hnear' t).1.2).symm
    · change e'.symm (SingularSimplex.affine c t) =
        e'.symm ((1 - ((1 : unitInterval) : ℝ)) • G t + ((1 : unitInterval) : ℝ) • _)
      rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul, hc]
  -- the frame of this simplex has the orientation of the frame of the second one
  have hcb (i : Fin n) : (b.map L.toLinearEquiv).unitsSMul (fun _ => Units.mk0 s hs0.ne') i =
      c i.succ - c 0 := by
    rw [Basis.unitsSMul_apply, Basis.map_apply, hb, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
      sub_sub_sub_cancel_right]
    rfl
  have hco : ((b.map L.toLinearEquiv).unitsSMul fun _ => Units.mk0 s hs0.ne').orientation =
      b'.orientation := by
    rw [Basis.orientation_unitsSMul, ← hor]
    refine Module.Ray.units_smul_of_pos _ ?_ _
    simp only [Finset.prod_const, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
    positivity
  refine step₁.trans (step₂.trans ((homologousRel_affineSimplexOn e'.continuousOn_symm
    (e'.open_target.mem_nhds (e'.map_source hx')) (fun q hq hqx => by rw [← e'.right_inv hq, hqx])
    c a' hct ha' t₀ t₀' ht₀ ht₀' ?_ h₀' _ b' hcb hb').1 hco))
  rw [hc, h₀, sub_self, smul_zero, map_zero, add_zero]

end ComplementaryLemmas
