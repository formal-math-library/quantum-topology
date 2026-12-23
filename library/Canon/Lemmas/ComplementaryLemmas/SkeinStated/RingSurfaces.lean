import Canon.Lemmas.ComplementaryLemmas.SkeinStated.AnnulusTwist

/-!
# Annuli with edges on both circles, and the full twist

Two marked surfaces on the annulus `S¹ × [0,1]` that have edges on both boundary circles.  The full
twist of the annulus is homotopic to the identity, but not by a homotopy that respects the edges of
these surfaces:

* `ringTwo` has a short edge round the point `1` of the inner circle, and an edge on the outer
  circle that covers everything but a neighbourhood of the point `1`.  No homotopy from the identity
  to the twist keeps both the inner edge and the part of the boundary off the outer edge
  (`ringTwo_not_homotopic`).
* `ringThree` has a short edge round the point `1` of each circle, and a third one round the point
  `-1` of the outer circle.  No map `f` is homotopic to the identity both by itself and after the
  twist, by homotopies that keep the first two edges (`ringThree_not_homotopic`).
-/

noncomputable section

open Set unitInterval

namespace ComplementaryLemmas.AnnulusTwist

open AnnulusPunctures (Ann annModel mem_boundary_iff)

/-- The arc of the circle `S¹ × {c}` of the angles between `θ - w / 2` and `θ + w / 2`. -/
def arcEdge (θ w : ℝ) (c : Icc (0 : ℝ) 1) : C(I, Ann) where
  toFun t := (Circle.exp (θ + w * (t - 1 / 2)), c)

theorem arcEdge_apply (θ w : ℝ) (c : Icc (0 : ℝ) 1) (t : I) :
    arcEdge θ w c t = (Circle.exp (θ + w * (t - 1 / 2)), c) := rfl

/-- An arc shorter than the whole circle does not meet itself. -/
theorem arcEdge_injective (θ : ℝ) {w : ℝ} (c : Icc (0 : ℝ) 1) (h0 : 0 < w)
    (hw : w < 2 * Real.pi) : Function.Injective (arcEdge θ w c) := by
  intro s t h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  have hs := s.2
  have ht := t.2
  have hst : w * (s - t : ℝ) = m * (2 * Real.pi) := by linarith
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |(s - t : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have h3 := congrArg abs hst
    rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos Real.two_pi_pos] at h3
    nlinarith [Real.two_pi_pos]
  rw [hm0, Int.cast_zero, zero_mul] at hst
  exact Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 hst).resolve_left h0.ne'))

/-- The points of a short arc round the point `1` have positive real part. -/
theorem re_pos_of_mem_range {c : Icc (0 : ℝ) 1} {p : Ann} (hp : p ∈ range (arcEdge 0 1 c)) :
    0 < (p.1 : ℂ).re := by
  obtain ⟨t, rfl⟩ := hp
  rw [arcEdge_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have ht := t.2
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, Real.one_le_pi_div_two], by linarith [ht.2, Real.one_le_pi_div_two]⟩

/-- The points of a short arc round the point `-1` have negative real part. -/
theorem re_neg_of_mem_range {c : Icc (0 : ℝ) 1} {p : Ann}
    (hp : p ∈ range (arcEdge Real.pi 1 c)) : (p.1 : ℂ).re < 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [arcEdge_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have ht := t.2
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1, Real.one_le_pi_div_two])
    (by linarith [ht.2, Real.one_le_pi_div_two])

/-- The middle of a short arc round the point `1`. -/
theorem one_mem_range (c : Icc (0 : ℝ) 1) : ((1, c) : Ann) ∈ range (arcEdge 0 1 c) :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩, by simp [arcEdge_apply]⟩

/-- Two thirds of a circle, round the point `-1`, contain all points with real part at most `0`. -/
theorem mem_range_of_re_nonpos {z : Circle} (c : Icc (0 : ℝ) 1) (hz : (z : ℂ).re ≤ 0) :
    ((z, c) : Ann) ∈ range (arcEdge Real.pi (4 * Real.pi / 3) c) := by
  have h := abs_le.1
    (Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (-(z : ℂ)).re by simpa using hz))
  have hπ := Real.pi_pos
  refine ⟨⟨Complex.arg (-z) / (4 * Real.pi / 3) + 1 / 2, ?_, ?_⟩, Prod.ext (Circle.ext ?_) rfl⟩
  · have := (le_div_iff₀ (show 0 < 4 * Real.pi / 3 by positivity)).2
      (show -(1 / 2) * (4 * Real.pi / 3) ≤ Complex.arg (-z) by linarith [h.1])
    linarith
  · have := (div_le_iff₀ (show 0 < 4 * Real.pi / 3 by positivity)).2
      (show Complex.arg (-z) ≤ 1 / 2 * (4 * Real.pi / 3) by linarith [h.2])
    linarith
  · rw [arcEdge_apply, Circle.coe_exp]
    have h1 : Real.pi + 4 * Real.pi / 3 *
        (Complex.arg (-z) / (4 * Real.pi / 3) + 1 / 2 - 1 / 2) = Real.pi + Complex.arg (-z) := by
      field_simp
      ring
    have h2 := Complex.norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h2
    simp only [h1, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h2]
    simp

/-- Two thirds of a circle, round the point `-1`, do not contain the point `1`. -/
theorem one_notMem_range (c : Icc (0 : ℝ) 1) :
    ((1, c) : Ann) ∉ range (arcEdge Real.pi (4 * Real.pi / 3) c) := by
  rintro ⟨t, ht⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst ht)
  have ht := t.2
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < m := by
    by_contra h
    nlinarith [ht.1]
  have h2 : (m : ℝ) < 1 := by
    by_contra h
    nlinarith [ht.2]
  norm_cast at h1 h2
  lia

/-- The annulus with two edges: a short arc round the point `1` of the inner circle, and the arc of
the outer circle of the angles between `π / 3` and `5π / 3`. -/
def ringTwo : ArcMarkedSurface annModel Ann where
  Edge := Bool
  edge b := cond b (arcEdge Real.pi (4 * Real.pi / 3) 1) (arcEdge 0 1 0)
  injective := by
    rintro ⟨b, s⟩ ⟨b', t⟩ h
    have h2 := congrArg (fun p : Ann => (p.2 : ℝ)) h
    have hπ := Real.one_le_pi_div_two
    cases b <;> cases b' <;> simp [arcEdge_apply] at h2
    · exact Prod.ext rfl (arcEdge_injective 0 0 one_pos (by linarith) h)
    · exact Prod.ext rfl (arcEdge_injective Real.pi 1 (by linarith) (by linarith) h)
  edge_mem b t := (mem_boundary_iff _).2 (by cases b <;> simp [arcEdge_apply])
  finrank_eq := by simp
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The annulus with three edges: short arcs round the point `1` of the inner circle, round the
point `1` of the outer circle and round the point `-1` of the outer circle. -/
def ringThree : ArcMarkedSurface annModel Ann where
  Edge := Fin 3
  edge := ![arcEdge 0 1 0, arcEdge 0 1 1, arcEdge Real.pi 1 1]
  injective := by
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    have hπ := Real.one_le_pi_div_two
    have h2 := congrArg (fun p : Ann => (p.2 : ℝ)) h
    have hne (s t : I) : arcEdge 0 1 1 s ≠ arcEdge Real.pi 1 1 t := fun h =>
      lt_asymm (re_pos_of_mem_range ⟨s, rfl⟩) (h ▸ re_neg_of_mem_range ⟨t, rfl⟩)
    fin_cases a <;> fin_cases b <;> simp [arcEdge_apply] at h2
    · exact Prod.ext rfl (arcEdge_injective 0 0 one_pos (by linarith) h)
    · exact Prod.ext rfl (arcEdge_injective 0 1 one_pos (by linarith) h)
    · exact (hne s t h).elim
    · exact (hne t s h.symm).elim
    · exact Prod.ext rfl (arcEdge_injective Real.pi 1 one_pos (by linarith) h)
  edge_mem a t := (mem_boundary_iff _).2 (by fin_cases a <;> simp [arcEdge_apply])
  finrank_eq := by simp
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The full twist of the annulus with the edges `ringTwo` cannot be undone by a homotopy that keeps
the inner edge and the part of the boundary off the outer edge. -/
theorem ringTwo_not_homotopic : ¬ ∃ K : C(I × Ann, Ann), (∀ p, K (0, p) = p) ∧
    (∀ p, K (1, p) = twist p) ∧ ∀ t,
      (∀ s, K (t, ringTwo.edge false s) ∈ range (ringTwo.edge false)) ∧
      ∀ x ∈ annModel.boundary Ann \ range (ringTwo.edge true),
        K (t, x) ∈ annModel.boundary Ann \ range (ringTwo.edge true) := by
  rintro ⟨K, h0, h1, h⟩
  refine not_forall_re_pos K h0 h1 fun t => ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := one_mem_range 0
    exact re_pos_of_mem_range (hs ▸ (h t).1 s)
  · have hb (t : I) := (h t).2 (1, 1) ⟨(mem_boundary_iff _).2 (Or.inr rfl), one_notMem_range 1⟩
    have ht : (K (t, (1, 1))).2 = 1 := by
      have := AnnulusPunctures.height_eq_of_isPreconnected
        (isPreconnected_range (f := fun t : I => K (t, (1, 1))) (by fun_prop))
        (range_subset_iff.2 fun t => (hb t).1) ⟨t, rfl⟩ ⟨0, rfl⟩
      simpa only [h0] using this
    by_contra hle
    exact (hb t).2 ((Prod.ext rfl ht : K (t, (1, 1)) = ((K (t, (1, 1))).1, 1)) ▸
      mem_range_of_re_nonpos 1 (not_lt.1 hle))

/-- No map `f` of the annulus is homotopic to the identity both by itself and after the full twist,
by homotopies that keep the first two edges of `ringThree`. -/
theorem ringThree_not_homotopic (f : C(Ann, Ann)) : ¬ ∃ K K' : C(I × Ann, Ann),
    (∀ p, K (0, p) = p) ∧ (∀ p, K (1, p) = f p) ∧
    (∀ p, K' (0, p) = p) ∧ (∀ p, K' (1, p) = f (twist p)) ∧ ∀ t, ∀ a ∈ ({0, 1} : Set (Fin 3)), ∀ s,
      K (t, ringThree.edge a s) ∈ range (ringThree.edge a) ∧
      K' (t, ringThree.edge a s) ∈ range (ringThree.edge a) := by
  rintro ⟨K, K', h0, h1, h0', h1', h⟩
  let F : (ContinuousMap.id Ann).Homotopy (f.comp twist) := ⟨K', h0', h1'⟩
  let G : twist.Homotopy (f.comp twist) :=
    ⟨K.comp ((ContinuousMap.id I).prodMap twist), fun p => h0 (twist p), fun p => h1 (twist p)⟩
  obtain ⟨s, hs⟩ := one_mem_range 0
  obtain ⟨s', hs'⟩ := one_mem_range 1
  have hF (t : I) : 0 < ((F (t, (1, 0))).1 : ℂ).re ∧ 0 < ((F (t, (1, 1))).1 : ℂ).re :=
    ⟨re_pos_of_mem_range (hs ▸ (h t 0 (by simp) s).2),
      re_pos_of_mem_range (hs' ▸ (h t 1 (by simp) s').2)⟩
  have hG (t : I) : 0 < ((G (t, (1, 0))).1 : ℂ).re ∧ 0 < ((G (t, (1, 1))).1 : ℂ).re := by
    constructor
    · show 0 < ((K (t, twist (1, 0))).1 : ℂ).re
      rw [twist_zero]
      exact re_pos_of_mem_range (hs ▸ (h t 0 (by simp) s).1)
    · show 0 < ((K (t, twist (1, 1))).1 : ℂ).re
      rw [twist_one]
      exact re_pos_of_mem_range (hs' ▸ (h t 1 (by simp) s').1)
  refine not_forall_re_pos (F.trans G.symm).toContinuousMap (F.trans G.symm).apply_zero
    (F.trans G.symm).apply_one fun t => ?_
  change 0 < ((F.trans G.symm (t, (1, 0))).1 : ℂ).re ∧ 0 < ((F.trans G.symm (t, (1, 1))).1 : ℂ).re
  simp only [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

end ComplementaryLemmas.AnnulusTwist
