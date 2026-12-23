/-
The local formula: the Gauss linking of curves which differ only inside a coordinate cube.
-/
import Canon.Lemmas.Analysis.GaussLinking.Cone

/-!
# The local formula for the Gauss linking of curves meeting a cube

Two families of arcs and closed curves which meet the image of the coordinate cube `[-3, 3]³`
under a chart `Φ` in two arcs each (an inside pair) are compared with the closed curves obtained
by closing up the arcs inside the cube with cone arcs, upwards for the first family and downwards
for the second.

## Main definitions

* `GaussLinking.outsideTerm`: the part of the local formula that does not depend on the arcs
  inside the cube.

## Main results

* `GaussLinking.IsInsidePair.closure_ne`, `GaussLinking.IsInsidePair.cone_pos_ne_smul`,
  `GaussLinking.IsInsidePair.cone_neg_ne_smul`: the upward closure of the first pair of arcs and
  the downward closure of the second do not meet, and the cone arcs of each do not meet the
  radial contractions of the other.
* `GaussLinking.gaussLinking_closure_eq_zero_of_planar`: the two closures of an inside pair in
  the plane `z = 0` are unlinked.
* `GaussLinking.pairing_closure_eq_zero_of_contraction`: a chain of arcs that stays off the
  radial contractions of a cone closure pairs to zero with its arcs.
* `GaussLinking.pairing_eq_closure_add_outsideTerm`: the local formula.
-/

open Set

open scoped ContDiff

noncomputable section

namespace GaussLinking


/-! ### The points of a cone closure -/

/-- A point of an arc of a cone closure is a point of one of the two arcs, at the same parameter,
or a point of a cone arc over an end point of one of them. -/
theorem closure_apply_eq_or_eq_cone (j : Fin 2 → ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (q : ZMod 6) (v : ℝ) :
    (∃ r, closure j σ q v = j r v) ∨
      ∃ r e w, (e = 0 ∨ e = 1) ∧ closure j σ q v = cone σ (j r e) w := by
  rcases closure_eq j σ q with ⟨r, h⟩ | ⟨r, e, he, h | h⟩
  · exact Or.inl ⟨r, congrFun h v⟩
  · exact Or.inr ⟨r, e, v, he, congrFun h v⟩
  · exact Or.inr ⟨r, e, 1 - v, he, congrFun h v⟩

/-- The radial contractions of a point of the cube stay in the cube. -/
theorem smul_mem_cube_of_mem_Icc {m : ℝ × ℝ × ℝ} (hm : m ∈ cube) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ρ • m ∈ cube := by
  obtain ⟨h1, h2, h3⟩ := hm
  have key : ∀ x : ℝ, |x| ≤ 3 → |ρ * x| ≤ 3 := by
    intro x hx
    rw [abs_mul, abs_of_nonneg hρ.1]
    nlinarith [abs_nonneg x, hρ.1, hρ.2]
  exact ⟨key _ h1, key _ h2, key _ h3⟩

/-- The points of the arcs of a cone closure, upwards (`σ = 1`) or downwards (`σ = -1`), of two
arcs of the cube which stay in the slab `|z| ≤ 1` and meet the vertical faces only at their end
points: they lie in the cube, not below the height `-1` (measured in the direction `σ`), and a
point on a vertical face of the cube has the plane projection of an end point of the two arcs. -/
theorem closure_mem_cube {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hmem : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, j r v ∈ cube ∧ |(j r v).2.2| ≤ 1)
    (hlt : ∀ r, ∀ v ∈ Ioo (0 : ℝ) 1, max |(j r v).1| |(j r v).2.1| < 3)
    (q : ZMod 6) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    closure j σ q v ∈ cube ∧ -1 ≤ σ * (closure j σ q v).2.2 ∧
      (max |(closure j σ q v).1| |(closure j σ q v).2.1| = 3 →
        ∃ r e, (e = 0 ∨ e = 1) ∧ (closure j σ q v).1 = (j r e).1 ∧
          (closure j σ q v).2.1 = (j r e).2.1) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  rcases closure_apply_eq_or_eq_cone j σ q v with ⟨r, h⟩ | ⟨r, e, w, he, h⟩
  · rw [h]
    obtain ⟨h1, h2⟩ := hmem r v hv
    have h2' := abs_le.1 h2
    refine ⟨h1, ?_, fun h3 => ?_⟩
    · rcases hσ with h | h <;> rw [h] <;> linarith [h2'.1, h2'.2]
    · have hv' : v = 0 ∨ v = 1 := by
        by_contra hc
        push Not at hc
        have hv0 : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hc.1)
        have hv1 : v < 1 := lt_of_le_of_ne hv.2 hc.2
        exact absurd h3 (hlt r v ⟨hv0, hv1⟩).ne
      exact ⟨r, v, hv', rfl, rfl⟩
  · rw [h]
    have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with h | h <;> rw [h] <;> simp
    have hp : j r e ∈ cube := (hmem r e he').1
    refine ⟨cone_mem_cube hσ hp w, ?_, fun h3 => ?_⟩
    · rcases cone_eq σ (j r e) w with ⟨z, hz, e1⟩ | ⟨l, hl, e1⟩
      · rw [e1]
        show -1 ≤ σ * (σ * z)
        rw [← mul_assoc, hσ2]
        linarith [hz.1]
      · rw [e1]
        show -1 ≤ σ * (2 * σ)
        nlinarith
    · rcases cone_eq σ (j r e) w with ⟨z, hz, e1⟩ | ⟨l, hl, e1⟩
      · rw [e1]
        exact ⟨r, e, he, rfl, rfl⟩
      · rw [e1] at h3 ⊢
        obtain ⟨h1, h2, -⟩ := hp
        have h3' : max |l * (j r e).1| |l * (j r e).2.1| = 3 := h3
        rw [abs_mul, abs_mul, abs_of_nonneg hl.1] at h3'
        have hl1 : l = 1 := by
          by_contra hc
          have hl1 : l < 1 := lt_of_le_of_ne hl.2 hc
          have : max (l * |(j r e).1|) (l * |(j r e).2.1|) < 3 := by
            apply max_lt
            · nlinarith [abs_nonneg (j r e).1, hl.1]
            · nlinarith [abs_nonneg (j r e).2.1, hl.1]
          exact absurd h3' this.ne
        refine ⟨r, e, he, ?_, ?_⟩
        · show l * (j r e).1 = (j r e).1
          rw [hl1, one_mul]
        · show l * (j r e).2.1 = (j r e).2.1
          rw [hl1, one_mul]

/-- A cone arc over a point `p` of a vertical face of the cube does not meet the radial
contractions of a point `m` of the cube which lies below the height `1` (in the direction `σ`
of the cone) and which, when it lies on a vertical face of the cube, has not the plane projection
of `p`. -/
theorem cone_ne_smul_of_ne_proj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p m : ℝ × ℝ × ℝ}
    (hp : max |p.1| |p.2.1| = 3) (hm : m ∈ cube) (hz : σ * m.2.2 ≤ 1)
    (hpm : max |m.1| |m.2.1| = 3 → ¬(m.1 = p.1 ∧ m.2.1 = p.2.1)) (v : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : cone σ p v ≠ ρ • m := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  intro heq
  rcases cone_eq σ p v with ⟨z, hz', e1⟩ | ⟨l, hl, e1⟩
  · rw [e1] at heq
    have e2 : p.1 = ρ * m.1 := congrArg Prod.fst heq
    have e3 : p.2.1 = ρ * m.2.1 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) heq
    rw [e2, e3, abs_mul, abs_mul, abs_of_nonneg hρ.1] at hp
    obtain ⟨h1, h2, -⟩ := hm
    have hρ1 : ρ = 1 := by
      by_contra hc
      have hρ1 : ρ < 1 := lt_of_le_of_ne hρ.2 hc
      have : max (ρ * |m.1|) (ρ * |m.2.1|) < 3 := by
        apply max_lt
        · nlinarith [abs_nonneg m.1, hρ.1]
        · nlinarith [abs_nonneg m.2.1, hρ.1]
      exact absurd hp this.ne
    rw [hρ1, one_mul, one_mul] at hp
    rw [hρ1, one_mul] at e2 e3
    exact hpm hp ⟨e2.symm, e3.symm⟩
  · rw [e1] at heq
    have e2 : 2 * σ = ρ * m.2.2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) heq
    have e3 : 2 = ρ * (σ * m.2.2) := by
      have : σ * (2 * σ) = σ * (ρ * m.2.2) := by rw [e2]
      nlinarith
    nlinarith [hρ.1, hρ.2]

/-- The points of a cone closure of two arcs in the plane `z = 0` lie on the side `σ` of this
plane. -/
theorem closure_height_nonneg {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h0 : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, (j r v).2.2 = 0) (q : ZMod 6) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ σ * (closure j σ q v).2.2 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  rcases closure_apply_eq_or_eq_cone j σ q v with ⟨r, h⟩ | ⟨r, e, w, he, h⟩
  · rw [h, h0 r v hv, mul_zero]
  · rw [h]
    rcases cone_eq σ (j r e) w with ⟨z, hz, e1⟩ | ⟨l, hl, e1⟩
    · rw [e1]
      show 0 ≤ σ * (σ * z)
      rw [← mul_assoc, hσ2]
      linarith [hz.1]
    · rw [e1]
      show 0 ≤ σ * (2 * σ)
      nlinarith

variable {jP jN : Fin 2 → ℝ → ℝ × ℝ × ℝ}

/-- The upward cone arcs over the end points of the arcs `jP` of an inside pair do not meet the
radial contractions of the downward cone closure of the arcs `jN`. -/
theorem IsInsidePair.cone_pos_ne_smul (hJ : IsInsidePair jP jN) (r : Fin 2) {e : ℝ}
    (he : e = 0 ∨ e = 1) (w : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : ZMod 6) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : cone 1 (jP r e) w ≠ ρ • closure jN (-1) q v := by
  obtain ⟨hm, hz, hproj⟩ := closure_mem_cube (Or.inr rfl) hJ.mem_neg hJ.lt_neg q hv
  refine cone_ne_smul_of_ne_proj (Or.inl rfl) (hJ.end_pos r e he).2 hm (by linarith)
    (fun h3 h4 => ?_) w hρ
  obtain ⟨r', e', he', e1, e2⟩ := hproj h3
  exact hJ.end_ne r r' e e' he he' (Prod.ext (h4.1.symm.trans e1) (h4.2.symm.trans e2))

/-- The downward cone arcs over the end points of the arcs `jN` of an inside pair do not meet the
radial contractions of the upward cone closure of the arcs `jP`. -/
theorem IsInsidePair.cone_neg_ne_smul (hJ : IsInsidePair jP jN) (r : Fin 2) {e : ℝ}
    (he : e = 0 ∨ e = 1) (w : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : ZMod 6) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : cone (-1) (jN r e) w ≠ ρ • closure jP 1 q v := by
  obtain ⟨hm, hz, hproj⟩ := closure_mem_cube (Or.inl rfl) hJ.mem_pos hJ.lt_pos q hv
  refine cone_ne_smul_of_ne_proj (Or.inr rfl) (hJ.end_neg r e he).2 hm (by linarith)
    (fun h3 h4 => ?_) w hρ
  obtain ⟨r', e', he', e1, e2⟩ := hproj h3
  exact hJ.end_ne r' r e' e he' he (Prod.ext (e1.symm.trans h4.1) (e2.symm.trans h4.2))

/-- The upward cone closure of the arcs `jP` and the downward cone closure of the arcs `jN` of an
inside pair do not meet. -/
theorem IsInsidePair.closure_ne (hJ : IsInsidePair jP jN) (q q' : ZMod 6) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    closure jP 1 q u ≠ closure jN (-1) q' v := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases closure_apply_eq_or_eq_cone jP 1 q u with ⟨r, h⟩ | ⟨r, e, w, he, h⟩
  · rcases closure_apply_eq_or_eq_cone jN (-1) q' v with ⟨r', h'⟩ | ⟨r', e', w', he', h'⟩
    · rw [h, h']
      exact hJ.ne r r' u hu v hv
    · have key := hJ.cone_neg_ne_smul r' he' w' h1 q hu
      rw [one_smul] at key
      rw [h']
      exact fun heq => key heq.symm
  · have key := hJ.cone_pos_ne_smul r he w h1 q' hv
    rw [one_smul] at key
    rw [h]
    exact key

/-- **Closed curves of a cube whose arcs lie in the plane `z = 0` are unlinked after closing up.**
If all four arcs of an inside pair lie in the plane `z = 0`, the Gauss linking integral of the
images under `Φ` of the two cone closures (upwards for `jP`, downwards for `jN`) vanishes. -/
theorem gaussLinking_closure_eq_zero_of_planar {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hinj : InjOn Φ cube) {jP jN : Fin 2 → ℝ → ℝ × ℝ × ℝ}
    (hJ : IsInsidePair jP jN) (hP : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, (jP r v).2.2 = 0)
    (hN : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, (jN r v).2.2 = 0) :
    gaussLinking 1 (fun s => Φ (chain (closure jP 1) s))
      (fun t => Φ (chain (closure jN (-1)) t)) = 0 := by
  have hcP : ContDiff ℝ 2 (chain (closure jP 1)) :=
    contDiff_chain (n := 2) (fun q => contDiff_closure 1 (by norm_cast) hJ.contDiff_pos q)
      (closure_junction 1 fun r v hv => (hJ.end_pos r v hv).1)
  have hcN : ContDiff ℝ 2 (chain (closure jN (-1))) :=
    contDiff_chain (n := 2) (fun q => contDiff_closure (-1) (by norm_cast) hJ.contDiff_neg q)
      (closure_junction (-1) fun r v hv => (hJ.end_neg r v hv).1)
  refine gaussLinking_comp_eq_zero_of_above hΦ hinj hcP hcN (chain_periodic _) (chain_periodic _)
    (fun s => ?_) (fun t => ?_) (fun s t e1 e2 => ?_)
  · obtain ⟨q, u, hu, e⟩ := exists_chain_eq (closure jP 1) s
    rw [e]
    exact (closure_mem_cube (Or.inl rfl) hJ.mem_pos hJ.lt_pos q hu).1
  · obtain ⟨q, u, hu, e⟩ := exists_chain_eq (closure jN (-1)) t
    rw [e]
    exact (closure_mem_cube (Or.inr rfl) hJ.mem_neg hJ.lt_neg q hu).1
  · obtain ⟨q, u, hu, e⟩ := exists_chain_eq (closure jP 1) s
    obtain ⟨q', v, hv, e'⟩ := exists_chain_eq (closure jN (-1)) t
    rw [e] at e1 e2 ⊢
    rw [e'] at e1 e2 ⊢
    have hp := closure_height_nonneg (Or.inl rfl) hP q hu
    have hn := closure_height_nonneg (Or.inr rfl) hN q' hv
    by_contra hc
    have hz : (closure jP 1 q u).2.2 = (closure jN (-1) q' v).2.2 := by linarith
    exact hJ.closure_ne q q' hu hv (Prod.ext e1 (Prod.ext e2 hz))


variable {ι κ ι' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']

/-! ### The pairing of families of arcs -/

/-- The pairing is additive in the first family. -/
theorem pairing_sumElim_left (a : ι → ℝ → ℝ × ℝ × ℝ) (a' : ι' → ℝ → ℝ × ℝ × ℝ)
    (b : κ → ℝ → ℝ × ℝ × ℝ) : pairing (Sum.elim a a') b = pairing a b + pairing a' b := by
  simp [pairing, Fintype.sum_sum_type]

/-- The pairing is additive in the second family. -/
theorem pairing_sumElim_right (a : ι → ℝ → ℝ × ℝ × ℝ) (b : κ → ℝ → ℝ × ℝ × ℝ)
    (b' : ι' → ℝ → ℝ × ℝ × ℝ) : pairing a (Sum.elim b b') = pairing a b + pairing a b' := by
  simp [pairing, Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- Reversing the arcs of the first family changes the sign of the pairing. -/
theorem pairing_comp_one_sub_left (a : ι → ℝ → ℝ × ℝ × ℝ) (b : κ → ℝ → ℝ × ℝ × ℝ) :
    pairing (fun i v => a i (1 - v)) b = -pairing a b := by
  simp only [pairing, arcPairing_comp_one_sub_left, Finset.sum_neg_distrib]

/-- Reversing the arcs of the second family changes the sign of the pairing. -/
theorem pairing_comp_one_sub_right (a : ι → ℝ → ℝ × ℝ × ℝ) (b : κ → ℝ → ℝ × ℝ × ℝ) :
    pairing a (fun i v => b i (1 - v)) = -pairing a b := by
  simp only [pairing, arcPairing_comp_one_sub_right, Finset.sum_neg_distrib]

/-- The pairing of a single closed arc, as a chain of one arc, with a family. -/
theorem pairing_const_left (z : ℝ → ℝ × ℝ × ℝ) (b : κ → ℝ → ℝ × ℝ × ℝ) :
    pairing (fun _ : ZMod 1 => z) b = ∑ y, arcPairing z (b y) := by
  show ∑ _ : Fin 1, ∑ y, arcPairing z (b y) = _
  rw [Fin.sum_univ_one]

/-- The pairing of a family with a single closed arc, as a chain of one arc. -/
theorem pairing_const_right (a : ι → ℝ → ℝ × ℝ × ℝ) (z : ℝ → ℝ × ℝ × ℝ) :
    pairing a (fun _ : ZMod 1 => z) = ∑ x, arcPairing (a x) z := by
  refine Finset.sum_congr rfl fun x _ => ?_
  show ∑ _ : Fin 1, arcPairing (a x) z = _
  rw [Fin.sum_univ_one]

/-- The pairing of a chain of three arcs, the last one run backwards, with a family. -/
theorem pairing_outsideTriangle_left (x K K' : ℝ → ℝ × ℝ × ℝ) (b : κ → ℝ → ℝ × ℝ × ℝ) :
    pairing (![x, K, fun v => K' (1 - v)] : ZMod 3 → ℝ → ℝ × ℝ × ℝ) b =
      ∑ y, arcPairing x (b y) + ∑ y, arcPairing K (b y) - ∑ y, arcPairing K' (b y) := by
  show ∑ q : Fin 3, ∑ y, arcPairing ((![x, K, fun v => K' (1 - v)] : Fin 3 → ℝ → ℝ × ℝ × ℝ) q)
    (b y) = _
  rw [Fin.sum_univ_three]
  show ∑ y, arcPairing x (b y) + ∑ y, arcPairing K (b y) +
    ∑ y, arcPairing (fun v => K' (1 - v)) (b y) = _
  simp only [arcPairing_comp_one_sub_left, Finset.sum_neg_distrib]
  ring

/-- The pairing of a family with a chain of three arcs, the last one run backwards. -/
theorem pairing_outsideTriangle_right (a : ι → ℝ → ℝ × ℝ × ℝ) (x K K' : ℝ → ℝ × ℝ × ℝ) :
    pairing a (![x, K, fun v => K' (1 - v)] : ZMod 3 → ℝ → ℝ × ℝ × ℝ) =
      ∑ y, arcPairing (a y) x + ∑ y, arcPairing (a y) K - ∑ y, arcPairing (a y) K' := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  show ∑ q : Fin 3, arcPairing (a y)
    ((![x, K, fun v => K' (1 - v)] : Fin 3 → ℝ → ℝ × ℝ × ℝ) q) = _
  rw [Fin.sum_univ_three]
  show arcPairing (a y) x + arcPairing (a y) K + arcPairing (a y) (fun v => K' (1 - v)) = _
  rw [arcPairing_comp_one_sub_right]
  ring

/-- The sum over the six arcs of the image of a cone closure of a function of arcs which changes
sign when the arc is reversed: the two arcs count once, the cone arcs over their end points
positively and those over their starting points negatively. -/
theorem sum_comp_closure (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 2 → ℝ → ℝ × ℝ × ℝ) (σ : ℝ)
    (F : (ℝ → ℝ × ℝ × ℝ) → ℝ) (hF : ∀ β : ℝ → ℝ × ℝ × ℝ, F (fun v => β (1 - v)) = -F β) :
    ∑ q : ZMod 6, F (fun v => Φ (closure j σ q v)) =
      ∑ r, F (fun v => Φ (j r v)) + ∑ r, F (fun v => Φ (cone σ (j r 1) v)) -
        ∑ r, F (fun v => Φ (cone σ (j r 0) v)) := by
  have h1 := hF fun v => Φ (cone σ (j 1 0) v)
  have h2 := hF fun v => Φ (cone σ (j 0 0) v)
  show ∑ q : Fin 6, F (fun v => Φ ((![j 0, cone σ (j 0 1), fun v => cone σ (j 1 0) (1 - v), j 1,
    cone σ (j 1 1), fun v => cone σ (j 0 0) (1 - v)] : Fin 6 → ℝ → ℝ × ℝ × ℝ) q v)) = _
  rw [Fin.sum_univ_six, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  show F (fun v => Φ (j 0 v)) + F (fun v => Φ (cone σ (j 0 1) v)) +
    F (fun v => Φ (cone σ (j 1 0) (1 - v))) + F (fun v => Φ (j 1 v)) +
    F (fun v => Φ (cone σ (j 1 1) v)) + F (fun v => Φ (cone σ (j 0 0) (1 - v))) = _
  rw [h1, h2]
  ring

/-- The sum of `GaussLinking.sum_comp_closure` when the end points of the two arcs are listed by two
families `p` (end points) and `q` (starting points). -/
theorem sum_comp_closure_of_ends (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} (σ : ℝ)
    (F : (ℝ → ℝ × ℝ × ℝ) → ℝ) (hF : ∀ β : ℝ → ℝ × ℝ × ℝ, F (fun v => β (1 - v)) = -F β)
    (π π' : Equiv.Perm (Fin 2)) {p q : Fin 2 → ℝ × ℝ × ℝ} (hj0 : ∀ r, j r 0 = q (π r))
    (hj1 : ∀ r, j r 1 = p (π' r)) :
    ∑ b : ZMod 6, F (fun v => Φ (closure j σ b v)) =
      ∑ r, F (fun v => Φ (j r v)) + ∑ i, F (fun v => Φ (cone σ (p i) v)) -
        ∑ i, F (fun v => Φ (cone σ (q i) v)) := by
  rw [sum_comp_closure Φ j σ F hF]
  simp only [hj0, hj1]
  rw [Equiv.sum_comp π' fun i => F fun v => Φ (cone σ (p i) v),
    Equiv.sum_comp π fun i => F fun v => Φ (cone σ (q i) v)]

/-- The pairing of a family with the image of a cone closure. -/
theorem pairing_closure_right (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (a : ι → ℝ → ℝ × ℝ × ℝ)
    {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} (σ : ℝ) (π π' : Equiv.Perm (Fin 2)) {p q : Fin 2 → ℝ × ℝ × ℝ}
    (hj0 : ∀ r, j r 0 = q (π r)) (hj1 : ∀ r, j r 1 = p (π' r)) :
    pairing a (fun (b : ZMod 6) v => Φ (closure j σ b v)) =
      pairing a (fun r v => Φ (j r v)) + pairing a (fun i v => Φ (cone σ (p i) v)) -
        pairing a (fun i v => Φ (cone σ (q i) v)) := by
  unfold pairing
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact sum_comp_closure_of_ends Φ σ (arcPairing (a x)) (arcPairing_comp_one_sub_right (a x)) π π'
    hj0 hj1

/-- The pairing of the image of a cone closure with a family. -/
theorem pairing_closure_left (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (a : ι → ℝ → ℝ × ℝ × ℝ)
    {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} (σ : ℝ) (π π' : Equiv.Perm (Fin 2)) {p q : Fin 2 → ℝ × ℝ × ℝ}
    (hj0 : ∀ r, j r 0 = q (π r)) (hj1 : ∀ r, j r 1 = p (π' r)) :
    pairing (fun (b : ZMod 6) v => Φ (closure j σ b v)) a =
      pairing (fun r v => Φ (j r v)) a + pairing (fun i v => Φ (cone σ (p i) v)) a -
        pairing (fun i v => Φ (cone σ (q i) v)) a := by
  have key : ∀ x, ∑ b : ZMod 6, arcPairing (fun v => Φ (closure j σ b v)) (a x) =
      ∑ r, arcPairing (fun v => Φ (j r v)) (a x) +
        ∑ i, arcPairing (fun v => Φ (cone σ (p i) v)) (a x) -
          ∑ i, arcPairing (fun v => Φ (cone σ (q i) v)) (a x) := fun x =>
    sum_comp_closure_of_ends Φ σ (fun A => arcPairing A (a x))
      (fun β => arcPairing_comp_one_sub_left β (a x)) π π' hj0 hj1
  unfold pairing
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => key x, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun x i =>
      arcPairing (fun v => Φ (cone σ (p i) v)) (a x)), Finset.sum_comm (f := fun x i =>
      arcPairing (fun v => Φ (cone σ (q i) v)) (a x))]

/-! ### Curves which do not meet the contractions of a cone closure -/

/-- **A chain of arcs off the contractions of a cone closure.**  If no arc of a chain `γ` meets
the image under `Φ` of a radial contraction of the cone closure of the arcs `j`, then the
pairings of the arcs of `γ` with the images of the arcs of the closure vanish, in both orders. -/
theorem pairing_closure_eq_zero_of_contraction {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} (τ : ℝ) (hj : ∀ r, ContDiff ℝ 2 (j r))
    (hjz : ∀ r, ∀ v, v = 0 ∨ v = 1 → (j r v).2.2 = 0) {k : ℕ} [NeZero k]
    {γ : ZMod k → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ a, ContDiff ℝ 2 (γ a))
    (hγj : ∀ a, γ a 1 = γ (a + 1) 0)
    (hne : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, ∀ v ∈ Icc (0 : ℝ) 1,
      γ a u ≠ Φ (ρ • closure j τ b v)) :
    pairing γ (fun (b : ZMod 6) v => Φ (closure j τ b v)) = 0 ∧
      pairing (fun (b : ZMod 6) v => Φ (closure j τ b v)) γ = 0 := by
  have hc : ContDiff ℝ 2 (chain γ) := contDiff_chain (n := 2) hγ hγj
  have hjn := closure_junction τ hjz
  have hcl : ContDiff ℝ 2 (chain (closure j τ)) :=
    contDiff_chain (n := 2) (fun q => contDiff_closure τ (by norm_cast) hj q) hjn
  have hne' : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ s t, chain γ s ≠ Φ (ρ • chain (closure j τ) t) := by
    intro ρ hρ s t
    obtain ⟨a, u, hu, e⟩ := exists_chain_eq γ s
    obtain ⟨b, v, hv, e'⟩ := exists_chain_eq (closure j τ) t
    rw [e, e']
    exact hne ρ hρ a u hu b v hv
  obtain ⟨h1, h2⟩ := gaussLinking_eq_zero_of_contraction hΦ hc hcl (chain_periodic _)
    (chain_periodic _) hne'
  have hγ1 : ∀ a, ContDiff ℝ 1 (γ a) := fun a => (hγ a).of_le (by norm_num)
  have hδ1 : ∀ b : ZMod 6, ContDiff ℝ 1 fun v => Φ (closure j τ b v) := fun b =>
    (hΦ.comp (contDiff_closure τ (by norm_cast) hj b)).of_le (by norm_num)
  have hδj : ∀ b : ZMod 6, Φ (closure j τ b 1) = Φ (closure j τ (b + 1) 0) := fun b =>
    congrArg Φ (hjn b)
  have hne1 : ∀ a b, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ a u ≠ Φ (closure j τ b v) := by
    intro a b u hu v hv
    have h := hne 1 ⟨zero_le_one, le_rfl⟩ a u hu b v hv
    rwa [one_smul] at h
  constructor
  · have key := gaussLinking_chain (γ := γ) (δ := fun (b : ZMod 6) v => Φ (closure j τ b v))
      hγ1 hδ1 hγj hδj hne1
    exact key.symm.trans h1
  · have key := gaussLinking_chain (γ := fun (b : ZMod 6) v => Φ (closure j τ b v)) (δ := γ)
      hδ1 hγ1 hδj hγj fun b a v hv u hu heq => hne1 a b u hu v hv heq.symm
    exact key.symm.trans h2

/-! ### The triangle over an outside arc -/

/-- The arcs of the triangle over an outside arc `x` from `Φ p` to `Φ q`, closed up by the image
of the cone arc over `q` and the image of the cone arc over `p` run backwards, fit together. -/
theorem outsideTriangle_junction {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (σ : ℝ) {x : ℝ → ℝ × ℝ × ℝ}
    {p q : ℝ × ℝ × ℝ} (hpz : p.2.2 = 0) (hqz : q.2.2 = 0) (hx0 : x 0 = Φ p) (hx1 : x 1 = Φ q)
    (a : ZMod 3) :
    (![x, fun v => Φ (cone σ q v), fun v => Φ (cone σ p (1 - v))] : ZMod 3 → ℝ → ℝ × ℝ × ℝ) a 1 =
      (![x, fun v => Φ (cone σ q v), fun v => Φ (cone σ p (1 - v))] :
        ZMod 3 → ℝ → ℝ × ℝ × ℝ) (a + 1 : ZMod 3) 0 := by
  have ep : cone σ p 0 = p := by rw [cone_zero, ← hpz]
  have eq : cone σ q 0 = q := by rw [cone_zero, ← hqz]
  have key : ∀ a : ZMod 3,
      (![x, fun v => Φ (cone σ q v), fun v => Φ (cone σ p (1 - v))] :
        ZMod 3 → ℝ → ℝ × ℝ × ℝ) a 1 =
      (![x, fun v => Φ (cone σ q v), fun v => Φ (cone σ p (1 - v))] :
        ZMod 3 → ℝ → ℝ × ℝ × ℝ) (a + 1 : ZMod 3) 0 := by
    intro a
    fin_cases a
    · show x 1 = Φ (cone σ q 0)
      rw [eq, hx1]
    · show Φ (cone σ q 1) = Φ (cone σ p (1 - 0))
      rw [sub_zero, cone_one, cone_one]
    · show Φ (cone σ p (1 - 1)) = x 0
      rw [sub_self, ep, hx0]
  exact key a

/-- The arcs of the triangle over a twice continuously differentiable outside arc are twice
continuously differentiable. -/
theorem contDiff_outsideTriangle {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ 2 Φ) (σ : ℝ)
    {x : ℝ → ℝ × ℝ × ℝ} (hx : ContDiff ℝ 2 x) (p q : ℝ × ℝ × ℝ) (a : ZMod 3) :
    ContDiff ℝ 2 ((![x, fun v => Φ (cone σ q v), fun v => Φ (cone σ p (1 - v))] :
      ZMod 3 → ℝ → ℝ × ℝ × ℝ) a) := by
  have key : ∀ a : Fin 3,
      ContDiff ℝ 2 ((![x, fun v => Φ (cone σ q v), fun v => Φ (cone σ p (1 - v))] :
        ZMod 3 → ℝ → ℝ × ℝ × ℝ) a) := by
    intro a
    fin_cases a
    · exact hx
    · exact hΦ.comp (contDiff_cone σ q (by norm_cast))
    · exact hΦ.comp ((contDiff_cone σ p (by norm_cast)).comp (contDiff_const.sub contDiff_id))
  exact key a

/-- The triangle over an outside arc `x` from `Φ p` to `Φ q`, with `p` and `q` in the plane
`z = 0` of the cube, does not meet the image of a point `m` of the cube which lies on neither of
the cone arcs over `p` and `q`. -/
theorem outsideTriangle_ne {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hinj : InjOn Φ cube) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {x : ℝ → ℝ × ℝ × ℝ} {p q : ℝ × ℝ × ℝ} (hp : p ∈ cube) (hq : q ∈ cube)
    (hpz : p.2.2 = 0) (hqz : q.2.2 = 0) (hx0 : x 0 = Φ p) (hx1 : x 1 = Φ q)
    (hxc : ∀ u ∈ Ioo (0 : ℝ) 1, x u ∉ Φ '' cube) {m : ℝ × ℝ × ℝ} (hm : m ∈ cube)
    (hpm : ∀ w, cone σ p w ≠ m) (hqm : ∀ w, cone σ q w ≠ m) (a : ZMod 3) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (![x, fun v => Φ (cone σ q v), fun v => Φ (cone σ p (1 - v))] : ZMod 3 → ℝ → ℝ × ℝ × ℝ) a u ≠
      Φ m := by
  have ep : cone σ p 0 = p := by rw [cone_zero, ← hpz]
  have eq : cone σ q 0 = q := by rw [cone_zero, ← hqz]
  have hcp : ∀ w, Φ (cone σ p w) ≠ Φ m := fun w h =>
    hpm w (hinj (cone_mem_cube hσ hp w) hm h)
  have hcq : ∀ w, Φ (cone σ q w) ≠ Φ m := fun w h =>
    hqm w (hinj (cone_mem_cube hσ hq w) hm h)
  have key : ∀ a : Fin 3,
      (![x, fun v => Φ (cone σ q v), fun v => Φ (cone σ p (1 - v))] :
        ZMod 3 → ℝ → ℝ × ℝ × ℝ) a u ≠ Φ m := by
    intro a
    fin_cases a
    · show x u ≠ Φ m
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0, hx0, ← ep]
        exact hcp 0
      · rcases hu.2.eq_or_lt with h1 | h1
        · rw [h1, hx1, ← eq]
          exact hcq 0
        · exact fun h => hxc u ⟨h0, h1⟩ ⟨m, hm, h.symm⟩
    · exact hcq u
    · exact hcp (1 - u)
  exact key a

/-! ### The local formula -/

/-- The part of the local formula which does not depend on the arcs inside the cube: the pairing
of the outside curves and arcs with each other, corrected by the pairings with the cone arcs
`cP`, `cN` over the end points of the outside arcs (the cone arcs over the starting points run
forwards, those over the end points backwards). -/
def outsideTerm {ι : Type*} [Fintype ι] (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (zP zN : ι → ℝ → ℝ × ℝ × ℝ) (xP xN : Fin 2 → ℝ → ℝ × ℝ × ℝ)
    (pP qP pN qN : Fin 2 → ℝ × ℝ × ℝ) : ℝ :=
  pairing (Sum.elim zP xP) (Sum.elim zN xN)
    - pairing (Sum.elim zP xP)
        (Sum.elim (fun i v => Φ (cone (-1) (pN i) v)) fun i v => Φ (cone (-1) (qN i) (1 - v)))
    - pairing (Sum.elim (fun i v => Φ (cone 1 (pP i) v)) fun i v => Φ (cone 1 (qP i) (1 - v)))
        (Sum.elim zN xN)
    + pairing (Sum.elim (fun i v => Φ (cone 1 (pP i) v)) fun i v => Φ (cone 1 (qP i) (1 - v)))
        (Sum.elim (fun i v => Φ (cone (-1) (pN i) v)) fun i v => Φ (cone (-1) (qN i) (1 - v)))

/-- **The local formula.**  Let `Φ` be twice continuously differentiable and injective on the
cube.  Consider closed curves `zP k`, `zN k` (as arcs over `[0, 1]` with equal end points) which
do not meet the image of the cube; arcs `xP i`, `xN i` outside the image of the cube, from
`Φ (pP i)` to `Φ (qP i)`, respectively from `Φ (pN i)` to `Φ (qN i)`; and an inside pair
`jP`, `jN` of arcs of the cube such that the arcs `jP r` run from the end points of the arcs `xP`
to their starting points (`jP r 0 = qP (π r)`, `jP r 1 = pP (π' r)` for two permutations
`π`, `π'`), and likewise the arcs `jN r`.  Then the pairing of all the arcs `zP`, `xP`, `Φ ∘ jP`
with all the arcs `zN`, `xN`, `Φ ∘ jN` is the Gauss linking integral of the images of the cone
closures of `jP` (upwards) and `jN` (downwards), plus a term which does not depend on the
inside pair. -/
theorem pairing_eq_closure_add_outsideTerm {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hinj : InjOn Φ cube) {ι : Type*} [Fintype ι]
    {zP zN : ι → ℝ → ℝ × ℝ × ℝ} {xP xN : Fin 2 → ℝ → ℝ × ℝ × ℝ}
    {pP qP pN qN : Fin 2 → ℝ × ℝ × ℝ} {jP jN : Fin 2 → ℝ → ℝ × ℝ × ℝ}
    (π π' : Equiv.Perm (Fin 2))
    (hzP : ∀ k, ContDiff ℝ 2 (zP k)) (hzN : ∀ k, ContDiff ℝ 2 (zN k))
    (hzP1 : ∀ k, zP k 1 = zP k 0) (hzN1 : ∀ k, zN k 1 = zN k 0)
    (hzPc : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, zP k u ∉ Φ '' cube)
    (hzNc : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, zN k u ∉ Φ '' cube)
    (hxP : ∀ i, ContDiff ℝ 2 (xP i)) (hxN : ∀ i, ContDiff ℝ 2 (xN i))
    (hxP0 : ∀ i, xP i 0 = Φ (pP i)) (hxP1 : ∀ i, xP i 1 = Φ (qP i))
    (hxN0 : ∀ i, xN i 0 = Φ (pN i)) (hxN1 : ∀ i, xN i 1 = Φ (qN i))
    (hxPc : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, xP i u ∉ Φ '' cube)
    (hxNc : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, xN i u ∉ Φ '' cube)
    (hJ : IsInsidePair jP jN)
    (hjP0 : ∀ r, jP r 0 = qP (π r)) (hjP1 : ∀ r, jP r 1 = pP (π' r))
    (hjN0 : ∀ r, jN r 0 = qN (π r)) (hjN1 : ∀ r, jN r 1 = pN (π' r)) :
    pairing (Sum.elim zP (Sum.elim xP fun r v => Φ (jP r v)))
        (Sum.elim zN (Sum.elim xN fun r v => Φ (jN r v))) =
      gaussLinking 1 (fun s => Φ (chain (closure jP 1) s))
          (fun t => Φ (chain (closure jN (-1)) t)) +
        outsideTerm Φ zP zN xP xN pP qP pN qN := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the end points of the outside arcs are the end points of the inside arcs
  have hpP : ∀ i, pP i = jP (π'.symm i) 1 := fun i => by rw [hjP1, Equiv.apply_symm_apply]
  have hqP : ∀ i, qP i = jP (π.symm i) 0 := fun i => by rw [hjP0, Equiv.apply_symm_apply]
  have hpN : ∀ i, pN i = jN (π'.symm i) 1 := fun i => by rw [hjN1, Equiv.apply_symm_apply]
  have hqN : ∀ i, qN i = jN (π.symm i) 0 := fun i => by rw [hjN0, Equiv.apply_symm_apply]
  have hPz : ∀ r, ∀ v, v = 0 ∨ v = 1 → (jP r v).2.2 = 0 := fun r v hv => (hJ.end_pos r v hv).1
  have hNz : ∀ r, ∀ v, v = 0 ∨ v = 1 → (jN r v).2.2 = 0 := fun r v hv => (hJ.end_neg r v hv).1
  have hPm : ∀ b, ∀ v ∈ Icc (0 : ℝ) 1, closure jP 1 b v ∈ cube := fun b v hv =>
    (closure_mem_cube (Or.inl rfl) hJ.mem_pos hJ.lt_pos b hv).1
  have hNm : ∀ b, ∀ v ∈ Icc (0 : ℝ) 1, closure jN (-1) b v ∈ cube := fun b v hv =>
    (closure_mem_cube (Or.inr rfl) hJ.mem_neg hJ.lt_neg b hv).1
  -- (M) the Gauss linking integral of the two closures is the pairing of their arcs
  have M : gaussLinking 1 (fun s => Φ (chain (closure jP 1) s))
      (fun t => Φ (chain (closure jN (-1)) t)) =
      pairing (fun (b : ZMod 6) v => Φ (closure jP 1 b v))
        (fun (b : ZMod 6) v => Φ (closure jN (-1) b v)) :=
    gaussLinking_chain (γ := fun (b : ZMod 6) v => Φ (closure jP 1 b v))
      (δ := fun (b : ZMod 6) v => Φ (closure jN (-1) b v))
      (fun b => (hΦ.comp (contDiff_closure 1 (by norm_cast) hJ.contDiff_pos b)).of_le
        (by norm_num))
      (fun b => (hΦ.comp (contDiff_closure (-1) (by norm_cast) hJ.contDiff_neg b)).of_le
        (by norm_num))
      (fun b => congrArg Φ (closure_junction 1 hPz b))
      (fun b => congrArg Φ (closure_junction (-1) hNz b))
      (fun q r u hu v hv heq => hJ.closure_ne q r hu hv (hinj (hPm q u hu) (hNm r v hv) heq))
  -- (F3) the outside closed curves are not linked with the closures
  have F3 : pairing zP (fun (b : ZMod 6) v => Φ (closure jN (-1) b v)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have h := (pairing_closure_eq_zero_of_contraction hΦ (-1) hJ.contDiff_neg hNz
      (γ := fun _ : ZMod 1 => zP k) (fun _ => hzP k) (fun _ => hzP1 k)
      (fun ρ hρ _ u hu b v hv heq =>
        hzPc k u hu ⟨_, smul_mem_cube_of_mem_Icc (hNm b v hv) hρ, heq.symm⟩)).1
    rwa [pairing_const_left] at h
  have F3' : pairing (fun (b : ZMod 6) v => Φ (closure jP 1 b v)) zN = 0 := by
    unfold pairing
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h := (pairing_closure_eq_zero_of_contraction hΦ 1 hJ.contDiff_pos hPz
      (γ := fun _ : ZMod 1 => zN k) (fun _ => hzN k) (fun _ => hzN1 k)
      (fun ρ hρ _ u hu b v hv heq =>
        hzNc k u hu ⟨_, smul_mem_cube_of_mem_Icc (hPm b v hv) hρ, heq.symm⟩)).2
    rwa [pairing_const_right] at h
  -- (F1) the triangles over the outside arcs `xP` are not linked with the closure of `jN`
  have F1 : pairing xP (fun (b : ZMod 6) v => Φ (closure jN (-1) b v)) +
      pairing (fun i v => Φ (cone 1 (qP i) v)) (fun (b : ZMod 6) v => Φ (closure jN (-1) b v)) -
      pairing (fun i v => Φ (cone 1 (pP i) v))
        (fun (b : ZMod 6) v => Φ (closure jN (-1) b v)) = 0 := by
    have h : ∀ i, pairing (![xP i, fun v => Φ (cone 1 (qP i) v),
        fun v => Φ (cone 1 (pP i) (1 - v))] : ZMod 3 → ℝ → ℝ × ℝ × ℝ)
        (fun (b : ZMod 6) v => Φ (closure jN (-1) b v)) = 0 := by
      intro i
      have hpz : (pP i).2.2 = 0 := by rw [hpP i]; exact hPz _ 1 (Or.inr rfl)
      have hqz : (qP i).2.2 = 0 := by rw [hqP i]; exact hPz _ 0 (Or.inl rfl)
      have hpc : pP i ∈ cube := by rw [hpP i]; exact (hJ.mem_pos _ 1 h1).1
      have hqc : qP i ∈ cube := by rw [hqP i]; exact (hJ.mem_pos _ 0 h0).1
      exact (pairing_closure_eq_zero_of_contraction hΦ (-1) hJ.contDiff_neg hNz
        (contDiff_outsideTriangle hΦ 1 (hxP i) (pP i) (qP i))
        (outsideTriangle_junction 1 hpz hqz (hxP0 i) (hxP1 i))
        (fun ρ hρ a u hu b v hv => outsideTriangle_ne hinj (Or.inl rfl) hpc hqc hpz hqz (hxP0 i)
          (hxP1 i) (hxPc i) (smul_mem_cube_of_mem_Icc (hNm b v hv) hρ)
          (fun w => by rw [hpP i]; exact hJ.cone_pos_ne_smul _ (Or.inr rfl) w hρ b hv)
          (fun w => by rw [hqP i]; exact hJ.cone_pos_ne_smul _ (Or.inl rfl) w hρ b hv) a hu)).1
    unfold pairing
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => (pairing_outsideTriangle_left (xP i)
      (fun v => Φ (cone 1 (qP i) v)) (fun v => Φ (cone 1 (pP i) v))
      fun (b : ZMod 6) v => Φ (closure jN (-1) b v)).symm.trans (h i)
  -- (F2) the triangles over the outside arcs `xN` are not linked with the closure of `jP`
  have F2 : pairing (fun (b : ZMod 6) v => Φ (closure jP 1 b v)) xN +
      pairing (fun (b : ZMod 6) v => Φ (closure jP 1 b v)) (fun i v => Φ (cone (-1) (qN i) v)) -
      pairing (fun (b : ZMod 6) v => Φ (closure jP 1 b v))
        (fun i v => Φ (cone (-1) (pN i) v)) = 0 := by
    have h : ∀ i, pairing (fun (b : ZMod 6) v => Φ (closure jP 1 b v))
        (![xN i, fun v => Φ (cone (-1) (qN i) v),
          fun v => Φ (cone (-1) (pN i) (1 - v))] : ZMod 3 → ℝ → ℝ × ℝ × ℝ) = 0 := by
      intro i
      have hpz : (pN i).2.2 = 0 := by rw [hpN i]; exact hNz _ 1 (Or.inr rfl)
      have hqz : (qN i).2.2 = 0 := by rw [hqN i]; exact hNz _ 0 (Or.inl rfl)
      have hpc : pN i ∈ cube := by rw [hpN i]; exact (hJ.mem_neg _ 1 h1).1
      have hqc : qN i ∈ cube := by rw [hqN i]; exact (hJ.mem_neg _ 0 h0).1
      exact (pairing_closure_eq_zero_of_contraction hΦ 1 hJ.contDiff_pos hPz
        (contDiff_outsideTriangle hΦ (-1) (hxN i) (pN i) (qN i))
        (outsideTriangle_junction (-1) hpz hqz (hxN0 i) (hxN1 i))
        (fun ρ hρ a u hu b v hv => outsideTriangle_ne hinj (Or.inr rfl) hpc hqc hpz hqz (hxN0 i)
          (hxN1 i) (hxNc i) (smul_mem_cube_of_mem_Icc (hPm b v hv) hρ)
          (fun w => by rw [hpN i]; exact hJ.cone_neg_ne_smul _ (Or.inr rfl) w hρ b hv)
          (fun w => by rw [hqN i]; exact hJ.cone_neg_ne_smul _ (Or.inl rfl) w hρ b hv) a hu)).2
    have e : ∀ B : Fin 2 → ℝ → ℝ × ℝ × ℝ,
        pairing (fun (b : ZMod 6) v => Φ (closure jP 1 b v)) B =
          ∑ i, ∑ y : ZMod 6, arcPairing (fun v => Φ (closure jP 1 y v)) (B i) := fun B =>
      Finset.sum_comm
    rw [e xN, e fun i v => Φ (cone (-1) (qN i) v), e fun i v => Φ (cone (-1) (pN i) v),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => (pairing_outsideTriangle_right
      (fun (b : ZMod 6) v => Φ (closure jP 1 b v)) (xN i) (fun v => Φ (cone (-1) (qN i) v))
      fun v => Φ (cone (-1) (pN i) v)).symm.trans (h i)
  -- the closures in terms of the inside arcs and the cone arcs over the end points
  rw [pairing_closure_right Φ zP (-1) π π' hjN0 hjN1] at F3
  rw [pairing_closure_left Φ zN 1 π π' hjP0 hjP1] at F3'
  rw [pairing_closure_right Φ xP (-1) π π' hjN0 hjN1,
    pairing_closure_right Φ (fun i v => Φ (cone 1 (qP i) v)) (-1) π π' hjN0 hjN1,
    pairing_closure_right Φ (fun i v => Φ (cone 1 (pP i) v)) (-1) π π' hjN0 hjN1] at F1
  rw [pairing_closure_left Φ xN 1 π π' hjP0 hjP1,
    pairing_closure_left Φ (fun i v => Φ (cone (-1) (qN i) v)) 1 π π' hjP0 hjP1,
    pairing_closure_left Φ (fun i v => Φ (cone (-1) (pN i) v)) 1 π π' hjP0 hjP1] at F2
  rw [pairing_closure_right Φ (fun (b : ZMod 6) v => Φ (closure jP 1 b v)) (-1) π π' hjN0 hjN1,
    pairing_closure_left Φ (fun r v => Φ (jN r v)) 1 π π' hjP0 hjP1,
    pairing_closure_left Φ (fun i v => Φ (cone (-1) (pN i) v)) 1 π π' hjP0 hjP1,
    pairing_closure_left Φ (fun i v => Φ (cone (-1) (qN i) v)) 1 π π' hjP0 hjP1] at M
  -- the reversed cone arcs of the outside term
  have eR : ∀ {κ : Type} [Fintype κ] (a : κ → ℝ → ℝ × ℝ × ℝ),
      pairing a (fun i v => Φ (cone (-1) (qN i) (1 - v))) =
        -pairing a (fun i v => Φ (cone (-1) (qN i) v)) := fun a =>
    pairing_comp_one_sub_right a fun i v => Φ (cone (-1) (qN i) v)
  have eRz : pairing zP (fun i v => Φ (cone (-1) (qN i) (1 - v))) =
      -pairing zP (fun i v => Φ (cone (-1) (qN i) v)) :=
    pairing_comp_one_sub_right zP fun i v => Φ (cone (-1) (qN i) v)
  have eL : ∀ {κ : Type} [Fintype κ] (b : κ → ℝ → ℝ × ℝ × ℝ),
      pairing (fun i v => Φ (cone 1 (qP i) (1 - v))) b =
        -pairing (fun i v => Φ (cone 1 (qP i) v)) b := fun b =>
    pairing_comp_one_sub_left (fun i v => Φ (cone 1 (qP i) v)) b
  have eLz : pairing (fun i v => Φ (cone 1 (qP i) (1 - v))) zN =
      -pairing (fun i v => Φ (cone 1 (qP i) v)) zN :=
    pairing_comp_one_sub_left (fun i v => Φ (cone 1 (qP i) v)) zN
  simp only [outsideTerm, pairing_sumElim_left, pairing_sumElim_right, eR, eRz, eL, eLz]
  linarith

end GaussLinking
