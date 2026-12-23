import Canon.Algebra.Vertex.Conformal.Basic
import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Correlator

/-!
# Conformal covariance of the free boson on a circle

The correlators are covariant under fractional linear maps. The weights of a vertex operator are
half the squares of its momenta, and those of the product of the two currents are one and one.
-/

open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace ComplementaryLemmas.CompactBoson

variable {g : SL(2, ℂ)} {R : ℝ} {l : List (Label × ℂ)} {z w : ℂ}

/-- The denominator of a fractional linear map. -/
def denom (g : SL(2, ℂ)) (z : ℂ) : ℂ := g 1 0 * z + g 1 1

/-- A fractional linear map. -/
def mobius (g : SL(2, ℂ)) (z : ℂ) : ℂ := (g 0 0 * z + g 0 1) / denom g z

theorem mobius_sub_mobius (hz : denom g z ≠ 0) (hw : denom g w ≠ 0) :
    mobius g z - mobius g w = (z - w) / (denom g z * denom g w) := by
  have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.det_coe
  rw [mobius, mobius, div_sub_div _ _ hz hw]
  congr 1
  rw [denom, denom]
  linear_combination (z - w) * h

/-- The inner product of the charges of two fields, for sums of weights. -/
def energy (R : ℝ) (f f' : Label) : ℝ :=
  (momenta R f).1 * (momenta R f').1 + (momenta R f).2 * (momenta R f').2

/-- The inner product of the charges of two fields, for spins. -/
def spinProduct (f f' : Label) : ℤ :=
  (charge f).1 * (charge f').2 + (charge f).2 * (charge f').1

/-- The factor by which one field of a pair changes. -/
def frameFactor (u : ℂ) (e : ℝ) (k : ℤ) : ℂ := ((‖u‖ ^ (-e) : ℝ) : ℂ) * (u / ‖u‖) ^ (-k)

theorem pairFactor_mobius (R : ℝ) {q r : Label × ℂ} (hq : denom g q.2 ≠ 0) (hr : denom g r.2 ≠ 0) :
    pairFactor R (q.1, mobius g q.2) (r.1, mobius g r.2) = pairFactor R q r *
      (frameFactor (denom g q.2) (energy R q.1 r.1) (spinProduct q.1 r.1) *
        frameFactor (denom g r.2) (energy R r.1 q.1) (spinProduct r.1 q.1)) := by
  have h1 : energy R r.1 q.1 = energy R q.1 r.1 := by
    rw [energy, energy]
    ring
  have h2 : spinProduct r.1 q.1 = spinProduct q.1 r.1 := by
    rw [spinProduct, spinProduct]
    ring
  have h3 : (mobius g q.2 - mobius g r.2) / ‖mobius g q.2 - mobius g r.2‖ =
      (q.2 - r.2) / ‖q.2 - r.2‖ * (denom g q.2 / ‖denom g q.2‖)⁻¹ *
        (denom g r.2 / ‖denom g r.2‖)⁻¹ := by
    rw [mobius_sub_mobius hq hr, norm_div, norm_mul]
    push_cast
    field_simp
  have h4 : ‖mobius g q.2 - mobius g r.2‖ ^ energy R q.1 r.1 = ‖q.2 - r.2‖ ^ energy R q.1 r.1 *
      (‖denom g q.2‖ ^ (-energy R q.1 r.1) * ‖denom g r.2‖ ^ (-energy R q.1 r.1)) := by
    rw [mobius_sub_mobius hq hr, norm_div, norm_mul, Real.div_rpow (norm_nonneg _) (by positivity),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_neg (norm_nonneg _),
      Real.rpow_neg (norm_nonneg _), ← mul_inv, div_eq_mul_inv]
  rw [pairFactor, pairFactor, frameFactor, frameFactor, h1, h2]
  dsimp only
  rw [← energy, ← spinProduct, h3, h4, mul_zpow, mul_zpow, inv_zpow', inv_zpow']
  push_cast
  ring

/-- A product over pairs with additional factors for the two entries of each pair. -/
theorem pairProd_mul {α M : Type*} [CommMonoid M] (e F : α → α → M) (l : List α) :
    pairProd (fun a b => e a b * (F a b * F b a)) l * (l.map fun a => F a a).prod =
      pairProd e l * (l.map fun a => (l.map (F a)).prod).prod := by
  induction l with
  | nil => simp [pairProd]
  | cons a l ih =>
    simp only [pairProd, List.map_cons, List.prod_cons, List.prod_map_mul]
    calc _ = (l.map (e a)).prod * (l.map (F a)).prod * (l.map fun b => F b a).prod * F a a *
        (pairProd (fun a b => e a b * (F a b * F b a)) l * (l.map fun a => F a a).prod) := by
          ac_rfl
      _ = _ := by
          rw [ih]
          ac_rfl

theorem frameFactor_zero (u : ℂ) : frameFactor u 0 0 = 1 := by
  simp [frameFactor]

theorem frameFactor_add {u : ℂ} (hu : u ≠ 0) (e e' : ℝ) (k k' : ℤ) :
    frameFactor u (e + e') (k + k') = frameFactor u e k * frameFactor u e' k' := by
  have h : u / ‖u‖ ≠ 0 := div_ne_zero hu (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu))
  rw [frameFactor, neg_add, neg_add, Real.rpow_add (norm_pos_iff.2 hu), zpow_add₀ h, frameFactor,
    frameFactor]
  push_cast
  ring

/-- The factors of one field against a neutral family multiply to one. -/
theorem prod_frameFactor {u : ℂ} (hu : u ≠ 0) (R : ℝ) (f : Label) (l : List (Label × ℂ)) :
    (l.map fun r => frameFactor u (energy R f r.1) (spinProduct f r.1)).prod =
      frameFactor u (l.map fun r => energy R f r.1).sum (l.map fun r => spinProduct f r.1).sum := by
  induction l with
  | nil => simp [frameFactor_zero]
  | cons q l ih => rw [List.map_cons, List.prod_cons, ih, ← frameFactor_add hu]; rfl

theorem sum_energy (R : ℝ) (f : Label) (hl : (l.map fun q => charge q.1).sum = 0) :
    (l.map fun r => energy R f r.1).sum = 0 :=
  sum_map_charge ((AddMonoidHom.mulLeft (momenta R f).1).comp
      ((AddMonoidHom.fst ℝ ℝ).comp (FreeBoson.momentumWinding R)) +
    (AddMonoidHom.mulLeft (momenta R f).2).comp
      ((AddMonoidHom.snd ℝ ℝ).comp (FreeBoson.momentumWinding R))) hl

theorem sum_spinProduct (f : Label) (hl : (l.map fun q => charge q.1).sum = 0) :
    (l.map fun r => spinProduct f r.1).sum = 0 :=
  sum_map_charge ((AddMonoidHom.mulLeft (charge f).1).comp (AddMonoidHom.snd ℤ ℤ) +
    (AddMonoidHom.mulLeft (charge f).2).comp (AddMonoidHom.fst ℤ ℤ)) hl

/-- The image of a configuration under a fractional linear map. -/
def move (g : SL(2, ℂ)) (l : List (Label × ℂ)) : List (Label × ℂ) :=
  l.map fun q => (q.1, mobius g q.2)

theorem pairProd_map {α β M : Type*} [Monoid M] (e : β → β → M) (f : α → β) (l : List α) :
    pairProd e (l.map f) = pairProd (fun a b => e (f a) (f b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, pairProd, ih, List.map_map, pairProd]
    rfl

theorem pairProd_congr {α M : Type*} [Monoid M] {e e' : α → α → M} {l : List α}
    (h : ∀ a ∈ l, ∀ b ∈ l, e a b = e' a b) : pairProd e l = pairProd e' l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pairProd, pairProd, ih fun b hb c hc =>
      h b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc),
      List.map_congr_left fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem a hb)]

/-- The covariance of the factor of the vertex operators. -/
theorem pairProd_move (R : ℝ) (hl : (l.map fun q => charge q.1).sum = 0)
    (hg : ∀ q ∈ l, denom g q.2 ≠ 0) : pairProd (pairFactor R) l =
      (l.map fun q => frameFactor (denom g q.2) (energy R q.1 q.1) (spinProduct q.1 q.1)).prod *
        pairProd (pairFactor R) (move g l) := by
  have h1 := pairProd_mul (pairFactor R) (fun q r : Label × ℂ =>
    frameFactor (denom g q.2) (energy R q.1 r.1) (spinProduct q.1 r.1)) l
  have h2 : (l.map fun q => (l.map fun r =>
      frameFactor (denom g q.2) (energy R q.1 r.1) (spinProduct q.1 r.1)).prod).prod = 1 :=
    List.prod_eq_one fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      rw [prod_frameFactor (hg q hq), sum_energy R q.1 hl, sum_spinProduct q.1 hl, frameFactor_zero]
  rw [h2, mul_one] at h1
  rw [← h1, mul_comm, move, pairProd_map]
  congr 1
  exact pairProd_congr fun q hq r hr => (pairFactor_mobius R (hg q hq) (hg r hr)).symm

/-- The current is covariant up to a term proportional to the total charge. -/
theorem current_move_aux (p : Label → ℝ) {a : ℂ} (ha : denom g a ≠ 0)
    (hg : ∀ q ∈ l, denom g q.2 ≠ 0) (hp : ∀ q ∈ l, q.2 = a → p q.1 = 0) :
    current p (move g l) (mobius g a) = denom g a ^ 2 * current p l a -
      g 1 0 * denom g a * ((l.map fun q => p q.1).sum : ℝ) := by
  induction l with
  | nil => simp [current, move]
  | cons q l ih =>
    have h1 := ih (fun r hr => hg r (List.mem_cons_of_mem q hr))
      fun r hr => hp r (List.mem_cons_of_mem q hr)
    have hq := hg q List.mem_cons_self
    have h2 : (p q.1 : ℂ) / (mobius g a - mobius g q.2) =
        denom g a ^ 2 * (p q.1 / (a - q.2)) - g 1 0 * denom g a * p q.1 := by
      rcases eq_or_ne q.2 a with h | h
      · simp [hp q List.mem_cons_self h]
      · have h3 : a - q.2 ≠ 0 := sub_ne_zero.2 h.symm
        rw [mobius_sub_mobius ha hq]
        field_simp
        rw [denom, denom]
        ring
    simp only [current, move, List.map_cons, List.sum_cons] at h1 ⊢
    rw [h1, h2]
    push_cast
    ring

/-- The covariance of the part of the holomorphic currents. -/
theorem currentPart_move {p : Label → ℝ} (hp : p none = 0) (hs : (l.map fun q => p q.1).sum = 0)
    (hl : l.Pairwise fun q r => q.2 ≠ r.2) (hg : ∀ q ∈ l, denom g q.2 ≠ 0) :
    currentPart p (move g l) =
      (∏ a ∈ marginalPoints l, denom g a ^ 2) * currentPart p l := by
  have h1 : marginalPoints (move g l) = (marginalPoints l).image (mobius g) := by
    ext z
    simp [mem_marginalPoints, move]
  have h2 : ∀ a ∈ marginalPoints l, denom g a ≠ 0 := fun a ha => hg _ (mem_marginalPoints.1 ha)
  rw [currentPart, h1, currentPart]
  refine wick_of_eq_mul propagator_comm propagator_comm (fun a ha b hb hab => ?_) (fun a ha => ?_)
    fun a ha b hb hab => ?_
  · have h3 := mobius_sub_mobius (h2 a ha) (h2 b hb)
    rw [hab, sub_self, eq_comm, div_eq_zero_iff] at h3
    exact sub_eq_zero.1 (h3.resolve_right (mul_ne_zero (h2 a ha) (h2 b hb)))
  · rw [current_move_aux p (h2 a ha) hg fun q hq hqa => ?_, hs, Complex.ofReal_zero, mul_zero,
      sub_zero]
    have h3 : (l.map Prod.snd).Nodup := List.pairwise_map.2 hl
    rw [List.inj_on_of_nodup_map h3 hq (mem_marginalPoints.1 ha) hqa, hp]
  · rw [propagator, mobius_sub_mobius (h2 a ha) (h2 b hb), propagator]
    have := sub_ne_zero.2 hab
    have := h2 a ha
    have := h2 b hb
    field_simp

/-- The conformal weights of the fields. -/
def weights (R : ℝ) (f : Label) : ℝ × ℝ := f.elim (1, 1) (FreeBoson.conformalWeight R)

/-- The factor of a field in the library's convention. -/
theorem conformalFactor_weights (g : SL(2, ℂ)) (hR : R ≠ 0) (f : Label) (z : ℂ) :
    CFT.conformalFactor g (weights R f).1 (weights R f).2 z =
      frameFactor (denom g z) (energy R f f) (spinProduct f f) *
        if f = none then (((‖denom g z‖ ^ 4)⁻¹ : ℝ) : ℂ) else 1 := by
  rcases f with _ | n
  · have h1 : frameFactor (denom g z) (energy R none none) (spinProduct none none) = 1 := by
      simp [frameFactor, energy, spinProduct, momenta, charge]
    rw [h1, one_mul, if_pos rfl, CFT.conformalFactor, ← denom]
    simp only [weights, Option.elim_none, sub_self, mul_zero, Complex.ofReal_zero,
      Complex.cpow_zero, mul_one]
    rw [show (-2 * (1 + 1) : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast]
  · have h1 : energy R (some n) (some n) =
        2 * ((weights R (some n)).1 + (weights R (some n)).2) := by
      simp only [energy, momenta, charge, weights, Option.elim_some, Option.getD_some,
        FreeBoson.conformalWeight]
      ring
    have h2 : ((spinProduct (some n) (some n) : ℤ) : ℝ) =
        2 * ((weights R (some n)).1 - (weights R (some n)).2) := by
      simp only [spinProduct, charge, weights, Option.elim_some, Option.getD_some,
        FreeBoson.conformalWeight, FreeBoson.momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      push_cast
      field_simp
      ring
    rw [if_neg (by simp), mul_one, CFT.conformalFactor, ← denom, frameFactor, h1, neg_mul, neg_mul,
      ← h2, ← Int.cast_neg, ← Complex.cpow_intCast]
    push_cast
    rfl

/-- The factors of the products of currents. -/
theorem prod_marginalPoints (hl : l.Pairwise fun q r => q.2 ≠ r.2) (f : ℂ → ℂ) :
    (l.map fun q => if q.1 = none then f q.2 else 1).prod = ∏ a ∈ marginalPoints l, f a := by
  have h : ((l.filter fun q => q.1 = none).map Prod.snd).Nodup :=
    List.pairwise_map.2 (hl.filter _)
  rw [List.prod_map_ite, marginalPoints, List.prod_toFinset f h, List.map_map, List.map_const',
    List.prod_replicate, one_pow, mul_one]
  rfl

/-- **Conformal covariance of the correlators.** -/
theorem correlator_covariant (hR : R ≠ 0) (hl : l.Pairwise fun q r => q.2 ≠ r.2)
    (hg : ∀ q ∈ l, denom g q.2 ≠ 0) : correlator R l =
      (l.map fun q => CFT.conformalFactor g (weights R q.1).1 (weights R q.1).2 q.2).prod *
        correlator R (move g l) := by
  have h1 : ((move g l).map fun q => charge q.1) = l.map fun q => charge q.1 := by
    rw [move, List.map_map]
    rfl
  by_cases hs : (l.map fun q => charge q.1).sum = 0
  · have h2 := currentPart_move (p := fun f => (momenta R f).1) (by simp [momenta, charge])
      (sum_map_charge ((AddMonoidHom.fst ℝ ℝ).comp (FreeBoson.momentumWinding R)) hs) hl hg
    have h3 := currentPart_move (p := fun f => (momenta R f).2) (by simp [momenta, charge])
      (sum_map_charge ((AddMonoidHom.snd ℝ ℝ).comp (FreeBoson.momentumWinding R)) hs) hl hg
    have h4 : (∏ a ∈ marginalPoints l, (((‖denom g a‖ ^ 4)⁻¹ : ℝ) : ℂ)) *
        ((∏ a ∈ marginalPoints l, denom g a ^ 2) *
          conj (∏ a ∈ marginalPoints l, denom g a ^ 2)) = 1 := by
      rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun a ha => ?_
      have h5 : (‖denom g a‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg _ (mem_marginalPoints.1 ha)))
      rw [map_pow, ← mul_pow, Complex.mul_conj']
      push_cast
      field_simp
    rw [correlator, correlator, h1, if_pos hs, if_pos hs, h2, h3, pairProd_move R hs hg]
    simp only [conformalFactor_weights g hR, List.prod_map_mul,
      prod_marginalPoints hl fun a => (((‖denom g a‖ ^ 4)⁻¹ : ℝ) : ℂ)]
    set A := currentPart (fun f => (momenta R f).1) l
    set B := currentPart (fun f => (momenta R f).2) l
    set E := pairProd (pairFactor R) (move g l)
    set F := (l.map fun q =>
      frameFactor (denom g q.2) (energy R q.1 q.1) (spinProduct q.1 q.1)).prod
    rw [map_mul]
    linear_combination (-A * conj B * F * E) * h4
  · rw [correlator, correlator, h1, if_neg hs, if_neg hs, mul_zero]

end ComplementaryLemmas.CompactBoson
