/-
Bands of one strand: the band sum is the vertex sum.
-/
import Canon.Lemmas.ColoredJones.Tail.BandNetwork
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.StateCircles.TwoCycles

/-!
# The band sum of single strands

Every code has an orientation: choose one of the two directions of each of its strands.  For an
orientation, a state of bands of one strand of colour `N` is a state of colour `N` of the code,
the out count at a head being `N` less the out count at the tail, and its weight is the weight in
the vertex sum: at each crossing the two weights differ by symbols `(q)` of the four ends, which
cancel along the arcs.

## Main results

* `Diagram.PD.exists_orientation`: every code has an orientation.
* `Diagram.PD.bandSum_singleton`: the band sum of single strands is the vertex sum.
-/

open Finset PowerSeries

namespace StateCircles

/-- Some function is reversed by two involutions without fixed points. -/
theorem exists_reversed {H : Type*} [Fintype H] {α τ : Equiv.Perm H} (hα : ∀ x, α (α x) = x)
    (hαf : ∀ x, α x ≠ x) (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x) :
    ∃ m : H → Bool, (∀ x, m (α x) = !m x) ∧ ∀ x, m (τ x) = !m x := by
  classical
  let P := τ * α
  let cls : H → Quotient (circleSetoid α τ) := Quotient.mk _
  let m : H → Bool := fun x => decide (P.SameCycle (cls x).out x)
  have hor : ∀ x, P.SameCycle (cls x).out x ∨ P.SameCycle (α (cls x).out) x := fun x =>
    (circleSetoid_iff_sameCycle hα hτ _ _).1 (Quotient.exact (Quotient.out_eq (cls x)))
  have hclsα : ∀ x, cls (α x) = cls x := fun x =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left α τ x))
  have hclsP : ∀ x, cls (P x) = cls x := fun x => by
    refine Quotient.sound (Setoid.symm' _ ?_)
    have h := circleSetoid_zpow α τ x 1
    rwa [zpow_one] at h
  have h1 : ∀ x, m (α x) = !m x := by
    intro x
    simp only [m, hclsα]
    rcases hor x with h | h
    · have h' : ¬ P.SameCycle (cls x).out (α x) := fun h2 =>
        not_sameCycle_alpha hα hαf hτ hτf x (h.symm.trans h2)
      simp [h, h']
    · have h' : P.SameCycle (cls x).out (α x) := by
        have := (sameCycle_alpha_iff hα hτ (α (cls x).out) x).2 h
        rwa [hα] at this
      have h'' : ¬ P.SameCycle (cls x).out x := fun h2 =>
        not_sameCycle_alpha hα hαf hτ hτf x (h2.symm.trans h')
      simp [h', h'']
  refine ⟨m, h1, fun x => ?_⟩
  have h2 : m (P (α x)) = m (α x) := by simp only [m, hclsP, Equiv.Perm.sameCycle_apply_right]
  rw [← h1 x, ← h2]
  simp [P, hα]

end StateCircles

namespace Diagram

namespace PD

variable (D : PD)

/-- **Every code has an orientation.** -/
theorem exists_orientation : Nonempty D.Orientation := by
  obtain ⟨m, h1, h2⟩ := StateCircles.exists_reversed (α := D.edgePerm) (τ := D.oppPerm) D.edge_edge
    D.edge_ne D.opp_opp D.opp_ne
  exact ⟨⟨m, h1, h2, fun _ => true⟩⟩

variable (o : D.Orientation)

/-- The label of the strand through `Diagram.PD.outDart`. -/
theorem isOver_outDart (over : Bool) (c : D.Crossing) :
    D.isOver (D.outDart o over c) = over := by
  have hopp : ∀ d, D.isOver (D.opp d) = D.isOver d := by
    rintro ⟨c, i⟩
    rw [opp, show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have h0 : D.isOver (if D.isOver (c, 0) = over then (c, 0) else (c, 1)) = over := by
    split_ifs with h
    · exact h
    · rw [show (1 : ZMod 4) = 0 + 1 by rw [zero_add], D.isOver_rot]
      cases over <;> simp_all
  unfold outDart
  dsimp only
  split_ifs at h0 ⊢ <;> first | exact h0 | exact (hopp _).trans h0

/-- The crossing of `Diagram.PD.outDart`. -/
theorem outDart_fst (over : Bool) (c : D.Crossing) : (D.outDart o over c).1 = c := by
  unfold outDart
  dsimp only
  split_ifs <;> rfl

/-- The darts of a crossing, from the one at which the under strand leaves. -/
theorem exists_crossing_darts (c : D.Crossing) :
    ∃ p r : ZMod 4, D.outUnder o c = (c, p) ∧ D.outOver o c = (c, r) ∧
      D.isOver (c, p) = false ∧ D.isOver (c, p + 1) = true ∧
      ((D.crossingKind o c = true ∧ r = p + 1) ∨ (D.crossingKind o c = false ∧ r = p + 3)) := by
  obtain ⟨c₁, p, hp⟩ : ∃ c₁ p, D.outUnder o c = (c₁, p) := ⟨_, _, rfl⟩
  obtain ⟨c₂, r, hr⟩ : ∃ c₂ r, D.outOver o c = (c₂, r) := ⟨_, _, rfl⟩
  have h1 := D.outDart_fst o false c
  have h2 := D.outDart_fst o true c
  have h3 := D.isOver_outDart o false c
  have h4 := D.isOver_outDart o true c
  rw [outUnder] at hp
  rw [outOver] at hr
  rw [hp] at h1 h3
  rw [hr] at h2 h4
  obtain rfl := h1
  obtain rfl := h2
  refine ⟨p, r, hp, hr, h3, by rw [D.isOver_rot, h3]; rfl, ?_⟩
  have key : ∀ b : Bool, ∀ p r : ZMod 4, (decide (p = 1 ∨ p = 3) == b) = false →
      (decide (r = 1 ∨ r = 3) == b) = true → r = p + 1 ∨ r = p + 3 := by decide
  have hne : ∀ i : ZMod 4, i + 3 ≠ i + 1 := by decide
  rw [isOver_eq] at h3 h4
  rcases key _ p r h3 h4 with h | h
  · exact Or.inl ⟨by simp [crossingKind, outOver, outUnder, hp, hr, rot, h], h⟩
  · exact Or.inr ⟨by simp [crossingKind, outOver, outUnder, hp, hr, rot, h, hne], h⟩

/-- A sum around a crossing, started at any of its darts. -/
theorem sum_eq_around {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) (p : ZMod 4) :
    ∑ i, f i = f p + f (p + 1) + f (p + 2) + f (p + 3) := by
  rw [← Equiv.sum_comp (Equiv.addLeft p) f]
  exact (Fin.sum_univ_four fun i : ZMod 4 => f (p + i)).trans (by
    show f (p + 0) + f (p + 1) + f (p + 2) + f (p + 3) = _
    rw [add_zero])

/-- A product around a crossing, started at any of its darts. -/
theorem prod_eq_around {M : Type*} [CommMonoid M] (f : ZMod 4 → M) (p : ZMod 4) :
    ∏ i, f i = f p * f (p + 1) * f (p + 2) * f (p + 3) := by
  rw [← Equiv.prod_comp (Equiv.addLeft p) f]
  exact (Fin.prod_univ_four fun i : ZMod 4 => f (p + i)).trans (by
    show f (p + 0) * f (p + 1) * f (p + 2) * f (p + 3) = _
    rw [add_zero])

variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)

/-- The symbols at the ends of the arcs by which a crossing kernel differs from the weight in the
vertex sum. -/
noncomputable def endSymbol (N : ℕ) (m : D.Dart → ℕ) (d : D.Dart) : Rˣ :=
  if o.out d then qUnit φ (N - m d) else (qUnit φ (m d))⁻¹

/-- The end symbols cancel along the arcs. -/
theorem prod_endSymbol {N : ℕ} {m : D.Dart → ℕ} (he : ∀ d, m d + m (D.edge d) = N) :
    ∏ d, D.endSymbol o φ N m d = 1 :=
  prod_involution (fun d _ => D.edge d)
    (fun d _ => by
      have h1 := he d
      simp only [endSymbol, o.out_edge]
      rcases Bool.eq_false_or_eq_true (o.out d) with h | h
      · rw [h, show N - m d = m (D.edge d) by omega]
        simp
      · rw [h, show N - m (D.edge d) = m d by omega]
        simp)
    (fun d _ _ => D.edge_ne d) (fun d _ => mem_univ _) fun d _ => D.edge_edge d

/-- The weight in the vertex sum of one crossing, without the turning of the arcs. -/
noncomputable def localFactor (N : ℕ) (m : D.Dart → ℕ) (c : D.Crossing) : R :=
  ((A ^ ((N : ℤ) ^ 2 -
        2 * D.underSum (fun d => ((N : ℤ) - m d) * m (D.bPartner d)) c) *
      η ^ (2 * (D.underSum (fun d => (m d : ℤ)) c - N)) : Rˣ) : R) *
    φ ((∏ i : ZMod 4, if D.isOver (c, i) = false then
        qPochhammerSelf X (m (c, i)) * invOfUnit (qPochhammerSelf X (N - m (c, i))) 1 else 1) *
      invOfUnit (qPochhammerSelf X (D.underSum m c - N)) 1)

/-- The product of the local factors is the weight without the turning of the arcs. -/
theorem prod_localFactor {N : ℕ} (m : D.Dart → ℕ) :
    ∏ c, D.localFactor η A φ N m c =
      ((A ^ D.weightAExponent N (fun d => (m d : ℤ)) *
          η ^ (2 * D.transferSum N fun d => (m d : ℤ)) : Rˣ) : R) * φ (D.vertexSeries N m) := by
  have hpow : ∀ (g : D.Crossing → ℤ) (u : Rˣ), ∏ c, u ^ g c = u ^ ∑ c, g c := fun g u => by
    induction (univ : Finset D.Crossing) using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
  have hser : φ (D.vertexSeries N m) = ∏ c : D.Crossing,
      φ ((∏ i : ZMod 4, if D.isOver (c, i) = false then
        qPochhammerSelf X (m (c, i)) * invOfUnit (qPochhammerSelf X (N - m (c, i))) 1 else 1) *
      invOfUnit (qPochhammerSelf X (D.underSum m c - N)) 1) := by
    rw [← map_prod, prod_mul_distrib, ← Fintype.prod_prod_type (f := fun d : D.Dart =>
      if D.isOver d = false then qPochhammerSelf X (m d) *
        invOfUnit (qPochhammerSelf X (N - m d)) 1 else 1), ← prod_filter]
    rfl
  simp only [localFactor, weightAExponent, transferSum, cornerForm, sum_underDarts, hser,
    prod_mul_distrib, ← Units.coe_prod, hpow, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **One crossing of single strands.** -/
theorem crossingKernel_eq_localFactor {N : ℕ} {m : D.Dart → ℕ}
    (he : ∀ d, m d + m (D.edge d) = N) (c : D.Crossing) :
    crossingKernel η A φ (D.crossingKind o c) N N (m (D.inUnder o c)) (m (D.inOver o c))
        (m (D.outUnder o c)) (m (D.outOver o c)) =
      if ∑ i : ZMod 4, m (c, i) = 2 * N ∧ N ≤ D.underSum m c then
        D.localFactor η A φ N m c * ((∏ i : ZMod 4, D.endSymbol o φ N m (c, i) : Rˣ) : R)
      else 0 := by
  obtain ⟨p, r, hxd, hyd, hov, hov', hkind⟩ := D.exists_crossing_darts o c
  have hxo : o.out (c, p) = true := hxd ▸ D.out_outDart o false c
  have hyo : o.out (c, r) = true := hyd ▸ D.out_outDart o true c
  have hao : o.out (c, p + 2) = false := by
    have := o.out_opp (c, p)
    rwa [hxo] at this
  have hbo : o.out (c, r + 2) = false := by
    have := o.out_opp (c, r)
    rwa [hyo] at this
  have hu : m (D.inUnder o c) = N - m (c, p + 2) := by
    have h := he (c, p + 2)
    simp only [inUnder, hxd, opp]
    omega
  have hv : m (D.inOver o c) = N - m (c, r + 2) := by
    have h := he (c, r + 2)
    simp only [inOver, hyd, opp]
    omega
  have hle : ∀ d, m d ≤ N := fun d => by have := he d; omega
  rw [hu, hv, hxd, hyd]
  have hov2 : D.isOver (c, p + 2) = false := by
    rw [show p + 2 = p + 1 + 1 by ring, D.isOver_rot, hov']; rfl
  have hov3 : D.isOver (c, p + 3) = true := by
    rw [show p + 3 = p + 2 + 1 by ring, D.isOver_rot, hov2]; rfl
  have hU : D.underSum m c = m (c, p) + m (c, p + 2) := by
    simp [underSum, sum_eq_around _ p, hov, hov', hov2, hov3]
  have hUz : D.underSum (fun d => (m d : ℤ)) c = (m (c, p) : ℤ) + m (c, p + 2) := by
    rw [← cast_underSum, hU, Nat.cast_add]
  have hS : ∑ i : ZMod 4, m (c, i) = m (c, p) + m (c, p + 2) + (m (c, r) + m (c, r + 2)) := by
    rw [sum_eq_around _ p]
    rcases hkind with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [show p + 1 + 2 = p + 3 by ring]; omega
    · rw [show p + 3 + 2 = p + 1 by
        have : ∀ i : ZMod 4, i + 3 + 2 = i + 1 := by decide
        exact this p]
      omega
  by_cases hC : ∑ i : ZMod 4, m (c, i) = 2 * N ∧ N ≤ D.underSum m c
  swap
  · rw [if_neg hC, crossingKernel_eq_zero]
    rw [hS, hU] at hC
    have := hle (c, p); have := hle (c, p + 2); have := hle (c, r); have := hle (c, r + 2)
    omega
  rw [if_pos hC]
  rw [hS, hU] at hC
  have := hle (c, p); have := hle (c, p + 2); have := hle (c, r); have := hle (c, r + 2)
  rw [crossingKernel_of_eq (u := N - m (c, p + 2)) (k := m (c, p) + m (c, p + 2) - N)
    (y := m (c, r)) (w := m (c, r + 2)) (z := N - m (c, p)) _ (by omega) (by omega) (by omega)
    (by omega), crossingValue, localFactor, hUz, hU]
  have hseries : φ ((∏ i : ZMod 4, if D.isOver (c, i) = false then
        qPochhammerSelf X (m (c, i)) * invOfUnit (qPochhammerSelf X (N - m (c, i))) 1 else 1) *
      invOfUnit (qPochhammerSelf X (m (c, p) + m (c, p + 2) - N)) 1) =
      ((qUnit φ (m (c, p)) * (qUnit φ (N - m (c, p)))⁻¹ *
        (qUnit φ (m (c, p + 2)) * (qUnit φ (N - m (c, p + 2)))⁻¹) *
        (qUnit φ (m (c, p) + m (c, p + 2) - N))⁻¹ : Rˣ) : R) := by
    rw [prod_eq_around _ p, if_pos hov, if_neg (by simp [hov']), if_pos hov2,
      if_neg (by simp [hov3]), mul_one, mul_one]
    simp only [qUnit, qUnitSeries, Units.val_mul, Units.coe_map, Units.coe_map_inv,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_mul, Units.inv_mk]
  have hends : ∏ i : ZMod 4, D.endSymbol o φ N m (c, i) =
      qUnit φ (N - m (c, p)) * (qUnit φ (m (c, p + 2)))⁻¹ *
        (qUnit φ (N - m (c, r)) * (qUnit φ (m (c, r + 2)))⁻¹) := by
    rw [prod_eq_around _ p]
    rcases hkind with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [show p + 1 + 2 = p + 3 by ring] at hbo ⊢
      simp only [endSymbol, hxo, hyo, hao, hbo, if_true, Bool.false_eq_true, if_false]
      ac_rfl
    · have h5 : p + 3 + 2 = p + 1 := by
        have : ∀ i : ZMod 4, i + 3 + 2 = i + 1 := by decide
        exact this p
      rw [h5] at hbo ⊢
      simp only [endSymbol, hxo, hyo, hao, hbo, if_true, Bool.false_eq_true, if_false]
      ac_rfl
  have hratio : crossingRatio φ (N - m (c, p + 2)) (m (c, p) + m (c, p + 2) - N) (m (c, r + 2)) =
      ((qUnit φ (m (c, p)) * (qUnit φ (N - m (c, p)))⁻¹ *
          (qUnit φ (m (c, p + 2)) * (qUnit φ (N - m (c, p + 2)))⁻¹) *
          (qUnit φ (m (c, p) + m (c, p + 2) - N))⁻¹ *
        (qUnit φ (N - m (c, p)) * (qUnit φ (m (c, p + 2)))⁻¹ *
          (qUnit φ (N - m (c, r)) * (qUnit φ (m (c, r + 2)))⁻¹)) : Rˣ) : R) := by
    rw [crossingRatio,
      show N - m (c, p + 2) + (m (c, p) + m (c, p + 2) - N) = m (c, p) by omega,
      show m (c, r + 2) + (m (c, p) + m (c, p + 2) - N) = N - m (c, r) by omega]
    congr 1
    simp only [mul_inv_rev]
    generalize qUnit φ (m (c, p)) = P₁
    generalize qUnit φ (N - m (c, p)) = P₂
    generalize qUnit φ (m (c, p + 2)) = P₃
    generalize qUnit φ (N - m (c, p + 2)) = P₄
    generalize qUnit φ (m (c, p) + m (c, p + 2) - N) = P₅
    generalize qUnit φ (N - m (c, r)) = P₆
    generalize qUnit φ (m (c, r + 2)) = P₇
    have e : P₂⁻¹ * P₂ = 1 := inv_mul_cancel P₂
    have e' : P₃ * P₃⁻¹ = 1 := mul_inv_cancel P₃
    calc P₁ * P₆ * (P₇⁻¹ * (P₄⁻¹ * P₅⁻¹)) =
        P₁ * (P₂⁻¹ * P₂) * (P₃ * P₃⁻¹) * P₄⁻¹ * P₅⁻¹ * (P₆ * P₇⁻¹) := by
          rw [e, e', mul_one, mul_one]; ac_rfl
      _ = _ := by ac_rfl
  have hexp : crossingExponent (D.crossingKind o c) ((N - m (c, p + 2) : ℕ) : ℤ)
      ((m (c, p) + m (c, p + 2) - N : ℕ) : ℤ) (m (c, r + 2)) (m (c, r))
      ((N - m (c, p) : ℕ) : ℤ) =
      (N : ℤ) ^ 2 - 2 * D.underSum (fun d => ((N : ℤ) - m d) * m (D.bPartner d)) c := by
    have hb : D.bPartner (c, p) = (c, p + 3) ∧ D.bPartner (c, p + 2) = (c, p + 1) := by
      have h1 : ∀ i : ZMod 4, i - 1 = i + 3 ∧ i + 2 - 1 = i + 1 := by decide
      constructor
      · rw [bPartner, smooth, if_neg (by simp [hov])]
        exact Prod.ext rfl (h1 p).1
      · rw [bPartner, smooth, if_neg (by simp [hov2])]
        exact Prod.ext rfl (h1 p).2
    simp only [underSum, sum_eq_around _ p, hov, hov', hov2, hov3, hb.1, hb.2, if_true,
      Bool.true_eq_false, if_false, crossingExponent]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]
    rcases hkind with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · rw [show p + 1 + 2 = p + 3 by ring] at *
      rw [hk, cond_true]
      have hC' : (m (c, p) : ℤ) + m (c, p + 2) + (m (c, p + 1) + m (c, p + 3)) = 2 * N := by
        exact_mod_cast hC.1
      linear_combination (N : ℤ) * hC'
    · have h5 : p + 3 + 2 = p + 1 := by
        have : ∀ i : ZMod 4, i + 3 + 2 = i + 1 := by decide
        exact this p
      have hC' : (m (c, p) : ℤ) + m (c, p + 2) + (m (c, p + 3) + m (c, p + 1)) = 2 * N := by
        have h6 := hC.1
        rw [h5] at h6
        exact_mod_cast h6
      rw [h5] at *
      rw [hk, cond_false]
      linear_combination (N : ℤ) * hC'
  rw [monomialAt, hexp, hratio, hseries, hends,
    show (2 : ℤ) * ((m (c, p) + m (c, p + 2) - N : ℕ) : ℤ) =
      2 * ((m (c, p) : ℤ) + m (c, p + 2) - N) by omega, mul_assoc]
  simp only [Units.val_mul, mul_assoc]

/-- The states of the band of one strand of colour `N`, as numbers at the darts. -/
theorem sum_bandAssignment_singleton {M : Type*} [AddCommMonoid M] (N : ℕ)
    (F : (D.Dart → ℕ) → M) :
    ∑ s : D.BandAssignment o (fun _ => [N]),
        F (fun d => if h : o.out d = true then ((s _ ⟨d, h, rfl⟩).1 : ℕ) else
          N - ((s (D.componentOf (D.edge d)) ⟨D.edge d, by rw [o.out_edge]; simp [h], rfl⟩).1 : ℕ))
      = ∑ m ∈ (Fintype.piFinset fun _ : D.Dart => range (N + 1)).filter
          fun m => ∀ d, m d + m (D.edge d) = N, F m := by
  classical
  refine sum_bij' (fun s _ => fun d => if h : o.out d = true then ((s _ ⟨d, h, rfl⟩).1 : ℕ) else
      N - ((s (D.componentOf (D.edge d)) ⟨D.edge d, by rw [o.out_edge]; simp [h], rfl⟩).1 : ℕ))
    (fun m hm _ e => (⟨m e.1, Fintype.mem_piFinset.1 (mem_filter.1 hm).1 e.1 |> mem_range.1⟩, ()))
    (fun s _ => ?_) (fun m _ => mem_univ _) (fun s _ => ?_) (fun m hm => ?_) (fun _ _ => rfl)
  · refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun d => mem_range.2 ?_, fun d => ?_⟩
    · split_ifs with h
      · exact (s _ _).1.2
      · omega
    · have hlt : ∀ i e, ((s i e).1 : ℕ) < N + 1 := fun i e => (s i e).1.2
      by_cases h : o.out d = true
      · have h' : ¬ o.out (D.edge d) = true := by rw [o.out_edge, h]; simp
        dsimp only
        rw [dif_pos h, dif_neg h']
        have key : ∀ d' (hd' : o.out d' = true), d' = d →
            ((s _ ⟨d', hd', rfl⟩).1 : ℕ) = ((s _ ⟨d, h, rfl⟩).1 : ℕ) := by
          rintro d' hd' rfl; rfl
        rw [key _ (by rw [D.edge_edge]; exact h) (D.edge_edge d)]
        have := hlt _ ⟨d, h, rfl⟩
        omega
      · have h' : o.out (D.edge d) = true := by rw [o.out_edge]; simp [h]
        dsimp only
        rw [dif_neg h, dif_pos h']
        have := hlt _ ⟨D.edge d, h', rfl⟩
        omega
  · funext i e
    obtain ⟨d, hd, rfl⟩ := e
    simp only [dif_pos hd]
  · funext d
    have h2 := (mem_filter.1 hm).2 d
    dsimp only
    split_ifs with h
    · rfl
    · omega

/-- **The band sum of single strands is the vertex sum.** -/
theorem bandSum_singleton {τ : D.Dart → ℤ} (hτ : ∀ d, τ (D.edge d) = -τ d) (N : ℕ) :
    D.bandSum o η A φ τ (fun _ => [N]) = D.vertexSum η A φ τ N := by
  classical
  have hloop : ∏ _k : Fin D.loops, (([N] : List ℕ).map (loopWeight η)).prod =
      (loopWeight η N : R) ^ D.loops := by simp
  rw [bandSum, vertexSum, hloop]
  congr 1
  set W : (D.Dart → ℕ) → R := fun m =>
    ((η ^ ∑ d, τ d * (m d : ℤ) : Rˣ) : R) * ∏ c, crossingKernel η A φ (D.crossingKind o c) N N
      (m (D.inUnder o c)) (m (D.inOver o c)) (m (D.outUnder o c)) (m (D.outOver o c)) with hW
  have hweight : ∀ s : D.BandAssignment o (fun _ => [N]), D.bandWeight o η A φ τ (fun _ => [N]) s =
      W fun d => if h : o.out d = true then ((s _ ⟨d, h, rfl⟩).1 : ℕ) else
        N - ((s (D.componentOf (D.edge d)) ⟨D.edge d, by rw [o.out_edge]; simp [h], rfl⟩).1 :
          ℕ) := by
    intro s
    have hgen : ∀ (i : D.Component) (d : D.Dart) (hd : o.out d = true) (hi : D.componentOf d = i),
        ((s _ ⟨d, hd, rfl⟩).1 : ℕ) = ((s i ⟨d, hd, hi⟩).1 : ℕ) := by
      rintro i d hd rfl; rfl
    simp only [hW, bandWeight, bandCrossing, bandKernel_singleton]
    congr 1
    · let g : D.Dart → ℤ := fun d => if h : o.out d = true then
        τ d * (2 * ((s _ ⟨d, h, rfl⟩).1 : ℕ) - (N : ℤ)) else 0
      have h1 : (D.bandTurn o η τ (fun _ => [N]) s : R) = ((η ^ ∑ d, g d : Rˣ) : R) := by
        rw [bandTurn, ← sum_fiberwise univ D.componentOf g]
        have hpow : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ),
            ∏ e, ((η ^ f e : Rˣ) : R) = ((η ^ ∑ e, f e : Rˣ) : R) := by
          intro ι _ f
          rw [← Units.coe_prod]
          congr 1
          induction (univ : Finset ι) using Finset.cons_induction with
          | empty => simp
          | cons a t ha ih => rw [sum_cons, prod_cons, zpow_add, ih]
        rw [← hpow]
        refine prod_congr rfl fun i _ => ?_
        rw [hpow, ← sum_filter_add_sum_filter_not (univ.filter fun d => D.componentOf d = i)
          fun d => o.out d = true, filter_filter, filter_filter,
          sum_eq_zero (s := univ.filter fun d => D.componentOf d = i ∧ ¬ o.out d = true)
            fun d hd => dif_neg (mem_filter.1 hd).2.2, add_zero,
          sum_subtype (p := fun d => o.out d = true ∧ D.componentOf d = i)
            (univ.filter fun d => D.componentOf d = i ∧ o.out d = true)
            (fun d => by simp [and_comm]) g]
        congr 2
        refine sum_congr rfl fun e _ => ?_
        obtain ⟨d, hd, rfl⟩ := e
        simp only [g, dif_pos hd, bandCharge, add_zero]
      have h2 : ∑ d, g d = ∑ d, τ d * ((if h : o.out d = true then ((s _ ⟨d, h, rfl⟩).1 : ℕ) else
          N - ((s (D.componentOf (D.edge d)) ⟨D.edge d, by rw [o.out_edge]; simp [h], rfl⟩).1 :
            ℕ) : ℕ) : ℤ) := by
        set M : D.Dart → ℤ := fun d => τ d * ((if h : o.out d = true then
          ((s _ ⟨d, h, rfl⟩).1 : ℕ) else N - ((s (D.componentOf (D.edge d)) ⟨D.edge d,
            by rw [o.out_edge]; simp [h], rfl⟩).1 : ℕ) : ℕ) : ℤ) with hM
        have h4 : ∀ d, (if o.out d = true then M d + M (D.edge d) else 0) = g d := by
          intro d
          by_cases h : o.out d = true
          · have h' : ¬ o.out (D.edge d) = true := by rw [o.out_edge, h]; simp
            have key : ∀ d' (hd' : o.out d' = true), d' = d →
                ((s _ ⟨d', hd', rfl⟩).1 : ℕ) = ((s _ ⟨d, h, rfl⟩).1 : ℕ) := by
              rintro d' hd' rfl; rfl
            rw [if_pos h, hM]
            simp only [g, dif_pos h, dif_neg h', hτ]
            rw [key _ (by rw [D.edge_edge]; exact h) (D.edge_edge d), Nat.cast_sub (Nat.lt_succ_iff.1 (s _ ⟨d, h, rfl⟩).1.2)]
            ring
          · rw [if_neg h]
            simp only [g, dif_neg h]
        rw [← sum_congr rfl fun d _ => h4 d]
        have h5 : ∑ d, (if o.out d = true then M (D.edge d) else 0) =
            ∑ d, if o.out d = true then 0 else M d := by
          rw [← Equiv.sum_comp D.edgePerm fun d => if o.out d = true then 0 else M d]
          refine sum_congr rfl fun d _ => ?_
          show _ = if o.out (D.edge d) = true then 0 else M (D.edge d)
          rw [o.out_edge]
          cases o.out d <;> simp
        calc ∑ d, (if o.out d = true then M d + M (D.edge d) else 0)
            = ∑ d, ((if o.out d = true then M d else 0) +
                if o.out d = true then M (D.edge d) else 0) :=
              sum_congr rfl fun d _ => by split <;> simp
          _ = ∑ d, ((if o.out d = true then M d else 0) + if o.out d = true then 0 else M d) := by
              rw [sum_add_distrib, sum_add_distrib, h5]
          _ = ∑ d, M d := sum_congr rfl fun d _ => by split <;> simp
      rw [h1, h2]
    · refine prod_congr rfl fun c _ => ?_
      rw [dif_pos (D.out_inUnder o c), dif_pos (D.out_inOver o c),
        dif_pos (show o.out (D.outUnder o c) = true from D.out_outDart o false c),
        dif_pos (show o.out (D.outOver o c) = true from D.out_outDart o true c),
        hgen _ _ (D.out_inUnder o c) (D.componentOf_inUnder o c),
        hgen _ _ (D.out_inOver o c) (D.componentOf_inOver o c)]
  rw [sum_congr rfl fun s _ => hweight s, D.sum_bandAssignment_singleton o N W]
  have hsub : D.vertexStates N = ((Fintype.piFinset fun _ : D.Dart => range (N + 1)).filter
      fun m => ∀ d, m d + m (D.edge d) = N).filter
        fun m => ∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N ∧ N ≤ D.underSum m c := by
    rw [vertexStates, filter_filter]
    refine filter_congr fun m _ => ?_
    exact ⟨fun h => ⟨h.1, fun c => ⟨h.2.1 c, h.2.2 c⟩⟩,
      fun h => ⟨h.1, fun c => (h.2 c).1, fun c => (h.2 c).2⟩⟩
  conv_rhs => rw [hsub, sum_filter]
  refine sum_congr rfl fun m hm => ?_
  have he := (mem_filter.1 hm).2
  simp only [hW, D.crossingKernel_eq_localFactor o η A φ he]
  rw [Fintype.prod_ite_zero]
  split_ifs with h
  · have hG : ∏ c : D.Crossing, ((∏ i : ZMod 4, D.endSymbol o φ N m (c, i) : Rˣ) : R) = 1 := by
      rw [← Units.coe_prod, ← Fintype.prod_prod_type (f := D.endSymbol o φ N m),
        D.prod_endSymbol o φ he, Units.val_one]
    rw [prod_mul_distrib, hG, mul_one, prod_localFactor, vertexWeight, weightTurnExponent,
      zpow_add, ← mul_assoc]
    simp only [Units.val_mul]
    ring
  · rw [mul_zero]

end PD

end Diagram
