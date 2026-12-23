/-
Removal of a kink: a strand that makes one extra turn close to the axis can be pulled straight.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.Knot.ArcReplace
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Perm.RemoveNone

/-!
# Removal of a kink

A link that winds around the vertical axis may contain a kink: one of its components leaves the
other strands, makes one full turn close to the axis while it rises, and comes back.  Such a
kink can be pulled straight.  This is the geometric content of the stabilisation move of
Markov: the closed braid of `β σₙ^{±1}` on `n + 1` strands is the closed braid of `β` with one
kink.

## Main results

* `Braid.exists_staircase`: a smooth monotone function that rises by `1` in every full turn and
  is locally constant outside a given arc.
* `Braid.KinkRelated ε L L'`: after a change of parameters `L'` differs from `L` only by an arc
  next to the axis along which, as along the arc of `L`, `ε z` increases.
* `Braid.KinkRelated.isotopic`: such links are isotopic.
* `Braid.kinkRelated_of_kink`: the kink for two links whose long components are given
  in cylindrical coordinates.
* `Braid.kinkRelated_of_isConfLoop_kink`: the kink for the links swept by two loops of
  configurations, one with the strands `Option A` and a monodromy that sends a strand `a₀` to
  the new strand `none`, the other with the strands `A` and the monodromy in which `none` is cut
  out.

The proof reparametrises the long component by a staircase, so that it agrees with the short
one outside an arc inside a solid cylinder around the axis, in which the height increases along
both arcs; the arc is then replaced by `Knot.Link.isotopic_of_arc`.
-/

open scoped ContDiff Manifold

namespace Braid

/-- A smooth staircase: a smooth monotone function on the line that rises by `1` with every full
turn, vanishes on `[0, a]` and equals `1` on `[b, 2π)`. -/
theorem exists_staircase {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * Real.pi) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ Monotone S ∧ (∀ t, S (t + 2 * Real.pi) = S t + 1) ∧
      (∀ t ∈ Set.Icc 0 a, S t = 0) ∧ ∀ t ∈ Set.Ico b (2 * Real.pi), S t = 1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hφ : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * step a b t :=
    contDiff_const.mul (contDiff_step a b)
  obtain ⟨Φ, hΦ, hΦs, hΦe⟩ := exists_reparam_extension hφ
    (fun θ hθ => by rw [step_of_le hab (hθ.trans ha), mul_zero])
    (fun θ hθ => by rw [step_of_ge hab (hb.trans hθ), mul_one])
  have hΦk : ∀ (θ₀ : ℝ) (k : ℤ), θ₀ ∈ Set.Ico 0 (2 * Real.pi) →
      Φ (θ₀ + k * (2 * Real.pi)) = 2 * Real.pi * step a b θ₀ + k * (2 * Real.pi) := by
    intro θ₀ k hθ₀
    rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi hΦs, hΦe θ₀ hθ₀]
  have hmono : Monotone Φ := by
    intro x y hxy
    obtain ⟨kx, x₀, hx₀, rfl⟩ := exists_int_mul_add_mem_Ico x
    obtain ⟨ky, y₀, hy₀, rfl⟩ := exists_int_mul_add_mem_Ico y
    rw [hΦk x₀ kx hx₀, hΦk y₀ ky hy₀]
    have h0x := step_nonneg a b x₀
    have h1x := step_le_one a b x₀
    have h0y := step_nonneg a b y₀
    have h1y := step_le_one a b y₀
    rcases lt_trichotomy kx ky with hk | hk | hk
    · have hk' : (kx : ℝ) + 1 ≤ ky := by exact_mod_cast hk
      nlinarith
    · subst hk
      have hle : x₀ ≤ y₀ := by linarith
      have := monotone_step hab hle
      nlinarith
    · have hk' : (ky : ℝ) + 1 ≤ kx := by exact_mod_cast hk
      nlinarith [hx₀.1, hx₀.2, hy₀.1, hy₀.2]
  refine ⟨fun t => Φ t / (2 * Real.pi), hΦ.div_const _, fun x y hxy => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact div_le_div_of_nonneg_right (hmono hxy) hpi.le
  · simp only [hΦs]
    field_simp
  · have hb' : a < 2 * Real.pi := hab.trans_le hb
    simp only [hΦe t ⟨ht.1, ht.2.trans_lt hb'⟩, step_of_le hab ht.2, mul_zero, zero_div]
  · simp only [hΦe t ⟨(ha.trans hab.le).trans ht.1, ht.2⟩, step_of_ge hab ht.1, mul_one]
    field_simp

/-- The squared distance from the axis of a point given in cylindrical coordinates. -/
theorem ClosedBraid.cyl_sq_add_sq (p : ℝ × ℝ) (θ : ℝ) :
    ClosedBraid.cyl p θ 0 ^ 2 + ClosedBraid.cyl p θ 1 ^ 2 = p.1 ^ 2 := by
  rw [ClosedBraid.cyl_apply_zero, ClosedBraid.cyl_apply_one]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The solid cylinder of radius `ρ` around the vertical axis is convex. -/
theorem convex_solidCylinder (ρ : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

/-- The link `L'`, after a change of parameters, differs from `L` only along an arc over which
both links lie in the solid cylinder of radius `ρ` around the axis with `ε z` increasing, while
the rest of `L` lies outside this cylinder: `L'` is `L` with a kink next to the axis. -/
def KinkRelated (ε : ℝ) {m : ℕ}
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (c₀ : Fin m) (a b ρ : ℝ),
    (∀ i t, (i = c₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) →
      L'.reparam φ hφ hpos hper i t = L i t ∧ ρ ^ 2 < L i t 0 ^ 2 + L i t 1 ^ 2) ∧
      ∀ K ∈ [L, L'.reparam φ hφ hpos hper], ∀ t ∈ Set.Icc a b,
        K c₀ t 0 ^ 2 + K c₀ t 1 ^ 2 ≤ ρ ^ 2 ∧ 0 < ε * deriv (K c₀) t 2

/-- A kink can be pulled straight. -/
theorem KinkRelated.isotopic {ε : ℝ} {m : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : KinkRelated ε L L') : L.IsotopicB L' := by
  obtain ⟨φ, hφ, hpos, hper, c₀, a, b, ρ, hoff, hon⟩ := h
  refine (Knot.Link.isotopic_of_arc L (L'.reparam φ hφ hpos hper) c₀ (a := a) (b := b)
    (fun i t h => (hoff i t h).1) (convex_solidCylinder ρ)
    (fun t ht => (hon _ (List.mem_cons_self ..) t ht).1)
    (fun t ht => (hon _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) t ht).1)
    (fun i t h => not_le.2 (hoff i t h).2) (ε • EuclideanSpace.proj (2 : Fin 3))
    (fun t ht => (hon _ (List.mem_cons_self ..) t ht).2)
    (fun t ht => (hon _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) t ht).2)).trans
    (Knot.Link.isotopic_reparam L' φ hφ hpos hper).symm

open ClosedBraid in
/-- **A kink, for links.**  Let `L` and `L'` be links in `ℝ³` that agree except on
the component `c₀`.  This component of `L` runs `d` times around the vertical axis, at the radius
`r₀ Θ` and the height `z₀ Θ` when it has turned through the angle `Θ`; that of `L'` runs `d + 1`
times around the axis, at the radius `r₁ Θ` and the height `z₁ Θ`.  Assume that the two curves
agree up to the angle `ΘE` and that from the angle `ΘX` on the first agrees with the second one
turn later.  Assume that in between both stay within the distance `ρ` from the axis, with height
increasing along both (if `ε > 0`) or decreasing along both (if `ε < 0`), and that all other
points of `L` are farther than `ρ` from the axis.  Then the extra turn of `L'` around the axis is
a kink on `L`. -/
theorem kinkRelated_of_kink {m : ℕ}
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) (c₀ : Fin m)
    {d : ℕ} (hd : 0 < d) {r₀ z₀ r₁ z₁ : ℝ → ℝ} (hz₀ : Differentiable ℝ z₀)
    (hz₁ : Differentiable ℝ z₁)
    (hL : ∀ t, L c₀ t = cyl (r₀ (d * t), z₀ (d * t)) (d * t))
    (hL' : ∀ t, L' c₀ t = cyl (r₁ ((d + 1) * t), z₁ ((d + 1) * t)) ((d + 1) * t))
    (hother : ∀ c, c ≠ c₀ → ∀ t, L' c t = L c t)
    {ΘE ΘX ρ ε : ℝ} (hE : 0 < ΘE) (hEX : ΘE < ΘX) (hX : ΘX < d * (2 * Real.pi))
    (h1 : ∀ Θ ∈ Set.Icc 0 ΘE, r₁ Θ = r₀ Θ ∧ z₁ Θ = z₀ Θ)
    (h2 : ∀ Θ ∈ Set.Ico ΘX (d * (2 * Real.pi)),
      r₁ (Θ + 2 * Real.pi) = r₀ Θ ∧ z₁ (Θ + 2 * Real.pi) = z₀ Θ)
    (h3 : ∀ Θ ∈ Set.Icc ΘE (ΘX + 2 * Real.pi), |r₁ Θ| ≤ ρ ∧ 0 < ε * deriv z₁ Θ)
    (h4 : ∀ Θ ∈ Set.Icc ΘE ΘX, |r₀ Θ| ≤ ρ ∧ 0 < ε * deriv z₀ Θ)
    (hout : ∀ c t, (c = c₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc (ΘE / d) (ΘX / d)) →
      ρ ^ 2 < (L c t 0) ^ 2 + (L c t 1) ^ 2) :
    KinkRelated ε L L' := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  -- the ends of the arc, as parameters of the component of `L`
  have ha : 0 < ΘE / d := div_pos hE hd'
  have hab : ΘE / d < ΘX / d := div_lt_div_of_pos_right hEX hd'
  have hb : ΘX / d < 2 * Real.pi := by
    rw [div_lt_iff₀ hd']
    linarith
  have hda : (d : ℝ) * (ΘE / d) = ΘE := by field_simp
  have hdb : (d : ℝ) * (ΘX / d) = ΘX := by field_simp
  obtain ⟨S, hS, hSmono, hSs, hS0, hS1⟩ := exists_staircase ha.le hab hb.le
  have hSd : ∀ t, 0 ≤ deriv S t := fun t => hSmono.deriv_nonneg
  have hSder : ∀ t, HasDerivAt S (deriv S t) t := fun t =>
    ((hS.differentiable (by simp)) t).hasDerivAt
  -- the reparametrisation of the long component that absorbs the extra turn
  let φ : Fin m → ℝ → ℝ := fun c t =>
    if c = c₀ then (d * t + 2 * Real.pi * S t) / (d + 1) else t
  have hφ₀ : ∀ t, φ c₀ t = (d * t + 2 * Real.pi * S t) / (d + 1) := fun t => if_pos rfl
  have hφne : ∀ c, c ≠ c₀ → ∀ t, φ c t = t := fun c hc t => if_neg hc
  have hφsm : ∀ c, ContDiff ℝ ∞ (φ c) := by
    intro c
    by_cases hc : c = c₀
    · have : φ c = fun t => (d * t + 2 * Real.pi * S t) / (d + 1) := by
        funext t
        simp only [φ, if_pos hc]
      rw [this]
      exact ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hS)).div_const _
    · have : φ c = fun t => t := by
        funext t
        simp only [φ, if_neg hc]
      rw [this]
      exact contDiff_id
  have hφder : ∀ t, HasDerivAt (φ c₀) ((d * 1 + 2 * Real.pi * deriv S t) / (d + 1)) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul (d : ℝ)).add
      ((hSder t).const_mul (2 * Real.pi))).div_const ((d : ℝ) + 1)
    have hfun : φ c₀ = fun t => (d * t + 2 * Real.pi * S t) / (d + 1) := funext hφ₀
    rw [hfun]
    exact h
  have hφpos : ∀ c t, 0 < deriv (φ c) t := by
    intro c t
    by_cases hc : c = c₀
    · subst hc
      rw [(hφder t).deriv]
      have := hSd t
      have h2 : 0 ≤ 2 * Real.pi * deriv S t := mul_nonneg hpi.le this
      exact div_pos (by linarith) hd1
    · have : φ c = fun t => t := by
        funext t
        simp only [φ, if_neg hc]
      rw [this]
      simp
  have hφper : ∀ c t, φ c (t + 2 * Real.pi) = φ c t + 2 * Real.pi := by
    intro c t
    by_cases hc : c = c₀
    · subst hc
      rw [hφ₀, hφ₀, hSs]
      field_simp
      ring
    · rw [hφne c hc, hφne c hc]
  let K := L'.reparam φ hφsm hφpos hφper
  have hK : ∀ c t, K c t = L' c (φ c t) := fun c t => rfl
  have hKc₀ : ∀ t, K c₀ t = cyl (r₁ (d * t + 2 * Real.pi * S t),
      z₁ (d * t + 2 * Real.pi * S t)) (d * t + 2 * Real.pi * S t) := by
    intro t
    have h : ((d : ℝ) + 1) * φ c₀ t = d * t + 2 * Real.pi * S t := by
      rw [hφ₀]
      field_simp
    rw [hK, hL', h]
  -- the staircase on the arc
  have hSab : ∀ t ∈ Set.Icc (ΘE / d) (ΘX / d), 0 ≤ S t ∧ S t ≤ 1 := by
    intro t ht
    have h0 := hS0 (ΘE / d) ⟨ha.le, le_rfl⟩
    have h1' := hS1 (ΘX / d) ⟨le_rfl, hb⟩
    exact ⟨h0 ▸ hSmono ht.1, h1' ▸ hSmono ht.2⟩
  -- off the arc the reparametrised link is the short one
  have hagree₀ : ∀ t₀ ∈ Set.Ico 0 (2 * Real.pi), t₀ ∉ Set.Icc (ΘE / d) (ΘX / d) →
      K c₀ t₀ = L c₀ t₀ := by
    intro t₀ ht₀ hnot
    rw [hKc₀, hL]
    rcases lt_or_ge t₀ (ΘE / d) with hlt | hge
    · rw [hS0 t₀ ⟨ht₀.1, hlt.le⟩, mul_zero, add_zero]
      have hmem : (d : ℝ) * t₀ ∈ Set.Icc 0 ΘE :=
        ⟨mul_nonneg hd'.le ht₀.1, by rw [← hda]; exact mul_le_mul_of_nonneg_left hlt.le hd'.le⟩
      rw [(h1 _ hmem).1, (h1 _ hmem).2]
    · have hgt : ΘX / d < t₀ := by
        by_contra hcon
        exact hnot ⟨hge, not_lt.1 hcon⟩
      rw [hS1 t₀ ⟨hgt.le, ht₀.2⟩, mul_one]
      have hmem : (d : ℝ) * t₀ ∈ Set.Ico ΘX (d * (2 * Real.pi)) :=
        ⟨by rw [← hdb]; exact mul_le_mul_of_nonneg_left hgt.le hd'.le,
          mul_lt_mul_of_pos_left ht₀.2 hd'⟩
      have hcyl := cyl_add_int_mul_two_pi (r₀ (d * t₀), z₀ (d * t₀)) (d * t₀) 1
      rw [Int.cast_one, one_mul] at hcyl
      rw [(h2 _ hmem).1, (h2 _ hmem).2, hcyl]
  have hagree : ∀ i t, (i = c₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc (ΘE / d) (ΘX / d)) →
      K i t = L i t := by
    intro i t h
    by_cases hi : i = c₀
    · subst hi
      obtain ⟨k, t₀, ht₀, rfl⟩ := exists_int_mul_add_mem_Ico t
      have hnot : t₀ ∉ Set.Icc (ΘE / d) (ΘX / d) := by
        have := h rfl (-k)
        push_cast at this
        rwa [show t₀ + k * (2 * Real.pi) + -(k : ℝ) * (2 * Real.pi) = t₀ by ring] at this
      rw [(K.periodic i).int_mul k t₀, (L.periodic i).int_mul k t₀]
      exact hagree₀ t₀ ht₀ hnot
    · rw [hK, hφne i hi, hother i hi]
  -- the solid cylinder and the height
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ε • EuclideanSpace.proj (2 : Fin 3)
  have hℓ : ∀ x : EuclideanSpace ℝ (Fin 3), ℓ x = ε * x 2 := fun x => rfl
  have hsq : ∀ {x : ℝ}, |x| ≤ ρ → x ^ 2 ≤ ρ ^ 2 := fun h => sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  suffices h : (∀ t ∈ Set.Icc (ΘE / d) (ΘX / d), L c₀ t 0 ^ 2 + L c₀ t 1 ^ 2 ≤ ρ ^ 2) ∧
      (∀ t ∈ Set.Icc (ΘE / d) (ΘX / d), K c₀ t 0 ^ 2 + K c₀ t 1 ^ 2 ≤ ρ ^ 2) ∧
      (∀ t ∈ Set.Icc (ΘE / d) (ΘX / d), 0 < ℓ (deriv (L c₀) t)) ∧
      ∀ t ∈ Set.Icc (ΘE / d) (ΘX / d), 0 < ℓ (deriv (K c₀) t) by
    refine ⟨φ, hφsm, hφpos, hφper, c₀, ΘE / d, ΘX / d, ρ,
      fun i t hi => ⟨hagree i t hi, hout i t hi⟩, fun J hJ t ht => ?_⟩
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact ⟨h.1 t ht, h.2.2.1 t ht⟩
    · obtain rfl := List.mem_singleton.1 hJ
      exact ⟨h.2.1 t ht, h.2.2.2 t ht⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · -- the short arc lies in the solid cylinder
    have hmem : (d : ℝ) * t ∈ Set.Icc ΘE ΘX :=
      ⟨by rw [← hda]; exact mul_le_mul_of_nonneg_left ht.1 hd'.le,
        by rw [← hdb]; exact mul_le_mul_of_nonneg_left ht.2 hd'.le⟩
    rw [hL, cyl_sq_add_sq]
    exact hsq (h4 _ hmem).1
  · -- the kink lies in the solid cylinder
    obtain ⟨hS0', hS1'⟩ := hSab t ht
    have hmem : (d : ℝ) * t + 2 * Real.pi * S t ∈ Set.Icc ΘE (ΘX + 2 * Real.pi) := by
      have h5 : ΘE ≤ (d : ℝ) * t := by
        rw [← hda]; exact mul_le_mul_of_nonneg_left ht.1 hd'.le
      have h6 : (d : ℝ) * t ≤ ΘX := by
        rw [← hdb]; exact mul_le_mul_of_nonneg_left ht.2 hd'.le
      constructor <;> nlinarith
    rw [hKc₀, cyl_sq_add_sq]
    exact hsq (h3 _ hmem).1
  · -- the height increases along the short arc
    have hmem : (d : ℝ) * t ∈ Set.Icc ΘE ΘX :=
      ⟨by rw [← hda]; exact mul_le_mul_of_nonneg_left ht.1 hd'.le,
        by rw [← hdb]; exact mul_le_mul_of_nonneg_left ht.2 hd'.le⟩
    have hder1 : HasDerivAt (fun s => ℓ (L c₀ s)) (ℓ (deriv (L c₀) t)) t :=
      ℓ.hasFDerivAt.comp_hasDerivAt t
        (((L.contDiff c₀).differentiable (by simp)) t).hasDerivAt
    have hfun : (fun s => ℓ (L c₀ s)) = fun s => ε * z₀ (d * s) := by
      funext s
      rw [hℓ, hL, cyl_apply_two]
    have hder2 : HasDerivAt (fun s => ε * z₀ (d * s)) (ε * (deriv z₀ (d * t) * (d * 1))) t :=
      (((hz₀ _).hasDerivAt).comp t ((hasDerivAt_id t).const_mul (d : ℝ))).const_mul ε
    rw [hfun] at hder1
    rw [hder1.unique hder2, ← mul_assoc]
    exact mul_pos (h4 _ hmem).2 (by linarith)
  · -- the height increases along the kink
    obtain ⟨hS0', hS1'⟩ := hSab t ht
    have hmem : (d : ℝ) * t + 2 * Real.pi * S t ∈ Set.Icc ΘE (ΘX + 2 * Real.pi) := by
      have h5 : ΘE ≤ (d : ℝ) * t := by
        rw [← hda]; exact mul_le_mul_of_nonneg_left ht.1 hd'.le
      have h6 : (d : ℝ) * t ≤ ΘX := by
        rw [← hdb]; exact mul_le_mul_of_nonneg_left ht.2 hd'.le
      constructor <;> nlinarith
    have hder1 : HasDerivAt (fun s => ℓ (K c₀ s)) (ℓ (deriv (K c₀) t)) t :=
      ℓ.hasFDerivAt.comp_hasDerivAt t
        (((K.contDiff c₀).differentiable (by simp)) t).hasDerivAt
    have hfun : (fun s => ℓ (K c₀ s)) = fun s => ε * z₁ (d * s + 2 * Real.pi * S s) := by
      funext s
      rw [hℓ, hKc₀, cyl_apply_two]
    have hder2 : HasDerivAt (fun s => ε * z₁ (d * s + 2 * Real.pi * S s))
        (ε * (deriv z₁ (d * t + 2 * Real.pi * S t) * (d * 1 + 2 * Real.pi * deriv S t))) t :=
      (((hz₁ _).hasDerivAt).comp t
        (((hasDerivAt_id t).const_mul (d : ℝ)).add
          ((hSder t).const_mul (2 * Real.pi)))).const_mul ε
    rw [hfun] at hder1
    rw [hder1.unique hder2, ← mul_assoc]
    have h7 : 0 ≤ 2 * Real.pi * deriv S t := mul_nonneg hpi.le (hSd t)
    exact mul_pos (h3 _ hmem).2 (by linarith)

section Unrolled

variable {A : Type*} {π' : Equiv.Perm (Option A)} {a₀ : A} {g : A → ℝ → ℝ}
  {g' : Option A → ℝ → ℝ}

/-- A strand whose cycle misses the strand that continues as the new strand is the same in the
loop with the new strand and in the loop without it, at all angles. -/
theorem eq_of_forall_zpow_ne (ha₀ : π' (some a₀) = none)
    (hg : ∀ a θ, g a (θ + 2 * Real.pi) = g (Equiv.removeNone π' a) θ)
    (hg' : ∀ x θ, g' x (θ + 2 * Real.pi) = g' (π' x) θ)
    (hsame : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Ico 0 (2 * Real.pi), g' (some a) θ = g a θ) {x : A}
    (hx : ∀ j : ℤ, (Equiv.removeNone π' ^ j) x ≠ a₀) (Θ : ℝ) : g' (some x) Θ = g x Θ := by
  obtain ⟨j, θ, hθ, rfl⟩ := exists_int_mul_add_mem_Ico Θ
  rw [shift_int_mul hg' j, shift_int_mul hg j, Equiv.Perm.zpow_apply_some_of_forall_ne ha₀ hx,
    hsame _ (hx j) θ hθ]

/-- Before the kink: up to the angle `θE` of its last turn before it continues as the new strand,
and during the preceding turns of its cycle, the strand `a₀` is the same in both loops. -/
theorem eq_of_le_entry (ha₀ : π' (some a₀) = none)
    (hg : ∀ a θ, g a (θ + 2 * Real.pi) = g (Equiv.removeNone π' a) θ)
    (hg' : ∀ x θ, g' x (θ + 2 * Real.pi) = g' (π' x) θ)
    (hsame : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Ico 0 (2 * Real.pi), g' (some a) θ = g a θ)
    {θE : ℝ} (hE : θE < 2 * Real.pi) (hin : ∀ θ ∈ Set.Icc 0 θE, g' (some a₀) θ = g a₀ θ)
    {Θ : ℝ}
    (h1 : -(2 * Real.pi) * (Function.minimalPeriod (Equiv.removeNone π') a₀ - 1) ≤ Θ)
    (h2 : Θ ≤ θE) : g' (some a₀) Θ = g a₀ Θ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set d := Function.minimalPeriod (Equiv.removeNone π') a₀ with hd
  obtain ⟨j, θ, hθ, rfl⟩ := exists_int_mul_add_mem_Ico Θ
  have hj0 : j ≤ 0 := by
    by_contra hcon
    have : (1 : ℝ) ≤ j := by exact_mod_cast not_le.1 hcon
    nlinarith [hθ.1]
  have hjd : -(d : ℤ) < j := by
    by_contra hcon
    have : (j : ℝ) ≤ -(d : ℝ) := by exact_mod_cast not_lt.1 hcon
    nlinarith [hθ.2]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -(i : ℤ) := ⟨(-j).toNat, by omega⟩
  have hid : i < d := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp only [Nat.cast_zero, neg_zero, Int.cast_zero, zero_mul, add_zero] at h2 ⊢
    exact hin θ ⟨hθ.1, h2⟩
  · have hne : ∀ l : ℕ, 0 < l → l ≤ i → (Equiv.removeNone π' ^ (-(l : ℤ))) a₀ ≠ a₀ := by
      intro l hl hli hcon
      have h3 := (Equiv.Perm.zpow_apply_eq_self_iff_minimalPeriod_dvd _ a₀ _).1 hcon
      rw [dvd_neg, Int.natCast_dvd_natCast] at h3
      have := Nat.le_of_dvd hl h3
      omega
    rw [shift_int_mul hg' (-(i : ℤ)), shift_int_mul hg (-(i : ℤ)),
      Equiv.Perm.zpow_neg_apply_some ha₀ i hne, hsame _ (hne i hipos le_rfl) θ hθ]

/-- After the kink: from the angle `θX` on, and during the following turns of its cycle, the
strand `a₀` of the loop without the new strand is where the loop with the new strand is one turn
later. -/
theorem eq_of_exit_le (ha₀ : π' (some a₀) = none)
    (hg : ∀ a θ, g a (θ + 2 * Real.pi) = g (Equiv.removeNone π' a) θ)
    (hg' : ∀ x θ, g' x (θ + 2 * Real.pi) = g' (π' x) θ)
    (hsame : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Ico 0 (2 * Real.pi), g' (some a) θ = g a θ)
    {θX : ℝ} (hX : 0 ≤ θX) (hex : ∀ θ ∈ Set.Ico θX (2 * Real.pi), g' none θ = g a₀ θ)
    {Θ : ℝ} (h1 : θX ≤ Θ)
    (h2 : Θ < Function.minimalPeriod (Equiv.removeNone π') a₀ * (2 * Real.pi)) :
    g' (some a₀) (Θ + 2 * Real.pi) = g a₀ Θ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set d := Function.minimalPeriod (Equiv.removeNone π') a₀ with hd
  obtain ⟨j, θ, hθ, rfl⟩ := exists_int_mul_add_mem_Ico Θ
  have hj0 : 0 ≤ j := by
    by_contra hcon
    have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 hcon)
    nlinarith [hθ.2]
  have hjd : j < d := by
    by_contra hcon
    have : (d : ℝ) ≤ j := by exact_mod_cast not_lt.1 hcon
    nlinarith [hθ.1]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = (i : ℤ) := ⟨j.toNat, by omega⟩
  have hid : i < d := by omega
  rw [hg']
  simp only [Int.cast_natCast] at h1 ⊢
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp only [Nat.cast_zero, zero_mul, add_zero] at h1 ⊢
    rw [ha₀]
    exact hex θ ⟨h1, hθ.2⟩
  · have hne : ∀ l : ℕ, 0 < l → l < d → (Equiv.removeNone π' ^ l) a₀ ≠ a₀ := fun l hl hld =>
      Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hl.ne' hld
    have h3 : (π' ^ i) (π' (some a₀)) = some ((Equiv.removeNone π' ^ i) a₀) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ,
        Equiv.Perm.pow_succ_apply_some ha₀ i hipos fun l hl hli => hne l hl (hli.trans hid)]
    rw [shift_nat_mul hg' i, shift_nat_mul hg i, h3, hsame _ (hne i hipos hid) θ hθ]

end Unrolled

open ClosedBraid in
/-- **Removal of a kink, for loops of configurations.**  Let a loop of configurations on the
strands `Option A` have a monodromy `π'` that sends the strand `a₀` to the new strand `none`, and
let a second loop on the strands `A` have the monodromy `Equiv.removeNone π'`, in which `a₀`
continues directly as the strand after `none`.  Assume that over one turn the two loops agree on
the strands other than `a₀`, that `a₀` is the same in both up to the angle `θE`, and that from
the angle `θX` on the strand `a₀` of the second loop is the new strand of the first.  Assume that
in the first loop the strand `a₀` from `θE` on and the new strand up to `θX` (the kink) stay
within the distance `ρ` from the axis with increasing height (decreasing height if `ε < 0`), that
so does the strand `a₀` of the second loop between `θE` and `θX`, and that everything else in the
second loop is farther than `ρ` from the axis.  Then the link swept by the first loop is the link
swept by the second one, with the same starting strands, with a kink. -/
theorem kinkRelated_of_isConfLoop_kink {A : Type*} [Finite A] {π' : Equiv.Perm (Option A)}
    {r' z' : Option A → ℝ → ℝ} (hc' : IsConfLoop π' r' z') {r z : A → ℝ → ℝ}
    (hc : IsConfLoop (Equiv.removeNone π') r z) {a₀ : A} (ha₀ : π' (some a₀) = none)
    {θE θX ρ ε : ℝ} (hE : 0 < θE) (hEX : θE < θX) (hX : θX < 2 * Real.pi)
    (hsame : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
      r' (some a) θ = r a θ ∧ z' (some a) θ = z a θ)
    (hin : ∀ θ ∈ Set.Icc 0 θE, r' (some a₀) θ = r a₀ θ ∧ z' (some a₀) θ = z a₀ θ)
    (hex : ∀ θ ∈ Set.Ico θX (2 * Real.pi), r' none θ = r a₀ θ ∧ z' none θ = z a₀ θ)
    (hk1 : ∀ θ ∈ Set.Icc θE (2 * Real.pi),
      r' (some a₀) θ ≤ ρ ∧ 0 < ε * deriv (z' (some a₀)) θ)
    (hk2 : ∀ θ ∈ Set.Icc 0 θX, r' none θ ≤ ρ ∧ 0 < ε * deriv (z' none) θ)
    (harc : ∀ θ ∈ Set.Icc θE θX, r a₀ θ ≤ ρ ∧ 0 < ε * deriv (z a₀) θ)
    (hout : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ρ < r a θ)
    (hout₀ : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), θ ∉ Set.Icc θE θX → ρ < r a₀ θ)
    {m : ℕ} (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (f : Fin m → A) (hf : ∀ a, ∃! c, Equiv.Perm.SameCycle (Equiv.removeNone π') (f c) a)
    (hL : ∀ c t, L c t =
      cyl (r (f c) (Function.minimalPeriod (Equiv.removeNone π') (f c) * t),
        z (f c) (Function.minimalPeriod (Equiv.removeNone π') (f c) * t))
        (Function.minimalPeriod (Equiv.removeNone π') (f c) * t))
    (hL' : ∀ c t, L' c t =
      cyl (r' (some (f c)) (Function.minimalPeriod π' (some (f c)) * t),
        z' (some (f c)) (Function.minimalPeriod π' (some (f c)) * t))
        (Function.minimalPeriod π' (some (f c)) * t)) :
    KinkRelated ε L L' := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set π := Equiv.removeNone π' with hπ
  obtain ⟨c₀, hc₀, hc₀u⟩ := hf a₀
  set k := f c₀ with hk
  set d := Function.minimalPeriod π k with hd
  have hkper : k ∈ Function.periodicPts π := Function.Injective.mem_periodicPts π.injective k
  have hdpos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts hkper
  have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
  -- the number of turns after which the starting strand becomes `a₀`
  obtain ⟨i, hi⟩ := hc₀.exists_nat_pow_eq
  have hq : (π ^ (i % d)) k = a₀ := by
    rw [← hi, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  have hqd : i % d < d := Nat.mod_lt _ hdpos
  set q := i % d with hqdef
  obtain ⟨hfq, hda₀, hdk'⟩ := Equiv.Perm.minimalPeriod_some_of_pow_eq ha₀ hq hqd
  have hqd' : (q : ℝ) + 1 ≤ d := by exact_mod_cast hqd
  have hρ : 0 < ρ := lt_of_lt_of_le (hc.pos a₀ θE) (harc θE ⟨le_rfl, hEX.le⟩).1
  -- the starting strand, unrolled, is the strand `a₀` after `q` turns
  have hΘq : ∀ Θ : ℝ, Θ = Θ - q * (2 * Real.pi) + q * (2 * Real.pi) := fun Θ => by ring
  have hr₀ : ∀ Θ, r k Θ = r a₀ (Θ - q * (2 * Real.pi)) := fun Θ => by
    rw [← hq, ← shift_nat_mul hc.shift_r q k, ← hΘq]
  have hz₀ : ∀ Θ, z k Θ = z a₀ (Θ - q * (2 * Real.pi)) := fun Θ => by
    rw [← hq, ← shift_nat_mul hc.shift_z q k, ← hΘq]
  have hr₁ : ∀ Θ, r' (some k) Θ = r' (some a₀) (Θ - q * (2 * Real.pi)) := fun Θ => by
    rw [← hfq, ← shift_nat_mul hc'.shift_r q (some k), ← hΘq]
  have hz₁ : ∀ Θ, z' (some k) Θ = z' (some a₀) (Θ - q * (2 * Real.pi)) := fun Θ => by
    rw [← hfq, ← shift_nat_mul hc'.shift_z q (some k), ← hΘq]
  have hr₁' : ∀ Θ, r' (some a₀) Θ = r' none (Θ - 2 * Real.pi) := fun Θ => by
    rw [← ha₀, ← hc'.shift_r, sub_add_cancel]
  have hz₁' : ∀ Θ, z' (some a₀) Θ = z' none (Θ - 2 * Real.pi) := fun Θ => by
    rw [← ha₀, ← hc'.shift_z, sub_add_cancel]
  have hdz₀ : ∀ Θ, deriv (z k) Θ = deriv (z a₀) (Θ - q * (2 * Real.pi)) := fun Θ => by
    rw [show z k = fun Θ => z a₀ (Θ - q * (2 * Real.pi)) from funext hz₀]
    exact deriv_comp_sub_const (f := z a₀) _ _
  have hdz₁ : ∀ Θ, deriv (z' (some k)) Θ = deriv (z' (some a₀)) (Θ - q * (2 * Real.pi)) :=
    fun Θ => by
      rw [show z' (some k) = fun Θ => z' (some a₀) (Θ - q * (2 * Real.pi)) from funext hz₁]
      exact deriv_comp_sub_const (f := z' (some a₀)) _ _
  have hdz₁' : ∀ Θ, deriv (z' (some a₀)) Θ = deriv (z' none) (Θ - 2 * Real.pi) := fun Θ => by
    rw [show z' (some a₀) = fun Θ => z' none (Θ - 2 * Real.pi) from funext hz₁']
    exact deriv_comp_sub_const (f := z' none) _ _
  have hsr : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Ico 0 (2 * Real.pi), r' (some a) θ = r a θ :=
    fun a ha θ hθ => (hsame a ha θ hθ).1
  have hsz : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Ico 0 (2 * Real.pi), z' (some a) θ = z a θ :=
    fun a ha θ hθ => (hsame a ha θ hθ).2
  refine kinkRelated_of_kink L L' c₀ hdpos (r₀ := r k) (z₀ := z k) (r₁ := r' (some k))
    (z₁ := z' (some k)) ((hc.contDiff_z k).differentiable (by simp))
    ((hc'.contDiff_z (some k)).differentiable (by simp)) (hL c₀) (fun t => ?_)
    (fun c hcc t => ?_) (ΘE := q * (2 * Real.pi) + θE) (ΘX := q * (2 * Real.pi) + θX) (ρ := ρ)
    (ε := ε)
    (by positivity) (by linarith) (by nlinarith) (fun Θ hΘ => ?_) (fun Θ hΘ => ?_)
    (fun Θ hΘ => ?_) (fun Θ hΘ => ?_) (fun c t h => ?_)
  · -- the long component runs `d + 1` times around the axis
    rw [hL' c₀ t, hdk']
    push_cast
    rfl
  · -- the other components are the same
    have hx : ∀ j : ℤ, (π ^ j) (f c) ≠ a₀ := by
      intro j hj
      have hs : Equiv.Perm.SameCycle π (f c) a₀ := ⟨j, hj⟩
      exact hcc (hc₀u c hs)
    rw [hL' c t, hL c t, Equiv.Perm.minimalPeriod_some_of_forall_ne ha₀ hx,
      eq_of_forall_zpow_ne ha₀ hc.shift_r hc'.shift_r hsr hx,
      eq_of_forall_zpow_ne ha₀ hc.shift_z hc'.shift_z hsz hx]
  · -- before the kink
    have h1 : -(2 * Real.pi) * ((Function.minimalPeriod π a₀ : ℝ) - 1) ≤
        Θ - q * (2 * Real.pi) := by
      rw [hda₀]
      nlinarith [hΘ.1]
    have h2 : Θ - q * (2 * Real.pi) ≤ θE := by linarith [hΘ.2]
    rw [hr₁, hr₀, hz₁, hz₀]
    exact ⟨eq_of_le_entry ha₀ hc.shift_r hc'.shift_r hsr (hEX.trans hX) (fun θ hθ => (hin θ hθ).1)
      h1 h2, eq_of_le_entry ha₀ hc.shift_z hc'.shift_z hsz (hEX.trans hX)
      (fun θ hθ => (hin θ hθ).2) h1 h2⟩
  · -- after the kink
    have h1 : θX ≤ Θ - q * (2 * Real.pi) := by linarith [hΘ.1]
    have h2 : Θ - q * (2 * Real.pi) < Function.minimalPeriod π a₀ * (2 * Real.pi) := by
      rw [hda₀]
      nlinarith [hΘ.2]
    have h3 : Θ + 2 * Real.pi - q * (2 * Real.pi) = Θ - q * (2 * Real.pi) + 2 * Real.pi := by
      ring
    rw [hr₁, hr₀, hz₁, hz₀, h3]
    exact ⟨eq_of_exit_le ha₀ hc.shift_r hc'.shift_r hsr (hE.le.trans hEX.le)
      (fun θ hθ => (hex θ hθ).1) h1 h2, eq_of_exit_le ha₀ hc.shift_z hc'.shift_z hsz
      (hE.le.trans hEX.le) (fun θ hθ => (hex θ hθ).2) h1 h2⟩
  · -- the kink
    rw [abs_of_pos (hc'.pos _ _), hr₁, hdz₁]
    rcases le_or_gt (Θ - q * (2 * Real.pi)) (2 * Real.pi) with hle | hgt
    · exact hk1 _ ⟨by linarith [hΘ.1], hle⟩
    · rw [hr₁', hdz₁']
      exact hk2 _ ⟨by linarith, by linarith [hΘ.2]⟩
  · -- the arc
    rw [abs_of_pos (hc.pos _ _), hr₀, hdz₀]
    exact harc _ ⟨by linarith [hΘ.1], by linarith [hΘ.2]⟩
  · -- everything else is far from the axis
    rw [hL c t, cyl_sq_add_sq]
    suffices hlt : ρ < r (f c) (Function.minimalPeriod π (f c) * t) by
      simp only
      nlinarith
    obtain ⟨j, θ, hθ, hjθ⟩ := exists_int_mul_add_mem_Ico (Function.minimalPeriod π (f c) * t)
    rw [hjθ, shift_int_mul hc.shift_r j]
    by_cases hy : (π ^ j) (f c) = a₀
    · have hcc : c = c₀ := hc₀u c ⟨j, hy⟩
      subst hcc
      rw [hy]
      by_cases hθarc : θ ∈ Set.Icc θE θX
      · exfalso
        have h5 : (π ^ (j - q)) k = k := by
          rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, hy, zpow_neg, zpow_natCast,
            Equiv.Perm.inv_eq_iff_eq, hq]
        obtain ⟨l, hl⟩ := (Equiv.Perm.zpow_apply_eq_self_iff_minimalPeriod_dvd π k _).1 h5
        have hjl : (j : ℝ) = q + d * l := by
          have : j = q + d * l := by linarith
          exact_mod_cast this
        refine h rfl (-l) ⟨?_, ?_⟩
        · rw [div_le_iff₀ hd']
          push_cast
          have : (t + -(l : ℝ) * (2 * Real.pi)) * d = d * t - d * l * (2 * Real.pi) := by ring
          rw [this, hjθ, hjl]
          nlinarith [hθarc.1]
        · rw [le_div_iff₀ hd']
          push_cast
          have : (t + -(l : ℝ) * (2 * Real.pi)) * d = d * t - d * l * (2 * Real.pi) := by ring
          rw [this, hjθ, hjl]
          nlinarith [hθarc.2]
      · exact hout₀ θ hθ hθarc
    · exact hout _ hy θ hθ

end Braid
