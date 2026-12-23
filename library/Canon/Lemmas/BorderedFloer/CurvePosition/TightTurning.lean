/-
The turning of the curves equivalent to pulled tight ones.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.PeriodicTight
import Canon.Lemmas.BorderedFloer.CurvePosition.Turning
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Collection
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Equivalence

/-!
# Curves that turn as their pulled tight position

A regular homotopy keeps the turning, reversal negates it and running round `n` times multiplies
it by `n`.  Hence every decorated curve equivalent to a pulled tight one turns as its pulled tight
position does, and is periodic as soon as its class is a proper power.

## Main definitions

* `BorderedFloer.CurvePosition.HasTightTurning`: curves that turn as an embedded lift of theirs.

## Main results

* `BorderedFloer.CurvePosition.hasTurning_of_isRegularlyHomotopic`: invariance of the turning.
* `BorderedFloer.CurvePosition.hasTightTurning_iff_of_isEquivalent`: invariance in a class.
* `BorderedFloer.CurvePosition.not_isProperPower_of_isEquivalent`: reduced representatives.
-/

open Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus RegularHomotopy CurveFloer

/-- Regularly homotopic curves have one turning. -/
theorem hasTurning_of_isRegularlyHomotopic {γ γ' : ℝ → ℝ × ℝ} {m : ℤ}
    (h : IsRegularlyHomotopic γ γ') (hm : HasTurning γ m) : HasTurning γ' m := by
  obtain ⟨F, p, -, hD, hc, h0, h1⟩ := h
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (u, t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun u hu t => ⟨hu, mem_univ t⟩
  obtain ⟨α, hαc, hα⟩ := exists_angle ((convex_Icc (0 : ℝ) 1).prod (convex_univ (𝕜 := ℝ) (E := ℝ)))
    ⟨((0 : ℝ), (0 : ℝ)), hmem 0 (left_mem_Icc.2 zero_le_one) 0⟩ hD.continuousOn
    fun x hx => (hc x.1 hx.1).2.2 x.2
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, HasTurning (F u) k →
      α (u, 1) - α (u, 0) = 2 * Real.pi * k := by
    rintro u hu k ⟨θ, hθs, hθ, hθp⟩
    have hθ' : ∀ t, IsAngle (θ t) (deriv (F u) t) := fun t => by
      obtain ⟨a, ha, e⟩ := hθ t
      exact ⟨a, ha, by rw [e]; simp [rotate]⟩
    have := sub_eq_sub_of_isAngle (θ := fun t => α (u, t)) (v := deriv (F u))
      (hαc.comp_continuous (by fun_prop) fun t => hmem u hu t) hθs.continuous
      (fun t => hα _ (hmem u hu t)) hθ' 1 0
    have e : θ 1 = θ 0 + 2 * Real.pi * k := by simpa using hθp 0
    linarith
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcI : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let g : ℝ → ℝ := fun u => α (c u, 1) - α (c u, 0)
  have hg : Continuous g :=
    (hαc.comp_continuous (by fun_prop) fun u => hmem _ (hcI u) 1).sub
      (hαc.comp_continuous (by fun_prop) fun u => hmem _ (hcI u) 0)
  have hrange : range g ⊆ range fun k : ℤ => 2 * Real.pi * k := by
    rintro - ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := exists_hasTurning (hc _ (hcI u))
    exact ⟨k, (key _ (hcI u) k hk).symm⟩
  have hconst := ((countable_range _).mono hrange).isTotallyDisconnected _ subset_rfl
    (isPreconnected_range hg) (mem_range_self 0) (mem_range_self 1)
  obtain ⟨m', hm'⟩ := exists_hasTurning (hc 1 (right_mem_Icc.2 zero_le_one))
  have e : (m : ℝ) = m' := by
    have e0 := key 0 (left_mem_Icc.2 zero_le_one) m (by rwa [h0])
    have e1 := key 1 (right_mem_Icc.2 zero_le_one) m' hm'
    have c0 : c 0 = 0 := by simp [c]
    have c1 : c 1 = 1 := by simp [c]
    simp only [g, c0, c1, e0, e1] at hconst
    exact mul_left_cancel₀ (by positivity) hconst
  obtain ⟨θ, hθs, hθ, hθp⟩ := hm'
  refine ⟨θ, hθs, fun t => ?_, fun t => by rw [e]; exact hθp t⟩
  rw [show deriv γ' t = deriv (F 1) t by rw [funext h1, deriv_add_const]]
  exact hθ t

/-- A curve run round `n` times turns `n` times as often. -/
theorem hasTurning_comp_mul {γ : ℝ → ℝ × ℝ} {m : ℤ} (h : HasTurning γ m) {n : ℕ} (hn : 0 < n) :
    HasTurning (fun t => γ (n * t)) (n * m) := by
  obtain ⟨θ, hθs, hθ, hθp⟩ := h
  refine ⟨fun t => θ (n * t), hθs.comp (contDiff_const.mul contDiff_id), fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, ha, e⟩ := hθ (n * t)
    refine ⟨n * a, mul_pos (Nat.cast_pos.2 hn) ha, ?_⟩
    rw [deriv_comp_mul_left, e]
    simp [rotate, mul_assoc]
  · have hj : ∀ j : ℕ, ∀ s, θ (s + j) = θ s + 2 * Real.pi * m * j := fun j s => by
      induction j with
      | zero => simp
      | succ j ih => push_cast; rw [← add_assoc, hθp, ih]; ring
    simp only [mul_add, mul_one, hj]
    push_cast
    ring

/-- A curve run backwards turns the opposite way. -/
theorem hasTurning_reverse {γ : ℝ → ℝ × ℝ} {m : ℤ} (h : HasTurning γ m) :
    HasTurning (fun t => γ (-t)) (-m) := by
  obtain ⟨θ, hθs, hθ, hθp⟩ := h
  refine ⟨fun t => θ (-t) + Real.pi, (hθs.comp contDiff_neg).add contDiff_const, fun t => ?_,
    fun t => ?_⟩
  · obtain ⟨a, ha, e⟩ := hθ (-t)
    refine ⟨a, ha, ?_⟩
    rw [deriv_comp_neg, e]
    simp [rotate]
  · have := hθp (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at this
    push_cast
    linarith

/-- The lift of a curve run backwards. -/
theorem IsEquivariantCurve.comp_neg {W : FreeGroup (Fin 2)} {L : ℝ → ℝ × ℝ}
    (h : IsEquivariantCurve W L) : IsEquivariantCurve W⁻¹ fun t => L (-t) := by
  refine ⟨h.1.comp continuous_neg, fun t => h.2.1 _, fun t => ?_⟩
  rw [← zpow_neg_one, ← h.apply_add_intCast]
  push_cast
  ring_nf

/-- The lift of a curve run round `n` times. -/
theorem IsEquivariantCurve.comp_mul {W : FreeGroup (Fin 2)} {L : ℝ → ℝ × ℝ}
    (h : IsEquivariantCurve W L) (n : ℕ) : IsEquivariantCurve (W ^ n) fun t => L (n * t) := by
  refine ⟨h.1.comp (continuous_const.mul continuous_id), fun t => h.2.1 _, fun t => ?_⟩
  show L (n * (t + 1)) = act (W ^ n) (L (n * t))
  rw [mul_add, mul_one, ← zpow_natCast, ← h.apply_add_intCast _ n, Int.cast_natCast]

/-- An immersed curve run round several times is immersed. -/
theorem isImmersedCurve_comp_mul {γ : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ) {n : ℕ} (hn : n ≠ 0) :
    IsImmersedCurve fun t => γ (n * t) := by
  refine ⟨isClosedCurve_comp_mul h.1 n, h.2.1.comp (contDiff_const.mul contDiff_id), fun t => ?_⟩
  rw [deriv_comp_mul_left]
  exact smul_ne_zero (Nat.cast_ne_zero.2 hn) (h.2.2 _)

/-- The curve turns as often as an immersed curve of its free homotopy class with an embedded lift
to the disc. -/
def HasTightTurning (γ : ℝ → ℝ × ℝ) : Prop :=
  ∃ (γ₀ L : ℝ → ℝ × ℝ) (W : FreeGroup (Fin 2)) (q : ℤ × ℤ) (m : ℤ),
    IsImmersedCurve γ₀ ∧ IsFreelyHomotopic γ γ₀ ∧ IsEquivariantCurve W L ∧
      (∀ t, proj (L t) = γ₀ t + latticePoint q) ∧ Function.Injective L ∧
        HasTurning γ₀ m ∧ HasTurning γ m

/-- A curve homotopic to one with an embedded lift is not null-homotopic. -/
theorem not_isFreelyHomotopic_const_of_injective_lift {γ γ₀ L : ℝ → ℝ × ℝ}
    {W : FreeGroup (Fin 2)} {q : ℤ × ℤ} (hγ₀ : IsImmersedCurve γ₀)
    (h : IsFreelyHomotopic γ γ₀) (hL : IsEquivariantCurve W L)
    (hp : ∀ t, proj (L t) = γ₀ t + latticePoint q) (hinj : Function.Injective L) (x : ℝ × ℝ) :
    ¬ IsFreelyHomotopic γ fun _ => x := fun hx => by
  have h' := (isNullHomotopic_iff hγ₀.1).1
    ⟨x, isFreelyHomotopic_trans (isFreelyHomotopic_symm h) hx⟩
  rw [holonomy_eq_of_lift hγ₀.1 hL hp, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h'
  have e := hL.2.2 0
  rw [h', act_one, zero_add] at e
  exact one_ne_zero (hinj e)

/-- The class of such a curve has a pulled tight member. -/
theorem exists_tight_of_injective_lift {γ₀ L : ℝ → ℝ × ℝ} {W : FreeGroup (Fin 2)} {q : ℤ × ℤ}
    (hγ₀ : IsImmersedCurve γ₀) (hL : IsEquivariantCurve W L)
    (hp : ∀ t, proj (L t) = γ₀ t + latticePoint q) (hinj : Function.Injective L) :
    ∃ d : DecoratedCurve, d.IsPulledTight ∧ IsFreelyHomotopic γ₀ d.curve := by
  obtain ⟨δ, hδ, h, hmin⟩ := CurveUniqueness.exists_isPulledTight hγ₀
  exact ⟨⟨δ, 1, 1, one_pos, hδ⟩, ⟨fun x hx => not_isFreelyHomotopic_const_of_injective_lift hγ₀
    (isFreelyHomotopic_symm h) hL hp hinj x hx, hmin⟩, h⟩

/-- A pulled tight curve turns as any curve of its class with an embedded lift. -/
theorem hasTurning_eq_of_isPulledTight {d : DecoratedCurve} (ht : d.IsPulledTight)
    {γ₀ L : ℝ → ℝ × ℝ} {W : FreeGroup (Fin 2)} {q : ℤ × ℤ} (hγ₀ : IsImmersedCurve γ₀)
    (hL : IsEquivariantCurve W L) (hp : ∀ t, proj (L t) = γ₀ t + latticePoint q)
    (hinj : Function.Injective L) (h : IsFreelyHomotopic γ₀ d.curve) {m m' : ℤ}
    (hm : HasTurning γ₀ m) (hm' : HasTurning d.curve m') : m = m' := by
  obtain ⟨L', q', hL', hp'⟩ := exists_lift d.isImmersed.1
    ((holonomy_eq_of_isFreelyHomotopic h).symm.trans (holonomy_eq_of_lift hγ₀.1 hL hp))
  exact hasTurning_eq_of_injective_lift hγ₀ d.isImmersed hL hp hinj hL' hp'
    (injective_lift_of_minimal ht hL' hp') hm hm'

/-- Freely homotopic curves with embedded lifts turn alike. -/
theorem hasTurning_eq_of_isFreelyHomotopic {γ₀ γ₁ L₀ L₁ : ℝ → ℝ × ℝ}
    {W₀ W₁ : FreeGroup (Fin 2)} {q₀ q₁ : ℤ × ℤ} (hγ₀ : IsImmersedCurve γ₀)
    (hL₀ : IsEquivariantCurve W₀ L₀) (hp₀ : ∀ t, proj (L₀ t) = γ₀ t + latticePoint q₀)
    (hinj₀ : Function.Injective L₀) (hγ₁ : IsImmersedCurve γ₁)
    (hL₁ : IsEquivariantCurve W₁ L₁) (hp₁ : ∀ t, proj (L₁ t) = γ₁ t + latticePoint q₁)
    (hinj₁ : Function.Injective L₁) (h : IsFreelyHomotopic γ₀ γ₁) {m₀ m₁ : ℤ}
    (hm₀ : HasTurning γ₀ m₀) (hm₁ : HasTurning γ₁ m₁) : m₀ = m₁ := by
  obtain ⟨d, ht, hd⟩ := exists_tight_of_injective_lift hγ₀ hL₀ hp₀ hinj₀
  obtain ⟨m, hm⟩ := exists_hasTurning d.isImmersed
  exact (hasTurning_eq_of_isPulledTight ht hγ₀ hL₀ hp₀ hinj₀ hd hm₀ hm).trans
    (hasTurning_eq_of_isPulledTight ht hγ₁ hL₁ hp₁ hinj₁
      (isFreelyHomotopic_trans (isFreelyHomotopic_symm h) hd) hm₁ hm).symm

/-- A pulled tight curve turns tightly. -/
theorem hasTightTurning_of_isPulledTight {c : DecoratedCurve} (ht : c.IsPulledTight) :
    HasTightTurning c.curve := by
  obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy c.curve)
  obtain ⟨L, q, hL, hp⟩ := exists_lift c.isImmersed.1 hW.symm
  obtain ⟨m, hm⟩ := exists_hasTurning c.isImmersed
  exact ⟨c.curve, L, W, q, m, c.isImmersed, isFreelyHomotopic_refl c.isImmersed.1, hL, hp,
    injective_lift_of_minimal ht hL hp, hm, hm⟩

/-- Regular homotopy keeps tight turning. -/
theorem hasTightTurning_iff_of_isRegularlyHomotopic {γ γ' : ℝ → ℝ × ℝ} (hγ : IsImmersedCurve γ)
    (h : IsRegularlyHomotopic γ γ') : HasTightTurning γ ↔ HasTightTurning γ' := by
  have hf := CurveUniqueness.isFreelyHomotopic_of_isRegularlyHomotopic h
  constructor
  · rintro ⟨γ₀, L, W, q, m, h₀, h₁, hL, hp, hinj, hm₀, hm⟩
    exact ⟨γ₀, L, W, q, m, h₀, isFreelyHomotopic_trans (isFreelyHomotopic_symm hf) h₁, hL, hp,
      hinj, hm₀, hasTurning_of_isRegularlyHomotopic h hm⟩
  · rintro ⟨γ₀, L, W, q, m, h₀, h₁, hL, hp, hinj, hm₀, hm⟩
    obtain ⟨k, hk⟩ := exists_hasTurning hγ
    obtain rfl := hasTurning_unique (hasTurning_of_isRegularlyHomotopic h hk) hm
    exact ⟨γ₀, L, W, q, k, h₀, isFreelyHomotopic_trans hf h₁, hL, hp, hinj, hm₀, hk⟩

/-- Reversal keeps tight turning. -/
theorem hasTightTurning_reverse_iff {γ : ℝ → ℝ × ℝ} :
    HasTightTurning (fun t => γ (-t)) ↔ HasTightTurning γ := by
  have key : ∀ γ : ℝ → ℝ × ℝ, HasTightTurning γ → HasTightTurning fun t => γ (-t) := by
    rintro γ ⟨γ₀, L, W, q, m, h₀, h₁, hL, hp, hinj, hm₀, hm⟩
    exact ⟨_, _, W⁻¹, q, -m, CurveUniqueness.isImmersedCurve_reverse h₀,
      isFreelyHomotopic_reverse h₁, hL.comp_neg, fun t => hp _, hinj.comp neg_injective,
      hasTurning_reverse hm₀, hasTurning_reverse hm⟩
  exact ⟨fun h => by simpa using key _ h, key γ⟩

/-- A curve run round several times turns tightly exactly when the curve does. -/
theorem hasTightTurning_comp_mul_iff {γ : ℝ → ℝ × ℝ} (hγ : IsImmersedCurve γ) {n : ℕ}
    (hn : 0 < n) : HasTightTurning (fun t => γ (n * t)) ↔ HasTightTurning γ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  constructor
  · rintro ⟨γ₀, L, W, q, m, h₀, h₁, hL, hp, hinj, hm₀, hm⟩
    obtain ⟨δ, hδ, hγδ, hmin⟩ := CurveUniqueness.exists_isPulledTight hγ
    let d : DecoratedCurve := ⟨δ, 1, 1, one_pos, hδ⟩
    have ht : d.IsPulledTight := ⟨fun x hx =>
      not_isFreelyHomotopic_const_of_injective_lift h₀ h₁ hL hp hinj x
        (isFreelyHomotopic_comp_mul (isFreelyHomotopic_trans hγδ hx) n), hmin⟩
    obtain ⟨V, hV⟩ := ConjClasses.exists_rep (holonomy δ)
    obtain ⟨L', q', hL', hp'⟩ := exists_lift hδ.1 hV.symm
    obtain ⟨k, hk⟩ := exists_hasTurning hγ
    obtain ⟨k', hk'⟩ := exists_hasTurning hδ
    refine ⟨δ, L', V, q', k', hδ, hγδ, hL', hp', injective_lift_of_minimal ht hL' hp', hk', ?_⟩
    have e := hasTurning_eq_of_isFreelyHomotopic h₀ hL hp hinj
      (isImmersedCurve_comp_mul hδ hn.ne') (hL'.comp_mul n) (fun t => hp' _)
      ((injective_lift_of_minimal ht hL' hp').comp fun s t e => mul_left_cancel₀ hn0 e)
      (isFreelyHomotopic_trans (isFreelyHomotopic_symm h₁) (isFreelyHomotopic_comp_mul hγδ n))
      hm₀ (hasTurning_comp_mul hk' hn)
    have e' := hasTurning_unique hm (hasTurning_comp_mul hk hn)
    rw [e] at e'
    rwa [mul_left_cancel₀ (by exact_mod_cast hn.ne') e']
  · rintro ⟨γ₀, L, W, q, m, h₀, h₁, hL, hp, hinj, hm₀, hm⟩
    exact ⟨_, _, W ^ n, q, n * m, isImmersedCurve_comp_mul h₀ hn.ne',
      isFreelyHomotopic_comp_mul h₁ n, hL.comp_mul n, fun t => hp _,
      hinj.comp fun s t e => mul_left_cancel₀ hn0 e, hasTurning_comp_mul hm₀ hn,
      hasTurning_comp_mul hm hn⟩

/-- Equivalent decorated curves turn tightly together. -/
theorem hasTightTurning_iff_of_isEquivalent {c c' : DecoratedCurve} (h : DecoratedCurve.IsEquivalent {c} {c'}) :
    HasTightTurning c.curve ↔ HasTightTurning c'.curve := by
  suffices key : ∀ S T, Relation.EqvGen CollectionStep S T →
      ((∀ d ∈ S, HasTightTurning d.curve) ↔ ∀ d ∈ T, HasTightTurning d.curve) by
    simpa using key _ _ h
  intro S T hST
  induction hST with
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih ih' => exact ih.trans ih'
  | rel a b hab =>
    obtain ⟨U, ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, d, ⟨ha, hb, -⟩, rfl, rfl⟩⟩ := hab
    · simp only [Multiset.forall_mem_cons]
      refine and_congr_left' ?_
      rcases hab with ⟨-, ⟨hr, -⟩ | ⟨hr, -⟩⟩ | ⟨n, -, hn, hr, -⟩
      · exact hasTightTurning_iff_of_isRegularlyHomotopic a.isImmersed hr
      · exact (hasTightTurning_iff_of_isRegularlyHomotopic a.isImmersed hr).trans
          hasTightTurning_reverse_iff
      · exact (hasTightTurning_iff_of_isRegularlyHomotopic a.isImmersed hr).trans
          (hasTightTurning_comp_mul_iff b.isImmersed (by omega))
    · simp only [Multiset.forall_mem_cons,
        hasTightTurning_iff_of_isRegularlyHomotopic a.isImmersed ha,
        hasTightTurning_iff_of_isRegularlyHomotopic b.isImmersed hb]
      tauto

/-- A curve that turns tightly is periodic if its free homotopy class is a proper power. -/
theorem isPeriodic_of_hasTightTurning {c : DecoratedCurve} (hc : HasTightTurning c.curve)
    (h : c.IsProperPower) : c.IsPeriodic := by
  obtain ⟨γ₀, L, W, q, m, h₀, h₁, hL, hp, hinj, hm₀, hm⟩ := hc
  obtain ⟨δ₀, n, hn, hδ₀, hcδ₀⟩ := h
  obtain ⟨δ, hδ, hδ₀δ, hmin⟩ := CurveUniqueness.exists_isPulledTight hδ₀
  have hcδ : IsFreelyHomotopic c.curve fun t => δ (n * t) :=
    isFreelyHomotopic_trans hcδ₀ (isFreelyHomotopic_comp_mul hδ₀δ n)
  let d : DecoratedCurve := ⟨δ, 1, 1, one_pos, hδ⟩
  have ht : d.IsPulledTight := ⟨fun x hx => not_isFreelyHomotopic_const_of_injective_lift h₀ h₁
    hL hp hinj x (isFreelyHomotopic_trans hcδ (isFreelyHomotopic_comp_mul hx n)), hmin⟩
  obtain ⟨V, hV⟩ := ConjClasses.exists_rep (holonomy δ)
  obtain ⟨L', q', hL', hp'⟩ := exists_lift hδ.1 hV.symm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have himm := isImmersedCurve_comp_mul hδ (n := n) (by omega)
  obtain ⟨k, hk⟩ := exists_hasTurning himm
  obtain rfl := hasTurning_eq_of_isFreelyHomotopic h₀ hL hp hinj himm (hL'.comp_mul n)
    (fun t => hp' _) ((injective_lift_of_minimal ht hL' hp').comp fun s t e =>
      mul_left_cancel₀ hn0 e) (isFreelyHomotopic_trans (isFreelyHomotopic_symm h₁) hcδ) hm₀ hk
  exact ⟨δ, n, hn, hδ, isRegularlyHomotopic_of_isFreelyHomotopic c.isImmersed himm hcδ hm hk⟩

/-- A curve that is not periodic and is equivalent to a pulled tight one is no proper power. -/
theorem not_isProperPower_of_isEquivalent {c c' : DecoratedCurve} (hc : ¬ c.IsPeriodic)
    (h : DecoratedCurve.IsEquivalent {c} {c'}) (ht : c'.IsPulledTight) : ¬ c.IsProperPower := fun hp =>
  hc (isPeriodic_of_hasTightTurning
    ((hasTightTurning_iff_of_isEquivalent h).2 (hasTightTurning_of_isPulledTight ht)) hp)

end BorderedFloer.CurvePosition
