/-
Homotopies of closed braids with a box of standing strands at rest.
-/
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.Tangle.RigidCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Configuration

/-!
# A box of standing strands at rest

The coupons lie in a thick box about the angle `0`, which the strands that continue them cross at
rest.  A homotopy of loops of configurations out of the rectangle with holes at the angle `0` gives
an isotopy that fixes the box: the angles near `0` are collapsed, the strands in the holes are
pinned to their middles, and the isotopy extension is cut off near the box.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.IsStanding hi σ α r z`: strands at rest at their places over `|θ| ≤ α`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_isotopy_standing`: isotopy extension with the box at rest.
* `FieldTheoryResults.SurgeryHQFT.exists_isotopy_of_restHomotopic`: the isotopy of a homotopy.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n M g : ℕ}

/-- For `|θ| ≤ α` the strands `σ j` stand at the middles of the unit squares of the rectangle of
radii `[hi - g, hi]`, and the others are outside the rectangle. -/
def IsStanding (hi : ℝ) (σ : Fin g → Fin M) (α : ℝ) (r z : Fin M → ℝ → ℝ) : Prop :=
  ∀ θ, |θ| ≤ α → (∀ j : Fin g, r (σ j) θ = hi - 1 / 2 - j.val ∧ z (σ j) θ = 0) ∧
    ∀ b, b ∉ range σ → (r b θ, z b θ) ∉ Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)

/-- Angles whose cosine is greater than that of `α` are near full turns. -/
theorem exists_turn_of_cos_lt {α θ : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (h : Real.cos α < Real.cos θ) : ∃ k : ℤ, |θ - k * (2 * Real.pi)| < α := by
  obtain ⟨k, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  rw [Real.cos_add_int_mul_two_pi] at h
  rcases le_or_gt θ₀ Real.pi with h' | h'
  · refine ⟨k, ?_⟩
    rw [add_sub_cancel_right, abs_of_nonneg hθ₀.1]
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hα0, hαπ⟩ ⟨hθ₀.1, h'⟩).1 h
  · refine ⟨k + 1, ?_⟩
    have h2 := hθ₀.2
    rw [show θ₀ + k * (2 * Real.pi) - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      -(2 * Real.pi - θ₀) by push_cast; ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [← Real.cos_two_pi_sub θ₀] at h
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hα0, hαπ⟩ ⟨by linarith, by linarith⟩).1 h

/-- A change of the angle that commutes with full turns and collapses `[-7π/16, 7π/16]`. -/
theorem exists_collapse : ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧
    (∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi) ∧
    ∀ (k : ℤ) (θ : ℝ), |θ - k * (2 * Real.pi)| ≤ 7 * Real.pi / 16 →
      Φ θ = k * (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hab : 7 * Real.pi / 16 < 2 * Real.pi - 7 * Real.pi / 16 := by linarith
  set φ : ℝ → ℝ := fun θ =>
    2 * Real.pi * step (7 * Real.pi / 16) (2 * Real.pi - 7 * Real.pi / 16) θ with hφ
  have h0 : ∀ θ ≤ 7 * Real.pi / 16, φ θ = 0 := fun θ hθ => by
    simp only [hφ, step_of_le hab hθ, mul_zero]
  have h1 : ∀ θ, 2 * Real.pi - 7 * Real.pi / 16 ≤ θ → φ θ = 2 * Real.pi := fun θ hθ => by
    simp only [hφ, step_of_ge hab hθ, mul_one]
  obtain ⟨Φ, hΦ, hΦp, hΦe⟩ := exists_reparam_extension (φ := φ)
    (contDiff_const.mul (contDiff_step _ _)) (fun θ hθ => h0 θ (by linarith))
    (fun θ hθ => h1 θ (by linarith))
  have hp : Periodic (fun θ => Φ θ - θ) (2 * Real.pi) := fun θ => by simp only [hΦp]; ring
  have hz : ∀ θ, |θ| ≤ 7 * Real.pi / 16 → Φ θ = 0 := fun θ hθ => by
    obtain ⟨hl, hr⟩ := abs_le.1 hθ
    rcases le_or_gt 0 θ with h | h
    · rw [hΦe θ ⟨h, by linarith⟩, h0 θ hr]
    · have h2 := hΦp θ
      rw [hΦe _ ⟨by linarith, by linarith⟩, h1 _ (by linarith)] at h2
      linarith
  refine ⟨Φ, hΦ, hΦp, fun k θ hθ => ?_⟩
  have h := hp.int_mul k (θ - k * (2 * Real.pi))
  simp only [sub_add_cancel, hz _ hθ] at h
  linarith

/-- **Isotopy extension with the box at rest.**  A family of loops of configurations with the
strands `σ j` standing moves the swept curves by an isotopy that fixes the box. -/
theorem exists_isotopy_standing {π : Equiv.Perm (Fin M)} {R Z : ℝ → Fin M → ℝ → ℝ}
    (hR : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, IsConfLoop π (R u) (Z u)) {hi : ℝ} (hlo : 0 ≤ hi - g)
    {σ : Fin g → Fin M}
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, IsStanding hi σ (3 * Real.pi / 8) (R u) (Z u))
    {f : Fin n → Fin M} (hf : ∀ x, ∃! c, π.SameCycle (f c) x) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ ψ ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (hi - g + 1 / 16) (hi - 1 / 16) → |p.2| ≤ 1 / 4 →
        ∀ θ, |θ| ≤ 5 * Real.pi / 16 → ψ 1 (cyl p θ) = cyl p θ) ∧
      ∀ c t, ψ 1 (cyl (R 0 (f c) (minimalPeriod π (f c) * t),
          Z 0 (f c) (minimalPeriod π (f c) * t)) (minimalPeriod π (f c) * t)) =
        cyl (R 1 (f c) (minimalPeriod π (f c) * t),
          Z 1 (f c) (minimalPeriod π (f c) * t)) (minimalPeriod π (f c) * t) := by
  have hpi := Real.pi_pos
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let P : ℝ → Fin M → ℝ → EuclideanSpace ℝ (Fin 3) := fun u k θ =>
    cyl (R (τ u) k θ, Z (τ u) k θ) θ
  let q : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun c u t =>
    P u (f c) (minimalPeriod π (f c) * t)
  have hPρ : ∀ u k θ, P u k (θ + 2 * Real.pi) = P u (π k) θ := fun u k θ => by
    simp only [P]
    rw [(hc _ (hτ u)).shift_r, (hc _ (hτ u)).shift_z]
    simpa using cyl_add_int_mul_two_pi (R (τ u) (π k) θ, Z (τ u) (π k) θ) θ 1
  have hinj : ∀ u k l θ θ', P u k θ = P u l θ' →
      ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (π ^ j) k = l := fun u k l θ θ' e => by
    have hu := hc _ (hτ u)
    obtain ⟨e₁, j, hj⟩ := cyl_eq_cyl
      (p := (R (τ u) k θ, Z (τ u) k θ)) (p' := (R (τ u) l θ', Z (τ u) l θ'))
      (hu.pos k θ) (hu.pos l θ') e
    have hθ : θ = θ' + j * (2 * Real.pi) := by linarith
    simp only [Prod.mk.injEq] at e₁
    rw [hθ, hu.shift_r_int, hu.shift_z_int] at e₁
    exact ⟨j, hθ, hu.inj θ' _ _ e₁.1 e₁.2⟩
  have hq : ∀ c, ContDiff ℝ ∞ fun x : ℝ × ℝ => q c x.1 x.2 := fun c => by
    have hh : ContDiff ℝ ∞ fun x : ℝ × ℝ => (τ x.1, (minimalPeriod π (f c) : ℝ) * x.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    exact contDiff_cyl (((hR _).comp hh).prodMk ((hZ _).comp hh))
      (contDiff_const.mul contDiff_snd)
  have hqc : ∀ c u, Continuous (q c u) := fun c u =>
    ((hq c).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hqp : ∀ c u, Periodic (q c u) (2 * Real.pi) := fun c u =>
    periodic_sweptCurve π (P u) (hPρ u) (f c)
  -- the box and an open set about it
  set K := (fun x : (ℝ × ℝ) × ℝ => cyl x.1 x.2) ''
    ((Icc (hi - g + 1 / 16) (hi - 1 / 16) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) ×ˢ
      Icc (-(5 * Real.pi / 16)) (5 * Real.pi / 16)) with hK
  have hKc : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image
    (contDiff_cyl contDiff_fst contDiff_snd).continuous
  set U := {x : EuclideanSpace ℝ (Fin 3) | (hi - g) ^ 2 < x 0 ^ 2 + x 1 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 < hi ^ 2 ∧ |x 2| < 1 / 2 ∧
    Real.cos (3 * Real.pi / 8) * √(x 0 ^ 2 + x 1 ^ 2) < x 0} with hU
  have hUo : IsOpen U := by
    simp only [hU, ofPred_and]
    refine (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop)
      (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter ?_))
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hUmem : ∀ (p : ℝ × ℝ) (θ : ℝ), 0 < p.1 → (cyl p θ ∈ U ↔
      (hi - g) ^ 2 < p.1 ^ 2 ∧ p.1 ^ 2 < hi ^ 2 ∧ |p.2| < 1 / 2 ∧
        Real.cos (3 * Real.pi / 8) < Real.cos θ) := fun p θ hp => by
    have hsq : cyl p θ 0 ^ 2 + cyl p θ 1 ^ 2 = p.1 ^ 2 := by
      rw [cyl_apply_zero, cyl_apply_one]
      linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq θ
    simp only [hU, mem_ofPred_eq, hsq, Real.sqrt_sq hp.le, cyl_apply_two]
    rw [cyl_apply_zero, mul_comm (Real.cos (3 * Real.pi / 8)), mul_lt_mul_iff_right₀ hp]
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨p, θ⟩, ⟨⟨hp1, hp2⟩, hθ⟩, rfl⟩
    have hp0 : 0 < p.1 := by linarith [hp1.1]
    refine (hUmem p θ hp0).2 ⟨by nlinarith [hp1.1], by nlinarith [hp1.2],
      (abs_le.2 hp2).trans_lt (by norm_num), ?_⟩
    rw [← Real.cos_abs θ]
    have : |θ| ≤ 5 * Real.pi / 16 := abs_le.2 hθ
    exact Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  obtain ⟨χ, hχ, -, hχK, hχF⟩ := _root_.exists_contDiff_one_nhds_of_subset_interior
    hKc.isClosed (t := U) (by rwa [hUo.interior_eq])
  obtain ⟨ψ, hψ, hψK, hψ1⟩ := exists_isAmbientIsotopyRel_of_family_of_cutoff
    (fun _ : Fin n => univ) q hq
    (fun u => isCompact_iUnion fun i => by
      rw [image_univ]
      exact (hqp i u).compact_of_continuous Real.two_pi_pos.ne' (hqc i u))
    (fun u i t₁ _ ε hε => by
      obtain ⟨V, hV, h⟩ := exists_nhds_forall_eq_add_period Real.two_pi_pos
        (fun j => hqc j u) (fun j => hqp j u)
        (fun i j s t e => sweptCurve_eq_imp π (P u) (hinj u) hf e) i t₁ hε
      refine ⟨V, hV, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * (2 * Real.pi), hk, fun u' => ((hqp j u').sub_int_mul_eq k).symm⟩)
    (fun u c t _ => deriv_cyl_ne_zero (P := fun θ => (R (τ u) (f c) θ, Z (τ u) (f c) θ))
      (((hc _ (hτ u)).contDiff_r _).prodMk ((hc _ (hτ u)).contDiff_z _))
      (fun θ => (hc _ (hτ u)).pos _ θ) (Nat.cast_pos.2 (minimalPeriod_pos π (f c))) t)
    (contDiff_const.sub hχ) (fun u c t _ hne s => by
      set θ := (minimalPeriod π (f c) : ℝ) * t
      have hmem : P u (f c) θ ∈ U := by
        by_contra hn
        exact hne (by rw [show q c u t = P u (f c) θ from rfl, hχF _ hn, sub_zero])
      obtain ⟨h1, h2, h3, h4⟩ := (hUmem _ θ ((hc _ (hτ u)).pos _ _)).1 hmem
      obtain ⟨k, hk⟩ := exists_turn_of_cos_lt (by linarith) (by linarith) h4
      have key : ∀ v, R (τ v) (f c) θ = R (τ v) ((π ^ k) (f c)) (θ - k * (2 * Real.pi)) ∧
          Z (τ v) (f c) θ = Z (τ v) ((π ^ k) (f c)) (θ - k * (2 * Real.pi)) := fun v => by
        rw [← (hc _ (hτ v)).shift_r_int, ← (hc _ (hτ v)).shift_z_int, sub_add_cancel]
        exact ⟨rfl, rfl⟩
      have hmem' : (R (τ u) ((π ^ k) (f c)) (θ - k * (2 * Real.pi)),
          Z (τ u) ((π ^ k) (f c)) (θ - k * (2 * Real.pi))) ∈
          Icc (hi - (g : ℝ)) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
        simp only [(key u).1, (key u).2] at h1 h2 h3
        have hpos := (hc _ (hτ u)).pos ((π ^ k) (f c)) (θ - k * (2 * Real.pi))
        exact ⟨⟨(lt_of_pow_lt_pow_left₀ 2 hpos.le h1).le,
          (lt_of_pow_lt_pow_left₀ 2 (hlo.trans (by linarith [Nat.cast_nonneg (α := ℝ) g]))
            h2).le⟩, (abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩
      obtain ⟨j, hj⟩ : (π ^ k) (f c) ∈ range σ := by
        by_contra hn
        exact (hs _ (hτ u) _ hk.le).2 _ hn hmem'
      simp only [q, P]
      rw [(key s).1, (key s).2, (key u).1, (key u).2, ← hj,
        ((hs _ (hτ u) _ hk.le).1 j).1, ((hs _ (hτ u) _ hk.le).1 j).2,
        ((hs _ (hτ s) _ hk.le).1 j).1, ((hs _ (hτ s) _ hk.le).1 j).2])
  refine ⟨ψ, hψ, fun p hp hp2 θ hθ => hψK 1 _ ?_, fun c t => ?_⟩
  · rw [hχK.self_of_nhdsSet _ ⟨(p, θ), ⟨⟨hp, abs_le.1 hp2⟩, abs_le.1 hθ⟩, rfl⟩, sub_self]
  · simpa [q, P, τ, Real.smoothTransition.zero, Real.smoothTransition.one] using
      hψ1 c t (mem_univ t)

/-- The weight of the hole about `c`: `1` within `1/4` of it, `0` out of the square about it. -/
def holeWeight (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (16 / 3 * (1 / 4 - ((p.1 - c) ^ 2 + p.2 ^ 2)))

/-- In a homotopy out of the rectangle with holes every standing strand stays in its hole and
every other one outside the rectangle. -/
theorem restHomotopic_holes {π : Equiv.Perm (Fin M)} {R Z : ℝ → Fin M → ℝ → ℝ} {hi : ℝ}
    {σ : Fin g → Fin M} (hR : ∀ b, Continuous fun u => R u b 0)
    (hZ : ∀ b, Continuous fun u => Z u b 0)
    (hS : ∀ u ∈ Icc (0 : ℝ) 1, IsConfLoop π (R u) (Z u) ∧
      ∀ b, (R u b 0, Z u b 0) ∉ holedPage g hi)
    (h0 : IsStanding hi σ 0 (R 0) (Z 0)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ j : Fin g, (R u (σ j) 0 - (hi - 1 / 2 - j.val)) ^ 2 + Z u (σ j) 0 ^ 2 < 1 / 16) ∧
      ∀ b, b ∉ range σ →
        (R u b 0, Z u b 0) ∉ Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  let d : ℝ → Fin M → Fin g → ℝ := fun v b j =>
    (R v b 0 - (hi - 1 / 2 - j.val)) ^ 2 + Z v b 0 ^ 2
  have hd : ∀ b j, Continuous fun v => d v b j := fun b j =>
    (((hR b).sub continuous_const).pow 2).add ((hZ b).pow 2)
  have hne : ∀ v ∈ Icc (0 : ℝ) 1, ∀ b j, d v b j ≠ 1 / 16 := fun v hv b j h => by
    simp only [d] at h
    have hx : |R v b 0 - (hi - 1 / 2 - j.val)| ≤ 1 / 4 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hy : |Z v b 0| ≤ 1 / 4 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [abs_le] at hx hy
    have hj : (j.val : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have hj0 := Nat.cast_nonneg (α := ℝ) j.val
    refine (hS v hv).2 b ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, fun i => ?_⟩
    rcases Nat.lt_trichotomy i.val j.val with h' | h' | h'
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h'
      dsimp only
      nlinarith
    · rw [Fin.ext h']
      exact h.ge
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h'
      dsimp only
      nlinarith
  obtain ⟨hσ, hout⟩ := h0 0 (by simp)
  have hsub : Icc 0 u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hu.2
  refine ⟨fun j => lt_of_not_ge fun h => ?_, fun b hb hmem => ?_⟩
  · obtain ⟨v, hv, e⟩ := intermediate_value_Icc hu.1 (hd (σ j) j).continuousOn
      (show (1 / 16 : ℝ) ∈ Icc (d 0 (σ j) j) (d u (σ j) j) from
        ⟨by simp [d, (hσ j).1, (hσ j).2], h⟩)
    exact hne v (hsub hv) _ _ e
  · obtain ⟨j, hj⟩ : ∃ j, d u b j < 1 / 16 := by
      by_contra hcon
      push Not at hcon
      exact (hS u hu).2 b ⟨hmem, hcon⟩
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc' hu.1 (hd b j).continuousOn
      (show (1 / 16 : ℝ) ∈ Icc (d u b j) (d 0 b j) from ⟨hj.le, by
        have hb' := hout b hb
        have hj : (j.val : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
        have hj0 := Nat.cast_nonneg (α := ℝ) j.val
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at hb'
        rcases hb' with (h | h) | h | h <;> · dsimp only [d]; nlinarith⟩)
    exact hne v (hsub hv) _ _ e

/-- **Pinning.**  After the collapse of the angles, a homotopy out of the rectangle with holes
is corrected to one in which the strands in the holes stand at their middles. -/
theorem exists_pinned {π : Equiv.Perm (Fin M)} {r z r' z' : Fin M → ℝ → ℝ} {hi : ℝ}
    (hlo : 0 ≤ hi - g) {σ : Fin g → Fin M}
    (hh : RestHomotopic (holedPage g hi) π r z r' z') (h0 : IsStanding hi σ 0 r z)
    (h1 : IsStanding hi σ 0 r' z') {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦp : ∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi)
    (hΦ0 : ∀ (k : ℤ) (θ : ℝ), |θ - k * (2 * Real.pi)| ≤ 7 * Real.pi / 16 →
      Φ θ = k * (2 * Real.pi)) :
    ∃ R Z : ℝ → Fin M → ℝ → ℝ,
      (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2) ∧
      (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsConfLoop π (R u) (Z u) ∧ IsStanding hi σ (3 * Real.pi / 8) (R u) (Z u)) ∧
      (∀ a θ, R 0 a θ = r a (Φ θ) ∧ Z 0 a θ = z a (Φ θ)) ∧
      ∀ a θ, R 1 a θ = r' a (Φ θ) ∧ Z 1 a θ = z' a (Φ θ) := by
  obtain ⟨R, Z, hR, hZ, hS, rfl, rfl, rfl, rfl⟩ := hh
  have hpi := Real.pi_pos
  have hcc : Real.cos (7 * Real.pi / 16) < Real.cos (3 * Real.pi / 8) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
  let ρ : ℝ → ℝ := fun θ => Real.smoothTransition ((Real.cos θ - Real.cos (7 * Real.pi / 16)) /
    (Real.cos (3 * Real.pi / 8) - Real.cos (7 * Real.pi / 16)))
  let c : Fin g → ℝ := fun j => hi - 1 / 2 - j.val
  let V : ℝ → (ℝ × ℝ) → ℝ := fun u p => ∑ j, holeWeight (c j) p * (c j - R u (σ j) 0)
  let W : ℝ → (ℝ × ℝ) → ℝ := fun u p => ∑ j, holeWeight (c j) p * (0 - Z u (σ j) 0)
  let R' : ℝ → Fin M → ℝ → ℝ := fun u a θ =>
    R u a (Φ θ) + ρ θ * V u (R u a (Φ θ), Z u a (Φ θ))
  let Z' : ℝ → Fin M → ℝ → ℝ := fun u a θ =>
    Z u a (Φ θ) + ρ θ * W u (R u a (Φ θ), Z u a (Φ θ))
  have hρp : ∀ θ, ρ (θ + 2 * Real.pi) = ρ θ := fun θ => by simp only [ρ, Real.cos_add_two_pi]
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp
    ((Real.contDiff_cos.sub contDiff_const).div_const _)
  have hρ1 : ∀ θ, |θ| ≤ 3 * Real.pi / 8 → ρ θ = 1 := fun θ hθ => by
    refine Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hcc)).2 ?_)
    rw [← Real.cos_abs θ]
    have := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith⟩
      ⟨by positivity, by linarith⟩ hθ
    linarith
  have hρne : ∀ θ, ρ θ ≠ 0 → ∃ k : ℤ, Φ θ = k * (2 * Real.pi) := fun θ h => by
    have hlt : Real.cos (7 * Real.pi / 16) < Real.cos θ := by
      by_contra hn
      exact h (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    obtain ⟨k, hk⟩ := exists_turn_of_cos_lt (by positivity) (by linarith) hlt
    exact ⟨k, hΦ0 k θ hk.le⟩
  have hRc : ∀ b, ContDiff ℝ ∞ fun u => R u b 0 := fun b =>
    (hR b).comp (contDiff_id.prodMk contDiff_const)
  have hZc : ∀ b, ContDiff ℝ ∞ fun u => Z u b 0 := fun b =>
    (hZ b).comp (contDiff_id.prodMk contDiff_const)
  have hole := fun {u} (hu : u ∈ Icc (0 : ℝ) 1) => restHomotopic_holes (hi := hi) (σ := σ)
    (fun b => (hRc b).continuous) (fun b => (hZc b).continuous) hS h0 hu
  have hin : ∀ j : Fin g, hi - g + 1 / 2 ≤ c j ∧ c j ≤ hi - 1 / 2 := fun j => by
    have hj : (j.val : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have hj0 := Nat.cast_nonneg (α := ℝ) j.val
    constructor <;> simp only [c] <;> linarith
  -- the correction at the collapsed angles
  have hval : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ j, V u (R u (σ j) 0, Z u (σ j) 0) = c j - R u (σ j) 0 ∧
        W u (R u (σ j) 0, Z u (σ j) 0) = -Z u (σ j) 0) ∧
      ∀ b, b ∉ range σ → V u (R u b 0, Z u b 0) = 0 ∧ W u (R u b 0, Z u b 0) = 0 := by
    intro u hu
    obtain ⟨hhole, hout⟩ := hole hu
    refine ⟨fun j => ?_, fun b hb => ?_⟩
    · have h1 : holeWeight (c j) (R u (σ j) 0, Z u (σ j) 0) = 1 :=
        Real.smoothTransition.one_of_one_le (by simp only [c]; linarith [hhole j])
      have h0 : ∀ i, i ≠ j → holeWeight (c i) (R u (σ j) 0, Z u (σ j) 0) = 0 := fun i hi' => by
        refine Real.smoothTransition.zero_of_nonpos ?_
        have hj := hhole j
        have hx : |R u (σ j) 0 - (hi - 1 / 2 - j.val)| < 1 / 4 :=
          abs_lt.2 ⟨by nlinarith, by nlinarith⟩
        obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
        rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne hi') with h' | h'
        · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h'
          simp only [c]
          nlinarith
        · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h'
          simp only [c]
          nlinarith
      constructor <;>
      · simp only [V, W]
        rw [Finset.sum_eq_single j (fun i _ hi' => by rw [h0 i hi', zero_mul]) (by simp), h1]
        ring
    · have h0 : ∀ i, holeWeight (c i) (R u b 0, Z u b 0) = 0 := fun i => by
        refine Real.smoothTransition.zero_of_nonpos ?_
        have hb' := hout b hb
        obtain ⟨hi1, hi2⟩ := hin i
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at hb'
        rcases hb' with (h | h) | h | h <;> · dsimp only; nlinarith
      simp [V, W, h0]
  have hat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a θ (k : ℤ), Φ θ = k * (2 * Real.pi) →
      R' u a θ = R u ((π ^ k) a) 0 +
          ρ θ * V u (R u ((π ^ k) a) 0, Z u ((π ^ k) a) 0) ∧
        Z' u a θ = Z u ((π ^ k) a) 0 +
          ρ θ * W u (R u ((π ^ k) a) 0, Z u ((π ^ k) a) 0) := fun u hu a θ k hk => by
    have e : Φ θ = 0 + k * (2 * Real.pi) := by rw [hk, zero_add]
    simp only [R', Z', e, (hS u hu).1.shift_r_int, (hS u hu).1.shift_z_int, and_self]
  -- a point moved from a hole stays in it
  have hdisc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j θ,
      |R u (σ j) 0 + ρ θ * (c j - R u (σ j) 0) - c j| < 1 / 4 ∧
        |Z u (σ j) 0 + ρ θ * -Z u (σ j) 0| < 1 / 4 := fun u hu j θ => by
    have h := (hole hu).1 j
    have hρ0 : 0 ≤ ρ θ := Real.smoothTransition.nonneg _
    have hρle : ρ θ ≤ 1 := Real.smoothTransition.le_one _
    have ht : |1 - ρ θ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hb : ∀ x : ℝ, x ^ 2 < 1 / 16 → |(1 - ρ θ) * x| < 1 / 4 := fun x hx => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg x) ht).trans_lt
        (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
    refine ⟨lt_of_eq_of_lt ?_ (hb (R u (σ j) 0 - c j) ?_), lt_of_eq_of_lt ?_
      (hb (Z u (σ j) 0) ?_)⟩
    · congr 1; ring
    · simp only [c]; nlinarith [sq_nonneg (Z u (σ j) 0)]
    · congr 1; ring
    · nlinarith [sq_nonneg (R u (σ j) 0 - (hi - 1 / 2 - j.val))]
  have hRΦ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1 a (Φ p.2), Z p.1 a (Φ p.2)) := fun a =>
    ((hR a).comp (contDiff_fst.prodMk (hΦ.comp contDiff_snd))).prodMk
      ((hZ a).comp (contDiff_fst.prodMk (hΦ.comp contDiff_snd)))
  have hwt : ∀ a j, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      holeWeight (c j) (R p.1 a (Φ p.2), Z p.1 a (Φ p.2)) := fun a j =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub
      ((((hRΦ a).fst.sub contDiff_const).pow 2).add ((hRΦ a).snd.pow 2))))
  have hR' : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R' p.1 a p.2 := fun a =>
    (hRΦ a).fst.add ((hρs.comp contDiff_snd).mul (ContDiff.sum fun j _ =>
      (hwt a j).mul (contDiff_const.sub ((hRc (σ j)).comp contDiff_fst))))
  have hZ' : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z' p.1 a p.2 := fun a =>
    (hRΦ a).snd.add ((hρs.comp contDiff_snd).mul (ContDiff.sum fun j _ =>
      (hwt a j).mul (contDiff_const.sub ((hZc (σ j)).comp contDiff_fst))))
  refine ⟨R', Z', hR', hZ', fun u hu => ⟨?_, fun θ hθ => ?_⟩, fun a θ => ?_, fun a θ => ?_⟩
  · obtain ⟨hc, -⟩ := hS u hu
    obtain ⟨hVσ, hVo⟩ := hval u hu
    refine ⟨fun a => (hR' a).comp (f := fun θ => (u, θ)) (contDiff_prodMk_right u),
      fun a => (hZ' a).comp (f := fun θ => (u, θ)) (contDiff_prodMk_right u), fun a θ => ?_,
      fun θ a b er ez => ?_, fun a θ => ?_, fun a θ => ?_⟩
    · by_cases h : ρ θ = 0
      · simp only [R', h, zero_mul, add_zero]
        exact hc.pos a _
      · obtain ⟨k, hk⟩ := hρne θ h
        rw [(hat u hu a θ k hk).1]
        by_cases hb : (π ^ k) a ∈ range σ
        · obtain ⟨j, hj⟩ := hb
          rw [← hj, (hVσ j).1]
          linarith [(abs_lt.1 (hdisc u hu j θ).1).1, (hin j).1]
        · rw [(hVo _ hb).1, mul_zero, add_zero]
          exact hc.pos _ 0
    · by_cases h : ρ θ = 0
      · simp only [R', Z', h, zero_mul, add_zero] at er ez
        exact hc.inj _ a b er ez
      · obtain ⟨k, hk⟩ := hρne θ h
        rw [(hat u hu a θ k hk).1, (hat u hu b θ k hk).1] at er
        rw [(hat u hu a θ k hk).2, (hat u hu b θ k hk).2] at ez
        refine (π ^ k).injective ?_
        have mixed : ∀ (j : Fin g) (x : Fin M), x ∉ range σ →
            R u (σ j) 0 + ρ θ * (c j - R u (σ j) 0) = R u x 0 →
            Z u (σ j) 0 + ρ θ * -Z u (σ j) 0 = Z u x 0 → False := fun j x hx e1 e2 => by
          obtain ⟨d1, d2⟩ := hdisc u hu j θ
          rw [e1, abs_lt] at d1
          rw [e2, abs_lt] at d2
          exact (hole hu).2 x hx ⟨⟨by linarith [(hin j).1], by linarith [(hin j).2]⟩,
            by linarith, by linarith⟩
        by_cases ha : (π ^ k) a ∈ range σ <;> by_cases hb : (π ^ k) b ∈ range σ
        · obtain ⟨i, hi'⟩ := ha
          obtain ⟨j, hj⟩ := hb
          rw [← hi', ← hj, (hVσ i).1, (hVσ j).1] at er
          obtain ⟨d1, d2⟩ := abs_lt.1 (hdisc u hu i θ).1
          obtain ⟨d3, d4⟩ := abs_lt.1 (hdisc u hu j θ).1
          simp only [c] at d1 d2 d3 d4 er
          rw [← hi', ← hj]
          congr 1
          have h1 : (i.val : ℝ) < j.val + 1 := by linarith
          have h2 : (j.val : ℝ) < i.val + 1 := by linarith
          have h1' : i.val < j.val + 1 := by exact_mod_cast h1
          have h2' : j.val < i.val + 1 := by exact_mod_cast h2
          exact Fin.ext (by omega)
        · obtain ⟨i, hi'⟩ := ha
          rw [← hi', (hVσ i).1, (hVo _ hb).1, mul_zero, add_zero] at er
          rw [← hi', (hVσ i).2, (hVo _ hb).2, mul_zero, add_zero] at ez
          exact (mixed i _ hb er ez).elim
        · obtain ⟨j, hj⟩ := hb
          rw [← hj, (hVσ j).1, (hVo _ ha).1, mul_zero, add_zero] at er
          rw [← hj, (hVσ j).2, (hVo _ ha).2, mul_zero, add_zero] at ez
          exact (mixed j _ ha er.symm ez.symm).elim
        · rw [(hVo _ ha).1, (hVo _ hb).1] at er
          rw [(hVo _ ha).2, (hVo _ hb).2] at ez
          exact hc.inj 0 _ _ (by linarith) (by linarith)
    · simp only [R', hΦp, hρp, hc.shift_r, hc.shift_z]
    · simp only [Z', hΦp, hρp, hc.shift_r, hc.shift_z]
  · have hk : Φ θ = ((0 : ℤ) : ℝ) * (2 * Real.pi) := hΦ0 0 θ (by
      rw [Int.cast_zero, zero_mul, sub_zero]; linarith)
    have e := fun b => hat u hu b θ 0 hk
    simp only [zpow_zero, Equiv.Perm.one_apply, hρ1 θ hθ, one_mul] at e
    refine ⟨fun j => ?_, fun b hb => ?_⟩
    · rw [(e _).1, (e _).2, ((hval u hu).1 j).1, ((hval u hu).1 j).2]
      exact ⟨by ring, by ring⟩
    · rw [(e b).1, (e b).2, ((hval u hu).2 b hb).1, ((hval u hu).2 b hb).2, add_zero, add_zero]
      exact (hole hu).2 b hb
  · simp only [R', Z', V, W, c, ((h0 0 (by simp)).1 _).1, ((h0 0 (by simp)).1 _).2, sub_self,
      mul_zero, Finset.sum_const_zero, add_zero, and_self]
  · simp only [R', Z', V, W, c, ((h1 0 (by simp)).1 _).1, ((h1 0 (by simp)).1 _).2, sub_self,
      mul_zero, Finset.sum_const_zero, add_zero, and_self]

/-- Changing the angle within `|θ| ≤ π/2` moves a loop with standing strands with the box at
rest. -/
theorem exists_isotopy_reparam {π : Equiv.Perm (Fin M)} {r z : Fin M → ℝ → ℝ}
    (hc : IsConfLoop π r z) {hi : ℝ} (hlo : 0 ≤ hi - g) {σ : Fin g → Fin M}
    (hr : IsStanding hi σ (Real.pi / 2) r z) {φ φ' : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ContDiff ℝ ∞ φ') (hp : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi)
    (hp' : ∀ θ, φ' (θ + 2 * Real.pi) = φ' θ + 2 * Real.pi)
    (hb : ∀ θ, |θ| ≤ 3 * Real.pi / 8 → |φ θ| ≤ Real.pi / 2 ∧ |φ' θ| ≤ Real.pi / 2)
    {f : Fin n → Fin M} (hf : ∀ x, ∃! c, π.SameCycle (f c) x) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ ψ ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (hi - g + 1 / 16) (hi - 1 / 16) → |p.2| ≤ 1 / 4 →
        ∀ θ, |θ| ≤ 5 * Real.pi / 16 → ψ 1 (cyl p θ) = cyl p θ) ∧
      ∀ c t, ψ 1 (cyl (r (f c) (φ (minimalPeriod π (f c) * t)),
          z (f c) (φ (minimalPeriod π (f c) * t))) (minimalPeriod π (f c) * t)) =
        cyl (r (f c) (φ' (minimalPeriod π (f c) * t)),
          z (f c) (φ' (minimalPeriod π (f c) * t))) (minimalPeriod π (f c) * t) := by
  have hφs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * φ p.2 + p.1 * φ' p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
      (contDiff_fst.mul (hφ'.comp contDiff_snd))
  have hmid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, |θ| ≤ 3 * Real.pi / 8 →
      |(1 - u) * φ θ + u * φ' θ| ≤ Real.pi / 2 := fun u hu θ hθ => by
    obtain ⟨h1, h2⟩ := hb θ hθ
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [hu.1, hu.2]
  obtain ⟨ψ, hψ, hψb, hψ1⟩ := exists_isotopy_standing
    (R := fun u a θ => r a ((1 - u) * φ θ + u * φ' θ))
    (Z := fun u a θ => z a ((1 - u) * φ θ + u * φ' θ))
    (fun a => (hc.contDiff_r a).comp hφs) (fun a => (hc.contDiff_z a).comp hφs)
    (fun u _ => hc.comp_reparam ((contDiff_const.mul hφ).add (contDiff_const.mul hφ'))
      fun θ => by rw [hp, hp']; ring)
    hlo (σ := σ) (fun u hu θ hθ => hr _ (hmid u hu θ hθ)) hf
  exact ⟨ψ, hψ, hψb, fun c t => by simpa using hψ1 c t⟩

/-- A homotopy out of the rectangle with holes between loops with standing strands moves the
swept curves by an isotopy that fixes the box. -/
theorem exists_isotopy_of_restHomotopic {π : Equiv.Perm (Fin M)} {r z r' z' : Fin M → ℝ → ℝ}
    {hi : ℝ} (hlo : 0 ≤ hi - g) {σ : Fin g → Fin M}
    (hh : RestHomotopic (holedPage g hi) π r z r' z') (hr : IsStanding hi σ (Real.pi / 2) r z)
    (hr' : IsStanding hi σ (Real.pi / 2) r' z') {f : Fin n → Fin M}
    (hf : ∀ x, ∃! c, π.SameCycle (f c) x) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ ψ ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (hi - g + 1 / 16) (hi - 1 / 16) → |p.2| ≤ 1 / 4 →
        ∀ θ, |θ| ≤ 5 * Real.pi / 16 → ψ 1 (cyl p θ) = cyl p θ) ∧
      ∀ c t, ψ 1 (cyl (r (f c) (minimalPeriod π (f c) * t),
          z (f c) (minimalPeriod π (f c) * t)) (minimalPeriod π (f c) * t)) =
        cyl (r' (f c) (minimalPeriod π (f c) * t),
          z' (f c) (minimalPeriod π (f c) * t)) (minimalPeriod π (f c) * t) := by
  have hpi := Real.pi_pos
  obtain ⟨Φ, hΦ, hΦp, hΦ0⟩ := exists_collapse
  have hbd : ∀ θ, |θ| ≤ 3 * Real.pi / 8 → |id θ| ≤ Real.pi / 2 ∧ |Φ θ| ≤ Real.pi / 2 :=
    fun θ hθ => by
      refine ⟨hθ.trans (by linarith), ?_⟩
      rw [hΦ0 0 θ (by rw [Int.cast_zero, zero_mul, sub_zero]; linarith), Int.cast_zero,
        zero_mul, abs_zero]
      positivity
  obtain ⟨R, Z, hR, hZ, hS, e0, e1⟩ := exists_pinned hlo hh
    (fun θ hθ => hr θ (hθ.trans (by positivity))) (fun θ hθ => hr' θ (hθ.trans (by positivity)))
    hΦ hΦp hΦ0
  obtain ⟨ψa, hψa, ba, ca⟩ := exists_isotopy_reparam hh.symm.right.1 hlo hr contDiff_id hΦ
    (fun _ => rfl) hΦp hbd hf
  obtain ⟨ψb, hψb, bb, cb⟩ := exists_isotopy_standing hR hZ (fun u hu => (hS u hu).1) hlo
    (σ := σ) (fun u hu => (hS u hu).2) hf
  obtain ⟨ψc, hψc, bc, cc⟩ := exists_isotopy_reparam hh.right.1 hlo hr' hΦ contDiff_id
    hΦp (fun _ => rfl) (fun θ hθ => (hbd θ hθ).symm) hf
  refine ⟨fun u x => ψc u (ψb u (ψa u x)), (hψa.comp hψb).comp hψc,
    fun p hp hp2 θ hθ => ?_, fun c t => ?_⟩
  · simp only
    rw [ba p hp hp2 θ hθ, bb p hp hp2 θ hθ, bc p hp hp2 θ hθ]
  · have h1 := ca c t
    have h2 := cb c t
    have h3 := cc c t
    simp only [id_eq] at h1 h3
    rw [(e0 _ _).1, (e0 _ _).2, (e1 _ _).1, (e1 _ _).2] at h2
    simp only
    rw [h1, h2, h3]

end FieldTheoryResults.SurgeryHQFT

end
