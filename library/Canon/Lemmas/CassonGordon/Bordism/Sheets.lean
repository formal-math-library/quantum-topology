/-
The tubes over a tube in a finite regular covering.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Manifold.CircleExp

/-!
# The tubes over a tube in a finite regular covering

Over a tube `ℝ² × S¹` in the base of a quotient covering for a finite commutative group `G` lie
tubes indexed by the cosets of a cyclic subgroup of order `d`, each covering it by the `d`-th
power of the angle.

## Main results

* `Knot.CassonGordon.exists_sheets`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon

/-- **The tubes over a tube.** -/
theorem exists_sheets {E B G : Type} [TopologicalSpace E] [TopologicalSpace B] [CommGroup G]
    [Finite G] [MulAction G E] {p : C(E, B)} (hp : IsQuotientCoveringMap p G)
    (τ : C(EuclideanSpace ℝ (Fin 2) × Circle, B)) (hτ : Injective τ) :
    ∃ (d : ℕ) (ι : Type) (_ : Fintype ι) (ρ : ι → C(EuclideanSpace ℝ (Fin 2) × Circle, E))
      (_ : ι × Fin d ≃ G), 0 < d ∧ (∀ a q, p (ρ a q) = τ (q.1, q.2 ^ d)) ∧
      (∀ a a' q q', ρ a q = ρ a' q' → a = a' ∧ q = q') ∧
      ∀ x q, p x = τ q → ∃ a q', ρ a q' = x := by
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  let ex : C(EuclideanSpace ℝ (Fin 2) × ℝ, EuclideanSpace ℝ (Fin 2) × Circle) :=
    ⟨Prod.map id Circle.exp, continuous_id.prodMap Circle.exp.continuous⟩
  obtain ⟨e₀, he₀⟩ := hp.surjective (τ (ex (0, 0)))
  obtain ⟨Λ, ⟨hΛ0, hΛ⟩, -⟩ :=
    hp.isCoveringMap.existsUnique_continuousMap_lifts (τ.comp ex) (0, 0) e₀ he₀
  have hpΛ : ∀ v t, p (Λ (v, t)) = τ (v, Circle.exp t) := fun v t => congrFun hΛ (v, t)
  obtain ⟨h, hh⟩ : ∃ h : G, h • e₀ = Λ (0, 2 * Real.pi) := by
    refine hp.apply_eq_iff_mem_orbit.1 ?_
    rw [hpΛ, he₀, Circle.exp_two_pi]
    exact congrArg τ (Prod.ext rfl Circle.exp_zero.symm)
  have hper : ∀ v t, Λ (v, t + 2 * Real.pi) = h • Λ (v, t) := by
    intro v t
    refine congrFun (hp.isCoveringMap.eq_of_comp_eq
      (g₁ := fun x : EuclideanSpace ℝ (Fin 2) × ℝ => Λ (x.1, x.2 + 2 * Real.pi))
      (g₂ := fun x => h • Λ x) (by fun_prop) ((continuous_const_smul h).comp Λ.continuous)
      (funext fun x => ?_) (0, 0) ?_) (v, t)
    · show p (Λ (x.1, x.2 + 2 * Real.pi)) = p (h • Λ x)
      rw [hp.map_smul, hpΛ, Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact (hpΛ x.1 x.2).symm
    · show Λ (0, 0 + 2 * Real.pi) = h • Λ (0, 0)
      rw [zero_add, hΛ0, hh]
  have hzper : ∀ (k : ℤ) v t, Λ (v, t + k * (2 * Real.pi)) = h ^ k • Λ (v, t) := by
    intro k
    induction k with
    | zero => intro v t; simp
    | succ j ih =>
      intro v t
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hper, ih, smul_smul,
        ← zpow_one_add, add_comm (1 : ℤ)]
    | pred j ih =>
      intro v t
      refine smul_left_cancel h ?_
      rw [← hper, smul_smul, ← zpow_one_add, show (1 + (-↑j - 1) : ℤ) = -↑j by ring, ← ih]
      refine congrArg Λ (Prod.ext rfl ?_)
      push_cast
      ring
  set d := orderOf h with hd
  have hd0 : 0 < d := orderOf_pos h
  let S : Subgroup G := Subgroup.zpowers h
  have : Fintype (G ⧸ S) := Fintype.ofFinite _
  -- the sheet of a coset
  have hq : IsQuotientMap ex := (IsOpenQuotientMap.id.prodMap
    (g := (Circle.exp : ℝ → Circle)) ⟨Circle.exp_surjective, Circle.exp.continuous,
      (Manifold.isLocalDiffeomorph_circleExp (n := ∞)).isLocalHomeomorph.isOpenMap⟩).isQuotientMap
  let Λd : C(EuclideanSpace ℝ (Fin 2) × ℝ, E) := ⟨fun x => Λ (x.1, d * x.2), by fun_prop⟩
  have hfac : FactorsThrough Λd ex := by
    rintro ⟨v, t⟩ ⟨v', t'⟩ he0
    obtain ⟨rfl, he⟩ : v = v' ∧ Circle.exp t = Circle.exp t' := Prod.mk.inj he0
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 he
    show Λ (v, d * (t' + k * (2 * Real.pi))) = Λ (v, d * t')
    rw [mul_add, ← mul_assoc, show (d : ℝ) * k = ((d * k : ℤ) : ℝ) by push_cast; ring, hzper,
      zpow_mul, zpow_natCast, hd, pow_orderOf_eq_one, one_zpow, one_smul]
  let ρ₀ : C(EuclideanSpace ℝ (Fin 2) × Circle, E) := hq.lift Λd hfac
  have hρ₀ : ∀ v t, ρ₀ (v, Circle.exp t) = Λ (v, d * t) := fun v t =>
    DFunLike.congr_fun (hq.lift_comp Λd hfac) (v, t)
  let ρ : G ⧸ S → C(EuclideanSpace ℝ (Fin 2) × Circle, E) := fun a =>
    ⟨fun q => a.out • ρ₀ q, (continuous_const_smul _).comp ρ₀.continuous⟩
  let e : (G ⧸ S) × Fin d → G := fun x => x.1.out * h ^ (x.2 : ℕ)
  have hsplit : ∀ (g : G), ∃ k : ℤ, g = (g : G ⧸ S).out * h ^ k := fun g => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ S)))
    exact ⟨k, by rw [hk, mul_inv_cancel_left]⟩
  have hcoset : ∀ (a a' : G ⧸ S) (k : ℤ), a'.out * h ^ k = a.out → a = a' := fun a a' k hk => by
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' a', QuotientGroup.eq, ← hk,
      mul_inv_rev, inv_mul_cancel_right]
    exact S.inv_mem (Subgroup.zpow_mem_zpowers h k)
  have he : Bijective e := by
    refine ⟨fun ⟨a, r⟩ ⟨a', r'⟩ hxx => ?_, fun g => ?_⟩
    · obtain rfl : a = a' := hcoset a a' ((r' : ℕ) - (r : ℕ)) (by
        rw [zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc, show a'.out * h ^ (r' : ℕ) =
          a.out * h ^ (r : ℕ) from hxx.symm, mul_inv_cancel_right])
      exact Prod.ext rfl (Fin.ext (pow_injOn_Iio_orderOf r.2 r'.2 (mul_left_cancel hxx)))
    · obtain ⟨k, hk⟩ := hsplit g
      obtain ⟨r, hr⟩ : ∃ r : Fin d, h ^ (r : ℕ) = h ^ k :=
        ⟨⟨(k % (d : ℤ)).toNat, by
          have := Int.emod_lt_of_pos k (Int.natCast_pos.2 hd0)
          have := Int.emod_nonneg k (Int.natCast_ne_zero.2 hd0.ne')
          omega⟩, by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k
            (Int.natCast_ne_zero.2 hd0.ne')), hd, zpow_mod_orderOf]⟩
      exact ⟨(_, r), (congrArg (_ * ·) hr).trans hk.symm⟩
  refine ⟨d, G ⧸ S, inferInstance, ρ, Equiv.ofBijective e he, hd0, fun a q => ?_,
    fun a a' q q' hq' => ?_, fun x q hx => ?_⟩
  · obtain ⟨v, z⟩ := q
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    show p (a.out • ρ₀ (v, Circle.exp t)) = τ (v, Circle.exp t ^ d)
    rw [hp.map_smul, hρ₀, hpΛ, Circle.exp_natCast_mul]
  · obtain ⟨v, z⟩ := q
    obtain ⟨v', z'⟩ := q'
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z'
    change a.out • ρ₀ (v, Circle.exp t) = a'.out • ρ₀ (v', Circle.exp t') at hq'
    rw [hρ₀, hρ₀] at hq'
    have h1 := congrArg p hq'
    rw [hp.map_smul, hp.map_smul, hpΛ, hpΛ] at h1
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (hτ h1)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
    rw [hk, hzper, smul_smul] at hq'
    have h3 := IsCancelSMul.right_cancel _ _ _ hq'
    obtain rfl := (hcoset a' a k h3).symm
    have h4 : h ^ k = 1 := mul_left_cancel (h3.trans (mul_one _).symm)
    obtain ⟨l, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.2 h4
    refine ⟨rfl, Prod.ext rfl ?_⟩
    have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd0.ne'
    have h5 : t = t' + l * (2 * Real.pi) := by
      refine mul_left_cancel₀ hdr ?_
      rw [hk, hd]
      push_cast
      ring
    exact Circle.exp_eq_exp.2 ⟨l, h5⟩
  · obtain ⟨v, z⟩ := q
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 (hx.trans (hpΛ v t).symm)
    obtain ⟨k, hk⟩ := hsplit g
    refine ⟨(g : G ⧸ S), (v, Circle.exp ((t + k * (2 * Real.pi)) / d)), ?_⟩
    show (g : G ⧸ S).out • ρ₀ _ = g • Λ (v, t)
    rw [hρ₀, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd0.ne'), hzper, smul_smul, ← hk]

end Knot.CassonGordon
