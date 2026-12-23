/-
Real logarithms of maps to the circle: homotopies, slices of a product with the line, and
level sets that separate the two ends.
-/
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.ContinuousLog.Rank
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Real logarithms of maps to the circle

A continuous map `u : X → S¹` has a *real logarithm* if `u = Circle.exp ∘ w` for a continuous
`w : X → ℝ`; the maps with a real logarithm are the trivial elements of `H¹(X; ℤ) = [X, S¹]`.

## Main results

* `Circle.exists_lift_of_homotopy`: having a real logarithm is invariant under homotopy.
* `Circle.exists_lift_of_slice`: a map on `ℝ × X` has a real logarithm as soon as its
  restriction to one slice `{s} × X` has one.
* `Circle.exists_lift_of_separating`: if a continuous function `G` on `ℝ × X` is negative on
  one slice and positive on another, then a map `u : X → S¹` whose pull-back to the level set
  `G = 0` has a real logarithm has a real logarithm itself.  So the level set, which separates
  the two slices, carries all of `H¹(X; ℤ)`.
* `Circle.exists_separating_lift`: if finitely many maps `ℝ × X → S¹`, trivial on two slices,
  multiply to a map of degree one between these slices, then one of them has a real logarithm
  whose values on the two slices differ, so that a level set of it separates the slices.
* `ContinuousLog.IsLogBasis.card_le_of_circle_injective`: if the pull-back along `π : Y → X`
  is injective on maps to the circle modulo those with a real logarithm, then a logarithmic
  basis of `X` has at most as many members as one of `Y`.
-/

open Real unitInterval

open scoped BigOperators

namespace Circle

variable {X : Type*} [TopologicalSpace X]

/-- The exponential of a finite sum is the product of the exponentials. -/
theorem exp_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    Circle.exp (∑ j ∈ s, x j) = ∏ j ∈ s, Circle.exp (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, Circle.exp_add, ih]

/-- A continuous real function on a preconnected space whose exponential is constant is
constant. -/
theorem apply_eq_apply_of_exp_eq [PreconnectedSpace X] (D : C(X, ℝ))
    (h : ∀ x y, Circle.exp (D x) = Circle.exp (D y)) (x y : X) : D x = D y :=
  congrFun (Circle.eq_of_exp_eq (F := D) (G := fun _ => D y) D.continuous continuous_const
    (fun a => h a y) y rfl) x

/-- Two maps from a path-connected, locally path-connected space to the circle with the same
class differ by the exponential of a real function. -/
theorem exists_lift_div_of_fundamentalGroupEquiv_map_eq {N : Type*} [TopologicalSpace N]
    [PathConnectedSpace N] [LocallyPathConnectedSpace N] (f g : C(N, Circle)) (x₀ : N)
    (h : ∀ γ : FundamentalGroup N x₀, fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) =
      fundamentalGroupEquiv (g x₀) (FundamentalGroup.map g x₀ γ)) :
    ∃ Q : C(N, ℝ), ∀ x, f x = g x * Circle.exp (Q x) := by
  have hq : ∀ γ : FundamentalGroup N x₀, FundamentalGroup.map (f * g⁻¹) x₀ γ = 1 := fun γ => by
    apply (fundamentalGroupEquiv ((f * g⁻¹) x₀)).injective
    rw [fundamentalGroupEquiv_map_mul, fundamentalGroupEquiv_map_inv', h γ, mul_inv_cancel,
      map_one]
  obtain ⟨Q, hQ⟩ := exists_lift_of_forall_map_eq_one (f * g⁻¹) x₀ hq
  refine ⟨Q, fun x => ?_⟩
  rw [hQ x]
  show f x = g x * (f x * (g x)⁻¹)
  rw [mul_comm (f x), mul_inv_cancel_left]

/-- **Homotopy invariance.** If the start of a homotopy of maps to the circle has a real
logarithm, so has its end. -/
theorem exists_lift_of_homotopy (H : C(I × X, Circle)) (v : C(X, ℝ))
    (hv : ∀ y, Circle.exp (v y) = H (0, y)) : ∃ w : C(X, ℝ), ∀ y, Circle.exp (w y) = H (1, y) := by
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy H v fun y => (hv y).symm).comp
    ((ContinuousMap.const X (1 : I)).prodMk (ContinuousMap.id X)), fun y => ?_⟩
  exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H v fun y => (hv y).symm) (1, y)

/-- A map from `ℝ × X` to the circle whose restriction to one slice `{s₁} × X` has a real
logarithm has a real logarithm: the line contracts to the point `s₁`. -/
theorem exists_lift_of_slice (γ : C(ℝ × X, Circle)) (s₁ : ℝ) (v : C(X, ℝ))
    (hv : ∀ y, Circle.exp (v y) = γ (s₁, y)) :
    ∃ G : C(ℝ × X, ℝ), ∀ a, Circle.exp (G a) = γ a := by
  let c : C(I × (ℝ × X), ℝ × X) :=
    ⟨fun q => (s₁ + (q.1 : ℝ) * (q.2.1 - s₁), q.2.2), by fun_prop⟩
  obtain ⟨w, hw⟩ := exists_lift_of_homotopy (γ.comp c) (v.comp ⟨fun a => a.2, continuous_snd⟩)
    (fun a => by
      show Circle.exp (v a.2) = γ (s₁ + ((0 : I) : ℝ) * (a.1 - s₁), a.2)
      rw [hv, Set.Icc.coe_zero, zero_mul, add_zero])
  refine ⟨w, fun a => ?_⟩
  rw [hw a]
  show γ (s₁ + ((1 : I) : ℝ) * (a.1 - s₁), a.2) = γ a
  rw [Set.Icc.coe_one, one_mul, add_sub_cancel]

/-- **A separating level set carries the first cohomology.** Let `G` be a continuous function
on `ℝ × X` that is negative on the slice `{s₁} × X` and positive on the slice `{s₂} × X`, and
let `u : X → S¹` be a map whose pull-back to the level set `G = 0` under the projection to `X`
has a real logarithm.  Then `u` has a real logarithm. -/
theorem exists_lift_of_separating [NormalSpace (ℝ × X)] (G : C(ℝ × X, ℝ)) {s₁ s₂ : ℝ}
    (hneg : ∀ y, G (s₁, y) < 0) (hpos : ∀ y, 0 < G (s₂, y)) (u : C(X, Circle))
    (v : C(↥(G ⁻¹' {0}), ℝ)) (hv : ∀ a : ↥(G ⁻¹' {0}), Circle.exp (v a) = u (a : ℝ × X).2) :
    ∃ w : C(X, ℝ), ∀ y, Circle.exp (w y) = u y := by
  have hclosed : IsClosed (G ⁻¹' {0}) := isClosed_singleton.preimage G.continuous
  obtain ⟨vt, hvt⟩ := ContinuousMap.exists_restrict_eq hclosed v
  -- the quotient `ω` of `u` by the exponential of the extended logarithm is `1` on the level set
  let ω : ℝ × X → Circle := fun a => u a.2 * Circle.exp (-(vt a))
  have hω : Continuous ω :=
    (u.continuous.comp continuous_snd).mul (Circle.exp.continuous.comp vt.continuous.neg)
  have hω1 : ∀ a, G a = 0 → ω a = 1 := by
    intro a ha
    have h1 : vt a = v ⟨a, ha⟩ := by
      rw [← hvt]
      rfl
    show u a.2 * Circle.exp (-(vt a)) = 1
    rw [h1, Circle.exp_neg, hv ⟨a, ha⟩]
    exact mul_inv_cancel _
  -- cut `ω` off along the level set: the part living where `G ≤ 0` is trivial on the slice `s₂`
  let ωA : C(ℝ × X, Circle) := ⟨fun a => if G a ≤ 0 then ω a else 1,
    Continuous.if_le hω continuous_const G.continuous continuous_const fun a ha => hω1 a ha⟩
  obtain ⟨a, ha⟩ := exists_lift_of_slice ωA s₂ 0 (fun y => by
    show Circle.exp 0 = if G (s₂, y) ≤ 0 then ω (s₂, y) else 1
    rw [if_neg (not_le.2 (hpos y)), Circle.exp_zero])
  refine ⟨⟨fun y => a (s₁, y) + vt (s₁, y), by fun_prop⟩, fun y => ?_⟩
  show Circle.exp (a (s₁, y) + vt (s₁, y)) = u y
  rw [Circle.exp_add, ha]
  show (if G (s₁, y) ≤ 0 then ω (s₁, y) else 1) * Circle.exp (vt (s₁, y)) = u y
  rw [if_pos (hneg y).le]
  show u y * Circle.exp (-(vt (s₁, y))) * Circle.exp (vt (s₁, y)) = u y
  rw [Circle.exp_neg, inv_mul_cancel_right]

/-- **A factor that separates.** Let finitely many maps `γ j : ℝ × X → S¹` be trivial on the
slices `{s₁} × X` and `{s₂} × X` of the connected space `X`, and let their product be
`Circle.exp ∘ B` for a real function `B` that is `0` on the first slice and `2π` on the second.
Then one of the maps has a real logarithm `G + ℓ` such that `G` is negative on one of the two
slices and positive on the other, and this map takes the value `-1 = Circle.exp π` on the level
set `G = 0`. -/
theorem exists_separating_lift [ConnectedSpace X] {ι : Type*} [Fintype ι]
    (γ : ι → C(ℝ × X, Circle)) (B : C(ℝ × X, ℝ)) (hprod : ∀ a, ∏ j, γ j a = Circle.exp (B a))
    {s₁ s₂ : ℝ} (h1 : ∀ j y, γ j (s₁, y) = 1) (h2 : ∀ j y, γ j (s₂, y) = 1)
    (hB1 : ∀ y, B (s₁, y) = 0) (hB2 : ∀ y, B (s₂, y) = 2 * π) :
    ∃ (j : ι) (G : C(ℝ × X, ℝ)) (t₁ t₂ : ℝ), (∀ y, G (t₁, y) < 0) ∧ (∀ y, 0 < G (t₂, y)) ∧
      ∀ a, G a = 0 → γ j a = Circle.exp π := by
  have hpi := Real.pi_pos
  obtain ⟨y₀⟩ : Nonempty X := inferInstance
  -- real logarithms of the factors
  have hlog : ∀ j, ∃ G : C(ℝ × X, ℝ), ∀ a, Circle.exp (G a) = γ j a := fun j =>
    exists_lift_of_slice (γ j) s₁ 0 (fun y => by
      rw [h1 j y]
      exact Circle.exp_zero)
  choose Gl hGl using hlog
  -- their sum differs from `B` by a constant
  let D : C(ℝ × X, ℝ) := ⟨fun a => ∑ j, Gl j a - B a, by fun_prop⟩
  have hD : ∀ a, Circle.exp (D a) = 1 := by
    intro a
    show Circle.exp (∑ j, Gl j a - B a) = 1
    rw [Circle.exp_sub, exp_sum, Finset.prod_congr rfl fun j _ => hGl j a, hprod a]
    exact div_self' _
  have hconst : D (s₁, y₀) = D (s₂, y₀) :=
    apply_eq_apply_of_exp_eq D (fun x y => by rw [hD x, hD y]) _ _
  have hsum : ∑ j, (Gl j (s₂, y₀) - Gl j (s₁, y₀)) = 2 * π := by
    have h3 : ∑ j, Gl j (s₁, y₀) - B (s₁, y₀) = ∑ j, Gl j (s₂, y₀) - B (s₂, y₀) := hconst
    rw [hB1, hB2] at h3
    rw [Finset.sum_sub_distrib]
    linarith
  -- so one factor has different logarithms on the two slices
  obtain ⟨j, hj⟩ : ∃ j, Gl j (s₂, y₀) ≠ Gl j (s₁, y₀) := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_congr rfl fun j _ => sub_eq_zero.2 (hcon j), Finset.sum_const_zero] at hsum
    linarith
  -- the logarithm of this factor is constant on each of the two slices
  have hs1 : ∀ y, Gl j (s₁, y) = Gl j (s₁, y₀) := fun y =>
    apply_eq_apply_of_exp_eq ((Gl j).comp ⟨fun y => (s₁, y), by fun_prop⟩)
      (fun x y => by
        show Circle.exp (Gl j (s₁, x)) = Circle.exp (Gl j (s₁, y))
        rw [hGl, hGl, h1, h1]) y y₀
  have hs2 : ∀ y, Gl j (s₂, y) = Gl j (s₂, y₀) := fun y =>
    apply_eq_apply_of_exp_eq ((Gl j).comp ⟨fun y => (s₂, y), by fun_prop⟩)
      (fun x y => by
        show Circle.exp (Gl j (s₂, x)) = Circle.exp (Gl j (s₂, y))
        rw [hGl, hGl, h2, h2]) y y₀
  -- both constants are multiples of `2π`
  obtain ⟨m₁, hm₁⟩ := Circle.exp_eq_exp.1
    ((hGl j (s₁, y₀)).trans ((h1 j y₀).trans Circle.exp_zero.symm))
  obtain ⟨m₂, hm₂⟩ := Circle.exp_eq_exp.1
    ((hGl j (s₂, y₀)).trans ((h2 j y₀).trans Circle.exp_zero.symm))
  rw [zero_add] at hm₁ hm₂
  have hm : m₁ ≠ m₂ := by
    rintro rfl
    exact hj (hm₂.trans hm₁.symm)
  have hval : ∀ (m : ℤ) (a : ℝ × X), Gl j a - (m * (2 * π) + π) = 0 →
      γ j a = Circle.exp π := by
    intro m a ha
    rw [← hGl j a, sub_eq_zero.1 ha, Circle.exp_add, Circle.exp_int_mul_two_pi, one_mul]
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hle : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast hlt
    refine ⟨j, ⟨fun a => Gl j a - (m₁ * (2 * π) + π), by fun_prop⟩, s₁, s₂, fun y => ?_,
      fun y => ?_, hval m₁⟩
    · show Gl j (s₁, y) - (m₁ * (2 * π) + π) < 0
      rw [hs1, hm₁]
      linarith
    · show 0 < Gl j (s₂, y) - (m₁ * (2 * π) + π)
      rw [hs2, hm₂]
      nlinarith
  · have hle : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hgt
    refine ⟨j, ⟨fun a => Gl j a - (m₂ * (2 * π) + π), by fun_prop⟩, s₂, s₁, fun y => ?_,
      fun y => ?_, hval m₂⟩
    · show Gl j (s₂, y) - (m₂ * (2 * π) + π) < 0
      rw [hs2, hm₂]
      linarith
    · show 0 < Gl j (s₁, y) - (m₂ * (2 * π) + π)
      rw [hs1, hm₁]
      nlinarith

end Circle

namespace ContinuousLog

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ι κ : Type*}

/-- If the pull-back along a continuous map `p : Y → X` is injective modulo exponentials (a
nowhere vanishing function on `X` is an exponential as soon as its pull-back to `Y` is), then a
logarithmic basis of `X` has at most as many members as a logarithmic basis of `Y`. -/
theorem IsLogBasis.card_le_of_injective [Fintype ι] [Fintype κ] {V : ι → X → ℂ}
    {W : κ → Y → ℂ} (hV : IsLogBasis V) (hW : IsLogBasis W) {p : Y → X} (hp : Continuous p)
    (hinj : ∀ f : X → ℂ, Continuous f → (∀ x, f x ≠ 0) →
      (∃ ψ : Y → ℂ, Continuous ψ ∧ ∀ y, f (p y) = Complex.exp (ψ y)) →
        ∃ φ : X → ℂ, Continuous φ ∧ ∀ x, f x = Complex.exp (φ x)) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  -- express the pull-backs of the members of `V` through `W`
  have hex : ∀ i, ∃ (a : κ → ℤ) (ψ : Y → ℂ), Continuous ψ ∧
      ∀ y, V i (p y) = (∏ k, W k y ^ a k) * Complex.exp (ψ y) := fun i =>
    hW.2.2.1 (fun y => V i (p y)) ((hV.1 i).comp hp) fun y => hV.2.1 i (p y)
  choose a ψ hψ ha using hex
  -- the exponent matrix as a linear map
  let A : (ι → ℤ) →ₗ[ℤ] (κ → ℤ) :=
    { toFun := fun n k => ∑ i, n i * a i k
      map_add' := fun n m => by
        ext k
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c n => by
        ext k
        simp [Finset.mul_sum, mul_assoc] }
  have hA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro n hn
    have hn' : ∀ k, ∑ i, n i * a i k = 0 := fun k => congrFun hn k
    refine hV.2.2.2 n ?_
    have hf : Continuous fun x => ∏ i, V i x ^ n i :=
      continuous_finsetProd _ fun i _ => (hV.1 i).zpow₀ (n i) fun x => Or.inl (hV.2.1 i x)
    have hf0 : ∀ x, ∏ i, V i x ^ n i ≠ 0 := fun x =>
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hV.2.1 i x)
    have hpull : ∀ y, ∏ i, V i (p y) ^ n i = Complex.exp (∑ i, n i * ψ i y) := by
      intro y
      -- the pull-back of the power product is an exponential, as its exponents vanish
      have h1 : ∀ i, V i (p y) ^ n i =
          (∏ k, W k y ^ a i k) ^ n i * Complex.exp (n i * ψ i y) := fun i => by
        rw [ha i y, mul_zpow, Complex.exp_int_mul]
      rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, ← Complex.exp_sum]
      have h2 : ∏ i, (∏ k, W k y ^ a i k) ^ n i = 1 := by
        have key := (prod_prod_zpow_zpow (fun k => Units.mk0 (W k y) (hW.2.1 k y)) a n).trans
          (Finset.prod_eq_one fun k _ => by rw [hn' k, zpow_zero])
        have key' := congrArg (Units.val : ℂˣ → ℂ) key
        simpa using key'
      rw [h2, one_mul]
    exact hinj _ hf hf0 ⟨fun y => ∑ i, n i * ψ i y,
      continuous_finsetSum _ fun i _ => continuous_const.mul (hψ i), hpull⟩
  have h := LinearMap.finrank_le_finrank_of_injective hA
  rwa [Module.finrank_pi, Module.finrank_pi] at h

/-- The circle-valued form of `IsLogBasis.card_le_of_injective`: if a map `u : X → S¹` has a
real logarithm as soon as its pull-back along `p : Y → X` has one, then a logarithmic basis of
`X` has at most as many members as a logarithmic basis of `Y`. -/
theorem IsLogBasis.card_le_of_circle_injective [Fintype ι] [Fintype κ] {V : ι → X → ℂ}
    {W : κ → Y → ℂ} (hV : IsLogBasis V) (hW : IsLogBasis W) (p : C(Y, X))
    (hinj : ∀ u : C(X, Circle), (∃ v : C(Y, ℝ), ∀ y, Circle.exp (v y) = u (p y)) →
      ∃ w : C(X, ℝ), ∀ x, Circle.exp (w x) = u x) :
    Fintype.card ι ≤ Fintype.card κ := by
  refine hV.card_le_of_injective hW p.continuous ?_
  rintro f hf h0 ⟨ψ, hψ, h⟩
  have hnorm : ∀ x, (‖f x‖ : ℂ) ≠ 0 := fun x => by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]
    exact h0 x
  -- the unit part of `f`
  have hmem : ∀ x, f x / (‖f x‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun x => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 x))]
  let u : C(X, Circle) := ⟨fun x => ⟨f x / ‖f x‖, hmem x⟩,
    Continuous.subtype_mk (hf.div (Complex.continuous_ofReal.comp hf.norm) hnorm) hmem⟩
  have hu : ∀ y, Circle.exp (ψ y).im = u (p y) := by
    intro y
    apply Subtype.ext
    show Complex.exp ((ψ y).im * Complex.I) = f (p y) / ‖f (p y)‖
    have h3 : ψ y - ((ψ y).re : ℂ) = ((ψ y).im : ℂ) * Complex.I := by
      rw [sub_eq_iff_eq_add']
      exact (Complex.re_add_im (ψ y)).symm
    rw [h y, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, h3]
  obtain ⟨w, hw⟩ := hinj u ⟨⟨fun y => (ψ y).im, Complex.continuous_im.comp hψ⟩, hu⟩
  refine ⟨fun x => (Real.log ‖f x‖ : ℂ) + (w x : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp (hf.norm.log fun x => norm_ne_zero_iff.2 (h0 x))).add
      ((Complex.continuous_ofReal.comp w.continuous).mul continuous_const), fun x => ?_⟩
  have h1 : (Circle.exp (w x) : ℂ) = f x / ‖f x‖ := congrArg Subtype.val (hw x)
  rw [Circle.coe_exp] at h1
  rw [Complex.exp_add, h1, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 x)),
    mul_div_cancel₀ _ (hnorm x)]

end ContinuousLog
