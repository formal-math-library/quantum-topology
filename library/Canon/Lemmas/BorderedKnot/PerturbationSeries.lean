/-
Perturbing a retraction by a nilpotent series.
-/
import Canon.Lemmas.BorderedKnot.PerturbationRelation
import Mathlib.Tactic.NoncommRing

/-!
# Perturbation of a retraction

Over the field with two elements, let `D₀` retract onto `ι`, `p` with the homotopy `h`, and let
the operation without inputs differ from `D₀` by `δ`, with `δ h` nilpotent.  The series
`A = δ + δ h δ + ⋯` turns the retraction into one of the whole operation without inputs, and the
operations transferred along it are computed by running through `h` after each block of inputs.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Perturbation.homotopy`: the perturbed retraction, as ring identities.
* `BorderedKnot.Perturbation.relation_perturbed`: the relation of the transferred operations.
* `BorderedKnot.Perturbation.perturbed_eq`: their recursion.
-/

namespace BorderedKnot.Perturbation

open Coefficients

section Ring

variable {R : Type*} [Ring R] {δ h A D₀ P : R}

/-- The series that solves `A = δ + δ h A` solves the key identity. -/
theorem key (h2 : ∀ x : R, x + x = 0) {n : ℕ} (hn : (δ * h) ^ n = 0)
    (hA : A + δ * h * A + δ = 0) (hQ : D₀ * δ + δ * D₀ + δ * δ = 0)
    (hE : D₀ * h + h * D₀ + 1 + P = 0) : D₀ * A + A * D₀ + A * P * A = 0 := by
  set Z := D₀ * A + A * D₀ + A * P * A with hZ
  have hfix : Z = δ * h * Z := by
    refine eq_of_sub_eq_zero ?_
    have e : Z + δ * h * Z = (A + δ * h * A + δ) * (D₀ + P * A) + D₀ * (A + δ * h * A + δ) +
        δ * (D₀ * h + h * D₀ + 1 + P) * A + δ * (A + δ * h * A + δ) +
        (D₀ * δ + δ * D₀ + δ * δ) * (h * A) + (D₀ * δ + δ * D₀ + δ * δ) := by
      have two : ∀ x y : R, x + y = 0 → x = y := fun x y e => by
        rw [eq_neg_of_add_eq_zero_left e, neg_eq_of_add_eq_zero_left (h2 y)]
      refine two _ _ ?_
      simp only [hZ, mul_add, add_mul, mul_assoc, mul_one]
      abel_nf
      simp only [two_zsmul, h2]
    rw [sub_eq_add_neg, show -(δ * h * Z) = δ * h * Z from
      neg_eq_of_add_eq_zero_left (h2 _), e, hA, hQ, hE]
    simp
  have hpow : ∀ i : ℕ, Z = (δ * h) ^ i * Z := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, ← hfix, ← ih]
  rw [hpow n, hn, zero_mul]

/-- The perturbed retraction: the homotopy, the inclusion, the projection and the square of the
differential of the retract, each composed into the ring. -/
theorem homotopy (h2 : ∀ x : R, x + x = 0) (hA : A + δ * h * A + δ = 0)
    (hA' : A + A * h * δ + δ = 0) (hE : D₀ * h + h * D₀ + 1 + P = 0)
    (hK : D₀ * A + A * D₀ + A * P * A = 0) (hDP : D₀ * P = 0) (hPD : P * D₀ = 0) :
    (D₀ + δ) * (h + h * A * h) + (h + h * A * h) * (D₀ + δ) + 1 =
        (1 + h * A) * P * (1 + A * h) ∧
      (D₀ + δ) * ((1 + h * A) * P) = (1 + h * A) * P * (A * P) ∧
      P * (1 + A * h) * (D₀ + δ) = P * A * (P * (1 + A * h)) ∧ P * A * P * A * P = 0 := by
  have two : ∀ x y : R, x + y = 0 → x = y := fun x y e => by
    rw [eq_neg_of_add_eq_zero_left e, neg_eq_of_add_eq_zero_left (h2 y)]
  refine ⟨two _ _ ?_, two _ _ ?_, two _ _ ?_, ?_⟩
  · rw [show (D₀ + δ) * (h + h * A * h) + (h + h * A * h) * (D₀ + δ) + 1 +
        (1 + h * A) * P * (1 + A * h) = (D₀ * h + h * D₀ + 1 + P) +
        (A + δ * h * A + δ) * h + h * (A + A * h * δ + δ) +
        (D₀ * h + h * D₀ + 1 + P) * (A * h) + h * A * (D₀ * h + h * D₀ + 1 + P) +
        h * (D₀ * A + A * D₀ + A * P * A) * h by
      refine two _ _ ?_
      simp only [mul_add, add_mul, mul_assoc, one_mul, mul_one]
      abel_nf
      simp only [two_zsmul, h2], hE, hA, hA', hK]
    simp
  · rw [show (D₀ + δ) * ((1 + h * A) * P) + (1 + h * A) * P * (A * P) =
        (1 + h * A) * (D₀ * P) + (A + δ * h * A + δ) * P +
        (D₀ * h + h * D₀ + 1 + P) * (A * P) + h * (D₀ * A + A * D₀ + A * P * A) * P by
      refine two _ _ ?_
      simp only [mul_add, add_mul, mul_assoc, one_mul]
      abel_nf
      simp only [two_zsmul, h2], hDP, hA, hE, hK]
    simp
  · rw [show P * (1 + A * h) * (D₀ + δ) + P * A * (P * (1 + A * h)) =
        (P * D₀) * (1 + A * h) + P * (A + A * h * δ + δ) +
        P * A * (D₀ * h + h * D₀ + 1 + P) + P * (D₀ * A + A * D₀ + A * P * A) * h by
      refine two _ _ ?_
      simp only [mul_add, add_mul, mul_assoc, mul_one]
      abel_nf
      simp only [two_zsmul, h2], hPD, hA', hE, hK]
    simp
  · rw [show P * A * P * A * P = P * (D₀ * A + A * D₀ + A * P * A) * P + (P * D₀) * (A * P) +
        P * A * (D₀ * P) by
      refine two _ _ ?_
      simp only [mul_add, add_mul, mul_assoc]
      abel_nf
      simp only [two_zsmul, h2], hK, hPD, hDP]
    simp

/-- The partial sums of `δ + δ h δ + ⋯`. -/
def series (δ h : R) : ℕ → R
  | 0 => 0
  | n + 1 => δ + δ * h * series δ h n

/-- The series can be built from either end. -/
theorem series_succ' (δ h : R) : ∀ n, series δ h (n + 1) = δ + series δ h n * h * δ
  | 0 => by simp [series]
  | n + 1 => by
    conv_lhs => rw [series, series_succ' δ h n]
    conv_rhs => rw [series]
    noncomm_ring

/-- The next partial sum adds one power. -/
theorem series_succ_eq (δ h : R) : ∀ n, series δ h (n + 1) = series δ h n + (δ * h) ^ n * δ
  | 0 => by simp [series]
  | n + 1 => by
    conv_lhs => rw [series, series_succ_eq δ h n]
    conv_rhs => rw [series, pow_succ']
    noncomm_ring

end Ring

section Transfer

variable {α M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module (ZMod 2) M] [Module (ZMod 2) N]
variable (mul : α → α → α →₀ ZMod 2) (d : α → α →₀ ZMod 2)
  (m : List α → M →ₗ[ZMod 2] M) (D₀ η : M →ₗ[ZMod 2] M) (ι : N →ₗ[ZMod 2] M)
  (p : M →ₗ[ZMod 2] N) (n : ℕ)

/-- The blocks of inputs, the operation without inputs less `D₀`. -/
def block (as : List α) : M →ₗ[ZMod 2] M :=
  if as = [] then m [] + D₀ else m as

/-- The perturbation series. -/
def sumSeries : M →ₗ[ZMod 2] M :=
  series (R := Module.End (ZMod 2) M) (m [] + D₀) η n

/-- The perturbed projection. -/
def proj : M →ₗ[ZMod 2] N :=
  p + p ∘ₗ sumSeries m D₀ η n ∘ₗ η

/-- The perturbed homotopy. -/
def homotopyMap : M →ₗ[ZMod 2] M :=
  η + η ∘ₗ sumSeries m D₀ η n ∘ₗ η

/-- The perturbed inclusion. -/
def incl : N →ₗ[ZMod 2] M :=
  ι + η ∘ₗ sumSeries m D₀ η n ∘ₗ ι

/-- The operations before the inclusion: all runs of blocks with `η` after each but the last,
which is projected. -/
noncomputable def perturbed (as : List α) : M →ₗ[ZMod 2] N :=
  if as = [] then p ∘ₗ sumSeries m D₀ η n else
    splitSum (fun u v => if u = [] then 0 else
      blocks m (proj m D₀ η p n) (homotopyMap m D₀ η n) v ∘ₗ m u) as ∘ₗ
        (LinearMap.id + η ∘ₗ sumSeries m D₀ η n)

variable {mul d m D₀ η ι p n}

/-- The retracted data, perturbed, satisfy the hypotheses of the transfer, so the relation
holds. -/
theorem relation_perturbed
    (hm : ∀ as, splitSum (fun u v => m v ∘ₗ m u) as + Coefficients.extend m (barD mul d as) = 0)
    (hD₀ : D₀ ∘ₗ D₀ = 0) (hE : D₀ ∘ₗ η + η ∘ₗ D₀ + LinearMap.id = ι ∘ₗ p)
    (hι : D₀ ∘ₗ ι = 0) (hp : p ∘ₗ D₀ = 0) (hpι : p ∘ₗ ι = LinearMap.id)
    (hn : (((m [] + D₀) ∘ₗ η : M →ₗ[ZMod 2] M) : Module.End (ZMod 2) M) ^ n = 0) (as : List α) :
    splitSum (fun u v => (perturbed m D₀ η p n v ∘ₗ ι) ∘ₗ perturbed m D₀ η p n u ∘ₗ ι) as +
      Coefficients.extend (fun bs => perturbed m D₀ η p n bs ∘ₗ ι) (barD mul d as) = 0 := by
  set A : Module.End (ZMod 2) M := sumSeries m D₀ η n
  set h : Module.End (ZMod 2) M := η
  set δ : Module.End (ZMod 2) M := m [] + D₀
  set D : Module.End (ZMod 2) M := D₀
  set P : Module.End (ZMod 2) M := ι ∘ₗ p
  have h2 : ∀ x : Module.End (ZMod 2) M, x + x = 0 := ZModModule.add_self
  have hn' : (δ * h) ^ n = 0 := hn
  have hfix : series δ h (n + 1) = series δ h n := by rw [series_succ_eq, hn', zero_mul, add_zero]
  have hA : A + δ * h * A + δ = 0 := by
    show series δ h n + δ * h * series δ h n + δ = 0
    rw [add_assoc, add_comm (δ * h * series δ h n) δ,
      show δ + δ * h * series δ h n = series δ h (n + 1) from rfl, hfix, h2]
  have hA' : A + A * h * δ + δ = 0 := by
    show series δ h n + series δ h n * h * δ + δ = 0
    rw [add_assoc, add_comm (series δ h n * h * δ) δ, ← series_succ', hfix, h2]
  have hsq : (m [] : Module.End (ZMod 2) M) * m [] = 0 := by
    have := hm []
    show m [] ∘ₗ m [] = 0
    simpa [splitSum, barD, dList, pList] using this
  have hQ : D * δ + δ * D + δ * δ = 0 := by
    rw [show D * δ + δ * D + δ * δ = (m [] : Module.End (ZMod 2) M) * m [] + D * D by
      rw [← sub_eq_zero, ZModModule.sub_eq_add]
      simp only [δ, D, mul_add, add_mul]
      abel_nf
      simp only [two_zsmul, h2,
        show ∀ x : Module.End (ZMod 2) M, (4 : ℤ) • x = 0 from fun x => by
          rw [show (4 : ℤ) = 2 + 2 from rfl, add_zsmul, h2]], hsq,
      show D * D = 0 from hD₀, add_zero]
  have hE' : D * h + h * D + 1 + P = 0 := by
    rw [show D * h + h * D + 1 = P from hE]; exact h2 P
  have hDP : D * P = 0 := by
    show D₀ ∘ₗ ι ∘ₗ p = 0
    rw [← LinearMap.comp_assoc, hι, LinearMap.zero_comp]
  have hPD : P * D = 0 := by
    show (ι ∘ₗ p) ∘ₗ D₀ = 0
    rw [LinearMap.comp_assoc, hp, LinearMap.comp_zero]
  obtain ⟨r1, r2, r3, r4⟩ := homotopy h2 hA hA' hE' (key h2 hn' hA hQ hE') hDP hPD
  have hD : (m [] : Module.End (ZMod 2) M) = D + δ := by
    simp only [δ, D]
    rw [add_left_comm, h2, add_zero]
  rw [← hD] at r1 r2 r3
  have hPι : P ∘ₗ ι = ι := by
    show (ι ∘ₗ p) ∘ₗ ι = ι
    rw [LinearMap.comp_assoc, hpι, LinearMap.comp_id]
  have hpP : p ∘ₗ P = p := by
    show p ∘ₗ ι ∘ₗ p = p
    rw [← LinearMap.comp_assoc, hpι, LinearMap.id_comp]
  have key' : ∀ bs, transfer m (incl m D₀ η ι n) (proj m D₀ η p n) (homotopyMap m D₀ η n)
      (p ∘ₗ A ∘ₗ ι) bs = perturbed m D₀ η p n bs ∘ₗ ι := fun bs => by
    unfold transfer perturbed
    by_cases hb : bs = []
    · rw [if_pos hb, if_pos hb]; rfl
    · rw [if_neg hb, if_neg hb, splitSum_comp, splitSum_comp]
      refine splitSum_congr bs fun u v => ?_
      split_ifs
      · simp
      · simp [incl, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
  have := relation_transfer mul d m (incl m D₀ η ι n) (proj m D₀ η p n) (homotopyMap m D₀ η n)
    (p ∘ₗ A ∘ₗ ι) hm ?_ ?_ ?_ ?_ as
  · rwa [funext key'] at this
  · have e := congrArg (fun f : Module.End (ZMod 2) M => f ∘ₗ ι) r2
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc, hPι] at e
    rw [show incl m D₀ η ι n = (1 + h * A : Module.End (ZMod 2) M) ∘ₗ ι by
      simp [incl, Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.add_comp,
        LinearMap.comp_assoc, h, A]]
    simp only [Module.End.mul_eq_comp]
    rw [e]
    simp only [P, LinearMap.comp_assoc]
  · have e := congrArg (fun f : Module.End (ZMod 2) M => p ∘ₗ f) r3
    simp only [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hpP] at e
    rw [show proj m D₀ η p n = p ∘ₗ (1 + A * h : Module.End (ZMod 2) M) by
      simp [proj, Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.comp_add, h, A]]
    simp only [Module.End.mul_eq_comp]
    rw [e]
    simp only [P, ← LinearMap.comp_assoc]
  · rw [show proj m D₀ η p n = p ∘ₗ (1 + A * h : Module.End (ZMod 2) M) by
      simp [proj, Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.comp_add, h, A],
      show incl m D₀ η ι n = (1 + h * A : Module.End (ZMod 2) M) ∘ₗ ι by
      simp [incl, Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.add_comp,
        LinearMap.comp_assoc, h, A]]
    refine r1.trans ?_
    simp only [P, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  · have e := congrArg (fun f : Module.End (ZMod 2) M => p ∘ₗ f ∘ₗ ι) r4
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc, hPι, LinearMap.zero_comp,
      LinearMap.comp_zero] at e
    simp only [P, LinearMap.comp_assoc] at e
    rw [← LinearMap.comp_assoc _ ι p, hpι, LinearMap.id_comp] at e
    simpa only [LinearMap.comp_assoc] using e

/-- The perturbed operations split off their first block. -/
theorem perturbed_eq
    (hn : (((m [] + D₀) ∘ₗ η : M →ₗ[ZMod 2] M) : Module.End (ZMod 2) M) ^ n = 0) (as : List α) :
    perturbed m D₀ η p n as = p ∘ₗ block m D₀ as +
      splitSum (fun u v => perturbed m D₀ η p n v ∘ₗ η ∘ₗ block m D₀ u) as := by
  set A : M →ₗ[ZMod 2] M := sumSeries m D₀ η n with hAdef
  set δ : M →ₗ[ZMod 2] M := m [] + D₀ with hδ
  have hA' : A = δ + A ∘ₗ η ∘ₗ δ := by
    have hn' : ((δ : Module.End (ZMod 2) M) * η) ^ n = 0 := hn
    have := series_succ' (R := Module.End (ZMod 2) M) δ η n
    rw [series_succ_eq, hn', zero_mul, add_zero] at this
    rw [hAdef]
    conv_lhs => rw [sumSeries, this]
    rfl
  have hP : ∀ v, perturbed m D₀ η p n v ∘ₗ η + (if v = [] then p else 0) =
      blocks m (proj m D₀ η p n) (homotopyMap m D₀ η n) v := fun v => by
    by_cases hv : v = []
    · subst hv
      rw [if_pos rfl, perturbed, if_pos rfl, blocks, proj, add_comm]
      rfl
    · rw [if_neg hv, add_zero, perturbed, if_neg hv, blocks_eq _ _ _ _ hv, splitSum_comp,
        splitSum_comp]
      refine splitSum_congr v fun u w => ?_
      split_ifs
      · simp
      · simp [homotopyMap, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
  rcases as with _ | ⟨a, r⟩
  · simp only [perturbed, if_pos, block, splitSum, ← hAdef, ← hδ]
    conv_lhs => rw [hA']
    simp [LinearMap.comp_add, LinearMap.comp_assoc]
  set S : M →ₗ[ZMod 2] N := splitSum (fun u v => if u = [] then 0 else
    blocks m (proj m D₀ η p n) (homotopyMap m D₀ η n) v ∘ₗ m u) (a :: r) with hS
  have hG : perturbed m D₀ η p n (a :: r) = S + S ∘ₗ η ∘ₗ A := by
    simp [perturbed, hS, hAdef, LinearMap.comp_add]
  have hSeq : S = p ∘ₗ m (a :: r) +
      splitSum (fun u v => perturbed m D₀ η p n v ∘ₗ η ∘ₗ m (a :: u)) r := by
    have e : ∀ u v, blocks m (proj m D₀ η p n) (homotopyMap m D₀ η n) v ∘ₗ m (a :: u) =
        (if v = [] then p ∘ₗ m (a :: u) else 0) +
          perturbed m D₀ η p n v ∘ₗ η ∘ₗ m (a :: u) := fun u v => by
      rw [← hP v, LinearMap.add_comp, LinearMap.comp_assoc, add_comm]
      split_ifs <;> simp
    have hlast : ∀ (g : List α → M →ₗ[ZMod 2] N) (l : List α),
        splitSum (fun u v => if v = [] then g u else 0) l = g l := fun g l => by
      rw [splitSum_of_snd _ l fun u b v => if_neg (List.cons_ne_nil b v), if_pos rfl]
    rw [hS]
    simp only [splitSum, reduceCtorEq, ↓reduceIte, zero_add, e, splitSum_add]
    rw [hlast fun u => p ∘ₗ m (a :: u)]
  rw [show block m D₀ (a :: r) = m (a :: r) from if_neg (List.cons_ne_nil a r), splitSum,
    show block m D₀ ([] : List α) = δ from if_pos rfl, hG]
  have hrest : splitSum (fun u v => perturbed m D₀ η p n v ∘ₗ η ∘ₗ block m D₀ (a :: u)) r =
      splitSum (fun u v => perturbed m D₀ η p n v ∘ₗ η ∘ₗ m (a :: u)) r :=
    splitSum_congr r fun u v => by rw [block, if_neg (List.cons_ne_nil a u)]
  rw [hrest, add_left_comm, ← hSeq, add_comm _ S]
  congr 1
  conv_lhs => rw [hA']
  simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]

end Transfer

end BorderedKnot.Perturbation
