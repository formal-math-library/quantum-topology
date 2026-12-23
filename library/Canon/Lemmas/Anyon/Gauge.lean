/-
The pentagon and hexagon equations are invariant under changes of the basis vectors.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.Anyon.Congr
import Mathlib.Tactic.FieldSimp

/-!
# Gauge invariance of the pentagon and hexagon equations

When the basis vector of each fusion space of `a b → c` is multiplied by a nonzero number
`g a b c`, the F-symbols become
`g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f` and the R-symbols become
`g a b c * (g b a c)⁻¹ * R a b c`. The pentagon and hexagon equations hold for the new symbols
if and only if they hold for the old ones.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ} {g : M → M → M → ℂ}

/-- The pentagon equation is invariant under a change of the basis vectors of the fusion
spaces. -/
theorem pentagon_gauge_iff (hg : ∀ a b c, N a b c → g a b c ≠ 0) :
    Pentagon N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) ↔
      Pentagon N F := by
  have key : ∀ x y z w u p q s t : M,
      N x y p → N p z q → N q w u → N x s u → N y t s → N z w t →
      (((if N p t u then
            (g x y p * g p t u * (g y t s)⁻¹ * (g x s u)⁻¹ * F x y t u p s) *
              (g p z q * g q w u * (g z w t)⁻¹ * (g p t u)⁻¹ * F p z w u q t)
          else 0) =
          ∑ r : M, if N y z r ∧ N x r q ∧ N r w s then
            (g y z r * g r w s * (g z w t)⁻¹ * (g y t s)⁻¹ * F y z w s r t) *
              (g x r q * g q w u * (g r w s)⁻¹ * (g x s u)⁻¹ * F x r w u q s) *
              (g x y p * g p z q * (g y z r)⁻¹ * (g x r q)⁻¹ * F x y z q p r)
          else 0) ↔
        ((if N p t u then F x y t u p s * F p z w u q t else 0) =
          ∑ r : M, if N y z r ∧ N x r q ∧ N r w s then
            F y z w s r t * F x r w u q s * F x y z q p r else 0)) := by
    intro x y z w u p q s t h1 h2 h3 h4 h5 h6
    have n1 := hg _ _ _ h1
    have n2 := hg _ _ _ h2
    have n3 := hg _ _ _ h3
    have n4 := hg _ _ _ h4
    have n5 := hg _ _ _ h5
    have n6 := hg _ _ _ h6
    have hc0 : g x y p * g p z q * g q w u * (g y t s)⁻¹ * (g x s u)⁻¹ * (g z w t)⁻¹ ≠ 0 := by
      simp [n1, n2, n3, n4, n5, n6]
    have eL : (if N p t u then
          (g x y p * g p t u * (g y t s)⁻¹ * (g x s u)⁻¹ * F x y t u p s) *
            (g p z q * g q w u * (g z w t)⁻¹ * (g p t u)⁻¹ * F p z w u q t)
        else 0) =
        g x y p * g p z q * g q w u * (g y t s)⁻¹ * (g x s u)⁻¹ * (g z w t)⁻¹ *
          (if N p t u then F x y t u p s * F p z w u q t else 0) := by
      split_ifs with hp
      · have n7 := hg _ _ _ hp
        field_simp
      · rw [mul_zero]
    have eR : (∑ r : M, if N y z r ∧ N x r q ∧ N r w s then
          (g y z r * g r w s * (g z w t)⁻¹ * (g y t s)⁻¹ * F y z w s r t) *
            (g x r q * g q w u * (g r w s)⁻¹ * (g x s u)⁻¹ * F x r w u q s) *
            (g x y p * g p z q * (g y z r)⁻¹ * (g x r q)⁻¹ * F x y z q p r)
        else 0) =
        g x y p * g p z q * g q w u * (g y t s)⁻¹ * (g x s u)⁻¹ * (g z w t)⁻¹ *
          ∑ r : M, if N y z r ∧ N x r q ∧ N r w s then
            F y z w s r t * F x r w u q s * F x y z q p r else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hr
      · have n7 := hg _ _ _ hr.1
        have n8 := hg _ _ _ hr.2.1
        have n9 := hg _ _ _ hr.2.2
        field_simp
      · rw [mul_zero]
    rw [eL, eR]
    exact (mul_right_injective₀ hc0).eq_iff
  exact ⟨fun h x y z w u p q s t h1 h2 h3 h4 h5 h6 =>
      (key x y z w u p q s t h1 h2 h3 h4 h5 h6).1 (h x y z w u p q s t h1 h2 h3 h4 h5 h6),
    fun h x y z w u p q s t h1 h2 h3 h4 h5 h6 =>
      (key x y z w u p q s t h1 h2 h3 h4 h5 h6).2 (h x y z w u p q s t h1 h2 h3 h4 h5 h6)⟩

/-- One hexagon equation, for exchanges `R`, is invariant under a change of the basis vectors
of the fusion spaces. -/
theorem hexagon_gauge_aux (hg : ∀ a b c, N a b c → g a b c ≠ 0) (R : M → M → M → ℂ)
    (x y z u p q : M) (h1 : N x y p) (h2 : N p z u) (h3 : N z x q) (h4 : N y q u) :
    ((if N y x p ∧ N x z q then
          (g x z q * (g z x q)⁻¹ * R x z q) *
            (g y x p * g p z u * (g x z q)⁻¹ * (g y q u)⁻¹ * F y x z u p q) *
            (g x y p * (g y x p)⁻¹ * R x y p)
        else 0) =
        ∑ r : M, if N y z r ∧ N x r u ∧ N r x u then
          (g y z r * g r x u * (g z x q)⁻¹ * (g y q u)⁻¹ * F y z x u r q) *
            (g x r u * (g r x u)⁻¹ * R x r u) *
            (g x y p * g p z u * (g y z r)⁻¹ * (g x r u)⁻¹ * F x y z u p r)
        else 0) ↔
      ((if N y x p ∧ N x z q then R x z q * F y x z u p q * R x y p else 0) =
        ∑ r : M, if N y z r ∧ N x r u ∧ N r x u then
          F y z x u r q * R x r u * F x y z u p r else 0) := by
  have n1 := hg _ _ _ h1
  have n2 := hg _ _ _ h2
  have n3 := hg _ _ _ h3
  have n4 := hg _ _ _ h4
  have hc0 : g x y p * g p z u * (g z x q)⁻¹ * (g y q u)⁻¹ ≠ 0 := by
    simp [n1, n2, n3, n4]
  have eL : (if N y x p ∧ N x z q then
        (g x z q * (g z x q)⁻¹ * R x z q) *
          (g y x p * g p z u * (g x z q)⁻¹ * (g y q u)⁻¹ * F y x z u p q) *
          (g x y p * (g y x p)⁻¹ * R x y p)
      else 0) =
      g x y p * g p z u * (g z x q)⁻¹ * (g y q u)⁻¹ *
        (if N y x p ∧ N x z q then R x z q * F y x z u p q * R x y p else 0) := by
    split_ifs with hp
    · have n5 := hg _ _ _ hp.1
      have n6 := hg _ _ _ hp.2
      field_simp
    · rw [mul_zero]
  have eR : (∑ r : M, if N y z r ∧ N x r u ∧ N r x u then
        (g y z r * g r x u * (g z x q)⁻¹ * (g y q u)⁻¹ * F y z x u r q) *
          (g x r u * (g r x u)⁻¹ * R x r u) *
          (g x y p * g p z u * (g y z r)⁻¹ * (g x r u)⁻¹ * F x y z u p r)
      else 0) =
      g x y p * g p z u * (g z x q)⁻¹ * (g y q u)⁻¹ *
        ∑ r : M, if N y z r ∧ N x r u ∧ N r x u then
          F y z x u r q * R x r u * F x y z u p r else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · have n7 := hg _ _ _ hr.1
      have n8 := hg _ _ _ hr.2.1
      have n9 := hg _ _ _ hr.2.2
      field_simp
    · rw [mul_zero]
  rw [eL, eR]
  exact (mul_right_injective₀ hc0).eq_iff

/-- The hexagon equations are invariant under a change of the basis vectors of the fusion
spaces. -/
theorem hexagon_gauge_iff (hg : ∀ a b c, N a b c → g a b c ≠ 0) :
    Hexagon N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f)
        (fun a b c => g a b c * (g b a c)⁻¹ * R a b c) ↔
      Hexagon N F R := by
  have e : ∀ a b c : M, (g b a c * (g a b c)⁻¹ * R b a c)⁻¹ =
      g a b c * (g b a c)⁻¹ * (R b a c)⁻¹ := by
    intro a b c
    rw [mul_inv, mul_inv, inv_inv]
    ring
  rw [hexagon_iff_ite, hexagon_iff_ite]
  constructor
  · rintro ⟨k0, k1, k2⟩
    refine ⟨fun a b c hN => ⟨(k0 a b c hN).1, fun h0 => (k0 a b c hN).2 (by rw [h0, mul_zero])⟩,
      fun x y z u p q h1 h2 h3 h4 =>
      (hexagon_gauge_aux hg R x y z u p q h1 h2 h3 h4).1 (k1 x y z u p q h1 h2 h3 h4),
      fun x y z u p q h1 h2 h3 h4 =>
      (hexagon_gauge_aux hg (fun a b c => (R b a c)⁻¹) x y z u p q h1 h2 h3 h4).1 ?_⟩
    have := k2 x y z u p q h1 h2 h3 h4
    simp only [e] at this
    exact this
  · rintro ⟨k0, k1, k2⟩
    refine ⟨fun a b c hN => ⟨(k0 a b c hN).1, mul_ne_zero (mul_ne_zero (hg _ _ _ hN)
        (inv_ne_zero (hg _ _ _ (k0 a b c hN).1))) (k0 a b c hN).2⟩,
      fun x y z u p q h1 h2 h3 h4 =>
      (hexagon_gauge_aux hg R x y z u p q h1 h2 h3 h4).2 (k1 x y z u p q h1 h2 h3 h4),
      fun x y z u p q h1 h2 h3 h4 => ?_⟩
    have := (hexagon_gauge_aux hg (fun a b c => (R b a c)⁻¹) x y z u p q h1 h2 h3 h4).2
      (k2 x y z u p q h1 h2 h3 h4)
    simp only [e]
    exact this

end Anyon
