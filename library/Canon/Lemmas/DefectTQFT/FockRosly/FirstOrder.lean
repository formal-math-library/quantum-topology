/-
Operators that are the identity modulo `ħ`, and the order of half-edges at a vertex.
-/
import Canon.Combinatorics.CiliatedGraph
import Canon.FockRosly.Bracket
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# First-order parts of operators and the order of half-edges

An operator `T` on a module over `k⟦X⟧` is `z ↦ z + X • D z` for an operator `D`, its first-order
part, when it is the identity modulo `X`.  Seen through a map that is semilinear for the constant
coefficient, first-order parts add up under composition.

## Main results

* `DefectTQFT.FockRosly.exists_firstOrder_prod`: the first-order part of a product of operators.
* `DefectTQFT.FockRosly.before_asymm`: the order at a vertex is asymmetric on half-edges.
* `DefectTQFT.FockRosly.edgeEnd_injective`: the ends of the oriented edges are distinct.
-/

open PowerSeries Combinatorics

noncomputable section

namespace DefectTQFT.FockRosly

section FirstOrder

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
  {N : Type*} [AddCommGroup N] [Module k N]

/-- A multiple of `X` vanishes under a map that is semilinear for the constant coefficient. -/
theorem map_X_smul (L : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] N) (z : M) :
    L ((X : k⟦X⟧) • z) = 0 := by
  rw [map_smulₛₗ, constantCoeff_X, zero_smul]

/-- A product of operators that are the identity modulo `X` is the identity modulo `X`, and under
a semilinear map to the residue module its first-order part is the sum of those of the factors. -/
theorem exists_firstOrder_prod {P : Type*} (l : List P) (T D : P → Module.End k⟦X⟧ M)
    (h : ∀ p ∈ l, ∀ z, T p z = z + (X : k⟦X⟧) • D p z) :
    ∃ E : Module.End k⟦X⟧ M, (∀ z, (l.map T).prod z = z + (X : k⟦X⟧) • E z) ∧
      ∀ (L : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] N) (z : M),
        L (E z) = (l.map fun p => L (D p z)).sum := by
  induction l with
  | nil => exact ⟨0, fun z => by simp, fun L z => by simp⟩
  | cons p l ih =>
    obtain ⟨E, hE, hL⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨D p + E + (X : k⟦X⟧) • (D p * E), fun z => ?_, fun L z => ?_⟩
    · rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hE, h p List.mem_cons_self]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add, map_smul,
        smul_add]
      abel
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_X_smul, hL, add_zero,
        List.map_cons, List.sum_cons]

end FirstOrder

section Graph

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)

/-- The order of the half-edges does not depend on the name given to their vertex. -/
theorem order_lt_congr {v w : V} (e : v = w) (x y : H) (hx : Γ.vert x = v) (hy : Γ.vert y = v) :
    (Γ.order v).lt ⟨x, hx⟩ ⟨y, hy⟩ ↔ (Γ.order w).lt ⟨x, hx.trans e⟩ ⟨y, hy.trans e⟩ := by
  subst e
  rfl

/-- Two half-edges are not each before the other. -/
theorem before_asymm {h h' : H} (hb : Γ.Before h h') : ¬Γ.Before h' h := by
  rintro ⟨hv', h2⟩
  obtain ⟨hv, h1⟩ := hb
  rw [order_lt_congr Γ hv] at h2
  let _ := Γ.order (Γ.vert h')
  exact lt_asymm h1 h2

/-- Half-edges that are before one another are different. -/
theorem before_ne {h h' : H} (hb : Γ.Before h h') : h ≠ h' := by
  rintro rfl
  exact before_asymm Γ hb hb

/-- For an orientation an end determines the edge and the side. -/
theorem edgeEnd_injective {S : Set H} (hS : Γ.IsOrientation S) {e f : S} {a b : Bool}
    (h : Γ.edgeEnd e.1 a = Γ.edgeEnd f.1 b) : e = f ∧ a = b := by
  have key : ∀ e f : S, Γ.flip e.1 ≠ f.1 := fun e f he => (hS e.1).1 e.2 (by rw [he]; exact f.2)
  cases a <;> cases b <;> simp only [CiliatedGraph.edgeEnd, Bool.false_eq_true, if_true,
    if_false] at h
  · exact ⟨Subtype.ext h, rfl⟩
  · exact absurd h.symm (key f e)
  · exact absurd h (key e f)
  · refine ⟨Subtype.ext ?_, rfl⟩
    rw [← Γ.flip_flip e.1, h, Γ.flip_flip]

end Graph

end DefectTQFT.FockRosly

end
