/-
A basis of the functions with one pole on a compact Riemann surface.
-/
import Canon.Lemmas.ComplementaryLemmas.PoleOrderBasis.Expansion

/-!
# A basis of the functions with one pole

On a compact connected Riemann surface the functions that are holomorphic off a point `Q` have a
basis indexed by the orders of their poles at `Q`. In a coordinate `t` at `Q` the member of order
`n` is `t^(-n)` plus terms of higher degree, without `t^(-m)` for the order `m` of another member.

## Main definitions

* `ComplementaryLemmas.PoleOrderBasis.basis`: the basis.

## Main results

* `ComplementaryLemmas.PoleOrderBasis.lt_meromorphicOrderAt_sub`: the leading terms.
-/

open Filter Module RiemannSurface Set
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.PoleOrderBasis

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] (c : BoundaryCoordinates X 1)

/-- The functions holomorphic off the marked point, as their expansions there. -/
def equivLaurentSubspace : functionsRegularAway (c.point 0) ≃ₗ[ℂ] laurentSubspace c :=
  (LinearEquiv.ofInjective (expansion c) <| (injective_iff_map_eq_zero _).2 fun _ h =>
    eq_zero_of_expansion fun m _ => by rw [h, HahnSeries.coeff_zero]) ≪≫ₗ
      LinearEquiv.ofEq _ _ (range_expansion c)

/-- The basis of the functions holomorphic off the marked point by the orders of their poles. -/
def basis : Basis (poleOrders (laurentSubspace c)) ℂ (functionsRegularAway (c.point 0)) :=
  (reducedBasis fun _ => eq_zero_of_mem_laurentSubspace).map (equivLaurentSubspace c).symm

variable {c}

/-- The expansions of the members of the basis. -/
theorem expansion_basis (n : poleOrders (laurentSubspace c)) :
    expansion c (basis c n) = reducedBasis (fun _ => eq_zero_of_mem_laurentSubspace) n := by
  rw [basis, Basis.map_apply]
  exact congrArg Subtype.val ((equivLaurentSubspace c).apply_symm_apply _)

/-- The coordinates of a function in the basis are coefficients of its expansion. -/
theorem repr_basis (φ : functionsRegularAway (c.point 0)) (n : poleOrders (laurentSubspace c)) :
    (basis c).repr φ n = (expansion c φ).coeff (-(n : ℕ)) :=
  rfl

/-- The members of the basis have no poles of the order of another member. -/
theorem coeff_expansion_basis (n m : poleOrders (laurentSubspace c)) :
    (expansion c (basis c n)).coeff (-(m : ℕ)) = if m = n then 1 else 0 := by
  rw [expansion_basis, coeff_reducedBasis]

/-- The member of order `n` has a pole of that order. -/
theorem coeff_expansion_basis_of_lt (n : poleOrders (laurentSubspace c)) {m : ℤ}
    (hm : m < -(n : ℕ)) : (expansion c (basis c n)).coeff m = 0 := by
  rw [expansion_basis, coeff_reducedBasis_of_lt _ _ hm]

/-- **The leading terms.** In the coordinate `t` the member of order `n` is `t^(-n)` plus terms of
higher degree. -/
theorem lt_meromorphicOrderAt_sub (n : poleOrders (laurentSubspace c)) {f : X → ℂ}
    (hf : (f : Germ (codiscrete X) ℂ) = basis c n) :
    _root_.MeromorphicAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 ∧
      ((-(n : ℤ) : ℤ) : WithTop ℤ) <
        meromorphicOrderAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 := by
  have h := Laurent.add (hasLaurentSeriesAt_expansion _ hf)
    (Laurent.hasLaurentSeriesAt_single (-(n : ℤ)) (-1))
  simp only [sub_zero, neg_one_mul, ← sub_eq_add_neg, Function.comp_apply] at h
  refine ⟨Laurent.meromorphicAt h, ?_⟩
  rw [Laurent.meromorphicOrderAt_eq_orderTop h]
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (Int.lt_succ _))
    (HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_)
  rw [HahnSeries.coeff_add]
  obtain h1 | rfl := (Int.lt_add_one_iff.1 (WithTop.coe_lt_coe.1 hj)).lt_or_eq
  · rw [coeff_expansion_basis_of_lt n h1, HahnSeries.coeff_single_of_ne h1.ne, add_zero]
  · rw [coeff_expansion_basis, HahnSeries.coeff_single_same, if_pos rfl, add_neg_cancel]

end ComplementaryLemmas.PoleOrderBasis
