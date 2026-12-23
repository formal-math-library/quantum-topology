/-
The proof of the vanishing criterion on the Drinfeld lattice.
-/
import Canon.Export.QuantumGroup.DrinfeldTraceVanishing.Statements
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.CartanMonomial
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.IteratedCoproduct

/-!
# Functionals on the Drinfeld lattice modulo `h`: the proof

The iterated coproducts have the standard values on the generators, so that the general criterion
`Export.DrinfeldLattice.uhB_eq_zero_of_kills_brackets` applies to them.
-/

open PowerSeries QuantumGroup
open scoped TensorProduct

noncomputable section

namespace Export

section Translation

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- The Drinfeld lattice is the lattice of the defects of the iterated coproducts. -/
theorem lattice_eq_drinfeldLattice :
    DrinfeldLattice.lattice (UhB.counit k C t) (iteratedComul k C t) = drinfeldLattice k C t := by
  have h : (DrinfeldLattice.augUnit k (UhB.counit k C t)).toLinearMap =
      Algebra.linearMap k⟦X⟧ (UhB k C t) ∘ₗ (UhB.counit k C t).toLinearMap := rfl
  simp only [DrinfeldLattice.lattice, DrinfeldLattice.defect, DrinfeldLattice.qMap_univ,
    drinfeldLattice, uhDefect, DrinfeldLattice.multiples, h]

/-- The elements of the lattice divisible by `h ^ p` lie in the `p`-th layer. -/
theorem mem_defectLayer {p : ℕ} {x : UhB k C t} (hx : x ∈ drinfeldLattice k C t)
    (hp : x ∈ LinearMap.range (LinearMap.lsmul k⟦X⟧ (UhB k C t) (X ^ p))) :
    x ∈ defectLayer k C t p := by
  refine (Submodule.mem_iInf _).2 fun n => ?_
  rcases le_total p n with h | h <;> rw [Submodule.mem_comap]
  · rw [max_eq_left h]
    exact (Submodule.mem_iInf _).1 hx n
  · obtain ⟨u, rfl⟩ := hp
    exact ⟨uhDefect k C t n u, by
      rw [max_eq_right h, LinearMap.lsmul_apply, LinearMap.lsmul_apply, map_smul]⟩

end Translation

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

omit [CharZero k] in
/-- The product over all indices of the powers of `d_i H_i` is a scalar times that of the powers
of `H_i`. -/
theorem cartanMonomial_eq_smul (C : CartanDatum I) (t : k⟦X⟧) (κ : I →₀ ℕ) :
    UhB.cartanMonomial k C t κ = (PowerSeries.C (∏ i, (C.d i : k) ^ κ i) : k⟦X⟧) •
      Finset.univ.noncommProd (fun i => UhB.H k C t i ^ κ i)
        (fun i _ j _ _ => DrinfeldLattice.commute_H_pow (fun a => κ a) i j) := by
  have hsimple : ∀ i, UhB.simpleRootH k C t i ^ κ i =
      algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C ((C.d i : k) ^ κ i)) *
        UhB.H k C t i ^ κ i := fun i => by
    rw [← Algebra.smul_def, map_pow, map_natCast, ← smul_pow, UhB.simpleRootH,
      Nat.cast_smul_eq_nsmul]
  have hsub : UhB.cartanMonomial k C t κ =
      Finset.univ.noncommProd (fun i => UhB.simpleRootH k C t i ^ κ i)
        (fun i _ j _ _ => (UhB.simpleRootH_commute k C t i j).pow_pow _ _) := by
    rw [UhB.cartanMonomial]
    have := Finset.noncommProd_union_of_disjoint
      (Finset.disjoint_sdiff (s := κ.support) (t := Finset.univ))
      (fun i => UhB.simpleRootH k C t i ^ κ i)
      (fun i _ j _ _ => (UhB.simpleRootH_commute k C t i j).pow_pow _ _)
    simp only [Finset.union_sdiff_of_subset (Finset.subset_univ κ.support)] at this
    rw [this, Finset.noncommProd_eq_pow_card (Finset.univ \ κ.support) _ _ 1 fun i hi => by
      rw [Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hi).2, pow_zero], one_pow, mul_one]
  refine hsub.trans ((Finset.noncommProd_congr rfl (fun i _ => hsimple i) _).trans ?_)
  refine (Finset.noncommProd_mul_distrib
    (fun i => algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C ((C.d i : k) ^ κ i)))
    (fun i => UhB.H k C t i ^ κ i) ?_ ?_ ?_).trans ?_
  rotate_left 3
  · rw [Algebra.smul_def, map_prod]
    refine congrArg₂ (· * ·) ((congrArg (algebraMap k⟦X⟧ (UhB k C t))
      (Finset.noncommProd_eq_prod Finset.univ
        fun i => (PowerSeries.C ((C.d i : k) ^ κ i) : k⟦X⟧)).symm).trans
      (Finset.map_noncommProd _ _ _ _)).symm rfl
  · exact fun i _ j _ _ => Algebra.commute_algebraMap_left _ _
  · exact fun i _ j _ _ => DrinfeldLattice.commute_H_pow (fun a => κ a) i j
  · exact fun i _ j _ _ => Algebra.commute_algebraMap_right _ _

/-- **Vanishing criterion** on the Drinfeld lattice.

Route: the statement holds for every invertible Cartan matrix. The symbols of the elements
with divisible defects are
`Export.DrinfeldLattice.exists_wordSpan_approx`; the induction on the layers and on the root
letters is `Export.DrinfeldLattice.eq_zero_of_kills_brackets`; that the brackets of the generators
are letters with non-zero weights is `Export.DrinfeldLattice.uhB_eq_zero_of_kills_brackets`. -/
theorem eq_zero_of_bracket_eq_zero_drinfeldLattice_proved (C : CartanDatum I) (t : k⟦X⟧)
    (hA : C.cartan.det ≠ 0) (ψ : UhB k C t →+ k)
    (hψ : ∀ (c : k) (x : UhB k C t), ψ ((PowerSeries.C c : k⟦X⟧) • x) = c * ψ x)
    (hX : ∀ v ∈ drinfeldLattice k C t, ψ ((X : k⟦X⟧) • v) = 0)
    (hbracket : ∀ a ∈ drinfeldLattice k C t, ∀ b ∈ drinfeldLattice k C t, ∀ z : UhB k C t,
      (X : k⟦X⟧) • z = a * b - b * a → ψ z = 0)
    (hcont : ∃ N : ℕ, ∀ v ∈ defectLayer k C t N, ψ v = 0)
    (hcartan : ∀ κ : I →₀ ℕ,
      ψ ((X : k⟦X⟧) ^ (κ.sum fun _ n => n) • UhB.cartanMonomial k C t κ) = 0)
    {v : UhB k C t} (hv : v ∈ drinfeldLattice k C t) : ψ v = 0 := by
  rw [← lattice_eq_drinfeldLattice] at hX hbracket hv
  obtain ⟨N, hN⟩ := hcont
  refine DrinfeldLattice.uhB_eq_zero_of_kills_brackets hA
    (Δ := iteratedComul k C t) (fun n i => (iteratedComul_values n i).1)
    (fun n i => (iteratedComul_values n i).2.1) (fun n i => (iteratedComul_values n i).2.2.1)
    ψ hψ hX hbracket ⟨N, fun w hw hwN => hN w (mem_defectLayer ?_ hwN)⟩
    (DrinfeldLattice.apply_list_of_apply_monomial ψ fun κ => ?_) hv
  · rw [← lattice_eq_drinfeldLattice]
    exact hw
  · have h := hcartan (Finsupp.onFinset Finset.univ κ fun i _ => Finset.mem_univ i)
    rw [cartanMonomial_eq_smul, smul_comm, hψ, mul_eq_zero,
      Finsupp.sum_fintype _ _ fun _ => rfl] at h
    refine h.resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ?_)
    exact Nat.cast_ne_zero.2 (C.d_pos i).ne'

end Export

end
