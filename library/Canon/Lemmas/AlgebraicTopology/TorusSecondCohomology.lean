import Canon.Lemmas.AlgebraicTopology.BocksteinReduction
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.CWComplex.TorusSquare
import Canon.Lemmas.Duality.KroneckerDual
import Canon.Lemmas.Manifold.TorusPeriods
import Canon.Lemmas.SingularCohomology.Torsion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The second integral cohomology of the torus has rank one

For the torus `T = ℝ/ℤ × ℝ/ℤ` the group `H²(T; ℤ)` has rank one.

The rank is at least one because the cup product of the two winding classes has infinite order
(`AlgebraicTopology.TorusCup.smul_cup_notMem_singularCoboundaries`).  It is at most one because
any two classes are dependent.  Over `ℚ` this holds since `H²(T; ℚ)` has dimension one: it is
the dual of `H₂(T; ℚ)`, the rational homology of the torus with its cell structure of one vertex,
two edges and one square has Euler characteristic `0` and vanishes above degree two, and `H₀`
and `H₁` are dual to `H⁰ = ℚ` and `H¹ = ℚ²`.  A rational relation between two integral classes
gives an integral one: if an integral `2`-cocycle `α` is the coboundary of a rational cochain
`γ`, the reduction of `γ` modulo `ℤ` is a cocycle with values in `ℚ/ℤ`, its class is killed by
some `N ≠ 0` because `H¹(T; ℚ/ℤ) = (ℚ/ℤ)²` is a torsion group, and then `N γ` differs from an
integral cochain by a rational coboundary, so that `N α` is an integral coboundary.

## Main results

* `Module.finrank_eq_one_of_forall_pair_dependent`: a module in which any two elements are
  dependent and some element is not torsion has rank one.
* `AlgebraicTopology.exists_zsmul_mem_singularCoboundaries_of_rat`: the kernel of
  `H²(X; ℤ) → H²(X; ℚ)` is torsion when `H¹(X; ℚ/ℤ)` is.
* `AlgebraicTopology.exists_zsmul_add_zsmul_mem_singularCoboundaries`: two integral classes of
  degree two are dependent when two rational classes are.
* `AlgebraicTopology.finrank_singularCohomology_rat_two_torus`: `H²(T; ℚ)` has dimension one.
* `AlgebraicTopology.finrank_singularCohomology_two_torus`: `H²(T; ℤ)` has rank one.
-/

universe u

open CategoryTheory Simplicial Opposite

/-- A module in which any two elements are linearly dependent and some element is not torsion
has rank one. -/
theorem Module.finrank_eq_one_of_forall_pair_dependent {R M : Type*} [Ring R] [Nontrivial R]
    [AddCommGroup M] [Module R M] (c : M) (hc : ∀ r : R, r • c = 0 → r = 0)
    (h : ∀ x y : M, ∃ a b : R, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0) :
    Module.finrank R M = 1 := by
  refine Module.finrank_eq_of_rank_eq (n := 1) (le_antisymm ?_ ?_)
  · rw [Module.rank_def]
    refine ciSup_le' fun s => ?_
    rw [Nat.cast_one, Cardinal.le_one_iff_subsingleton]
    refine ⟨fun x y => Subtype.ext ?_⟩
    by_contra hxy
    have hp := s.2.mono (Set.pair_subset x.2 y.2)
    rw [LinearIndepOn.pair_iff id hxy] at hp
    obtain ⟨a, b, hab, h0⟩ := h x y
    have := hp a b h0
    tauto
  · have hli : LinearIndependent R (fun _ : Unit => c) :=
      Fintype.linearIndependent_iff.2 fun g hg i => hc (g i) (by simpa using hg)
    simpa using hli.cardinal_lift_le_rank

namespace AlgebraicTopology

section General

variable {X : Type u} [TopologicalSpace X]

/-- Every element of `ℚ/ℤ` is killed by a non-zero integer. -/
theorem exists_zsmul_addCircle_rat_eq_zero (x : AddCircle (1 : ℚ)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨r.den, Int.natCast_ne_zero.2 r.den_ne_zero, ?_⟩
  change ((((r.den : ℤ) • r : ℚ)) : AddCircle (1 : ℚ)) = 0
  refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨r.num, ?_⟩
  simp [Rat.den_mul_eq_num]

/-- **The kernel of the change of coefficients from `ℤ` to `ℚ` is torsion** in degree two, when
every class of `H¹(X; ℚ/ℤ)` is torsion: an integral `2`-cochain which is the coboundary of a
rational cochain has a non-zero multiple which is the coboundary of an integral cochain. -/
theorem exists_zsmul_mem_singularCoboundaries_of_rat
    (hX : ∀ a : singularCohomologyB ℤ X (AddCircle (1 : ℚ)) 1, ∃ N : ℤ, N ≠ 0 ∧ N • a = 0)
    (α : singularCochain X ℤ 2) (γ : singularCochain X ℚ 1)
    (hγ : ∀ σ, singularCoboundary ℤ X ℚ 1 γ σ = (α σ : ℚ)) :
    ∃ N : ℤ, N ≠ 0 ∧ N • α ∈ singularCoboundariesB ℤ X ℤ 2 := by
  obtain ⟨b, hb⟩ := exists_singularCocycles_eq_coe α γ hγ
  obtain ⟨N, hN, hNb⟩ := hX (Submodule.Quotient.mk b)
  obtain ⟨θ', hθ'⟩ := mem_singularCoboundaries_succ_iff.1
    (singularCohomologyB.mk_eq_zero_iff.1 ((singularCohomologyB.mk_smul N b).trans hNb))
  choose θ hθ using fun s => QuotientAddGroup.mk_surjective (θ' s)
  have hint : ∀ σ, ∃ m : ℤ, (m : ℚ) = N * γ σ - singularCoboundary ℤ X ℚ 0 θ σ := by
    intro σ
    have h1 : ((N * γ σ - singularCoboundary ℤ X ℚ 0 θ σ : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      have h2 := congrFun (singularCoboundary_comp_addMonoidHom ℤ
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) 0 θ) σ
      have h3 : (fun s => (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) (θ s)) = θ' :=
        funext hθ
      have h4 : ((N * γ σ : ℚ) : AddCircle (1 : ℚ)) = N • ((γ σ : ℚ) : AddCircle (1 : ℚ)) := by
        rw [← zsmul_eq_mul]
        rfl
      rw [h3, hθ', Submodule.coe_smul, hb] at h2
      rw [AddCircle.coe_sub, h4, sub_eq_zero]
      exact h2
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h1
    exact ⟨m, by rw [← hm]; simp⟩
  choose η hη using hint
  refine ⟨N, hN, mem_singularCoboundaries_succ_iff.2 ⟨η, ?_⟩⟩
  funext τ
  apply Int.cast_injective (α := ℚ)
  have h5 := congrFun (singularCoboundary_comp_addMonoidHom ℤ (Int.castAddHom ℚ) 1 η) τ
  have h6 : (fun σ => (η σ : ℚ)) = N • γ - singularCoboundary ℤ X ℚ 0 θ := by
    funext σ
    rw [hη σ]
    simp
  simp only [Int.coe_castAddHom] at h5
  rw [← h5, h6, map_sub, map_zsmul, singularCoboundary_sq_apply, sub_zero]
  simp [hγ]

/-- Two rational numbers are proportional to two integers. -/
theorem exists_intCast_eq_mul (p q : ℚ) :
    ∃ (a b : ℤ) (d : ℚ), d ≠ 0 ∧ (a : ℚ) = d * p ∧ (b : ℚ) = d * q := by
  refine ⟨p.num * q.den, q.num * p.den, p.den * q.den,
    mul_ne_zero (Nat.cast_ne_zero.2 p.den_ne_zero) (Nat.cast_ne_zero.2 q.den_ne_zero), ?_, ?_⟩
  · push_cast
    rw [mul_right_comm, Rat.den_mul_eq_num]
  · push_cast
    rw [mul_assoc, Rat.den_mul_eq_num, mul_comm]

/-- **Two integral classes of degree two are dependent** when two rational classes are and
every class of `H¹(X; ℚ/ℤ)` is torsion: some non-trivial integral combination of two integral
`2`-cocycles is a coboundary. -/
theorem exists_zsmul_add_zsmul_mem_singularCoboundaries
    (hX : ∀ a : singularCohomologyB ℤ X (AddCircle (1 : ℚ)) 1, ∃ N : ℤ, N ≠ 0 ∧ N • a = 0)
    (hV : ∀ u v : singularCohomologyB ℚ X ℚ 2, ∃ p q : ℚ, (p ≠ 0 ∨ q ≠ 0) ∧ p • u + q • v = 0)
    (φ ψ : singularCocyclesB ℤ X ℤ 2) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      a • (φ : singularCochain X ℤ 2) + b • (ψ : singularCochain X ℤ 2) ∈
        singularCoboundariesB ℤ X ℤ 2 := by
  obtain ⟨p, q, hpq, h0⟩ := hV (Submodule.Quotient.mk ⟨_, intCast_mem_singularCocycles ℚ φ.2⟩)
    (Submodule.Quotient.mk ⟨_, intCast_mem_singularCocycles ℚ ψ.2⟩)
  obtain ⟨a, b, d, hd, ha, hb⟩ := exists_intCast_eq_mul p q
  have key : ∀ u v : singularCohomologyB ℚ X ℚ 2, p • u + q • v = 0 →
      (a : ℚ) • u + (b : ℚ) • v = 0 := fun u v h => by
    rw [ha, hb, mul_smul, mul_smul, ← smul_add, h, smul_zero]
  have h1 := key _ _ h0
  rw [← singularCohomologyB.mk_smul, ← singularCohomologyB.mk_smul, ← singularCohomologyB.mk_add,
    singularCohomologyB.mk_eq_zero_iff, mem_singularCoboundaries_succ_iff] at h1
  obtain ⟨γ, hγ⟩ := h1
  obtain ⟨N, hN, hNα⟩ := exists_zsmul_mem_singularCoboundaries_of_rat hX
    (a • (φ : singularCochain X ℤ 2) + b • (ψ : singularCochain X ℤ 2)) γ (fun σ => by
      rw [show singularCoboundary ℤ X ℚ 1 γ σ = singularCoboundary ℚ X ℚ 1 γ σ from rfl, hγ]
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      push_cast
      rfl)
  refine ⟨N * a, N * b, ?_, ?_⟩
  · rcases hpq with hp | hq
    · refine Or.inl (mul_ne_zero hN fun h => ?_)
      rw [h, Int.cast_zero] at ha
      exact mul_ne_zero hd hp ha.symm
    · refine Or.inr (mul_ne_zero hN fun h => ?_)
      rw [h, Int.cast_zero] at hb
      exact mul_ne_zero hd hq hb.symm
  · have h3 : (N * a) • (φ : singularCochain X ℤ 2) + (N * b) • (ψ : singularCochain X ℤ 2) =
        N • (a • (φ : singularCochain X ℤ 2) + b • (ψ : singularCochain X ℤ 2)) := by
      rw [smul_add, smul_smul, smul_smul]
    rw [h3]
    exact hNα

end General

section Torus

open Topology TorusSquare

/-- On the torus every class of `H¹(T; ℚ/ℤ)` is killed by a non-zero integer: the group is
`(ℚ/ℤ)²`. -/
theorem exists_zsmul_singularCohomology_one_torus_eq_zero
    (a : singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) (AddCircle (1 : ℚ)) 1) :
    ∃ N : ℤ, N ≠ 0 ∧ N • a = 0 := by
  have h : UnitAddCircle × UnitAddCircle ≃ₜ Circle × Circle :=
    (AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero)
  let e := (singularCohomologyB.equivOfHomotopyEquiv ℤ (AddCircle (1 : ℚ)) 1
    h.toHomotopyEquiv).symm.trans (singularCohomologyOneTorusEquiv ℤ (AddCircle (1 : ℚ)))
  obtain ⟨m, hm, hm'⟩ := exists_zsmul_addCircle_rat_eq_zero (e a).1
  obtain ⟨n, hn, hn'⟩ := exists_zsmul_addCircle_rat_eq_zero (e a).2
  refine ⟨m * n, mul_ne_zero hm hn, e.injective ?_⟩
  rw [map_smul, map_zero]
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, mul_comm, mul_smul, hm', smul_zero]
    rfl
  · rw [Prod.smul_snd, mul_smul, hn', smul_zero]
    rfl

/-- The second rational cohomology of the torus `(ℝ/ℤ) × (ℝ/ℤ)` has dimension one: it is the
dual of the second rational homology, whose dimension the Euler–Poincaré formula for the cell
structure with one vertex, two edges and one square gives from those of `H₀` and `H₁`. -/
theorem finrank_singularCohomology_rat_two_torus :
    Module.Finite ℚ (singularCohomologyB ℚ (UnitAddCircle × UnitAddCircle) ℚ 2) ∧
      Module.finrank ℚ (singularCohomologyB ℚ (UnitAddCircle × UnitAddCircle) ℚ 2) = 1 := by
  let _ : CWComplex (Set.univ : Set Tor) := cwT
  have : RelCWComplex.Finite (Set.univ : Set Tor) :=
    Topology.CWComplex.finite_mkFinite (Set.univ : Set Tor) TCell (TMap 0) _ _ _ _ _ _ _ _
  have e : ∀ k, (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of Tor)) ≃ₗ[ℚ] (singularChainComplexB ℚ (Set.univ : Set Tor)).homology k := fun k =>
    (singularHomologyRatULiftEquiv Tor k).trans (singularHomologyLinearEquivOfHomeomorph
      (ModuleCat.of ℚ (ULift.{0} ℚ)) k (Homeomorph.Set.univ Tor).symm)
  have hfin : ∀ k, Module.Finite ℚ ((singularChainComplexB ℚ (Set.univ : Set Tor)).homology k) :=
    fun k => CWComplex.finite_homology ℚ (Set.univ : Set Tor) k
  have hcoh : ∀ k, Module.finrank ℚ (singularCohomologyB ℚ Tor ℚ k) =
      Module.finrank ℚ ((singularChainComplexB ℚ (Set.univ : Set Tor)).homology k) := fun k => by
    rw [(singularCohomologyRatEquivDual Tor k).finrank_eq, Subspace.dual_finrank_eq,
      (e k).finrank_eq]
  have h0 : Module.finrank ℚ ((singularChainComplexB ℚ (Set.univ : Set Tor)).homology 0) = 1 := by
    rw [← hcoh 0, (singularCohomologyZeroEquivOfPathConnected ℚ Tor ℚ).finrank_eq,
      Module.finrank_self]
  have h1 : Module.finrank ℚ ((singularChainComplexB ℚ (Set.univ : Set Tor)).homology 1) = 2 := by
    have h : Tor ≃ₜ Circle × Circle :=
      (AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero)
    rw [← hcoh 1, ← (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 h.toHomotopyEquiv).finrank_eq,
      (singularCohomologyOneTorusEquiv ℚ ℚ).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hempty : ∀ j, 3 ≤ j → IsEmpty (RelCWComplex.cell (Set.univ : Set Tor) j) := fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm]
    exact inferInstanceAs (IsEmpty Empty)
  have hEP := CWComplex.finsum_finrank_homology ℚ (Set.univ : Set Tor)
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3),
    finsum_eq_sum_of_support_subset (s := Finset.range 3)] at hEP
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1] at hEP
    have hc0 : Nat.card (RelCWComplex.cell (Set.univ : Set Tor) 0) = 1 :=
      (Nat.card_congr (Equiv.refl Unit)).trans Nat.card_unique
    have hc1 : Nat.card (RelCWComplex.cell (Set.univ : Set Tor) 1) = 2 :=
      (Nat.card_congr (Equiv.refl Bool)).trans (by simp)
    have hc2 : Nat.card (RelCWComplex.cell (Set.univ : Set Tor) 2) = 1 :=
      (Nat.card_congr (Equiv.refl Unit)).trans Nat.card_unique
    rw [hc0, hc1, hc2] at hEP
    have h2 : Module.finrank ℚ ((singularChainComplexB ℚ (Set.univ : Set Tor)).homology 2) = 1 := by
      push_cast at hEP
      omega
    have hfin2 : Module.Finite ℚ (Module.Dual ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of Tor))) := by
      have := Module.Finite.equiv (e 2).symm
      infer_instance
    exact ⟨Module.Finite.equiv (singularCohomologyRatEquivDual Tor 2).symm, (hcoh 2).trans h2⟩
  · intro n hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnN
    have := hempty n (not_lt.1 hnN)
    refine hn ?_
    beta_reduce
    rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]
  · intro k hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hkN
    have := CWComplex.subsingleton_homology_of_isEmpty_cell ℚ (Set.univ : Set Tor) k fun j hj =>
      hempty j (le_trans (not_lt.1 hkN) hj)
    refine hk ?_
    beta_reduce
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- **The second integral cohomology of the torus has rank one.** -/
theorem finrank_singularCohomology_two_torus :
    Module.finrank ℤ (singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ 2) = 1 := by
  obtain ⟨hfin, hrank⟩ := finrank_singularCohomology_rat_two_torus
  have hV : ∀ u v : singularCohomologyB ℚ (UnitAddCircle × UnitAddCircle) ℚ 2,
      ∃ p q : ℚ, (p ≠ 0 ∨ q ≠ 0) ∧ p • u + q • v = 0 := by
    obtain ⟨w, hw⟩ := finrank_le_one_iff.1 hrank.le
    intro u v
    obtain ⟨c, rfl⟩ := hw u
    obtain ⟨d, rfl⟩ := hw v
    by_cases hc : c = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hc, zero_smul, smul_zero, zero_smul, add_zero]⟩
    · exact ⟨d, -c, Or.inr (neg_ne_zero.2 hc), by
        rw [smul_smul, smul_smul, ← add_smul, neg_mul, mul_comm, add_neg_cancel, zero_smul]⟩
  refine Module.finrank_eq_one_of_forall_pair_dependent
    (Submodule.Quotient.mk ⟨_, cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
      TorusCup.windCochainOne_mem TorusCup.windCochainTwo_mem⟩) (fun r hr => ?_) fun x y => ?_
  · by_contra hr0
    rw [← singularCohomologyB.mk_smul, singularCohomologyB.mk_eq_zero_iff] at hr
    exact TorusCup.smul_cup_notMem_singularCoboundaries r hr0 hr
  · obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
    obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
    obtain ⟨a, b, hab, h⟩ := exists_zsmul_add_zsmul_mem_singularCoboundaries
      exists_zsmul_singularCohomology_one_torus_eq_zero hV φ ψ
    refine ⟨a, b, hab, ?_⟩
    rw [← singularCohomologyB.mk_smul, ← singularCohomologyB.mk_smul,
      ← singularCohomologyB.mk_add, singularCohomologyB.mk_eq_zero_iff]
    exact h

end Torus

end AlgebraicTopology
