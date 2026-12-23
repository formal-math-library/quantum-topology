/-
The order of the factors in the Poincaré duality behind the canonical homology orientation.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Manifold.RealCapClass
import Canon.Manifold.CanonicalHomologyOrientation

/-!
# The two orders of Poincaré duality in dimension three

In `Manifold.IsCanonicalHomologyOrientation` a class `y` of `H₂` is dual to a class `x` of `H₁`
when `y` is the cap product of a cocycle `β` with the fundamental class and `β` is one on `x`.  One
may as well write `x` as the cap product of a cocycle `γ` of degree two and take the value of `γ`
on `y`.  The two numbers are the intersection number of `x` and `y` in its two orders.  They differ
by the sign `(-1) ^ (p q)` in degrees `p` and `q`, so in dimension three they agree.

## Main results

* `Checks.DualityOrder.kronecker_comm`: the sign of the two orders.
* `Checks.DualityOrder.isSelfDualBasis_iff`: in dimension three the duality of the two halves of a
  graded basis may be read in either order.
-/

open Module AlgebraicTopology Manifold Manifold.IsCanonicalHomologyOrientation

noncomputable section

namespace Checks.DualityOrder

universe u

section Chains

variable {X : Type u} [TopologicalSpace X] {p q : ℕ}

/-- A coboundary vanishes on cycles. -/
theorem linearCombination_eq_zero {n : ℕ} {φ : singularCochain X ℝ n}
    (hφ : φ ∈ singularCoboundariesB ℝ X ℝ n) {μ : singularChain X n}
    (hμ : singularChainBoundary X n μ = 0) : Finsupp.linearCombination ℤ φ μ = 0 := by
  cases n with
  | zero =>
    rw [mem_singularCoboundaries_zero_iff.1 hφ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  | succ n =>
    obtain ⟨ψ, rfl⟩ := mem_singularCoboundaries_succ.1 hφ
    rw [linearCombination_singularCoboundary_eq (R := ℝ), hμ, map_zero]

/-- Cup products in the two orders have the same value on a cycle, up to sign. -/
theorem linearCombination_cup_comm {μ : singularChain X (p + q)} {μ' : singularChain X (q + p)}
    (h : HEq μ' μ) (hμ : singularChainBoundary X (p + q) μ = 0) (β : singularCocyclesB ℝ X ℝ q)
    (γ : singularCocyclesB ℝ X ℝ p) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) q p (β : singularCochain X ℝ q)
        (γ : singularCochain X ℝ p)) μ' =
      (-1) ^ (p * q) * Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) p q
        (γ : singularCochain X ℝ p) (β : singularCochain X ℝ q)) μ := by
  have key : ∀ (m : ℕ) (_ : q + p = m) (ν : singularChain X m), HEq μ' ν →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) q p
        (β : singularCochain X ℝ q) (γ : singularCochain X ℝ p)) μ' =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) q p m
        (β : singularCochain X ℝ q) (γ : singularCochain X ℝ p)) ν := by
    rintro m rfl ν hν
    rw [eq_of_heq hν]
    rfl
  rw [key _ (add_comm q p) μ h]
  have h1 := linearCombination_eq_zero
    (cochainCupAux_sub_mem_singularCoboundaries (LinearMap.mul ℝ ℝ) γ.2 β.2) hμ
  have h2 : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ :=
    LinearMap.ext₂ fun a b => mul_comm b a
  rw [linearCombination_sub_fun, sub_eq_zero, linearCombination_smul_cochain, h2] at h1
  rw [cochainCup_eq_cochainCupAux, h1, zsmul_eq_mul, ← mul_assoc]
  have h3 : (-1 : ℝ) ^ (p * q) * (-1 : ℝ) ^ (p * q) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  push_cast
  rw [h3, one_mul]

/-- **The two orders of duality.**  Let `y` be the cap product of the cocycle `β` with a cycle and
`x` that of the cocycle `γ`, in complementary degrees `p` and `q`.  The value of `β` on `x` is that
of `γ` on `y`, up to the sign `(-1) ^ (p q)`. -/
theorem kronecker_comm {μ : singularChain X (p + q)} {μ' : singularChain X (q + p)}
    (h : HEq μ' μ) (hμ : singularChainBoundary X (p + q) μ = 0) {β : singularCocyclesB ℝ X ℝ q}
    {γ : singularCocyclesB ℝ X ℝ p} {y : (singularChainComplexB ℝ X).homology p}
    {x : (singularChainComplexB ℝ X).homology q} (hy : IsCapClass μ β y)
    (hx : IsCapClass μ' γ x) :
    singularCohomologyB.kronecker ℝ X ℝ q (Submodule.Quotient.mk β) x =
      (-1) ^ (p * q) * singularCohomologyB.kronecker ℝ X ℝ p (Submodule.Quotient.mk γ) y := by
  rw [kronecker_of_eval_eq_cup hx β, kronecker_of_eval_eq_cup hy γ]
  exact linearCombination_cup_comm h hμ β γ

/-- A cocycle has a cap product with a cycle. -/
theorem exists_isCapClass {μ : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ = 0) (γ : singularCocyclesB ℝ X ℝ q) :
    ∃ y, IsCapClass μ γ y := by
  let c : (singularChainComplexB ℝ X).X p := (singularChainLinearEquivFinsupp ℝ X p).symm
    (μ.sum fun σ m => Finsupp.single
      ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p (p + q)).op σ)
      (m • (γ : singularCochain X ℝ q)
        ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q (p + q)).op σ)))
  have hc : ∀ φ : singularCochain X ℝ p, singularChainEval ℝ p φ c =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) p q φ
        (γ : singularCochain X ℝ q)) μ := fun φ => by
    have h1 : singularChainEval ℝ p φ c = Finsupp.llift ℝ ℝ ℝ _ φ
        (singularChainLinearEquivFinsupp ℝ X p c) := by simp [singularChainEval]
    rw [h1, LinearEquiv.apply_symm_apply, Finsupp.llift_apply, Finsupp.lift_apply,
      Finsupp.linearCombination_apply]
    refine (Finsupp.sum_sum_index (h := fun τ (r : ℝ) => r • φ τ) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _).trans (Finsupp.sum_congr fun σ _ => ?_)
    refine (Finsupp.sum_single_index (h := fun τ (r : ℝ) => r • φ τ) (zero_smul ℝ _)).trans ?_
    rw [smul_assoc, cochainCup_eq_cochainCupAux, cochainCupAux_apply, LinearMap.mul_apply',
      smul_eq_mul, mul_comm]
  have hcyc : IsCycle ℝ (singularChainComplexB ℝ X) p c := by
    cases p with
    | zero => exact isCycle_zero ℝ c
    | succ p =>
      refine (isCycle_succ_iff ℝ p c).2 (eq_of_forall_singularChainEval_eq fun φ => ?_)
      rw [map_zero]
      exact (singularChainEval_d ℝ φ c).trans ((hc _).trans (linearCombination_eq_zero
        (cochainCup_mem_singularCoboundaries_left _ (mem_singularCoboundaries_succ.2 ⟨φ, rfl⟩) γ.2)
        hμ))
  refine ⟨_, ((singularChainComplexB ℝ X).sc p).moduleCatCyclesIso.inv.hom ⟨c, hcyc⟩, rfl,
    fun φ => ?_⟩
  rw [iCycles_moduleCatCyclesIso_inv]
  exact hc φ

end Chains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}

/-- A fundamental cycle in one of two equal degrees is one in the other. -/
theorem exists_heq {m n : ℕ} (hmn : m = n) {μ : singularChain M m} (hμ : IsFundamentalCycle o μ) :
    ∃ μ' : singularChain M n, HEq μ' μ ∧ IsFundamentalCycle o μ' := by
  subst hmn
  exact ⟨μ, HEq.rfl, hμ⟩

/-- Duality of two bases of the homology in complementary degrees, one of them even, is
symmetric. -/
theorem isDualFamily_swap [BoundarylessManifold I M] {p q k : ℕ} (hpq : Even (p * q))
    (x : Basis (Fin k) ℝ ((singularChainComplexB ℝ M).homology q))
    (y : Basis (Fin k) ℝ ((singularChainComplexB ℝ M).homology p))
    (h : IsDualFamily o (p := p) (q := q) x y) : IsDualFamily o (p := q) (q := p) y x := by
  obtain ⟨μ, β, hμ, hβ, hδ⟩ := h
  obtain ⟨μ', hμμ, hμ'⟩ := exists_heq (add_comm p q) hμ
  have hex : ∀ j, ∃ γ : singularCocyclesB ℝ M ℝ p,
      ∀ i, singularCohomologyB.kronecker ℝ M ℝ p (Submodule.Quotient.mk γ) (y i) =
        if i = j then 1 else 0 := fun j => by
    obtain ⟨a, ha⟩ := singularCohomologyB.kronecker_surjective_of_field ℝ M ℝ p (y.coord j)
    obtain ⟨γ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    exact ⟨γ, fun i => (LinearMap.congr_fun ha (y i)).trans
      ((DFunLike.congr_fun (y.repr_self i) j).trans Finsupp.single_apply)⟩
  choose γ hγ using hex
  refine ⟨μ', γ, hμ', fun j => ?_, fun i j => hγ j i⟩
  obtain ⟨z, hz⟩ := exists_isCapClass hμ'.boundary_eq_zero (γ j)
  have hβx : ∀ i v, x.repr v i = singularCohomologyB.kronecker ℝ M ℝ q
      (Submodule.Quotient.mk (β i)) v := fun i => LinearMap.congr_fun
    (x.ext (f₁ := x.coord i) fun l => ((DFunLike.congr_fun (x.repr_self l) i).trans
      Finsupp.single_apply).trans (hδ l i).symm)
  have hzx : z = x j := x.ext_elem fun i => by
    rw [hβx, hβx, kronecker_comm hμμ hμ.boundary_eq_zero (hβ i) hz, hpq.neg_one_pow, one_mul, hγ,
      hδ]
    exact if_congr eq_comm rfl rfl
  exact hzx ▸ hz

/-- **The order of the factors does not matter in dimension three.**  The halves of a graded basis
of the homology of a manifold without boundary are dual exactly when they are dual in the other
order: the classes of `H₀` and `H₁` are cap products with the fundamental class, of cocycles which
take the values of the identity matrix on the bases of `H₃` and `H₂`. -/
theorem isSelfDualBasis_iff [BoundarylessManifold I M] {k : ℕ → ℕ}
    (h : ∀ i, Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)) :
    IsSelfDualBasis o h ↔ ∃ (h₃ : k 3 = k 0) (h₂ : k 2 = k 1),
      IsDualFamily o (p := 0) (q := 3) (fun j => h 3 (Fin.cast h₃.symm j)) (h 0) ∧
        IsDualFamily o (p := 1) (q := 2) (fun j => h 2 (Fin.cast h₂.symm j)) (h 1) := by
  refine exists_congr fun h₃ => exists_congr fun h₂ => ?_
  have e₃ : ⇑((h 3).reindex (finCongr h₃)) = fun j => h 3 (Fin.cast h₃.symm j) :=
    funext fun j => (h 3).reindex_apply _ j
  have e₂ : ⇑((h 2).reindex (finCongr h₂)) = fun j => h 2 (Fin.cast h₂.symm j) :=
    funext fun j => (h 2).reindex_apply _ j
  rw [← e₃, ← e₂]
  exact ⟨fun ⟨a, b⟩ => ⟨isDualFamily_swap (by decide) _ _ a, isDualFamily_swap (by decide) _ _ b⟩,
    fun ⟨a, b⟩ => ⟨isDualFamily_swap (by decide) _ _ a, isDualFamily_swap (by decide) _ _ b⟩⟩

end Checks.DualityOrder
