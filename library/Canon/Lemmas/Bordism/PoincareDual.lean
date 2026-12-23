import Canon.Bordism.PoincareDual
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.Bordism.FundamentalClass

/-!
# The Poincaré dual of a cohomology class of a closed oriented manifold

## Main results

* `BordismB.ClosedOrientedManifold.isPoincareDual_mk_iff`: the Poincaré dual of the class of a
  cocycle `α` is the class of the cap product `α ∩ μ`, for every fundamental cycle `μ`.
* `BordismB.ClosedOrientedManifold.exists_isPoincareDual`,
  `BordismB.ClosedOrientedManifold.IsPoincareDual.eq`: every cohomology class has exactly one
  Poincaré dual.
* `BordismB.ClosedOrientedManifold.IsPoincareDual.add`,
  `BordismB.ClosedOrientedManifold.IsPoincareDual.zsmul`: the Poincaré dual is additive.
* `BordismB.ClosedOrientedManifold.isPoincareDual_reverse_iff`: reversing the orientation
  changes the sign of the Poincaré dual.
* `BordismB.ClosedOrientedManifold.IsPoincareDual.kronecker_eq`,
  `BordismB.ClosedOrientedManifold.IsPoincareDual.kronecker_eq_linearCombination`: the Kronecker
  pairing of a class with the Poincaré dual of `γ` is the value on the fundamental class of its
  cup product with `γ`.
* `BordismB.ClosedOrientedManifold.isPoincareDual_fundamentalClass`: the Poincaré dual of the
  unit class is the fundamental class.
-/

open CategoryTheory AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

variable {q p : ℕ} {M : ClosedOrientedManifold (q + p)}
  {γ γ' : singularCohomologyB ℤ M.carrier ℤ p}
  {y y' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of M.carrier)}

/-- The cap product of a cocycle with a fundamental cycle of a closed oriented manifold is a
cycle. -/
theorem singularChainBoundary_capChain_cocycle (α : singularCocyclesB ℤ M.carrier ℤ p)
    {μ : singularChain M.carrier (q + p)} (hμ : Manifold.IsFundamentalCycle M.orientation μ) :
    singularChainBoundary M.carrier q
      (capChain q p (q + p) (α : singularCochain M.carrier ℤ p) μ) = 0 :=
  singularChainBoundary_capChain_eq_zero q p (q + p) rfl _ (mem_singularCocycles.1 α.2) μ
    (Manifold.IsFundamentalCycle.boundary_eq_zero hμ)

/-- The Poincaré dual of a cohomology class is the class of the cap product of a cocycle
representing the class with a fundamental cycle. -/
theorem isPoincareDual_iff_exists_capChain :
    M.IsPoincareDual γ y ↔
      ∃ (μ : singularChain M.carrier (q + p)) (α : singularCocyclesB ℤ M.carrier ℤ p),
        Manifold.IsFundamentalCycle M.orientation μ ∧ Submodule.Quotient.mk α = γ ∧
          y = cycleClass ℤ (singularChainComplexB ℤ M.carrier) q
            ((singularChainLinearEquivFinsupp ℤ M.carrier q).symm
              (capChain q p (q + p) (α : singularCochain M.carrier ℤ p) μ)) := by
  constructor
  · rintro ⟨μ, α, c, hμ, hα, hev, hc⟩
    exact ⟨μ, α, hμ, hα, hc.symm.trans (homologyπ_eq_cycleClass_capChain _ μ c hev)⟩
  · rintro ⟨μ, α, hμ, hα, rfl⟩
    obtain ⟨c, hev, hc⟩ := exists_cycles_singularChainEval_eq_cochainCup (p := q)
      (α : singularCochain M.carrier ℤ p) (mem_singularCocycles.1 α.2) μ
      (Manifold.IsFundamentalCycle.boundary_eq_zero hμ)
    exact ⟨μ, α, c, hμ, hα, hev, hc⟩

/-- **The class of the cap product with a fundamental cycle depends only on the cohomology
class**: the cap products of two cocycles with the same class with two fundamental cycles are
homologous. -/
theorem cycleClass_capChain_eq_of_isFundamentalCycle (α α' : singularCocyclesB ℤ M.carrier ℤ p)
    (h : @Eq (singularCohomologyB ℤ M.carrier ℤ p) (Submodule.Quotient.mk α)
      (Submodule.Quotient.mk α'))
    {μ μ' : singularChain M.carrier (q + p)} (hμ : Manifold.IsFundamentalCycle M.orientation μ)
    (hμ' : Manifold.IsFundamentalCycle M.orientation μ') :
    cycleClass ℤ (singularChainComplexB ℤ M.carrier) q
        ((singularChainLinearEquivFinsupp ℤ M.carrier q).symm
          (capChain q p (q + p) (α : singularCochain M.carrier ℤ p) μ)) =
      cycleClass ℤ (singularChainComplexB ℤ M.carrier) q
        ((singularChainLinearEquivFinsupp ℤ M.carrier q).symm
          (capChain q p (q + p) (α' : singularCochain M.carrier ℤ p) μ')) :=
  cycleClass_capChain_eq (mem_singularCocycles.1 α.2) (mem_singularCocycles.1 α'.2)
    (singularCohomologyB.mk_eq_mk_iff.1 h) (Manifold.IsFundamentalCycle.boundary_eq_zero hμ)
    (Manifold.IsFundamentalCycle.boundary_eq_zero hμ')
    (Manifold.IsFundamentalCycle.exists_boundary_eq_sub hμ' hμ)

/-- **The Poincaré dual of the class of a cocycle `α` is the class of the cap product `α ∩ μ`**,
for every fundamental cycle `μ`. -/
theorem isPoincareDual_mk_iff (α : singularCocyclesB ℤ M.carrier ℤ p)
    {μ : singularChain M.carrier (q + p)} (hμ : Manifold.IsFundamentalCycle M.orientation μ) :
    M.IsPoincareDual (Submodule.Quotient.mk α) y ↔
      y = cycleClass ℤ (singularChainComplexB ℤ M.carrier) q
        ((singularChainLinearEquivFinsupp ℤ M.carrier q).symm
          (capChain q p (q + p) (α : singularCochain M.carrier ℤ p) μ)) := by
  refine isPoincareDual_iff_exists_capChain.trans ⟨?_, ?_⟩
  · rintro ⟨μ', α', hμ', hα', rfl⟩
    exact cycleClass_capChain_eq_of_isFundamentalCycle α' α hα' hμ' hμ
  · rintro rfl
    exact ⟨μ, α, hμ, rfl, rfl⟩

variable (M) in
/-- Every cohomology class of a closed oriented manifold has a Poincaré dual. -/
theorem exists_isPoincareDual (γ : singularCohomologyB ℤ M.carrier ℤ p) :
    ∃ y, M.IsPoincareDual γ y := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨z⟩ := FundamentalCycle.nonempty M
  exact ⟨_, (isPoincareDual_mk_iff α z.isFundamentalCycle).2 rfl⟩

/-- The Poincaré dual of a cohomology class is unique. -/
theorem IsPoincareDual.eq (h : M.IsPoincareDual γ y) (h' : M.IsPoincareDual γ y') : y = y' := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨z⟩ := FundamentalCycle.nonempty M
  exact ((isPoincareDual_mk_iff α z.isFundamentalCycle).1 h).trans
    ((isPoincareDual_mk_iff α z.isFundamentalCycle).1 h').symm

variable (M) in
/-- **Every cohomology class of a closed oriented manifold has exactly one Poincaré dual.** -/
theorem existsUnique_isPoincareDual (γ : singularCohomologyB ℤ M.carrier ℤ p) :
    ∃! y, M.IsPoincareDual γ y := by
  obtain ⟨y, hy⟩ := exists_isPoincareDual M γ
  exact ⟨y, hy, fun _ h => h.eq hy⟩

/-- The Poincaré dual of a sum is the sum of the Poincaré duals. -/
theorem IsPoincareDual.add (h : M.IsPoincareDual γ y) (h' : M.IsPoincareDual γ' y') :
    M.IsPoincareDual (γ + γ') (y + y') := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨α', rfl⟩ := Submodule.Quotient.mk_surjective _ γ'
  obtain ⟨z⟩ := FundamentalCycle.nonempty M
  have hz := z.isFundamentalCycle
  rw [isPoincareDual_mk_iff α hz] at h
  rw [isPoincareDual_mk_iff α' hz] at h'
  refine (isPoincareDual_mk_iff (α + α') hz).2 ?_
  rw [h, h']
  refine (cycleClass_add ℤ q _ _
    (isCycle_singularChainLinearEquivFinsupp_symm _ (singularChainBoundary_capChain_cocycle α hz))
    (isCycle_singularChainLinearEquivFinsupp_symm _
      (singularChainBoundary_capChain_cocycle α' hz))).symm.trans ?_
  rw [← map_add, ← capChain_add_left]
  rfl

/-- The Poincaré dual of the negative of a class is the negative of the Poincaré dual. -/
theorem IsPoincareDual.neg (h : M.IsPoincareDual γ y) : M.IsPoincareDual (-γ) (-y) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨z⟩ := FundamentalCycle.nonempty M
  have hz := z.isFundamentalCycle
  rw [isPoincareDual_mk_iff α hz] at h
  refine (isPoincareDual_mk_iff (-α) hz).2 ?_
  rw [h]
  refine (cycleClass_neg ℤ q _
    (isCycle_singularChainLinearEquivFinsupp_symm _
      (singularChainBoundary_capChain_cocycle α hz))).symm.trans ?_
  rw [← map_neg, ← capChain_neg_left]
  rfl

variable (M) in
/-- The Poincaré dual of the zero class is zero. -/
theorem isPoincareDual_zero :
    M.IsPoincareDual (0 : singularCohomologyB ℤ M.carrier ℤ p) 0 := by
  obtain ⟨y₀, h₀⟩ := exists_isPoincareDual M (0 : singularCohomologyB ℤ M.carrier ℤ p)
  have h1 := h₀.add h₀.neg
  rwa [add_neg_cancel, add_neg_cancel] at h1

/-- The Poincaré dual of an integer multiple is the multiple of the Poincaré dual. -/
theorem IsPoincareDual.zsmul (r : ℤ) (h : M.IsPoincareDual γ y) :
    M.IsPoincareDual (r • γ) (r • y) := by
  induction r with
  | zero =>
    rw [zero_zsmul, zero_zsmul]
    exact isPoincareDual_zero M
  | succ n ih =>
    rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul]
    exact ih.add h
  | pred n ih =>
    rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul]
    exact ih.add h.neg

/-- **Reversing the orientation changes the sign of the Poincaré dual.** -/
theorem isPoincareDual_reverse_iff :
    M.reverse.IsPoincareDual γ y ↔ M.IsPoincareDual γ (-y) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨z⟩ := FundamentalCycle.nonempty M
  have hz := z.isFundamentalCycle
  have hneg : Manifold.IsFundamentalCycle M.reverse.orientation (-z.chain) :=
    Manifold.IsFundamentalCycle.neg hz
  have h1 : cycleClass ℤ (singularChainComplexB ℤ M.carrier) q
        ((singularChainLinearEquivFinsupp ℤ M.carrier q).symm
          (capChain q p (q + p) (α : singularCochain M.carrier ℤ p) (-z.chain))) =
      -cycleClass ℤ (singularChainComplexB ℤ M.carrier) q
        ((singularChainLinearEquivFinsupp ℤ M.carrier q).symm
          (capChain q p (q + p) (α : singularCochain M.carrier ℤ p) z.chain)) := by
    rw [map_neg, map_neg]
    exact cycleClass_neg ℤ q _ (isCycle_singularChainLinearEquivFinsupp_symm _
      (singularChainBoundary_capChain_cocycle α hz))
  refine Iff.trans ?_ (isPoincareDual_mk_iff α hz).symm
  refine (isPoincareDual_mk_iff (M := M.reverse) α hneg).trans ?_
  change y = cycleClass ℤ (singularChainComplexB ℤ M.carrier) q
    ((singularChainLinearEquivFinsupp ℤ M.carrier q).symm
      (capChain q p (q + p) (α : singularCochain M.carrier ℤ p) (-z.chain))) ↔ _
  rw [h1]
  exact neg_eq_iff_eq_neg.symm

/-- **The Poincaré dual is the cap product with the fundamental class, adjoint to the cup
product**: the Kronecker pairing of the class of a cocycle `ψ`, with values in any abelian
group, with the Poincaré dual of the class of `α` is the value on the fundamental class of the
class of the cup product `ψ ⌣ α`, formed with the action of the integers. -/
theorem IsPoincareDual.kronecker_eq {A : Type} [AddCommGroup A]
    {α : singularCocyclesB ℤ M.carrier ℤ p} (h : M.IsPoincareDual (Submodule.Quotient.mk α) y)
    (ψ : singularCocyclesB ℤ M.carrier A q) :
    singularCohomologyB.kronecker ℤ M.carrier A q (Submodule.Quotient.mk ψ) y =
      singularCohomologyB.kronecker ℤ M.carrier A (q + p)
        (Submodule.Quotient.mk ⟨cochainCup (LinearMap.lsmul ℤ A).flip q p
          (ψ : singularCochain M.carrier A q) (α : singularCochain M.carrier ℤ p),
          cochainCup_mem_singularCocycles _ ψ.2 α.2⟩) M.fundamentalClass := by
  obtain ⟨z⟩ := FundamentalCycle.nonempty M
  have hz := z.isFundamentalCycle
  rw [isPoincareDual_mk_iff α hz] at h
  rw [h, kronecker_mk_cycleClass_symm ψ _ (singularChainBoundary_capChain_cocycle α hz),
    M.kronecker_mk_fundamentalClass _ hz, linearCombination_capChain]
  rfl

/-- **The Kronecker pairing with the Poincaré dual**: the pairing of the class of an integral
cocycle `ψ` with the Poincaré dual of the class of `α` is the value of the cup product `ψ ⌣ α`
on every fundamental cycle. -/
theorem IsPoincareDual.kronecker_eq_linearCombination {α : singularCocyclesB ℤ M.carrier ℤ p}
    (h : M.IsPoincareDual (Submodule.Quotient.mk α) y) (ψ : singularCocyclesB ℤ M.carrier ℤ q)
    {μ : singularChain M.carrier (q + p)} (hμ : Manifold.IsFundamentalCycle M.orientation μ) :
    singularCohomologyB.kronecker ℤ M.carrier ℤ q (Submodule.Quotient.mk ψ) y =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) q p
        (ψ : singularCochain M.carrier ℤ q) (α : singularCochain M.carrier ℤ p)) μ := by
  rw [isPoincareDual_mk_iff α hμ] at h
  rw [h, kronecker_mk_cycleClass_symm ψ _ (singularChainBoundary_capChain_cocycle α hμ),
    linearCombination_capChain_eq_cochainCupAux, cochainCup_eq_cochainCupAux]

/-- **The Poincaré dual of the unit class is the fundamental class**: the Poincaré dual of the
class of the constant `0`-cocycle `1` is the fundamental class of the manifold. -/
theorem isPoincareDual_fundamentalClass (M : ClosedOrientedManifold (q + 0))
    (α : singularCocyclesB ℤ M.carrier ℤ 0)
    (hα : (α : singularCochain M.carrier ℤ 0) = fun _ => 1) :
    M.IsPoincareDual (Submodule.Quotient.mk α) M.fundamentalClass := by
  obtain ⟨z⟩ := FundamentalCycle.nonempty M
  refine (isPoincareDual_mk_iff α z.isFundamentalCycle).2 ?_
  rw [hα, capChain_const_one]
  exact M.fundamentalClass_eq_cycleClass z.isFundamentalCycle

end BordismB.ClosedOrientedManifold
