/-
The integration line of a cocycle over a bordism is a hermitian line.
-/
import Canon.FiniteGauge.IntegrationLine
import Canon.Lemmas.Bordism.TopCycleBoundary
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The integration line of a cocycle is a line

For a bordism `W` of dimension `m + 1` with fundamental cycles of its two ends and a singular
cocycle `α` of degree `m + 2` with values in the circle group, the space
`FiniteGauge.cycleIntegrationLine W y₀ y₁ α hα` has dimension one, in every dimension: the
fundamental chains of `W` are joined by chains, and `α` takes the same value on two chains with
the same boundary, a bordism having no homology above its dimension.

## Main results

* `FiniteGauge.chainPhase_eq_one_of_boundary_eq_zero`, `FiniteGauge.chainPhase_eq_of_boundary_eq`:
  a cocycle of degree `m + 2` is trivial on the cycles of a bordism of dimension `m + 1`, and
  takes the same value on chains with the same boundary.
* `FiniteGauge.cycleIntegrationLine.inner_eq`, `FiniteGauge.cycleIntegrationLine.norm_eq`: the inner
  product and the norm, at every fundamental chain.
* `FiniteGauge.cycleIntegrationLine.exists_apply_eq`: an element with a given value at a given chain.
* `FiniteGauge.cycleIntegrationLine.evalEquiv`, `FiniteGauge.cycleIntegrationLine.finrank_eq_one`: the
  evaluation at a fundamental chain identifies the line with `ℂ`.
* `FiniteGauge.cycleIntegrationLine.ofCochain`: the element `y ↦ ⟨β, y⟩` of the line of a coboundary
  `δβ`.
-/

open AlgebraicTopology ComplexConjugate

noncomputable section

namespace FiniteGauge

open BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
  {α : singularCochain W.carrier (Additive Circle) (m + 2)}

/-- A cocycle takes the value `1` on a boundary. -/
theorem chainPhase_boundary_eq_one {X : Type} [TopologicalSpace X] {n : ℕ}
    {φ : singularCochain X (Additive Circle) n}
    (hφ : singularCoboundary ℤ X (Additive Circle) n φ = 0) (b : singularChain X (n + 1)) :
    chainPhase φ (singularChainBoundary X (n + 1) b) = 1 := by
  rw [← chainPhase_singularCoboundary, hφ, chainPhase_zero_left]

/-- **No holonomy.**  A cocycle of degree `m + 2` takes the value `1` on every cycle of a
bordism of dimension `m + 1`: such a cycle is a boundary. -/
theorem chainPhase_eq_one_of_boundary_eq_zero
    (hα : singularCoboundary ℤ W.carrier (Additive Circle) (m + 2) α = 0)
    {a : singularChain W.carrier (m + 2)} (ha : singularChainBoundary W.carrier (m + 2) a = 0) :
    chainPhase α a = 1 := by
  obtain ⟨b, rfl⟩ := W.exists_boundary_eq_of_boundary_eq_zero ha
  exact chainPhase_boundary_eq_one hα b

/-- A cocycle of degree `m + 2` takes the same value on two chains of a bordism of dimension
`m + 1` with the same boundary. -/
theorem chainPhase_eq_of_boundary_eq
    (hα : singularCoboundary ℤ W.carrier (Additive Circle) (m + 2) α = 0)
    {a a' : singularChain W.carrier (m + 2)}
    (h : singularChainBoundary W.carrier (m + 2) a = singularChainBoundary W.carrier (m + 2) a') :
    chainPhase α a = chainPhase α a' := by
  have h1 : chainPhase α (a - a') = 1 :=
    chainPhase_eq_one_of_boundary_eq_zero hα (by rw [map_sub, h, sub_self])
  rw [chainPhase_sub_right, div_eq_one] at h1
  exact h1

namespace cycleIntegrationLine

variable {y₀ : FundamentalCycle M} {y₁ : FundamentalCycle N}
  {hα : singularCoboundary ℤ W.carrier (Additive Circle) (m + 2) α = 0}

/-- **The law of the integration line**: the values of an element at two fundamental chains
joined by a chain `a` differ by the value of the cocycle on `a`. -/
theorem apply_eq (l : cycleIntegrationLine W y₀ y₁ α hα) {y y' : W.FundamentalChain y₀ y₁}
    (a : ChainBetween y.chain y'.chain) : l y' = (chainPhase α a.chain : ℂ) * l y :=
  l.2 y y' a

/-- The law of the integration line, for a chain `a` with `y' = y + ∂a`. -/
theorem apply_eq_of_chain_eq (l : cycleIntegrationLine W y₀ y₁ α hα) {y y' : W.FundamentalChain y₀ y₁}
    {a : singularChain W.carrier (m + 2)}
    (h : y'.chain = HAdd.hAdd (β := singularChain W.carrier (m + 1)) y.chain
      (singularChainBoundary W.carrier (m + 2) a)) :
    l y' = (chainPhase α a : ℂ) * l y :=
  apply_eq l ⟨a, by rw [h]; exact (add_sub_cancel_left _ _).symm⟩

/-- The element of the integration line with the function `l`. -/
def mk (l : W.FundamentalChain y₀ y₁ → ℂ)
    (h : ∀ (y y' : W.FundamentalChain y₀ y₁) (a : ChainBetween y.chain y'.chain),
      l y' = (chainPhase α a.chain : ℂ) * l y) : cycleIntegrationLine W y₀ y₁ α hα :=
  (⟨l, h⟩ : chainLine W y₀ y₁ α)

/-- The function of the element `cycleIntegrationLine.mk l h` is `l`. -/
@[simp]
theorem mk_apply (l : W.FundamentalChain y₀ y₁ → ℂ) (h) (y : W.FundamentalChain y₀ y₁) :
    (mk (α := α) (hα := hα) l h) y = l y :=
  rfl

/-- Two elements of the integration line with the same values are equal. -/
@[ext]
theorem ext {l l' : cycleIntegrationLine W y₀ y₁ α hα} (h : ∀ y, l y = l' y) : l = l' :=
  Subtype.ext (funext h)

/-- The values of a sum. -/
@[simp]
theorem add_apply (l l' : cycleIntegrationLine W y₀ y₁ α hα) (y : W.FundamentalChain y₀ y₁) :
    (l + l') y = l y + l' y :=
  rfl

/-- The values of a multiple. -/
@[simp]
theorem smul_apply (c : ℂ) (l : cycleIntegrationLine W y₀ y₁ α hα) (y : W.FundamentalChain y₀ y₁) :
    (c • l) y = c * l y :=
  rfl

/-- The value of an element of the integration line at a fundamental chain is its value at any
other fundamental chain, times a complex number of modulus one. -/
theorem exists_apply_eq (y y' : W.FundamentalChain y₀ y₁) :
    ∃ c : Circle, ∀ l : cycleIntegrationLine W y₀ y₁ α hα, l y' = (c : ℂ) * l y := by
  obtain ⟨a⟩ := y.nonempty_chainBetween y'
  exact ⟨chainPhase α a.chain, fun l => apply_eq l a⟩

/-- **The inner product of the integration line** is `conj (l y) * l' y`, for every fundamental
chain `y`. -/
theorem inner_eq (l l' : cycleIntegrationLine W y₀ y₁ α hα) (y : W.FundamentalChain y₀ y₁) :
    inner ℂ l l' = conj (l y) * l' y := by
  obtain ⟨c, hc⟩ := exists_apply_eq (α := α) (hα := hα) y
    (Classical.arbitrary (W.FundamentalChain y₀ y₁))
  change conj (l (Classical.arbitrary (W.FundamentalChain y₀ y₁))) *
    l' (Classical.arbitrary (W.FundamentalChain y₀ y₁)) = _
  rw [hc l, hc l', map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
    Circle.normSq_coe, Complex.ofReal_one, one_mul]

/-- The norm of an element of the integration line is its constant modulus. -/
theorem norm_eq (l : cycleIntegrationLine W y₀ y₁ α hα) (y : W.FundamentalChain y₀ y₁) :
    ‖l‖ = ‖l y‖ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) l
  rw [inner_eq l l y, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖l y‖ ^ 2 = ‖l‖ ^ 2 := Complex.ofReal_injective (by simpa using h)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm

/-- An element of the integration line that vanishes at one fundamental chain is zero. -/
theorem eq_zero_of_apply_eq_zero (l : cycleIntegrationLine W y₀ y₁ α hα)
    (y : W.FundamentalChain y₀ y₁) (h : l y = 0) : l = 0 := by
  have h0 : ‖l‖ = 0 := by rw [norm_eq l y, h, norm_zero]
  exact norm_eq_zero.1 h0

/-- **Every complex number is a value**: for a fundamental chain `y` and a complex number `z`
there is an element of the integration line with the value `z` at `y`. -/
theorem exists_apply_eq_of (y : W.FundamentalChain y₀ y₁) (z : ℂ) :
    ∃ l : cycleIntegrationLine W y₀ y₁ α hα, l y = z := by
  -- the value of the cocycle on the chains from `y` to a fundamental chain
  have hw : ∀ (y' : W.FundamentalChain y₀ y₁) (a : ChainBetween y.chain y'.chain),
      chainPhase α (Classical.choice (y.nonempty_chainBetween y')).chain = chainPhase α a.chain :=
    fun y' a => chainPhase_eq_of_boundary_eq hα
      ((Classical.choice (y.nonempty_chainBetween y')).boundary_eq.trans a.boundary_eq.symm)
  refine ⟨mk (fun y' =>
    (chainPhase α (Classical.choice (y.nonempty_chainBetween y')).chain : ℂ) * z) ?_, ?_⟩
  · intro y' y'' a
    obtain ⟨b⟩ := y.nonempty_chainBetween y'
    have hb : singularChainBoundary W.carrier (m + 2) (b.chain + a.chain) =
        y''.chain - y.chain := by
      rw [map_add, b.boundary_eq, a.boundary_eq]
      abel
    change (chainPhase α (Classical.choice (y.nonempty_chainBetween y'')).chain : ℂ) * z =
      _ * ((chainPhase α (Classical.choice (y.nonempty_chainBetween y')).chain : ℂ) * z)
    rw [hw y' b, hw y'' ⟨b.chain + a.chain, hb⟩, chainPhase_add_right, Circle.coe_mul]
    ring
  · change (chainPhase α (Classical.choice (y.nonempty_chainBetween y)).chain : ℂ) * z = z
    rw [hw y ⟨0, by rw [map_zero]; exact (sub_self _).symm⟩, chainPhase_zero_right,
      Circle.coe_one, one_mul]

/-- Evaluation at a fundamental chain identifies the integration line with the complex
numbers. -/
def evalEquiv (y : W.FundamentalChain y₀ y₁) : cycleIntegrationLine W y₀ y₁ α hα ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := fun l => l y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨(injective_iff_map_eq_zero _).2 fun l hl => eq_zero_of_apply_eq_zero l y hl,
      fun z => exists_apply_eq_of y z⟩

/-- The identification of the integration line with the complex numbers is the evaluation. -/
@[simp]
theorem evalEquiv_apply (y : W.FundamentalChain y₀ y₁) (l : cycleIntegrationLine W y₀ y₁ α hα) :
    evalEquiv y l = l y :=
  rfl

variable (W y₀ y₁ hα) in
/-- **The integration line is a line**: for every bordism, all fundamental cycles of its ends
and every cocycle, it has dimension one. -/
theorem finrank_eq_one : Module.finrank ℂ (cycleIntegrationLine W y₀ y₁ α hα) = 1 := by
  rw [(evalEquiv (α := α) (hα := hα)
    (Classical.arbitrary (W.FundamentalChain y₀ y₁))).finrank_eq, Module.finrank_self]

/-- **The line of a coboundary is trivialised**: for a cochain `β` of degree `m + 1`, the
function `y ↦ ⟨β, y⟩` of the fundamental chains is an element of the integration line of the
coboundary `δβ`. -/
def ofCochain (W : BordismB M N) (y₀ : FundamentalCycle M) (y₁ : FundamentalCycle N)
    (β : singularCochain W.carrier (Additive Circle) (m + 1)) :
    cycleIntegrationLine W y₀ y₁ (singularCoboundary ℤ W.carrier (Additive Circle) (m + 1) β)
      (singularCoboundary_sq_apply ℤ W.carrier (Additive Circle) (m + 1) β) :=
  mk (fun y => (chainPhase β y.chain : ℂ)) fun y y' a => by
    have h : y'.chain = HAdd.hAdd (β := singularChain W.carrier (m + 1)) y.chain
        (singularChainBoundary W.carrier (m + 2) a.chain) := by
      rw [a.boundary_eq]
      exact (add_sub_cancel _ _).symm
    have h' : chainPhase β y'.chain = chainPhase β y.chain *
        chainPhase β (singularChainBoundary W.carrier (m + 2) a.chain) := by
      rw [← chainPhase_add_right]
      exact congrArg (chainPhase β) h
    rw [chainPhase_singularCoboundary, h', Circle.coe_mul, mul_comm]

/-- The values of the trivialising element of the line of a coboundary. -/
@[simp]
theorem ofCochain_apply (β : singularCochain W.carrier (Additive Circle) (m + 1))
    (y : W.FundamentalChain y₀ y₁) : ofCochain W y₀ y₁ β y = (chainPhase β y.chain : ℂ) :=
  rfl

/-- The trivialising element of the line of a coboundary has norm one. -/
theorem norm_ofCochain (β : singularCochain W.carrier (Additive Circle) (m + 1)) :
    ‖ofCochain W y₀ y₁ β‖ = 1 := by
  rw [norm_eq _ (Classical.arbitrary (W.FundamentalChain y₀ y₁)), ofCochain_apply,
    Circle.norm_coe]

end cycleIntegrationLine

end FiniteGauge
