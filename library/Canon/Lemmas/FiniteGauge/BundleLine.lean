/-
The hermitian line of a principal bundle for a group cocycle: it is a line, in every dimension.
-/
import Canon.FiniteGauge.BundleLine
import Canon.Lemmas.Covering.TransportPrismMul
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.TransgressionIndependence
import Canon.Lemmas.FiniteGauge.TransgressionPhase

/-!
# The line of a principal bundle is a line

The space `L_Q` of a principal bundle `Q` over a closed oriented manifold `Y` of dimension `d`,
for a `(d + 1)`-cocycle `α` of the group (`FiniteGauge.nerveBundleLine`), consists of the functions
of a choice `S` of points in the fibres and of a fundamental cycle `y` that change by the
cochain of `Q` with the cycle and by the prism cochain with the choice.  Such a function is
determined by its value at one choice of points and one fundamental cycle.  Every value is
taken: the cochain of `Q` vanishes on the `(d + 1)`-cycles of `Y`, which are boundaries, the
prism cochains of three choices of points add up on cycles, and the prism cochain on a boundary
is the difference of the cochains of `Q`.  So `L_Q` is a line, for every `d`.

## Main results

* `FiniteGauge.PrincipalBundleB.chainPhase_prism_mul`: the prism phases of three choices of
  points multiply on cycles.
* `FiniteGauge.PrincipalBundleB.chainPhase_prism_boundary`: Stokes' theorem for the prism.
* `FiniteGauge.nerveBundleLine.inner_eq`, `norm_eq`: the inner product and the norm of `L_Q`, at any
  choice of points and any fundamental cycle.
* `FiniteGauge.nerveBundleLine.evalEquiv`, `finrank_eq_one`: evaluation at a choice of points and a
  fundamental cycle identifies `L_Q` with `ℂ`.
-/

universe v

open AlgebraicTopology ComplexConjugate groupCohomology
open scoped Manifold

noncomputable section

namespace FiniteGauge

open BordismB

variable {Γ : Type v} [Group Γ]

namespace PrincipalBundleB

variable {X : Type} [TopologicalSpace X] {n : ℕ} (P : PrincipalBundleB Γ X)

/-- For a cocycle the cochain of a bundle has the value `1` on boundaries. -/
theorem chainPhase_transportCochain_boundary {α : (Fin n → Γ) → Circle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) (S : ∀ x, P.proj ⁻¹' {x})
    (c : singularChain X (n + 1)) :
    chainPhase (P.transportCochain S α) (singularChainBoundary X (n + 1) c) = 1 := by
  rw [← chainPhase_singularCoboundary, transportCochain_eq_cochain,
    mem_singularCocycles_iff.1 ((P.toPathTransport S).cochain_mem_singularCocycles hα)]
  exact chainPhase_zero_left c

/-- **Stokes' theorem for the prism between two choices of points.**  For a cocycle, the value
of the prism cochain on the boundary of a chain is the quotient of the values on the chain of
the cochains of the bundle relative to the two choices. -/
theorem chainPhase_prism_boundary {α : (Fin (n + 1) → Γ) → Circle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) (S S' : ∀ x, P.proj ⁻¹' {x})
    (a : singularChain X (n + 1)) :
    chainPhase ((P.toPathTransport S).prism α (P.gaugeDiff S S'))
        (singularChainBoundary X (n + 1) a) =
      chainPhase (P.transportCochain S' α) a / chainPhase (P.transportCochain S α) a := by
  rw [← chainPhase_singularCoboundary, transportCochain_eq_cochain, transportCochain_eq_cochain,
    P.toPathTransport_eq_gauge S S', PathTransport.cochain_gauge _ hα, chainPhase_add_left,
    mul_div_cancel_left]

/-- **The prism phases multiply on cycles.**  For a cocycle, the value on a singular cycle of
the prism cochain between the choices `S` and `S''` is the product of the values of the prism
cochains between `S` and `S'` and between `S'` and `S''`. -/
theorem chainPhase_prism_mul {α : (Fin (n + 1) → Γ) → Circle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) (S S' S'' : ∀ x, P.proj ⁻¹' {x})
    {y : singularChain X n} (hy : singularChainBoundary X n y = 0) :
    chainPhase ((P.toPathTransport S).prism α (P.gaugeDiff S S'')) y =
      chainPhase ((P.toPathTransport S).prism α (P.gaugeDiff S S')) y *
        chainPhase ((P.toPathTransport S').prism α (P.gaugeDiff S' S'')) y := by
  unfold chainPhase
  rw [← toMul_add, P.toPathTransport_eq_gauge S S',
    ← (P.toPathTransport S).linearCombination_prism_mul hα _ _ hy]
  exact congrArg (fun h => Additive.toMul
    (Finsupp.linearCombination ℤ ((P.toPathTransport S).prism α h) y))
    (funext fun x => (P.gaugeDiff_mul S S' S'' x).symm)

/-- For a cocycle the prism cochain between a choice of points and itself has the value `1` on
cycles. -/
theorem chainPhase_prism_self {α : (Fin (n + 1) → Γ) → Circle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) (S : ∀ x, P.proj ⁻¹' {x})
    {y : singularChain X n} (hy : singularChainBoundary X n y = 0) :
    chainPhase ((P.toPathTransport S).prism α (P.gaugeDiff S S)) y = 1 :=
  left_eq_mul.1 (P.chainPhase_prism_mul hα S S S hy)

end PrincipalBundleB

namespace nerveBundleLine

variable {d : ℕ} {α : (Fin (d + 1) → Γ) → Circle}
  {hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α} {Y : ClosedOrientedManifold d}
  {Q : PrincipalBundleB Γ Y.carrier}

/-- **The line of a bundle along the cycles**: an element of `L_Q` changes by the value of the
cochain of the bundle when the fundamental cycle changes by a boundary. -/
theorem apply_eq_of_chain_eq (l : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x})
    {y y' : FundamentalCycle Y} {a : singularChain Y.carrier (d + 1)}
    (h : y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
      (singularChainBoundary Y.carrier (d + 1) a)) :
    l S y' = (chainPhase (Q.transportCochain S α) a : ℂ) * l S y :=
  (Subtype.prop (p := fun t => t ∈ Q.cycleLine α) l).1 S y y' a h

/-- **The line of a bundle along the classifying maps**: an element of `L_Q` changes by the
value of the prism cochain on the fundamental cycle when the choice of the points changes. -/
theorem apply_points (l : nerveBundleLine α hα Q) (S S' : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) :
    l S' y =
      (chainPhase ((Q.toPathTransport S).prism α (Q.gaugeDiff S S')) y.chain : ℂ) * l S y :=
  (Subtype.prop (p := fun t => t ∈ Q.cycleLine α) l).2 S S' y

/-- A function of a choice of points and a fundamental cycle with the two transformation laws
is an element of the line of the bundle. -/
def mk (l : (∀ x, Q.proj ⁻¹' {x}) → FundamentalCycle Y → ℂ)
    (h₁ : ∀ (S : ∀ x, Q.proj ⁻¹' {x}) (y y' : FundamentalCycle Y)
      (a : singularChain Y.carrier (d + 1)),
      y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
          (singularChainBoundary Y.carrier (d + 1) a) →
        l S y' = (chainPhase (Q.transportCochain S α) a : ℂ) * l S y)
    (h₂ : ∀ (S S' : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y),
      l S' y =
        (chainPhase ((Q.toPathTransport S).prism α (Q.gaugeDiff S S')) y.chain : ℂ) * l S y) :
    nerveBundleLine α hα Q :=
  (⟨l, h₁, h₂⟩ : Q.cycleLine α)

/-- The function of the element `nerveBundleLine.mk l h₁ h₂` is `l`. -/
@[simp]
theorem mk_apply (l : (∀ x, Q.proj ⁻¹' {x}) → FundamentalCycle Y → ℂ) (h₁ h₂)
    (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    (mk (α := α) (hα := hα) l h₁ h₂) S y = l S y :=
  rfl

/-- Two elements of the line of a bundle with the same values are equal. -/
@[ext]
theorem ext {l l' : nerveBundleLine α hα Q} (h : ∀ S y, l S y = l' S y) : l = l' :=
  Subtype.ext (funext fun S => funext fun y => h S y)

/-- The values of a sum. -/
@[simp]
theorem add_apply (l l' : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) : (l + l') S y = l S y + l' S y :=
  rfl

/-- The values of a multiple. -/
@[simp]
theorem smul_apply (c : ℂ) (l : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) : (c • l) S y = c * l S y :=
  rfl

/-- The value of an element of the line at a choice of points and a fundamental cycle is its
value at any other choice and any other cycle, times a complex number of modulus one. -/
theorem exists_apply_eq (S₀ S : ∀ x, Q.proj ⁻¹' {x}) (y₀ y : FundamentalCycle Y) :
    ∃ c : Circle, ∀ l : nerveBundleLine α hα Q, l S y = (c : ℂ) * l S₀ y₀ :=
  Q.exists_cycleLine_apply_eq α S₀ S y₀ y

/-- **The inner product of the line of a bundle** is `conj (l S y) * l' S y`, for every choice
`S` of a point in every fibre and every fundamental cycle `y`. -/
theorem inner_eq (l l' : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) :
    inner ℂ l l' = conj (l S y) * l' S y := by
  obtain ⟨c, hc⟩ := exists_apply_eq (α := α) (hα := hα) (Classical.choice Q.nonempty_points) S
    ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ y
  change conj (l (Classical.choice Q.nonempty_points)
      ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩) *
    l' (Classical.choice Q.nonempty_points) ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ = _
  rw [hc l, hc l', map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
    Circle.normSq_coe, Complex.ofReal_one, one_mul]

/-- The norm of an element of the line of a bundle is its constant modulus. -/
theorem norm_eq (l : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    ‖l‖ = ‖l S y‖ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) l
  rw [inner_eq l l S y, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖l S y‖ ^ 2 = ‖l‖ ^ 2 := Complex.ofReal_injective (by simpa using h)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm

/-- An element of the line of a bundle that vanishes at one choice of points and one
fundamental cycle is zero. -/
theorem eq_zero_of_apply_eq_zero (l : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) (h : l S y = 0) : l = 0 := by
  have h0 : ‖l‖ = 0 := by rw [norm_eq l S y, h, norm_zero]
  exact norm_eq_zero.1 h0

/-- The cochain of a bundle for a cocycle takes the same value on two singular `(d + 1)`-chains
of a closed manifold of dimension `d` with the same boundary: their difference is a cycle above
the dimension, hence a boundary. -/
theorem chainPhase_transportCochain_congr (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α)
    (Q : PrincipalBundleB Γ Y.carrier) (S : ∀ x, Q.proj ⁻¹' {x})
    {b b' : singularChain Y.carrier (d + 1)}
    (h : singularChainBoundary Y.carrier (d + 1) b = singularChainBoundary Y.carrier (d + 1) b') :
    chainPhase (Q.transportCochain S α) b = chainPhase (Q.transportCochain S α) b' := by
  obtain ⟨c, hc⟩ := Manifold.exists_boundary_eq_of_finrank_lt (I := 𝓡 d) (M := Y.carrier)
    (i := d + 1) (by rw [finrank_euclideanSpace_fin]; exact Nat.lt_succ_self d)
    (c := b - b') (by rw [map_sub, h, sub_self])
  have h0 := Q.chainPhase_transportCochain_boundary hα S c
  rw [hc, chainPhase_sub_right, div_eq_one] at h0
  exact h0

/-- **The line of a bundle has an element with a given value.**  Every complex number is the
value, at a given choice of points and a given fundamental cycle, of an element of the line. -/
theorem exists_apply_eq_of (S₀ : ∀ x, Q.proj ⁻¹' {x}) (y₀ : FundamentalCycle Y) (z : ℂ) :
    ∃ l : nerveBundleLine α hα Q, l S₀ y₀ = z := by
  classical
  have hy₀ : singularChainBoundary Y.carrier d y₀.chain = 0 :=
    Manifold.IsFundamentalCycle.boundary_eq_zero y₀.isFundamentalCycle
  have hex : ∀ y : FundamentalCycle Y, ∃ a : singularChain Y.carrier (d + 1),
      singularChainBoundary Y.carrier (d + 1) a = y.chain - y₀.chain := fun y =>
    Manifold.IsFundamentalCycle.exists_boundary_eq_sub y₀.isFundamentalCycle y.isFundamentalCycle
  let w : (∀ x, Q.proj ⁻¹' {x}) → FundamentalCycle Y → Circle := fun S y =>
    chainPhase (Q.transportCochain S α) (Classical.choose (hex y))
  let θ : (∀ x, Q.proj ⁻¹' {x}) → (∀ x, Q.proj ⁻¹' {x}) → Circle := fun S S' =>
    chainPhase ((Q.toPathTransport S).prism α (Q.gaugeDiff S S')) y₀.chain
  have hθ : ∀ S S' S'' : ∀ x, Q.proj ⁻¹' {x}, θ S S' * θ S' S'' = θ S S'' := fun S S' S'' =>
    (Q.chainPhase_prism_mul hα S S' S'' hy₀).symm
  have hw : ∀ (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y)
      (b : singularChain Y.carrier (d + 1)),
      singularChainBoundary Y.carrier (d + 1) b = y.chain - y₀.chain →
      w S y = chainPhase (Q.transportCochain S α) b := fun S y b hb =>
    chainPhase_transportCochain_congr hα Q S ((Classical.choose_spec (hex y)).trans hb.symm)
  refine ⟨mk (fun S y => (w S y : ℂ) * ((θ S₀ S : ℂ) * z)) ?_ ?_, ?_⟩
  · intro S y y' a h
    obtain ⟨b, hb⟩ := hex y
    have hb' : singularChainBoundary Y.carrier (d + 1) (b + a) = y'.chain - y₀.chain := by
      rw [map_add, hb, h]
      exact (add_sub_right_comm _ _ _).symm
    change (w S y' : ℂ) * _ = _ * ((w S y : ℂ) * _)
    rw [hw S y b hb, hw S y' (b + a) hb', chainPhase_add_right, Circle.coe_mul]
    ring
  · intro S S' y
    obtain ⟨b, hb⟩ := hex y
    have hy : y.chain = HAdd.hAdd (β := singularChain Y.carrier d) y₀.chain
        (singularChainBoundary Y.carrier (d + 1) b) := by
      rw [hb]
      exact (add_sub_cancel _ _).symm
    change (w S' y : ℂ) * ((θ S₀ S' : ℂ) * z) = _ * ((w S y : ℂ) * ((θ S₀ S : ℂ) * z))
    rw [hw S y b hb, hw S' y b hb, hy, chainPhase_add_right,
      Q.chainPhase_prism_boundary hα S S' b, ← hθ S₀ S S', Circle.coe_mul, Circle.coe_mul,
      Circle.coe_div]
    have hne : ((chainPhase (Q.transportCochain S α) b : Circle) : ℂ) ≠ 0 :=
      Circle.coe_ne_zero _
    change _ = ((θ S S' : Circle) : ℂ) * _ * _
    field_simp
  · have h1 : θ S₀ S₀ = 1 := Q.chainPhase_prism_self hα S₀ hy₀
    change (w S₀ y₀ : ℂ) * ((θ S₀ S₀ : ℂ) * z) = z
    rw [hw S₀ y₀ 0 (by rw [map_zero]; exact (sub_self _).symm), chainPhase_zero_right, h1,
      Circle.coe_one, one_mul, one_mul]

/-- Evaluation at a choice `S₀` of a point in every fibre and at a fundamental cycle `y₀`
identifies the line `L_Q` with the complex numbers. -/
def evalEquiv (S₀ : ∀ x, Q.proj ⁻¹' {x}) (y₀ : FundamentalCycle Y) :
    nerveBundleLine α hα Q ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := fun l => l S₀ y₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨(injective_iff_map_eq_zero _).2 fun l hl => eq_zero_of_apply_eq_zero l S₀ y₀ hl,
      fun z => exists_apply_eq_of S₀ y₀ z⟩

/-- The identification of `L_Q` with the complex numbers is the evaluation. -/
@[simp]
theorem evalEquiv_apply (S₀ : ∀ x, Q.proj ⁻¹' {x}) (y₀ : FundamentalCycle Y)
    (l : nerveBundleLine α hα Q) : evalEquiv S₀ y₀ l = l S₀ y₀ :=
  rfl

variable (hα Q) in
/-- **The space `L_Q` is a line**: for every cocycle, every closed oriented manifold and every
principal bundle over it, it has dimension one. -/
theorem finrank_eq_one : Module.finrank ℂ (nerveBundleLine α hα Q) = 1 := by
  obtain ⟨S₀⟩ := Q.nonempty_points
  rw [(evalEquiv (α := α) (hα := hα) S₀
    ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩).finrank_eq, Module.finrank_self]

end nerveBundleLine

end FiniteGauge
