/-
Tests for the hermitian line of a principal bundle over a closed oriented manifold.
-/
import Canon.FiniteGauge.BundleLine
import Canon.Lemmas.FiniteGauge.BundleLine
import Canon.Lemmas.FiniteGauge.BundleLineFunctor
import Canon.Lemmas.FiniteGauge.BundleLineState

/-!
# Tests for `FiniteGauge.nerveBundleLine`

* It is a line: for every dimension `d`, every closed oriented manifold of dimension `d`, every
  principal bundle over it and every `(d + 1)`-cocycle, the space has dimension one, and
  evaluation at a choice of points and a fundamental cycle is a bijection onto `ℂ`.
* The two layers of the source.  For a fixed classifying map the functions of the cycles are
  the integration line of the pulled back cocycle, and every element of the integration line of
  one classifying map extends to exactly one element of the line of the bundle: the invariant
  sections over the classifying maps.
* The metric: the inner product is `conj (l S y) * l' S y` at every choice of points and every
  fundamental cycle, conjugate linear in the first argument.
* Values.  For the trivial cocycle the elements are the constant functions.  Over the positive
  point and for a character `χ` of the group, the elements are the functions `l` on the fibre
  with `l (p · g) = χ g * l p`, so a function that is constant on the fibre is no element
  unless `χ` is trivial on the differences of its points.  For the coboundary of a cochain `β`
  the function `(S, y) ↦ ⟨S^*β, y⟩` is an element of norm one.
* On a closed oriented surface the line is the value of the line bundle of a `3`-cocycle
  (`FiniteGauge.lineBundle`).
* The lines of the bundles form a hermitian line bundle over the groupoid of the bundles: a
  morphism of bundles induces a unitary isomorphism of their lines.
* The link with the state space of the twisted theory (`FiniteGauge.StateSpace`): a state gives
  an element of the line of every bundle, and the states are the invariant sections of the
  line bundle, with the hermitian form of the state space as inner product
  (`FiniteGauge.invariantSectionSpace`).
-/

namespace FiniteGauge.BundleLineSanity

universe v

open AlgebraicTopology CategoryTheory ComplexConjugate groupCohomology BordismB

variable {Γ : Type v} [Group Γ]

section General

variable {d : ℕ} {α : (Fin (d + 1) → Γ) → Circle}
  {hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α} {Y : ClosedOrientedManifold d}
  {Q : PrincipalBundleB Γ Y.carrier}

/-- Property. The space `L_Q` is a line, in every dimension: it has dimension one for every
cocycle, every closed oriented manifold and every principal bundle over it. -/
theorem finrank_bundleLine (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α)
    (Q : PrincipalBundleB Γ Y.carrier) : Module.finrank ℂ (nerveBundleLine α hα Q) = 1 :=
  nerveBundleLine.finrank_eq_one hα Q

/-- Property. Evaluation at a choice of points and a fundamental cycle is a bijection of the
line onto the complex numbers: every number is the value of exactly one element. -/
theorem existsUnique_bundleLine_apply_eq (S₀ : ∀ x, Q.proj ⁻¹' {x}) (y₀ : FundamentalCycle Y)
    (z : ℂ) : ∃! l : nerveBundleLine α hα Q, l S₀ y₀ = z := by
  obtain ⟨l, hl⟩ := nerveBundleLine.exists_apply_eq_of (α := α) (hα := hα) S₀ y₀ z
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have h0 : l' - l = 0 :=
    nerveBundleLine.eq_zero_of_apply_eq_zero (l' - l) S₀ y₀ (by
      change l' S₀ y₀ - l S₀ y₀ = 0
      rw [hl, hl', sub_self])
  exact sub_eq_zero.1 h0

/-- Property. Along the cycles an element of the line lies in the integration line of the
pulled back cocycle: it changes by the value of the cochain of the bundle on a chain when the
fundamental cycle changes by the boundary of the chain. -/
theorem bundleLine_apply_add_boundary (l : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x})
    (y y' : FundamentalCycle Y) (a : singularChain Y.carrier (d + 1))
    (h : y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
      (singularChainBoundary Y.carrier (d + 1) a)) :
    l S y' = (chainPhase (Q.transportCochain S α) a : ℂ) * l S y :=
  nerveBundleLine.apply_eq_of_chain_eq l S h

/-- Property. Along the classifying maps an element of the line is an invariant section: it
changes by the value of the prism cochain on the fundamental cycle when the choice of the
points changes. -/
theorem bundleLine_apply_points (l : nerveBundleLine α hα Q) (S S' : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) :
    l S' y =
      (chainPhase ((Q.toPathTransport S).prism α (Q.gaugeDiff S S')) y.chain : ℂ) * l S y :=
  nerveBundleLine.apply_points l S S' y

/-- Property. The two laws use one transport of the bundle: the cochain of the first law is
the cochain of the path transport `Q.toPathTransport S` of the second law, and the value of
this path transport on a path is the transport of the bundle along the path relative to `S`. -/
theorem bundleLine_apply_add_boundary_toPathTransport (l : nerveBundleLine α hα Q)
    (S : ∀ x, Q.proj ⁻¹' {x}) (y y' : FundamentalCycle Y) (a : singularChain Y.carrier (d + 1))
    (h : y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
      (singularChainBoundary Y.carrier (d + 1) a)) :
    (∀ {x x' : Y.carrier} (γ : Path x x'), (Q.toPathTransport S).toFun γ = Q.transport S γ) ∧
      l S y' = (chainPhase ((Q.toPathTransport S).cochain α) a : ℂ) * l S y :=
  ⟨fun γ => Q.toPathTransport_toFun S γ, nerveBundleLine.apply_eq_of_chain_eq l S h⟩

/-- Property. The line of the bundle is the line of the invariant sections of the integration
lines over the classifying maps, and the groupoid of the classifying maps is connected without
holonomy: every element `s` of the integration line of one classifying map `S₀`, a function of
the fundamental cycles with `s (y + ∂a) = ⟨S₀^*α, a⟩ * s y`, is the restriction of exactly one
element of the line of the bundle. -/
theorem existsUnique_bundleLine_apply_eq_of_integrationLine (S₀ : ∀ x, Q.proj ⁻¹' {x})
    (s : FundamentalCycle Y → ℂ)
    (hs : ∀ (y y' : FundamentalCycle Y) (a : singularChain Y.carrier (d + 1)),
      y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
          (singularChainBoundary Y.carrier (d + 1) a) →
        s y' = (chainPhase (Q.transportCochain S₀ α) a : ℂ) * s y) :
    ∃! l : nerveBundleLine α hα Q, ∀ y, l S₀ y = s y := by
  let y₀ : FundamentalCycle Y := ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
  obtain ⟨l, hl, hu⟩ := existsUnique_bundleLine_apply_eq (α := α) (hα := hα) S₀ y₀ (s y₀)
  refine ⟨l, fun y => ?_, fun l' hl' => hu l' (hl' y₀)⟩
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub y₀.isFundamentalCycle
    y.isFundamentalCycle
  have ha' : y.chain = HAdd.hAdd (β := singularChain Y.carrier d) y₀.chain
      (singularChainBoundary Y.carrier (d + 1) a) := by
    rw [ha]
    exact (add_sub_cancel _ _).symm
  rw [nerveBundleLine.apply_eq_of_chain_eq l S₀ ha', hs y₀ y a ha', hl]

/-- Property. The metric of the line: the inner product of two elements is
`conj (l S y) * l' S y`, at every choice of points and every fundamental cycle. -/
theorem inner_bundleLine (l l' : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) : inner ℂ l l' = conj (l S y) * l' S y :=
  nerveBundleLine.inner_eq l l' S y

/-- Property. The norm of an element of the line is the modulus of each of its values. -/
theorem norm_bundleLine (l : nerveBundleLine α hα Q) (S : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) : ‖l‖ = ‖l S y‖ :=
  nerveBundleLine.norm_eq l S y

/-- Property. The inner product is conjugate linear in its first argument. -/
theorem inner_bundleLine_smul_left (c : ℂ) (l l' : nerveBundleLine α hα Q) :
    inner ℂ (c • l) l' = conj c * inner ℂ l l' :=
  inner_smul_left l l' c

/-- Property. The lines of the bundles form a hermitian line bundle over the groupoid of the
bundles: a morphism `f` of bundles induces a unitary isomorphism of the lines, which sends `l`
to the function `(S, y) ↦ l (f⁻¹ ∘ S, y)`, and the isomorphisms compose. -/
theorem bundleLineFunctor_map_apply {P Q : PrincipalBundleB Γ Y.carrier} (f : P ⟶ Q)
    (l : nerveBundleLine α hα P) (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    ((bundleLineFunctor α hα Y).obj P = nerveBundleLine α hα P) ∧
      (show nerveBundleLine α hα Q from (bundleLineFunctor α hα Y).map f l) S y =
        l ((inv f).mapPoints S) y ∧
      ‖(show nerveBundleLine α hα Q from (bundleLineFunctor α hα Y).map f l)‖ = ‖l‖ :=
  ⟨rfl, rfl, nerveBundleLine.norm_mapLinear f l⟩

end General

section Values

variable {d : ℕ} {Y : ClosedOrientedManifold d} {Q : PrincipalBundleB Γ Y.carrier}

/-- Example. For the trivial cocycle the elements of the line are the constant functions. -/
theorem bundleLine_one_apply
    (l : nerveBundleLine (1 : (Fin (d + 1) → Γ) → Circle) (isMulCocycleOf_one 1 (d + 1)) Q)
    (S S' : ∀ x, Q.proj ⁻¹' {x}) (y y' : FundamentalCycle Y) : l S y = l S' y' :=
  nerveBundleLine.apply_eq_of_one l S S' y y'

/-- Example. For the trivial cocycle every constant function is an element of the line: the line
is `ℂ`. -/
theorem exists_bundleLine_one_apply_eq (z : ℂ) :
    ∃ l : nerveBundleLine (1 : (Fin (d + 1) → Γ) → Circle) (isMulCocycleOf_one 1 (d + 1)) Q,
      ∀ S y, l S y = z := by
  obtain ⟨S₀⟩ := Q.nonempty_points
  obtain ⟨l, hl⟩ := nerveBundleLine.exists_apply_eq_of
    (α := (1 : (Fin (d + 1) → Γ) → Circle)) (hα := isMulCocycleOf_one 1 (d + 1)) S₀
    ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ z
  exact ⟨l, fun S y => (nerveBundleLine.apply_eq_of_one l S S₀ y _).trans hl⟩

end Values

section Coboundary

variable {n : ℕ} {Y : ClosedOrientedManifold (n + 1)} {Q : PrincipalBundleB Γ Y.carrier}

/-- Example. For the coboundary of a group cochain `β` of degree `d ≥ 1` the line of a bundle
over a closed oriented manifold of dimension `d` has the element `(S, y) ↦ ⟨S^*β, y⟩`, the value
on the fundamental cycle of the cochain of the bundle for `β`, and this element has norm one:
a cochain with coboundary `α` trivialises the lines of `α`. -/
theorem exists_bundleLine_mulCoboundaryOf_apply_eq (β : (Fin (n + 1) → Γ) → Circle) :
    ∃ l : nerveBundleLine (mulCoboundaryOf (1 : Γ →* MulAut Circle) β)
        (isMulCocycleOf_mulCoboundaryOf_one β) Q,
      ‖l‖ = 1 ∧ ∀ S y, l S y = (chainPhase (Q.transportCochain S β) y.chain : ℂ) :=
  ⟨nerveBundleLine.ofCochain β, nerveBundleLine.norm_ofCochain β, fun _ _ => rfl⟩

end Coboundary

section Point

variable {Q : PrincipalBundleB Γ point.carrier}

/-- Example. Dimension zero: over the positive point, and for a character `χ` of the group, a
cocycle of degree one, the line of a bundle consists of the functions `l` on the fibre with
`l (p · g) = χ g * l p`: the value changes by `χ g` when the point of the fibre is moved by
`g`. -/
theorem bundleLine_point_apply (χ : Γ →* Circle)
    (l : nerveBundleLine (fun g : Fin 1 → Γ => χ (g 0))
      ((isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul) Q)
    (S S' : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle point) :
    l S' y = (χ (Q.gaugeDiff S S' (0 : EuclideanSpace ℝ (Fin 0))) : ℂ) * l S y :=
  nerveBundleLine.apply_points_point χ l S S' y

/-- Non-example. Over the positive point, a function with the same value at two points of the
fibre that differ by a group element `g` with `χ g ≠ 1` is no element of the line of the
character `χ`, unless it vanishes: the twisted line does not consist of the constants. -/
theorem bundleLine_point_eq_zero_of_apply_eq (χ : Γ →* Circle)
    (l : nerveBundleLine (fun g : Fin 1 → Γ => χ (g 0))
      ((isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul) Q)
    (S S' : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle point)
    (hχ : χ (Q.gaugeDiff S S' (0 : EuclideanSpace ℝ (Fin 0))) ≠ 1) (h : l S' y = l S y) :
    l = 0 := by
  refine nerveBundleLine.eq_zero_of_apply_eq_zero l S y ?_
  have h1 := nerveBundleLine.apply_points_point χ l S S' y
  rw [h] at h1
  by_contra h0
  have h2 : (χ (Q.gaugeDiff S S' (0 : EuclideanSpace ℝ (Fin 0))) : ℂ) = 1 :=
    mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)
  exact hχ (Circle.ext h2)

end Point

section Surface

variable {Y : ClosedOrientedManifold 2} {ω : Γ → Γ → Γ → Circle}

/-- Property. Dimension two: on a closed oriented surface the line of a bundle is the value at
the bundle of the line bundle of a `3`-cocycle (`FiniteGauge.lineBundle`), with every
fundamental cycle `y₀` as base cycle, by a unitary isomorphism which keeps the values of the
functions. -/
theorem exists_linearIsometryEquiv_lineBundle (hω : IsMulCocycle₃B ω) (y₀ : FundamentalCycle Y)
    (Q : PrincipalBundleB Γ Y.carrier) :
    ∃ e : nerveBundleLine (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf Q ≃ₗᵢ[ℂ]
        (lineBundle ω hω y₀).obj Q,
      ∀ (l : nerveBundleLine (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf Q)
        (S : ∀ x, Q.proj ⁻¹' {x}) (y : homologousChains y₀.chain)
        (hy : Manifold.IsFundamentalCycle Y.orientation y.1),
        (e l : Q.line ω y₀.chain).1 S y = l S ⟨y.1, hy⟩ :=
  ⟨nerveBundleLine.lineBundleEquiv hω y₀ Q, fun _ _ _ _ => rfl⟩

end Surface

section States

variable {G : Type} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

/-- Property. The link with the state space of the twisted gauge theory: a state `f`, a function
of the path transports of the flat bundles and of the fundamental cycles, gives an element of
the line of every principal bundle `P`, the function
`(Sec, y) ↦ f (transport of P relative to Sec) y`. -/
theorem exists_bundleLine_apply_eq_stateSpace (f : StateSpace α hα S)
    (P : PrincipalBundleB G S.carrier) :
    ∃ l : nerveBundleLine α hα P, ∀ (Sec : ∀ x, P.proj ⁻¹' {x}) (y : FundamentalCycle S),
      l Sec y = f (P.toPathTransport Sec) y.chain :=
  ⟨StateSpace.toBundleLine f P, fun _ _ => rfl⟩

/-- Property. The lines of the bundles are the lines of the state space: the states of the
twisted gauge theory on a closed oriented manifold are the invariant sections of the line
bundle `Q ↦ L_Q`, and the hermitian form of the state space is the inner product of the
quantum Hilbert space `FiniteGauge.invariantSectionSpace` of this line bundle, the sum over the classes
of bundles of the inner products in the lines divided by the numbers of automorphisms. -/
theorem exists_linearEquiv_stateSpace_sectionSpace
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (S : ClosedOrientedManifold d) :
    ∃ Ψ : StateSpace α hα S ≃ₗ[ℂ] invariantSectionSpace S (bundleLineFunctor α hα S),
      (∀ (f : StateSpace α hα S) (P : PrincipalBundleB G S.carrier)
        (Sec : ∀ x, P.proj ⁻¹' {x}) (y : FundamentalCycle S),
        (show nerveBundleLine α hα P from Ψ f P) Sec y = f (P.toPathTransport Sec) y.chain) ∧
      StateSpace.IsInner fun f f' : StateSpace α hα S => inner ℂ (Ψ f) (Ψ f') :=
  ⟨StateSpace.sectionsEquiv, fun _ _ _ _ => rfl, StateSpace.isInner_sectionsEquiv⟩

end States

end FiniteGauge.BundleLineSanity
