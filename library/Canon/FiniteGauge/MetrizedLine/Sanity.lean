/-
Tests for the metrized line of a principal bundle over a closed oriented manifold.
-/
import Canon.Bordism.Circle
import Canon.FiniteGauge.MetrizedLine
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.BundleMap
import Canon.Lemmas.FiniteGauge.ConstantCochainPhase
import Canon.Lemmas.FiniteGauge.ConstantSimplexPhase
import Canon.Lemmas.FiniteGauge.MetrizedLine
import Canon.Lemmas.FiniteGauge.UniversalBundle
import Canon.Topology.UniversalPrincipalBundle

/-!
# Tests for `FiniteGauge.metrizedLine`

* The data exist.  Every group has a universal bundle (Milnor's infinite join), and the
  universal principal bundles of the library's notion are universal bundles in the sense used
  here; every principal bundle over a closed manifold has a classifying map, with exactly one
  induced map of the bases, the one the library attaches to a map of bundles; any two
  classifying maps are joined by a homotopy of classifying maps.  A classifying map moves with
  the group, so a constant map is none unless the group is trivial.
* It is a line: for every universal bundle, every cocycle, every closed oriented manifold and
  every principal bundle over it the space has dimension one, and evaluation at a classifying
  map and a fundamental cycle is a bijection onto `ℂ`.
* The two layers of the source.  For a fixed classifying map the functions of the cycles form
  the integration line of the pulled back cocycle, and every element of the integration line of
  one classifying map extends to exactly one element of the line of the bundle.  The homotopies
  act by the integral of the cocycle over the cylinder: the phase depends neither on the
  homotopy nor on the chain of the cylinder, the phases multiply, and a homotopy from a
  classifying map to itself has the phase `1` (no holonomy).
* The metric: the inner product is `conj (l f y) * l' f y` at every classifying map and every
  fundamental cycle, conjugate linear in the first argument.
* Values.  When the fundamental cycle changes by the boundary of one singular simplex `σ`, the
  value is multiplied by the value of the cocycle on the image of `σ` under the map of the
  bases.  For the zero cocycle the elements are the constant functions.  For the coboundary of
  a cochain `β` the function `(f, y) ↦ ⟨f̄^*β, y⟩` is an element of norm one.  On the circle,
  for the cocycle whose value on every `2`-simplex is `i`, a function that does not depend on
  the fundamental cycle is no element unless it vanishes.
* Bundles.  Over the circle the group of two elements has exactly two principal bundles up to
  isomorphism, the trivial one and the connected double cover, and each has a line of dimension
  one.
-/

namespace FiniteGauge.MetrizedLineSanity

universe v

open AlgebraicTopology CategoryTheory ComplexConjugate BordismB Opposite Simplicial
  _root_.FiniteGauge.PrincipalBundleB

section Data

/-- Example. Every finite group has a universal bundle, a principal bundle with contractible
total space: Milnor's infinite join of the group over its orbit space. -/
theorem exists_universalBundle (Γ : Type) [Group Γ] [Finite Γ] :
    ∃ (B : Type) (_ : TopologicalSpace B) (E : PrincipalBundleB Γ B),
      ContractibleSpace E.TotalSpace :=
  exists_contractibleSpace_totalSpace Γ

/-- Example. For every finite group there is a universal bundle for which every cocycle of its
base, of degree `d + 1`, gives a line to every principal bundle over every closed oriented
manifold of dimension `d`. -/
theorem exists_universalBundle_finrank_metrizedLine (Γ : Type) [Group Γ] [Finite Γ] :
    ∃ (B : Type) (_ : TopologicalSpace B) (E : PrincipalBundleB Γ B)
      (_ : ContractibleSpace E.TotalSpace),
      ∀ (d : ℕ) (α : singularCochain B (Additive Circle) (d + 1))
        (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
        (Y : ClosedOrientedManifold d) (Q : PrincipalBundleB Γ Y.carrier),
        Module.finrank ℂ (metrizedLine E α hα Q) = 1 := by
  obtain ⟨B, _, E, hE⟩ := exists_contractibleSpace_totalSpace Γ
  exact ⟨B, _, E, hE, fun d α hα Y Q => metrizedLine.finrank_eq_one E hα Q⟩

end Data

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}

section Maps

variable {d : ℕ} {Y : ClosedOrientedManifold d} {Q : PrincipalBundleB Γ Y.carrier}

/-- Property. A continuous map from a principal bundle to a principal bundle that commutes with
the actions of the group induces exactly one continuous map of the bases. -/
theorem existsUnique_base (f : C(Q.TotalSpace, E.TotalSpace))
    (hf : ∀ (g : Γᵐᵒᵖ) (q : Q.TotalSpace), f (g • q) = g • f q) :
    ∃! fb : C(Y.carrier, B), ∀ q, E.proj (f q) = fb (Q.proj q) := by
  obtain ⟨hb, hhb⟩ := Q.exists_continuousMap_proj_eq E (T := PUnit.{1})
    (f.comp ContinuousMap.snd) fun g _ q => hf g q
  refine ⟨hb.comp ((ContinuousMap.const Y.carrier PUnit.unit).prodMk
    (ContinuousMap.id Y.carrier)), fun q => hhb PUnit.unit q, fun fb hfb => ?_⟩
  ext1 y
  obtain ⟨q, rfl⟩ := Q.isQuotientCoveringMap.surjective y
  rw [← hfb q]
  exact hhb PUnit.unit q

/-- Property. The map of the bases of a classifying map is the map of the bases that the
library attaches to the continuous map of bundles given by its map of the total spaces. -/
theorem classifyingMap_base_eq (f : ClassifyingMap E Q) :
    (⟨f.toMap, f.toMap.continuous, f.map_smul⟩ : ContinuousBundleMap Q E).base = f.base :=
  (ContinuousMap.ext fun y =>
    congrFun (ContinuousBundleMap.eq_base _ f.base f.proj_toMap) y).symm

/-- Non-example. A classifying map moves with the group: it takes different values at a point
and at its translate by an element other than `1`.  So a constant map is not a classifying map
unless the group is trivial. -/
theorem classifyingMap_smul_ne (f : ClassifyingMap E Q) (q : Q.TotalSpace) {g : Γᵐᵒᵖ}
    (hg : g ≠ 1) : f.toMap (g • q) ≠ f.toMap q := by
  rw [f.map_smul]
  exact fun h => hg (E.isQuotientCoveringMap.eq_one_of_smul_eq h)

/-- Property. A universal principal bundle in the sense of the library's notion
`IsUniversalPrincipalBundle`, a numerable principal bundle with contractible total space, for
the structure group with any group topology, is a universal bundle in the sense used here. -/
theorem contractibleSpace_of_isUniversalPrincipalBundle [TopologicalSpace Γᵐᵒᵖ]
    [IsTopologicalGroup Γᵐᵒᵖ] (E : PrincipalBundleB Γ B)
    (h : IsUniversalPrincipalBundle Γᵐᵒᵖ E.proj) : ContractibleSpace E.TotalSpace :=
  h.2.2.2.2

variable [ContractibleSpace E.TotalSpace]

/-- Property. Every principal bundle over a closed manifold has a classifying map. -/
theorem nonempty_classifyingMap (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (Q : PrincipalBundleB Γ Y.carrier) : Nonempty (ClassifyingMap E Q) :=
  ClassifyingMap.nonempty E Q

/-- Property. The groupoid of the classifying maps is connected: any two classifying maps are
joined by a homotopy of classifying maps. -/
theorem nonempty_classifyingHomotopy (f f' : ClassifyingMap E Q) :
    Nonempty (ClassifyingHomotopy f f') :=
  ClassifyingHomotopy.nonempty f f'

end Maps

section General

variable [ContractibleSpace E.TotalSpace] {d : ℕ}
  {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0} {Y : ClosedOrientedManifold d}
  {Q : PrincipalBundleB Γ Y.carrier}

/-- Property. The space `L_Q` is a line, in every dimension: it has dimension one for every
universal bundle, every cocycle, every closed oriented manifold and every principal bundle over
it. -/
theorem finrank_metrizedLine (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    (Q : PrincipalBundleB Γ Y.carrier) : Module.finrank ℂ (metrizedLine E α hα Q) = 1 :=
  metrizedLine.finrank_eq_one E hα Q

/-- Property. Evaluation at a classifying map and a fundamental cycle is a bijection of the
line onto the complex numbers: every number is the value of exactly one element. -/
theorem existsUnique_metrizedLine_apply_eq (f₀ : ClassifyingMap E Q) (y₀ : FundamentalCycle Y)
    (z : ℂ) : ∃! l : metrizedLine E α hα Q, l f₀ y₀ = z := by
  obtain ⟨l, hl⟩ := metrizedLine.exists_apply_eq_of (α := α) (hα := hα) f₀ y₀ z
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have h0 : l' - l = 0 :=
    metrizedLine.eq_zero_of_apply_eq_zero (l' - l) f₀ y₀ (by
      change l' f₀ y₀ - l f₀ y₀ = 0
      rw [hl, hl', sub_self])
  exact sub_eq_zero.1 h0

/-- Property. Along the cycles an element of the line lies in the integration line of the
pulled back cocycle: when the fundamental cycle changes by the boundary of a chain `a`, the
value is multiplied by the value of the cocycle on the image of `a` under the map of the
bases of the classifying map. -/
theorem metrizedLine_apply_add_boundary (l : metrizedLine E α hα Q) (f : ClassifyingMap E Q)
    (y y' : FundamentalCycle Y) (a : singularChain Y.carrier (d + 1))
    (h : y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
      (singularChainBoundary Y.carrier (d + 1) a)) :
    l f y' = (chainPhase α (singularChainPush (d + 1) f.base a) : ℂ) * l f y := by
  rw [← chainPhase_singularCochainMap]
  exact metrizedLine.apply_eq l f ⟨a, by rw [h]; exact (add_sub_cancel_left _ _).symm⟩

/-- Property. Along the classifying maps an element of the line is an invariant section: for a
homotopy `h` of classifying maps from `f` to `f'` and a chain `x` of the cylinder whose
boundary is `y'` at the time `1` minus `y` at the time `0`, the value at `f'` and `y'` is the
value at `f` and `y` times the value of the cocycle on the image of `x` under the map of the
cylinder induced by `h`. -/
theorem metrizedLine_apply_homotopy (l : metrizedLine E α hα Q) {f f' : ClassifyingMap E Q}
    (h : ClassifyingHomotopy f f') (y y' : FundamentalCycle Y)
    (x : singularChain (unitInterval × Y.carrier) (d + 1))
    (hx : singularChainBoundary (unitInterval × Y.carrier) (d + 1) x =
      singularChainPush d ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y'.chain -
        singularChainPush d ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y.chain) :
    l f' y' = (chainPhase α (singularChainPush (d + 1) h.base x) : ℂ) * l f y := by
  rw [← chainPhase_singularCochainMap]
  exact metrizedLine.apply_eq_of_homotopy l h ⟨x, hx⟩

/-- Property. The integral of the cocycle over the cylinder depends only on the two classifying
maps and the two fundamental cycles: two homotopies between the same classifying maps and two
chains of the cylinder with the same boundary, `y'` at the time `1` minus `y` at the time `0`,
give the same phase. -/
theorem chainPhase_homotopy_eq (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    {f f' : ClassifyingMap E Q} (h h' : ClassifyingHomotopy f f') {y y' : FundamentalCycle Y}
    (x x' : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainPhase α (singularChainPush (d + 1) h.base x.chain) =
      chainPhase α (singularChainPush (d + 1) h'.base x'.chain) := by
  rw [← chainPhase_singularCochainMap, ← chainPhase_singularCochainMap]
  exact ClassifyingHomotopy.chainPhase_base_eq hα h h' x x'

/-- Property. The homotopies act functorially: the phase of a homotopy from `f` to `f''` on a
chain of the cylinder from `y` to `y''` is the product of the phases of a homotopy from `f` to
`f'` on a chain from `y` to `y'` and of a homotopy from `f'` to `f''` on a chain from `y'` to
`y''`. -/
theorem chainPhase_homotopy_trans (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    {f f' f'' : ClassifyingMap E Q} (h₁ : ClassifyingHomotopy f f')
    (h₂ : ClassifyingHomotopy f' f'') (h : ClassifyingHomotopy f f'')
    {y y' y'' : FundamentalCycle Y}
    (x₁ : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))))
    (x₂ : ChainBetween
      (y'.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))))
    (x : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainPhase α (singularChainPush (d + 1) h.base x.chain) =
      chainPhase α (singularChainPush (d + 1) h₁.base x₁.chain) *
        chainPhase α (singularChainPush (d + 1) h₂.base x₂.chain) := by
  rw [← chainPhase_singularCochainMap, ← chainPhase_singularCochainMap,
    ← chainPhase_singularCochainMap]
  exact ClassifyingHomotopy.chainPhase_base_trans hα h₁ h₂ h x₁ x₂ x

/-- Property. No holonomy: a homotopy from a classifying map to itself has the phase `1` on a
chain of the cylinder from a fundamental cycle at the time `0` to the same cycle at the time
`1`. -/
theorem chainPhase_homotopy_self (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    {f : ClassifyingMap E Q} (h : ClassifyingHomotopy f f) {y : FundamentalCycle Y}
    (x : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainPhase α (singularChainPush (d + 1) h.base x.chain) = 1 := by
  rw [← chainPhase_singularCochainMap]
  exact ClassifyingHomotopy.chainPhase_base_self hα h x

/-- Property. The line of the bundle is the line of the invariant sections of the integration
lines over the classifying maps, and the groupoid of the classifying maps is connected without
holonomy: every element `s` of the integration line of one classifying map `f₀`, a function of
the fundamental cycles with `s (y + ∂a) = ⟨f̄₀^*α, a⟩ * s y`, is the restriction of exactly one
element of the line of the bundle. -/
theorem existsUnique_metrizedLine_apply_eq_of_integrationLine (f₀ : ClassifyingMap E Q)
    (s : FundamentalCycle Y → ℂ)
    (hs : ∀ (y y' : FundamentalCycle Y) (a : singularChain Y.carrier (d + 1)),
      y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
          (singularChainBoundary Y.carrier (d + 1) a) →
        s y' = (chainPhase α (singularChainPush (d + 1) f₀.base a) : ℂ) * s y) :
    ∃! l : metrizedLine E α hα Q, ∀ y, l f₀ y = s y := by
  let y₀ : FundamentalCycle Y := ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
  obtain ⟨l, hl, hu⟩ := existsUnique_metrizedLine_apply_eq (α := α) (hα := hα) f₀ y₀ (s y₀)
  refine ⟨l, fun y => ?_, fun l' hl' => hu l' (hl' y₀)⟩
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub y₀.isFundamentalCycle
    y.isFundamentalCycle
  have ha' : y.chain = HAdd.hAdd (β := singularChain Y.carrier d) y₀.chain
      (singularChainBoundary Y.carrier (d + 1) a) := by
    rw [ha]
    exact (add_sub_cancel _ _).symm
  rw [metrizedLine_apply_add_boundary l f₀ y₀ y a ha', hs y₀ y a ha', hl]

/-- Property. The metric of the line: the inner product of two elements is
`conj (l f y) * l' f y`, at every classifying map and every fundamental cycle. -/
theorem inner_metrizedLine (l l' : metrizedLine E α hα Q) (f : ClassifyingMap E Q)
    (y : FundamentalCycle Y) : inner ℂ l l' = conj (l f y) * l' f y :=
  metrizedLine.inner_eq l l' f y

/-- Property. The norm of an element of the line is the modulus of each of its values. -/
theorem norm_metrizedLine (l : metrizedLine E α hα Q) (f : ClassifyingMap E Q)
    (y : FundamentalCycle Y) : ‖l‖ = ‖l f y‖ :=
  metrizedLine.norm_eq l f y

/-- Property. The inner product is conjugate linear in its first argument. -/
theorem inner_metrizedLine_smul_left (c : ℂ) (l l' : metrizedLine E α hα Q) :
    inner ℂ (c • l) l' = conj c * inner ℂ l l' :=
  inner_smul_left l l' c

/-- Example. When the fundamental cycle changes by the boundary of one singular simplex `σ`,
the value of an element of the line is multiplied by the value of the cocycle on the image of
`σ` under the map of the bases of the classifying map. -/
theorem metrizedLine_apply_add_boundary_single (l : metrizedLine E α hα Q)
    (f : ClassifyingMap E Q) (y y' : FundamentalCycle Y)
    (σ : (TopCat.toSSet.obj (TopCat.of Y.carrier)) _⦋d + 1⦌)
    (h : y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
      (singularChainBoundary Y.carrier (d + 1) (Finsupp.single σ 1))) :
    l f y' =
      ((Additive.toMul (α ((TopCat.toSSet.map (TopCat.ofHom f.base)).app (op ⦋d + 1⦌) σ)) :
        Circle) : ℂ) * l f y := by
  rw [metrizedLine_apply_add_boundary l f y y' _ h, singularChainPush_single]
  unfold chainPhase
  rw [Finsupp.linearCombination_single, one_smul]

end General

section Values

variable [ContractibleSpace E.TotalSpace] {d : ℕ} {Y : ClosedOrientedManifold d}
  {Q : PrincipalBundleB Γ Y.carrier}

/-- Example. For the zero cocycle the elements of the line are the constant functions. -/
theorem metrizedLine_zero_apply
    (l : metrizedLine E (0 : singularCochain B (Additive Circle) (d + 1)) (map_zero _) Q)
    (f f' : ClassifyingMap E Q) (y y' : FundamentalCycle Y) : l f' y' = l f y :=
  metrizedLine.apply_eq_apply_of_zero l f f' y y'

/-- Example. For the zero cocycle every constant function is an element of the line: the line
is the space of the complex numbers. -/
theorem exists_metrizedLine_zero_apply_eq (z : ℂ) :
    ∃ l : metrizedLine E (0 : singularCochain B (Additive Circle) (d + 1)) (map_zero _) Q,
      ∀ f y, l f y = z := by
  obtain ⟨f₀⟩ := ClassifyingMap.nonempty E Q
  obtain ⟨l, hl⟩ := metrizedLine.exists_apply_eq_of
    (α := (0 : singularCochain B (Additive Circle) (d + 1))) (hα := map_zero _) f₀
    ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ z
  exact ⟨l, fun f y => (metrizedLine.apply_eq_apply_of_zero l f₀ f _ y).trans hl⟩

/-- Example. For the coboundary of a cochain `β` of degree `d` of the base of the universal
bundle the line of a bundle is trivialised: the function `(f, y) ↦ ⟨f̄^*β, y⟩`, the value of
`β` on the image of the fundamental cycle under the map of the bases, is an element of norm
one. -/
theorem exists_metrizedLine_coboundary_apply_eq (β : singularCochain B (Additive Circle) d) :
    ∃ l : metrizedLine E (singularCoboundary ℤ B (Additive Circle) d β)
        (singularCoboundary_sq_apply ℤ B (Additive Circle) d β) Q,
      ‖l‖ = 1 ∧ ∀ f y, l f y = (chainPhase β (singularChainPush d f.base y.chain) : ℂ) :=
  ⟨metrizedLine.ofCochain E Q β, metrizedLine.norm_ofCochain β, fun f y => by
    rw [metrizedLine.ofCochain_apply, chainPhase_singularCochainMap]⟩

end Values

section Circle

variable [ContractibleSpace E.TotalSpace] {Q : PrincipalBundleB Γ circle.carrier}

/-- Example. The coboundary of the constant cochain of degree `1` with the value `ζ` is the
cocycle with the value `ζ` on every singular `2`-simplex. -/
theorem singularCoboundary_const_apply_eq (ζ : Circle)
    (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋2⦌) :
    singularCoboundary ℤ B (Additive Circle) 1 (fun _ => Additive.ofMul ζ) σ =
      Additive.ofMul ζ :=
  singularCoboundary_const_apply ζ σ

/-- Example. On the circle, for the cocycle with the value `ζ` on every `2`-simplex, the value
of an element of the line is multiplied by `ζ` when the boundary of a singular `2`-simplex is
added to the fundamental cycle. -/
theorem metrizedLine_circle_apply_add_boundary (ζ : Circle)
    (l : metrizedLine E
      (singularCoboundary ℤ B (Additive Circle) 1 fun _ => Additive.ofMul ζ)
      (singularCoboundary_sq_apply ℤ B (Additive Circle) 1 _) Q)
    (f : ClassifyingMap E Q) (y y' : FundamentalCycle circle)
    (σ : (TopCat.toSSet.obj (TopCat.of circle.carrier)) _⦋2⦌)
    (h : y'.chain = HAdd.hAdd (β := singularChain circle.carrier 1) y.chain
      (singularChainBoundary circle.carrier 2 (Finsupp.single σ 1))) :
    l f y' = (ζ : ℂ) * l f y := by
  rw [metrizedLine_apply_add_boundary_single l f y y' σ h, singularCoboundary_const_apply]
  rfl

/-- Non-example. On the circle, for the cocycle with the value `i` on every `2`-simplex, a
function of the classifying maps and the fundamental cycles that does not depend on the
fundamental cycle is not an element of the line, unless it vanishes. -/
theorem metrizedLine_circle_eq_zero_of_apply_eq
    (l : metrizedLine E
      (singularCoboundary ℤ B (Additive Circle) 1 fun _ => Additive.ofMul circleI)
      (singularCoboundary_sq_apply ℤ B (Additive Circle) 1 _) Q)
    (f : ClassifyingMap E Q) (h : ∀ y y' : FundamentalCycle circle, l f y' = l f y) : l = 0 := by
  let y : FundamentalCycle circle := ⟨stateCycle circle, isFundamentalCycle_stateCycle circle⟩
  let a : singularChain circle.carrier 2 :=
    Finsupp.single (constSimplex (X := circle.carrier) (1 : Circle) 2) 1
  let y' : FundamentalCycle circle :=
    ⟨y.chain + singularChainBoundary circle.carrier 2 a,
      y.isFundamentalCycle.add_singularChainBoundary a rfl⟩
  have h1 := metrizedLine_circle_apply_add_boundary circleI l f y y' _ rfl
  rw [h y y'] at h1
  have h2 : ((circleI : Circle) : ℂ) ≠ 1 := fun h3 => circleI_ne_one (Circle.ext h3)
  have h0 : l f y = 0 := by
    by_contra hne
    exact h2 (mul_right_cancel₀ hne (h1.symm.trans (one_mul _).symm))
  exact metrizedLine.eq_zero_of_apply_eq_zero l f y h0

/-- Example. Over the circle there are exactly two principal bundles with the group of two
elements up to isomorphism, the trivial one and the connected double cover; for a universal
bundle of this group and a cocycle of degree `2` of its base, each of them has a line of
dimension one. -/
theorem card_isoClasses_circle_zmod_two_and_finrank_metrizedLine
    (E : PrincipalBundleB (Multiplicative (ZMod 2)) B) [ContractibleSpace E.TotalSpace]
    (α : singularCochain B (Additive Circle) 2)
    (hα : singularCoboundary ℤ B (Additive Circle) 2 α = 0) :
    Nat.card (Quotient (isIsomorphicSetoid
        (PrincipalBundleB (Multiplicative (ZMod 2)) circle.carrier))) = 2 ∧
      ∀ Q : PrincipalBundleB (Multiplicative (ZMod 2)) circle.carrier,
        Module.finrank ℂ (metrizedLine E α hα Q) = 1 :=
  ⟨(card_isoClass_circle (Multiplicative (ZMod 2))).trans (by
      rw [← Nat.card_congr (ConjClasses.mkEquiv (α := Multiplicative (ZMod 2))),
        Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]),
    fun Q => metrizedLine.finrank_eq_one E hα Q⟩

end Circle

end FiniteGauge.MetrizedLineSanity
