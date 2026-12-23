/-
The metrized line of a principal bundle over a closed oriented manifold, for a singular cocycle
of the base of a universal bundle.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Bordism.FundamentalCycle
import Canon.FiniteGauge.HermitianSpace
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.FiniteGauge.CylinderPhase
import Canon.Lemmas.FiniteGauge.EquivariantHomotopy
import Canon.Triangulation.ChainBetween

/-!
# The metrized line of a principal bundle

Let `Γ` be a group, `E` a universal principal `Γ`-bundle over a space `B`, that is, a principal
`Γ`-bundle whose total space is contractible, and `α` a singular cocycle of `B` of degree `d + 1`
with values in the circle group.  Freed and Quinn attach to every principal `Γ`-bundle `Q` over a
closed oriented manifold `Y` of dimension `d` a metrized line `L_Q`, a hermitian vector space of
dimension one.

A classifying map of `Q` is a map of bundles `f` from `Q` to `E`; it induces a map `f̄` of the
bases.  The integration line of the cocycle `f̄^*α` of `Y` consists of the complex functions `s`
of the singular cycles that represent the fundamental class of `Y` with
`s (y + ∂a) = ⟨f̄^*α, a⟩ * s y` for every singular `(d + 1)`-chain `a`.  A homotopy `h` of
classifying maps from `f` to `f'` induces a map `h̄` of the cylinder `[0, 1] × Y` to `B`, and the
integral of `h̄^*α` over the cylinder carries the line of `f` to the line of `f'`: it sends `s`
to the function whose value at `y'` is `⟨h̄^*α, x⟩ * s y`, for a chain `x` of the cylinder with
boundary `y'` at the time `1` minus `y` at the time `0`.  The line `L_Q` consists of the families
of elements of these lines, one for every classifying map, which the homotopies carry to each
other.

## Main definitions

* `FiniteGauge.PrincipalBundleB.ClassifyingMap E Q`: the classifying maps of `Q`, with their
  maps of the bases `FiniteGauge.PrincipalBundleB.ClassifyingMap.base`.
* `FiniteGauge.PrincipalBundleB.ClassifyingHomotopy f f'`: the homotopies of classifying maps,
  with their maps `FiniteGauge.PrincipalBundleB.ClassifyingHomotopy.base` of the cylinder over
  the base.
* `FiniteGauge.PrincipalBundleB.classifyingLine E α Q`: the space of the invariant families.
* `FiniteGauge.PrincipalBundleB.classifyingLineCore E α Q`: its hermitian form.
* `FiniteGauge.metrizedLine E α hα Q`: the metrized line `L_Q`.
-/

universe v

open AlgebraicTopology ComplexConjugate

noncomputable section

namespace FiniteGauge

open BordismB

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B]

section Maps

variable {Y : Type} [TopologicalSpace Y]

/-- A **classifying map** of the principal `Γ`-bundle `Q` over `Y`, for the principal
`Γ`-bundle `E` over `B`: a continuous map of the total spaces that commutes with the actions of
`Γ`, together with the continuous map of the bases that it induces on the quotients, so that
the projection of `E` after the first map is the second map after the projection of `Q`. -/
def ClassifyingMap (E : PrincipalBundleB Γ B) (Q : PrincipalBundleB Γ Y) : Type v :=
  {f : C(Q.TotalSpace, E.TotalSpace) × C(Y, B) //
    (∀ (g : Γᵐᵒᵖ) (q : Q.TotalSpace), f.1 (g • q) = g • f.1 q) ∧
      ∀ q : Q.TotalSpace, E.proj (f.1 q) = f.2 (Q.proj q)}

/-- The map of the total spaces of a classifying map. -/
def ClassifyingMap.toMap {E : PrincipalBundleB Γ B} {Q : PrincipalBundleB Γ Y}
    (f : ClassifyingMap E Q) : C(Q.TotalSpace, E.TotalSpace) :=
  f.1.1

/-- The map of the bases that a classifying map induces on the quotients. -/
def ClassifyingMap.base {E : PrincipalBundleB Γ B} {Q : PrincipalBundleB Γ Y}
    (f : ClassifyingMap E Q) : C(Y, B) :=
  f.1.2

/-- A **homotopy of classifying maps** from `f` to `f'`: a continuous map from `[0, 1] × Q` to
the total space of `E` that is `f` at the time `0` and `f'` at the time `1` and commutes with
the actions of `Γ` at every time, together with the continuous map from the cylinder
`[0, 1] × Y` to `B` that it induces on the quotients. -/
def ClassifyingHomotopy {E : PrincipalBundleB Γ B} {Q : PrincipalBundleB Γ Y}
    (f f' : ClassifyingMap E Q) : Type v :=
  {h : C(unitInterval × Q.TotalSpace, E.TotalSpace) × C(unitInterval × Y, B) //
    (∀ q : Q.TotalSpace, h.1 (0, q) = f.toMap q) ∧ (∀ q : Q.TotalSpace, h.1 (1, q) = f'.toMap q) ∧
      (∀ (g : Γᵐᵒᵖ) (t : unitInterval) (q : Q.TotalSpace), h.1 (t, g • q) = g • h.1 (t, q)) ∧
      ∀ (t : unitInterval) (q : Q.TotalSpace), E.proj (h.1 (t, q)) = h.2 (t, Q.proj q)}

/-- The map of the cylinder over the base that a homotopy of classifying maps induces on the
quotients. -/
def ClassifyingHomotopy.base {E : PrincipalBundleB Γ B} {Q : PrincipalBundleB Γ Y}
    {f f' : ClassifyingMap E Q} (h : ClassifyingHomotopy f f') : C(unitInterval × Y, B) :=
  h.1.2

/-- A principal bundle over a paracompact normal space has a classifying map to every principal
bundle with contractible total space. -/
theorem ClassifyingMap.nonempty [NormalSpace Y] [ParacompactSpace Y] (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] (Q : PrincipalBundleB Γ Y) :
    Nonempty (ClassifyingMap E Q) := by
  obtain ⟨f, hf⟩ := Q.exists_continuousMap_smul E
  obtain ⟨fb, hfb⟩ := Q.exists_continuousMap_proj_eq E (T := PUnit.{1})
    (f.comp ContinuousMap.snd) fun g _ q => hf g q
  exact ⟨⟨(f, fb.comp ((ContinuousMap.const Y PUnit.unit).prodMk (ContinuousMap.id Y))), hf,
    fun q => hfb PUnit.unit q⟩⟩

/-- Two classifying maps of a principal bundle over a paracompact normal space, to a principal
bundle with contractible total space, are joined by a homotopy of classifying maps. -/
theorem ClassifyingHomotopy.nonempty [NormalSpace Y] [ParacompactSpace Y]
    {E : PrincipalBundleB Γ B} [ContractibleSpace E.TotalSpace] {Q : PrincipalBundleB Γ Y}
    (f f' : ClassifyingMap E Q) : Nonempty (ClassifyingHomotopy f f') := by
  obtain ⟨h, h0, h1, hg⟩ := Q.exists_homotopy_smul E f.toMap f'.toMap f.2.1 f'.2.1
  obtain ⟨hb, hhb⟩ := Q.exists_continuousMap_proj_eq E h hg
  exact ⟨⟨(h, hb), h0, h1, hg, hhb⟩⟩

end Maps

variable {d : ℕ}

/-- The space of the complex functions `l` of a classifying map `f` of the principal bundle `Q`
over the closed oriented manifold `Y` of dimension `d`, for the principal bundle `E` over `B`,
and of a fundamental cycle `y` of `Y`, such that, for a singular cochain `α` of `B` of degree
`d + 1` with values in the circle group,

* `l f y' = ⟨f̄^*α, a⟩ * l f y` for every classifying map `f` with map of the bases `f̄`, all
  fundamental cycles `y`, `y'` and every singular `(d + 1)`-chain `a` of `Y` with
  `∂a = y' - y`; and
* `l f' y' = ⟨h̄^*α, x⟩ * l f y` for every homotopy `h` of classifying maps from `f` to `f'`,
  with map `h̄` of the cylinder `[0, 1] × Y`, all fundamental cycles `y`, `y'` and every
  singular `(d + 1)`-chain `x` of the cylinder whose boundary is `y'`, placed at the time `1`,
  minus `y`, placed at the time `0`.

Here `⟨φ, z⟩` is the product of the values of a cochain `φ` on the simplices of a chain `z`,
with the coefficients as exponents, and `f̄^*α`, `h̄^*α` are the pull-backs of `α`. -/
def classifyingLine (E : PrincipalBundleB Γ B) (α : singularCochain B (Additive Circle) (d + 1))
    {Y : ClosedOrientedManifold d} (Q : PrincipalBundleB Γ Y.carrier) :
    Submodule ℂ (ClassifyingMap E Q → FundamentalCycle Y → ℂ) where
  carrier := {l |
    (∀ (f : ClassifyingMap E Q) (y y' : FundamentalCycle Y)
        (a : ChainBetween y.chain y'.chain),
        l f y' = (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) f.base α)
          a.chain : ℂ) * l f y) ∧
      ∀ (f f' : ClassifyingMap E Q) (h : ClassifyingHomotopy f f') (y y' : FundamentalCycle Y)
        (x : ChainBetween
          (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
            (ContinuousMap.id Y.carrier)))
          (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
            (ContinuousMap.id Y.carrier)))),
        l f' y' = (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α)
          x.chain : ℂ) * l f y}
  add_mem' := fun hl hl' =>
    ⟨fun f y y' a => (congrArg₂ (· + ·) (hl.1 f y y' a) (hl'.1 f y y' a)).trans
      (mul_add _ _ _).symm,
    fun f f' h y y' x => (congrArg₂ (· + ·) (hl.2 f f' h y y' x) (hl'.2 f f' h y y' x)).trans
      (mul_add _ _ _).symm⟩
  zero_mem' := ⟨fun _ _ _ _ => (mul_zero _).symm, fun _ _ _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' := fun c _ hl =>
    ⟨fun f y y' a => (congrArg (c * ·) (hl.1 f y y' a)).trans (mul_left_comm _ _ _),
    fun f f' h y y' x => (congrArg (c * ·) (hl.2 f f' h y y' x)).trans (mul_left_comm _ _ _)⟩

/-- The value of an element of the space `classifyingLine E α Q` at a classifying map and a
fundamental cycle is its value at any other classifying map and any other fundamental cycle,
times a complex number of modulus one: two classifying maps to a bundle with contractible total
space are joined by a homotopy, and two fundamental cycles, placed on the two ends of the
cylinder, by a chain. -/
theorem exists_classifyingLine_apply_eq (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] (α : singularCochain B (Additive Circle) (d + 1))
    {Y : ClosedOrientedManifold d} (Q : PrincipalBundleB Γ Y.carrier)
    (f₀ f : ClassifyingMap E Q) (y₀ y : FundamentalCycle Y) :
    ∃ c : Circle, ∀ l : classifyingLine E α Q, l.1 f y = (c : ℂ) * l.1 f₀ y₀ := by
  obtain ⟨h⟩ := ClassifyingHomotopy.nonempty f₀ f
  obtain ⟨x⟩ := nonempty_chainBetween_cylinder Y y₀ y
  exact ⟨_, fun l => l.2.2 f₀ f h y₀ y x⟩

/-- The hermitian form of the space `classifyingLine E α Q`, for a bundle `E` with contractible
total space: `⟨l, l'⟩ = conj (l f y) * l' f y`, for a classifying map `f` and a fundamental
cycle `y`.  It does not depend on `f` and `y`, the factors by which the values change being of
modulus one. -/
@[instance_reducible]
def classifyingLineCore (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (α : singularCochain B (Additive Circle) (d + 1)) {Y : ClosedOrientedManifold d}
    (Q : PrincipalBundleB Γ Y.carrier) : InnerProductSpace.Core ℂ (classifyingLine E α Q) where
  inner l l' :=
    conj (l.1 (Classical.choice (ClassifyingMap.nonempty E Q))
        ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩) *
      l'.1 (Classical.choice (ClassifyingMap.nonempty E Q))
        ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
  conj_inner_symm l l' := by
    simp [mul_comm]
  re_inner_nonneg l := by
    change 0 ≤ (conj (l.1 _ _) * l.1 _ _).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  add_left l l' l'' := by
    change conj (l.1 _ _ + l'.1 _ _) * _ = _
    rw [map_add, add_mul]
  smul_left l l' c := by
    change conj (c * l.1 _ _) * _ = _
    rw [map_mul, mul_assoc]
  definite l h := by
    have h0 : l.1 (Classical.choice (ClassifyingMap.nonempty E Q))
        ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ = 0 := by
      have h' : conj (l.1 (Classical.choice (ClassifyingMap.nonempty E Q))
            ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩) *
          l.1 (Classical.choice (ClassifyingMap.nonempty E Q))
            ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ = 0 := h
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h'
      exact h'
    refine Subtype.ext (funext fun f => funext fun y => ?_)
    obtain ⟨c, hc⟩ := exists_classifyingLine_apply_eq E α Q
      (Classical.choice (ClassifyingMap.nonempty E Q)) f
      ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ y
    rw [hc l, h0, mul_zero]
    rfl

end PrincipalBundleB

/-- The **metrized line `L_Q`** of a principal `Γ`-bundle `Q` over a closed oriented manifold
`Y` of dimension `d`, for a universal principal `Γ`-bundle `E` over a space `B`, that is, a
principal `Γ`-bundle whose total space is contractible, and a singular cocycle `α` of `B` of
degree `d + 1` with values in the circle group: a hermitian vector space, of dimension one.

A classifying map of `Q` is a map of `Γ`-bundles `f` from `Q` to `E`, a continuous map of the
total spaces that commutes with the actions of `Γ`, with the map `f̄` from `Y` to `B` that it
induces on the quotients (`FiniteGauge.PrincipalBundleB.ClassifyingMap`).  A morphism from `f`
to `f'` is given by a homotopy `h` from `f` to `f'`, a map from `[0, 1] × Q` to the total space
of `E` that commutes with the actions of `Γ` at every time, with the map `h̄` from the cylinder
`[0, 1] × Y` to `B` that it induces on the quotients
(`FiniteGauge.PrincipalBundleB.ClassifyingHomotopy`).  The elements of `L_Q` are the complex
functions `l` of a classifying map `f` and of a fundamental cycle `y` of `Y`, a singular
`d`-cycle that represents the fundamental class, such that

* `l f y' = ⟨f̄^*α, a⟩ * l f y` for every singular `(d + 1)`-chain `a` of `Y` with
  `y' = y + ∂a`: for a fixed `f` the function `l f` of the cycles is an element of the
  integration line of the pull-back `f̄^*α` of the cocycle to `Y`;
* `l f' y' = ⟨h̄^*α, x⟩ * l f y` for every homotopy `h` from `f` to `f'` and every singular
  `(d + 1)`-chain `x` of the cylinder whose boundary is `y'`, placed at the time `1`, minus
  `y`, placed at the time `0`: the integral of `h̄^*α` over the cylinder, as a map from the
  integration line of `f̄^*α` to that of `f̄'^*α`, carries `l f` to `l f'`, so that `l` is an
  invariant section of the integration lines over the classifying maps.

Here `⟨φ, z⟩` is the product of the values of a cochain `φ` on the simplices of a chain `z`,
with the coefficients as exponents.  The chains of the cylinder that represent its fundamental
class relative to the boundary and have the boundary `y'` minus `y` are among the chains `x`,
and the phase `⟨h̄^*α, x⟩` is the same for all chains `x` with this boundary and for all
homotopies from `f` to `f'`, in particular for homotopic ones; so the second condition is one
condition for every morphism of the groupoid of the classifying maps.  The inner product is
`⟨l, l'⟩ = conj (l f y) * l' f y`, the same for all `f` and `y`.

See more: freed-quinn-finite-gauge-group p.5
See more: freed-quinn-finite-gauge-group p.6
Convention: universal bundle: principal bundle with contractible total space; bundles and maps are topological; `Γ` may be infinite; `⟨α, a⟩` is `e^{2πi α(a)}`; sections over cycles and over classifying maps form one space of functions of both, with a law for each homotopy and each chain with that boundary. -/
def metrizedLine {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {d : ℕ}
    (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (α : singularCochain B (Additive Circle) (d + 1))
    (_hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    {Y : ClosedOrientedManifold d} (Q : PrincipalBundleB Γ Y.carrier) : HermitianSpace.{v} :=
  @HermitianSpace.mk (PrincipalBundleB.classifyingLine E α Q)
    (PrincipalBundleB.classifyingLineCore E α Q).toNormedAddCommGroup
    (InnerProductSpace.ofCore (PrincipalBundleB.classifyingLineCore E α Q).toCore)

/-- An element of the metrized line of a bundle is a function of a classifying map and of a
fundamental cycle. -/
instance metrizedLine.instCoeFun {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {d : ℕ}
    {E : PrincipalBundleB Γ B} [ContractibleSpace E.TotalSpace]
    {α : singularCochain B (Additive Circle) (d + 1)}
    {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}
    {Y : ClosedOrientedManifold d} {Q : PrincipalBundleB Γ Y.carrier} :
    CoeFun (metrizedLine E α hα Q)
      fun _ => PrincipalBundleB.ClassifyingMap E Q → FundamentalCycle Y → ℂ :=
  ⟨fun l => Subtype.val (p := fun t => t ∈ PrincipalBundleB.classifyingLine E α Q) l⟩

end FiniteGauge
