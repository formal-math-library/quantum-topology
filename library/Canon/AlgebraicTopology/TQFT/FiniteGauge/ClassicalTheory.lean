/-
Classical Dijkgraaf–Witten theory: lines of bundles over closed manifolds, the maps of isomorphisms
of bundles and the maps of bundles over bordisms.
-/
import Canon.Bordism.FundamentalChain
import Canon.Bordism.FundamentalClass
import Canon.FiniteGauge.BundleMap
import Canon.FiniteGauge.MetrizedLine
import Canon.FiniteGauge.Pullback
import Canon.Lemmas.FiniteGauge.ClassicalTheoryPhase
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Classical Dijkgraaf–Witten theory

Let `Γ` be a finite group, `E` a universal principal `Γ`-bundle over `B` and `α` a singular cocycle
of degree `d + 1` of `B` with values in `ℂˣ`.  The classical theory of `(Γ, α)` is defined on
oriented manifolds with principal `Γ`-bundles, in dimension `d + 1`, and has invertible values:

* `DijkgraafWitten.classicalLine E α hα Q`: the line of a bundle `Q` over a closed oriented
  manifold of dimension `d`, the transgression of the cocycle;
* `DijkgraafWitten.classicalLineMap`: the isomorphism of lines of an isomorphism of bundles over
  an orientation-preserving diffeomorphism;
* `DijkgraafWitten.classicalAmplitude E α hα W P`: the linear map of lines of a bundle `P` over a
  bordism `W`.

The values of the cocycle on chains are `FiniteGauge.chainValue`.

These are the parts of the theory.  They are not put together to a functor on the category of the
oriented bordisms with bundles, and the law for bordisms that are glued is not proved.
-/

universe v

open AlgebraicTopology BordismB FiniteGauge FiniteGauge.PrincipalBundleB
open scoped Manifold ContDiff

noncomputable section

namespace DijkgraafWitten

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {d : ℕ}
  (E : PrincipalBundleB Γ B) (α : singularCochain B (Additive ℂˣ) (d + 1))
  (hα : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) α = 0)

/-- **The line `L(N, Q)` of classical Dijkgraaf–Witten theory**: for a principal `Γ`-bundle `Q`
over a closed oriented manifold `Y` of dimension `d`, the space of the complex functions `ψ` of a
classifying map `f` of `Q` (an equivariant map to `E`, covering `f̄ : Y → B`) and a fundamental
cycle `y` of `Y` such that

`ψ f' y' = ⟨h̄^*α, c⟩ * ψ f y`

for every homotopy `h` through classifying maps from `f` to `f'`, covering `h̄ : [0, 1] × Y → B`,
and every chain `c` of the cylinder with boundary `y'` at the time `1` minus `y` at the time `0`.
It has dimension one (`classicalLine.finrank_eq_one`).  The lines are only a part of the theory that
the cited page defines: its values on closed manifolds.

See more: schommer-pries-invertible-tft p.8
Convention: the theory's dimension is `d + 1`; universal bundle: principal bundle with contractible total space; `Γ` any discrete group (source: finite); `ω` enters by a cocycle `α` with values in `ℂˣ`; bundles and maps are topological; the unit interval is the first factor of the cylinder. -/
def classicalLine [ContractibleSpace E.TotalSpace]
    (_hα : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) α = 0)
    {Y : ClosedOrientedManifold d} (Q : PrincipalBundleB Γ Y.carrier) :
    Submodule ℂ (ClassifyingMap E Q → FundamentalCycle Y → ℂ) where
  carrier := {ψ | ∀ (f f' : ClassifyingMap E Q) (h : ClassifyingHomotopy f f')
    (y y' : FundamentalCycle Y)
    (c : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))),
    ψ f' y' =
      Units.val (chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) h.base α) c.chain) * ψ f y}
  add_mem' := fun hl hl' f f' h y y' c =>
    (congrArg₂ (· + ·) (hl f f' h y y' c) (hl' f f' h y y' c)).trans (mul_add _ _ _).symm
  zero_mem' := fun _ _ _ _ _ _ => (mul_zero _).symm
  smul_mem' := fun k _ hl f f' h y y' c =>
    (congrArg (k * ·) (hl f f' h y y' c)).trans (mul_left_comm _ _ _)

variable [ContractibleSpace E.TotalSpace]

namespace classicalLine

variable {E α hα} {Y : ClosedOrientedManifold d} {Q : PrincipalBundleB Γ Y.carrier}

/-- An element of the line is determined by one value, and every value is taken. -/
theorem bijective_eval (f : ClassifyingMap E Q) (y : FundamentalCycle Y) :
    Function.Bijective fun ψ : classicalLine E α hα Q => ψ.1 f y := by
  refine ⟨fun ψ ψ' e => Subtype.ext (funext fun f' => funext fun y' => ?_), fun z => ?_⟩
  · obtain ⟨h⟩ := ClassifyingHomotopy.nonempty f f'
    obtain ⟨c⟩ := nonempty_chainBetween_cylinder Y y y'
    rw [ψ.2 f f' h y y' c, ψ'.2 f f' h y y' c, show ψ.1 f y = ψ'.1 f y from e]
  · have H : ∀ f' : ClassifyingMap E Q, ClassifyingHomotopy f f' := fun f' =>
      Classical.choice (ClassifyingHomotopy.nonempty f f')
    have X := fun y' : FundamentalCycle Y =>
      Classical.choice (nonempty_chainBetween_cylinder Y y y')
    let w : ClassifyingMap E Q → FundamentalCycle Y → ℂˣ := fun f' y' =>
      chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) (H f').base α) (X y').chain
    let l : ClassifyingMap E Q → FundamentalCycle Y → ℂ := fun f' y' => (w f' y' : ℂ)
    have hl : l ∈ classicalLine E α hα Q := fun f₁ f₂ h y₁ y₂ c => by
      change (w f₂ y₂ : ℂ) = _ * (w f₁ y₁ : ℂ)
      rw [← Units.val_mul]
      refine congrArg Units.val ?_
      change chainValue _ _ = _ * chainValue _ _
      rw [ClassifyingHomotopy.chainValue_base_trans hα (H f₁) h (H f₂) (X y₁) c (X y₂), mul_comm]
    refine ⟨(z / l f y) • ⟨l, hl⟩, ?_⟩
    change z / l f y * l f y = z
    rw [div_mul_cancel₀ z (w f y).ne_zero]

/-- Evaluation at a classifying map and a fundamental cycle identifies the line with `ℂ`. -/
def evalEquiv (f : ClassifyingMap E Q) (y : FundamentalCycle Y) :
    classicalLine E α hα Q ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := fun ψ => ψ.1 f y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (bijective_eval f y)

/-- The line of a bundle has dimension one. -/
theorem finrank_eq_one : Module.finrank ℂ (classicalLine E α hα Q) = 1 := by
  obtain ⟨f⟩ := ClassifyingMap.nonempty E Q
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  rw [(evalEquiv (α := α) (hα := hα) f y).finrank_eq, Module.finrank_self]

end classicalLine

variable {Y₁ Y₂ : ClosedOrientedManifold d} {Q₁ : PrincipalBundleB Γ Y₁.carrier}
  {Q₂ : PrincipalBundleB Γ Y₂.carrier}

/-- **The map `L(φ)` of an isomorphism of bundles** `φ : Q₁ → Q₂` that covers an
orientation-preserving diffeomorphism `φ̄ : Y₁ → Y₂`: it sends `ψ` to the function
`(f, y) ↦ ψ (f ∘ φ) (φ̄⁻¹_* y)` of a classifying map and a fundamental cycle of `Q₂`.  It is an
isomorphism of lines; on automorphisms of a bundle it is multiplication by a scalar, which can
differ from one.  These maps are only a part of the theory that the cited page defines.

See more: schommer-pries-invertible-tft p.8
Convention: an equivariant continuous map of total spaces over a diffeomorphism of the bases is an isomorphism of bundles, so `φ` is given as such a map with the diffeomorphism that it covers. -/
def classicalLineMap (φb : Y₁.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₂.carrier)
    (hφb : Y₁.orientation.Preserves Y₂.orientation φb)
    (φ : ContinuousBundleMap Q₁ Q₂) (hcov : ∀ q, Q₂.proj (φ.toFun q) = φb (Q₁.proj q)) :
    classicalLine E α hα Q₁ →ₗ[ℂ] classicalLine E α hα Q₂ :=
  let cm : ClassifyingMap E Q₂ → ClassifyingMap E Q₁ := fun f =>
    ⟨(f.toMap.comp ⟨φ.toFun, φ.continuous_toFun⟩, f.base.comp ⟨φb, φb.continuous⟩),
      fun g q => (congrArg f.toMap (φ.map_smul' g q)).trans (f.map_smul g _),
      fun q => (f.proj_toMap _).trans (congrArg f.base (hcov q))⟩
  let cy : FundamentalCycle Y₂ → FundamentalCycle Y₁ := fun y =>
    ⟨singularChainPush d ⟨φb.symm, φb.symm.continuous⟩ y.chain,
      y.isFundamentalCycle.push_diffeomorph φb.symm
        (hφb.of_inverse φb.apply_symm_apply (φb.contMDiff.mdifferentiable (by simp))
          (φb.symm.contMDiff.mdifferentiable (by simp)))⟩
  { toFun := fun ψ => ⟨fun f y => ψ.1 (cm f) (cy y), fun f f' h y y' c => by
      set k : C(unitInterval × Y₂.carrier, unitInterval × Y₁.carrier) :=
        (ContinuousMap.id unitInterval).prodMap ⟨φb.symm, φb.symm.continuous⟩
      let h₁ : ClassifyingHomotopy (cm f) (cm f') :=
        ⟨(h.toMap.comp ((ContinuousMap.id unitInterval).prodMap ⟨φ.toFun, φ.continuous_toFun⟩),
            h.base.comp ((ContinuousMap.id unitInterval).prodMap ⟨φb, φb.continuous⟩)),
          fun q => h.map_zero _, fun q => h.map_one _,
          fun g t q => (congrArg (fun p => h.toMap (t, p)) (φ.map_smul' g q)).trans
            (h.map_smul g t _),
          fun t q => (h.proj_toMap t _).trans (congrArg (fun p => h.base (t, p)) (hcov q))⟩
      have hc : singularChainBoundary (unitInterval × Y₁.carrier) (d + 1)
          (singularChainPush (d + 1) k c.chain) =
          (cy y').push ((ContinuousMap.const Y₁.carrier (1 : unitInterval)).prodMk
              (ContinuousMap.id Y₁.carrier)) -
            (cy y).push ((ContinuousMap.const Y₁.carrier (0 : unitInterval)).prodMk
              (ContinuousMap.id Y₁.carrier)) := by
        rw [singularChainBoundary_singularChainPush]
        change singularChainPush d k
          (singularChainBoundary (unitInterval × Y₂.carrier) (d + 1) c.chain) = _
        rw [c.boundary_eq]
        change singularChainPush d k (singularChainPush d _ y'.chain -
            singularChainPush d _ y.chain) =
          singularChainPush d _ (singularChainPush d _ y'.chain) -
            singularChainPush d _ (singularChainPush d _ y.chain)
        simp only [map_sub, ← singularChainPush_comp]
        rfl
      have e : h₁.base.comp k = h.base := ContinuousMap.ext fun p =>
        congrArg (fun q => h.base (p.1, q)) (φb.apply_symm_apply p.2)
      change ψ.1 (cm f') (cy y') = _ * ψ.1 (cm f) (cy y)
      rw [ψ.2 (cm f) (cm f') h₁ (cy y) (cy y') ⟨_, hc⟩]
      simp only [chainValue_singularCochainMap]
      rw [← singularChainPush_comp, e]⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable {Y₀ Y₁' : ClosedOrientedManifold d}

/-- **The map of lines of a bundle over a bordism**: for a principal `Γ`-bundle `P` over an
oriented bordism `W` from `Y₀` to `Y₁`, the linear map `L(Y₀, P|Y₀) → L(Y₁, P|Y₁)` that sends
`ψ₀` to the element `ψ₁` with

`ψ₁ (f|Y₁) y₁ = ⟨f̄^*α, x⟩ * ψ₀ (f|Y₀) y₀`,

for every classifying map `f` of `P`, fundamental cycles `y₀`, `y₁` of the ends and fundamental
chain `x` of `W` with boundary `y₁ - y₀`: no choice matters.  For empty ends it is multiplication by
the characteristic number `⟨[W], ω(P)⟩`.  These maps are only a part of the theory that the cited page
defines: the functor on the bordisms with bundles is not assembled.

See more: schommer-pries-invertible-tft p.8
Convention: bordisms carry collars of their two ends, and the bundle on an end is the pull-back along its inclusion; the map is written with one choice of `f`, `y₀`, `y₁` and `x`, all choices giving the same. -/
def classicalAmplitude (W : BordismB Y₀ Y₁') (P : PrincipalBundleB Γ W.carrier) :
    classicalLine E α hα (P.pullback W.inEnd) →ₗ[ℂ] classicalLine E α hα (P.pullback W.outEnd) :=
  let f : ClassifyingMap E P := Classical.choice (ClassifyingMap.nonempty E P)
  let y₀ : FundamentalCycle Y₀ := Classical.choice (FundamentalCycle.nonempty Y₀)
  let y₁ : FundamentalCycle Y₁' := Classical.choice (FundamentalCycle.nonempty Y₁')
  let hx := W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle y₁.isFundamentalCycle
  let x : W.FundamentalChain y₀ y₁ :=
    { chain := hx.choose
      boundary_eq := hx.choose_spec.2
      isFundamentalCycle := hx.choose_spec.1 }
  (classicalLine.evalEquiv (f.restrict W.outEnd) y₁).symm.toLinearMap ∘ₗ
    (Units.val (chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) f.base α) x.chain) •
      (classicalLine.evalEquiv (f.restrict W.inEnd) y₀).toLinearMap)

end DijkgraafWitten
