/-
The hermitian lines of a group cocycle, built from choices of points in the fibres, are the lines
built from classifying maps into a universal bundle.
-/
import Canon.Lemmas.FiniteGauge.BundleLineFunctor
import Canon.Lemmas.FiniteGauge.MetrizedLine
import Canon.Lemmas.FiniteGauge.PullbackPoints

/-!
# The line of a bundle from a universal bundle

Freed and Quinn fix a universal principal `Γ`-bundle `E` over `B` and a singular cocycle `α` of
`B` of degree `d + 1` with values in `ℝ/ℤ`.  Their line of a principal `Γ`-bundle `Q` over a closed
oriented manifold `Y` of dimension `d` consists of the invariant sections, over the category of
the classifying maps `f : Q ⟶ E`, of the integration lines of the pulled back cocycles; this is
`FiniteGauge.metrizedLine E α hα Q`.  The line bundle `FiniteGauge.lineBundle` and its form
`FiniteGauge.bundleLineFunctor` in every dimension have a group cocycle `ω` in place of `α` and
choices of a point in every fibre of `Q` in place of classifying maps.

The two are the same whenever `α` represents the class of `ω`: a choice `T` of a point in every
fibre of `E` turns `ω` into a cocycle `E.transportCochain T ω` of `B`, and for every singular
cochain `β` with `α = E.transportCochain T ω + δβ` there is a unitary isomorphism of the two lines,
natural in `Q`.  It multiplies the value at a classifying map `f` and a fundamental cycle `y` by the
inverse of `⟨f^*β, y⟩`, and reads a classifying map as the choice of points which it induces.

## Main results

* `Checks.GaugeTheory.chainPhase_homotopy_eq`: the integral of the cocycle over a homotopy of
  classifying maps is the phase of the prism between the two induced choices of points.
* `Checks.GaugeTheory.lineEquiv_apply`: the values of the isomorphism of the two lines.
* `Checks.GaugeTheory.universalLineBundleIso`: the isomorphism of the two hermitian line bundles
  over the groupoid of the principal bundles, in every dimension.
* `Checks.GaugeTheory.lineBundleIso`: the same for `FiniteGauge.lineBundle`, on a surface.
-/

universe v

open AlgebraicTopology BordismB FiniteGauge FiniteGauge.PrincipalBundleB groupCohomology

noncomputable section

namespace Checks.GaugeTheory

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}

section Points

variable {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundleB Γ Y}

/-- The choice `S` of a point in every fibre of `Q` is the one that the classifying map `f`
induces from the choice `T` of a point in every fibre of the universal bundle: `f` carries the
point of `S` over `y` to the point of `T` over the image of `y`. -/
def IsInduced (T : ∀ b, E.proj ⁻¹' {b}) (f : ClassifyingMap E Q) (S : ∀ y, Q.proj ⁻¹' {y}) :
    Prop :=
  ∀ y, f.toMap (S y) = T (f.base y)

/-- Every classifying map induces a choice of a point in every fibre. -/
theorem exists_isInduced (T : ∀ b, E.proj ⁻¹' {b}) (f : ClassifyingMap E Q) :
    ∃ S, IsInduced T f S :=
  exists_section_map E Q f.base (F := f.toMap) f.map_smul f.proj_toMap T

/-- The choice that a classifying map induces is unique. -/
theorem IsInduced.unique {T : ∀ b, E.proj ⁻¹' {b}} {f : ClassifyingMap E Q}
    {S S' : ∀ y, Q.proj ⁻¹' {y}} (hS : IsInduced T f S) (hS' : IsInduced T f S') : S = S' := by
  have h : ∀ y, Q.gaugeDiff S S' y = 1 := fun y =>
    (gaugeDiff_eq_of_map E Q f.base (F := f.toMap) f.map_smul T T S S' y (hS y) (hS' y)).trans
      (E.gaugeDiff_self T _)
  refine funext fun y => Subtype.ext ?_
  rw [← Q.op_gaugeDiff_smul S S' y, h y, MulOpposite.op_one, one_smul]

/-- For the choice of points that a classifying map induces, the singular cochain of a group
cochain `ω` on `Y` is the pull-back of the singular cochain of `ω` on the base of the universal
bundle. -/
theorem IsInduced.transportCochain_eq {T : ∀ b, E.proj ⁻¹' {b}} {f : ClassifyingMap E Q}
    {S : ∀ y, Q.proj ⁻¹' {y}} (hS : IsInduced T f S) {n : ℕ} (ω : (Fin n → Γ) → Circle) :
    Q.transportCochain S ω =
      singularCochainMap ℤ (Additive Circle) n f.base (E.transportCochain T ω) :=
  transportCochain_eq_singularCochainMap E Q f.base f.toMap.continuous f.map_smul f.proj_toMap T S
    hS ω

end Points

section Homotopy

variable {d : ℕ} {Y : ClosedOrientedManifold d} {Q : PrincipalBundleB Γ Y.carrier}

/-- **The integral of the cocycle over a homotopy of classifying maps.**  Let `h` be a homotopy
from the classifying map `f` to `f'`, let `S` and `S'` be the choices of points that they induce,
and let `x` be a chain of the cylinder from the fundamental cycle `y` at the bottom to `y'` at the
top.  The value on `x` of the cocycle pulled back along `h` is the value on `y'` of the cochain of
the prisms between `S` and `S'`, times the value of the cocycle of `S` on the image of `x` in
`Y`. -/
theorem chainPhase_homotopy_eq {ω : (Fin (d + 1) → Γ) → Circle}
    (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) {T : ∀ b, E.proj ⁻¹' {b}}
    {f f' : ClassifyingMap E Q} {S S' : ∀ y, Q.proj ⁻¹' {y}} (hS : IsInduced T f S)
    (hS' : IsInduced T f' S') (h : ClassifyingHomotopy f f') (y y' : FundamentalCycle Y)
    (x : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base (E.transportCochain T ω))
        x.chain =
      chainPhase ((Q.toPathTransport S).prism ω (Q.gaugeDiff S S')) y'.chain *
        chainPhase (Q.transportCochain S ω)
          (singularChainPush (d + 1) ContinuousMap.snd x.chain) := by
  let pr : C(unitInterval × Y.carrier, Y.carrier) := ContinuousMap.snd
  let P : PrincipalBundleB Γ (unitInterval × Y.carrier) := Q.pullback pr
  let F : {p : (unitInterval × Y.carrier) × Q.TotalSpace // pr p.1 = Q.proj p.2} → E.TotalSpace :=
    fun p => h.toMap (p.1.1.1, p.1.2)
  have hF : Continuous F := h.toMap.continuous.comp (by fun_prop)
  have hFΓ : ∀ (g : Γᵐᵒᵖ) (p : P.TotalSpace), F (g • p) = g • F p := fun g p => h.map_smul g _ _
  have hFp : ∀ p : P.TotalSpace, E.proj (F p) = h.base (P.proj p) := fun p =>
    (h.proj_toMap _ _).trans (congrArg (fun z => h.base (p.1.1.1, z)) p.2.symm)
  obtain ⟨R, hR⟩ := exists_section_map E P h.base hFΓ hFp T
  have e1 : chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base
      (E.transportCochain T ω)) x.chain = chainPhase (P.transportCochain R ω) x.chain := by
    rw [transportCochain_eq_singularCochainMap E P h.base hF hFΓ hFp T R hR ω]
  have e2 := P.chainPhase_prism_boundary hω (Q.pullbackPoints pr S) R x.chain
  have e3 : chainPhase (P.transportCochain (Q.pullbackPoints pr S) ω) x.chain =
      chainPhase (Q.transportCochain S ω) (singularChainPush (d + 1) pr x.chain) := by
    rw [transportCochain_eq_cochain, transportCochain_eq_cochain, toPathTransport_pullbackPoints,
      PathTransport.cochain_comap]
    exact (chainPhase_singularChainPush pr _ _).symm
  have e4 : ∀ (t : unitInterval) (g : ClassifyingMap E Q) (S₁ : ∀ y, Q.proj ⁻¹' {y}),
      IsInduced T g S₁ → (∀ q, h.toMap (t, q) = g.toMap q) → ∀ u : singularChain Y.carrier d,
      chainPhase ((P.toPathTransport (Q.pullbackPoints pr S)).prism ω
          (P.gaugeDiff (Q.pullbackPoints pr S) R))
        (singularChainPush d ((ContinuousMap.const Y.carrier t).prodMk
          (ContinuousMap.id Y.carrier)) u) =
        chainPhase ((Q.toPathTransport S).prism ω (Q.gaugeDiff S S₁)) u := by
    intro t g S₁ hg hgt u
    have hRp : ∀ y, (R (t, y)).1.1.1 = (t, y) := fun y => (R (t, y)).2
    let S₂ : ∀ y, Q.proj ⁻¹' {y} := fun y =>
      ⟨(R (t, y)).1.1.2, ((R (t, y)).1.2.symm.trans (congrArg pr (hRp y)) :)⟩
    have hS₂ : S₂ = S₁ := IsInduced.unique (T := T) (f := g) (fun y => by
      have hb : h.base (t, y) = g.base y := by
        obtain ⟨q, rfl⟩ := Q.isQuotientCoveringMap.surjective y
        rw [← h.proj_toMap, hgt, g.proj_toMap]
      refine (hgt _).symm.trans (Eq.trans ?_
        ((hR (t, y)).trans (congrArg (fun b => (T b : E.TotalSpace)) hb)))
      exact congrArg (fun z => h.toMap (z, (R (t, y)).1.1.2)) (congrArg Prod.fst (hRp y)).symm) hg
    rw [chainPhase_singularChainPush, ← hS₂]
    congr 1
    funext σ
    refine (PathTransport.prism_comap (τ := P.toPathTransport (Q.pullbackPoints pr S)) _ ω
      (Q.gaugeDiff S S₂) _ σ fun k => ?_).symm.trans ?_
    · exact (gaugeDiff_eq_of_map Q P pr (F := fun p => p.1.2) (fun _ _ => rfl) S S₂
        (Q.pullbackPoints pr S) R
        (t, SingularSimplex.toMap σ (stdSimplex.vertex k)) rfl rfl).symm
    · rw [toPathTransport_pullbackPoints]
      rfl
  have e5 : singularChainBoundary (unitInterval × Y.carrier) (d + 1) x.chain =
      singularChainPush d ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y'.chain -
        singularChainPush d ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y.chain := x.boundary_eq
  rw [e5, chainPhase_sub_right, e4 1 f' S' hS' h.map_one, e4 0 f S hS h.map_zero,
    Q.chainPhase_prism_self hω S y.isFundamentalCycle.boundary_eq_zero, div_one, e3,
    eq_div_iff_mul_eq'] at e2
  rw [e1, ← e2, mul_comm]

end Homotopy

section Comparison

variable [ContractibleSpace E.TotalSpace] {d : ℕ} {Y : ClosedOrientedManifold d}
  {Q : PrincipalBundleB Γ Y.carrier} {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}
  {ω : (Fin (d + 1) → Γ) → Circle} (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) d)
  (hβ : α = E.transportCochain T ω + singularCoboundary ℤ B (Additive Circle) d β)

include hω hβ in
/-- The values of an element of the line at two classifying maps `f`, `f'` and two fundamental
cycles `y`, `y'`, each divided by the value of `β`, differ by the factor by which the values of an
element of the line of the group cocycle differ at the induced choices of points. -/
theorem exists_chain_apply_eq {f f' : ClassifyingMap E Q}
    {S S' : ∀ y, Q.proj ⁻¹' {y}} (hS : IsInduced T f S) (hS' : IsInduced T f' S')
    (y y' : FundamentalCycle Y) :
    ∃ a : singularChain Y.carrier (d + 1),
      y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
        (singularChainBoundary Y.carrier (d + 1) a) ∧
      ∀ l : metrizedLine E α hα Q,
        (chainPhase (singularCochainMap ℤ (Additive Circle) d f'.base β) y'.chain : ℂ)⁻¹ *
            l f' y' =
          (chainPhase ((Q.toPathTransport S).prism ω (Q.gaugeDiff S S')) y'.chain : ℂ) *
            ((chainPhase (Q.transportCochain S ω) a : ℂ) *
              ((chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain : ℂ)⁻¹ *
                l f y)) := by
  obtain ⟨h⟩ := ClassifyingHomotopy.nonempty f f'
  obtain ⟨x⟩ := nonempty_chainBetween_cylinder Y y y'
  have e5 : singularChainBoundary (unitInterval × Y.carrier) (d + 1) x.chain =
      singularChainPush d ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y'.chain -
        singularChainPush d ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y.chain := x.boundary_eq
  refine ⟨singularChainPush (d + 1) ContinuousMap.snd x.chain, ?_, fun l => ?_⟩
  · have h1 := singularChainBoundary_singularChainPush (d + 1)
      (ContinuousMap.snd : C(unitInterval × Y.carrier, Y.carrier)) x.chain
    refine Eq.trans ?_ (congrArg (HAdd.hAdd (β := singularChain Y.carrier d) y.chain) h1.symm)
    change _ = y.chain + singularChainPush d ContinuousMap.snd
      (singularChainBoundary (unitInterval × Y.carrier) (d + 1) x.chain)
    rw [e5, map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
    change _ = y.chain + (singularChainPush d (ContinuousMap.id Y.carrier) y'.chain -
      singularChainPush d (ContinuousMap.id Y.carrier) y.chain)
    rw [singularChainPush_id', singularChainPush_id', add_sub_cancel]
  · have e1 := chainPhase_homotopy_eq hω hS hS' h y y' x
    have e2 : chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base
        (singularCoboundary ℤ B (Additive Circle) d β)) x.chain =
        chainPhase (singularCochainMap ℤ (Additive Circle) d f'.base β) y'.chain /
          chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain := by
      rw [singularCochainMap_singularCoboundary, chainPhase_singularCoboundary, e5,
        chainPhase_sub_right]
      simp only [chainPhase_singularCochainMap, ← singularChainPush_comp]
      rw [show h.base.comp ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) = f'.base from ContinuousMap.ext h.base_one,
        show h.base.comp ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) = f.base from ContinuousMap.ext h.base_zero]
    have e3 : chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α) x.chain =
        chainPhase ((Q.toPathTransport S).prism ω (Q.gaugeDiff S S')) y'.chain *
          chainPhase (Q.transportCochain S ω)
            (singularChainPush (d + 1) ContinuousMap.snd x.chain) *
          (chainPhase (singularCochainMap ℤ (Additive Circle) d f'.base β) y'.chain /
            chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain) := by
      rw [hβ, map_add, chainPhase_add_left, e1, e2]
    rw [metrizedLine.apply_eq_of_homotopy l h x, e3]
    simp only [Circle.coe_mul, Circle.coe_div]
    have h1 := Circle.coe_ne_zero (chainPhase (singularCochainMap ℤ (Additive Circle) d f'.base β)
      y'.chain)
    field_simp

variable (Q hα) in
/-- The isomorphism from the line of the cocycle `α` of the base of the universal bundle to the
line of the group cocycle `ω`.  It is fixed by one classifying map, which exists, and has the same
description at all of them (`Checks.GaugeTheory.lineEquiv_apply`). -/
def lineEquiv : metrizedLine E α hα Q ≃ₗ[ℂ] nerveBundleLine ω hω Q :=
  let f₀ : ClassifyingMap E Q := Classical.choice (ClassifyingMap.nonempty E Q)
  let y₀ : FundamentalCycle Y := ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
  (metrizedLine.evalEquiv f₀ y₀).trans ((LinearEquiv.smulOfNeZero ℂ ℂ
    (chainPhase (singularCochainMap ℤ (Additive Circle) d f₀.base β) y₀.chain : ℂ)⁻¹
      (inv_ne_zero (Circle.coe_ne_zero _))).trans
    (nerveBundleLine.evalEquiv (exists_isInduced T f₀).choose y₀).symm)

include hβ in
/-- **The isomorphism of the two lines.**  At every classifying map `f`, with the choice `S` of
points that it induces, and at every fundamental cycle `y`, the image of `l` has the value
`⟨f^*β, y⟩⁻¹ * l f y`. -/
theorem lineEquiv_apply (l : metrizedLine E α hα Q) {f : ClassifyingMap E Q}
    {S : ∀ y, Q.proj ⁻¹' {y}} (hS : IsInduced T f S) (y : FundamentalCycle Y) :
    lineEquiv Q hα hω T β l S y =
      (chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain : ℂ)⁻¹ * l f y := by
  let f₀ : ClassifyingMap E Q := Classical.choice (ClassifyingMap.nonempty E Q)
  let y₀ : FundamentalCycle Y := ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
  let S₀ := (exists_isInduced T f₀).choose
  have hS₀ : IsInduced T f₀ S₀ := (exists_isInduced T f₀).choose_spec
  obtain ⟨a, ha, h⟩ := exists_chain_apply_eq (hα := hα) hω T β hβ hS₀ hS y₀ y
  rw [h l, nerveBundleLine.apply_points _ S₀ S y, nerveBundleLine.apply_eq_of_chain_eq _ S₀ ha]
  congr 2
  exact (nerveBundleLine.evalEquiv (α := ω) (hα := hω) S₀ y₀).apply_symm_apply _

include hβ in
/-- The isomorphism of the two lines is unitary. -/
theorem norm_lineEquiv (l : metrizedLine E α hα Q) : ‖lineEquiv Q hα hω T β l‖ = ‖l‖ := by
  obtain ⟨f⟩ := ClassifyingMap.nonempty E Q
  obtain ⟨S, hS⟩ := exists_isInduced T f
  let y₀ : FundamentalCycle Y := ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
  rw [nerveBundleLine.norm_eq _ S y₀, lineEquiv_apply hω T β hβ l hS, norm_mul, norm_inv,
    Circle.norm_coe, inv_one, one_mul, metrizedLine.norm_eq l f y₀]

end Comparison

section Functor

open CategoryTheory

variable {Y : Type} [TopologicalSpace Y] {P Q R : PrincipalBundleB Γ Y}

/-- A morphism of bundles followed by a classifying map of the target is a classifying map of
the source. -/
def precomp (φ : P ⟶ Q) (f : ClassifyingMap E Q) : ClassifyingMap E P :=
  ⟨(f.toMap.comp ⟨φ.toFun, φ.continuous_toFun⟩, f.base),
    fun g p => (congrArg f.toMap (φ.map_smul' g p)).trans (f.map_smul g _),
    fun p => (f.proj_toMap _).trans (congrArg f.base (φ.proj_toFun p))⟩

/-- A homotopy of classifying maps composed with a morphism of bundles. -/
def precompHomotopy (φ : P ⟶ Q) {f f' : ClassifyingMap E Q} (h : ClassifyingHomotopy f f') :
    ClassifyingHomotopy (precomp φ f) (precomp φ f') :=
  ⟨(h.toMap.comp ((ContinuousMap.id unitInterval).prodMap ⟨φ.toFun, φ.continuous_toFun⟩), h.base),
    fun _ => h.map_zero _, fun _ => h.map_one _,
    fun g t p => (congrArg (fun q => h.toMap (t, q)) (φ.map_smul' g p)).trans (h.map_smul g t _),
    fun t p => (h.proj_toMap t _).trans (congrArg (fun y => h.base (t, y)) (φ.proj_toFun p))⟩

variable [ContractibleSpace E.TotalSpace] {d : ℕ} {Y : ClosedOrientedManifold d}
  {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}
  {P Q R : PrincipalBundleB Γ Y.carrier}

/-- The linear map of lines that a morphism `φ : P ⟶ Q` of principal bundles induces: a
classifying map `f` of `Q` gives the classifying map `f ∘ φ` of `P`, and `l` is sent to
`(f, y) ↦ l (f ∘ φ) y`. -/
def universalLineMap (φ : P ⟶ Q) : metrizedLine E α hα P →ₗ[ℂ] metrizedLine E α hα Q where
  toFun l := metrizedLine.mk (fun f y => l (precomp φ f) y)
    (fun f _ _ a => metrizedLine.apply_eq l (precomp φ f) a)
    (fun _ _ h _ _ x => metrizedLine.apply_eq_of_homotopy l (precompHomotopy φ h) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear map of lines of a morphism of principal bundles is a unitary isomorphism. -/
def universalLineIsometry (φ : P ⟶ Q) : metrizedLine E α hα P ≃ₗᵢ[ℂ] metrizedLine E α hα Q :=
  ⟨LinearEquiv.ofLinearMap (universalLineMap φ) (universalLineMap (inv φ))
      (LinearMap.ext fun l => metrizedLine.ext fun f y => by
        have h : precomp (inv φ) (precomp φ f) = f := ClassifyingMap.ext_toMap fun q =>
          congrArg (fun χ : Q ⟶ Q => f.toMap (χ.toFun q)) (IsIso.inv_hom_id φ)
        exact congrArg (fun g => l g y) h)
      (LinearMap.ext fun l => metrizedLine.ext fun f y => by
        have h : precomp φ (precomp (inv φ) f) = f := ClassifyingMap.ext_toMap fun q =>
          congrArg (fun χ : P ⟶ P => f.toMap (χ.toFun q)) (IsIso.hom_inv_id φ)
        exact congrArg (fun g => l g y) h),
    fun l => by
      obtain ⟨f⟩ := ClassifyingMap.nonempty E Q
      let y₀ : FundamentalCycle Y := ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
      exact (metrizedLine.norm_eq _ f y₀).trans (metrizedLine.norm_eq l (precomp φ f) y₀).symm⟩

/-- The hermitian line bundle of a singular cocycle `α` on the base of a universal bundle `E`, over
the groupoid of the principal bundles on `Y`: it sends a bundle to its line and a morphism of
bundles to the induced unitary isomorphism. -/
def universalLineBundle (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (α : singularCochain B (Additive Circle) (d + 1))
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0) (Y : ClosedOrientedManifold d) :
    PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{v} where
  obj Q := metrizedLine E α hα Q
  map φ := universalLineIsometry φ
  map_id _ := LinearIsometryEquiv.ext fun _ => metrizedLine.ext fun _ _ => rfl
  map_comp _ _ := LinearIsometryEquiv.ext fun _ => metrizedLine.ext fun _ _ => rfl

variable {ω : (Fin (d + 1) → Γ) → Circle} (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) d)
  (hβ : α = E.transportCochain T ω + singularCoboundary ℤ B (Additive Circle) d β)

variable (Y hα) in
/-- **The two hermitian line bundles agree.**  If a singular cocycle `α` on the base of a universal
bundle is cohomologous to the cocycle of the group cocycle `ω`, then the line bundle of `α` is
naturally and unitarily isomorphic to the line bundle of `ω`, over the groupoid of all principal
bundles on `Y` and in every dimension. -/
def universalLineBundleIso : universalLineBundle E α hα Y ≅ bundleLineFunctor ω hω Y :=
  NatIso.ofComponents
    (fun Q =>
      let e : metrizedLine E α hα Q ≃ₗᵢ[ℂ] nerveBundleLine ω hω Q :=
        ⟨lineEquiv Q hα hω T β, norm_lineEquiv hω T β hβ⟩
      ⟨e, e.symm, LinearIsometryEquiv.ext e.symm_apply_apply,
        LinearIsometryEquiv.ext e.apply_symm_apply⟩)
    (fun {P Q} φ => LinearIsometryEquiv.ext fun l => by
      obtain ⟨f⟩ := ClassifyingMap.nonempty E Q
      obtain ⟨S, hS⟩ := exists_isInduced T f
      let y₀ : FundamentalCycle Y := ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
      have hS' : IsInduced T (precomp φ f) ((inv φ).mapPoints S) := fun y =>
        (congrArg (fun χ : Q ⟶ Q => f.toMap (χ.toFun (S y))) (IsIso.inv_hom_id φ)).trans (hS y)
      refine (nerveBundleLine.evalEquiv (α := ω) (hα := hω) S y₀).injective ?_
      exact (lineEquiv_apply hω T β hβ (universalLineMap φ l) hS y₀).trans
        (lineEquiv_apply (hα := hα) hω T β hβ l hS' y₀).symm)

end Functor

section Surface

open CategoryTheory

variable [ContractibleSpace E.TotalSpace] {Y : ClosedOrientedManifold 2}
  {α : singularCochain B (Additive Circle) 3}
  (hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0)
  {ω : Γ → Γ → Γ → Circle} (hω : IsMulCocycle₃B ω) (y₀ : FundamentalCycle Y)

/-- On a closed oriented surface the line bundle of a group `3`-cocycle in the form that serves
every dimension is `FiniteGauge.lineBundle`, for each fundamental cycle. -/
def bundleLineFunctorIso :
    bundleLineFunctor (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf Y ≅
      lineBundle ω hω y₀ :=
  NatIso.ofComponents
    (fun Q =>
      let e := nerveBundleLine.lineBundleEquiv hω y₀ Q
      ⟨e, e.symm, LinearIsometryEquiv.ext e.symm_apply_apply,
        LinearIsometryEquiv.ext e.apply_symm_apply⟩)
    (fun _ => rfl)

/-- **The line bundle of a group `3`-cocycle on a surface is the line bundle of a universal
bundle**: if the singular cocycle `α` on the base of a universal bundle is cohomologous to the
cocycle of `ω`, then `FiniteGauge.lineBundle ω hω y₀` is naturally and unitarily isomorphic to the
line bundle of `α`. -/
def lineBundleIso (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) 2)
    (hβ : α = E.transportCochain T (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) +
      singularCoboundary ℤ B (Additive Circle) 2 β) :
    universalLineBundle E α hα Y ≅ lineBundle ω hω y₀ :=
  universalLineBundleIso Y hα hω.isMulCocycleOf T β hβ ≪≫ bundleLineFunctorIso hω y₀

end Surface

end Checks.GaugeTheory
