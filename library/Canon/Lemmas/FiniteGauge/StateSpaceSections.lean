/-
A state of the twisted gauge theory restricts to an invariant section of the transgression line
bundle of an oriented triangulation.
-/
import Canon.Lemmas.FiniteGauge.StateSpaceThree
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.FiniteGauge.Sections
import Canon.Lemmas.FiniteGauge.TransgressionIndependence
import Canon.StateSum.ManifoldInvariant
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# States and the invariant sections of the transgression line bundle

The state space of a closed oriented surface in the gauge theory with finite gauge group twisted
by a `3`-cocycle `α` has two descriptions in this library.

* `FiniteGauge.StateSpace₃ α hα S`: the functions of a path transport and a fundamental cycle of
  the smooth surface `S` that transform by the prism cochain under gauge transformations and by
  the cochain of the transport under a change of the cycle by a boundary.
* The invariant sections of `FiniteGauge.transgressionLineBundle α hα o`, the line bundle over the
  groupoid of principal bundles given by an oriented triangulation `o` of the surface.

This file compares them.  When the chain `∑ sign Δ • Δ` of the oriented triangulation is a
fundamental cycle of the surface, a state `f` restricts to an invariant section: the element of
the line of a bundle `P` is the function `Sec ↦ f (transport of P relative to Sec) (chain of o)`
of the choices `Sec` of a point in every fibre of `P`.  The restriction is a linear equivalence
when the surface has the homology of a closed surface in the two places where it is used: every
fundamental cycle differs from the chain of the triangulation by a boundary, and every singular
`3`-cycle is a boundary.  These two facts are hypotheses of the results below.

## Main results

* `FiniteGauge.PrincipalBundleB.chainPhase_prism₃_singularChain`: the transgression phase of an
  oriented triangulation is the value of the prism cochain on the chain of the triangulation.
* `FiniteGauge.PrincipalBundleB.exists_toPathTransport_eq`: every path transport is the transport
  of a principal bundle relative to a choice of a point in every fibre.
* `FiniteGauge.PrincipalBundleB.exists_hom_mapPoints_eq`: two bundles with choices of points and
  the same path transport are isomorphic by a morphism that matches the points.
* `FiniteGauge.StateSpace₃.toSections`: the linear map from the states to the invariant sections
  of the transgression line bundle.
* `FiniteGauge.StateSpace₃.toSections_injective`: the map is injective when every fundamental
  cycle differs from the chain of the triangulation by a boundary.
* `FiniteGauge.StateSpace₃.toSections_surjective`: for a group `3`-cocycle the map is surjective
  when, moreover, every singular `3`-cycle of the surface is a boundary.
* `FiniteGauge.StateSpace₃.sectionsEquiv`: the resulting linear equivalence.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

namespace FiniteGauge

variable {G : Type v} [Group G]

namespace PrincipalBundleB

variable {X : Type} [TopologicalSpace X]

/-- The transgression phase between two choices `Sec`, `Sec'` of a point in every fibre of a
principal bundle, for an oriented triangulation `o`, is the value on the chain `∑ sign Δ • Δ`
of `o` of the prism cochain between the path transport relative to `Sec` and its gauge transform
by the elements by which `Sec'` differs from `Sec`. -/
theorem chainPhase_prism₃_singularChain (P : PrincipalBundleB G X) (ω : G → G → G → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) (Sec Sec' : ∀ x, P.proj ⁻¹' {x}) :
    chainPhase ((P.toPathTransport Sec).prism₃ ω (P.gaugeDiff Sec Sec')) o.singularChain =
      P.transgressionPhase ω o Sec Sec' := by
  rw [P.transgressionPhase_eq ω o, chainPhase, TriangulationB.Orientation.singularChain, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.linearCombination_single]

/-- **Every path transport is the transport of a principal bundle.**  On a locally
path-connected and semilocally simply connected space, a path transport `τ` with values in the
group is the transport of a principal bundle relative to a choice of a point in every fibre:
the bundle is the covering attached to `τ`, with the points whose group element is `1`. -/
theorem exists_toPathTransport_eq {Y : Type*} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    (hY : SemilocallySimplyConnected Y) (τ : PathTransport Y G) :
    ∃ (P : PrincipalBundleB G Y) (Sec : ∀ x, P.proj ⁻¹' {x}), P.toPathTransport Sec = τ := by
  let σ : PathTransport Y Gᵐᵒᵖ := τ.map (MulEquiv.inv' G).toMonoidHom
  have hp : IsQuotientCoveringMap (PathTransport.Cover.base : σ.Cover → Y) Gᵐᵒᵖ :=
    PathTransport.Cover.isQuotientCoveringMap_base hY
  let P : PrincipalBundleB G Y := ⟨σ.Cover, PathTransport.Cover.base, hp⟩
  let Sec : ∀ x, P.proj ⁻¹' {x} := fun x => ⟨⟨x, 1⟩, rfl⟩
  refine ⟨P, Sec, PathTransport.ext' fun {x y} γ => ?_⟩
  have h1 : hp.fiberEquivGroup (Sec y)
      (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (Sec x)) = σ.toFun γ := by
    rw [hp.fiberEquivGroup_eq_iff]
    refine (PathTransport.Cover.monodromy_mk hY γ (Sec x)).trans ?_
    change (⟨y, 1 * σ.toFun γ⟩ : σ.Cover) = ⟨y, σ.toFun γ * 1⟩
    rw [one_mul, mul_one]
  change (MulEquiv.inv' G).symm (hp.fiberEquivGroup (Sec y)
    (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (Sec x))) = τ.toFun γ
  rw [h1]
  exact (MulEquiv.inv' G).symm_apply_apply (τ.toFun γ)

/-- Two principal bundles with choices of points that have the same path transport are
isomorphic by a morphism that carries the points of the first to the points of the second. -/
theorem exists_hom_mapPoints_eq {Y : Type*} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    {P Q : PrincipalBundleB G Y} (Sec : ∀ x, P.proj ⁻¹' {x}) (Sec' : ∀ x, Q.proj ⁻¹' {x})
    (h : P.toPathTransport Sec = Q.toPathTransport Sec') : ∃ φ : P ⟶ Q, φ.mapPoints Sec = Sec' := by
  obtain ⟨φ, hφ, hproj, hsmul, hS⟩ :=
    P.isQuotientCoveringMap.exists_isHomeomorph_of_pathTransport_eq Q.isQuotientCoveringMap
      Sec Sec' fun x y γ => (MulEquiv.inv' G).symm.injective
        (congrArg (fun τ : PathTransport Y G => τ.toFun γ) h)
  exact ⟨⟨φ, hφ.continuous, hsmul, hproj⟩, funext fun x => Subtype.ext (hS x)⟩

/-- A morphism of principal bundles followed by its inverse carries a choice of points to
itself. -/
theorem mapPoints_inv_mapPoints {Y : Type*} [TopologicalSpace Y] {P Q : PrincipalBundleB G Y}
    (φ : P ⟶ Q) (Sec : ∀ x, P.proj ⁻¹' {x}) : (inv φ).mapPoints (φ.mapPoints Sec) = Sec :=
  funext fun x => Subtype.ext
    (congrArg (fun ψ : P ⟶ P => ψ.toFun (Sec x)) (IsIso.hom_inv_id φ))

/-- A family of elements of the lines of the principal bundles which the morphisms of bundles
carry into each other has the same value on two bundles with choices of points that have the
same path transport. -/
theorem apply_eq_of_toPathTransport_eq {Y : Type} [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] {ω : G → G → G → Circle} {T : TriangulationB Y}
    {o : T.Orientation 2} (t : ∀ P : PrincipalBundleB G Y, P.transgressionLine ω o)
    (ht : ∀ {P Q : PrincipalBundleB G Y} (φ : P ⟶ Q) (Sec : ∀ x, Q.proj ⁻¹' {x}),
      (t Q).1 Sec = (t P).1 ((inv φ).mapPoints Sec))
    {P Q : PrincipalBundleB G Y} (Sec : ∀ x, P.proj ⁻¹' {x}) (Sec' : ∀ x, Q.proj ⁻¹' {x})
    (h : P.toPathTransport Sec = Q.toPathTransport Sec') : (t P).1 Sec = (t Q).1 Sec' := by
  obtain ⟨φ, rfl⟩ := exists_hom_mapPoints_eq Sec Sec' h
  rw [ht φ, mapPoints_inv_mapPoints]

end PrincipalBundleB

/-- The cochain of a path transport and a group `3`-cocycle has the value `1` on the boundary of
every singular `4`-chain. -/
theorem chainPhase_cochain₃_boundary {X : Type} [TopologicalSpace X] {α : G → G → G → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (τ : PathTransport X G) (b : singularChain X 4) :
    chainPhase (τ.cochain₃ α) (singularChainBoundary X 4 b) = 1 := by
  rw [← chainPhase_singularCoboundary,
    mem_singularCocycles_iff.mp (τ.cochain₃_mem_singularCocycles hα), chainPhase_zero_left]

namespace StateSpace₃

variable {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S : ClosedOrientedManifold 2} {T : TriangulationB S.carrier} {o : T.Orientation 2}

/-- The restriction of a state `f` to a principal bundle `P`, for an oriented triangulation
whose chain is a fundamental cycle: the element `Sec ↦ f (transport of P relative to Sec) y` of
the line of `P`, where `y` is the chain of the triangulation. -/
noncomputable def toLine (ho : Manifold.IsFundamentalCycle S.orientation o.singularChain)
    (f : StateSpace₃ α hα S) (P : PrincipalBundleB G S.carrier) : P.transgressionLine α o :=
  ⟨fun Sec => f (P.toPathTransport Sec) o.singularChain, fun Sec Sec' => by
    change f.1 (P.toPathTransport Sec') o.singularChain =
      (P.transgressionPhase α o Sec Sec' : ℂ) * f.1 (P.toPathTransport Sec) o.singularChain
    rw [P.toPathTransport_eq_gauge Sec Sec', f.2.2.1 _ _ _ ho,
      P.chainPhase_prism₃_singularChain α o]⟩

/-- **A state restricts to an invariant section of the transgression line bundle.**  Let `o` be
an orientation of a triangulation of the surface `S` whose chain `∑ sign Δ • Δ` is a
fundamental cycle of `S`.  The linear map from the state space of `S` to the space of the
invariant sections of the functor `FiniteGauge.transgression α o`, which for a cocycle `α`
underlies the transgression line bundle of `o`, sends a state `f` to the section whose value
at a principal bundle `P` is the function
`Sec ↦ f (transport of P relative to Sec) (chain of o)` of the choices `Sec` of a point in every
fibre of `P`. -/
noncomputable def toSections (ho : Manifold.IsFundamentalCycle S.orientation o.singularChain) :
    StateSpace₃ α hα S →ₗ[ℂ] ModuleCat.sectionsSubmodule (transgression α o) where
  toFun f := ⟨fun P => toLine ho f P,
    (ModuleCat.mem_sectionsSubmodule_iff (transgression α o) _).mpr fun {P Q} φ => by
      refine Subtype.ext (funext fun Sec => ?_)
      change f.1 (P.toPathTransport ((inv φ).mapPoints Sec)) o.singularChain =
        f.1 (Q.toPathTransport Sec) o.singularChain
      rw [PrincipalBundleB.toPathTransport_mapPoints (inv φ) Sec]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The restriction of states to invariant sections is injective** when every fundamental
cycle of the surface differs from the chain of the triangulation by a boundary: a state is
determined by its values on the transports of the principal bundles and on the chain of the
triangulation. -/
theorem toSections_injective (ho : Manifold.IsFundamentalCycle S.orientation o.singularChain)
    (h : ∀ y : singularChain S.carrier 2, Manifold.IsFundamentalCycle S.orientation y →
      ∃ a : singularChain S.carrier 3, y = o.singularChain + singularChainBoundary S.carrier 3 a) :
    Function.Injective (toSections (α := α) (hα := hα) ho) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hS : SemilocallySimplyConnected S.carrier :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S.carrier
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  refine Subtype.ext (funext fun τ => funext fun y => ?_)
  change f.1 τ y = 0
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · obtain ⟨a, rfl⟩ := h y hy
    obtain ⟨P, Sec, rfl⟩ := PrincipalBundleB.exists_toPathTransport_eq hS τ
    have h0 : f.1 (P.toPathTransport Sec) o.singularChain = 0 :=
      congrArg (fun s => (s.1 P).1 Sec) hf
    rw [f.2.2.2 _ _ a ho, h0, mul_zero]
  · exact f.2.1 τ y hy

/-- **Every invariant section of the transgression line bundle comes from a state**, for a
group `3`-cocycle `α`, when every fundamental cycle of the surface differs from the chain of the
triangulation by a boundary and every singular `3`-cycle of the surface is a boundary. -/
theorem toSections_surjective (hα : groupCohomology.IsMulCocycle₃B α)
    (ho : Manifold.IsFundamentalCycle S.orientation o.singularChain)
    (h : ∀ y : singularChain S.carrier 2, Manifold.IsFundamentalCycle S.orientation y →
      ∃ a : singularChain S.carrier 3, y = o.singularChain + singularChainBoundary S.carrier 3 a)
    (h' : ∀ c : singularChain S.carrier 3, singularChainBoundary S.carrier 3 c = 0 →
      ∃ b : singularChain S.carrier 4, c = singularChainBoundary S.carrier 4 b) :
    Function.Surjective (toSections (α := α) (hα := hα) ho) := by
  classical
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hS : SemilocallySimplyConnected S.carrier :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S.carrier
  intro s
  choose! a ha using h
  choose P Sec hP using fun τ : PathTransport S.carrier G =>
    PrincipalBundleB.exists_toPathTransport_eq hS τ
  -- the section as a family of elements of the lines
  let t : ∀ Q : PrincipalBundleB G S.carrier, Q.transgressionLine α o := fun Q => s.1 Q
  have ht : ∀ {Q Q' : PrincipalBundleB G S.carrier} (φ : Q ⟶ Q') (SecQ : ∀ x, Q'.proj ⁻¹' {x}),
      (t Q').1 SecQ = (t Q).1 ((inv φ).mapPoints SecQ) := fun {Q Q'} φ SecQ =>
    (congrArg (fun l : Q'.transgressionLine α o => l.1 SecQ)
      ((ModuleCat.mem_sectionsSubmodule_iff (transgression α o) s.1).mp s.2 φ)).symm
  -- the value of the section at a path transport
  let v : PathTransport S.carrier G → ℂ := fun τ => (t (P τ)).1 (Sec τ)
  have hv : ∀ (Q : PrincipalBundleB G S.carrier) (SecQ : ∀ x, Q.proj ⁻¹' {x}),
      v (Q.toPathTransport SecQ) = (t Q).1 SecQ := fun Q SecQ =>
    PrincipalBundleB.apply_eq_of_toPathTransport_eq t ht _ SecQ (hP _)
  -- its behaviour under gauge transformations
  have hvg : ∀ (τ : PathTransport S.carrier G) (k : S.carrier → G),
      v (τ.gauge k) = (chainPhase (τ.prism₃ α k) o.singularChain : ℂ) * v τ := by
    intro τ k
    have key : ∀ (Q : PrincipalBundleB G S.carrier) (SecQ : ∀ x, Q.proj ⁻¹' {x}),
        v ((Q.toPathTransport SecQ).gauge k) =
          (chainPhase ((Q.toPathTransport SecQ).prism₃ α k) o.singularChain : ℂ) *
            v (Q.toPathTransport SecQ) := by
      intro Q SecQ
      let Sec' : ∀ x, Q.proj ⁻¹' {x} := fun x =>
        ⟨MulOpposite.op (k x) • (SecQ x : Q.TotalSpace),
          (Q.isQuotientCoveringMap.map_smul _).trans (SecQ x).2⟩
      have hk : Q.gaugeDiff SecQ Sec' = k :=
        funext fun x => (Q.gaugeDiff_eq_iff SecQ Sec' x (k x)).mpr rfl
      have h1 := Q.toPathTransport_eq_gauge SecQ Sec'
      have h2 := Q.chainPhase_prism₃_singularChain α o SecQ Sec'
      rw [hk] at h1 h2
      rw [← h1, hv, hv, h2]
      exact (t Q).2 SecQ Sec'
    have h3 := key (P τ) (Sec τ)
    rwa [hP τ] at h3
  -- the phase of a chain depends only on its boundary
  have hphase : ∀ (τ : PathTransport S.carrier G) (c c' : singularChain S.carrier 3),
      singularChainBoundary S.carrier 3 c = singularChainBoundary S.carrier 3 c' →
        chainPhase (τ.cochain₃ α) c = chainPhase (τ.cochain₃ α) c' := by
    intro τ c c' hc
    obtain ⟨b, hb⟩ := h' (c - c') (by rw [map_sub, hc, sub_self])
    have h1 := chainPhase_cochain₃_boundary hα τ b
    rw [← hb, chainPhase_sub_right, div_eq_one] at h1
    exact h1
  -- the state
  let f : PathTransport S.carrier G → singularChain S.carrier 2 → ℂ := fun τ y =>
    if Manifold.IsFundamentalCycle S.orientation y then
      (chainPhase (τ.cochain₃ α) (a y) : ℂ) * v τ
    else 0
  have hf : f ∈ stateSubmodule₃ α S := by
    refine ⟨fun τ y hy => if_neg hy, fun τ k y hy => ?_, fun τ y b hy => ?_⟩
    · have e : chainPhase (τ.prism₃ α k) y =
          chainPhase (τ.prism₃ α k) o.singularChain *
            chainPhase (τ.prism₃ α k) (singularChainBoundary S.carrier 3 (a y)) := by
        rw [← chainPhase_add_right, ← ha y hy]
      change (if Manifold.IsFundamentalCycle S.orientation y then
          (chainPhase ((τ.gauge k).cochain₃ α) (a y) : ℂ) * v (τ.gauge k) else 0) =
        (chainPhase (τ.prism₃ α k) y : ℂ) *
          (if Manifold.IsFundamentalCycle S.orientation y then
            (chainPhase (τ.cochain₃ α) (a y) : ℂ) * v τ else 0)
      rw [if_pos hy, if_pos hy, hvg, chainPhase_cochain₃_gauge hα, e]
      push_cast
      ring
    · have hy' : Manifold.IsFundamentalCycle S.orientation
          (y + singularChainBoundary S.carrier 3 b) :=
        Manifold.IsFundamentalCycle.add_boundary (o := S.orientation) hy b rfl
      have e : chainPhase (τ.cochain₃ α) (a (y + singularChainBoundary S.carrier 3 b)) =
          chainPhase (τ.cochain₃ α) b * chainPhase (τ.cochain₃ α) (a y) := by
        rw [← chainPhase_add_right]
        refine hphase τ _ _ ?_
        have e1 := ha _ hy'
        have e2 := ha y hy
        rw [map_add]
        have e3 : o.singularChain + singularChainBoundary S.carrier 3
            (a (y + singularChainBoundary S.carrier 3 b)) =
            o.singularChain + (singularChainBoundary S.carrier 3 b +
              singularChainBoundary S.carrier 3 (a y)) := by
          rw [← e1, add_comm (singularChainBoundary S.carrier 3 b), ← add_assoc, ← e2]
        exact add_left_cancel e3
      change (if Manifold.IsFundamentalCycle S.orientation
          (y + singularChainBoundary S.carrier 3 b) then
          (chainPhase (τ.cochain₃ α) (a (y + singularChainBoundary S.carrier 3 b)) : ℂ) * v τ
          else 0) =
        (chainPhase (τ.cochain₃ α) b : ℂ) *
          (if Manifold.IsFundamentalCycle S.orientation y then
            (chainPhase (τ.cochain₃ α) (a y) : ℂ) * v τ else 0)
      rw [if_pos hy', if_pos hy, e]
      push_cast
      ring
  refine ⟨⟨f, hf⟩, Subtype.ext (funext fun Q => ?_)⟩
  refine Subtype.ext (funext fun SecQ => ?_)
  change (if Manifold.IsFundamentalCycle S.orientation o.singularChain then
      (chainPhase ((Q.toPathTransport SecQ).cochain₃ α) (a o.singularChain) : ℂ) *
        v (Q.toPathTransport SecQ) else 0) = (t Q).1 SecQ
  have e : chainPhase ((Q.toPathTransport SecQ).cochain₃ α) (a o.singularChain) = 1 := by
    rw [hphase _ (a o.singularChain) 0, chainPhase_zero_right]
    have e1 := ha _ ho
    rw [map_zero]
    exact add_left_cancel (a := o.singularChain) ((add_zero _).trans e1).symm
  rw [if_pos ho, e, hv, Circle.coe_one, one_mul]

/-- **The state space is the space of the invariant sections of the transgression line
bundle**: for a group `3`-cocycle `α` and an oriented triangulation of the surface `S` whose
chain is a fundamental cycle, the restriction of states is a linear equivalence from the state
space of `S` onto the space of the invariant sections of the transgression line bundle of the
triangulation, when every fundamental cycle of `S` differs from the chain of the triangulation
by a boundary and every singular `3`-cycle of `S` is a boundary. -/
noncomputable def sectionsEquiv (hα : groupCohomology.IsMulCocycle₃B α)
    (ho : Manifold.IsFundamentalCycle S.orientation o.singularChain)
    (h : ∀ y : singularChain S.carrier 2, Manifold.IsFundamentalCycle S.orientation y →
      ∃ a : singularChain S.carrier 3, y = o.singularChain + singularChainBoundary S.carrier 3 a)
    (h' : ∀ c : singularChain S.carrier 3, singularChainBoundary S.carrier 3 c = 0 →
      ∃ b : singularChain S.carrier 4, c = singularChainBoundary S.carrier 4 b) :
    StateSpace₃ α hα S ≃ₗ[ℂ] ModuleCat.sectionsSubmodule
      (transgressionLineBundle α hα o ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) :=
  LinearEquiv.ofBijective (toSections ho)
    ⟨toSections_injective ho h, toSections_surjective hα ho h h'⟩

end StateSpace₃

end FiniteGauge
