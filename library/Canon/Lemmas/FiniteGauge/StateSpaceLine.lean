/-
The states of the twisted gauge theory are the invariant sections of the line bundle of the
cocycle.
-/
import Canon.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# States and the invariant sections of the line bundle of the cocycle

A state of the gauge theory with finite gauge group twisted by a `3`-cocycle `α`, on a closed
oriented surface, is a function of a path transport and of a fundamental cycle that transforms
by the prism cochain under gauge transformations and by the cochain of the transport under a
change of the cycle by a boundary.  An element of the line of a principal bundle is a function
of a choice of a point in every fibre and of a cycle with the same two rules.  So a state is an
invariant section of the line bundle of the cocycle: its value at a bundle `P` is the function
`(Sec, y) ↦ f (transport of P relative to Sec) y`.  This is a linear equivalence from the state
space onto the space of the invariant sections, with no further hypothesis: every path
transport is the transport of a bundle, and two fundamental cycles of a closed oriented surface
differ by a boundary.

## Main results

* `FiniteGauge.StateSpace₃.toLineSections`: the linear map from the states to the invariant
  sections of the line bundle.
* `FiniteGauge.StateSpace₃.toLineSections_injective`,
  `FiniteGauge.StateSpace₃.toLineSections_surjective`: it is a bijection.
* `FiniteGauge.StateSpace₃.lineSectionsEquiv`: the resulting linear equivalence.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

namespace FiniteGauge

namespace StateSpace₃

variable {G : Type v} [Group G] {α : G → G → G → Circle}
  {hα : groupCohomology.IsMulCocycle₃B α} {S : ClosedOrientedManifold 2}
  {y₀ : singularChain S.carrier 2}

/-- The chains homologous to a fundamental cycle are fundamental cycles. -/
theorem isFundamentalCycle_of_mem
    (h₀ : Manifold.IsFundamentalCycle S.orientation y₀)
    {y : singularChain S.carrier 2} (hy : y ∈ homologousChains y₀) :
    Manifold.IsFundamentalCycle S.orientation y := by
  obtain ⟨a, ha⟩ := hy
  have h := Manifold.IsFundamentalCycle.add_boundary h₀ a rfl
  rwa [show y₀ + singularChainBoundary S.carrier (1 + 2) a = y from by
    rw [ha]; exact add_sub_cancel _ _] at h

/-- The fundamental cycles of a closed oriented surface are homologous to a given one. -/
theorem mem_of_isFundamentalCycle
    (h₀ : Manifold.IsFundamentalCycle S.orientation y₀)
    {y : singularChain S.carrier 2} (hy : Manifold.IsFundamentalCycle S.orientation y) :
    y ∈ homologousChains y₀ :=
  Manifold.IsFundamentalCycle.exists_boundary_eq_sub h₀ hy

variable [Fact (singularChainBoundary S.carrier 2 y₀ = 0)]

/-- The element of the line of a principal bundle `P` that a state `f` gives: the function
`(Sec, y) ↦ f (transport of P relative to Sec) y`. -/
noncomputable def toIntrinsicLine
    (h₀ : Manifold.IsFundamentalCycle S.orientation y₀)
    (f : StateSpace₃ α hα S) (P : PrincipalBundleB G S.carrier) : P.line α y₀ :=
  ⟨fun Sec y => f (P.toPathTransport Sec) y, fun Sec y y' a h => by
    change f.1 (P.toPathTransport Sec) y' = _ * f.1 (P.toPathTransport Sec) y
    rw [h]
    exact f.2.2.2 _ _ a (isFundamentalCycle_of_mem h₀ y.2), fun Sec Sec' y => by
    change f.1 (P.toPathTransport Sec') y = _ * f.1 (P.toPathTransport Sec) y
    rw [P.toPathTransport_eq_gauge Sec Sec', f.2.2.1 _ _ _ (isFundamentalCycle_of_mem h₀ y.2),
      P.prismCochain_eq]
    rfl⟩

/-- **A state is an invariant section of the line bundle of the cocycle.**  The linear map from
the state space of the surface `S` to the space of the invariant sections of the line bundle
sends a state `f` to the section whose value at a principal bundle `P` is the function
`(Sec, y) ↦ f (transport of P relative to Sec) y` of the choices `Sec` of a point in every
fibre of `P` and of the cycles `y`. -/
noncomputable def toLineSections
    (h₀ : Manifold.IsFundamentalCycle S.orientation y₀) :
    StateSpace₃ α hα S →ₗ[ℂ] ModuleCat.sectionsSubmodule
      (cycleLineBundle α hα y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) where
  toFun f := ⟨fun P => toIntrinsicLine h₀ f P,
    (ModuleCat.mem_sectionsSubmodule_iff
      (cycleLineBundle α hα y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) _).mpr fun {P Q} φ => by
      refine Subtype.ext (funext fun Sec => funext fun y => ?_)
      change f.1 (P.toPathTransport ((inv φ).mapPoints Sec)) y = f.1 (Q.toPathTransport Sec) y
      rw [PrincipalBundleB.toPathTransport_mapPoints (inv φ) Sec]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **A state is determined by its section**: by its values on the transports of the principal
bundles and on the cycles homologous to the given fundamental cycle, which are all the
fundamental cycles. -/
theorem toLineSections_injective
    (h₀ : Manifold.IsFundamentalCycle S.orientation y₀) :
    Function.Injective (toLineSections (α := α) (hα := hα) h₀) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hS : SemilocallySimplyConnected S.carrier :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S.carrier
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  refine Subtype.ext (funext fun τ => funext fun y => ?_)
  change f.1 τ y = 0
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · obtain ⟨P, Sec, rfl⟩ := PrincipalBundleB.exists_toPathTransport_eq hS τ
    exact congrArg (fun s => (s.1 P : P.line α y₀).1 Sec ⟨y, mem_of_isFundamentalCycle h₀ hy⟩) hf
  · exact f.2.1 τ y hy

/-- **Every invariant section of the line bundle of the cocycle comes from a state.** -/
theorem toLineSections_surjective
    (h₀ : Manifold.IsFundamentalCycle S.orientation y₀) :
    Function.Surjective (toLineSections (α := α) (hα := hα) h₀) := by
  classical
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hS : SemilocallySimplyConnected S.carrier :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S.carrier
  intro s
  choose P Sec hP using fun τ : PathTransport S.carrier G =>
    PrincipalBundleB.exists_toPathTransport_eq hS τ
  -- the section as a family of elements of the lines
  let t : ∀ Q : PrincipalBundleB G S.carrier, Q.line α y₀ := fun Q => s.1 Q
  have ht : ∀ {Q Q' : PrincipalBundleB G S.carrier} (φ : Q ⟶ Q') (SecQ : ∀ x, Q'.proj ⁻¹' {x})
      (y : homologousChains y₀), (t Q').1 SecQ y = (t Q).1 ((inv φ).mapPoints SecQ) y :=
    fun {Q Q'} φ SecQ y => (congrArg (fun l : Q'.line α y₀ => l.1 SecQ y)
      ((ModuleCat.mem_sectionsSubmodule_iff
        (cycleLineBundle α hα y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) s.1).mp s.2 φ)).symm
  -- the value of the section at a path transport and a cycle
  let v : PathTransport S.carrier G → homologousChains y₀ → ℂ := fun τ y =>
    (t (P τ)).1 (Sec τ) y
  have hv : ∀ (Q : PrincipalBundleB G S.carrier) (SecQ : ∀ x, Q.proj ⁻¹' {x})
      (y : homologousChains y₀), v (Q.toPathTransport SecQ) y = (t Q).1 SecQ y := by
    intro Q SecQ y
    obtain ⟨φ, hφ⟩ := PrincipalBundleB.exists_hom_mapPoints_eq (Sec (Q.toPathTransport SecQ))
      SecQ (hP _)
    have key : (inv φ).mapPoints SecQ = Sec (Q.toPathTransport SecQ) :=
      (congrArg (inv φ).mapPoints hφ.symm).trans (PrincipalBundleB.mapPoints_inv_mapPoints φ _)
    exact ((ht φ SecQ y).trans (by rw [key])).symm
  -- the state
  let f : PathTransport S.carrier G → singularChain S.carrier 2 → ℂ := fun τ y =>
    if h : Manifold.IsFundamentalCycle S.orientation y then
      v τ ⟨y, mem_of_isFundamentalCycle h₀ h⟩
    else 0
  have hf : f ∈ stateSubmodule₃ α S := by
    refine ⟨fun τ y hy => dif_neg hy, fun τ k y hy => ?_, fun τ y b hy => ?_⟩
    · change (if h : Manifold.IsFundamentalCycle S.orientation y then
          v (τ.gauge k) ⟨y, mem_of_isFundamentalCycle h₀ h⟩ else 0) =
        (chainPhase (τ.prism₃ α k) y : ℂ) *
          (if h : Manifold.IsFundamentalCycle S.orientation y then
            v τ ⟨y, mem_of_isFundamentalCycle h₀ h⟩ else 0)
      rw [dif_pos hy, dif_pos hy]
      have key : ∀ (Q : PrincipalBundleB G S.carrier) (SecQ : ∀ x, Q.proj ⁻¹' {x})
          (y : homologousChains y₀), v ((Q.toPathTransport SecQ).gauge k) y =
            (chainPhase ((Q.toPathTransport SecQ).prism₃ α k) y : ℂ) *
              v (Q.toPathTransport SecQ) y := by
        intro Q SecQ y
        let Sec' : ∀ x, Q.proj ⁻¹' {x} := fun x =>
          ⟨MulOpposite.op (k x) • (SecQ x : Q.TotalSpace),
            (Q.isQuotientCoveringMap.map_smul _).trans (SecQ x).2⟩
        have hk : Q.gaugeDiff SecQ Sec' = k :=
          funext fun x => (Q.gaugeDiff_eq_iff SecQ Sec' x (k x)).mpr rfl
        have h1 := Q.toPathTransport_eq_gauge SecQ Sec'
        have h2 := Q.prismCochain_eq α SecQ Sec'
        rw [hk] at h1 h2
        rw [← h1, hv, hv, ← h2]
        exact (t Q).2.2 SecQ Sec' y
      have h3 := key (P τ) (Sec τ) ⟨y, mem_of_isFundamentalCycle h₀ hy⟩
      rwa [hP τ] at h3
    · have hy' : Manifold.IsFundamentalCycle S.orientation
          (y + singularChainBoundary S.carrier 3 b) :=
        Manifold.IsFundamentalCycle.add_boundary (o := S.orientation) hy b rfl
      change (if h : Manifold.IsFundamentalCycle S.orientation
          (y + singularChainBoundary S.carrier 3 b) then
          v τ ⟨y + singularChainBoundary S.carrier 3 b, mem_of_isFundamentalCycle h₀ h⟩
          else 0) =
        (chainPhase (τ.cochain₃ α) b : ℂ) *
          (if h : Manifold.IsFundamentalCycle S.orientation y then
            v τ ⟨y, mem_of_isFundamentalCycle h₀ h⟩ else 0)
      rw [dif_pos hy', dif_pos hy]
      have h4 := (t (P τ)).2.1 (Sec τ) ⟨y, mem_of_isFundamentalCycle h₀ hy⟩
        ⟨y + singularChainBoundary S.carrier 3 b, mem_of_isFundamentalCycle h₀ hy'⟩ b rfl
      rw [PrincipalBundleB.charCochain_eq_cochain₃, hP τ] at h4
      exact h4
  refine ⟨⟨f, hf⟩, Subtype.ext (funext fun Q => ?_)⟩
  refine Subtype.ext (funext fun SecQ => funext fun y => ?_)
  change (if h : Manifold.IsFundamentalCycle S.orientation (y : singularChain S.carrier 2) then
      v (Q.toPathTransport SecQ) ⟨y, mem_of_isFundamentalCycle h₀ h⟩ else 0) = (t Q).1 SecQ y
  rw [dif_pos (isFundamentalCycle_of_mem h₀ y.2), hv]

/-- **The state space is the space of the invariant sections of the line bundle of the
cocycle**: the linear equivalence that sends a state `f` to the section whose value at a
principal bundle `P` is the function `(Sec, y) ↦ f (transport of P relative to Sec) y`. -/
noncomputable def lineSectionsEquiv
    (h₀ : Manifold.IsFundamentalCycle S.orientation y₀) :
    StateSpace₃ α hα S ≃ₗ[ℂ] ModuleCat.sectionsSubmodule
      (cycleLineBundle α hα y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) :=
  LinearEquiv.ofBijective (toLineSections h₀)
    ⟨toLineSections_injective h₀, toLineSections_surjective h₀⟩

end StateSpace₃

end FiniteGauge
