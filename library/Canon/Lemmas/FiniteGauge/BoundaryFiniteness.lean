/-
Finitely many principal bundles over a compact manifold with boundary.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.FiniteGauge.BaseChange
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Principal bundles over a compact manifold with boundary

A compact manifold with boundary, a space modelled on the half-space, is semilocally simply
connected and has finitely many connected components, each with a finitely generated
fundamental group.  So, for a finite group, its principal bundles form finitely many
isomorphism classes, as they do over a closed manifold.

## Main results

* `ChartedSpace.semilocallySimplyConnected_halfSpace`: a space modelled on the half-space is
  semilocally simply connected.
* `FiniteGauge.PrincipalBundleB.finite_isoClass_of_semilocallySimplyConnected`: finitely many
  classes of bundles over a compact, connected, locally path-connected, semilocally simply
  connected Hausdorff space.
* `FiniteGauge.PrincipalBundleB.finite_isoClass_of_compactSpace_halfSpace`: finitely many
  classes of bundles over a compact Hausdorff manifold with boundary.
-/

open Topology Set unitInterval

universe u v

/-- A space modelled on the half-space, that is, a topological manifold with boundary, is
semilocally simply connected: in a chart, two paths inside the preimage of a half-ball are
homotopic by the straight-line homotopy. -/
theorem ChartedSpace.semilocallySimplyConnected_halfSpace (n : ℕ) [NeZero n] (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] :
    SemilocallySimplyConnected M := by
  intro x
  set φ := chartAt (EuclideanHalfSpace n) x with hφ
  have hx : x ∈ φ.source := mem_chart_source (EuclideanHalfSpace n) x
  obtain ⟨V, hV, hVt⟩ := isOpen_induced_iff.mp φ.open_target
  have hxV : (φ x).val ∈ V := by
    have h : φ x ∈ Subtype.val ⁻¹' V := hVt ▸ φ.map_source hx
    exact h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (φ x).val hxV
  have hcv : Continuous fun y : EuclideanHalfSpace n => y.val := continuous_subtype_val
  refine ⟨φ.source ∩ φ ⁻¹' (Subtype.val ⁻¹' Metric.ball (φ x).val r), ?_, ?_⟩
  · exact Filter.inter_mem (φ.open_source.mem_nhds hx)
      (φ.continuousAt hx ((Metric.isOpen_ball.preimage hcv).mem_nhds
        (Metric.mem_ball_self hr)))
  · intro a b γ γ' hγ hγ'
    have hc : Continuous fun t : I => (φ (γ t)).val :=
      hcv.comp (φ.continuousOn.comp_continuous γ.continuous fun t => (hγ t).1)
    have hc' : Continuous fun t : I => (φ (γ' t)).val :=
      hcv.comp (φ.continuousOn.comp_continuous γ'.continuous fun t => (hγ' t).1)
    have hnn : ∀ p : I × I,
        0 ≤ ((1 - (p.1 : ℝ)) • (φ (γ p.2)).val + (p.1 : ℝ) • (φ (γ' p.2)).val) 0 := fun p => by
      have h1 : 0 ≤ (φ (γ p.2)).val 0 := (φ (γ p.2)).property
      have h2 : 0 ≤ (φ (γ' p.2)).val 0 := (φ (γ' p.2)).property
      have h3 : (0 : ℝ) ≤ 1 - (p.1 : ℝ) := by unit_interval
      have h4 : (0 : ℝ) ≤ (p.1 : ℝ) := by unit_interval
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      positivity
    let comb : I × I → EuclideanHalfSpace n := fun p =>
      ⟨(1 - (p.1 : ℝ)) • (φ (γ p.2)).val + (p.1 : ℝ) • (φ (γ' p.2)).val, hnn p⟩
    have hcomb : Continuous comb := by
      refine Continuous.subtype_mk ?_ _
      have h₁ : Continuous fun p : I × I => (φ (γ p.2)).val := hc.comp continuous_snd
      have h₂ : Continuous fun p : I × I => (φ (γ' p.2)).val := hc'.comp continuous_snd
      have h₀ : Continuous fun p : I × I => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h₀).smul h₁).add (h₀.smul h₂)
    have hmem : ∀ p : I × I, comb p ∈ φ.target := fun p => by
      rw [← hVt]
      exact hball (convex_ball (φ x).val r (hγ p.2).2 (hγ' p.2).2 (by unit_interval)
        (by unit_interval) (by ring))
    have h0 : ∀ t : I, comb (0, t) = φ (γ t) := fun t => Subtype.ext (by simp [comb])
    have h1 : ∀ t : I, comb (1, t) = φ (γ' t) := fun t => Subtype.ext (by simp [comb])
    refine ⟨{ toFun := fun p => φ.symm (comb p)
              continuous_toFun := φ.continuousOn_symm.comp_continuous hcomb hmem
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_
              prop' := ?_ }⟩
    · change φ.symm (comb (0, t)) = γ t
      rw [h0, φ.left_inv (hγ t).1]
    · change φ.symm (comb (1, t)) = γ' t
      rw [h1, φ.left_inv (hγ' t).1]
    · rintro s t (rfl | rfl)
      · have hs : comb (s, 0) = φ a := Subtype.ext (by
          simp only [comb, Path.source]
          rw [← add_smul, sub_add_cancel, one_smul])
        change φ.symm (comb (s, 0)) = _
        rw [hs]
        have := φ.left_inv (hγ 0).1
        simp only [Path.source] at this
        simpa using this
      · have hs : comb (s, 1) = φ b := Subtype.ext (by
          simp only [comb, Path.target]
          rw [← add_smul, sub_add_cancel, one_smul])
        change φ.symm (comb (s, 1)) = _
        rw [hs]
        have := φ.left_inv (hγ 1).1
        simp only [Path.target] at this
        simpa using this

namespace FiniteGauge

namespace PrincipalBundleB

open CategoryTheory

/-- Over a compact, connected, locally path-connected, semilocally simply connected Hausdorff
space, and for a finite group, there are finitely many isomorphism classes of principal
bundles: they correspond to the conjugacy classes of homomorphisms from the fundamental group,
which is finitely generated. -/
theorem finite_isoClass_of_semilocallySimplyConnected (Γ : Type v) [Group Γ] [Finite Γ]
    (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) := by
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have : Finite (FundamentalGroup X x →* Γ) := hX.finite_monoidHom_fundamentalGroup x Γ
  let _ := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  have : Finite (MulAction.orbitRel.Quotient Γ (FundamentalGroup X x →* Γ)) := Quotient.finite _
  exact Finite.of_equiv _ (isoClassEquivConjClass hX x).symm

/-- **Bundles over a compact manifold with boundary.**  Over a compact Hausdorff space
modelled on the half-space, and for a finite group, there are finitely many isomorphism
classes of principal bundles: a bundle is determined, up to isomorphism, by its restrictions
to the finitely many connected components. -/
theorem finite_isoClass_of_compactSpace_halfSpace (Γ : Type v) [Group Γ] [Finite Γ] (n : ℕ)
    [NeZero n] (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace n) X
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.mpr fun x => isOpen_connectedComponent
  have : Finite (ConnectedComponents X) :=
    ChartedSpace.finite_connectedComponents (EuclideanHalfSpace n) X
  let U : ConnectedComponents X → TopologicalSpace.Opens X := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
  have hj : ∀ c, IsOpenEmbedding (Subtype.val : U c → X) := fun c =>
    (U c).2.isOpenEmbedding_subtypeVal
  have hcomp : ∀ c, CompactSpace (U c) := fun c =>
    isCompact_iff_compactSpace.mp
      ((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe).isCompact
  have hconn : ∀ c, ConnectedSpace (U c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have h : ((U (ConnectedComponents.mk x) : TopologicalSpace.Opens X) : Set X) =
        connectedComponent x := connectedComponents_preimage_singleton
    exact isConnected_iff_connectedSpace.mp (h ▸ isConnected_connectedComponent)
  have hfin : ∀ c, Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ (U c)))) :=
    fun c =>
      have : LocallyPathConnectedSpace (U c) :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace n) (U c)
      finite_isoClass_of_semilocallySimplyConnected Γ (U c)
        (ChartedSpace.semilocallySimplyConnected_halfSpace n (U c))
  let Φ : PrincipalBundleB Γ X →
      ∀ c, Quotient (isIsomorphicSetoid (PrincipalBundleB Γ (U c))) :=
    fun P c => Quotient.mk _ (P.restrict (hj c).isEmbedding)
  have hΦ : ∀ P Q : PrincipalBundleB Γ X, Φ P = Φ Q → IsIsomorphic P Q := by
    intro P Q h
    refine isIsomorphic_iff_nonempty_hom.mpr
      (nonempty_hom_of_forall_restrict hj ?_ ?_ P Q fun c => ?_)
    · intro x
      exact ⟨ConnectedComponents.mk x, ⟨⟨x, rfl⟩, rfl⟩⟩
    · rintro c c' x ⟨⟨y, hy⟩, rfl⟩ ⟨⟨y', hy'⟩, hyy⟩
      obtain rfl : y' = y := hyy
      exact hy.symm.trans hy'
    · exact isIsomorphic_iff_nonempty_hom.mp (Quotient.exact (congrFun h c))
  refine Finite.of_injective (fun q : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) =>
    Φ q.out) fun a b hab => ?_
  have h := Quotient.sound (s := isIsomorphicSetoid (PrincipalBundleB Γ X)) (hΦ _ _ hab)
  rwa [Quotient.out_eq, Quotient.out_eq] at h

end PrincipalBundleB

end FiniteGauge
