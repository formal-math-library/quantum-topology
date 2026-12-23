/-
The torsor of Euler structures of a closed three-manifold over the half-space.
-/
import Canon.Lemmas.EulerStructure.CanonicalModelChange
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Torsor
import Canon.Lemmas.EulerStructure.IntegralityCore
import Canon.Lemmas.EulerStructure.TorsionAction
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists

/-!
# Euler structures and the torsion

For a closed connected oriented three-manifold over the half-space, all smooth Euler structures
are canonical, for every triangulation, for the translates of one combinatorial structure, and the
translation is a bijection `δ` onto first homology.  So the torsion of `S` is `δ S` times that of
the structure with `δ` zero.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 2.

## Main results

* `SmoothEulerStructure.exists_torsor_halfSpace`: the bijection, with the classes of fields on a
  model.
* `SmoothEulerStructure.exists_isCanonical_vadd_halfSpace`: the bijection.
* `SmoothEulerStructure.IsMaximalAbelianTorsion.eq_of_isCanonical_vadd`: the torsions.
-/

universe u

open Set AlgebraicTopology SpinorCocycle Manifold
open Topology Topology.CWComplex
open scoped Manifold ContDiff Topology

noncomputable section

namespace SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]

omit [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] in
/-- **The torsions of translates.**  If `S` and `S₀` are canonical, for one triangulation, for
`h +ᵥ e₀` and `e₀`, the torsion of `S` is `h` times that of `S₀`. -/
theorem IsMaximalAbelianTorsion.eq_of_isCanonical_vadd {T : TriangulationB M}
    [CWComplex (Set.univ : Set M)] [CWComplex.Finite (Set.univ : Set M)] {e₀ : EulerStructure M}
    {S S₀ : SmoothEulerStructure (𝓡∂ 3) M}
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (hS : IsCanonical (𝓡∂ 3) T (h +ᵥ e₀) S) (hS₀ : IsCanonical (𝓡∂ 3) T e₀ S₀)
    {w : HomologyOrientation M} {q q₀} (hq : IsMaximalAbelianTorsion (𝓡∂ 3) S w q)
    (hq₀ : IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀) :
    q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd h)) * q₀ := by
  refine (Topology.CWComplex.IsMaximalAbelianTorsion.existsUnique_of_connectedSpace
    (h +ᵥ e₀) w).unique (hq.2 T _ _ _ hS) fun 𝔪 => ?_
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  rw [map_mul]
  exact IsEulerTorsion.vadd (hq₀.2 T _ _ _ hS₀ 𝔪) h

/-- **The torsor over the half-space.**  With a model `N` of `M`, there are for every `C¹`
triangulation one combinatorial Euler structure and a bijection `δ` with first homology such that
every structure `S` is canonical for the translate by `δ S`, and the classes of fields on the model
differ by one invertible multiple of the differences of `δ`. -/
theorem exists_torsor_halfSpace {T : TriangulationB M} (hT : T.IsOfClass (𝓡∂ 3) 1)
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M) {o : Manifold.Orientation (𝓡 3) N}
    {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {μ : singularChain N 3}
    (hμ : IsFundamentalCycle o μ)
    {Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) N}
    (hΨ : ∀ u (hu : IsRelativeVectorField (𝓡∂ 3) u),
      Ψ (mk u hu) = mk _ (IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu)) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ (e₀ : EulerStructure M)
      (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (m : ℤ),
      Function.Bijective (fun h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) => m • h) ∧
      (∀ S, IsCanonical (𝓡∂ 3) T (δ S +ᵥ e₀) S) ∧
      ∀ (v v' : ∀ x : N, TangentSpace (𝓡 3) x) (hv : IsRelativeVectorField (𝓡 3) v)
        (hv' : IsRelativeVectorField (𝓡 3) v') (w : (singularChainComplexB ℤ M).cycles 1),
        ((singularChainComplexB ℤ M).iCycles 1).hom w = singularChainTransfer Φ.toHomeomorph 1
          (capChain 1 2 3 (cochain (fieldMap he v hv)) μ -
            capChain 1 2 3 (cochain (fieldMap he v' hv')) μ) →
        ((singularChainComplexB ℤ M).homologyπ 1).hom w =
          m • (δ (Ψ.symm (mk v hv)) - δ (Ψ.symm (mk v' hv'))) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Manifold.OverEuclidean 3 M))
  have : IsManifold (𝓡 3) ∞ M :=
    inferInstanceAs (IsManifold (𝓡 3) ∞ (Manifold.OverEuclidean 3 M))
  let d : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ M := Manifold.OverEuclidean.diffeomorph 3 M ∞
  have h : ContMDiff (𝓡∂ 3) (𝓡 3) 1 (id : M → M) := d.contMDiff.of_le (by simp)
  have h' : ContMDiff (𝓡 3) (𝓡∂ 3) 1 (id : M → M) := d.symm.contMDiff.of_le (by simp)
  obtain ⟨Θ, hΘ⟩ := exists_pullbackEquiv d.symm
  have hback : ∀ (v : ∀ x : M, TangentSpace (𝓡 3) x) (hv : IsRelativeVectorField (𝓡 3) v),
      Θ.symm (mk v hv) = mk _ (hv.changeModel h' h) := fun v hv => by
    rw [Equiv.symm_apply_eq, hΘ]
    congr 1
    funext x
    exact (mfderiv_id_mfderiv_id h h' x (v x)).symm
  have hΨ' : ∀ v (hv : IsRelativeVectorField (𝓡 3) v),
      (Θ.symm.trans Ψ) (mk v hv) =
        mk _ (IsRelativeVectorField.pullback_diffeomorph (F := Φ.trans d) hv) := fun v hv => by
    show Ψ (Θ.symm (mk v hv)) = _
    rw [hback, hΨ]
    congr 1
    funext x
    exact (congrArg (fun L => L (v (Φ x))) (mfderiv_comp (Φ x)
      (Φ.symm.contMDiff.mdifferentiableAt (by simp) (x := Φ x))
      (h'.mdifferentiableAt one_ne_zero (x := Φ x)))).symm
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨e₀, δ, m, hm, hcan, hcls⟩ :=
    exists_torsor (hT.changeModel h h') (Φ.trans d) he hμ hΨ'
  refine ⟨e₀, Θ.trans δ, m, hm, fun S => ?_, fun v v' hv hv' w hw => ?_⟩
  · obtain ⟨⟨v, hv⟩, hvS⟩ := Quotient.exists_rep (Θ S)
    have h1 := IsCanonical.changeModel (cw := cw) (fin := fin) (hv := hv) h' h
      (show IsCanonical (𝓡 3) T (δ (Θ S) +ᵥ e₀) (mk v hv) by rw [← hvS]; exact hcan _)
    rw [← hback v hv, show mk v hv = Θ S from hvS, Equiv.symm_apply_apply] at h1
    exact h1
  · refine (hcls v v' hv hv' w (hw.trans ?_)).trans ?_
    · rfl
    · rfl

/-- For every `C¹` triangulation of a closed connected oriented manifold over the half-space there
are a combinatorial Euler structure and a bijection `δ` with first homology such that every
structure `S` is canonical for the translate by `δ S`. -/
theorem exists_isCanonical_vadd_halfSpace (o : Manifold.Orientation (𝓡∂ 3) M)
    {T : TriangulationB M} (hT : T.IsOfClass (𝓡∂ 3) 1) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ (e₀ : EulerStructure M)
      (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      ∀ S, IsCanonical (𝓡∂ 3) T (δ S +ᵥ e₀) S := by
  obtain ⟨P, Φ, -, hc, hconn, -⟩ :=
    SeibergWitten.TorsionSide.TorusManifold.exists_closedModel o
  obtain ⟨⟨e, he, -⟩⟩ := InstantonFloer.Closed.nonempty_orientedFrame P.orientation
  obtain ⟨μ, hμ⟩ := exists_isFundamentalCycle_of_compactSpace P.orientation (n := 3)
    finrank_euclideanSpace_fin
  obtain ⟨Ψ, hΨ⟩ := exists_pullbackEquiv Φ
  obtain ⟨e₀, δ, -, -, hcan, -⟩ := exists_torsor_halfSpace hT Φ he hμ hΨ
  exact ⟨e₀, δ, hcan⟩

end SmoothEulerStructure
