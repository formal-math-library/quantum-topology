/-
Coverings of smooth three-manifolds made smooth without changing the holonomy.
-/
import Canon.Lemmas.CassonGordon.SliceCover.HomologyLoop
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.SingularHomology.Basic
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Smoothing a covering

A compact smooth 3-manifold `E` with a free smooth action of a finite group covers its orbit
space, a smooth manifold.  When that is homeomorphic to a smooth manifold `M`, a diffeomorphism
homotopic to the homeomorphism makes `E` a smooth covering of `M`; the homotopy does not change
the homology classes of loops, so a holonomy which factors through the first homology is kept.

## Main results

* `CassonGordon.exists_smooth_covering`.
-/

open CategoryTheory AlgebraicTopology Topology MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {G : Type} [CommGroup G]
  {E : Type} [TopologicalSpace E] [MulAction G E] {A : Type}

/-- **The holonomy of the composite with a homeomorphism**, read on the homology of the target
along any map homotopic to the homeomorphism. -/
theorem holonomy_comp_eq {q : E → B} (hq : IsQuotientCoveringMap q G) (φ : B ≃ₜ M) {h : C(B, M)}
    (hh : (φ : C(B, M)).Homotopic h) (hπ : IsQuotientCoveringMap (φ ∘ q) G) {b : B}
    (e : q ⁻¹' {b}) (τ : A → G)
    (ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) → A)
    (hψ : ∀ γ : FundamentalGroup B b, hq.fundamentalGroupToMulOpposite e γ = op (τ (ψ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom h)).hom (intLoopClass b (Additive.ofMul γ))))))
    (γ : FundamentalGroup M (φ b)) :
    hπ.fundamentalGroupToMulOpposite
        ⟨(e : E), show φ (q e) = φ b from congrArg φ e.2⟩ γ =
      op (τ (ψ (intLoopClass (φ b) (Additive.ofMul γ)))) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
  let δ : Path b b := (c.map φ.symm.continuous).cast (φ.symm_apply_apply b).symm
    (φ.symm_apply_apply b).symm
  have hδ : FundamentalGroup.mapOfEq (φ : C(B, M)) (rfl : φ b = φ b)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) := by
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => φ.apply_symm_apply (c t)))
  have hclass := intLoopClass_mapOfEq (φ : C(B, M)) (rfl : φ b = φ b)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
  rw [hδ, singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ ℤ) 1
    (f := TopCat.ofHom (φ : C(B, M))) (g := TopCat.ofHom h) hh] at hclass
  refine Eq.trans ?_ ((hψ _).trans (congrArg (fun x => op (τ (ψ x))) hclass.symm))
  refine hπ.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_
  rw [hq.unop_fundamentalGroupToMulOpposite_smul]
  have h0 : (δ : C(unitInterval, B)) 0 = q e := δ.source.trans e.2.symm
  let L := hq.isCoveringMap.liftPath δ e h0
  have h1 := hq.isCoveringMap.monodromy_mk_eq_of_lift δ e L.continuous
    (fun t => congrFun (hq.isCoveringMap.liftPath_lifts δ e h0) t)
    (hq.isCoveringMap.liftPath_zero δ e h0)
  have h2 := hπ.isCoveringMap.monodromy_mk_eq_of_lift c
    ⟨(e : E), show φ (q e) = φ b from congrArg φ e.2⟩ (Γ := L) L.continuous
    (fun t => (congrArg φ (congrFun (hq.isCoveringMap.liftPath_lifts δ e h0) t)).trans
      (φ.apply_symm_apply (c t)))
    (hq.isCoveringMap.liftPath_zero δ e h0)
  exact h1.trans h2.symm

variable [Finite G] [T2Space B] [CompactSpace B] [T2Space E] [ContinuousConstSMul G E]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [IsManifold (𝓡 3) ∞ E]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A smooth covering with the same holonomy.**  See the module docstring. -/
theorem exists_smooth_covering (hsmul : ∀ g : G, ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : E → E))
    {q : E → B} (hq : IsQuotientCoveringMap q G) (h : B ≃ₜ M) {b : B} (e : q ⁻¹' {b}) (τ : A → G)
    (ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) → A)
    (hψ : ∀ γ : FundamentalGroup B b, hq.fundamentalGroupToMulOpposite e γ = op (τ (ψ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (h : C(B, M)))).hom (intLoopClass b (Additive.ofMul γ)))))) :
    ∃ (π : C(E, M)) (hπ : IsQuotientCoveringMap π G) (x₀ : M) (e₀ : π ⁻¹' {x₀}),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π ∧ (e₀ : E) = e ∧
      ∀ γ : FundamentalGroup M x₀, hπ.fundamentalGroupToMulOpposite e₀ γ =
        op (τ (ψ (intLoopClass x₀ (Additive.ofMul γ)))) := by
  have : CompactSpace E := hq.compactSpace_of_finite
  have : IsCancelSMul G E := hq.isCancelSMul
  have : LocallyCompactSpace E := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) E
  let Q := MulAction.orbitRel.Quotient G E
  let k : E → Q := Quotient.mk (MulAction.orbitRel G E)
  have : IsManifold (𝓡 3) ∞ Q := MulAction.isManifold_orbitRelQuotient hsmul
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ k := MulAction.isLocalDiffeomorph_quotientMk hsmul
  have hk : IsQuotientCoveringMap k G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have : CompactSpace Q := Quotient.compactSpace
  have : T2Space Q := inferInstance
  let θ₀ : C(Q, B) := ⟨Quotient.lift q fun x y hxy => hq.apply_eq_iff_mem_orbit.2 hxy,
    continuous_quot_lift _ hq.continuous⟩
  have hθ₀ : Function.Bijective θ₀ := by
    refine ⟨fun x y => ?_, fun b => ?_⟩
    · induction x using Quotient.ind with | _ x => ?_
      induction y using Quotient.ind with | _ y => ?_
      exact fun hxy => Quotient.sound (hq.apply_eq_iff_mem_orbit.1 hxy)
    · obtain ⟨x, hx⟩ := hq.surjective b
      exact ⟨k x, hx⟩
  let θ : Q ≃ₜ B := (θ₀.continuous).homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ₀ hθ₀)
  obtain ⟨Φ, -, hΦ⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic
    (θ.trans h) isClosed_empty (Set.empty_subset _)
  let φ : B ≃ₜ M := θ.symm.trans Φ.toHomeomorph
  have hφ : (φ : C(B, M)).Homotopic h := by
    have h1 := hΦ.comp (ContinuousMap.Homotopic.refl (θ.symm : C(B, Q)))
    rwa [show ((θ.trans h : Q ≃ₜ M) : C(Q, M)).comp (θ.symm : C(B, Q)) = (h : C(B, M)) from
      ContinuousMap.ext fun x => congrArg h (θ.apply_symm_apply x)] at h1
  have hfac : ∀ x, φ (q x) = Φ (k x) := fun x => by
    show Φ (θ.symm (q x)) = Φ (k x)
    rw [show q x = θ (k x) from rfl, θ.symm_apply_apply]
  let π : C(E, M) := ⟨φ ∘ q, φ.continuous.comp hq.continuous⟩
  have hπ : IsQuotientCoveringMap π G := hq.homeomorph_comp φ
  refine ⟨π, hπ, φ b, ⟨e, show φ (q e) = φ b from congrArg φ e.2⟩, fun x => ?_, rfl,
    holonomy_comp_eq hq φ hφ hπ e τ ψ hψ⟩
  rw [show (π : E → M) = Φ ∘ k from funext hfac]
  exact (hloc x).comp (K := 𝓡 3) (P := M) (Φ.isLocalDiffeomorph _)

end CassonGordon
