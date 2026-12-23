/-
The difference of two canonical Euler structures from the difference of their charges.
-/
import Canon.Bridge.Proofs.CGP.CharacterSurjective
import Canon.Bridge.Proofs.CGP.PresentationClass
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.Homologous
import Canon.Bridge.Proofs.CGP.Torsion.EulerCopy
import Canon.Bridge.Proofs.EulerStructure.ChargeDifference
import Canon.Lemmas.Algebra.ComplexCharacter
import Canon.Lemmas.EulerStructure.TorsionFamily
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# The difference of two canonical Euler structures on a copy

On a copy of the manifold two canonical correspondences on one triangulation are carried by
spiders.  The translation between the Euler structures of the spiders goes over to the translation
between the combinatorial Euler structures, so charges of the two fields determine the latter: it
is the sum of the classes of the meridians with half the differences of the charges.

## Main results

* `Topology.CWComplex.mk_eq_loopClass_vadd_mk`: translations of spiders carried to the manifold.
* `SmoothEulerStructure.IsCanonical.exists_vadd_eq_of_hasCharge`: the formula.
-/

noncomputable section

universe u

open Set Topology AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

namespace Topology.CWComplex

/-- Paths in the classes of the arcs of two spiders, whose structures differ by the class of a
loop, have signed sums that differ from the loop by a boundary. -/
theorem sub_sub_mem_range_of_quotient_eq {N : Type} [TopologicalSpace N]
    [CWComplex (univ : Set N)] [RelCWComplex.Finite (univ : Set N)] {x y : N}
    {s' : Canon.EulerSpider N x} {s : Canon.EulerSpider N y} (l : Path y y)
    (heq : Canon.EulerStructure.quotient s'.eulerStructure s.eulerStructure =
      Canon.hurewiczHom y (Canon.abelianizedClass
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))))
    (γ' : ∀ a : Σ n, Canon.Cell N n, Path x (Canon.cellCenter a.1 a.2))
    (hγ' : ∀ a, Path.Homotopic.Quotient.mk (γ' a) = s'.arc a)
    (γ : ∀ a : Σ n, Canon.Cell N n, Path y (Canon.cellCenter a.1 a.2))
    (hγ : ∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a) :
    ∃ w, Canon.singularBoundary N 1 w =
      ∑ᶠ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ' a)) -
        ∑ᶠ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ a)) -
          Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex l) := by
  have := Fintype.ofFinite (Σ n, Canon.Cell N n)
  have h0 : Canon.EulerChain.homologyClassHom
      (Canon.EulerChain.quotient s'.toEulerChain s.toEulerChain) =
        Canon.Hurewicz.pathClass l :=
    (congrArg Canon.EulerChain.homologyClassHom heq).trans
      ((Canon.EulerSpider.homologyClassHom_hurewiczHom _).trans
        (Canon.Hurewicz.toOpcycles_abelianizedClass _ _))
  rw [Canon.EulerChain.homologyClassHom_quotient] at h0
  simp only [Canon.EulerSpider.toEulerChain, finsum_eq_sum_of_fintype, map_sum, map_zsmul,
    Canon.EulerChain.chainClass_pathSimplex] at h0
  replace h0 := (congrArg (_ + ·) (Finset.sum_eq_zero (s := Finset.univ) fun a _ =>
    (congrArg (Canon.cellSign a • ·) (Canon.EulerChain.pathClass_cellSegment_self
      (Canon.cellCenter_mem_openCell a))).trans (zsmul_zero _))).symm.trans h0
  rw [add_zero] at h0
  have hcl : Canon.EulerChain.chainClass
      (∑ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ' a)) -
        ∑ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ a)) -
          Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex l)) = 0 := by
    simp only [map_sub, map_sum, map_zsmul, Canon.EulerChain.chainClass_pathSimplex]
    refine sub_eq_zero.2 (Eq.trans ?_ h0)
    congr 1 <;> refine Finset.sum_congr rfl fun a _ =>
      congrArg _ (Canon.Hurewicz.pathClass_homotopic ?_)
    · exact Quotient.exact ((hγ' a).trans (s'.arc a).out_eq.symm)
    · exact Quotient.exact ((hγ a).trans (s.arc a).out_eq.symm)
  have key : ∀ {c : (Canon.singularChainComplex N).X 1} (j : ℕ), j = 2 →
      (∃ w, ((Canon.singularChainComplex N).d j 1).hom w = c) →
      ∃ w, Canon.singularBoundary N 1 w = c := by
    rintro c j rfl hw
    exact hw
  simp only [finsum_eq_sum_of_fintype]
  exact key _ (ChainComplex.prev ℕ 1)
    ((ShortComplex.moduleCat_pOpcycles_eq_zero_iff ((Canon.singularChainComplex N).sc 1) _).mp hcl)

variable {M : Type u} [TopologicalSpace M] {N : Type} [TopologicalSpace N]

/-- **Translations of spiders carried to the manifold.**  If the structures of two spiders on a
copy differ by the class of a loop, then the Euler structures they present on the manifold differ
by the class of the image of the loop. -/
theorem mk_eq_loopClass_vadd_mk (T : TriangulationB M) (e : N ≃ₜ M) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    letI := (T.copy e).cwComplex
    haveI := (T.copy e).finite_cwComplex
    ∀ {x y : N} (s₁ : Canon.EulerSpider N x) (s₂ : Canon.EulerSpider N y) (l : Path y y),
    Canon.EulerStructure.quotient s₁.eulerStructure s₂.eulerStructure =
      Canon.hurewiczHom y (Canon.abelianizedClass
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) →
    ∀ (γ₁ : ∀ a : Σ n, Canon.Cell N n, Path x (Canon.cellCenter (X := N) a.1 a.2))
      (γ₂ : ∀ a : Σ n, Canon.Cell N n, Path y (Canon.cellCenter (X := N) a.1 a.2)),
    (∀ a, Path.Homotopic.Quotient.mk (γ₁ a) = s₁.arc a) →
    (∀ a, Path.Homotopic.Quotient.mk (γ₂ a) = s₂.arc a) →
    ∀ ξ₁ ξ₂ : @EulerChain M _ T.cwComplex T.finite_cwComplex,
    @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ₁ =
      @signedCellSum M _ T.cwComplex _ _ (fun c => simplexChain
        (((γ₁ (T.copyCell e c)).map e.continuous).toContinuousMap.comp
          ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) →
    @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ₂ =
      @signedCellSum M _ T.cwComplex _ _ (fun c => simplexChain
        (((γ₂ (T.copyCell e c)).map e.continuous).toContinuousMap.comp
          ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) →
    EulerStructure.mk ξ₁ = Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
      (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) (e y)
      (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (l.map e.continuous)))) +ᵥ EulerStructure.mk ξ₂ := by
  let := T.cwComplex
  have := T.finite_cwComplex
  let := (T.copy e).cwComplex
  have := (T.copy e).finite_cwComplex
  intro x y s₁ s₂ l heq γ₁ γ₂ hγ₁ hγ₂ ξ₁ ξ₂ hξ₁ hξ₂
  let r : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  obtain ⟨z, hz, hzl⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex
    ((l.map e.continuous).toContinuousMap.comp r) (l.map e.continuous) (fun t => by simp [r])
  rw [EulerStructure.vadd_mk ξ₂ z hzl]
  refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range (funext fun c => ?_) ?_)
  · -- the points are the images of the centres
    have hend : ∀ {w : N} (δ : ∀ a : Σ n, Canon.Cell N n, Path w (Canon.cellCenter a.1 a.2))
        (c : Σ n, cell (univ : Set M) n),
        (((δ (T.copyCell e c)).map e.continuous).toContinuousMap.comp r) (stdSimplex.vertex 1) =
          T.barycentre c.2.down.1 c.2.down.2.1 := fun δ c => by
      show e (δ _ (r (stdSimplex.vertex 1))) = _
      rw [show r (stdSimplex.vertex 1) = 1 from rfl, Path.target]
      exact (congrArg e (TriangulationB.cellFun_zero (T := T.copy e) c.2.down)).trans
        (e.apply_symm_apply _)
    have hpoint : ∀ {w : N} (δ : ∀ a : Σ n, Canon.Cell N n, Path w (Canon.cellCenter a.1 a.2))
        (ξ : EulerChain M), ξ.chain = signedCellSum (fun a : Σ n, cell (univ : Set M) n =>
          simplexChain (((δ (T.copyCell e a)).map e.continuous).toContinuousMap.comp r)) →
        ξ.point c = T.barycentre c.2.down.1 c.2.down.2.1 := fun {w} δ ξ hξ => by
      refine (IsEulerTorsion.point_eq_of_chain_eq ξ (e w)
        (fun a => ((δ (T.copyCell e a)).map e.continuous).toContinuousMap.comp r)
        (fun a => ?_) (fun a => ?_) hξ c).trans (hend δ c)
      · show e (δ _ (r (stdSimplex.vertex 0))) = e w
        rw [show r (stdSimplex.vertex 0) = 0 from rfl, Path.source]
      · rw [hend δ a]
        exact TriangulationB.Simplex.barycentre_mem_openCell a.2.down
    exact (hpoint γ₁ ξ₁ hξ₁).trans (hpoint γ₂ ξ₂ hξ₂).symm
  · obtain ⟨w, hw⟩ := sub_sub_mem_range_of_quotient_eq l heq γ₁ hγ₁ γ₂ hγ₂
    let g : C(N, M) := ⟨e, e.continuous⟩
    have hsum : ∀ {v : N} (δ : ∀ a : Σ n, Canon.Cell N n, Path v (Canon.cellCenter a.1 a.2)),
        intPush ℤ g 1
          (∑ᶠ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (δ a))) =
          signedCellSum fun c : Σ n, cell (univ : Set M) n => simplexChain
            (((δ (T.copyCell e c)).map e.continuous).toContinuousMap.comp r) := fun δ => by
      rw [AddMonoidHom.map_finsum _ (Set.toFinite _), signedCellSum_eq_finsum]
      refine (finsum_eq_of_bijective (T.copyCell e) (T.copyCell e).bijective fun c => ?_).symm
      rw [map_zsmul]
      refine congrArg (((-1 : ℤ) ^ c.1) • ·) (Eq.trans ?_ (intPush_toChain ℤ g
        (Canon.Hurewicz.pathSimplex (δ (T.copyCell e c)))).symm)
      rfl
    have hl : intPush ℤ g 1 (Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex l)) =
        simplexChain ((l.map e.continuous).toContinuousMap.comp r) :=
      intPush_toChain ℤ g (Canon.Hurewicz.pathSimplex l)
    refine ⟨intPush ℤ g 2 w, (intPush_boundary ℤ g 1 w).symm.trans ?_⟩
    rw [hw, map_sub, map_sub, hsum, hsum, hl, ← hz, ← hξ₁, ← hξ₂]
    exact sub_sub _ _ _

end Topology.CWComplex

namespace SmoothEulerStructure.IsCanonical

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M]

/-- **The difference of two canonical structures from the charges.**  If fields of two smooth
structures, canonical on one triangulation, have charges `k₁` and `k₂` of a surgery
presentation, then `k₁ = k₂ + 2 m` and the combinatorial structures differ by the sum of the
classes of the meridians with the coefficients `m`. -/
theorem exists_vadd_eq_of_hasCharge {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
    [fin : RelCWComplex.Finite (univ : Set M)]
    {e₁ e₂ : Topology.CWComplex.EulerStructure M} {σ₁ σ₂ : SmoothEulerStructure (𝓡 3) M}
    (h₁ : SmoothEulerStructure.IsCanonical (𝓡 3) T e₁ σ₁)
    (h₂ : SmoothEulerStructure.IsCanonical (𝓡 3) T e₂ σ₂)
    (X : Canon.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
    (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (L : Canon.SpatialFramedLink)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (u₁ : ∀ x : M, TangentSpace (𝓡 3) x) (hu₁ : IsRelativeVectorField (𝓡 3) u₁)
    (hσ₁ : mk u₁ hu₁ = σ₁)
    (u₂ : ∀ x : M, TangentSpace (𝓡 3) x) (hu₂ : IsRelativeVectorField (𝓡 3) u₂)
    (hσ₂ : mk u₂ hu₂ = σ₂) {k₁ k₂ : Fin L.numComponents → ℤ}
    (hk₁ : L.toLink.HasCharge X.orientation τ ψ σ (pullField e u₁ hu₁) k₁)
    (hk₂ : L.toLink.HasCharge X.orientation τ ψ σ (pullField e u₂ hu₂) k₂)
    (μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hμ : ∀ i (γ : C(Circle, ↥L.toLink.imageᶜ)) (γ' : C(Circle, X.carrier)),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) Set.univ γ →
      (∀ z, γ' z = ψ (Canon.toSphereThree (γ z))) →
        μ i = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ')))))) :
    ∃ m : Fin L.numComponents → ℤ, (∀ j, k₁ j = k₂ j + 2 * m j) ∧
      e₁ = (∑ j, m j • μ j) +ᵥ e₂ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨v₁, hv₁, x₁, s₁, ξ₁, γ₁, hvσ₁, hK₁, hs₁, hc₁, himg₁⟩ :=
    h₁.exists_corresponds_otherCopy e
  obtain ⟨v₂, hv₂, x₂, s₂, ξ₂, γ₂, hvσ₂, hK₂, hs₂, hc₂, himg₂⟩ :=
    h₂.exists_corresponds_otherCopy e
  let := (T.copy e.toHomeomorph).cwComplex
  have := (T.copy e.toHomeomorph).finite_cwComplex
  -- the difference on the copy
  choose γ hγ using fun i => hk₁.1.tubes.exists_isMeridianLoop i
  let γ' : Fin L.numComponents → C(Circle, X.carrier) := fun i =>
    (Canon.SpatialFramedLink.exteriorInSpace hk₁.1).comp (γ i)
  obtain ⟨m, hm, hquot⟩ := Canon.SpatialFramedLink.exists_quotient_eq_sum_of_hasCharge
    (T.otherCopy e h₁.1)
    (hK₁.of_isHomologous (pullField_isHomologous e hv₁ hu₁ (hvσ₁.trans hσ₁.symm)))
    (hK₂.of_isHomologous (pullField_isHomologous e hv₂ hu₂ (hvσ₂.trans hσ₂.symm)))
    hτ hk₁ hk₂ hγ
  refine ⟨m, hm, ?_⟩
  obtain ⟨g, hg⟩ := Canon.EulerSpider.bijective_hurewiczHom.2
    (Canon.EulerStructure.quotient s₁.eulerStructure s₂.eulerStructure)
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective g
  induction p using Path.Homotopic.Quotient.ind with | mk l =>
  -- the difference on the manifold
  have hmk := Topology.CWComplex.mk_eq_loopClass_vadd_mk T e.toHomeomorph s₁ s₂ l hg.symm
    γ₁ γ₂ hs₁ hs₂ ξ₁ ξ₂ hc₁ hc₂
  suffices hcl : Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) (e x₂)
      (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (l.map e.continuous)))) = ∑ j, m j • μ j by
    rw [← hcl]
    refine himg₁.injective ?_
    rw [hmk]
    exact himg₂.vadd _
  -- characters separate classes
  by_contra hd
  obtain ⟨χ, hχ⟩ := CommGroup.exists_character_apply_ne_one
    (a := Multiplicative.ofAdd (_ - _)) fun h =>
      hd (sub_eq_zero.1 (Multiplicative.ofAdd.injective h))
  obtain ⟨w, rfl⟩ := CGP.classCharacter_surjective χ
  refine hχ ?_
  show CGP.classCharacter.expPi (Multiplicative.ofAdd
    (singularCohomologyB.kronecker ℤ M _ 1 w (_ - _))) = 1
  obtain ⟨c, hc⟩ := singularCohomologyB.exists_loopHomologyHom ⟨e, e.continuous⟩ w
  suffices hzero : singularCohomologyB.kronecker ℤ M _ 1 w (Hurewicz.loopClass
      (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) (e x₂) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map e.continuous))))) =
      singularCohomologyB.kronecker ℤ M _ 1 w (∑ j, m j • μ j) by
    rw [map_sub, hzero, sub_self, ofAdd_zero, map_one]
  refine (Canon.kronecker_loopClass w (l.map e.continuous)).trans ?_
  calc singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (l.map e.continuous) w
      = singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ l.circleCurve)) w :=
        singularCohomologyB.evalLoop_congr _ _
          (fun t => (congrArg e (l.circleCurve_exp t)).symm) w
    _ = c (Canon.loopHomologyClass l.circleCurve) := (hc _).symm
    _ = c (∑ j, m j • Canon.loopHomologyClass (γ' j)) := congrArg c
        ((Canon.loopHomologyClass_circleCurve l).trans (hg.trans hquot))
    _ = _ := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_zsmul]
        refine congrArg (m j • ·) ((hc (γ' j)).trans ?_)
        rw [hμ j (γ j) (γ' j) (hγ j) fun z => rfl]
        exact (Canon.kronecker_loopClass w _).symm

end SmoothEulerStructure.IsCanonical
