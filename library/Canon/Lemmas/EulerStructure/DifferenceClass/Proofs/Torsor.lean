/-
The Euler structures of a closed three-manifold are a torsor of its first homology.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Spiders
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Surjective
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel

/-!
# The torsor of Euler structures

All smooth Euler structures of a closed three-manifold are canonical for every triangulation, each
for the translate of one combinatorial structure by the loop of the leg to one barycentre.  The
class of a field is the residue of the singular field less the legs, so differences of classes are
one multiple of differences of loops; as the class classifies the structures, the loops are a
bijection onto first homology and the multiple is invertible.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 1.

## Main results

* `SmoothEulerStructure.exists_torsor`: the bijection, with the classes of the fields.
* `SmoothEulerStructure.exists_isCanonical_vadd`: the bijection.
-/

universe u

open Set AlgebraicTopology SingularSimplex EulerVect SpinorCocycle Manifold
  FloerAnalysis.SpinClass SeibergWitten
open Topology Topology.CWComplex
open scoped Manifold ContDiff Topology Simplicial

noncomputable section

namespace SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **The Euler structures are a torsor of first homology.**  On a closed manifold `M` with a
model `N` in the lowest universe, there are for every `C¹` triangulation one combinatorial Euler
structure and a bijection `δ` with first homology such that every structure `S` is canonical for the
translate by `δ S`, and the classes of fields on the model differ by one invertible multiple of
the differences of `δ`. -/
theorem exists_torsor {T : TriangulationB M} (hT : T.IsOfClass (𝓡 3) 1)
    (Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) {o : Manifold.Orientation (𝓡 3) N}
    {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {μ : singularChain N 3}
    (hμ : IsFundamentalCycle o μ) {Ψ : SmoothEulerStructure (𝓡 3) M ≃ SmoothEulerStructure (𝓡 3) N}
    (hΨ : ∀ u (hu : IsRelativeVectorField (𝓡 3) u),
      Ψ (mk u hu) = mk _ (IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu)) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ (e₀ : EulerStructure M)
      (δ : SmoothEulerStructure (𝓡 3) M ≃ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) (m : ℤ),
      Function.Bijective (fun h : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) => m • h) ∧
      (∀ S, IsCanonical (𝓡 3) T (δ S +ᵥ e₀) S) ∧
      ∀ (v v' : ∀ x : N, TangentSpace (𝓡 3) x) (hv : IsRelativeVectorField (𝓡 3) v)
        (hv' : IsRelativeVectorField (𝓡 3) v') (w : (singularChainComplexB ℤ M).cycles 1),
        ((singularChainComplexB ℤ M).iCycles 1).hom w = singularChainTransfer Φ.toHomeomorph 1
          (capChain 1 2 3 (cochain (fieldMap he v hv)) μ -
            capChain 1 2 3 (cochain (fieldMap he v' hv')) μ) →
        ((singularChainComplexB ℤ M).homologyπ 1).hom w =
          m • (δ (Ψ.symm (mk v hv)) - δ (Ψ.symm (mk v' hv'))) := by
  classical
  have hμ0 := hμ.boundary_eq_zero
  obtain ⟨eM, heM, -, -, -⟩ := exists_pullback_of_diffeomorph he Φ.symm (fun _ => 0) fun _ => 0
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨ξ₀, Z, g, p, q, σ, hZ, hqZ, hgc, hg0, hdata⟩ := EulerVect.exists_spiders heM hT
  choose ψ K u hu α ξ hψ hK hKψ hZK hmk hug hα hhom hξp hcan hdiff using hdata
  let A : ∀ {a b : M}, Path a b → (singularChainComplexB ℤ M).X 1 := fun γ =>
    simplexChain (toMap (ofPath γ))
  -- the singular field on the model
  let g' : ∀ x : N, TangentSpace (𝓡 3) x := fun x => mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ x) (g (Φ x))
  have hg'c : Continuous fun x => frameCoord he x (g' x) := by
    refine continuous_frameCoord he ?_
    have h : ContinuousOn (fun p : ℝ × M => (⟨p.2, g p.2⟩ : TangentBundle (𝓡 3) M)) univ :=
      (hgc.comp continuous_snd).continuousOn
    have h' := continuousOn_univ.1 (SmoothEulerStructure.continuousOn_pullback_diffeomorph (F := Φ)
      (v := fun _ => g) h)
    exact h'.comp (continuous_const (y := (0 : ℝ)) |>.prodMk continuous_id)
  let G : C(N, ℝ × ℂ) := ⟨_, hg'c⟩
  set Z' : Set N := Φ ⁻¹' Z
  have hZ' : Z'.Finite := hZ.preimage Φ.injective.injOn
  have hG0 : ∀ x ∉ Z', G x ≠ 0 := fun x hx => frameCoord_ne_zero he fun h =>
    hg0 (Φ x) hx ((Φ.symm.mfderivToContinuousLinearEquiv (by simp) (Φ x)).injective
      (h.trans (map_zero (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (Φ x))).symm))
  obtain ⟨S₁⟩ : Nonempty (SmoothEulerStructure (𝓡 3) M) :=
    ⟨mk (eM 0) ⟨continuousOn_univ.1 (heM.contMDiffOn 0).continuousOn,
      fun x => (heM.linearIndependent (mem_univ x)).ne_zero 0,
      fun x hx => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
        exact absurd hx (notMem_empty x)⟩⟩
  have hψ' : ∀ S, IsOpenEmbedding fun y => Φ.symm (ψ S y) := fun S =>
    Φ.symm.toHomeomorph.isOpenEmbedding.comp (hψ S)
  have hKψ' : ∀ S, Φ ⁻¹' K S ⊆ range fun y => Φ.symm (ψ S y) := fun S x hx => by
    obtain ⟨y, hy⟩ := hKψ S hx
    exact ⟨y, (congrArg Φ.symm hy).trans (Φ.symm_apply_apply x)⟩
  -- the residue
  obtain ⟨γ, hγb, hγ⟩ := exists_residue (hψ' S₁) hZ'
    ((preimage_mono (hZK S₁)).trans (hKψ' S₁))
    (α := cochain G) (fun τ hτ => singularCoboundary_cochain fun t => hG0 _ (hτ t)) hμ0
  obtain ⟨n, hn⟩ := exists_eq_sum_vertexAt hZ' hγb
  set q' : N := Φ.symm q
  have hq' : q' ∈ Z' := by
    show Φ (Φ.symm q) ∈ Z
    rwa [Φ.apply_symm_apply]
  -- the fields on the model
  have hu' := fun S => IsRelativeVectorField.pullback_diffeomorph (F := Φ) (hu S)
  let D : SmoothEulerStructure (𝓡 3) M → singularChain N 1 := fun S =>
    capChain 1 2 3 (cochain (fieldMap he _ (hu' S))) μ
  let R := LinearMap.range ((singularChainComplexB ℤ M).d 2 1).hom
  let C₀ := singularChainTransfer Φ.toHomeomorph 1 γ -
    ∑ z ∈ hZ'.toFinset, n z • A (σ (Φ z))
  have key : ∀ S, singularChainTransfer Φ.toHomeomorph 1 (D S) - C₀ +
      n q' • (A (α S q) - A (σ q)) ∈ R := fun S => by
    have := (hψ' S).isEmbedding.toHomeomorph.symm.contractibleSpace
    let a : ∀ z, Path (Φ.symm p) z := fun z =>
      ((α S (Φ z)).map Φ.symm.continuous).cast rfl (Φ.symm_apply_apply z).symm
    have hres := capChain_sub_residue_mem (B := range fun y => Φ.symm (ψ S y))
      (hψ' S).isOpen_range ((hK S).preimage Φ.continuous) (hKψ' S) hZ'
      (preimage_mono (hZK S)) (α := cochain G) (β := cochain (fieldMap he _ (hu' S)))
      (fun τ hτ => cochain_congr fun t => congrArg
        (fun w => frameCoord he (toMap τ t) (mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ (toMap τ t)) w))
        (hug S (Φ (toMap τ t)) (hτ t)))
      (singularCoboundary_cochain_fieldMap he (hu' S)) hμ0 hγ hn a
      (fun z hz t => by
        obtain ⟨y, hy⟩ := hα S (Φ z) hz t
        exact ⟨y, congrArg Φ.symm hy⟩)
    have hA : ∀ z, singularChainTransfer Φ.toHomeomorph 1 (Finsupp.single (ofPath (a z)) 1) =
        A (α S (Φ z)) := fun z => by
      rw [singularChainTransfer_single_ofPath]
      refine congrArg simplexChain (ContinuousMap.ext fun s => ?_)
      rw [toMap_ofPath, toMap_ofPath]
      exact Φ.apply_symm_apply _
    have h1 := (singularChainTransfer_mem_range_iff Φ.toHomeomorph 1 _).2 hres
    simp only [map_add, map_sub, map_sum, map_zsmul, hA] at h1
    have h2 : ∑ z ∈ hZ'.toFinset.erase q', n z • (A (α S (Φ z)) - A (σ (Φ z))) ∈ R :=
      Submodule.sum_mem _ fun z hz => zsmul_mem
        (hhom S _ (hZ'.mem_toFinset.1 (Finset.mem_of_mem_erase hz)) fun h =>
          Finset.ne_of_mem_erase hz ((Φ.symm_apply_apply z).symm.trans (congrArg Φ.symm h))) _
    have h3 : ∑ z ∈ hZ'.toFinset, n z • (A (α S (Φ z)) - A (σ (Φ z))) =
        n q' • (A (α S q) - A (σ q)) +
          ∑ z ∈ hZ'.toFinset.erase q', n z • (A (α S (Φ z)) - A (σ (Φ z))) := by
      rw [← Finset.add_sum_erase _ _ (hZ'.mem_toFinset.2 hq'),
        show Φ q' = q from Φ.apply_symm_apply q]
    have hs : ∑ z ∈ hZ'.toFinset, n z • A (α S (Φ z)) = ∑ z ∈ hZ'.toFinset, n z • A (σ (Φ z)) +
        (n q' • (A (α S q) - A (σ q)) +
          ∑ z ∈ hZ'.toFinset.erase q', n z • (A (α S (Φ z)) - A (σ (Φ z)))) := by
      rw [← h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← zsmul_add, add_sub_cancel]
    rw [hs] at h1
    convert sub_mem h1 h2 using 1
    simp only [C₀]
    abel
  -- the loops and the classes
  have hz : ∀ S, ∃ z : (singularChainComplexB ℤ M).cycles 1, 
      ((singularChainComplexB ℤ M).iCycles 1).hom z = A (α S q) - A (σ q) := fun S =>
    Torsion.exists_cycle_of_d_eq_zero _ 0 _ (by simp [A, map_sub, d_simplexChain_one, toMap_ofPath])
  choose z hz using hz
  have hcap : ∀ (v : ∀ x : N, TangentSpace (𝓡 3) x) (hv : IsRelativeVectorField (𝓡 3) v),
      ∃ y : (singularChainComplexB ℤ M).cycles 1, 
        ((singularChainComplexB ℤ M).iCycles 1).hom y = singularChainTransfer Φ.toHomeomorph 1
          (capChain 1 2 3 (cochain (fieldMap he v hv)) μ) := fun v hv => by
    refine Torsion.exists_cycle_of_d_eq_zero _ 0 _ ?_
    have hb := singularChainBoundary_capChain_eq_zero 1 2 3 rfl (cochain (fieldMap he v hv))
      (singularCoboundary_cochain_fieldMap he hv) μ hμ0
    rw [d_singularChainTransfer, hb, map_zero]
  have hc := fun S => hcap _ (hu' S)
  choose c hc using hc
  let τ : SmoothEulerStructure (𝓡 3) M → (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
    fun S => ((singularChainComplexB ℤ M).homologyπ 1).hom (z S)
  let κ : SmoothEulerStructure (𝓡 3) M → (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
    fun S => ((singularChainComplexB ℤ M).homologyπ 1).hom (c S)
  set m := -n q'
  have hπ : ∀ y y' : (singularChainComplexB ℤ M).cycles 1,
      ((singularChainComplexB ℤ M).iCycles 1).hom y -
        ((singularChainComplexB ℤ M).iCycles 1).hom y' ∈ R →
      (((singularChainComplexB ℤ M).homologyπ 1).hom y :
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) =
          ((singularChainComplexB ℤ M).homologyπ 1).hom y' := fun y y' h => by
    have h' := (Torsion.homologyπ_eq_zero_iff _ 1 (y - y')).2 (by rwa [map_sub])
    rwa [map_sub, sub_eq_zero] at h'
  have hκτ : ∀ S S', κ S - κ S' = m • (τ S - τ S') := fun S S' => by
    have h : (((singularChainComplexB ℤ M).homologyπ 1).hom (c S - c S') :
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) =
        ((singularChainComplexB ℤ M).homologyπ 1).hom (m • (z S - z S')) := hπ _ _ ?_
    · rw [map_sub, map_zsmul, map_sub] at h
      exact h
    simp only [map_sub, map_zsmul, hc, hz]
    convert sub_mem (key S) (key S') using 1
    rw [show m = -n q' from rfl, neg_zsmul]
    simp only [zsmul_sub, D]
    abel
  have hκ : ∀ (v : ∀ x : N, TangentSpace (𝓡 3) x) (hv : IsRelativeVectorField (𝓡 3) v)
      (w : (singularChainComplexB ℤ M).cycles 1),
      ((singularChainComplexB ℤ M).iCycles 1).hom w - singularChainTransfer Φ.toHomeomorph 1
        (capChain 1 2 3 (cochain (fieldMap he v hv)) μ) ∈ R →
      (((singularChainComplexB ℤ M).homologyπ 1).hom w :
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) =
          κ (Ψ.symm (mk v hv)) := fun v hv w hw => by
    set S := Ψ.symm (mk v hv) with hS
    have hom : Homologous (𝓡 3) _ v := Quotient.exact (show mk _ (hu' S) = mk v hv by
      rw [← hΨ _ (hu S), hmk, hS, Equiv.apply_symm_apply])
    refine hπ _ _ ?_
    rw [hc]
    have h := sub_mem hw ((singularChainTransfer_mem_range_iff Φ.toHomeomorph 1 _).2
      (capChain_sub_mem_of_homologous he (hu' S) hv hom hμ0))
    rw [map_sub] at h
    convert h using 1
    abel
  have hκi : Function.Injective κ := fun S S' h => by
    have h' : singularChainTransfer Φ.toHomeomorph 1 (D S - D S') ∈ R := by
      rw [map_sub, ← hc, ← hc, ← map_sub]
      exact (Torsion.homologyπ_eq_zero_iff _ 1 _).1 (by rw [map_sub, sub_eq_zero]; exact h)
    have e' := mk_eq_mk_of_capChain_sub_mem he (hu' S) (hu' S') hμ
      ((singularChainTransfer_mem_range_iff Φ.toHomeomorph 1 _).1 h')
    rw [← hΨ _ (hu S), ← hΨ _ (hu S'), hmk, hmk] at e'
    exact Ψ.injective e'
  have hκs : Function.Surjective κ := fun h => by
    obtain ⟨w, rfl⟩ := Torsion.homologyπ_surjective (singularChainComplexB ℤ M) 1 h
    obtain ⟨x, hx⟩ := (singularChainTransfer Φ.toHomeomorph 1).surjective
      (((singularChainComplexB ℤ M).iCycles 1).hom w)
    have hx0 : singularChainBoundary N 1 x = 0 :=
      (singularChainTransfer Φ.toHomeomorph 0).injective (by
        rw [← d_singularChainTransfer, hx, map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          HomologicalComplex.iCycles_d]
        rfl)
    obtain ⟨v, hv, hvx⟩ := exists_capChain_sub_mem he hμ hx0
    refine ⟨_, (hκ v hv w ?_).symm⟩
    have h := neg_mem ((singularChainTransfer_mem_range_iff Φ.toHomeomorph 1 _).2 hvx)
    rwa [map_sub, neg_sub, hx] at h
  have hms : Function.Surjective fun h : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) => m • h := fun h => by
    obtain ⟨S, hS⟩ := hκs (h + κ S₁)
    exact ⟨τ S - τ S₁, by simp only [← hκτ, hS, add_sub_cancel_right]⟩
  have : Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
    Manifold.finite_homology_one_of_compact (I := 𝓡 3)
  have hmi : Function.Injective fun h : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) => m • h :=
    OrzechProperty.injective_of_surjective_endomorphism
      (m • (LinearMap.id : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) hms
  have hτ : Function.Bijective τ := by
    refine ⟨fun S S' h => hκi (sub_eq_zero.1 ?_), fun h => ?_⟩
    · rw [hκτ, h, sub_self]
      exact map_zero (m • (LinearMap.id : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))
    · obtain ⟨S, hS⟩ := hκs (κ S₁ + m • (h - τ S₁))
      refine ⟨S, sub_left_injective (hmi ?_ : τ S - τ S₁ = h - τ S₁)⟩
      show m • (τ S - τ S₁) = m • (h - τ S₁)
      rw [← hκτ, hS, add_sub_cancel_left]
  refine ⟨EulerStructure.mk ξ₀, Equiv.ofBijective τ hτ, m, ⟨hmi, hms⟩, fun S => ?_,
    fun v v' hv hv' w hw => ?_⟩
  · have h := EulerStructure.mk_eq_vadd_mk (hξp S) (z S) (by rw [hz]; exact hdiff S)
    show IsCanonical (𝓡 3) T (τ S +ᵥ EulerStructure.mk ξ₀) S
    exact h ▸ hcan S
  · show _ = m • (τ _ - τ _)
    rw [← hκτ]
    obtain ⟨y, hy⟩ := hcap v hv
    obtain ⟨y', hy'⟩ := hcap v' hv'
    rw [← hκ v hv y (by rw [hy, sub_self]; exact zero_mem _),
      ← hκ v' hv' y' (by rw [hy', sub_self]; exact zero_mem _)]
    refine (hπ w (y - y') ?_).trans (map_sub ((singularChainComplexB ℤ M).homologyπ 1).hom y y')
    rw [hw, map_sub, map_sub, hy, hy', sub_self]
    exact zero_mem _

/-- For every `C¹` triangulation of a closed connected oriented manifold there are a combinatorial
Euler structure and a bijection `δ` with first homology such that every structure `S` is canonical
for the translate by `δ S`. -/
theorem exists_isCanonical_vadd (o : Manifold.Orientation (𝓡 3) N) {T : TriangulationB N}
    (hT : T.IsOfClass (𝓡 3) 1) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ (e₀ : EulerStructure N)
      (δ : SmoothEulerStructure (𝓡 3) N ≃ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
      ∀ S, IsCanonical (𝓡 3) T (δ S +ᵥ e₀) S := by
  obtain ⟨⟨e, he, -⟩⟩ := InstantonFloer.Closed.nonempty_orientedFrame o
  obtain ⟨μ, hμ⟩ := exists_isFundamentalCycle_of_compactSpace o (n := 3) finrank_euclideanSpace_fin
  obtain ⟨Ψ, hΨ⟩ := exists_pullbackEquiv (Diffeomorph.refl (𝓡 3) N ∞)
  obtain ⟨e₀, δ, -, -, hcan, -⟩ := exists_torsor hT (Diffeomorph.refl (𝓡 3) N ∞) he hμ hΨ
  exact ⟨e₀, δ, hcan⟩

end SmoothEulerStructure
