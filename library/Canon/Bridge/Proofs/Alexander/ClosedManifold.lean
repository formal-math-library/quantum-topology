/-
The normalised Alexander polynomial of a closed 3-manifold with infinite cyclic first homology.
-/
import Canon.Bridge.Proofs.Lescop.AlexanderSymmetry
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.Alexander.ValueAtOne
import Canon.Lemmas.Manifold.Orientation.Homeomorph
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Manifold.Orientation.ModelChange
import Canon.Alexander.NormalizedPolynomial
import Mathlib.Topology.Instances.Shrink

/-!
# The normalised Alexander polynomial of a homology `S¹ × S²`

A closed connected oriented three-manifold with infinite cyclic first homology is surgery on a
link whose linking matrix kills the vector of ones.  Read on a closed braid of this link, the
order of its Alexander module times a power of `t - 1` is a cofactor of free differentials, which
Squier's form makes symmetric up to units; and every order takes the value `± 1` at `1`.  So one
of the Alexander polynomials is symmetric and takes the value `1` at `1`.

## Main results

* `Alexander.exists_isConwayNormalized_isOrder`: for the fundamental group of a closed oriented
  three-manifold over `ℝ³`.
* `Alexander.exists_isNormalizedAlexanderPolynomial`: for a manifold over the half space without
  boundary, in any universe.
-/

noncomputable section

open AddMonoidAlgebra
open scoped Manifold ContDiff Matrix LaurentPolynomial

universe u

namespace Alexander

/-- The Alexander module of the fundamental group of a closed connected oriented three-manifold
with infinite cyclic first homology has a Conway normalised order. -/
theorem exists_isConwayNormalized_isOrder (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (x₀ : M.carrier)
    (φ : FundamentalGroup M.carrier x₀ →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hker : φ.ker = commutator (FundamentalGroup M.carrier x₀)) :
    ∃ (χ : FundamentalGroup M.carrier x₀ →* Multiplicative ℤ) (hχ : Function.Surjective χ),
      χ.ker = commutator (FundamentalGroup M.carrier x₀) ∧
        ∃ Δ : ℤ[T;T⁻¹], IsConwayNormalized Δ ∧
          _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module χ hχ) Δ := by
  classical
  let H := Manifold3.FreeFirstHomology M.carrier x₀
  let d := Manifold3.deckClass M.carrier x₀
  -- first homology modulo torsion is infinite cyclic
  obtain ⟨F, hF⟩ := Manifold3.exists_deckClass_lift (x₀ := x₀) φ
  have hFb : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_zero F).2 fun a ha => ?_, fun c => ?_⟩
    · obtain ⟨g, hg⟩ := Manifold3.deckClass_surjective (x₀ := x₀) (Multiplicative.ofAdd a)
      have hg' : (d g).toAdd = a := congrArg Multiplicative.toAdd hg
      rw [← hg', hF, toAdd_eq_zero] at ha
      have hc : g ∈ commutator (FundamentalGroup M.carrier x₀) := hker ▸ MonoidHom.mem_ker.2 ha
      rw [← hg', show d g = 1 from Abelianization.commutator_subset_ker d hc, toAdd_one]
    · obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd c)
      exact ⟨(d g).toAdd, by rw [hF, hg, toAdd_ofAdd]⟩
  let E : H ≃+ ℤ := AddEquiv.ofBijective F hFb
  have hb : _root_.Module.finrank ℤ H = 1 :=
    E.toIntLinearEquiv.finrank_eq.trans (_root_.Module.finrank_self ℤ)
  obtain ⟨k, L, hL, hE⟩ :=
    Lescop.exists_isSurgery_linkingMatrix_mulVec_one_eq_zero M x₀ hb.ge
  obtain ⟨N, w, L₀, v, hv, g, f, π, ψ, hiso, hlab, hw, hlast, hπ, hπker, hψ, hrk⟩ :=
    Lescop.exists_surgeryGroup hL x₀ hE
  have hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i' := fun i i' h => by
    rw [← hw.label_slot i, hw.label_eq_of_sameCycle h, hw.label_slot i']
  have hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p :=
    fun p => ⟨g p, hw.sameCycle_slot p⟩
  -- the class which is `-1` on all generators
  let χ : FundamentalGroup M.carrier x₀ →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative ψ).comp d
  have hχgen : ∀ p, χ (π (FreeGroup.of p)) = Multiplicative.ofAdd (-1 : ℤ) := fun p =>
    congrArg Multiplicative.ofAdd (hψ p)
  have hχ : Function.Surjective χ := fun c => by
    refine ⟨π (FreeGroup.of 0) ^ (-c.toAdd), ?_⟩
    rw [map_zpow, hχgen, ← ofAdd_zsmul]
    simp
  have hχker : χ.ker = commutator (FundamentalGroup M.carrier x₀) := by
    let μ : ℤ →+ ℤ := ψ.comp E.symm.toAddMonoidHom
    have hμ : Function.Surjective μ := fun c => by
      obtain ⟨y, hy⟩ := hχ (Multiplicative.ofAdd c)
      exact ⟨E (d y).toAdd, by
        show ψ (E.symm (E (d y).toAdd)) = c
        rw [AddEquiv.symm_apply_apply]
        exact congrArg Multiplicative.toAdd hy⟩
    have hμi : Function.Injective μ :=
      OrzechProperty.injective_of_surjective_endomorphism μ.toIntLinearMap hμ
    refine le_antisymm (fun y hy => ?_) (Abelianization.commutator_subset_ker χ)
    rw [← hker, MonoidHom.mem_ker, ← toAdd_eq_zero, ← hF]
    refine hμi ?_
    show ψ (E.symm (E (d y).toAdd)) = μ 0
    rw [AddEquiv.symm_apply_apply, map_zero]
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hy)
  obtain ⟨Δ, hΔ⟩ := exists_isOrder_module χ hχ
  have hs := Module.surjective_T_smul_sub χ hχ hχker
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
  have : _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module χ hχ) :=
    Module.finite_of_surjective π χ hπ hχ
  obtain ⟨s, r, P, hP⟩ :=
    _root_.Module.exists_isPresentationMatrix_iff.2
      (_root_.Module.finitePresentation_of_finite ℤ[T;T⁻¹] (Alexander.Module χ hχ))
  have h1 : IsUnit (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ) :=
    Int.isUnit_iff.2 (eval₂_one_of_isOrder_of_isPresentationMatrix hs hΔ hP)
  -- the symmetry
  have hadj := Lescop.associated_order_mul_eq_adjugate_of_forall_eq (k := k + 1) hf hall hπ hπker
    hχ (e := -1) (by decide) (fun i => hχgen (f i))
    (Δ := Δ) hΔ
  have hlift : χ.comp π = FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ) :=
    FreeGroup.ext_hom _ _ fun p => by
      rw [FreeGroup.lift_apply_of]
      exact hχgen p
  set a := (multiMatrix (Braid.artinRelator w) (χ.comp π)).adjugate (Fin.last N) (Fin.last N)
    with ha
  set ν := mapDomainRingHom ℤ (negAddMonoidHom (α := ℤ)) with hν
  have hνa : Associated (ν a) a := by
    have hlab' : Canon.BraidWord.labelThrough w (fun _ : Fin (N + 1) => (-1 : ℤ)) =
        fun _ => (-1 : ℤ) := by
      rw [Canon.BraidWord.labelThrough_eq_comp_toPerm]
      rfl
    have h2 : ν a = (multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun _ => Multiplicative.ofAdd (-(-1 : ℤ)))).adjugate
          (Fin.last N) (Fin.last N) := by
      rw [show (FreeGroup.lift fun _ : Fin (N + 1) => Multiplicative.ofAdd (-(-1 : ℤ))) =
          (AddMonoidHom.toMultiplicative (negAddMonoidHom (α := ℤ))).comp (χ.comp π) from
        FreeGroup.ext_hom _ _ fun q => by
          rw [FreeGroup.lift_apply_of, hlift]
          simp,
        ← Alexander.map_multiMatrix_mapDomain]
      exact congrFun (congrFun (ν.map_adjugate _) _) _
    rw [h2, ha, hlift]
    exact Lescop.associated_adjugate_neg w hlab' fun _ => by decide
  have hfac : Associated (ν (single 1 1 - 1)) (single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ) := by
    refine ⟨-(LaurentPolynomial.isUnit_T (R := ℤ) 1).unit, ?_⟩
    rw [Units.val_neg, IsUnit.unit_spec, map_sub, map_one, hν, mapDomainRingHom_apply,
      mapDomain_single, LaurentPolynomial.T, mul_neg, sub_mul, one_mul, single_mul_single]
    rw [AddMonoidAlgebra.one_def, neg_sub, mul_one, negAddMonoidHom_apply, neg_add_cancel]
  have hd0 : (single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ) ≠ 0 := by
    rw [sub_ne_zero, AddMonoidAlgebra.one_def]
    exact fun h => one_ne_zero (single_left_injective one_ne_zero h)
  have hν' := hadj.map ν
  rw [map_mul, map_mul, map_pow] at hν'
  have hmain := (((hfac.symm.pow_pow (n := k + 1 + 1)).mul_right (ν Δ)).trans hν').trans
    ((hfac.mul_mul hνa).trans hadj.symm)
  have hsym : Associated (ν Δ) Δ :=
    Associated.of_mul_left hmain (Associated.refl _) (pow_ne_zero _ hd0)
  have hinv : ν Δ = LaurentPolynomial.invert Δ := by
    rw [hν, mapDomainRingHom_apply]
    ext n
    rw [LaurentPolynomial.invert_apply]
    exact coeff_mapDomain_neg Δ n
  rw [hinv] at hsym
  obtain ⟨Δ', ⟨hassoc, hnorm⟩, -⟩ := existsUnique_isConwayNormalized_of_associated_invert h1 hsym
  exact ⟨χ, hχ, hχker, Δ', hnorm, hΔ.of_associated hassoc⟩

/-- **A homology `S¹ × S²` has a normalised Alexander polynomial.**  For a closed connected
oriented three-manifold `M` whose first homology is infinite cyclic, generated by `t`, some
Alexander polynomial `Δ` satisfies `Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`. -/
theorem exists_isNormalizedAlexanderPolynomial (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : ∀ h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0) :
    ∃ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial M Δ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  -- the abelianised fundamental group is infinite cyclic
  let hur := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x
  let E := AddEquiv.ofBijective ((zmultiplesHom _) t)
    ⟨(injective_iff_map_eq_zero _).2 fun j hj => ht' j hj, fun h => by
      obtain ⟨j, hj⟩ := ht h
      exact ⟨j, hj.symm⟩⟩
  let A : Additive (Abelianization (FundamentalGroup M x)) ≃+ ℤ := hur.trans E.symm
  -- a homeomorphic closed manifold over `ℝ³` of the lowest universe
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  let h : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let cs : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} M) :=
    h.isLocalHomeomorph.chartedSpace h.surjective
  have hman : IsManifold (𝓡∂ 3) ∞ (Shrink.{0} M) :=
    Manifold.isManifold_chartedSpace h.isLocalHomeomorph h.surjective
      (Manifold.hasContMDiffTransitions_of_injective h.injective)
  have hld : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ h :=
    Manifold.isLocalDiffeomorph_chartedSpace h.isLocalHomeomorph h.surjective
      (Manifold.hasContMDiffTransitions_of_injective h.injective)
  obtain ⟨o', -⟩ := (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (by simp) o hld h.surjective fun y z hyz => ⟨id, h.injective hyz,
      Filter.Eventually.of_forall fun _ => rfl, mdifferentiableAt_id, o.preservesAt_id y⟩).exists
  have : BoundarylessManifold (𝓡∂ 3) (Shrink.{0} M) := by
    refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
    rw [← hld.image_boundary (by simp) h.surjective,
      ModelWithCorners.Boundaryless.boundary_eq_empty, Set.image_empty]
  have : T2Space (Shrink.{0} M) := h.t2Space
  have : CompactSpace (Shrink.{0} M) := h.compactSpace
  let e : M ≃ₜ Manifold.OverEuclidean 3 (Shrink.{0} M) :=
    h.trans (Manifold.OverEuclidean.diffeomorph 3 (Shrink.{0} M) ∞).toHomeomorph
  let X : BordismB.ClosedOrientedManifold 3 :=
    { carrier := Manifold.OverEuclidean 3 (Shrink.{0} M)
      t2Space := e.t2Space
      compactSpace := e.compactSpace
      orientation := Manifold.OverEuclidean.orientation 3 o' }
  have : ConnectedSpace X.carrier := e.surjective.connectedSpace e.continuous
  -- the fundamental groups correspond
  let m : FundamentalGroup M x ≃* FundamentalGroup X.carrier (e x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (e : C(M, X.carrier)) x)
      (FundamentalGroup.map_homeomorph_bijective e x)
  let φ₀ : FundamentalGroup M x →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicativeRight A.toAddMonoidHom).comp Abelianization.of
  have hφ₀ : Function.Surjective φ₀ := fun c => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (A.symm c.toAdd).toMul
    refine ⟨g, ?_⟩
    show Multiplicative.ofAdd (A (Additive.ofMul (Abelianization.of g))) = c
    rw [show Additive.ofMul (Abelianization.of g) = A.symm c.toAdd from
      congrArg Additive.ofMul hg, A.apply_symm_apply, ofAdd_toAdd]
  have hφker : φ₀.ker = commutator (FundamentalGroup M x) := by
    refine le_antisymm (fun g hg => ?_) (Abelianization.commutator_subset_ker φ₀)
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact congrArg Additive.toMul (A.injective
      ((congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hg)).trans (map_zero A).symm))
  have hker : (φ₀.comp m.symm.toMonoidHom).ker =
      commutator (FundamentalGroup X.carrier (e x)) := by
    rw [← MonoidHom.comap_ker, hφker, ← map_commutator_mulEquiv m]
    exact (Subgroup.map_equiv_eq_comap_symm' m _).symm
  obtain ⟨χ, hχ, hχker, Δ, hnorm, hord⟩ := exists_isConwayNormalized_isOrder X (e x)
    (φ₀.comp m.symm.toMonoidHom) (hφ₀.comp m.symm.surjective) hker
  have hX : IsAlexanderPolynomial X.carrier Δ :=
    ⟨e.surjective.pathConnectedSpace e.continuous, e x, χ, hχ, hχker, hord⟩
  exact ⟨Δ, hX.of_homeomorph e.symm, hnorm.1, hnorm.2⟩

end Alexander

end
