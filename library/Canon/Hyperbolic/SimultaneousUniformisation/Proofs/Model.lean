/-
A Fuchsian model of every closed oriented surface of genus at least two.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive.Proofs.CellComponent
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Surface.ConjugacyProblem.Proofs.SurfaceGenus
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Fuchsian models of closed surfaces

A closed oriented smooth surface of genus at least two is the quotient of the upper half-plane by
a discrete cocompact group of Möbius transformations that acts freely, by a smooth covering that
preserves orientation.

A discrete faithful representation of the surface group gives a compact Riemann surface with the
same fundamental group, hence of the same genus; the smooth classification of surfaces moves it
onto the given one.

## Main results

* `Kleinian.Uniformisation.SurfaceModel`: a covering of a surface by the upper half-plane with
  a cocompact Fuchsian group of deck transformations.
* `Kleinian.Uniformisation.exists_surfaceModel`: every closed oriented surface of genus at least
  two has one.
* `Kleinian.Uniformisation.SurfaceModel.contMDiffOn_comp_ofComplex`,
  `Kleinian.Uniformisation.SurfaceModel.preservesAt_comp_ofComplex`: the covering read in `ℂ`.
-/

open Set Function Topology UpperHalfPlane Filter
open scoped MatrixGroups Manifold ContDiff

noncomputable section

universe u

namespace Kleinian.Uniformisation

/-- The positive orientation of the complex line, that of the frame `1, i`. -/
abbrev planeOrientation : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) :=
  (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

/-- A smooth covering of an oriented surface by the upper half-plane whose fibres are the orbits
of a discrete, cocompact subgroup of `PSL(2, ℝ)` that acts freely, and which preserves the
orientation that `1, i` gives the half-plane. -/
structure SurfaceModel {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) where
  /-- The group of deck transformations. -/
  group : Subgroup PSL(2, ℝ)
  /-- The covering. -/
  proj : ℍ → S
  discrete : DiscreteTopology group
  isCoveringMap : IsCoveringMap proj
  surjective : Surjective proj
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ proj
  preserves : ∀ oH : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ, (∀ z, oH.toFun z = planeOrientation) →
    oH.Preserves o proj
  proj_eq_iff : ∀ z w, proj z = proj w ↔
    ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ group ∧ M • z = w
  free : ∀ (M : SL(2, ℝ)) (z : ℍ), (M : PSL(2, ℝ)) ∈ group → M • z = z →
    (M : PSL(2, ℝ)) = 1
  cocompact : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ,
    ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ group ∧ M • z ∈ K

/-- A complex analytic map of Riemann surfaces is smooth as a map of real surfaces. -/
theorem contMDiffOn_real_of_complex {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N] {f : M → N} {s : Set M}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f s) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s := by
  intro x hx
  have h := contMDiffWithinAt_iff.1 (hf x hx)
  exact contMDiffWithinAt_iff.2 ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

/-- A biholomorphic germ of Riemann surfaces is a diffeomorphism of real surfaces near the
point. -/
theorem isLocalDiffeomorph_real_of_complex {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N] {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω f) : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f :=
  fun x => by
    obtain ⟨φ, hx, he⟩ := hf x
    exact ⟨{ toPartialEquiv := φ.toPartialEquiv
             open_source := φ.open_source
             open_target := φ.open_target
             contMDiffOn_toFun := contMDiffOn_real_of_complex φ.contMDiffOn_toFun
             contMDiffOn_invFun := contMDiffOn_real_of_complex φ.contMDiffOn_invFun }, hx, he⟩

/-- Closed orientable surfaces with isomorphic fundamental groups have the same genus. -/
theorem genus_eq_of_mulEquiv {S : Type u} [TopologicalSpace S] {Q : Type} [TopologicalSpace Q]
    {g g' : ℕ} (hS : Surface.IsOfType S g 0 0) (hQ : Surface.IsOfType Q g' 0 0) {x : S} {y : Q}
    (e : FundamentalGroup Q y ≃* FundamentalGroup S x) : g' = g := by
  have hT : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  obtain ⟨f⟩ := hS.nonempty_homotopyEquiv hT rfl
  obtain ⟨a⟩ := hT.nonempty_mulEquiv_surfaceGroup (f x)
  obtain ⟨b⟩ := hQ.nonempty_mulEquiv_surfaceGroup y
  exact NormalSurfaces.Conjugacy.genus_eq_of_surfaceGroup_mulEquiv
    (b.symm.trans (e.trans ((FundamentalGroup.mulEquivOfHomotopyEquiv f x).trans a)))

/-- **Every closed oriented smooth surface of genus at least two has a Fuchsian model.** -/
theorem exists_surfaceModel {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (o : Manifold.Orientation (𝓡 2) S) :
    Nonempty (SurfaceModel o) := by
  have hne : Nonempty S := hS.connectedSpace.toNonempty
  obtain ⟨x₀⟩ := hne
  obtain ⟨ρ, hρ⟩ := GarsideBaxter.HigherTeichmuller.exists_isDiscreteFaithful_fundamentalGroup
    hS hg x₀
  obtain ⟨C, hC, hcov⟩ :=
    GarsideBaxter.HigherTeichmuller.isCocompactRep_fundamentalGroup hS (by omega) x₀ hρ
  have := GarsideBaxter.Fuchsian.isMulTorsionFree_fundamentalGroup hS x₀
  let Γ : Subgroup PSL(2, ℝ) := ρ.range
  have hdisc : DiscreteTopology Γ := hρ.2
  let φ : FundamentalGroup S x₀ ≃* Γ := MonoidHom.ofInjective hρ.1
  have htf : IsMulTorsionFree Γ := φ.symm.injective.isMulTorsionFree φ.symm.toMonoidHom
  let Δ : Subgroup SL(2, ℝ) := Γ.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have : DiscreteTopology Δ := GarsideBaxter.Fuchsian.discreteTopology_comap_mk Γ
  -- the action of the group on the half-plane
  let _ : MulAction Γ ℍ :=
    MulAction.compHom ℍ (Matrix.ProjectiveSpecialLinearGroup.toPGL.comp Γ.subtype)
  have hsmul : ∀ (a : Γ) (M : SL(2, ℝ)) (w : ℍ), (M : PSL(2, ℝ)) = a → a • w = M • w := by
    intro a M w hM
    show Matrix.ProjectiveSpecialLinearGroup.toPGL (a : PSL(2, ℝ)) • w = _
    rw [← hM]
    exact UpperHalfPlane.pglMk_smul _ w
  choose L hL using fun a : Γ => QuotientGroup.mk_surjective (a : PSL(2, ℝ))
  have : ContinuousConstSMul Γ ℍ := ⟨fun a => by
    simpa only [hsmul a (L a) _ (hL a)] using continuous_const_smul (L a)⟩
  have : ProperlyDiscontinuousSMul Γ ℍ := ⟨fun {K K'} hK hK' => by
    let l : Γ → Δ := fun a => ⟨L a, show (L a : PSL(2, ℝ)) ∈ Γ from (hL a).symm ▸ a.2⟩
    refine Finite.of_finite_image (f := l)
      ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Δ) hK hK').subset ?_)
      fun a _ b _ hab => Subtype.ext ((hL a).symm.trans
        ((congrArg (fun m : Δ => (m.1 : PSL(2, ℝ))) hab).trans (hL b)))
    rintro _ ⟨a, ⟨w, ⟨v, hv, rfl⟩, hw⟩, rfl⟩
    exact ⟨a • v, ⟨v, hv, (hsmul a (L a) v (hL a)).symm⟩, hw⟩⟩
  have hfree : ∀ (M : SL(2, ℝ)) (z : ℍ), (M : PSL(2, ℝ)) ∈ Γ → M • z = z →
      (M : PSL(2, ℝ)) = 1 := by
    intro M z hM hz
    obtain ⟨n, hn, hpow⟩ := Teichmuller.exists_pow_eq_one_of_fix Δ M hM z hz
    have : (⟨(M : PSL(2, ℝ)), hM⟩ : Γ) ^ n = 1 := Subtype.ext (by
      simp [← QuotientGroup.mk_pow, hpow])
    exact congrArg Subtype.val ((pow_eq_one_iff_left hn).1 this)
  have : IsCancelSMul Γ ℍ := isCancelSMul_iff_eq_one_of_smul_eq.2 fun a z haz =>
    Subtype.ext ((hL a).symm.trans (hfree (L a) z ((hL a).symm ▸ a.2)
      ((hsmul a (L a) z (hL a)).symm.trans haz)))
  -- the orbit space
  let Q := MulAction.orbitRel.Quotient Γ ℍ
  let m : ℍ → Q := Quotient.mk _
  have hm : IsQuotientCoveringMap m Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have horb : ∀ z w, m z = m w ↔ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z = w := by
    intro z w
    rw [eq_comm, hm.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨a, ha⟩ => ⟨L a, (hL a).symm ▸ a.2, (hsmul a (L a) z (hL a)).symm.trans ha⟩,
      fun ⟨M, hM, h⟩ => ⟨⟨_, hM⟩, (hsmul _ M z rfl).trans h⟩⟩
  have hcocpt : ∃ K : Set ℍ, IsCompact K ∧
      ∀ z : ℍ, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z ∈ K := by
    refine ⟨(fun e : SL(2, ℝ) => e • UpperHalfPlane.I) '' C,
      hC.image UpperHalfPlane.isProperMap_smul_I.continuous, fun z => ?_⟩
    obtain ⟨e, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
    obtain ⟨γ, M, hM, hmem⟩ := hcov e
    exact ⟨M⁻¹, ⟨γ⁻¹, by rw [map_inv, QuotientGroup.mk_inv, hM]⟩,
      ⟨M⁻¹ * e, hmem, mul_smul _ _ _⟩⟩
  have hsm : ∀ a : Γ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ => a • w) := fun a => by
    refine (UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.toGL (L a))
      (by simp)).congr fun w => ?_
    exact hsmul a (L a) w (hL a)
  have : IsManifold 𝓘(ℂ) ω Q := MulAction.isManifold_orbitRelQuotient hsm
  have hld : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω m := MulAction.isLocalDiffeomorph_quotientMk hsm
  have : T2Space Q := inferInstance
  have : RiemannSurface Q := { toIsManifold := inferInstance, toT2Space := inferInstance }
  have : CompactSpace Q := by
    obtain ⟨K, hK, hKall⟩ := hcocpt
    refine ⟨?_⟩
    convert hK.image hm.continuous
    refine (eq_univ_of_forall fun y => ?_).symm
    obtain ⟨z, rfl⟩ := hm.surjective y
    obtain ⟨M, hM, hz⟩ := hKall z
    exact ⟨_, hz, ((horb z _).2 ⟨M, hM, rfl⟩).symm⟩
  have : ConnectedSpace Q := hm.surjective.connectedSpace hm.continuous
  obtain ⟨g', hQ⟩ := StableMappingClass.Moduli.exists_isOfType Q
  obtain rfl : g' = g := genus_eq_of_mulEquiv hS hQ
    ((hm.deckEquiv ⟨UpperHalfPlane.I, rfl⟩).trans φ.symm)
  -- the orbit space over the plane, with its complex orientation
  obtain ⟨oQ, hoQ⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation Q
  have hmem : ∀ y : Q, chartAt ℂ y y ∈ StableMappingClass.Moduli.planeCoords.source :=
    fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2)
    StableMappingClass.Moduli.contMDiffOn_planeCoords.1
    StableMappingClass.Moduli.contMDiffOn_planeCoords.2 Q hmem
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2)
    StableMappingClass.Moduli.contMDiffOn_planeCoords.1
    StableMappingClass.Moduli.contMDiffOn_planeCoords.2 Q hmem
  obtain ⟨oP, hoP, -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oQ Φ
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType oP o
    (hQ.of_homeomorph Φ.toHomeomorph.symm) hS
  let Ψ : Q ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S := Φ.trans e
  have hmR : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ m := isLocalDiffeomorph_real_of_complex hld
  refine ⟨{
    group := Γ
    proj := Ψ ∘ m
    discrete := hdisc
    isCoveringMap := hm.isCoveringMap.homeomorph_comp Ψ.toHomeomorph
    surjective := Ψ.toHomeomorph.surjective.comp hm.surjective
    isLocalDiffeomorph := ?_
    preserves := fun oH hoH z => ?_
    proj_eq_iff := fun z w => (Ψ.toHomeomorph.injective.eq_iff (a := m z) (b := m w)).trans
      (horb z w)
    free := hfree
    cocompact := hcocpt }⟩
  · exact fun z => (hmR z).comp (K := 𝓡 2) (P := S) (Ψ.isLocalDiffeomorph _)
  · refine (hoP.diffeomorph_trans he (m z)).comp ?_
      ((Ψ.contMDiff.mdifferentiable (by simp)) (m z))
      (((hmR z).contMDiffAt).mdifferentiableAt (by simp))
    have hdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) m z :=
      (hld z).contMDiffAt.mdifferentiableAt (by simp)
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos (hoH z) (hoQ _)
      (D := (mfderiv 𝓘(ℂ) 𝓘(ℂ) m z).restrictScalars ℝ)
      (HasMFDerivAt.mfderiv (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        ⟨hdiff.hasMFDerivAt.1, hdiff.hasMFDerivAt.2.restrictScalars ℝ⟩) ?_
    have key : ∀ A : ℂ ≃ₗ[ℂ] ℂ, 0 < LinearMap.det (A.toLinearMap.restrictScalars ℝ) := by
      intro A
      rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
      exact (LinearEquiv.isUnit_det' A).ne_zero
    exact key ((hld z).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv

/-- On the open upper half-plane of `ℂ` the coordinate inverse has the identity as differential,
for the real model. -/
theorem hasMFDerivAt_ofComplex {z : ℂ} (hz : 0 < z.im) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.ofComplex z (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨(UpperHalfPlane.contMDiffAt_ofComplex (n := 1) hz).continuousAt, ?_⟩
  refine HasFDerivAt.hasFDerivWithinAt ?_
  refine (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq ?_
  simpa [writtenInExtChartAt, chartAt_self_eq, Function.comp_def] using
    UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hz

/-- Read on the open upper half-plane of `ℂ` the covering of a model is smooth. -/
theorem SurfaceModel.contMDiffOn_comp_ofComplex {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} (P : SurfaceModel o) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (P.proj ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im} :=
  P.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (contMDiffOn_real_of_complex
    fun _ hz => (UpperHalfPlane.contMDiffAt_ofComplex hz).contMDiffWithinAt)

/-- Read on the open upper half-plane of `ℂ` the covering of a model preserves orientation, so its
differential is bijective there. -/
theorem SurfaceModel.preservesAt_comp_ofComplex {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} (P : SurfaceModel o) {z : ℂ} (hz : 0 < z.im) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) planeOrientation).PreservesAt o
      (P.proj ∘ UpperHalfPlane.ofComplex) z := by
  obtain ⟨oH, hoH⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation ℍ
  refine (P.preserves oH hoH _).comp ?_
    ((P.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)) _)
    (hasMFDerivAt_ofComplex hz).mdifferentiableAt
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos (rfl : _ = planeOrientation) (hoH _)
    (hasMFDerivAt_ofComplex hz).mfderiv (by simp)

end Kleinian.Uniformisation

end
