import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementClasses
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomeomorphPush
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryFirstHomology

/-!
# Cohomology classes read on surgery gluings

A homomorphism from the fundamental group of a manifold to an abelian group, read on the feet of
the frames, is a class on the positive frames that vanishes on turns, and on a surgery every such
class is one of exactly one homomorphism.  Its values on the positive meridians are the values of
the class on a gluing along any isotopic link of space, and a homeomorphism that preserves
orientation carries it as some diffeomorphism does.

## Main definitions

* `SpinModular.cohomologyClass o x₀ h`: the homomorphism read on the feet of the frames.

## Main results

* `SpinModular.existsUnique_hom_spatial`
* `SpinModular.existsUnique_cohomologyClass`
* `SpinModular.exists_gluing_isMeridianClassValue_iff`
* `SpinModular.exists_diffeomorph_cohomologyClass`
-/

noncomputable section

open Module Set Function Metric Filter Matrix
open scoped Manifold ContDiff Real Topology

universe w

namespace SpinModular

open Canon
open Canon.Skein.FrameParity (E3)
open Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M]

section Spatial

variable {o : ManifoldOrientation (𝓡 3) M} {A : Type*} [AddCommGroup A] {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {v : Fin F.numComponents → A}

/-- The homomorphisms on the first homology of a surgery are the families of linking coefficients
that the linking matrix annihilates. -/
theorem existsUnique_hom_spatial (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hv : ∀ i, ∑ j, F.linkingMatrix i j • v j = 0) :
    ∃! u : singularHomology 1 M →+ A,
      HasLinkingValues F.toLink (u.comp (singularHomologyMap 1 g.spatial)) v := by
  have := ChartedSpace.locallyPathConnectedSpace E3 M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := isPathConnected_iff_pathConnectedSpace.1 F.toLink.isPathConnected_complement
  obtain ⟨x₁⟩ := (inferInstance : Nonempty ↥F.toLink.complement)
  obtain ⟨φ, hφ, hker, hfac⟩ := exists_homologyPresentation hτ g (F.toLink.complementMap x₁)
  have key : ∀ l : Path x₁ x₁,
      hurewiczHom (g.spatial x₁) (φ (F.toLink.angleHom (F.toLink.complementMap x₁)
          (FundamentalGroup.map F.toLink.complementMap x₁
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))).toAdd) =
        singularHomologyMap 1 g.spatial (hurewiczHom x₁ (abelianizedClass
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))) := fun l => by
    rw [singularHomologyMap_hurewiczHom_loop, hfac]
    rfl
  let V : (Fin F.numComponents → ℤ) →+ A := AddMonoidHom.mk' (fun x => ∑ j, x j • v j)
    fun x y => by simp [add_smul, Finset.sum_add_distrib]
  let V' : AbelianizedFundamentalGroup M (g.exteriorMap (F.toLink.complementMap x₁)) →+ A :=
    φ.liftOfSurjective hφ ⟨V, fun x hx => by
      obtain ⟨w, rfl⟩ := (hker x).1 hx
      show ∑ j, (∑ k, F.linkingMatrix j k * w k) • v j = 0
      simp_rw [Finset.sum_smul, mul_comm _ (w _), mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.smul_sum, ← (by simp_rw [F.isSymm_linkingMatrix.apply k] :
        ∑ j, F.linkingMatrix k j • v j = ∑ j, F.linkingMatrix j k • v j), hv k, smul_zero]⟩
  have hV' : ∀ x, V' (φ x) = ∑ j, x j • v j := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  let e := AddEquiv.ofBijective (hurewiczHom (g.spatial x₁))
    EulerSpider.bijective_hurewiczHom
  let u : singularHomology 1 M →+ A := V'.comp e.symm.toAddMonoidHom
  have hu : ∀ a, u (hurewiczHom (g.spatial x₁) a) = V' a := fun a =>
    congrArg V' (e.symm_apply_apply a)
  have hval : HasLinkingValues F.toLink (u.comp (singularHomologyMap 1 g.spatial)) v := by
    intro d γ hγ hd
    let l : Path (d 1) (d 1) := circlePath.map d.continuous
    let a := PathConnectedSpace.somePath x₁ (d 1)
    have h1 : closedCurveClass d = hurewiczHom x₁ (abelianizedClass (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((a.trans l).trans a.symm)))) := by
      rw [closedCurveClass_eq_loopHomologyClass, hurewiczHom_conj a l]
      rfl
    have h2 : F.toLink.angleHom (F.toLink.complementMap x₁) (FundamentalGroup.map
        F.toLink.complementMap x₁ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((a.trans l).trans a.symm)))) =
        F.toLink.angleHom (F.toLink.complementMap (d 1)) (FundamentalGroup.map
          F.toLink.complementMap (d 1)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) := by
      refine Eq.trans ?_ (angleHom_trans_conj F.toLink (a.map F.toLink.complementMap.continuous)
        (l.map F.toLink.complementMap.continuous))
      refine congrArg _ (congrArg (fun p => FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p)) ?_)
      show ((a.trans l).trans a.symm).map F.toLink.complementMap.continuous = _
      rw [Path.map_trans, Path.map_trans, Path.map_symm]
    rw [AddMonoidHom.comp_apply, h1, ← key]
    refine (hu _).trans ((hV' _).trans ?_)
    rw [h2]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun n : ℤ => n • v i)
      (F.toLink.isLinkingHom_angleHom (d 1) γ hγ l (fun t => hd t) i)
  refine ⟨u, hval, fun u' hu' => AddMonoidHom.ext fun z => ?_⟩
  obtain ⟨b, rfl⟩ := EulerSpider.bijective_hurewiczHom (x := g.spatial x₁).2 z
  obtain ⟨y, rfl⟩ := hφ b
  obtain ⟨γ, rfl⟩ := F.toLink.exists_angleHom_eq x₁ y
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) = γ := by rw [hl]
  rw [key]
  exact DFunLike.congr_fun
    ((existsUnique_hom_linkingValues hτ.1 v).unique hu' hval) _

end Spatial

variable {o : Manifold.Orientation (𝓡 3) M} {G : Type*} [CommGroup G]

/-- A homomorphism from the fundamental group, read on the feet of the positive frames. -/
def cohomologyClass (o : Manifold.Orientation (𝓡 3) M) (x₀ : M)
    (h : FundamentalGroup M x₀ →* G) :
    singularHomology 1 (PositiveFrames o.toOther 3) →+ Additive G :=
  haveI := ChartedSpace.locallyPathConnectedSpace E3 M
  haveI : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  (homologyHomEquiv x₀ h).comp (singularHomologyMap 1 (PositiveFrames.foot o.toOther 3))

/-- The class of a homomorphism has on a loop of frames the value of the homomorphism on an
element representing the curve of the feet. -/
theorem cohomologyClass_closedCurveClass {x₀ : M} (h : FundamentalGroup M x₀ →* G)
    {γ : C(Circle, PositiveFrames o.toOther 3)} {u : FundamentalGroup M x₀}
    (hu : FundamentalGroup.RepresentsLoop u ((PositiveFrames.foot o.toOther 3).comp γ)) :
    cohomologyClass o x₀ h (closedCurveClass γ) = Additive.ofMul (h u) := by
  have := ChartedSpace.locallyPathConnectedSpace E3 M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  rw [cohomologyClass, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  exact homologyHomEquiv_closedCurveClass x₀ h hu

/-- The class of a homomorphism vanishes on turns. -/
theorem cohomologyClass_planeTurn {x₀ : M} (h : FundamentalGroup M x₀ →* G)
    (γ : C(Circle, PositiveFrames o.toOther 3)) (hγ : IsPlaneTurn γ) :
    cohomologyClass o x₀ h (closedCurveClass γ) = 0 := by
  obtain ⟨x, hx⟩ := hγ.foot_const
  rw [cohomologyClass, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, hx,
    closedCurveClass_const, map_zero]

section Gluing

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- On the coordinate frame of the exterior the class of a homomorphism is the homomorphism on
the spatial part. -/
theorem cohomologyClass_comp_exteriorFrame [PathConnectedSpace M]
    (g : F.toLink.IsSurgeryGluing o.toOther τ ψ σ) {x₀ : M} (h : FundamentalGroup M x₀ →* G) :
    (cohomologyClass o x₀ h).comp (singularHomologyMap 1 g.exteriorFrame) =
      (homologyHomEquiv x₀ h).comp (singularHomologyMap 1 g.spatial) := by
  refine AddMonoidHom.ext fun z => congrArg (homologyHomEquiv x₀ h) ?_
  rw [← singularHomologyMap_comp]
  rfl

/-- On a surgery every class that vanishes on turns is the class of exactly one homomorphism. -/
theorem existsUnique_cohomologyClass (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o.toOther τ ψ σ) (x₀ : M)
    {s : singularHomology 1 (PositiveFrames o.toOther 3) →+ Additive G}
    (hs : ∀ γ, IsPlaneTurn γ → s (closedCurveClass γ) = 0) :
    ∃! h : FundamentalGroup M x₀ →* G, cohomologyClass o x₀ h = s := by
  have := ChartedSpace.locallyPathConnectedSpace E3 M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have h0 : (0 : Additive G) + 0 = 0 := add_zero 0
  obtain ⟨v, ⟨hv, hlv⟩, -⟩ := existsUnique_surgeryValues h0 hs hτ g
  have hlv' : ∀ i, ∑ j, F.linkingMatrix i j • v j = 0 := fun i => (hlv i).trans (smul_zero _)
  obtain ⟨u, hu, huniq⟩ := existsUnique_hom_spatial hτ g hlv'
  refine ⟨(homologyHomEquiv x₀).symm u, ?_, fun h' hh' => ?_⟩
  · refine (existsUnique_class_surgeryValues h0 hτ g hlv).unique
      ⟨fun γ hγ => cohomologyClass_planeTurn _ γ hγ, ?_⟩ ⟨hs, hv⟩
    rwa [hasSurgeryValues_iff h0 (cohomologyClass_planeTurn _) g,
      cohomologyClass_comp_exteriorFrame g, Equiv.apply_symm_apply]
  · refine (homologyHomEquiv x₀).eq_symm_apply.2 (huniq _ ?_)
    show HasLinkingValues F.toLink ((homologyHomEquiv x₀ h').comp _) v
    rw [← cohomologyClass_comp_exteriorFrame g,
      show cohomologyClass o x₀ h' = s from hh']
    exact (hasSurgeryValues_iff h0 hs g).1 hv

end Gluing

section Presentation

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The values of a homomorphism on the positive meridians are those of its class on a gluing
along a tube of an isotopic link in space. -/
theorem exists_gluing_isMeridianClassValue_iff [T2Space M] [CompactSpace M]
    (h : Kirby.IsSurgeryExterior L T M o g) {L₀ : Knot.Link (𝓡 3) E3 m} {v : Fin m → ℝ → E3}
    {hv : ∀ i, IsFraming (L₀.toPeriodOne.curve i) (v i)} (hiso : L.toLink.IsotopicB L₀.toSphere)
    (hfr : ∀ i, (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i = L.framing i) :
    ∃ (τ : Fin m → ℝ × ℂ → E3) (ψ : SphereThree → M) (σ : Fin m → ℝ × ℂ → M),
      L₀.toPeriodOne.HasTubeFramings τ
        (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber ∧
      L₀.toPeriodOne.IsSurgeryGluing o.toOther τ ψ σ ∧
      ∀ {G : Type w} [CommGroup G] (x₀ : M) (η : FundamentalGroup M x₀ →* G) (d : Fin m → G),
        (∀ i, Kirby.IsMeridianClassValue η g T i (d i)) ↔
          HasSurgeryValues (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink) ψ (0 : Additive G)
            (cohomologyClass o x₀ η) (Additive.ofMul ∘ d) := by
  obtain ⟨τ, ψ, σ, Θ, D, hτ, hg, -, hD, hgψ, -, hDα⟩ := exists_meridianGluing.{w} h hiso hfr
  set F : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  refine ⟨τ, ψ, σ, hτ, hg, fun {G} _ x₀ η d => ?_⟩
  have := ChartedSpace.locallyPathConnectedSpace E3 M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have h0 : (0 : Additive G) + 0 = 0 := add_zero 0
  rw [hasSurgeryValues_iff (F := F) h0 (cohomologyClass_planeTurn η) hg,
    cohomologyClass_comp_exteriorFrame (F := F) hg]
  set α := (homologyHomEquiv x₀ η).comp (singularHomologyMap 1 (hg.spatial (L := F.toLink)))
  obtain ⟨u, hu, huniq⟩ := existsUnique_linkingValues hg.tubes α
  have hgμ : ∀ i z, g (T.positiveMeridian i z) = hg.spatial (D i z) := fun i z => by
    rw [(hgψ i z).eq_of_nhds]
    exact congrArg ψ (hD i z)
  have key : ∀ i (γ : C(Circle, M)), (∀ z, γ z = g (T.positiveMeridian i z)) →
      ∀ a : FundamentalGroup M x₀, FundamentalGroup.RepresentsLoop a γ →
        Additive.ofMul (η a) = u i := fun i γ hγ a ha => by
    rw [← homologyHomEquiv_closedCurveClass x₀ η ha, ← hDα i hu]
    show _ = homologyHomEquiv x₀ η (singularHomologyMap 1 hg.spatial (closedCurveClass (D i)))
    rw [singularHomologyMap_closedCurveClass]
    exact congrArg (fun γ => homologyHomEquiv x₀ η (closedCurveClass γ))
      (ContinuousMap.ext fun z => (hγ z).trans (hgμ i z))
  constructor
  · intro hd
    suffices Additive.ofMul ∘ d = u from this ▸ hu
    funext i
    obtain ⟨γ, a, hγ, ha, hv⟩ := hd i
    rw [← key i γ hγ a ha, Function.comp_apply, hv]
  · intro hd i
    let γ : C(Circle, M) := hg.spatial.comp (D i)
    obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop x₀ γ
    have hγ : ∀ z, γ z = g (T.positiveMeridian i z) := fun z => (hgμ i z).symm
    exact ⟨γ, a, hγ, ha,
      Additive.ofMul.injective ((key i γ hγ a ha).trans (congrFun (huniq _ hd) i).symm)⟩

end Presentation

section Homeomorph

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
  [ConnectedSpace M'] {o' : Manifold.Orientation (𝓡 3) M'}

/-- A homeomorphism of closed manifolds that preserves orientation carries homomorphisms as some
orientation-preserving diffeomorphism carries their classes. -/
theorem exists_diffeomorph_cohomologyClass [T2Space M] [CompactSpace M] [T2Space M']
    [CompactSpace M'] (f : M ≃ₜ M') (hf : o.HomeomorphPreserves o' f) :
    ∃ (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hΦ : IsOrientationPreserving o.toOther o'.toOther Φ),
      ∀ (x₀ : M) (h' : FundamentalGroup M' (f x₀) →* G),
        pullbackClass Φ hΦ (cohomologyClass o' (f x₀) h') =
          cohomologyClass o x₀ (h'.comp (FundamentalGroup.map (f : C(M, M')) x₀)) := by
  obtain ⟨φ, hφ, -, hreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f (K := ∅)
    isCompact_univ isClosed_empty (empty_subset _) isOpen_univ subset_rfl
  obtain ⟨K, -, -⟩ := hφ.exists_homotopy
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ.trans f) := fun x => hreg (.inl (mem_univ x))
  let Φ := hl.diffeomorphOfBijective (φ.trans f).bijective
  have hhom : ContinuousMap.Homotopic (f : C(M, M')) ⟨Φ, Φ.continuous⟩ :=
    (ContinuousMap.Homotopic.refl (f : C(M, M'))).comp
      (show ContinuousMap.Homotopic (ContinuousMap.id M) (φ : C(M, M)) from ⟨K⟩)
  have hΦ : IsOrientationPreserving o.toOther o'.toOther Φ :=
    isOrientationPreserving_of_homotopic_comp ((o.homeomorphPreserves_toOther_iff o' f).2 hf)
      Φ o'.toOther (ContinuousMap.id M') (p := f (Classical.arbitrary M)) (fun _ hy => hy)
      mdifferentiableAt_id (by simp [Canon.differential]; exact Function.bijective_id) hhom
  refine ⟨Φ, hΦ, fun x₀ h' => ?_⟩
  have := ChartedSpace.locallyPathConnectedSpace E3 M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := ChartedSpace.locallyPathConnectedSpace E3 M'
  have : PathConnectedSpace M' := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  refine addMonoidHom_ext_closedCurveClass fun γ => ?_
  let δ := (PositiveFrames.foot o.toOther 3).comp γ
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop x₀ δ
  rw [pullbackClass, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
    cohomologyClass, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
    cohomologyClass_closedCurveClass _ ha, MonoidHom.comp_apply,
    ← homologyHomEquiv_closedCurveClass (f x₀) h' (ha.map (f : C(M, M')))]
  exact congrArg (homologyHomEquiv (f x₀) h') (closedCurveClass_eq_of_homotopic
    (hhom.comp (ContinuousMap.Homotopic.refl δ))).symm

end Homeomorph

end SpinModular

end
