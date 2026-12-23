import Canon.Export.Skein.StateBracket
import Canon.Lemmas.Export.Skein.FramingDeformation
import Canon.Lemmas.Export.Skein.StateSumValue
import Canon.Lemmas.Skein.Fibred.SkeinPosition
import Canon.Manifold.IBundle
import Canon.Skein.Module
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The Kauffman bracket as a linear map of the skein module

The diagram map of a fibred three-manifold followed by the coordinates in the basis of
multicurves is the bracket: by the state sum of the module of link diagrams, for any charts at
the crossings and any deformation of the framing.  So the bracket of a link does not depend on
the diagram, the discs and the resolutions.

## Main results

* `Export.exists_linearMap_isKauffmanBracket`: the map, with existence of the bracket.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Skein Skein.Fibred Skein.SurfaceDiagram Surface

-- the usual instance paths, which the larger imports would replace
attribute [local instance 10000] chartedSpaceSelf ChainCompletePartialOrder.toPartialOrder
  ChainCompletePartialOrder.instOfCompleteLattice HeytingAlgebra.toOrderBot

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I M} {p : M → F}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
private theorem isVerticalChart_iff {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} : IsVerticalChart o p e ψ ↔ IsFibreChart o p e ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.target_eq, h.contMDiff, h.preserves, h.injective, h.isInteriorPoint, h.proj,
      h.mem_range⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
private theorem isVerticallyFibred_iff : IsVerticallyFibred o p ↔ IsSmoothlyFibred o p := by
  simp only [IsVerticallyFibred, IsSmoothlyFibred, IsFibred, isVerticalChart_iff]

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
private theorem hasRegularShadows_iff {n : ℕ} {c : Fin n → ℝ → M} :
    HasRegularShadows o p c ↔ IsRegularOver o p c Set.univ := by
  simp only [HasRegularShadows, IsRegularOver, isVerticalChart_iff, Set.mem_univ, true_implies]

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
private theorem isVerticalPoint_iff {n : ℕ} {g : Fin n → ℝ × ℝ → M} {i : Fin n} {s : ℝ} :
    IsVerticalPoint o p g i s ↔ IsVerticalAt o p g i s := by
  simp only [IsVerticalPoint, IsVerticalAt, isVerticalChart_iff]

private theorem isCrossingDisc_iff {B : Set F} {D : SurfaceDiagram B} {x : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} :
    IsCrossingDisc D x e ↔ IsCrossingChart D x e :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
    fun h => ⟨h.isSmoothChart, h.mem_source, h.map_eq_zero, h.closedBall_subset, h.mem_iff,
      h.mark_eq⟩⟩

variable [T2Space F]

private theorem trivialCircles_eq (X : Set F) :
    trivialCircles X = {C | ∃ q ∈ X, C = connectedComponentIn X q ∧ BoundsSmoothDisk C} := by
  ext C
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, rfl, h⟩
  · rintro ⟨x, hx, rfl, h⟩
    exact ⟨⟨x, hx, rfl⟩, h⟩

private theorem nonTrivialPart_eq (X : Set F) :
    nonTrivialPart X =
      X \ ⋃₀ {C | ∃ q ∈ X, C = connectedComponentIn X q ∧ BoundsSmoothDisk C} := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    rintro ⟨_, ⟨q, -, rfl, hq⟩, hxq⟩
    exact hb (connectedComponentIn_eq hxq ▸ hq)
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun hb => hn ⟨_, ⟨x, hx, rfl, hb⟩, mem_connectedComponentIn hx⟩⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
private theorem isTwoSidedCircle_image {C : Set F} (φ : F ≃ₜ F) (h : IsTwoSidedCircle C) :
    IsTwoSidedCircle (φ '' C) := by
  obtain ⟨U, hU, hC, hUc, hn⟩ := h
  refine ⟨φ '' U, φ.isOpenMap U hU, Set.image_mono hC, hUc.image φ φ.continuous.continuousOn,
    fun hp => hn ?_⟩
  have := hp.image φ.symm φ.symm.continuous.continuousOn
  rwa [← Set.image_sdiff φ.injective, show φ.symm '' (φ '' (U \ C)) = U \ C from
    φ.toEquiv.symm_image_image _] at this

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
private theorem ncard_oneSidedCircles_image (φ : F ≃ₜ F) (X : Set F) :
    (oneSidedCircles (φ '' X)).ncard = (oneSidedCircles X).ncard := by
  have hsub : ∀ (ψ : F ≃ₜ F) (Y : Set F),
      Set.image ψ '' oneSidedCircles Y ⊆ oneSidedCircles (ψ '' Y) := by
    rintro ψ Y _ ⟨C, ⟨⟨x, hx, rfl⟩, hC⟩, rfl⟩
    refine ⟨⟨ψ x, Set.mem_image_of_mem ψ hx, (ψ.image_connectedComponentIn hx).symm⟩,
      fun h => hC ?_⟩
    have h' := isTwoSidedCircle_image ψ.symm h
    rwa [show ψ.symm '' (ψ '' connectedComponentIn Y x) = connectedComponentIn Y x from
      ψ.toEquiv.symm_image_image _] at h'
  have heq : oneSidedCircles (φ '' X) = Set.image φ '' oneSidedCircles X := by
    refine Set.Subset.antisymm (fun C hC => ?_) (hsub φ X)
    refine ⟨φ.symm '' C, ?_, φ.toEquiv.image_symm_image C⟩
    have h := hsub φ.symm (φ '' X) (Set.mem_image_of_mem _ hC)
    rwa [show φ.symm '' (φ '' X) = X from φ.toEquiv.symm_image_image X] at h
  rw [heq, Set.ncard_image_of_injective _ φ.injective.image_injective]

private theorem ncard_oneSidedCircles_of_smoothIsotopic {C D : Set F} (h : SmoothIsotopic C D) :
    (oneSidedCircles C).ncard = (oneSidedCircles D).ncard := by
  obtain ⟨Φ, hfst, -, rfl⟩ := h
  have hsymm : ∀ x, (Φ.symm x).1 = x.1 := fun x => by
    have := hfst (Φ.symm x)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  let φ : F ≃ₜ F :=
    { toFun := fun q => (Φ (1, q)).2
      invFun := fun q => (Φ.symm (1, q)).2
      left_inv := fun q => by
        show (Φ.symm (1, (Φ (1, q)).2)).2 = q
        rw [show ((1 : ℝ), (Φ (1, q)).2) = Φ (1, q) from Prod.ext (hfst (1, q)).symm rfl,
          Φ.symm_apply_apply]
      right_inv := fun q => by
        show (Φ (1, (Φ.symm (1, q)).2)).2 = q
        rw [show ((1 : ℝ), (Φ.symm (1, q)).2) = Φ.symm (1, q) from Prod.ext (hsymm (1, q)).symm rfl,
          Φ.apply_symm_apply]
      continuous_toFun := (Φ.continuous.comp (by fun_prop)).snd
      continuous_invFun := (Φ.symm.continuous.comp (by fun_prop)).snd }
  exact (ncard_oneSidedCircles_image φ C).symm

/-- The number of one-sided circles of an isotopy class of multicurves. -/
private def oneSidedCount (c : SmoothMulticurveClass F) : ℕ :=
  Quot.lift (r := fun C D : {C : Set F // IsSmoothMulticurve C} =>
      SmoothIsotopic (C : Set F) D) (fun C => (oneSidedCircles (C : Set F)).ncard)
    (fun _ _ h => ncard_oneSidedCircles_of_smoothIsotopic h) c

end Translation

/-- In an interval bundle over a surface every link with regular projection has a Kauffman
bracket, and one linear map of the skein module gives all the brackets. -/
theorem exists_linearMap_isKauffmanBracket
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : Skein.SkeinModule o R A →ₗ[R] (Surface.SmoothMulticurveClass F →₀ R),
      ∀ (L : Skein.FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M),
        IsRegularProjection o p L b →
          (∃ g, IsKauffmanBracket o p R A L b g) ∧
            ∀ g, IsKauffmanBracket o p R A L b g → f (Skein.SkeinModule.mk o R A L) = g := by
  classical
  have hp : IsSmoothlyFibred o p := isSmoothlyFibred_of_isSectioned
    (isFibred_of_isIBundleWithZeroSection hE (by simp) hps o) hps.isSectioned
  obtain ⟨f, hf⟩ := exists_linearMap_stateSum hp R A
  let u : SmoothMulticurveClass F → Rˣ := fun c => (-(A ^ 3)) ^ (-((oneSidedCount c : ℤ) / 2))
  let T : (SmoothMulticurveClass F →₀ R) →ₗ[R] (SmoothMulticurveClass F →₀ R) :=
    Finsupp.linearCombination R fun c => Finsupp.single c (u c : R)
  refine ⟨T.comp f, fun L n b hproj => ?_⟩
  obtain ⟨-, hb, hL, hreg⟩ := hproj
  have hreg' := hasRegularShadows_iff.1 hreg
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hD⟩ := exists_isShadowDiagram hp (isCoreSystem_of_isBandFamily hb) hreg'
    obtain ⟨G, hG, hG0, hg, hcore⟩ := exists_isGermFamily_isRegularGerm hp.1 hb.isBandGerm hreg'
    obtain ⟨h, hh⟩ := hg.exists_isHalfTwistNumber hp
    set t := D.finite_crossings.toFinset with ht
    have htD : (t : Set F) = D.crossings := D.finite_crossings.coe_toFinset
    obtain ⟨e, he, hde⟩ := exists_pairwiseDisjoint_crossingCharts (s := t) htD.le
      (U := fun _ => Set.univ) fun _ _ => Filter.univ_mem
    have hres : ∀ S : Finset F, ∃ D' : SurfaceDiagram (∅ : Set F),
        IsResolution D D' e t (fun x => if x ∈ S then smoothingB else smoothingA) ∧
        D'.crossings = ∅ := fun S => by
      obtain ⟨D', h1, h2⟩ := exists_isResolution (s := t)
        (P := fun x => if x ∈ S then smoothingB else smoothingA) (fun x _ => by
          split_ifs
          exacts [isPicture_smoothingB, isPicture_smoothingA]) (fun x hx => (he x hx).1) hde
      exact ⟨D', h1, by rw [h2, htD, Set.sdiff_self]⟩
    choose Dst hDst h0 using hres
    refine ⟨_, ⟨isVerticallyFibred_iff.2 hp, hb, hL, hreg⟩, D, h, t, Dst,
      fun S => SmoothMulticurveClass.mk _ (isSmoothMulticurve_carrier_diff_discs (h0 S)),
      ?_, ?_, htD, fun S hS => ⟨?_, ?_⟩, rfl⟩
    · exact ⟨isVerticallyFibred_iff.2 hp, isCoreSystem_of_isBandFamily hb, hreg, hD.1,
        fun e ψ he => hD.2 e ψ (isVerticalChart_iff.1 he)⟩
    · obtain ⟨V, σ, hV, hσ, hsum⟩ := hh
      refine ⟨isVerticallyFibred_iff.2 hp, G, isFramingDeformation_of_isGermFamily hG, hG0,
        fun u _ => hcore u, hreg,
        fun e ψ he => hg.2.2 e ψ (isVerticalChart_iff.1 he), V, σ, fun x => ?_,
        fun x hx e ψ he => hσ x hx e ψ (isVerticalChart_iff.1 he), hsum⟩
      rw [isVerticalPoint_iff]
      exact hV x
    · have hres := hDst S
      refine ⟨?_, h0 S, e, fun x hx => isCrossingDisc_iff.2 (he x (htD.symm.subset hx)).1,
        htD ▸ hde, fun x hx q hq => ?_, fun q hq => (hres.2 q fun x hx => hq x (htD.subset hx)).1⟩
      · exact fun x hx => htD.subset (Finset.mem_powerset.1 hS hx)
      · have h1 := (hres.1 x (htD.symm.subset hx) q hq).1
        beta_reduce at h1
        exact ⟨fun hxS => by rwa [if_pos (Finset.mem_coe.1 hxS)] at h1,
          fun hxS => by rwa [if_neg fun hm => hxS (Finset.mem_coe.2 hm)] at h1⟩
    · rw [nonTrivialPart_eq]
      exact ⟨_, rfl⟩
  · rintro g ⟨-, D, h, t, res, cls, hD, hh, htD, hres, rfl⟩
    obtain ⟨-, hc, -, hcar, hmark⟩ := hD
    obtain ⟨-, G, hG', hG0, hcore, -, hsimple, V, σ, hV, hσ, hsum⟩ := hh
    have hG := hG'.isGermFamily (by rw [hG0]; exact hb.2.1)
    have hfun : (fun i u => G 1 i (u, 0)) = fun i u => b i (u, 0) :=
      funext fun i => funext fun u => hcore 1 (Set.right_mem_Icc.2 zero_le_one) i u
    have hD' : IsShadowDiagram o p (fun i u => G 1 i (u, 0)) D := by
      rw [hfun]
      exact ⟨hcar, fun e ψ he => hmark e ψ (isVerticalChart_iff.2 he)⟩
    have hg : IsRegularGerm o p (G 1) :=
      ⟨hG.2 1 (Set.right_mem_Icc.2 zero_le_one), hfun.symm ▸ hreg',
        fun e ψ he => hsimple e ψ (isVerticalChart_iff.2 he)⟩
    have hh' : IsHalfTwistNumber o p (G 1) h := by
      refine ⟨V, σ, fun x => ?_, fun x hx e ψ he => hσ x hx e ψ (isVerticalChart_iff.2 he), hsum⟩
      rw [← isVerticalPoint_iff]
      exact hV x
    have hreach : Reaches I L (G 1) := ⟨G, hG, hG0.symm ▸ hb, hG0.symm ▸ hL, rfl⟩
    -- compare the chosen resolutions, at complementary states, with resolutions in one system
    -- of charts
    obtain ⟨e, he, hde⟩ := exists_pairwiseDisjoint_crossingCharts (s := t) htD.le
      (U := fun _ => Set.univ) fun _ _ => Filter.univ_mem
    have key : ∀ S : Finset F, ∃ (D' : SurfaceDiagram (∅ : Set F)),
        IsResolution D D' e t (fun x => if x ∈ S then smoothingA else smoothingB) ∧
        D'.crossings = ∅ ∧ (S ∈ t.powerset → D'.IsotopicB (res (t \ S))) := fun S => by
      obtain ⟨D', h1, h2⟩ := exists_isResolution (s := t)
        (P := fun x => if x ∈ S then smoothingA else smoothingB) (fun x _ => by
          split_ifs
          exacts [isPicture_smoothingA, isPicture_smoothingB]) (fun x hx => (he x hx).1) hde
      refine ⟨D', h1, by rw [h2, htD, Set.sdiff_self], fun _ => ?_⟩
      obtain ⟨⟨-, hr0, e', he', hde', hin, hout⟩, -⟩ :=
        hres (t \ S) (Finset.mem_powerset.2 Finset.sdiff_subset)
      have hr : IsResolution D (res (t \ S)) e' t
          fun x => if x ∈ S then smoothingA else smoothingB := by
        refine isResolution_of_carrier (fun x hx => isCrossingDisc_iff.1 (he' x (htD.subset hx)))
          htD.symm.le hr0 (fun x hx q hq => ?_) fun q hq => hout q fun x hx => hq x
            (htD.symm.subset hx)
        obtain ⟨hB, hA⟩ := hin x (htD.subset hx) q hq
        split_ifs with hxS
        exacts [hA fun hm => (Finset.mem_sdiff.1 (Finset.mem_coe.1 hm)).2 hxS,
          hB (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hx, hxS⟩))]
      exact h1.isotopicB (Set.empty_subset _) (fun x _ => by
        split_ifs
        exacts [isPicture_smoothingA, isPicture_smoothingB]) (fun x hx => (he x hx).1)
        (fun x hx => isCrossingDisc_iff.1 (he' x (htD.subset hx))) hde (htD.symm ▸ hde') hr
    choose Dst hDst h0 hiso using key
    rw [LinearMap.comp_apply, hf L n (G 1) hreach hg D h hD' hh' e t (fun x hx => (he x hx).1) hde
      Dst (fun S _ => hDst S) h0, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_nbij' (t \ ·) (t \ ·) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS))
      (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)) fun S hS => ?_
    have hS' := Finset.mem_powerset.1 hS
    obtain ⟨⟨-, hr0, -⟩, hcls⟩ := hres (t \ S) (Finset.mem_powerset.2 Finset.sdiff_subset)
    obtain ⟨hm, hmk⟩ := hcls
    have hi := hiso S hS
    have hl : (loops IsTrivialLoop (Dst S)).ncard = (loops IsTrivialLoop (res (t \ S))).ncard :=
      hi.ncard_loops isotopyInvariant_isTrivialLoop
    rw [loops_isTrivialLoop (h0 S), loops_isTrivialLoop hr0] at hl
    have hcnt : oneSidedCount (cls (t \ S)) =
        (oneSidedCircles (nonTrivialPart (res (t \ S)).carrier)).ncard := by rw [← hmk]; rfl
    have hcl : SmoothMulticurveClass.mk _ (isSmoothMulticurve_carrier_diff_discs (h0 S)) =
        cls (t \ S) := by
      rw [← hmk]
      refine (SmoothMulticurveClass.mk_eq_mk_iff _ hm).2 ?_
      have hs := (hi.strip isotopyInvariant_isTrivialLoop)
      have := (isotopic_iff_smoothIsotopic (D := strip IsTrivialLoop (Dst S))
        (D' := strip IsTrivialLoop (res (t \ S))) (by rw [crossings_strip, h0 S])
        (by rw [crossings_strip, hr0])).1 hs
      rw [carrier_strip, carrier_strip, loops_isTrivialLoop (h0 S), loops_isTrivialLoop hr0] at this
      rw [nonTrivialPart_eq]
      exact this
    have hcard : (t.card : ℤ) - 2 * ((t \ S).card : ℤ) = 2 * (S.card : ℤ) - t.card := by
      rw [Finset.card_sdiff_of_subset hS', Nat.cast_sub (Finset.card_le_card hS')]
      ring
    rw [hl, trivialCircles_eq, hcl, map_smul, map_smul, Finsupp.linearCombination_single,
      one_smul, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, framingFactor, hcard]
    congr 1
    simp only [u, hcnt, sub_eq_add_neg, zpow_add, Units.val_mul, smul_eq_mul]
    ring

end Export
