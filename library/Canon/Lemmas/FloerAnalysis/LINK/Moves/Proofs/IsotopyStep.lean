/-
A short step keeps the minus complex of numbered diagrams, given the computations in its bands.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ISO.Step
import Canon.Lemmas.FloerAnalysis.ISO.BandQuadrupleModel
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Isotopy
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Filtering
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TopCycle
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TranslateSplitting
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleCondition
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.IsotopyModels

/-!
# Short steps of numbered diagrams

The band quadruple of a short step is used as for doubly pointed diagrams.  Its top generator has
periodic classes of all jumps, is a hat cycle at generic paths by the computations in the bands
and has the greatest degree, so it is a cycle of the minus complex at the numbered basepoints.
The periodic domains of the quadruple are those of its first pair away from the bands, so their
multiplicities sum to zero over the further points of every component when those of the first
pair do.  So the triangles through the top compare the minus complexes of the two ends of the
step, since a short step keeps the hat complex.

## Main results

* `FloerAnalysis.Link.LinkPointed.isotopyInputs_of_models`: what isotopies take.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Isotopy

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- A diagram of the class with the upper circles parametrised again is one of the class and has
an equivalent minus complex. -/
private theorem upper_of_range_eq {V : LinkPointed k → Prop}
    (hvalid : ∀ P, V P → P.IsValid comp)
    (hiso : ∀ P Q, V P → P.IsIsotopic Q → Q.D.IsAdmissible → V Q)
    (hrefl : ∀ R : LinkPointed k, V R → AreEquivalentForGoodPaths comp IsGood R R)
    (P : LinkPointed k) (hz : ∀ i, P.z i ∉ circleSet P.D.lower)
    {x y : Fin P.D.d → Circle → P.D.Surface} (hxf : IsDiagramFamily P.D x)
    (hxx : CurveFamily.Crosses P.D.lower x) (hyf : IsDiagramFamily P.D y)
    (hyx : CurveFamily.Crosses P.D.lower y) (hr : range (range ∘ y) = range (range ∘ x))
    (ha : (withCircles (isDiagramFamily_lower P.D) hyf hyx).IsAdmissible)
    (hVx : V (P.withDiagramFamilies (isDiagramFamily_lower P.D) hxf hxx)) :
    V (P.withDiagramFamilies (isDiagramFamily_lower P.D) hyf hyx) ∧
      AreEquivalentForGoodPaths comp IsGood (P.withDiagramFamilies (isDiagramFamily_lower P.D) hxf hxx)
        (P.withDiagramFamilies (isDiagramFamily_lower P.D) hyf hyx) := by
  have hoffx := fun i => (hvalid _ hVx).z_mem_offCurves i
  have hd : ∀ {s : Fin P.D.d → Circle → P.D.Surface}, (∀ m, P.D.w m ∉ circleSet s) →
      (∀ i, P.z i ∉ circleSet s) → ∀ i,
        Disjoint (range (s i)) (range P.D.w ∪ range P.z) := fun {s} hws hzs' i =>
    disjoint_left.2 fun p hp hp' => by
      rcases hp' with ⟨m, rfl⟩ | ⟨a, rfl⟩
      exacts [hws m (mem_iUnion.2 ⟨i, hp⟩), hzs' a (mem_iUnion.2 ⟨i, hp⟩)]
  have hVy : V (P.withDiagramFamilies (isDiagramFamily_lower P.D) hyf hyx) := by
    refine hiso _ _ hVx ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun i => ⟨rfl, rfl⟩,
      ⟨fun i p => P.D.lower i p.2, fun i =>
        (P.D.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl, fun _ _ =>
        ⟨fun i => ⟨P.D.lower_isSmoothEmbedding i,
          hd (isDiagramFamily_lower P.D).w_notMem hz i⟩, P.D.lower_disjoint⟩⟩,
      ⟨fun i p => x i p.2, fun i => (hxf.isSmoothEmbedding i).contMDiff.comp contMDiff_snd,
        rfl, hr.symm, fun _ _ => ⟨fun i => ⟨hxf.isSmoothEmbedding i,
          hd hxf.w_notMem (fun a ha' => hoffx a (Or.inr ha')) i⟩, hxf.disjoint⟩⟩⟩ ha
  exact ⟨hVy, areEquivalentForGoodPaths_of_biholomorphism (hrefl _ hVx) (hrefl _ hVy)
    (Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞) rfl hr.symm (fun _ => rfl) (fun _ => rfl)
    (hvalid _ hVy)⟩

/-- The top of a band model whose first pair vanishes on periodic domains over every component
compares the minus complexes of the first two pairs, given the computations in the bands, the
triangles that count into the minus complexes and squares zero at good paths. -/
private theorem hasTriangleEquivalence_bandTop (P : LinkPointed k) [DecidableEq P.D.Surface]
    (hzinj : Injective P.z) {Q : Set P.D.Surface} {G : Fin P.D.d → ℝ × ℝ → P.D.Surface}
    {u u' : ℝ × ℝ}
    (h : IsBandModel P.D ((Finset.univ.image P.z : Finset P.D.Surface) : Set P.D.Surface) Q G
      ![0, u, u'])
    (hz : ∀ i, P.z i ∉ circleSet P.D.lower) (C : BandComputations h)
    (hnull : ∀ j, ((bandQuadruple h).pair 0 1 (by decide)).VanishesOnPeriodic
      (P.componentPoints comp j))
    (h₁ : (ofPair (bandQuadruple h) P.w P.z P.w_injective P.range_w 0 1 (by decide)).IsValid comp)
    (h₂ : (ofPair (bandQuadruple h) P.w P.z P.w_injective P.range_w 0 2 (by decide)).IsValid comp)
    (Δ : MultiAnalyticData (bandQuadruple h))
    (hends : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
      MinusTriangle.Ends (range ∘ (bandQuadruple h).curve 0) (range ∘ (bandQuadruple h).curve 1)
        (range ∘ (bandQuadruple h).curve 2) (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (bandQuadruple h).w)
    (hsq₁ : ∀ K, IsGood (ofPair (bandQuadruple h) P.w P.z P.w_injective P.range_w 0 1 (by decide))
        (Δ.pairData 0 1 (by decide)) K →
      (ofPair (bandQuadruple h) P.w P.z P.w_injective P.range_w 0 1 (by decide)).differential K ∘ₗ
        (ofPair (bandQuadruple h) P.w P.z P.w_injective P.range_w 0 1 (by decide)).differential K = 0)
    (hsq₂ : ∀ K, IsGood (ofPair (bandQuadruple h) P.w P.z P.w_injective P.range_w 0 2 (by decide))
        (Δ.pairData 0 2 (by decide)) K →
      (ofPair (bandQuadruple h) P.w P.z P.w_injective P.range_w 0 2 (by decide)).differential K ∘ₗ
        (ofPair (bandQuadruple h) P.w P.z P.w_injective P.range_w 0 2 (by decide)).differential K = 0) :
    HasTriangleEquivalence comp (bandQuadruple h) P.w P.z P.w_injective P.range_w Δ
      (bandTop h 0 1) := by
  have hout : ∀ (a : Fin k) i (p : ℝ × ℝ), p ∈ bandStrip → G i p ≠ P.z a := fun a i p hp e =>
    h.bands.notMem i p (abs_lt.2 hp.2)
      (Or.inl (Or.inr (by rw [e, Finset.coe_image, Finset.coe_univ, image_univ]; exact ⟨a, rfl⟩)))
  have hsum : ∀ (j : Fin r) (φ : P.D.Surface → ℤ), (bandQuadruple h).IsMultiPeriodicDomain φ →
      ∑ i ∈ Finset.univ.filter (fun i => comp i = j), φ (P.z i) = 0 := fun j φ hφ => by
    have := (isBandFamilies_bandQuadruple h).sum_eq_zero
      (z := P.componentPoints comp j)
      (fun x hx => by
        simp only [componentPoints, Finset.mem_image] at hx
        obtain ⟨a, -, rfl⟩ := hx
        exact hz a)
      (fun x hx => by
        simp only [componentPoints, Finset.mem_image] at hx
        obtain ⟨a, -, rfl⟩ := hx
        exact hout a)
      (hnull j) hφ
    rwa [sum_componentPoints hzinj] at this
  have hcurve : ∀ a i c, P.z a ∉ range ((bandQuadruple h).curve i c) := fun a i c => by
    cases i using Fin.cases with
    | zero => exact fun hm => hz a (mem_iUnion.2 ⟨c, hm⟩)
    | succ l =>
      show P.z a ∉ range (bandCurve G (![0, u, u'] l) c)
      rw [h.bands.range_bandCurve]
      rintro ⟨t, ht⟩
      exact h.bands.notMem c (t, wave (![0, u, u'] l) t) ((abs_wave_le _ t).trans_lt (h.small l))
        (Or.inl (Or.inr (by
          rw [Finset.coe_image, Finset.coe_univ, image_univ]
          exact ⟨a, ht.symm⟩)))
  refine hasTriangleEquivalence_of_cycle h₁ h₂ hcurve (h.hasPrescribedJumps _)
    (fun ψ g hg hgw j => hsum j g ((bandQuadruple h).isMultiPeriodicDomain_of_pair
      (show (1 : Fin 4) ≠ 2 by decide)
      (hg.isPeriodicDomain (fun i => ((bandQuadruple h).pair 1 2 (by decide)).isClosed_circles i |>.1)
        (fun i => ((bandQuadruple h).pair 1 2 (by decide)).isClosed_circles i |>.2)
        (by rintro p ⟨m, rfl⟩; exact hgw m))))
    (fun φ hφ => ?_) Δ ?_ hends hsq₁ hsq₂
  · rw [Finset.sum_image hzinj.injOn, ← Finset.sum_fiberwise Finset.univ comp]
    exact Finset.sum_eq_zero fun j _ => hsum j φ
      ((bandQuadruple h).isMultiPeriodicDomain_of_pair (show (0 : Fin 4) ≠ 1 by decide) hφ)
  · obtain ⟨S, hS, hSd, hcyc⟩ := C.cycle Δ 0 1 (by decide)
    exact ⟨S, hS, hSd, fun J hJ => Link.minusDifferential_eq_zero_of_isTopOfDegree P.w_injective
      P.range_w (h.hasPrescribedJumps _) (fun y => h.exists_class_from_bandTop 0 1 (by decide) y)
      (hcyc J hJ)⟩

/-- The model of a quadruple whose first two pairs have equivalent hat complexes gives good paths
of the two pairs with equivalent minus complexes, when the triangles give equivalences. -/
private theorem exists_good_paths_equivalent (I : StepInputs) {Q : MultiDiagram 4}
    [DecidableEq Q.Surface] {w z : Fin k → Q.Surface} {hinj : Injective w}
    {hrange : range w = range Q.w} {Δ : MultiAnalyticData Q}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
    (hadm : Q.IsAdmissible) (hq : HS.QuadrupleModel Δ (Finset.univ.image z) O θ θ' θ'')
    (hhat : AreHatEquivalentForGenericPaths (Δ.pairData 0 1 (by decide)) (Finset.univ.image z)
      (Δ.pairData 0 2 (by decide)) (Finset.univ.image z))
    (htri : HasTriangleEquivalence comp Q w z hinj hrange Δ θ) :
    ∃ (J₁ : (ofPair Q w z hinj hrange 0 1 (by decide)).Path)
      (J₂ : (ofPair Q w z hinj hrange 0 2 (by decide)).Path),
      IsGood (ofPair Q w z hinj hrange 0 1 (by decide)) (Δ.pairData 0 1 (by decide)) J₁ ∧
        IsGood (ofPair Q w z hinj hrange 0 2 (by decide)) (Δ.pairData 0 2 (by decide)) J₂ ∧
        AreRelativelyEquivalent comp (ofPair Q w z hinj hrange 0 1 (by decide)) J₁
          (ofPair Q w z hinj hrange 0 2 (by decide)) J₂ := by
  obtain ⟨H₁, H₂, hH₁, hH₂, hhat⟩ := hhat
  obtain ⟨J, K, hJ₁, hJ₂, hf, hR⟩ := HS.exists_quadrupleFacts_and hq
    (fun i j hij => I.square _ (hadm.pair hij.ne) (Δ.pairData i j hij.ne))
    (fun u hu hv => I.triangles Q Δ u hadm hu hv)
    (fun hv => Q.exists_isLevelSystem hq.notMem hv) htri
    (fun J => ∀ b : Bool, cond b (H₁ J)
      (IsGood (ofPair Q w z hinj hrange 0 1 (by decide)) (Δ.pairData 0 1 (by decide)) J))
    (fun J => ∀ b : Bool, cond b (H₂ J)
      (IsGood (ofPair Q w z hinj hrange 0 2 (by decide)) (Δ.pairData 0 2 (by decide)) J))
    ((Δ.pairData 0 1 (by decide)).holdsForGenericPath_forall (Bool.forall_bool.2
      ⟨holdsForGenericPath_isGood (ofPair Q w z hinj hrange 0 1 (by decide))
        (Δ.pairData 0 1 (by decide)), hH₁⟩))
    ((Δ.pairData 0 2 (by decide)).holdsForGenericPath_forall (Bool.forall_bool.2
      ⟨holdsForGenericPath_isGood (ofPair Q w z hinj hrange 0 2 (by decide))
        (Δ.pairData 0 2 (by decide)), hH₂⟩))
  exact ⟨J 0 1, J 0 2, hJ₁ false, hJ₂ false, hR hf
    (HS.rankLE_of_areEquivalent (hhat _ _ (hJ₁ true) (hJ₂ true))).2 (hJ₁ false) (hJ₂ false)⟩

/-- **What isotopies take**, from the theorems on the hat complex, the computations in bands, the
triangles that count into the minus complexes and squares zero at good paths, for a class of
valid diagrams filtered by components. -/
theorem isotopyInputs_of_models (V : LinkPointed k → Prop)
    (hvalid : ∀ P, V P → P.IsValid comp)
    (hiso : ∀ P Q, V P → P.IsIsotopic Q → Q.D.IsAdmissible → V Q)
    (hdual : ∀ P, V P → V P.dual) (hfilt : ∀ P, V P → P.IsComponentFiltered comp)
    (hsq : ∀ R : LinkPointed k, V R → ∀ (B : AnalyticData R.D) (K : R.Path),
      IsGood R B K → R.differential K ∘ₗ R.differential K = 0)
    (I : StepInputs)
    (H : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
      (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
      Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
      ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
          ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
    (hends : TriangleEndsInputs) :
    IsotopyInputs comp V := by
  have hgood : ∀ R : LinkPointed k, V R → ∃ A J, IsGood R A J := fun R _ => by
    obtain ⟨A⟩ := Diag.nonempty_analyticData R.D
    obtain ⟨J, hJ, -⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath
      (R.holdsForGenericPath_isGood A) (R.holdsForGenericPath_isGood A)
    exact ⟨A, J, hJ⟩
  have hrefl : ∀ R : LinkPointed k, V R → AreEquivalentForGoodPaths comp IsGood R R := fun R hR =>
    areEquivalentForGoodPaths_self_of_square (hvalid R hR) (hsq R hR)
  refine ⟨hvalid, hiso, hdual, hgood, hrefl,
    fun P Q c c' hc hc' hx hx' G hQ hwit hG h0 h1 hoff hz hv hv' => ?_⟩
  classical
  set z : Finset P.D.Surface := Finset.univ.image P.z with hzdef
  have hzc : (z : Set P.D.Surface) = range P.z := by
    rw [hzdef, Finset.coe_image, Finset.coe_univ, image_univ]
  have hG' : IsBandFamily (range P.D.w ∪ ↑z ∪ Q) G := by rwa [hzc]
  have hzs : ∀ p ∈ z, p ∉ circleSet P.D.lower := fun p hp => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact hz i
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := exists_isBandModel hc hc' hx hx' hQ hwit hG' h0
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) h1 hoff
  obtain ⟨η, hC, hη⟩ := ((H P.D z Q G (1 / 4) φ η₀ (by norm_num) (by norm_num) hη₀ hφ hzs hb).and
    (Ioo_mem_nhdsGT hη₀)).exists
  set h := hb η hη
  set M : MultiDiagram 4 := bandQuadruple h with hM
  obtain ⟨Δ⟩ := I.nonempty_data M
  obtain ⟨O, hq⟩ := (hC hη).exists_quadrupleModel hzs Δ
  have e0 : range (range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 0)) = range (range ∘ c) :=
    congrArg range (funext fun i => by
      show range (bandCurve G _ i) = range (c i)
      rw [Matrix.cons_val_zero, hG'.range_bandCurve_zero, h0])
  have e1 : range (range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 1)) = range (range ∘ c') :=
    congrArg range (funext fun i => by
      show range (bandCurve G _ i) = range (c' i)
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hG'.range_bandCurve, h1]
      simp [wave])
  have hadm : M.IsAdmissible := isAdmissible_bandQuadruple h
  -- the two pairs are the two ends
  obtain ⟨v0, E0⟩ := upper_of_range_eq hvalid hiso hrefl P hz hc hx (h.isDiagramFamily 0) (h.crosses 0) e0
    (hadm.pair (show (0 : Fin 4) ≠ 1 by decide)) hv
  obtain ⟨v1, E1⟩ := upper_of_range_eq hvalid hiso hrefl P hz hc' hx' (h.isDiagramFamily 1) (h.crosses 1) e1
    (hadm.pair (show (0 : Fin 4) ≠ 2 by decide)) hv'
  have v0' : (ofPair M P.w P.z P.w_injective P.range_w 0 1 (by decide)).IsValid comp := hvalid _ v0
  have v1' : (ofPair M P.w P.z P.w_injective P.range_w 0 2 (by decide)).IsValid comp := hvalid _ v1
  have hfar : ∀ (a : Fin P.D.d → Circle → P.D.Surface) (ha : IsDiagramFamily P.D a)
      (hxa : CurveFamily.Crosses P.D.lower a),
      V (P.withDiagramFamilies (isDiagramFamily_lower P.D) ha hxa) →
      ∀ p ∈ z, ∀ i, p ∉ range (P.D.lower i) ∧ p ∉ range (a i) := fun a ha hxa hva p hp i => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨fun hm => hz b (mem_iUnion.2 ⟨i, hm⟩), fun hm =>
      (hvalid _ hva).z_mem_offCurves b (Or.inr (mem_iUnion.2 ⟨i, hm⟩))⟩
  have htriangle := hasTriangleEquivalence_bandTop P
    (hfilt (P.withDiagramFamilies (isDiagramFamily_lower P.D) hc hx) hv).z_injective h hz (hC hη)
    (fun j => (hfilt _ v0).vanishes j) v0' v1' Δ
    (hends M _ hadm (h.hasPrescribedJumps _)
      (fun y => h.exists_class_from_bandTop 0 1 (by decide) y)
      ⟨_, v0'.gradings.choose_spec.choose_spec.maslovDifference_eq⟩
      ⟨_, v1'.gradings.choose_spec.choose_spec.maslovDifference_eq⟩ Δ)
    (hsq _ v0 _) (hsq _ v1 _)
  -- the hat complexes of the two pairs are equivalent
  have s0 : SameHat ⟨withCircles (isDiagramFamily_lower P.D) hc hx, z⟩
      ⟨withCircles (isDiagramFamily_lower P.D) (h.isDiagramFamily 0) (h.crosses 0), z⟩ :=
    sameHat_of_range_eq I.iso rfl e0 (hvalid _ hv).isAdmissible (hfar c hc hx hv)
  have s1 : SameHat ⟨withCircles (isDiagramFamily_lower P.D) hc' hx', z⟩
      ⟨withCircles (isDiagramFamily_lower P.D) (h.isDiagramFamily 1) (h.crosses 1), z⟩ :=
    sameHat_of_range_eq I.iso rfl e1 (hvalid _ hv').isAdmissible (hfar c' hc' hx' hv')
  obtain ⟨J₁, J₂, hJ₁, hJ₂, key⟩ := exists_good_paths_equivalent I hadm hq
    (((s0.symm.trans I.iso
      (stepInvariance_of_inputs I P.D z Q hc hc' hx hx' G hQ hwit hG' h0 h1 hoff hzs)).trans
        I.iso s1).equiv (Δ.pairData 0 1 (by decide)) (Δ.pairData 0 2 (by decide))) htriangle
  intro A A' L L' hL hL'
  exact ((E0 A (Δ.pairData 0 1 (by decide)) L _ hL hJ₁).trans key v0'.gradings).trans
    (E1 A' (Δ.pairData 0 2 (by decide)) L' _ hL' hJ₂).symm v1'.gradings

end FloerAnalysis.Link.LinkPointed

end
