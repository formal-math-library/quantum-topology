/-
Short steps of an isotopy give maps of the counts of every multiplicity.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusDual
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusModel
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusTransport
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularContinuation
import Canon.Lemmas.FloerAnalysis.ISO.Assembly
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.IsotopyModels
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Proofs.HatInvariance

/-!
# Plus equivalence along short steps

The band quadruple of a short step gives a map of the counts of every multiplicity forwards and
the quadruple of the step back, in sheared bands, one backwards.  So, given the theorem on
triangles, the computations in bands and the ends in every multiplicity, the diagrams at the two
ends are plus equivalent on any two sets of generators closed under classes of discs that the
classes of triangles through the top crossings of the bands respect (Ozsváth and Szabó,
Theorem 7.3).

## Main definitions

* `FloerAnalysis.FlavourLevels.RespectsSteps`: the triangles of short steps respect two sets.

## Main results

* `FloerAnalysis.FlavourLevels.hasPlusMap_of_step`: a short step gives a map.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_of_step`: a short step, both directions.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.FlavourLevels

open Isotopy

/-- A set of generators closed under classes stays one under the same circles. -/
theorem isClassClosed_of_range_eq {D : PointedDiagram} {a a' c c' : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a' c') (ea : range ∘ a' = range ∘ a) (ec : range ∘ c' = range ∘ c)
    {V : Set (SymmetricProductSpace D.Surface D.d)}
    (h : IsClassClosed (withCircles ha hc hx) (Subtype.val ⁻¹' V)) :
    IsClassClosed (withCircles ha' hc' hx') (Subtype.val ⁻¹' V) := by
  intro x y hne
  have hx₀ : x.1 ∈ torus (range ∘ a) ∩ torus (range ∘ c) := ea ▸ ec ▸ x.2
  have hy₀ : y.1 ∈ torus (range ∘ a) ∩ torus (range ∘ c) := ea ▸ ec ▸ y.2
  refine h ⟨x.1, hx₀⟩ ⟨y.1, hy₀⟩ ?_
  show Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x.1 y.1)
  rw [← ea, ← ec]
  exact hne

/-- Diagrams with the same circles are plus equivalent on a closed set of tuples. -/
theorem arePlusEquivalentOn_of_range_eq {D : PointedDiagram}
    {a a' c c' : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a' c') (ea : range (range ∘ a') = range (range ∘ a))
    (ec : range (range ∘ c') = range (range ∘ c)) (hk : D.k = 1)
    (hadm : (withCircles ha hc hx).IsAdmissible) (hadm' : (withCircles ha' hc' hx').IsAdmissible)
    {V : Set (SymmetricProductSpace D.Surface D.d)}
    (hV : IsClassClosed (withCircles ha hc hx) (Subtype.val ⁻¹' V))
    (hV' : IsClassClosed (withCircles ha' hc' hx') (Subtype.val ⁻¹' V)) :
    ArePlusEquivalentOn (withCircles ha hc hx) (Subtype.val ⁻¹' V)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' V) :=
  arePlusEquivalentOn_of_biholomorphism (D := withCircles ha hc hx)
    (D' := withCircles ha' hc' hx') (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface ∞)
    (arePlusEquivalentOn_refl (D := withCircles ha hc hx) hk hV
      (hasDomainAntichain_of_isAdmissible hadm _))
    (arePlusEquivalentOn_refl (D := withCircles ha' hc' hx') hk hV'
      (hasDomainAntichain_of_isAdmissible hadm' _))
    ea.symm ec.symm (image_id _) hk fun _ x y q e e' => by
      show x.1 ∈ V ↔ y.1 ∈ V
      rw [e, e']
      exact Iff.rfl

/-- The top crossings of a short step in bands. -/
abbrev stepTop {D : PointedDiagram} (G : Fin D.d → ℝ × ℝ → D.Surface) :
    SymmetricProductSpace D.Surface D.d :=
  SymmetricProductSpace.mk (topPoint G 0 ((1 / 4 : ℝ), (0 : ℝ)))

/-- The classes of triangles through the top crossings of every short step from `c` to `c'` whose
crossings are off the circles `a` respect two sets of tuples. -/
def RespectsSteps (D : PointedDiagram) (a c c' : Fin D.d → Circle → D.Surface)
    (V V' : Set (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ G : Fin D.d → ℝ × ℝ → D.Surface, IsBandFamily (range D.w) G →
    (∀ i, range (c i) = range fun t => G i (t, 0)) →
    (∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t)) →
    (∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet a) →
    ∀ x y : SymmetricProductSpace D.Surface D.d, x ∈ torus (range ∘ a) ∩ torus (range ∘ c) →
      y ∈ torus (range ∘ a) ∩ torus (range ∘ c') →
      Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ c)) (torus (range ∘ c')) x
        (stepTop G) y) → (x ∈ V ↔ y ∈ V')

/-- All tuples are respected. -/
theorem respectsSteps_univ (D : PointedDiagram) (a c c' : Fin D.d → Circle → D.Surface) :
    RespectsSteps D a c c' univ univ :=
  fun _ _ _ _ _ _ _ _ _ _ => iff_of_true trivial trivial

variable
  (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
  (hbands : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
    Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
    ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
  (hends : HasLevelEnds)

include htri hbands hends in
/-- **A short step gives a map** of the counts of every multiplicity on closed sets that the
triangles of its bands respect. -/
theorem hasPlusMap_of_step {D : PointedDiagram} (hk : D.k = 1) {Q : Set D.Surface}
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower c)
    (hG : IsBandFamily (range D.w ∪ ↑(∅ : Finset D.Surface) ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0))
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower)
    {V V' : Set (SymmetricProductSpace D.Surface D.d)}
    (hV : IsClassClosed (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V))
    (hV' : IsClassClosed (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V'))
    (hresp : RespectsSteps D D.lower c c' V V') :
    HasPlusMap (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V)
      (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V') := by
  classical
  have hz : ∀ p ∈ (∅ : Finset D.Surface), p ∉ circleSet D.lower := by simp
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := exists_isBandModel hc hc' hx hx' hQ hwit hG h0
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) h1 hoff
  obtain ⟨η, hC, hη⟩ := ((hbands D ∅ Q G (1 / 4) φ η₀ (by norm_num) (by norm_num) hη₀ hφ hz
    hb).and (Ioo_mem_nhdsGT hη₀)).exists
  set h := hb η hη
  have hadm : (bandQuadruple h).IsAdmissible := isAdmissible_bandQuadruple h
  obtain ⟨Δ⟩ := MultiDiagram.nonempty_multiAnalyticData (bandQuadruple h)
  obtain ⟨O, hq⟩ := (hC hη).exists_quadrupleModel hz Δ
  have e0 : range (range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 0)) = range (range ∘ c) :=
    congrArg range (funext fun i => by
      show range (bandCurve G _ i) = range (c i)
      rw [Matrix.cons_val_zero, hG.range_bandCurve_zero, h0])
  have e1 : range (range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 1)) = range (range ∘ c') :=
    congrArg range (funext fun i => by
      show range (bandCurve G _ i) = range (c' i)
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hG.range_bandCurve, h1]
      simp [wave])
  have hadm₀ : (withCircles (isDiagramFamily_lower D) hc hx).IsAdmissible :=
    isAdmissible_withCircles _ hc hx hwit
  have hadm₁ : (withCircles (isDiagramFamily_lower D) hc' hx').IsAdmissible :=
    isAdmissible_withCircles _ hc' hx' ((h.isCircleWitness 1).of_range_eq fun i => by
      show range (c' i) = range (bandCurve G _ i)
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hG.range_bandCurve, h1]
      simp [wave])
  -- the hat complexes of the two pairs are equivalent
  have I : IsoInputs :=
    { diffeomorphism := fun E E' e z he hE hz A A' =>
        areEquivalentForGenericPaths_of_offCurves E E' e he hE A A' z hz
      meet := fun _ A _ _ hP hQ => A.toNearlySymmetricData.exists_of_holdsForGenericPath hP hQ }
  have s0 : SameHat ⟨withCircles (isDiagramFamily_lower D) hc hx, ∅⟩
      ⟨withCircles (isDiagramFamily_lower D) (h.isDiagramFamily 0) (h.crosses 0), ∅⟩ :=
    sameHat_of_range_eq I rfl e0 hadm₀ (by simp)
  have s1 : SameHat ⟨withCircles (isDiagramFamily_lower D) hc' hx', ∅⟩
      ⟨withCircles (isDiagramFamily_lower D) (h.isDiagramFamily 1) (h.crosses 1), ∅⟩ :=
    sameHat_of_range_eq I rfl e1 hadm₁ (by simp)
  have hhat := ((s0.symm.trans I (stepInvariance_of_inputs
    { iso := I
      nonempty_data := fun M => MultiDiagram.nonempty_multiAnalyticData M
      square := MinusMoves.holdsForGenericPath_hatSquare
      triangles := htri
      models := hasBandModels_of_computations hbands }
    D ∅ Q hc hc' hx hx' G hQ hwit hG h0 h1 hoff hz)).trans I s1).equiv
      (Δ.pairData 0 1 (by decide)) (Δ.pairData 0 2 (by decide))
  -- the two pairs are the two ends
  have er : range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 0) = range ∘ c :=
    funext fun i => by
      show range (bandCurve G _ i) = range (c i)
      rw [Matrix.cons_val_zero, hG.range_bandCurve_zero, h0]
  have er' : range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 1) = range ∘ c' :=
    funext fun i => by
      show range (bandCurve G _ i) = range (c' i)
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hG.range_bandCurve, h1]
      simp [wave]
  have hU := isClassClosed_of_range_eq (isDiagramFamily_lower D) (isDiagramFamily_lower D) hc
    (h.isDiagramFamily 0) hx (h.crosses 0) rfl er hV
  have hU' := isClassClosed_of_range_eq (isDiagramFamily_lower D) (isDiagramFamily_lower D) hc'
    (h.isDiagramFamily 1) hx' (h.crosses 1) rfl er' hV'
  have e := arePlusEquivalentOn_of_range_eq (isDiagramFamily_lower D) (isDiagramFamily_lower D) hc
    (h.isDiagramFamily 0) hx (h.crosses 0) rfl e0 hk hadm₀
    (isAdmissible_withCircles _ _ _ (h.isCircleWitness 0)) hV hU
  have e' := arePlusEquivalentOn_of_range_eq (isDiagramFamily_lower D) (isDiagramFamily_lower D) hc'
    (h.isDiagramFamily 1) hx' (h.crosses 1) rfl e1 hk hadm₁
    (isAdmissible_withCircles _ _ _ (h.isCircleWitness 1)) hV' hU'
  refine hasPlusMap_of_quadrupleModel htri MinusMoves.holdsForGenericPath_hatSquare hends
    (M := bandQuadruple h) hk hadm hq (h.hasPrescribedJumps _)
    (fun y => h.exists_class_from_bandTop 0 1 (by decide) y) hhat
    (U := Subtype.val ⁻¹' V) (U' := Subtype.val ⁻¹' V') hU hU'
    (fun x y hne => hresp G ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hm =>
      hG.notMem i p hp (Or.inl (Or.inl hm))⟩ h0 h1 hoff x.1 y.1 (er ▸ x.2) (er' ▸ y.2) ?_)
    e e'
  show Nonempty (TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ c)) (torus (range ∘ c'))
    x.1 (stepTop G) y.1)
  rw [← er, ← er']
  exact hne

include htri hbands hends in
/-- **A short step gives equivalence on closed sets** that the triangles of its bands, in either
direction, respect. -/
theorem arePlusEquivalentOn_of_step {D : PointedDiagram} (hk : D.k = 1) {Q : Set D.Surface}
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower c)
    (hG : IsBandFamily (range D.w ∪ ↑(∅ : Finset D.Surface) ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0))
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower)
    {V V' : Set (SymmetricProductSpace D.Surface D.d)}
    (hV : IsClassClosed (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V))
    (hV' : IsClassClosed (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V'))
    (hresp : RespectsSteps D D.lower c c' V V') (hresp' : RespectsSteps D D.lower c' c V' V) :
    ArePlusEquivalentOn (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V)
      (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V') := by
  have hw := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (1 / 4, 0)) (by simp) (by norm_num)
  have hwit' : IsCircleWitness (range D.w) Q D.lower c' := by
    refine ((hwit.of_range_eq (c' := bandCurve G 0) fun i => by
      rw [hG.range_bandCurve_zero, h0]).move ((finite_range D.w).union hQ).isClosed subset_rfl
      (isSmoothCircleIsotopy_mono hw (union_subset (subset_union_left.trans subset_union_left)
        subset_union_right))).of_range_eq fun i => ?_
    rw [hG.range_bandCurve, h1]
    simp [wave]
  -- the new circles as cores of sheared bands
  have htwo : ∃ a b, IsTwoCrossing (fun θ => 0 - 1 / 4 * Real.sin θ) a b := by
    obtain ⟨a, b, hab⟩ := exists_isTwoCrossing_sin_sub (f := fun _ => (0 : ℝ)) (K := 1 / 4)
      contDiff_const (fun _ => rfl) (fun θ => by norm_num) fun θ => by simp
    exact ⟨b, a + 2 * π, by simpa using hab.neg_fun⟩
  obtain ⟨G', hG', h0', h1', hoff'⟩ := hG.exists_normalForm
    (f := fun _ θ => 1 / 4 * Real.sin θ) (g := fun _ _ => 0)
    (fun _ => contDiff_const.mul Real.contDiff_sin) (fun _ => contDiff_const)
    (fun _ θ => by simp) (fun _ θ => rfl)
    (fun _ θ => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [Real.abs_sin_le_one θ])
    (fun _ θ => by simp) (fun _ => htwo) (show (0 : ℝ) < 1 / 4 by norm_num)
  exact arePlusEquivalentOn_of_hasPlusMap
    (hasPlusMap_of_step (D := D) htri hbands hends hk hc hc' hx hx' hQ hwit hG h0 h1 hoff hV hV'
      hresp)
    (hasPlusMap_of_step (D := D) htri hbands hends hk hc' hc hx' hx hQ hwit' hG'
      (fun i => (h1 i).trans (h0' i).symm) (fun i => (h0 i).trans (h1' i).symm) (fun i t ht => by
        obtain ⟨u, hu, e⟩ := hoff' i t ht
        rw [e, hu]
        exact hoff i u (by linarith)) hV' hV hresp')

end FloerAnalysis.FlavourLevels
