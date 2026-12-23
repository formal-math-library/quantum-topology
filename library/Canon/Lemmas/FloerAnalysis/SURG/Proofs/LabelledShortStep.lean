/-
A short step keeps the ranks of the classes of every label that its triangles keep.
-/
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.SamePaths
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.ISO.Step
import Canon.Lemmas.FloerAnalysis.SURG.LabelledTranslate

/-!
# Short steps and classes

In the bands of a short step let the new upper circles be the graphs of `r sin` over the old ones.
If labels of the generators of the two diagrams are kept by classes of discs and agree along the
triangles with one corner at points shared by the old and the new circles, the map of the band
model is injective class by class, and invariance under isotopy gives equal totals; so all classes
have equal ranks, for generic paths of any data.

## Main results

* `FloerAnalysis.Surgery.exists_classes_eq_of_shortStep`: the equality.
-/

noncomputable section

open Set HeegaardFloer Finsupp Module Function
open scoped Manifold ContDiff TensorProduct

namespace FloerAnalysis.Surgery

open Isotopy (IsDiagramFamily IsBandFamily IsCircleWitness bandCurve bandQuadruple
  withCircles isDiagramFamily_lower isDiagramFamily_upper wave)

/-- Generic paths depend only on the circles as sets. -/
private theorem holdsForGenericPath_of_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b b' : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hb : b' = b) {h : ∃ J, IsNearlySymmetric a b B V g J}
    {h' : ∃ J, IsNearlySymmetric a b' B V g J}
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HeegaardFloer.HoldsForGenericPath h P) : HeegaardFloer.HoldsForGenericPath h' P := by
  subst hb
  exact hP

/-- Two properties of generic paths hold together. -/
private theorem holdsForGenericPath_and {D : PointedDiagram} {A : AnalyticData D}
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨G, hG, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
  exact ⟨G, hG, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩

/-- The rank of one class of the hat complex, in terms of the circles as sets. -/
private def classRank {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {L : Type} (lab : SymmetricProductSpace S d → L) (l : L) : ℕ :=
  finrank (ZMod 2) (differentialHomology (levelComponent
    (fun x : ↥(torus a ∩ torus b) => lab x.1) (fun x : ↥(torus a ∩ torus b) => lab x.1) {l}
    (hatFloerDifferential SymmetricProductSpace.mk a b w w J)))

variable {D : PointedDiagram} {c' : Fin D.d → Circle → D.Surface}
  {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {r : ℝ}

/-- Equivalent hat complexes have homologies of one dimension. -/
private theorem finrank_eq_of_areEquivalent {D' : PointedDiagram}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
    {z : Finset D.Surface} {z' : Finset D'.Surface} (h : AreHatEquivalent D J z D' J' z') :
    finrank (ZMod 2) (differentialHomology (D.hatDifferential J)) =
      finrank (ZMod 2) (differentialHomology (D'.hatDifferential J')) := by
  obtain ⟨-, -, f, g, k, k', -, -, -, -, -, -, fd, gd, hk, hk'⟩ := h.1
  exact (homologyEquivOfHomotopic f g fd gd k k' hk hk').finrank_eq

/-- **A short step keeps the classes.**  If the labels `lab`, `lab'` are kept by classes of discs
of the old and of the new diagram and agree along triangles with a corner at shared points, then
in any generic sets of paths of any data of the two there are paths at which every class of the
one has the rank of that class of the other. -/
theorem exists_classes_eq_of_shortStep (I : BP.MoveInputs)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)
    (hmodels : Isotopy.HasBandModels) (hD : D.IsAdmissible)
    (hc' : IsDiagramFamily D c') (hx' : CurveFamily.Crosses D.lower c') (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (h0 : ∀ i, range (D.upper i) = range fun t => G i (t, 0)) (hr : 0 < r) (hr1 : r < 1)
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, r * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ Manifold3.circleSet D.lower)
    {L : Type} [Finite L] {lab lab' : SymmetricProductSpace D.Surface D.d → L}
    (hlab : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → lab y.1 = lab x.1)
    (hlab' : ∀ (x y : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ c')))
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ c')) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ c') D.w φ → lab' y.1 = lab' x.1)
    (hθ : ∀ p : Fin D.d → D.Surface, (∀ k, p k ∈ range (D.upper k) ∩ range (c' k)) →
      ∀ x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ c'),
      ∀ ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (torus (range ∘ c')) x (SymmetricProductSpace.mk p) y,
        IsWFreeTriangle D.w ψ → lab' y = lab x)
    (A : AnalyticData D)
    (A' : AnalyticData (withCircles (isDiagramFamily_lower D) hc' hx'))
    (P P' : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)
    (hP : A.HoldsForGenericPath P) (hP' : A'.HoldsForGenericPath P') :
    ∃ J J', P J ∧ P' J' ∧ ∀ l,
      finrank (ZMod 2) (differentialHomology (levelComponent (fun x : D.Generator => lab x.1)
        (fun x : D.Generator => lab x.1) {l} (D.hatDifferential J))) =
      finrank (ZMod 2) (differentialHomology (levelComponent
        (fun x : (withCircles (isDiagramFamily_lower D) hc' hx').Generator => lab' x.1)
        (fun x : (withCircles (isDiagramFamily_lower D) hc' hx').Generator => lab' x.1) {l}
        ((withCircles (isDiagramFamily_lower D) hc' hx').hatDifferential J'))) := by
  classical
  -- the model
  have hG' : IsBandFamily (range D.w ∪ ↑(∅ : Finset D.Surface) ∪ Q) G := by simpa using hG
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := Isotopy.exists_isBandModel (isDiagramFamily_upper D) hc'
    D.transverse hx' hQ hwit hG' h0 hr hr1 h1 hoff
  obtain ⟨η, hη, hmodel⟩ := hmodels D ∅ Q G r φ η₀ hr hr1 hη₀ hφ (by simp) hb
  set h := hb η hη
  set M : MultiDiagram 4 := bandQuadruple h with hM
  obtain ⟨Δ⟩ := M.nonempty_multiAnalyticData
  obtain ⟨O, θ, θ', θ'', hq⟩ := hmodel Δ
  have hadm : M.IsAdmissible := Isotopy.isAdmissible_bandQuadruple h
  have e1 : range ∘ M.curve 1 = range ∘ D.upper := funext fun i => by
    show range (bandCurve G (![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))] 0) i) =
      range (D.upper i)
    rw [Matrix.cons_val_zero, hG.range_bandCurve_zero, h0]
  have e2 : range ∘ M.curve 2 = range ∘ c' := funext fun i => by
    show range (bandCurve G (![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))] 1) i) = range (c' i)
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, hG.range_bandCurve, h1]
    simp [wave]
  have hD' : (withCircles (isDiagramFamily_lower D) hc' hx').IsAdmissible :=
    Isotopy.isAdmissible_withCircles _ hc' hx'
    ((h.isCircleWitness 1).of_range_eq fun i => (congrFun e2 i).symm)
  -- the data of the pairs as data of the two diagrams
  let Δ₁ := Δ.pairData 0 1 (by decide)
  let Δ₂ := Δ.pairData 0 2 (by decide)
  let A₀ : AnalyticData D :=
    { marked := Δ₁.marked
      nearDiagonal := Δ₁.nearDiagonal
      metric := Δ₁.metric
      isData := e1 ▸ Δ₁.isData
      meetsEveryRegion := e1 ▸ Δ₁.meetsEveryRegion
      disjoint_closure := e1 ▸ Δ₁.disjoint_closure
      w_mem := Δ₁.w_mem }
  let A₀' : AnalyticData (withCircles (isDiagramFamily_lower D) hc' hx') :=
    { marked := Δ₂.marked
      nearDiagonal := Δ₂.nearDiagonal
      metric := Δ₂.metric
      isData := e2 ▸ Δ₂.isData
      meetsEveryRegion := e2 ▸ Δ₂.meetsEveryRegion
      disjoint_closure := e2 ▸ Δ₂.disjoint_closure
      w_mem := Δ₂.w_mem }
  -- the total ranks agree
  have hisoto : D.IsIsotopic ((∅ : Finset D.Surface) : Set D.Surface)
      (withCircles (isDiagramFamily_lower D) hc' hx') ((∅ : Finset D.Surface) : Set D.Surface) := by
    refine ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, by simp, by simp, ?_, ?_⟩
    · refine ⟨fun i p => D.lower i p.2,
        fun i => (D.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl,
        fun t _ => ⟨fun i => ⟨D.lower_isSmoothEmbedding i, ?_⟩, D.lower_disjoint⟩⟩
      rw [disjoint_left]
      rintro x hx (⟨m, hm⟩ | hz)
      · exact (isDiagramFamily_lower D).w_notMem m (mem_iUnion.2 ⟨i, hm.symm ▸ hx⟩)
      · simp at hz
    · obtain ⟨F, hF, hF0, hF1, ht⟩ := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (r, 0))
        (by simp) (by simpa [abs_of_pos hr] using hr1)
      refine ⟨F, hF, hF0.trans ?_, hF1.trans ?_, fun t hI => ⟨fun i => ⟨((ht t hI).1 i).1,
        ((ht t hI).1 i).2.mono_right ?_⟩, (ht t hI).2⟩⟩
      · exact congrArg range (funext fun i => by
          show range (bandCurve G 0 i) = range (D.upper i)
          rw [hG.range_bandCurve_zero, h0])
      · exact congrArg range (funext fun i => by
          show range (bandCurve G (r, 0) i) = range (c' i)
          rw [hG.range_bandCurve, h1]
          simp [wave])
      · simp
  obtain ⟨R, R', hR, hR', hequiv⟩ :=
    I.isotopy D (withCircles (isDiagramFamily_lower D) hc' hx') ∅ ∅ (by simp) hD hD' hisoto A₀ A₀'
  obtain ⟨J, -, -, hJP, hJ⟩ := A.exists_generic_near_complexStructure
    (holdsForGenericPath_and hP (A.holdsForGenericPath_haveIsomorphicClasses A₀ hD))
    Filter.univ_mem
  obtain ⟨J', -, -, hJP', hJ'⟩ := A'.exists_generic_near_complexStructure
    (holdsForGenericPath_and hP' (A'.holdsForGenericPath_haveIsomorphicClasses A₀' hD'))
    Filter.univ_mem
  -- the model gives one inequality
  have key : ∀ b c : Fin D.d → Set D.Surface, b = range ∘ D.upper → c = range ∘ c' →
      ∀ (x y : SymmetricProductSpace D.Surface D.d) (p : Fin D.d → D.Surface),
        x ∈ torus (range ∘ D.lower) ∩ torus b → y ∈ torus (range ∘ D.lower) ∩ torus c →
        (∀ k, p k ∈ b k ∩ c k) →
        ∀ ψ : TriangleClass (torus (range ∘ D.lower)) (torus b) (torus c) x
          (SymmetricProductSpace.mk p) y, IsWFreeTriangle D.w ψ → lab' y = lab x := by
    rintro _ _ rfl rfl x y p hx hy hp ψ hψ
    exact hθ p hp x hx y hy ψ hψ
  have keyD : ∀ b : Fin D.d → Set D.Surface, b = range ∘ D.upper →
      ∀ (x y : ↥(torus (range ∘ D.lower) ∩ torus b))
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus b) x.1 y.1),
        IsWFree (range ∘ D.lower) b D.w φ → lab y.1 = lab x.1 := by
    rintro _ rfl; exact hlab
  have keyD' : ∀ b : Fin D.d → Set D.Surface, b = range ∘ c' →
      ∀ (x y : ↥(torus (range ∘ D.lower) ∩ torus b))
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus b) x.1 y.1),
        IsWFree (range ∘ D.lower) b D.w φ → lab' y.1 = lab' x.1 := by
    rintro _ rfl; exact hlab'
  have hlabθ : ∀ (x : M.Generator 0 1) (y : M.Generator 0 2)
      (ψ : TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
        (torus (range ∘ M.curve 2)) x.1 θ.1 y.1),
      IsWFreeTriangle M.w ψ → lab' y.1 = lab x.1 := by
    intro x y ψ hψ
    -- a generator of the first translate pair has its two corners on one band
    obtain ⟨⟨p, hp, hpe⟩, ⟨q, hq, hqe⟩⟩ := θ.2
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqe.trans hpe.symm)
    have hpq : ∀ k, p k ∈ (range ∘ M.curve 1) k ∩ (range ∘ M.curve 2) k := by
      intro k
      refine ⟨hp k, ?_⟩
      have hσk : σ k = k := by
        have hb' : p k ∈ range (D.upper k) := (congrFun e1 k).subset (hp k)
        have hc'' : p k ∈ range (c' (σ k)) := by
          rw [hσ]; exact (congrFun e2 (σ k)).subset (hq (σ k))
        rw [h0] at hb'
        rw [h1] at hc''
        obtain ⟨t, ht⟩ := hb'
        obtain ⟨u, hu⟩ := hc''
        refine (hG.eq_of_apply_eq k (σ k) (t, 0) (u, r * Real.sin u) (by simp) ?_
          (ht.trans hu.symm)).symm
        rw [abs_mul, abs_of_pos hr]
        exact (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one u)).trans_lt hr1
      rw [hσ]
      show q (σ k) ∈ _
      rw [hσk]
      exact hq k
    revert ψ
    rw [← hpe]
    exact fun ψ hψ => key _ _ e1 e2 x.1 y.1 p x.2 y.2 hpq ψ hψ
  obtain ⟨K, K', ⟨hK, hKR⟩, ⟨hK', hKR'⟩, hle⟩ := exists_finrank_classes_le_of_model hq
    (fun i j hij => by
      obtain ⟨G₀, hG₀, hd₀, h₀⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved
        (M.pair i j hij.ne) (hadm.pair hij.ne) (Δ.pairData i j hij.ne)
      exact ⟨G₀, hG₀, hd₀, fun J hJ => (h₀ J hJ).2.2.1⟩)
    (fun z hz hv => htri M Δ z hadm hz hv) (fun _ => ⟨_, HS.isLevelSystem_zero M⟩)
    (lab₁ := fun x => lab x.1) (lab₂ := fun x => lab' x.1)
    (keyD _ e1) (keyD' _ e2) hlabθ
    (fun K => HaveIsomorphicClasses D J K ∧ R K)
    (fun K => HaveIsomorphicClasses (withCircles (isDiagramFamily_lower D) hc' hx') J' K ∧ R' K)
    (holdsForGenericPath_of_eq e1 (holdsForGenericPath_and hJ hR))
    (holdsForGenericPath_of_eq e2 (holdsForGenericPath_and hJ' hR'))
  refine ⟨J, J', hJP, hJP', fun l => ?_⟩
  have : Finite D.Generator := D.finite_generator
  have : Finite (withCircles (isDiagramFamily_lower D) hc' hx').Generator :=
    PointedDiagram.finite_generator _
  have hl₁ : ∀ x y : D.Generator, D.hatDifferential K (single x 1) y ≠ 0 → lab y.1 = lab x.1 :=
    fun x y hne => PointedDiagram.label_eq_of_hatDifferential_ne_zero hlab hne
  have hl₂ : ∀ x y : (withCircles (isDiagramFamily_lower D) hc' hx').Generator,
      (withCircles (isDiagramFamily_lower D) hc' hx').hatDifferential K' (single x 1) y ≠ 0 →
      lab' y.1 = lab' x.1 :=
    fun x y hne => PointedDiagram.label_eq_of_hatDifferential_ne_zero
      (D := (withCircles (isDiagramFamily_lower D) hc' hx')) hlab' hne
  rw [hK.finrank_eq (fun x : D.Generator => lab x.1) hlab l,
    hK'.finrank_eq
      (fun x : (withCircles (isDiagramFamily_lower D) hc' hx').Generator => lab' x.1) hlab' l]
  refine finrank_classHomology_eq_of_le hl₁ hl₂
    (finrank_eq_of_areEquivalent (hequiv K K' hKR hKR')) (fun m => ?_) l
  show classRank (range ∘ D.lower) (range ∘ D.upper) D.w K lab m ≤
    classRank (range ∘ D.lower) (range ∘ c') D.w K' lab' m
  rw [← e1, ← e2]
  exact hle m

end FloerAnalysis.Surgery

end
