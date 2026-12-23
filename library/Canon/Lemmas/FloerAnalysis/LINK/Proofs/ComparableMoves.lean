/-
Moves between comparable numbered diagrams keep the minus complex.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Handleslide
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SlideModels
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Stabilisation
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.MoveClass
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Persistence
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleEnds
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Proofs.HatInvariance

/-!
# Moves between comparable numbered diagrams

Fix a condition on numbered diagrams which moves with admissible ends and the interchange of the
families keep, and with which squares vanish at good paths on comparable diagrams.  A move with an
admissible end from a comparable diagram with this condition gives minus complexes that are
equivalent up to shifts for all data and good paths, given the theorems on triangles, the models of
short steps and of slides and one model of a stabilisation in the region of each basepoint.

## Main definitions

* `FloerAnalysis.Link.ComparisonInputs`: the results on triangles, models and squares.

## Main results

* `FloerAnalysis.Link.ComparisonInputs.areEquivalentForGoodPaths_of_isMove`: the invariance.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsComparable IsGood AreEquivalentForGoodPaths)

/-- The results from which the invariance under single moves of numbered diagrams with pairs on
`r` components is assembled, for the comparable diagrams that meet a condition `W`. -/
structure ComparisonInputs (r : ℕ) (W : ∀ k : ℕ, LinkPointed k → Prop) : Prop where
  /-- Moves with admissible ends keep the condition. -/
  keep : ∀ (k : ℕ) (comp : Fin k → Fin r) (P Q : LinkPointed k), P.IsComparable comp → W k P →
    P.IsMove Q → Q.D.IsAdmissible → W k Q
  /-- The interchange of the families keeps the condition. -/
  keep_dual : ∀ (k : ℕ) (P : LinkPointed k), W k P → W k P.dual
  /-- The theorem on triangles. -/
  triangles : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K
  /-- The models of short steps for the hat complex. -/
  bandModels : Isotopy.HasBandModels
  /-- The computations in the bands of short steps. -/
  bandComputations : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (ρ φ η₀ : ℝ), 0 < ρ → ρ < 1 → 0 < η₀ →
    Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
    ∀ h : ∀ η ∈ Ioo 0 η₀, Isotopy.IsBandModel D (z : Set D.Surface) Q G
        ![0, (ρ, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, Isotopy.BandComputations (h η hη)
  /-- The models of slides. -/
  slideModels : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
    D.IsAdmissible → D'.IsAdmissible → e '' range D.w = range D'.w →
    e '' (z : Set D.Surface) = (z' : Set D'.Surface) →
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) →
    IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i) D'.upper →
    ∃ (B : HS.SlideBase D' (range D'.w ∪ (z' : Set D'.Surface))) (η : ℝ)
      (a : Fin D'.d → Circle → D'.Surface)
      (hc : ∀ i, Isotopy.IsDiagramFamily D' (B.families a η i))
      (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
      (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
        range (B.families a η i m) ∩ range (B.families a η j m') ∩
          range (B.families a η l m'') = ∅),
      η ∈ Ioc 0 (1 / 16) ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.lower i) a ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
        B.coreCurve ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.upper B.slidFamily ∧
      (HS.familiesQuadruple D' (B.families a η) hc hx h3).IsAdmissible ∧
      ∀ Δ : MultiAnalyticData (HS.familiesQuadruple D' (B.families a η) hc hx h3),
        ∃ O θ θ' θ'', HS.QuadrupleModel Δ z' O θ θ' θ'' ∧
          HS.HasPrescribedJumps (HS.familiesQuadruple D' (B.families a η) hc hx h3) θ ∧
          ∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top
  /-- The triangles that count into minus complexes. -/
  ends : TriangleEndsInputs
  /-- One model of a stabilisation in the region of each basepoint. -/
  stabilisationModels : ∀ (k : ℕ) (comp : Fin k → Fin r),
    LinkPointed.HasModelInvariance comp (fun P => P.IsComparable comp ∧ W k P) IsGood
  /-- Squares vanish at good paths. -/
  square : ∀ (k : ℕ) (comp : Fin k → Fin r) (P : LinkPointed k), P.IsComparable comp → W k P →
    ∀ (A : AnalyticData P.D) (J : P.Path), IsGood P A J →
      P.differential J ∘ₗ P.differential J = 0

namespace ComparisonInputs

variable {r k : ℕ} {W : ∀ k : ℕ, LinkPointed k → Prop} {comp : Fin k → Fin r}
  {P Q : LinkPointed k} (I : ComparisonInputs r W)
include I

/-- The class is kept by moves with admissible ends. -/
private theorem keepClass (hP : P.IsComparable comp ∧ W k P) (h : P.IsMove Q)
    (hQ : Q.D.IsAdmissible) : Q.IsComparable comp ∧ W k Q :=
  ⟨hP.1.of_isMove h hQ, I.keep k comp P Q hP.1 hP.2 h hQ⟩

/-- What a short step takes from the theorems on the hat complex. -/
private theorem stepInputs : Isotopy.StepInputs where
  iso :=
    { diffeomorphism := fun E E' e z he hE hz A A' =>
        areEquivalentForGenericPaths_of_offCurves E E' e he hE A A' z hz
      meet := fun _ A _ _ hP hQ => A.toNearlySymmetricData.exists_of_holdsForGenericPath hP hQ }
  nonempty_data M := M.nonempty_multiAnalyticData
  square := MinusMoves.holdsForGenericPath_hatSquare
  triangles := I.triangles
  models := I.bandModels

omit I in
/-- The triangles that count into minus complexes at numbered basepoints. -/
private theorem endsAt_of_inputs (hE : TriangleEndsInputs) (M : MultiDiagram 4)
    (w z : Fin k → M.Surface) (hinj : Injective w) (hrange : range w = range M.w)
    (θ : M.Generator 1 2) (hadm : M.IsAdmissible)
    (h₁ : (LinkPointed.ofPair M w z hinj hrange 0 1 (by decide)).IsValid comp)
    (h₂ : (LinkPointed.ofPair M w z hinj hrange 0 2 (by decide)).IsValid comp)
    (hjumps : HS.HasPrescribedJumps M θ) (htop : MinusMoves.IsTopOfDegree M θ)
    (Δ : MultiAnalyticData M) :
    Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
      MinusTriangle.Ends (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
        (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) w := by
  obtain ⟨σ, hσ⟩ := Transport.exists_equiv_of_range_eq hinj M.w_injective hrange
  have hw : w = M.w ∘ σ.symm := funext fun a => by
    rw [Function.comp_apply, hσ, σ.apply_symm_apply]
  refine (hE M θ hadm hjumps htop (LinkPointed.exists_isMaslovRule_of_isValid h₁)
    (LinkPointed.exists_isMaslovRule_of_isValid h₂) Δ).imp fun S ⟨hS, h⟩ => ⟨hS, fun J hJ => ?_⟩
  exact (h J hJ).imp fun F ⟨hF, h'⟩ => ⟨hF, fun K K' a b => hw ▸ (h' K K' a b).comp _⟩

/-- Good paths of one diagram of the class give equivalent complexes. -/
theorem refl (hP : P.IsComparable comp) (hW : W k P) :
    AreEquivalentForGoodPaths comp IsGood P P :=
  LinkPointed.areEquivalentForGoodPaths_self_of_square hP.isValid (I.square k comp P hP hW)

omit I in
/-- Good paths exist. -/
private theorem exists_isGood (P : LinkPointed k) : ∃ A J, IsGood P A J := by
  obtain ⟨A⟩ := Diag.nonempty_analyticData P.D
  obtain ⟨J, hJ, -⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath
    (P.holdsForGenericPath_isGood A) (P.holdsForGenericPath_isGood A)
  exact ⟨A, J, hJ⟩

/-- Isotopies. -/
theorem areEquivalentForGoodPaths_of_isIsotopic (hP : P.IsComparable comp ∧ W k P)
    (hQ : Q.IsComparable comp ∧ W k Q) (h : P.IsIsotopic Q) :
    AreEquivalentForGoodPaths comp IsGood P Q :=
  (LinkPointed.areEquivalentForGoodPaths_of_isIsotopic
    (LinkPointed.isotopyInputs_of_models (comp := comp) (fun R => R.IsComparable comp ∧ W k R)
      (fun _ hR => hR.1.isValid) (fun _ _ hR hRS hS => I.keepClass hR (.inr (.inl hRS)) hS)
      (fun R hR => ⟨hR.1.dual, I.keep_dual k R hR.2⟩) (fun _ hR => hR.1.isComponentFiltered)
      (fun R hR => I.square k comp R hR.1 hR.2) I.stepInputs I.bandComputations I.ends)
    hP h hQ.1.isAdmissible).2

/-- Handleslides. -/
theorem areEquivalentForGoodPaths_of_isHandleslide (hP : P.IsComparable comp ∧ W k P)
    (hQ : Q.IsComparable comp ∧ W k Q) (h : P.IsHandleslide Q) :
    AreEquivalentForGoodPaths comp IsGood P Q :=
  (LinkPointed.slideInputs_isGood (V := fun R => R.IsComparable comp ∧ W k R)
    (Isotopy.areEquivalent_of_triangles_and_models I.triangles I.bandModels)
    (fun _ _ hR hS hRS => I.areEquivalentForGoodPaths_of_isIsotopic hR hS hRS)
    (fun _ hR => hR.1.isValid) (fun R hR => ⟨hR.1.dual, I.keep_dual k R hR.2⟩)
    (LinkPointed.hasSlideComparison_of_models I.slideModels MinusMoves.holdsForGenericPath_hatSquare
      I.triangles (endsAt_of_inputs I.ends) (fun R hR => I.square k comp R hR.1 hR.2)
      (fun _ hR => hR.1.isValid) (fun _ hR => hR.1.isComponentFiltered)
      fun _ _ hR hRS hS => I.keepClass hR (.inr (.inl hRS)) hS)).areEquivalentForGoodPaths_of_isHandleslide
    hP hQ h

/-- Diffeomorphisms. -/
theorem areEquivalentForGoodPaths_of_areDiffeomorphic (hP : P.IsComparable comp ∧ W k P)
    (hQ : Q.IsComparable comp ∧ W k Q) (h : P.AreDiffeomorphic Q) :
    AreEquivalentForGoodPaths comp IsGood P Q :=
  LinkPointed.areEquivalentForGoodPaths_of_areDiffeomorphic_of_refl
    (fun _ hR hPR => have hR' := I.keepClass hP (.inl hPR) hR.isAdmissible
      I.refl hR'.1 hR'.2) hP.1.isValid hQ.1.isValid h

/-- Stabilisations. -/
theorem areEquivalentForGoodPaths_of_isStabilisation (hP : P.IsComparable comp ∧ W k P)
    (h : P.IsStabilisation Q) : AreEquivalentForGoodPaths comp IsGood P Q :=
  LinkPointed.areEquivalentForGoodPaths_of_isStabilisation
    (V := fun R => R.IsComparable comp ∧ W k R)
    (fun R _ => exists_isGood R) (fun _ hR => hR.1.isValid)
    (fun _ _ hR hs => I.keepClass hR (.inr (.inr (.inr (.inl hs))))
      (hR.1.of_isStabilisation hs).isAdmissible)
    (fun _ _ hR hs hS => I.keepClass hR (.inr (.inr (.inl hs))) hS)
    (fun _ _ hR hS hd => I.areEquivalentForGoodPaths_of_areDiffeomorphic hR hS hd)
    (fun _ _ hR hS hs => I.areEquivalentForGoodPaths_of_isHandleslide hR hS hs)
    (I.stabilisationModels k comp) P Q hP h

/-- **Moves keep the minus complex**: from a comparable diagram of the class a move with an
admissible end leads to one with an equivalent minus complex, for all data and good paths. -/
theorem areEquivalentForGoodPaths_of_isMove (hP : P.IsComparable comp ∧ W k P)
    (hQ : Q.D.IsAdmissible) (h : P.IsMove Q) :
    (Q.IsComparable comp ∧ W k Q) ∧ AreEquivalentForGoodPaths comp IsGood P Q := by
  have hQ' := I.keepClass hP h hQ
  refine ⟨hQ', ?_⟩
  rcases h with h | h | h | h | h
  · exact I.areEquivalentForGoodPaths_of_areDiffeomorphic hP hQ' h
  · exact I.areEquivalentForGoodPaths_of_isIsotopic hP hQ' h
  · exact I.areEquivalentForGoodPaths_of_isHandleslide hP hQ' h
  · exact I.areEquivalentForGoodPaths_of_isStabilisation hP h
  · exact (I.areEquivalentForGoodPaths_of_isStabilisation hQ' h).symm

end ComparisonInputs

end FloerAnalysis.Link

end
