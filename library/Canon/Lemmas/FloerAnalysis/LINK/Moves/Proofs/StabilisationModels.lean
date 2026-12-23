/-
Numbered minus complexes of a diagram and of its model from corresponding discs.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Stabilisation
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.MINUS.DifferentialEquiv
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.FloerAnalysis.Stab.ModelGradings
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs

/-!
# The models of a numbered stabilisation

Let a bijection of the generators of two valid numbered diagrams carry relative gradings back, and
let the discs of index one of a good path of the first correspond, with the same multiplicities at
every numbered basepoint, to those of a path of the second whose discs of index at most one are
regular.  Then the minus differentials are conjugate and continuation makes the minus complexes of
all good paths equivalent up to shifts.  The model of a stabilisation, with the pairs carried over,
has corresponding classes of equal indices and multiplicities, so only the correspondence of the
discs is left for it.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.indexOneOrbits`: orbits of index one of given multiplicities.
* `FloerAnalysis.Link.LinkPointed.modelPointed`: the model with the numbered pairs carried over.

## Main results

* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_of_orbits`: the equivalence.
* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_modelPointed_of_orbits`: for a model.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open PointedDiagram FloerAnalysis.Stab

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- The discs up to translation of the classes of index one and of multiplicities `n` at the
numbered basepoints, from one generator to another. -/
def indexOneOrbits (P : LinkPointed k) (J : P.Path) (x y : P.D.Generator) (n : Fin k →₀ ℕ) :
    Set (Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)) :=
  {O | ∃ φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1,
    IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 ∧
      (∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.w i) φ (n i)) ∧
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ}

variable {P Q : LinkPointed k}

/-- A coefficient of the minus differential counts the orbits of index one of its exponent. -/
theorem natCard_discs_eq (P : LinkPointed k) (J : P.Path) (x y : P.D.Generator)
    (n : Fin k →₀ ℕ) :
    Nat.card (MinusDifferential.Discs SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) P.w J n x.1 y.1) = Nat.card (P.indexOneOrbits J x y n) := by
  obtain ⟨e⟩ := Stab.nonempty_sigma_equiv (J := J) (Tα := torus (range ∘ P.D.lower))
    (Tβ := torus (range ∘ P.D.upper)) (x := x.1) (y := y.1)
    (fun φ => HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) φ 1 ∧
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) φ μ → μ = 1) ∧
      ∀ (i : Fin k) m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) (P.w i) φ m ↔ m = n i)
  refine (Nat.card_congr e).trans (Nat.card_congr (Equiv.setCongr (Set.ext fun O => ?_)))
  constructor
  · rintro ⟨φ, ⟨h1, -, h3⟩, hO⟩
    exact ⟨φ, h1, fun i => (h3 i _).2 rfl, hO⟩
  · rintro ⟨φ, h1, h3, hO⟩
    refine ⟨φ, ⟨h1, fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex
      P.D.isCurveFamily_lower P.D.isCurveFamily_upper P.D.crosses φ).unique hμ h1,
      fun i m => ?_⟩, hO⟩
    obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (P.w_mem_offCurves i)
    exact ⟨fun hm => DiagramClasses.hasClassMultiplicity_unique hwa hwb hm (h3 i),
      fun hm => hm ▸ h3 i⟩

variable (e : P.D.Generator ≃ Q.D.Generator) {J : P.Path} {J' : Q.Path}

/-- A complex equivalent up to shifts to the first is so to the second, when a bijection of the
generators conjugates the differentials and carries relative gradings back. -/
theorem AreRelativelyEquivalent.trans_generatorEquiv
    (hd : ∀ v, Q.differential J' (Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) e v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) e (P.differential J v))
    (hgrad : ∀ M A, Q.IsRelativeGrading comp M A → P.IsRelativeGrading comp (M ∘ e) (A ∘ e))
    {R : LinkPointed k} {K : R.Path} (h : AreRelativelyEquivalent comp R K P J) :
    AreRelativelyEquivalent comp R K Q J' := by
  intro M₀ A₀ h₀ M A hM
  obtain ⟨a, b, f⟩ := h M₀ A₀ h₀ _ _ (hgrad M A hM)
  have := P.D.finite_generator
  have := R.D.finite_generator
  have := Q.D.finite_generator
  refine ⟨a, b, f.trans (FilteredHomotopyEquivalent.of_generatorEquiv f.2.1
    (Transport.isFilteredComplex_of_equiv (comp := comp) e f.2.1 hd) e
    (fun _ => rfl) (fun _ => rfl) fun x => ?_)⟩
  rw [← Finsupp.domLCongr_single (R := MvPolynomial (Fin k) (ZMod 2)) e x 1]
  refine Eq.trans ?_ (hd _).symm
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

variable {e}

/-- **The equivalence from corresponding discs.**  Let the squares of the differentials vanish at
good paths, let a bijection of the generators of two valid diagrams carry relative gradings back,
and let the orbits of index one of a good path of the first correspond, multiplicity by
multiplicity, to those of a path of the second whose discs of index at most one are regular.  Then
good paths of the two diagrams have minus complexes equivalent up to shifts. -/
theorem areEquivalentForGoodPaths_of_orbits [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hsqP : ∀ (B : AnalyticData P.D) (K : P.Path),
      IsGood P B K → P.differential K ∘ₗ P.differential K = 0)
    (hsqQ : ∀ (B : AnalyticData Q.D) (K : Q.Path),
      IsGood Q B K → Q.differential K ∘ₗ Q.differential K = 0)
    (hP : P.IsValid comp) (hQ : Q.IsValid comp)
    (hgrad : ∀ M A, Q.IsRelativeGrading comp M A → P.IsRelativeGrading comp (M ∘ e) (A ∘ e))
    {A : AnalyticData P.D} (hJ : IsGood P A J) {A' : AnalyticData Q.D} (hJ' : A'.IsPath J')
    (hr' : MinusContinuation.HasRegularLowDiscs 3 J')
    (horb : ∀ (x y : P.D.Generator) (n : Fin k →₀ ℕ),
      Nonempty (P.indexOneOrbits J x y n ≃ Q.indexOneOrbits J' (e x) (e y) n)) :
    AreEquivalentForGoodPaths comp IsGood P Q := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ Q.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ Q.D.upper)) := Q.D.finite_generator
  have hd : ∀ v, Q.differential J' (Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) e v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) e (P.differential J v) :=
    fun v => MinusDifferential.domLCongr_of_natCard (J := J) (J' := J') (w := P.w)
    (w' := Q.w) e (hJ.finite_indexOneDiscs hP) hr'.finite (fun x y n => by
      obtain ⟨i⟩ := horb x y n
      exact ((Q.natCard_discs_eq J' _ _ n).trans (Nat.card_congr i).symm).trans
        (P.natCard_discs_eq J x y n).symm) v
  have hsq' : Q.differential J' ∘ₗ Q.differential J' = 0 := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨v, rfl⟩ := (Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) e).surjective c
    rw [LinearMap.comp_apply, hd, hd, ← LinearMap.comp_apply, hsqP A J hJ]
    simp
  obtain ⟨K, hK, -⟩ := A'.toNearlySymmetricData.exists_of_holdsForGenericPath
    (Q.holdsForGenericPath_isGood A') (Q.holdsForGenericPath_isGood A')
  obtain ⟨N, em, F, hem, H⟩ :=
    exists_isRegularJoining hQ hJ' hK.1 hr' (hK.hasRegularLowDiscs hQ)
  have hJK : AreRelativelyEquivalent comp Q J' Q K :=
    Continuation.areRelativelyEquivalent_of_joining H hem hQ hsq' (hsqQ A' K hK)
  intro A₁ A₂ J₁ J₂ h₁ h₂
  exact (((areEquivalentForGoodPaths_self_of_square hP hsqP A₁ A J₁ J h₁ hJ
    ).trans_generatorEquiv e hd hgrad).trans hJK hQ.gradings).trans
      (areEquivalentForGoodPaths_self_of_square hQ hsqQ A' A₂ K J₂ hK h₂) hQ.gradings

/-! ### The model -/

variable (P) (c : BoundaryCoordinates P.D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))

/-- The model of the stabilisation in a coordinate, with the numbered pairs carried over. -/
abbrev modelPointed : LinkPointed k :=
  P.carried (modelDiagram P.D c hc hdis) (oldMap c)
    ((oldMap c).injOn.mono (range_subset_iff.2 fun m => by
      rw [oldMap_source]; exact notMem_small_disc _ ((notMem_coord_source P.D c hdis).2.2 m)))
    (range_comp _ _).symm

variable {P c}

/-- The model is a numbered stabilisation at its point. -/
theorem isStabilisationAt_modelPointed (hzs : ∀ i, P.z i ∉ (c.coord 0).source) :
    P.IsStabilisationAt (P.modelPointed c hc hdis) (c.point 0) := by
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram P.D c hc hdis
  refine ⟨f, hf, fun ⟨i, hi⟩ => hzs i (hi ▸ c.point_mem 0), fun i => ⟨hold ?_, hold (hzs i)⟩⟩
  obtain ⟨m, hm⟩ : P.w i ∈ range P.D.w := P.range_w ▸ mem_range_self i
  exact hm ▸ (notMem_coord_source P.D c hdis).2.2 m

variable {hc hdis}

/-- **Gradings pull back**: relative gradings of the model are relative gradings of the diagram
at the corresponding generators. -/
theorem isRelativeGrading_comp_modelGenerator (hzs : ∀ i, P.z i ∉ (c.coord 0).source)
    (hzoff : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    {M : (P.modelPointed c hc hdis).D.Generator → ℤ}
    {A : (P.modelPointed c hc hdis).D.Generator → Fin r → ℚ}
    (h : (P.modelPointed c hc hdis).IsRelativeGrading comp M A) :
    P.IsRelativeGrading comp (M ∘ modelGenerator hc hdis) (A ∘ modelGenerator hc hdis) := by
  obtain ⟨-, -, hw⟩ := notMem_coord_source P.D c hdis
  have hws : ∀ i, P.w i ∉ (c.coord 0).source := fun i => by
    obtain ⟨m, hm⟩ : P.w i ∈ range P.D.w := P.range_w ▸ mem_range_self i
    exact hm ▸ hw m
  have hwo := fun i => oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hws i)
    (P.w_mem_offCurves i)
  have hzo := fun i => oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hzs i) (hzoff i)
  refine ⟨fun x y φ μ nw hμ hn => ?_, fun x y φ j nw nz hnw hnz => ?_⟩
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, g, hg, hold, hnew⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (P.modelPointed c hc hdis).D.isCurveFamily_lower
      (P.modelPointed c hc hdis).D.isCurveFamily_upper (P.modelPointed c hc hdis).D.crosses ψ
    obtain rfl : ν = μ := maslovIndex_model_eq x y φ ψ f g μ ν hold hnew hf hg hμ hν
    refine h.1 _ _ ψ ν nw hν fun i => (hg _ (hwo i).2 _).2 ?_
    rw [(hf _ (P.w_mem_offCurves i) _).1 (hn i)]
    exact (hold _ (hwo i).1 (P.w_mem_offCurves i)).symm
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, g, hg, hold, -⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    refine h.2 _ _ ψ j nw nz (fun i hi => (hg _ (hwo i).2 _).2 ?_)
      fun i hi => (hg _ (hzo i).2 _).2 ?_
    · rw [(hf _ (P.w_mem_offCurves i) _).1 (hnw i hi)]
      exact (hold _ (hwo i).1 (P.w_mem_offCurves i)).symm
    · rw [(hf _ (hzoff i) _).1 (hnz i hi)]
      exact (hold _ (hzo i).1 (hzoff i)).symm

/-- **The model from corresponding discs.**  When the squares vanish at good paths and, for some
good path of a valid diagram, a path of data of its model has regular discs of index at most one
and orbits of index one in bijection, multiplicity by multiplicity, with those of the good path,
the minus complexes of good paths of the diagram and of its model are equivalent. -/
theorem areEquivalentForGoodPaths_modelPointed_of_orbits [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hsqP : ∀ (B : AnalyticData P.D) (K : P.Path),
      IsGood P B K → P.differential K ∘ₗ P.differential K = 0)
    (hsqQ : ∀ (B : AnalyticData (P.modelPointed c hc hdis).D)
      (K : (P.modelPointed c hc hdis).Path), IsGood (P.modelPointed c hc hdis) B K →
        (P.modelPointed c hc hdis).differential K ∘ₗ
          (P.modelPointed c hc hdis).differential K = 0)
    (hP : P.IsValid comp) (hQ : (P.modelPointed c hc hdis).IsValid comp) (hzs : ∀ i, P.z i ∉ (c.coord 0).source) {A : AnalyticData P.D}
    {J : P.Path} (hJ : IsGood P A J) {A' : AnalyticData (P.modelPointed c hc hdis).D}
    {J' : (P.modelPointed c hc hdis).Path} (hJ' : A'.IsPath J')
    (hr' : MinusContinuation.HasRegularLowDiscs 3 J')
    (horb : ∀ (x y : P.D.Generator) (n : Fin k →₀ ℕ),
      Nonempty (P.indexOneOrbits J x y n ≃ (P.modelPointed c hc hdis).indexOneOrbits J'
        (modelGenerator hc hdis x) (modelGenerator hc hdis y) n)) :
    AreEquivalentForGoodPaths comp IsGood P (P.modelPointed c hc hdis) :=
  areEquivalentForGoodPaths_of_orbits hsqP hsqQ hP hQ
    (fun _ _ h => isRelativeGrading_comp_modelGenerator hzs hP.z_mem_offCurves h) hJ hJ' hr' horb

end FloerAnalysis.Link.LinkPointed

end
