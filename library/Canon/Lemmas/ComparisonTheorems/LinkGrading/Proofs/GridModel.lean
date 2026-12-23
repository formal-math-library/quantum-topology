/-
The minus complex of a diagram of a link with any number of pairs is a grid complex.
-/
import Canon.Lemmas.ComparisonTheorems.LinkGrading.PairModels
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.GridDiagram
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.LeadsToGrid
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.ModelInvariance
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ComparisonInputsOfTriangles
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreePairCounts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.RegionPush
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SphereTower
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# The comparison with a grid, with several pairs on a component

Let an admissible diagram of a link in the three-sphere have pairs of basepoints on every component.
For every data of nearly symmetric almost complex structures a generic path has gradings with which
the minus complex is quasi-isomorphic, as a filtered complex, to the grid complex of a presentation
of the link, the variables of the pairs acting as those of distinct columns on the same components
(Manolescu, Ozsváth and Sarkar, Theorem 1.1 and Section 3).

## Main definitions

* `ComparisonTheorems.LinkGrading.HasGridModel`: the complex of a diagram is that of a presentation.

## Main results

* `ComparisonTheorems.LinkGrading.exists_gridModel_of_isGood`: the comparison at good paths.
* `ComparisonTheorems.LinkGrading.holdsForGenericPath_exists_gridModel`: the comparison for all data.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Link
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.LinkGrading

open LinkPointed (IsComparable IsGood IsOverSphereTower)

variable {k l : ℕ}

/-- The differential squares to zero at a good path of a comparable diagram over a sphere tower. -/
theorem differential_comp_self {comp : Fin k → Fin l} {P : LinkPointed k}
    (hP : P.IsComparable comp) (hW : P.IsOverSphereTower) {A : AnalyticData P.D} {J : P.Path}
    (hJ : IsGood P A J) :
    P.differential J ∘ₗ P.differential J = 0 :=
  hW.differential_comp_self BDC.moveInputs
    (fun D A hnice => (counts_in_nice_diagrams_polygonDomain D A hnice).imp
      fun _ ⟨hS, hd, h⟩ => ⟨hS, hd, fun K hK x y φ hw hμ =>
        ⟨fun f hf hp => ((h K hK x y φ hw hμ).1 f hf hp).2, (h K hK x y φ hw hμ).2⟩⟩)
    hP hJ

/-- The inputs of the comparison of minus complexes along moves. -/
theorem comparisonInputs (l : ℕ) : ComparisonInputs l fun _ P => P.IsOverSphereTower :=
  comparisonInputs_of_triangles
    (fun _ Δ _ hM hu hv => Δ.holdsForGenericPaths_triangleFacts hM hu hv)
    (fun _ _ _ _ _ hW hm hQ => hW.of_isMove hm hQ) (fun _ _ hW => hW.dual)
    (fun _ _ => LinkPointed.hasModelInvariance (fun _ h => h.1.isValid)
      (fun _ _ h hs => ⟨h.1.of_isStabilisation hs,
        h.2.of_isMove (.inr (.inr (.inr (.inl hs)))) (h.1.of_isStabilisation hs).isAdmissible⟩)
      fun _ h _ _ hJ => differential_comp_self h.1 h.2 hJ)
    fun _ _ _ hP hW _ _ hJ => differential_comp_self hP hW hJ

/-- The complex `δ` of a diagram with the pair `i` on the component `comp i` is, with the gradings
`M` and `A`, a filtered complex quasi-isomorphic to the grid complex of a presentation of the link
`L`, the variable of the pair `i` acting as that of a column on the component `comp i`, distinct
pairs having distinct columns. -/
def HasGridModel (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (comp : Fin k → Fin l) {Γ : Type} (M : Γ → ℤ) (A : Γ → Fin l → ℚ)
    (δ : (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (Γ →₀ MvPolynomial (Fin k) (ZMod 2))) : Prop :=
  _root_.Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
    (alexanderLevel comp A) δ ∧
  ∃ (n : ℕ) (G : Diagram n) (start : Fin l → Fin n) (u : Fin k → Fin n),
    G.PresentsAt start L ∧ Injective u ∧ (∀ i, G.comp (u i) = G.comp (start (comp i))) ∧
      letI := (MvPolynomial.rename u : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      _root_.Grid.FilteredQuasiIsomorphic (fun i : Fin k => Pi.single (G.comp (u i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin k) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin k) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (G.comp (start j))) δ

/-- **The comparison at good paths.** -/
theorem exists_gridModel_of_isGood
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {P : LinkPointed k}
    {comp : Fin k → Fin l} (hP : P.IsComparable comp) (hW : P.IsOverSphereTower)
    (hlead : LeadsToGrid L P comp) {A : AnalyticData P.D} {J : P.Path} (hJ : IsGood P A J) :
    ∃ M A', P.IsRelativeGrading comp M A' ∧ HasGridModel L comp M A' (P.differential J) := by
  let Ok : ∀ k : ℕ, LinkPointed k → (Fin k → Fin l) → Prop := fun k P comp =>
    P.IsComparable comp ∧ P.IsOverSphereTower
  have I := comparisonInputs l
  have valid : ∀ k P comp, Ok k P comp → P.IsValid comp := fun k P comp h => h.1.isValid
  have refl : ∀ k (P : LinkPointed k) comp, Ok k P comp →
      LinkPointed.AreEquivalentForGoodPaths comp IsGood P P := fun k P comp h =>
    LinkPointed.areEquivalentForGoodPaths_self_of_square (valid k P comp h)
      fun A J hJ => differential_comp_self h.1 h.2 hJ
  have good : ∀ k (P : LinkPointed k) comp, Ok k P comp → ∃ A J, IsGood P A J := fun k P _ _ => by
    obtain ⟨A⟩ := Diag.nonempty_analyticData P.D
    exact ⟨A, Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
      (P.holdsForGenericPath_isGood A)⟩
  have hOk : Ok k P comp := ⟨hP, hW⟩
  obtain ⟨n, hn, G, start, e, Q, comp', σ, hG, he, hlead, hcomp', hmove⟩ := hlead
  obtain ⟨M₀, L₀, hML₀⟩ := (valid k P comp hOk).gradings
  -- the last move goes to the torus diagram, numbered back; the chain runs through admissible
  -- diagrams
  set Q₁ := (gridColumns G hn).renumber σ.symm with hQ₁
  obtain ⟨hQ, u, hu, hmodel⟩ := isPairModel_of_admissibleSteps Ok (fun _ P => IsGood P) valid good
    refl (fun _ _ _ _ h hm hQ => I.areEquivalentForGoodPaths_of_isMove h hQ hm)
    (fun k P i Q comp h hQ => ⟨⟨h.1.of_isFreeStep hQ, h.2.of_isFreeStep hQ⟩,
      fun A A' J J' hJ hJ' M L' hML M' L'' hML' =>
        I.filteredQuasiIsomorphicAlong_of_isFreeStep h hQ (h.2.of_isFreeStep hQ)
          (fun _ _ S => S.hasPairCounts h.1.isValid) A A' J J' hJ hJ' M L' hML M' L'' hML'⟩)
    hOk hJ hML₀ (LeadsTo.admissibleSteps (y := ⟨n, Q₁, comp'⟩)
      (hlead.tail (.move hmove.of_renumber)) hP.isBalanced hP.injective hP.isAdmissible
      (Grid.isAdmissible_torusDiagram G.transpose hn))
  -- the torus diagram of the presentation, with a path that serves the bridge and is good
  set v : Fin k → Fin n := fun i => G.O.symm (σ (u i)) with hv
  have hOv : G.O ∘ v = σ ∘ u := funext fun i => G.O.apply_symm_apply _
  obtain ⟨B, hB⟩ := exists_data_filteredQuasiIsomorphicAlong_gridPointed hn G v e
  obtain ⟨K', ⟨M', L', hML', hbridge⟩, hK'⟩ := Grid.exists_of_holdsForGenericPath
    B.toNearlySymmetricData (holdsForGenericPath_and (A := B.toNearlySymmetricData) hB
      ((gridPointed G.transpose hn).holdsForGenericPath_isGood B))
  -- the model along the renumbering
  obtain ⟨C, K, hK⟩ := good n Q₁ comp' hQ
  obtain ⟨M₁, L₁, hML₁⟩ := (valid n Q₁ comp' hQ).gradings
  have hm₁ := hmodel C K hK M₁ L₁ hML₁
  have hren : comp' ∘ σ.symm = fun j => e (G.comp (G.O.symm j)) := funext hcomp'
  have hback : Q₁.renumber σ = gridColumns G hn := LinkPointed.renumber_symm_renumber _ σ
  have heq : LinkPointed.AreEquivalentForGoodPaths (comp' ∘ σ.symm) IsGood (Q₁.renumber σ)
      (gridColumns G hn) := by
    have h := refl n _ _ ⟨hQ.1.renumber σ, hQ.2.renumber σ⟩
    rw [hback] at h ⊢
    exact h
  have := Q₁.D.finite_generator
  have := (gridPointed G.transpose hn).D.finite_generator
  obtain ⟨a₂, b₂, e₂⟩ := heq C B K K' hK hK' M₁ L₁ ((Q₁.isRelativeGrading_renumber_iff σ).2 hML₁)
    M' L' (hren ▸ (isRelativeGrading_gridColumns G hn e).2 hML')
  have hm₂ := (hm₁.trans_along (u' := σ ∘ u) (comp' := comp' ∘ σ.symm)
    (fun i => by simpa using hm₁.1 i) e₂.1 (a' := 0) (b' := 0) (by
      simp only [sub_zero]
      exact (filteredQuasiIsomorphicAlong_renumber Q₁ σ hm₁.2.1).comp_renaming u
        fun i => by rw [hm₁.1 i])).of_homotopyEquivalent e₂
  -- the bridge, shifted to the gradings of the diagram
  obtain ⟨-, hC, a, b, h₁⟩ := hm₂
  have h₂ := filteredQuasiIsomorphicAlong_shift h₁ (-a) (-b)
  rw [show (fun x => M' x - a - -a) = M' from funext fun x => by ring,
    show (fun x => L' x - b - -b) = L' from funext fun x => by abel] at h₂
  have hcv : ∀ i, e (G.comp (v i)) = comp i := fun i => by
    rw [← hm₁.1 i]
    simpa using (congrFun hren (σ (u i))).symm
  simp only [hren] at h₂ hC
  simp only [hcv, hOv] at hbridge
  have h₃ := (Grid.FilteredQuasiIsomorphicAlong.trans
    (g' := fun j => Pi.single (e (G.comp (G.O.symm j))) (1 : ℚ))
    (fun i => congrArg (fun c => Pi.single c (1 : ℚ)) (hcv i)) hC h₂ hbridge.symm).symm
  have hstart : ∀ j, G.comp (start j) = e.symm j := fun j =>
    (Equiv.eq_symm_apply e).2 (he j)
  have hv' : ∀ i, G.comp (v i) = e.symm (comp i) := fun i => (Equiv.eq_symm_apply e).2 (hcv i)
  have h₄ := h₃.reindex e.symm (g' := fun i : Fin k => Pi.single (G.comp (v i)) (1 : ℚ))
    fun i j => by simp [hv', Pi.single_apply]
  simp only [Equiv.symm_apply_apply] at h₄
  have hrel := hML₀.shift (-a) (-b)
  refine ⟨_, _, hrel, hJ.isFilteredComplex hP.isValid (differential_comp_self hP hW hJ) hrel, n, G,
    start, v, hG, G.O.symm.injective.comp (σ.injective.comp hu), fun i => by rw [hv', hstart], ?_⟩
  let _ := (MvPolynomial.rename v : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  have h₅ := h₄.restrictScalars (hu := rfl) (hu' := by
    rw [MvPolynomial.rename_id]
    rfl)
  simp only [hstart]
  exact h₅

/-- Further points exchanged inside the components keep a diagram comparable. -/
theorem isComparable_withZ_comp {comp : Fin k → Fin l} {P : LinkPointed k}
    (hP : P.IsComparable comp) {τ : Equiv.Perm (Fin k)} (hτ : ∀ i, comp (τ i) = comp i) :
    (P.withZ (P.z ∘ τ)).IsComparable comp where
  isBalanced :=
    { isSpanned := hP.isBalanced.isSpanned
      z_notMem := fun i => hP.isBalanced.z_notMem (τ i)
      sum_eq_zero := fun φ hφ j => by
        have h := hP.isBalanced.sum_eq_zero φ hφ j
        rw [Finset.sum_sub_distrib] at h ⊢
        rw [← h]
        exact congrArg (· - _) (Finset.sum_equiv τ (fun i => by simp [hτ]) fun _ _ => rfl) }
  injective := hP.injective.comp τ.injective
  isAdmissible := hP.isAdmissible

/-- Further points moved inside their regions keep the relative gradings. -/
theorem isRelativeGrading_of_withZ {comp : Fin k → Fin l} {P : LinkPointed k}
    (hz : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) {z' : Fin k → P.D.Surface}
    (hz' : ∀ i, z' i ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i))
    {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin l → ℚ}
    (h : (P.withZ z').IsRelativeGrading comp M A) : P.IsRelativeGrading comp M A :=
  ⟨h.1, fun x y φ j nw nz hw hn => h.2 x y φ j nw nz hw fun i hi =>
    (FloerAnalysis.Grid.isClassMultiplicity_iff_of_mem_region P.D (hz i) (hz' i) φ _).2 (hn i hi)⟩

/-- A class with a disc has a nonnegative multiplicity at every point off the circles. -/
theorem exists_nonneg_hasClassMultiplicity {D : PointedDiagram} (A : NearlySymmetricData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x} (hJ : A.IsPath J)
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    (h : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y φ).Nonempty)
    {p : D.Surface} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ n, 0 ≤ n ∧ HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      p φ n := by
  obtain ⟨-, u, hu, -⟩ := h
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ
  exact ⟨m, GLUA.isClassMultiplicity_nonneg A hJ hu hp hm, hm⟩

/-- **The comparison for all data.**  For a generic path the classes with discs have nonnegative
multiplicities at the further points, and there are gradings, changing along the classes by the
Maslov index and the multiplicities, with which the minus complex is the grid complex of a
presentation. -/
theorem holdsForGenericPath_exists_gridModel
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {comp : Fin k → Fin l}
    (hcomp : Surjective comp) {P : LinkPointed k}
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L comp) (hadm : P.D.IsAdmissible)
    (A : NearlySymmetricData P.D)
    (hA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper))) :
    A.HoldsForGenericPath fun J =>
      (∀ (x y : P.D.Generator) (φ : WhitneyClass (torus (range ∘ P.D.lower))
          (torus (range ∘ P.D.upper)) (x : SymmetricProductSpace P.D.Surface P.D.d) y),
        (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
          (torus (range ∘ P.D.upper)) (x : SymmetricProductSpace P.D.Surface P.D.d) y φ).Nonempty →
        ∀ i, ∃ n, 0 ≤ n ∧ HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
          (range ∘ P.D.upper) (P.z i) φ n) ∧
      ∃ M A', P.IsRelativeGrading comp M A' ∧ HasGridModel L comp M A'
        (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J) := by
  suffices h : A.HoldsForGenericPath fun J => ∃ M A', P.IsRelativeGrading comp M A' ∧
      HasGridModel L comp M A'
        (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J) by
    obtain ⟨U, hU, hd, hUP⟩ := h
    exact ⟨U, hU, hd, fun J hJ => ⟨fun x y φ hφ i =>
      exists_nonneg_hasClassMultiplicity A J.2.1 hφ (hP.z_mem_offCurves i), hUP J hJ⟩⟩
  obtain ⟨τ, hτ, n, hn, G, start, e, Q, comp', σ, hG, he, hsteps, hrest⟩ :=
    exists_leadsToGrid hcomp hP
  have hcmp := isComparable_withZ_comp (hP.isComparable hadm) hτ
  have hW : P.IsOverSphereTower := IsOverSphereTower.of_isDiagramOfLink hP hadm
  refine P.holdsForGenericPath_of_good A hA (fun w' J => ∃ M A', P.IsRelativeGrading comp M A' ∧
      HasGridModel L comp M A'
        (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) w' J))
    (fun w' hw' J h => ?_) fun w' hw' a J hJ => ?_
  · rwa [← minusDifferential_eq_of_mem_region P.D P.w w' P.w_mem_offCurves hw' J]
  -- the basepoints pushed back, with the further points paired inside the components
  set P₁ := P.withZ (P.z ∘ τ)
  obtain ⟨z', hz', hinj, hpush⟩ := P₁.exists_withZ_areDiffeomorphic
    (fun i => hP.z_mem_offCurves (τ i)) w' hw'
  have hc := hcmp.moved_withZ w' hw' hz' (hinj hcmp.injective)
  obtain ⟨M, A', hrel, hmodel⟩ := exists_gridModel_of_isGood hc
    (IsOverSphereTower.of_isMove (P := P₁) hW (.inl hpush.symm) hc.isAdmissible)
    ⟨n, hn, G, start, e, Q, comp', σ, hG, he,
      Relation.ReflTransGen.head (IsLinkStep.move (.inl hpush)) hsteps, hrest⟩ hJ
  exact ⟨M, A', (P.isRelativeGrading_withZ_comp τ hτ).1 ((P₁.isRelativeGrading_moved_iff w' hw').1
    (isRelativeGrading_of_withZ (P := P₁.moved w' hw') (fun i => hP.z_mem_offCurves (τ i)) hz'
      hrel)), hmodel⟩

end ComparisonTheorems.LinkGrading
