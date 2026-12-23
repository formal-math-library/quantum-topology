/-
The two families of a numbered diagram interchanged.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.DualRegular

/-!
# Numbered diagrams with the families interchanged

The diagram `(Σ, β, α, w, z)` with the same numbering has the opposite relative gradings on every
component and, for the reversed path, the transposed minus differential.  So it is valid with the
diagram, its squares vanish with those of the diagram, and an equivalence of minus complexes of
interchanged diagrams gives one of the diagrams.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.dual`: the interchanged numbered diagram.

## Main results

* `FloerAnalysis.Link.LinkPointed.isRelativeGrading_dual_iff`: the opposite gradings.
* `FloerAnalysis.Link.LinkPointed.differential_dual_apply`: the transposed differential.
* `FloerAnalysis.Link.LinkPointed.IsValid.dual`: validity is kept.
* `FloerAnalysis.Link.LinkPointed.AreEquivalentForGoodPaths.of_dual`: equivalences transfer.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- The numbered diagram with the two families interchanged. -/
abbrev dual (P : LinkPointed k) : LinkPointed k :=
  ⟨Duality.dual P.D, P.w, P.z, P.w_injective, P.range_w⟩

/-- The relative gradings of the interchanged diagram are the opposite ones. -/
theorem isRelativeGrading_dual_iff (P : LinkPointed k) (M : P.D.Generator → ℤ)
    (A : P.D.Generator → Fin r → ℚ) :
    P.dual.IsRelativeGrading comp (fun x => -M (Duality.dualGenerator P.D x))
        (fun x => -A (Duality.dualGenerator P.D x)) ↔ P.IsRelativeGrading comp M A := by
  have hμ := fun (x y : P.D.Generator) φ μ => Duality.hasClassMaslovIndex_classEquiv_iff
    (x := (x : SymmetricProductSpace P.D.Surface P.D.d))
    (y := (y : SymmetricProductSpace P.D.Surface P.D.d))
    (q := SymmetricProductSpace.mk (S := P.D.Surface) (d := P.D.d))
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') P.D.isCurveFamily_lower
    P.D.isCurveFamily_upper P.D.crosses φ μ
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x y φ μ nw hi hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · have := h₁ ((Duality.dualGenerator P.D).symm y) ((Duality.dualGenerator P.D).symm x)
        (Duality.classEquiv φ) μ nw ((hμ x y φ μ).2 hi)
        fun i => (Duality.hasClassMultiplicity_classEquiv_iff φ _).2 (hn i)
      simp only [Equiv.apply_symm_apply, neg_sub_neg] at this
      exact this
    · have := h₂ ((Duality.dualGenerator P.D).symm y) ((Duality.dualGenerator P.D).symm x)
        (Duality.classEquiv φ) j nw nz
        (fun i hi => (Duality.hasClassMultiplicity_classEquiv_iff φ _).2 (hw i hi))
        fun i hi => (Duality.hasClassMultiplicity_classEquiv_iff φ _).2 (hz i hi)
      simp only [Equiv.apply_symm_apply, Pi.neg_apply, neg_sub_neg] at this
      exact this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x y φ μ nw hi hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
      have := h₁ (Duality.dualGenerator P.D y) (Duality.dualGenerator P.D x) ψ μ nw
        ((hμ (Duality.dualGenerator P.D y) (Duality.dualGenerator P.D x) ψ μ).1 hi)
        fun i => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hn i)
      beta_reduce
      rw [neg_sub_neg]
      exact this
    · obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
      have := h₂ (Duality.dualGenerator P.D y) (Duality.dualGenerator P.D x) ψ j nw nz
        (fun i hi => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hw i hi))
        fun i hi => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hz i hi)
      simp only [Pi.neg_apply, neg_sub_neg]
      exact this

/-- The interchanged diagram of a valid diagram is valid. -/
theorem IsValid.dual {P : LinkPointed k} (h : P.IsValid comp) : P.dual.IsValid comp where
  isAdmissible := Duality.isAdmissible_dual _ h.isAdmissible
  z_mem_offCurves i hi := h.z_mem_offCurves i hi.symm
  joined x y :=
    (h.joined (Duality.dualGenerator P.D y) (Duality.dualGenerator P.D x)).map Duality.classEquiv
  gradings := by
    obtain ⟨M, A, hMA⟩ := h.gradings
    exact ⟨_, _, (P.isRelativeGrading_dual_iff M A).2 hMA⟩

/-- For the reversed path the minus differential of the interchanged diagram is the transpose. -/
theorem differential_dual_apply (P : LinkPointed k) (J : P.Path) (x y : P.dual.D.Generator) :
    P.dual.differential (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J) (Finsupp.single x 1) y =
      P.differential J (Finsupp.single (Duality.dualGenerator P.D y) 1)
        (Duality.dualGenerator P.D x) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.upper) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.lower)) := P.dual.D.finite_generator
  refine (MinusDifferential.single_apply _ _).trans
    (Eq.trans (finsum_congr fun c => congrArg (MvPolynomial.monomial c) ?_)
      (MinusDifferential.single_apply _ _).symm)
  refine Duality.diskCount_reverse (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    P.D.isCurveFamily_lower P.D.isCurveFamily_upper P.D.crosses fun φ => ?_
  refine and_congr (forall_congr' fun μ => imp_congr (Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') P.D.isCurveFamily_lower
    P.D.isCurveFamily_upper P.D.crosses φ μ) Iff.rfl) ?_
  exact forall_congr' fun i => forall_congr' fun n =>
    iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl

/-- The minus differential is the transpose of that of the interchanged diagram. -/
theorem transposeMap_differential_dual (P : LinkPointed k) (J : P.Path) :
    haveI := P.D.finite_generator
    MinusDual.transposeMap (Duality.dualGenerator P.D).symm (Duality.dualGenerator P.D).symm
      (P.dual.differential (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J)) = P.differential J :=
  haveI := P.D.finite_generator
  MinusDual.ext_entries fun x y => by
    rw [MinusDual.transposeMap_single_apply, P.differential_dual_apply]
    simp

/-- Squares vanish with those of the interchanged diagram. -/
theorem differential_comp_self_of_dual (P : LinkPointed k) (J : P.Path)
    (h : P.dual.differential (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J) ∘ₗ
      P.dual.differential (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J) = 0) :
    P.differential J ∘ₗ P.differential J = 0 := by
  have := P.D.finite_generator
  have := P.dual.D.finite_generator
  rw [← P.transposeMap_differential_dual J, ← MinusDual.transposeMap_comp, h,
    MinusDual.transposeMap_zero]

/-- The reversed path of a good path is good for the interchanged diagram. -/
theorem IsGood.dual {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} (h : IsGood P A J) :
    IsGood P.dual (Duality.dualData A) (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J) :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ⟨Duality.isPath_reversePath h.1, PointedDiagram.IsMinusRegular.dual h.2⟩

/-- **Interchanging the families**: if the interchanged diagrams have minus complexes equivalent
up to shifts for the reversed paths, so have the diagrams. -/
theorem AreRelativelyEquivalent.of_dual {P Q : LinkPointed k} {J : P.Path} {J' : Q.Path}
    (h : AreRelativelyEquivalent comp P.dual (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J) Q.dual
      (Duality.reversePath 𝓘(ℝ, Fin Q.D.d → ℂ) J')) :
    AreRelativelyEquivalent comp P J Q J' := fun M A hP M' A' hQ => by
  have := P.D.finite_generator
  have := Q.D.finite_generator
  obtain ⟨a, b, e⟩ := h _ _ ((P.isRelativeGrading_dual_iff M A).2 hP) _ _
    ((Q.isRelativeGrading_dual_iff M' A').2 hQ)
  refine ⟨-a, -b, ?_⟩
  rw [← P.transposeMap_differential_dual J, ← Q.transposeMap_differential_dual J']
  refine MinusDual.filteredHomotopyEquivalent_transpose (comp := comp)
    (Duality.dualGenerator P.D).symm (Duality.dualGenerator Q.D).symm e ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro y
    simp only [Equiv.apply_symm_apply]
    ring
  · intro y
    simp only [Equiv.apply_symm_apply]
    abel

/-- If the interchanged diagrams have equivalent minus complexes for good paths, so have the
diagrams. -/
theorem AreEquivalentForGoodPaths.of_dual {P Q : LinkPointed k}
    (h : AreEquivalentForGoodPaths comp IsGood P.dual Q.dual) :
    AreEquivalentForGoodPaths comp IsGood P Q :=
  fun A A' _ _ hJ hJ' => AreRelativelyEquivalent.of_dual
    (h (Duality.dualData A) (Duality.dualData A') _ _ hJ.dual hJ'.dual)

end FloerAnalysis.Link.LinkPointed

end
