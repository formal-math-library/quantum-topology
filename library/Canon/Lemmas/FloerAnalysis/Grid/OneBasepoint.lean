/-
The hat complex of a diagram with one basepoint in the notation of the link complex.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Diagrams with one basepoint

For a pointed diagram with a single basepoint `w` and one further point `z`, the relative degree
and the levels of the hat complex are the relative Maslov and Alexander gradings of the link
complex of the pair `(w, z)`.  When any two generators are joined by a class, an Alexander grading
of the link complex is a level plus a constant.  Gradings of the link complex give a copy of the
hat complex.

## Main results

* `FloerAnalysis.Grid.hatDifferential_eq_one`, `FloerAnalysis.Grid.finite_range_toFinset_eq`.
* `FloerAnalysis.Grid.relative_gradings_of_isHatComplex`: gradings from a copy of the hat complex.
* `FloerAnalysis.Grid.exists_isLevel_add_const`: a level from an Alexander grading.
* `FloerAnalysis.Grid.gradedHatComplex`: the copy of the hat complex given by gradings, with
  `FloerAnalysis.Grid.isHatComplex_gradedHatComplex`.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

variable {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

omit [Subsingleton (Fin D.k)] in
/-- With one index the points of a family are one point. -/
theorem finite_range_toFinset_eq [Subsingleton (Fin D.k)] (z : Fin D.k → D.Surface) :
    (Set.finite_range z).toFinset = {z i₀} := by
  ext p
  simp only [Set.Finite.mem_toFinset, Set.mem_range, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ => by rw [← hi, Subsingleton.elim i i₀], fun h => ⟨i₀, h.symm⟩⟩

/-- The hat differential in the notation of the link complex. -/
theorem hatDifferential_eq_one :
    D.hatDifferential J = hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => D.w i₀) J := by
  unfold PointedDiagram.hatDifferential hatFloerDifferential
  refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _ ?_)
  congr 1
  funext φ
  refine propext (and_congr_right fun _ => ⟨fun h _ => h i₀, fun h i => ?_⟩)
  rw [Subsingleton.elim i i₀]
  exact h 0

/-- **Gradings from a copy of the hat complex**: its lifts are relative Maslov and Alexander
gradings of the link complex. -/
theorem relative_gradings_of_isHatComplex {p : D.Surface} {C : GridConcordance.FilteredComplex}
    (e : C.Generator ≃ D.Generator)
    (hm : ∀ x y m, D.HasDegreeDifference (e x) (e y) m → C.maslov x - C.maslov y = m)
    (hl : D.IsLevel {p} (C.level ∘ e.symm)) :
    (∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ) (nw : Fin 1 → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        ((fun _ : Fin 1 => D.w i₀) i) φ (nw i)) →
      C.maslov (e.symm x) - C.maslov (e.symm y) = maslovDifference μ nw) ∧
    ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (j : Fin 1) (nw nz : Fin 1 → ℤ),
      (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) ((fun _ : Fin 1 => D.w i₀) i) φ (nw i)) →
      (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) ((fun _ : Fin 1 => p) i) φ (nz i)) →
      (C.level (e.symm x) : ℚ) - C.level (e.symm y) = alexanderDifference id nw nz j := by
  refine ⟨fun x y φ μ nw hμ hn => hm _ _ _ ?_, fun x y φ j nw nz hw hz => ?_⟩
  · rw [e.apply_symm_apply, e.apply_symm_apply]
    refine ⟨φ, μ, fun _ => nw 0, hμ, fun i => Subsingleton.elim i₀ i ▸ hn 0, ?_⟩
    simp [maslovDifference, Fintype.sum_subsingleton _ i₀]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have h := hl x y φ (nw 0) (fun _ => nz 0)
      (fun i => Subsingleton.elim i₀ i ▸ hw 0 rfl)
      (fun q hq => Finset.mem_singleton.1 hq ▸ hz 0 rfl)
    simp only [Function.comp_apply, Finset.sum_singleton, Int.cast_sub] at h
    rw [← Int.cast_sub, h]
    simp [alexanderDifference, Finset.filter_true_of_mem]

variable (hconn : ∀ x y : D.Generator,
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
      ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c)

omit [Subsingleton (Fin D.k)] in
include hconn in
/-- Any two generators have a relative degree. -/
theorem exists_hasDegreeDifference (x y : D.Generator) : ∃ m, D.HasDegreeDifference x y m := by
  obtain ⟨φ, c, hc⟩ := hconn x y
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  exact ⟨_, φ, μ, fun _ => c, hμ, hc, rfl⟩

omit [Subsingleton (Fin D.k)] in
include hconn in
/-- Any two generators are joined by a class with multiplicities at every point off the
curves. -/
theorem exists_class_multiplicities {z : Finset D.Surface}
    (hz : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (x y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ) (n : D.Surface → ℤ),
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c) ∧
        ∀ p ∈ z, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ (n p) := by
  obtain ⟨φ, c, hc⟩ := hconn x y
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact ⟨φ, c, f, hc, fun p hp => (hf p (hz p hp) _).2 rfl⟩

omit [Subsingleton (Fin D.k)] in
include hconn in
/-- **A level from an Alexander grading**: it is the grading less a constant. -/
theorem exists_isLevel_add_const {p : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {A : D.Generator → Fin 1 → ℚ}
    (hA : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (j : Fin 1) (nw nz : Fin 1 → ℤ),
      (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) ((fun _ : Fin 1 => D.w i₀) i) φ (nw i)) →
      (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) ((fun _ : Fin 1 => p) i) φ (nz i)) →
      A x j - A y j = alexanderDifference id nw nz j) :
    ∃ (L : D.Generator → ℤ) (κ : ℚ), D.IsLevel {p} L ∧ ∀ x, A x 0 = L x + κ := by
  have hdiff : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c n : ℤ),
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ c →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n →
      A x 0 - A y 0 = ((n - c : ℤ) : ℚ) := fun x y φ c n hc hn => by
    simpa [alexanderDifference, Finset.filter_true_of_mem] using
      hA x y φ 0 (fun _ => c) (fun _ => n) (fun _ _ => hc) (fun _ _ => hn)
  rcases isEmpty_or_nonempty D.Generator with hG | ⟨⟨x₀⟩⟩
  · exact ⟨fun x => isEmptyElim x, 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  choose φ c n hc hn using fun x => exists_class_multiplicities hconn (z := {p})
    (fun q hq => Finset.mem_singleton.1 hq ▸ hp) x x₀
  have hval : ∀ x, A x 0 = ((n x p - c x : ℤ) : ℚ) + A x₀ 0 := fun x => by
    rw [← hdiff x x₀ (φ x) (c x) (n x p) (hc x i₀) (hn x p (Finset.mem_singleton_self p)),
      sub_add_cancel]
  refine ⟨fun x => n x p - c x, A x₀ 0, fun x y ψ c' n' hc' hn' => ?_, hval⟩
  have h := hdiff x y ψ c' (n' p) (hc' i₀) (hn' p (Finset.mem_singleton_self p))
  rw [hval x, hval y, add_sub_add_right_eq_sub] at h
  simp only [Finset.sum_singleton]
  exact_mod_cast h

variable {M : D.Generator → ℤ}
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ) (nw : Fin 1 → ℤ),
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
    (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      ((fun _ : Fin 1 => D.w i₀) i) φ (nw i)) → M x - M y = maslovDifference μ nw)

include hM in
/-- A Maslov grading of the link complex has the differences of the relative degree. -/
theorem maslov_sub_eq {x y : D.Generator} {m : ℤ} (h : D.HasDegreeDifference x y m) :
    M x - M y = m := by
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := h
  rw [hM x y φ μ (fun _ => nw i₀) hμ fun _ => hn i₀]
  simp [maslovDifference, Fintype.sum_subsingleton _ i₀]

variable {z : Finset D.Surface} (L : D.Generator → ℤ)
  (hsq : D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
  (hmono : ∀ x, ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, L y ≤ L x)

/-- **The copy of the hat complex given by gradings**: the generators with a Maslov grading of the
link complex and a function that the differential does not raise. -/
@[reducible] def gradedHatComplex : GridConcordance.FilteredComplex where
  Generator := D.Generator
  finite_generator := D.finite_generator
  maslov := M
  level := L
  d := D.hatDifferential J
  d_comp_d := hsq
  maslov_of_mem_support x y hy := by
    have := maslov_sub_eq i₀ hM (D.hasDegreeDifference_of_mem_support hy)
    omega
  level_le_of_mem_support := hmono

/-- It is a copy of the hat complex filtered by `z` when the function is a level for `z`. -/
theorem isHatComplex_gradedHatComplex (hL : D.IsLevel z L) :
    IsHatComplex D J z (gradedHatComplex i₀ hM L hsq hmono) :=
  ⟨Equiv.refl _, fun _ _ _ h => maslov_sub_eq i₀ hM h, hL, fun _ _ => rfl⟩

end FloerAnalysis.Grid
