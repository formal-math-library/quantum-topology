/-
A smoothing whose fringes wind is isomorphic to no smoothing without marks.
-/
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars

/-!
# The obstruction of the fringes

Colour the sides of the marks of a smoothing by two signs, opposite at each mark and constant
along each interval.  On a surface from nothing with such colours the seams join sources to sinks
of one colour, so if no such colouring of the smoothing has as many positive sources as positive
sinks, no surface from nothing to it can be coloured.  Such a smoothing then pairs to zero with
everything, so the empty surface does not factor through it at `ω = i`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isEmpty_colouring_of_winding`;
* `ClarkMorrisonWalker.DisCob.eq_zero_of_factor`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace DisorientedSurface

variable {S T U : DisorientedSmoothing}

/-- If every colouring of the sides of the marks, opposite at each mark and constant along each
interval, has another number of positive sources than of positive sinks, then no surface from
nothing to the smoothing can be coloured. -/
theorem isEmpty_colouring_of_winding
    (hS : ∀ β : S.Mark × Bool → Bool, (∀ m, β (m, false) = !β (m, true)) →
      (∀ x, β (inl x.1, x.2) = β (inr (S.interval x).1, (S.interval x).2)) →
        Nat.card {s : S.Source // β (inl s, true) = true} ≠
          Nat.card {t : S.Sink // β (inr t, true) = true})
    (A : DisorientedSurface DisorientedSmoothing.empty S) : IsEmpty A.Colouring := by
  refine ⟨fun col => hS (fun x => col.1 (A.regionOf (sidePiece A.seamOf (inr x.1) x.2)))
    (fun m => col.2 (A.seamOf (inr m)))
    (fun x => congrArg col.1 (A.regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩))) ?_⟩
  refine Nat.card_congr (Equiv.subtypeEquiv A.upperExit fun s => ?_)
  show (col.1 (A.regionOf (inr (inr (A.seamOf (inr (inl s)), true)))) = true) ↔
    col.1 (A.regionOf (inr (inr (A.seamOf (inr (inr (A.upperExit s))), true)))) = true
  rw [A.seamOf_upperExit]

/-- A glued surface whose lower piece cannot be coloured cannot be coloured. -/
theorem isEmpty_colouring_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    [IsEmpty f.Colouring] : IsEmpty (f.comp g).Colouring :=
  ⟨fun col => isEmptyElim (α := f.Colouring)
    ⟨fun r => col.1 (Quot.mk _ (inl r)), fun z => col.2 (Quot.mk _ (inl z))⟩⟩

/-- A surface without colourings has twisted sum zero. -/
theorem gradedTwist_of_isEmpty {K : Type} [CommRing K] (μ I : Kˣ) (Y : DisorientedSurface S T)
    [IsEmpty Y.Colouring] : Y.gradedTwist μ I = 0 := by
  rw [gradedTwist, twistSum, finsum_of_isEmpty, ite_self]

end DisorientedSurface

namespace DisCob

open Twist DisorientedSurface

/-- A combination from nothing to the smoothing followed by anything has twisted sum zero. -/
theorem combinationTwist_comp_eq_zero {K : Type} [CommRing K] {R : Type} [CommRing R] [Algebra R K]
    (μ I : Kˣ) {S : DisorientedSmoothing}
    (hS : ∀ A : DisorientedSurface DisorientedSmoothing.empty S, IsEmpty A.Colouring)
    (p : Free.of R DisorientedSmoothing.empty ⟶ Free.of R S)
    (q : Free.of R S ⟶ Free.of R DisorientedSmoothing.empty) :
    combinationTwist μ I (p ≫ q) = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => rw [Limits.zero_comp, map_zero]
  | add a a' ha ha' => rw [Preadditive.add_comp, map_add, ha, ha', add_zero]
  | single f a =>
    induction q using Finsupp.induction_linear with
    | zero => rw [Limits.comp_zero, map_zero]
    | add b b' hb hb' => rw [Preadditive.comp_add, map_add, hb, hb', add_zero]
    | single g b =>
      induction f using Quotient.ind with | _ A => ?_
      induction g using Quotient.ind with | _ B => ?_
      refine (congrArg (combinationTwist μ I)
        (Free.single_comp_single R DisorientedSmoothing _ _ a b)).trans ?_
      refine (Finsupp.linearCombination_single _ _ _).trans ?_
      exact (congrArg ((a * b) • ·) (@gradedTwist_of_isEmpty DisorientedSmoothing.empty
        DisorientedSmoothing.empty K _ μ I (A.comp B)
        (@DisorientedSurface.isEmpty_colouring_comp _ _ _ A B (hS A)))).trans (smul_zero _)

/-- **What factors through a smoothing with winding fringes is no nonzero multiple of the empty
surface** over the Gaussian integers at `ω = i`. -/
theorem eq_zero_of_factor {S : DisorientedSmoothing}
    (hS : ∀ A : DisorientedSurface DisorientedSmoothing.empty S, IsEmpty A.Colouring)
    (x : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ of S)
    (y : (of S : DisCob GaussianInt gaussianI) ⟶ of DisorientedSmoothing.empty) {c : GaussianInt}
    (h : x ≫ y = c • 𝟙 _) : c = 0 := by
  let : Algebra GaussianInt ℂ := GaussianInt.toComplex.toAlgebra
  have hω : algebraMap GaussianInt ℂ (gaussianI : GaussianInt) = (imaginaryUnit : ℂ) := by
    show GaussianInt.toComplex _ = Complex.I
    simp [gaussianI, GaussianInt.toComplex_def]
  have : (classFunctor GaussianInt gaussianI).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor (relationRel gaussianI)).Full
  obtain ⟨p, rfl⟩ := (classFunctor GaussianInt gaussianI).map_surjective
    (X := Free.of GaussianInt DisorientedSmoothing.empty) (Y := Free.of GaussianInt S) x
  obtain ⟨q, rfl⟩ := (classFunctor GaussianInt gaussianI).map_surjective
    (X := Free.of GaussianInt S) (Y := Free.of GaussianInt DisorientedSmoothing.empty) y
  let e : Free.of GaussianInt DisorientedSmoothing.empty ⟶
      Free.of GaussianInt DisorientedSmoothing.empty :=
    Finsupp.single (DisorientedCobordism.mk (product DisorientedSmoothing.empty)) c
  have he : (classFunctor GaussianInt gaussianI).map e = c • 𝟙 _ :=
    (map_single _ c).trans (congrArg (c • ·) ofSurface_product)
  have h0 : combinationTwist rootHalf imaginaryUnit (p ≫ q - e) = 0 :=
    combinationTwist_eq_zero imaginaryUnit_mul_self two_mul_rootHalf_sq hω
      ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel gaussianI) _ _).1
        (((classFunctor GaussianInt gaussianI).map_comp p q).trans (h.trans he.symm)))
  have hpq : combinationTwist rootHalf imaginaryUnit (p ≫ q) = (0 : ℂ) :=
    combinationTwist_comp_eq_zero _ _ hS p q
  rw [map_sub, hpq, zero_sub, neg_eq_zero] at h0
  refine GaussianInt.toComplex_eq_zero.1 ?_
  have h1 : c • (product DisorientedSmoothing.empty).gradedTwist rootHalf imaginaryUnit = 0 :=
    (Finsupp.linearCombination_single GaussianInt (v := cobordismTwist rootHalf imaginaryUnit) c
      _).symm.trans h0
  rw [gradedTwist_product, Algebra.smul_def, mul_one] at h1
  exact h1

end DisCob

end ClarkMorrisonWalker

end
