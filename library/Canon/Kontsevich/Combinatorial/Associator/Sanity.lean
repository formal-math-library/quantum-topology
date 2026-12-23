/-
Tests for even associators.
-/
import Canon.Associator.Drinfeld.Sanity
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.StrandChord.AssociatorSkew
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.Comul
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Lemmas.StrandChord.EvenAssociatorComplex
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.TwistAssociator
import Canon.StrandChord.Associator.Sanity
import Canon.StrandChord.KZAssociator.Sanity

/-!
# Tests for even associators

The series `1` and `1 + A B` are even and `1 + A` is not, save where `2 = 0`; the two variables go
to the two chords; the Knizhnik–Zamolodchikov series with variables divided by `2 π i` gives `Φ_KZ`;
a Drinfel'd series gives an associator, and an even one an even associator; a group-like series
gives a group-like element and an even series an element without odd part; an associator satisfies
the second hexagon relation, so an even associator satisfies both, and conversely a group-like
element without odd part with the deletions, the pentagon and both hexagons is one; `1` is not one,
nor is `Φ_KZ`, whose term of degree three is not `0`; over `ℂ` an even associator exists, and its
term of degree two is primitive. The zero element is not group-like, and `exp(u / 2)` is.
-/

namespace Kontsevich.CombinatorialAssociatorSanity

open StrandChord StrandChord.CompletedChordAlgebra
open Associator KV in
/-- The series with both letters multiplied by `c`. -/
noncomputable abbrev scaled (c : ℂ) (φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)) :=
  rescale c (Fin 2) φ

open TensorProduct

noncomputable section

variable {R : Type*} [CommRing R]

/-- The variable `x` as a series. -/
def letter (R : Type*) [CommRing R] (x : Fin 2) :
    GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)) :=
  GradedCompletion.ofHomogeneous _ 1 ⟨FreeAlgebra.ι R x, by
    rw [FreeAlgebra.gradedPart, pow_one]; exact Submodule.subset_span ⟨x, rfl⟩⟩

/-- The constant series `1` is even. -/
theorem isEven_one : Associator.IsEven (1 : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) := by
  intro d
  rw [GradedCompletion.component_one]
  by_cases h : d = 0 <;> simp [h]

/-- The series `1 + A B`, with a part of degree two, is even. -/
theorem isEven_one_add_mul : Associator.IsEven (1 + letter R 0 * letter R 1) := by
  intro d
  rw [map_add, GradedCompletion.component_one, GradedCompletion.component_mul]
  by_cases h : d = 2
  · subst h
    simp
  · by_cases h0 : d = 0
    · subst h0
      simp
    · rw [if_neg h0, zero_add, Finset.sum_eq_zero, smul_zero]
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      unfold letter
      rw [GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
      split_ifs with h1 h2 <;> first | omega | simp

/-- The series `1 + A` is not even. -/
theorem not_isEven_one_add_letter : ¬ Associator.IsEven (1 + letter ℚ 0) := by
  intro h
  have h1 := h 1
  rw [map_add, GradedCompletion.component_one, if_neg one_ne_zero, zero_add] at h1
  unfold letter at h1
  rw [GradedCompletion.component_ofHomogeneous_self, pow_one, neg_one_smul] at h1
  have h2 := congrArg (FreeAlgebra.lift ℚ (fun _ : Fin 2 => (1 : ℚ))) h1
  norm_num at h2

/-- Where `2 = 0` the signs of the variables do not matter, and `1 + A` is even. -/
theorem isEven_one_add_letter_two : Associator.IsEven (1 + letter (ZMod 2) 0) := fun d => by
  rw [show (-1 : ZMod 2) = 1 from rfl, one_pow, one_smul]

/-- An even series has no part of degree three. -/
theorem component_three_of_isEven (φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2)))
    (h : Associator.IsEven φ) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) 3 φ = 0 := by
  have h1 := h 3
  rw [show ((-1 : ℚ) ^ 3) = -1 by norm_num, neg_one_smul, neg_eq_iff_add_eq_zero,
    ← two_smul ℚ] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- The term of degree `d` of `φ(t₁₂, t₂₃)` is the term of `φ` at the two chords. -/
theorem component_associatorOfSeries (φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
    (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d (associatorOfSeries R φ) =
      FreeAlgebra.lift R ![ChordAlgebra.of R (Fin 3) (Diagram.chord 0 1),
          ChordAlgebra.of R (Fin 3) (Diagram.chord 1 2)]
        (GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) d φ) := by
  unfold associatorOfSeries evalChords
  rw [GradedCompletion.component_map]
  congr 2
  funext i
  fin_cases i <;> simp

/-- The first variable goes to the chord of the first two strands, the second to the chord of
the last two. -/
theorem associatorOfSeries_letter :
    associatorOfSeries R (letter R 0) = ofDiagram R (Diagram.chord (0 : Fin 3) 1) ∧
      associatorOfSeries R (letter R 1) = ofDiagram R (Diagram.chord (1 : Fin 3) 2) := by
  constructor <;>
  · apply GradedCompletion.ext
    intro d
    unfold letter
    rw [component_associatorOfSeries, GradedCompletion.component_ofHomogeneous,
      component_ofDiagram, Diagram.degree_chord]
    split_ifs with h
    · simp [FreeAlgebra.lift_ι_apply]
    · simp

/-- With both variables divided by `2 π i`, the series of Knizhnik and Zamolodchikov gives the
associator `Φ_KZ`. -/
theorem associatorOfSeries_kz :
    associatorOfSeries ℂ (scaled (2 * (Real.pi : ℂ) * Complex.I)⁻¹ KZ.phi) =
      kzAssociator := by
  unfold associatorOfSeries kzAssociator evalChords
  apply GradedCompletion.ext
  intro d
  rw [GradedCompletion.component_map, GradedCompletion.component_map]
  unfold scaled
  open Associator KV in unfold rescale
  rw [GradedCompletion.component_map, ← AlgHom.comp_apply]
  congr 1
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i <;> simp [Associator.scaleVars]

/-- An even series gives an element without odd part. -/
theorem even_associatorOfSeries {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (h : Associator.IsEven φ) (d : ℕ) :
    (-1 : R) ^ d •
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d (associatorOfSeries R φ) =
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d (associatorOfSeries R φ) := by
  rw [component_associatorOfSeries, ← map_smul, h d]

/-- A group-like series gives a group-like element. -/
theorem isGroupLike_associatorOfSeries {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (h : Associator.IsGroupLike φ) : StrandChord.IsGroupLike (associatorOfSeries R φ) := by
  refine ⟨by rw [component_associatorOfSeries, h.component_zero, map_one], fun d => ?_⟩
  let Δ : ChordAlgebra R (Fin 3) →ₐ[R] ChordAlgebra R (Fin 3) ⊗[R] ChordAlgebra R (Fin 3) :=
    AlgHom.ofLinearMap (ChordAlgebra.comul R (Fin 3)) (ChordAlgebra.comul_one R (Fin 3))
      (ChordAlgebra.comul_mul R)
  let f := FreeAlgebra.lift R ![ChordAlgebra.of R (Fin 3) (Diagram.chord 0 1),
    ChordAlgebra.of R (Fin 3) (Diagram.chord 1 2)]
  have hf : Δ.comp f = (Algebra.TensorProduct.map f f).comp (Associator.freeComul R (Fin 2)) := by
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i <;>
      simp [Δ, f, Associator.freeComul, ChordAlgebra.comul_of_chord]
  simp only [component_associatorOfSeries]
  show Δ (f _) = _
  rw [← AlgHom.comp_apply, hf, AlgHom.comp_apply, h.comul_component d, map_sum]
  rfl

/-- The unit is group-like. -/
theorem isGroupLike_one : StrandChord.IsGroupLike (1 : CompletedChordAlgebra R (Fin 2)) := by
  refine ⟨GradedCompletion.component_zero_one, fun d => ?_⟩
  by_cases h : d = 0
  · subst h
    simp [ChordAlgebra.comul_one, Algebra.TensorProduct.one_def]
  · rw [GradedCompletion.component_one, if_neg h, map_zero]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [GradedCompletion.component_one, GradedCompletion.component_one]
    split_ifs <;> first | omega | simp

/-- One chord added to the unit is not group-like: the square of the chord is missing. -/
theorem not_isGroupLike_one_add_chord :
    ¬ StrandChord.IsGroupLike
      (1 + ofDiagram ℚ (Diagram.chord (0 : Fin 2) 1) : CompletedChordAlgebra ℚ (Fin 2)) := by
  intro h
  have h2 := congrArg (ChordAlgebra.augmentationSq ℚ (Fin 2)) (h.comul_component 2)
  rw [show Finset.HasAntidiagonal.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h2
  simp only [map_add, GradedCompletion.component_one, component_ofDiagram, Diagram.degree_chord,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, if_false, if_true, map_zero,
    zero_ne_one, add_zero, zero_add, zero_tmul, tmul_zero, ChordAlgebra.augmentationSq_tmul_of] at h2

variable [Algebra ℚ R]

/-- Every associator satisfies the hexagon relation that doubles the first strand. -/
theorem hexagon'_of_isAssociator {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    double R 0 (rMatrix R (0 : Fin 2) 1).val =
      permute R (finRotate 3).symm Φ * (rMatrix R (0 : Fin 3) 2).val *
        Ring.inverse (permute R (Equiv.swap 1 2) Φ) * (rMatrix R (1 : Fin 3) 2).val * Φ :=
  h.hexagon_double_zero R

/-- An even associator is exactly a group-like associator without odd part. -/
theorem isEvenAssociator_iff {Φ : CompletedChordAlgebra R (Fin 3)} :
    IsEvenAssociator R Φ ↔ IsAssociator R Φ ∧ StrandChord.IsGroupLike Φ ∧
      ∀ d : ℕ, (-1 : R) ^ d • GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ =
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ :=
  ⟨fun h => ⟨h.toIsAssociator, h.groupLike, h.even⟩, fun h => ⟨h.1, h.2.1, hexagon'_of_isAssociator h.1, h.2.2⟩⟩

/-- An even associator satisfies both hexagon relations, the inverse in the second being a
genuine inverse. -/
theorem hexagons_of_isEvenAssociator {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsEvenAssociator R Φ) :
    IsUnit (permute R (Equiv.swap 1 2) Φ) ∧
    (double R 0 (rMatrix R (0 : Fin 2) 1).val =
      permute R (finRotate 3).symm Φ * (rMatrix R (0 : Fin 3) 2).val *
        Ring.inverse (permute R (Equiv.swap 1 2) Φ) * (rMatrix R (1 : Fin 3) 2).val * Φ) ∧
    permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
      (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ * (rMatrix R (0 : Fin 3) 1).val :=
  ⟨⟨⟨_, permute R (Equiv.swap 1 2) (permute R (Equiv.swap 0 2) Φ),
      by rw [← map_mul, h.mul_permute, map_one], by rw [← map_mul, h.permute_mul, map_one]⟩, rfl⟩,
    hexagon'_of_isAssociator h.toIsAssociator, h.hexagon⟩

/-- The inverse of an even associator is `Φ^{321}`, on both sides. -/
theorem skew_of_isEvenAssociator {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsEvenAssociator R Φ) :
    Φ * permute R (Equiv.swap 0 2) Φ = 1 ∧ permute R (Equiv.swap 0 2) Φ * Φ = 1 :=
  ⟨h.mul_permute, h.permute_mul⟩

/-- Group-likeness, strong invertibility, the pentagon, both hexagons and evenness suffice: they
give skew symmetry. -/
theorem isEvenAssociator_of_hexagons {Φ : CompletedChordAlgebra R (Fin 3)}
    (hg : StrandChord.IsGroupLike Φ) (d0 : delete R 0 Φ = 1) (d1 : delete R 1 Φ = 1)
    (d2 : delete R 2 Φ = 1)
    (hp : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ)
    (h1 : double R 0 (rMatrix R (0 : Fin 2) 1).val =
      permute R (finRotate 3).symm Φ * (rMatrix R (0 : Fin 3) 2).val *
        Ring.inverse (permute R (Equiv.swap 1 2) Φ) * (rMatrix R (1 : Fin 3) 2).val * Φ)
    (h2 : permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
      (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ * (rMatrix R (0 : Fin 3) 1).val)
    (he : ∀ d : ℕ,
      (-1 : R) ^ d • GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ =
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ) :
    IsEvenAssociator R Φ :=
  ⟨isAssociator_of_delete_of_hexagons R hg.component_zero d0 d1 d2 hp h1 h2, hg, h1, he⟩

/-- Every Drinfel'd series gives a group-like element. -/
theorem isGroupLike_associatorOfSeries_of_isDrinfeldSeries
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h : Associator.IsDrinfeldSeries φ) : StrandChord.IsGroupLike (associatorOfSeries ℂ φ) :=
  isGroupLike_associatorOfSeries h.groupLike

/-- The unit is not an even associator. -/
theorem not_isEvenAssociator_one : ¬ IsEvenAssociator ℚ (1 : CompletedChordAlgebra ℚ (Fin 3)) :=
  fun h => StrandChord.not_isAssociator_one (isEvenAssociator_iff.1 h).1

/-- The zero element is not group-like. -/
theorem not_isGroupLike_zero :
    ¬ StrandChord.IsGroupLike (0 : CompletedChordAlgebra ℚ (Fin 2)) := by
  intro h
  have h0 := h.component_zero
  rw [map_zero] at h0
  exact ChordAlgebra.of_ne_zero ℚ (Fin 2) 1 (by rw [map_one]; exact h0.symm)

/-- The element `exp(u / 2)` of one chord is group-like. -/
theorem isGroupLike_rMatrix (i j : Fin 2) : StrandChord.IsGroupLike (rMatrix R i j).val :=
  ⟨component_zero_rMatrix R i j, isComulSquare_rMatrix i j⟩

/-- There is an even associator over `ℂ`. -/
theorem exists_isEvenAssociator :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsEvenAssociator ℂ Φ := by
  obtain ⟨Φ, h, hsq, heven⟩ := exists_isAssociator_even_complex
  exact ⟨Φ, isEvenAssociator_iff.2 ⟨h, ⟨h.component_zero ℂ, hsq⟩, heven⟩⟩

/-- All parts of odd degree of an even associator vanish. -/
theorem component_eq_zero_of_odd {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsEvenAssociator R Φ) {d : ℕ} (hd : Odd d) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ = 0 := by
  have h1 := h.even d
  rw [hd.neg_one_pow, neg_one_smul] at h1
  set x := GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ
  have h3 : (2 : R) • x = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, h1]
  have h2 : algebraMap ℚ R (2⁻¹) * 2 = 1 := by
    rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat _ 2).symm, ← map_mul]
    norm_num
  rw [← one_smul R x, ← h2, mul_smul, h3, smul_zero]

/-- An associator is an even associator exactly when it is group-like and all its parts of odd
degree vanish. -/
theorem isEvenAssociator_iff_odd {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    IsEvenAssociator R Φ ↔ StrandChord.IsGroupLike Φ ∧
      ∀ d : ℕ, Odd d → GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ = 0 :=
  ⟨fun he => ⟨he.groupLike, fun _ hd => component_eq_zero_of_odd he hd⟩, fun hh =>
    isEvenAssociator_iff.2 ⟨h, hh.1, fun d => (Nat.even_or_odd d).elim
      (fun hd => by rw [hd.neg_one_pow, one_smul]) fun hd => by rw [hh.2 d hd, smul_zero]⟩⟩

/-- A series that is group-like and even gives an element that is group-like and even, so it
gives an even associator as soon as it gives an associator. -/
theorem isEvenAssociator_associatorOfSeries
    {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))} (hg : Associator.IsGroupLike φ)
    (he : Associator.IsEven φ) (h : IsAssociator R (associatorOfSeries R φ)) :
    IsEvenAssociator R (associatorOfSeries R φ) :=
  isEvenAssociator_iff.2 ⟨h, isGroupLike_associatorOfSeries hg, even_associatorOfSeries he⟩

/-- Every Drinfel'd series gives an associator. -/
theorem isAssociator_associatorOfSeries {K : Type*} [Field K] [CharZero K]
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))} (h : Associator.IsDrinfeldSeries φ) :
    IsAssociator K (associatorOfSeries K φ) :=
  isAssociator_evalChords h

/-- Every even Drinfel'd series gives an even associator. -/
theorem isEvenAssociator_associatorOfSeries_of_isDrinfeldSeries {K : Type*} [Field K] [CharZero K]
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))} (h : Associator.IsDrinfeldSeries φ)
    (he : Associator.IsEven φ) : IsEvenAssociator K (associatorOfSeries K φ) :=
  isEvenAssociator_associatorOfSeries h.groupLike he (isAssociator_associatorOfSeries h)

/-- The term of degree two of an even associator is primitive. -/
theorem comul_component_two_of_isEvenAssociator (Φ : CompletedChordAlgebra ℂ (Fin 3))
    (h : IsEvenAssociator ℂ Φ) :
    ChordAlgebra.comul ℂ (Fin 3)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ) =
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ ⊗ₜ[ℂ] 1 +
        1 ⊗ₜ[ℂ] GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ := by
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0 := by
    have := h.even 1
    rw [pow_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [h.groupLike.comul_component 2,
    show Finset.antidiagonal 2 = {((2 : ℕ), (0 : ℕ)), (1, 1), (0, 2)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [h1, h.groupLike.component_zero, zero_tmul, zero_add]

/-- The associator `Φ_KZ` is group-like and is no even associator: its term of degree three is
not `0`. -/
theorem not_isEvenAssociator_kzAssociator : ¬ IsEvenAssociator ℂ kzAssociator := by
  intro h
  apply component_three_kzAssociator_ne_zero
  have h3 := h.even 3
  rw [show ((-1 : ℂ) ^ 3) = -1 by norm_num, neg_one_smul, neg_eq_iff_add_eq_zero,
    ← two_smul ℂ] at h3
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- Evenness is a condition beyond the axioms of an associator and group-likeness: `Φ_KZ`
satisfies those and is no even associator, while some element satisfies all of them. -/
theorem isEvenAssociator_ne_isGroupLike_isAssociator :
    (IsAssociator ℂ kzAssociator ∧ ¬ IsEvenAssociator ℂ kzAssociator) ∧
      ∃ Φ : CompletedChordAlgebra ℂ (Fin 3),
        IsAssociator ℂ Φ ∧ IsEvenAssociator ℂ Φ ∧
          ∀ d : ℕ, Odd d →
            GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d Φ = 0 :=
  ⟨⟨kzAssociator_isAssociator, not_isEvenAssociator_kzAssociator⟩,
    exists_isEvenAssociator.imp fun _ h =>
      ⟨h.toIsAssociator, h, fun _ hd => component_eq_zero_of_odd h hd⟩⟩

end

end Kontsevich.CombinatorialAssociatorSanity
