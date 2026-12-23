import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.Aarhus.GaussianPerturbation
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.OpenGaussian
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordParts
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.StrandChord.GroupLikeSeries

/-!
# The symmetrised series of a group-like series of chord diagrams is Gaussian

Removing a chord from a chord diagram is the coproduct followed by the coefficient of this chord.
A series whose coproduct is its square is therefore multiplied by its coefficient of the chord,
so `χ⁻¹` of it is Gaussian with the coefficients in degree one.

## Main results

* `FiniteTypeFoundations.isGaussianAlong_openSeries`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

variable {R : Type*} [CommRing R] {X : Type} [Fintype X] [DecidableEq X] (closed : X → Bool)

omit [Fintype X] [DecidableEq X] in
/-- No site of a skeleton is a circled asterisk. -/
theorem skeletonKinds_ne (x : X) : skeletonKinds closed x ≠ SiteKind.circledAsterisk := by
  cases h : closed x <;> simp [skeletonKinds, h]

/-- Removing a chord is the coproduct followed by the coefficient of the chord. -/
theorem removeChord_chordsToJacobi (a b : X) (x : ChordAlgebra R X) :
    TangleSpace.removeChord (skeletonKinds_ne closed) a b (chordsToJacobi R closed x) =
      TensorProduct.lift
        (((LinearMap.lsmul R (TangleSpace R (skeletonKinds closed))).comp
          (TangleSpace.chordCount R (skeletonKinds closed) a b)).compl₁₂
            (chordsToJacobi R closed) (chordsToJacobi R closed))
        (ChordAlgebra.comul R X x) := by
  refine LinearMap.congr_fun (f := (TangleSpace.removeChord (skeletonKinds_ne closed) a b).comp
    (chordsToJacobi R closed)) (g := (TensorProduct.lift _).comp (ChordAlgebra.comul R X))
    (LinearMap.ext_on_range (ChordAlgebra.span_range_of R) fun D => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chordsToJacobi_of, TangleSpace.removeChord_of,
    splitSum_chordTangle, ChordAlgebra.comul_of, map_sum]
  exact Finset.sum_congr rfl fun C _ => by
    rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, chordsToJacobi_of, chordsToJacobi_of]

/-- Only terms of degree one have a chord. -/
theorem chordCount_eq_zero {κ : X → SiteKind} (a b : X) {d : ℕ} (hd : d ≠ 1)
    {x : TangleSpace R κ} (hx : x ∈ TangleSpace.degreePart R κ d) :
    TangleSpace.chordCount R κ a b x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [TangleSpace.chordCount_of, if_neg]
    rintro ⟨hV, hn⟩
    have hL := TangleSpace.sum_numLegs_eq_card D
    rw [hn, TangleSpace.sum_chordFeet] at hL
    refine hd (hD.symm.trans ?_)
    change (Fintype.card D.V + Fintype.card D.L) / 2 = 1
    omega
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- Removing a chord from a series whose coproduct is its square. -/
theorem removeChord_component_of_isComulSquare {Z : CompletedChordAlgebra R X}
    (hZ : CompletedChordAlgebra.IsComulSquare R Z) (a b : X) (d : ℕ) :
    TangleSpace.removeChord (skeletonKinds_ne closed) a b
        ((completedChordsToJacobi R closed Z).1 (d + 1)) =
      TangleSpace.chordCount R (skeletonKinds closed) a b ((completedChordsToJacobi R closed Z).1 1) •
        (completedChordsToJacobi R closed Z).1 d := by
  rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    removeChord_chordsToJacobi, hZ (d + 1), map_sum]
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearMap.lsmul_apply]
  rw [Finset.sum_eq_single (1, d)]
  · rintro ⟨i, j⟩ hij hne
    rw [chordCount_eq_zero a b (fun h => hne ?_)
      (chordsToJacobi_mem_degreePart R closed _ (GradedCompletion.component_mem i Z)), zero_smul]
    have := Finset.mem_antidiagonal.mp hij
    simp only [Prod.mk.injEq]
    omega
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_comm 1 d)) h

/-- Removing a strut commutes with the inverse of symmetrisation on intervals. -/
theorem removeChord_intervalEquiv_symm (a b : X)
    (y : TangleSpace ℚ (skeletonKinds fun _ : X => false)) :
    TangleSpace.removeChord (κ := fun _ : X => SiteKind.asterisk) (fun _ h => nomatch h) a b
        (intervalEquiv.symm y) =
      intervalEquiv.symm (TangleSpace.removeChord (skeletonKinds_ne fun _ : X => false) a b y) := by
  refine intervalEquiv.injective ?_
  rw [LinearEquiv.apply_symm_apply]
  conv_rhs => rw [← intervalEquiv.apply_symm_apply y]
  have hl : (intervalEquiv (X := X)).toLinearMap =
      TangleSpace.symmetrizationAlong ℚ (Finset.univ : Finset X).toList
        (fun _ : X => SiteKind.asterisk) (skeletonKinds fun _ : X => false)
        (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht) :=
    symmetrization_eq_symmetrizationAlong _ _ _
  simp only [← LinearEquiv.coe_toLinearMap, hl]
  exact (TangleSpace.removeChord_symmetrizationAlong _ _ _ _ _ (skeletonKinds_ne _) a b _).symm

variable {p : ℕ}

/-- **`χ⁻¹` of a group-like series is Gaussian along all the components**, with the coefficients
of the chords in degree one. -/
theorem isGaussianAlong_openSeries {C : Type} {Z : CompletedChordAlgebra ℚ (Fin p)}
    (hZ : CompletedChordAlgebra.IsComulSquare ℚ Z) {Λ : Matrix (Fin p) (Fin p) ℚ}
    (hΛ : Λ.IsSymm)
    (h1 : ∀ a b, TangleSpace.chordCount ℚ (skeletonKinds fun _ : Fin p => false) a b
      ((completedChordsToJacobi ℚ (fun _ : Fin p => false) Z).1 1) = Aarhus.strutScalar Λ a b) :
    IsGaussianAlong Λ (JacobiSeries.recolour ℚ (Sum.inr : Fin p → C ⊕ Fin p)
      (openSeries (completedChordsToJacobi ℚ (fun _ : Fin p => false) Z))) := by
  let G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p)) :=
    GradedCompletion.mk _ fun d =>
      ⟨intervalEquiv.symm ((completedChordsToJacobi ℚ (fun _ : Fin p => false) Z).1 d),
        intervalEquiv_symm_mem_degreePart ((completedChordsToJacobi ℚ _ Z).2 d)⟩
  have hG : ∀ d, GradedCompletion.component _ d G =
      intervalEquiv.symm ((completedChordsToJacobi ℚ (fun _ : Fin p => false) Z).1 d) :=
    fun d => GradedCompletion.component_mk _ _
  rw [openSeries, ofOpenSeries_eq_hom p G _ fun d => (hG d).symm]
  refine isGaussianAlong_of_isGaussian (Aarhus.isGaussian_of_removeChord hΛ fun a b d => ?_)
  rw [hG, hG, ← h1]
  refine (removeChord_intervalEquiv_symm a b _).trans ?_
  rw [removeChord_component_of_isComulSquare _ hZ a b d]
  exact map_smul (intervalEquiv (X := Fin p)).symm _ _

end FiniteTypeFoundations

end
