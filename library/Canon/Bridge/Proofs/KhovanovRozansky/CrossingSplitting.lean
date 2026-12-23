import Canon.Bridge.Proofs.KhovanovRozansky.CrossingCoordinates
import Canon.Bridge.Proofs.KhovanovRozansky.Cube

/-!
# The complex of a crossing in Koszul coordinates

The complex of a crossing, with the parameter one at a crossing that starts with the oriented
smoothing and zero at the other, is split into its two terms, Koszul factorizations of two rows,
and the matrix of its differential in these coordinates is that of `χ₀` or `χ₁` given by
recursions.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (localEntry chiZero chiOne)

variable {ι : Type} {n : ℕ}

/-- The matrices of the differential of the complex of a crossing: `χ₀` for the crossing that
starts with the oriented smoothing, `χ₁` for the other. -/
def crossingEntry (n : ℕ) (positive : Bool) (i : Fin 4 → ι) (L T : Finset (Fin 2)) :
    MvPolynomial ι ℚ :=
  localEntry
    (if positive then chiZero n (MvPolynomial.X (i 0)) (MvPolynomial.X (i 1))
        (MvPolynomial.X (i 2)) (MvPolynomial.X (i 3))
      else chiOne n (MvPolynomial.X (i 0)) (MvPolynomial.X (i 1)) (MvPolynomial.X (i 2))
        (MvPolynomial.X (i 3))) L T

/-- The shift of a resolution in the complex of a crossing, with that of the wide edge itself. -/
def crossingShift (n : ℕ) (positive wide : Bool) : ℤ :=
  if wide then (if positive then -(n : ℤ) else n) - 1
  else if positive then 1 - (n : ℤ) else n - 1

/-- A complex of two terms with coordinates on its terms is split with these coordinates, the
matrix of the differential being that of the map. -/
theorem exists_splitting_double {p : MvPolynomial ι ℚ} {X₀ X₁ : GradedFactorization ι n p}
    (φ : X₀ ⟶ X₁) {i₀ i₁ : ℤ} (h : (ComplexShape.up ℤ).Rel i₀ i₁) {N : ℕ}
    {A B : Bool → Fin N → MvPolynomial ι ℚ} {K : Bool → Fin N → ℤ} {Sh : Bool → ℤ}
    (C₀ : KoszulCoord X₀ (A false) (B false) (K false) (Sh false))
    (C₁ : KoszulCoord X₁ (A true) (B true) (K true) (Sh true))
    (E : Finset (Fin N) → Finset (Fin N) → MvPolynomial ι ℚ)
    (hE : ∀ x L, C₁.toLin (φ.1 x) L = ∑ T, E L T * C₀.toLin x T) :
    ∃ (S : Splitting (HomologicalComplex.double φ h) Bool)
      (R : ∀ b, KoszulCoord (S.obj b) (A b) (B b) (K b) (Sh b)),
      (∀ b, S.deg b = if b then i₁ else i₀) ∧
      (∀ b b', ¬(b = false ∧ b' = true) → S.mat b b' = 0) ∧
      ∀ x L, (R true).toLin ((S.mat false true).1 x) L = ∑ T, E L T * (R false).toLin x T := by
  refine ⟨Splitting.double φ h, fun b => match b with | false => C₀ | true => C₁, fun _ => rfl,
    fun b b' hb => Splitting.double_mat_of_ne _ _ hb, fun x L => ?_⟩
  refine Eq.trans ?_ (hE x L)
  exact congrArg (fun ψ : X₀ ⟶ X₁ => C₁.toLin (ψ.1 x) L) (Splitting.double_mat_false_true φ h)

/-- The complex of a crossing is split into its two resolutions in Koszul coordinates. The
resolution of the term `b` has a wide edge when `positive == b`. -/
theorem exists_splitting_crossing (positive : Bool) (i : Fin 4 → ι) :
    ∃ (S : Splitting (_root_.KhovanovRozansky.crossingComplexWith n
        (if positive then 1 else 0) positive (i 0) (i 1) (i 2) (i 3)) Bool)
      (R : ∀ b, KoszulCoord (S.obj b) (crossingFst n (positive == b) i)
        (crossingSnd (positive == b) i) (crossingDeg n (positive == b))
        (crossingShift n positive (positive == b))),
      (∀ b, S.deg b = if positive == b then (if positive then 1 else -1) else 0) ∧
      (∀ b b', ¬(b = false ∧ b' = true) → S.mat b b' = 0) ∧
      ∀ x L, (R true).toLin ((S.mat false true).1 x) L =
        ∑ T, crossingEntry n positive i L T * (R false).toLin x T := by
  cases positive
  · obtain ⟨S, R, hdeg, h0, hE⟩ := exists_splitting_double
      (_root_.KhovanovRozansky.chiOneB n 0 (i 0) (i 1) (i 2) (i 3))
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
      (A := fun b => crossingFst n (!b) i) (B := fun b => crossingSnd (!b) i)
      (K := fun b => crossingDeg n (!b)) (Sh := fun b => crossingShift n false (!b))
      (((resolutionOneCoord i).gradingShift n).congr rfl rfl rfl
        (by simp [crossingShift]; ring))
      (((resolutionZeroCoord i).gradingShift (n - 1)).congr rfl rfl rfl (by simp [crossingShift]))
      (crossingEntry n false i) (fun x L => by
        rw [KoszulCoord.toLin_congr, resolution_toLin_chiOne i n (n - 1) x L]
        simp [crossingEntry])
    exact ⟨S, fun b => (R b).congr (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl)
      (by cases b <;> rfl), fun b => (hdeg b).trans (by cases b <;> rfl), h0,
      fun x L => ((congrFun (KoszulCoord.toLin_congr _ _ _ _ _ _) L).trans (hE x L)).trans
        (Finset.sum_congr rfl fun T _ => congrArg (_ * ·)
          (congrFun (KoszulCoord.toLin_congr _ _ _ _ _ _) T).symm)⟩
  · obtain ⟨S, R, hdeg, h0, hE⟩ := exists_splitting_double
      (_root_.KhovanovRozansky.chiZeroB n 1 (i 0) (i 1) (i 2) (i 3))
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)
      (A := fun b => crossingFst n b i) (B := fun b => crossingSnd b i)
      (K := fun b => crossingDeg n b) (Sh := fun b => crossingShift n true b)
      (((resolutionZeroCoord i).gradingShift (1 - n)).congr rfl rfl rfl (by simp [crossingShift]))
      (((resolutionOneCoord i).gradingShift (-n)).congr rfl rfl rfl
        (by simp [crossingShift]; ring))
      (crossingEntry n true i) (fun x L => by
        rw [KoszulCoord.toLin_congr, resolution_toLin_chiZero i (1 - n) (-n) x L]
        simp [crossingEntry])
    exact ⟨S, fun b => (R b).congr (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl)
      (by cases b <;> rfl), fun b => (hdeg b).trans (by cases b <;> rfl), h0,
      fun x L => ((congrFun (KoszulCoord.toLin_congr _ _ _ _ _ _) L).trans (hE x L)).trans
        (Finset.sum_congr rfl fun T _ => congrArg (_ * ·)
          (congrFun (KoszulCoord.toLin_congr _ _ _ _ _ _) T).symm)⟩

end Canon.Bridge.KhovanovRozansky
