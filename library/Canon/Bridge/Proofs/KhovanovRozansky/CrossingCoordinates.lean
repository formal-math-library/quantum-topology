import Canon.Bridge.Proofs.KhovanovRozansky.KoszulCoordinates
import Canon.Bridge.Proofs.KhovanovRozansky.Polynomials
import Canon.Lemmas.KhovanovRozansky.ChiParameter
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairMap

/-!
# The factorizations of a crossing and of a circle in Koszul coordinates

The two resolutions of a crossing are Koszul factorizations of two rows, in the bases `(∅, ab)`
and `(a, b)` of their even and odd parts, and the factorization of an arc is one of one row. The
maps `χ₀`, with parameter one, and `χ₁`, with parameter zero, have in these bases the matrices of
the recursive divided differences.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (koszulDifferential koszulDifferential_two koszulSign
  localIndex localEntry
  arcPolynomial wideEdgeFirst wideEdgeSecond chiZero chiOne)

variable {ι : Type} {n : ℕ}

/-- The set of rows of each of the four basis elements of a resolution of a crossing. -/
def crossingGen : Fin 2 ⊕ Fin 2 ≃ Finset (Fin 2) where
  toFun := Sum.elim ![∅, Finset.univ] ![{0}, {1}]
  invFun T := if (localIndex T).1 = 0 then .inl (localIndex T).2 else .inr (localIndex T).2
  left_inv := by decide
  right_inv := by decide

/-- The first column of a resolution of a crossing: `π₁₄, π₂₃`, or `u₁, u₂` at a wide edge. -/
def crossingFst (n : ℕ) (wide : Bool) (i : Fin 4 → ι) : Fin 2 → MvPolynomial ι ℚ :=
  let x : Fin 4 → MvPolynomial ι ℚ := fun k => MvPolynomial.X (i k)
  if wide then ![wideEdgeFirst n (x 0) (x 1) (x 2) (x 3), wideEdgeSecond n (x 0) (x 1) (x 2) (x 3)]
  else ![arcPolynomial n (x 0) (x 3), arcPolynomial n (x 1) (x 2)]

/-- The second column of a resolution of a crossing. -/
def crossingSnd (wide : Bool) (i : Fin 4 → ι) : Fin 2 → MvPolynomial ι ℚ :=
  let x : Fin 4 → MvPolynomial ι ℚ := fun k => MvPolynomial.X (i k)
  if wide then ![x 0 + x 1 - x 2 - x 3, x 0 * x 1 - x 2 * x 3] else ![x 0 - x 3, x 1 - x 2]

/-- The degrees of the rows of a resolution of a crossing. -/
def crossingDeg (n : ℕ) (wide : Bool) : Fin 2 → ℤ :=
  fun t => if wide = true ∧ t = 1 then 3 - (n : ℤ) else 1 - (n : ℤ)

/-- A sum over the sets of two rows is a sum over the four of them. -/
theorem sum_twoSets {A : Type*} [AddCommMonoid A] (f : Finset (Fin 2) → A) :
    ∑ T, f T = f ∅ + f Finset.univ + (f {0} + f {1}) := by
  rw [← crossingGen.sum_comp f, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-- Two functions on the sets of two rows agree if they agree at the four sets. -/
theorem funext_twoSets {A : Type*} {f g : Finset (Fin 2) → A} (h₀ : f ∅ = g ∅)
    (h₁ : f Finset.univ = g Finset.univ) (h₂ : f {0} = g {0}) (h₃ : f {1} = g {1}) : f = g := by
  funext T
  obtain ⟨z, rfl⟩ := crossingGen.surjective T
  rcases z with z | z <;> fin_cases z
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- The two matrices of a Koszul factorization of two rows give its differential in the sets of
rows. -/
theorem toLin_koszulTwo {A : Type*} [CommRing A] (a b : Fin 2 → A) (y : Fin 2 ⊕ Fin 2 → A) :
    (fun T => Matrix.toLin' (Matrix.fromBlocks 0 !![b 0, b 1; a 1, -a 0]
        !![a 0, b 1; a 1, -b 0] 0) y (crossingGen.symm T)) =
      koszulDifferential a b fun T => y (crossingGen.symm T) := by
  obtain ⟨q₀, q₁, q₂, q₃⟩ := koszulDifferential_two a b fun T => y (crossingGen.symm T)
  apply funext_twoSets
  · rw [q₀]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, crossingGen,
      localIndex]
  · rw [q₁]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, crossingGen,
      localIndex]
    ring
  · rw [q₂]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, crossingGen,
      localIndex]
  · rw [q₃]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, crossingGen,
      localIndex]
    ring

/-- Coordinates on a factorization given by the two matrices of a Koszul factorization of two
rows. -/
def coordOfMatrix {p : MvPolynomial ι ℚ} (a b : Fin 2 → MvPolynomial ι ℚ) (c : Fin 2 → ℤ)
    (deg₀ deg₁ : Fin 2 → ℤ) (D₀ D₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
    (e₀ : D₀ = !![a 0, b 1; a 1, -b 0]) (e₁ : D₁ = !![b 0, b 1; a 1, -a 0])
    (hd : ∀ g, Sum.elim deg₀ deg₁ g = ∑ r ∈ crossingGen g, c r)
    {h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i)}
    {h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i)}
    {h₁₀ : D₁ * D₀ = p • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))}
    {h₀₁ : D₀ * D₁ = p • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))} :
    KoszulCoord (GradedFactorization.ofMatrix deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁) a b c 0 where
  gen := crossingGen
  twist _ := 0
  parity_eq := fun (g : Fin 2 ⊕ Fin 2) => by
    have key : ∀ g : Fin 2 ⊕ Fin 2, Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g =
        ((crossingGen g).card : ZMod 2) := by decide
    exact key g
  deg_eq g := (hd g).trans (zero_add _).symm
  d_eq x := by
    subst e₀ e₁
    have hx : ∀ z, signedCoordinates
        (GradedFactorization.ofMatrix deg₀ deg₁ _ _ h₀ h₁ h₁₀ h₀₁) crossingGen (fun _ => 0) z =
        fun T => (z : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) (crossingGen.symm T) := fun z =>
      funext fun T => (signedCoordinates_apply _ _ _ z T).trans
        ((one_mul _).trans (Pi.basisFun_repr _ _ z _))
    exact (hx _).trans ((toLin_koszulTwo a b x).trans (congrArg _ (hx x).symm))

/-- Coordinates on the oriented resolution of a crossing. -/
def resolutionZeroCoord (i : Fin 4 → ι) :
    KoszulCoord (_root_.KhovanovRozansky.resolutionZero n (i 0) (i 1) (i 2) (i 3))
      (crossingFst n false i) (crossingSnd false i) (crossingDeg n false) 0 :=
  coordOfMatrix _ _ _ _ _ _ _
    (by simp [_root_.KhovanovRozansky.resolutionZeroMatrices, crossingFst, crossingSnd,
      arcPolynomial, _root_.KhovanovRozansky.arcPoly])
    (by simp [_root_.KhovanovRozansky.resolutionZeroMatrices, crossingFst, crossingSnd,
      arcPolynomial, _root_.KhovanovRozansky.arcPoly])
    (by
      rintro (g | g) <;> fin_cases g <;> simp [crossingGen, crossingDeg]
      )

/-- Coordinates on the resolution of a crossing with a wide edge. -/
def resolutionOneCoord (i : Fin 4 → ι) :
    KoszulCoord (_root_.KhovanovRozansky.resolutionOne n (i 0) (i 1) (i 2) (i 3))
      (crossingFst n true i) (crossingSnd true i) (crossingDeg n true) (0 + -1) :=
  KoszulCoord.gradingShift (coordOfMatrix _ _ _ _ _ _ _
    (by
      simp [_root_.KhovanovRozansky.resolutionOneMatrices, crossingFst, crossingSnd,
        wideEdgeFirst_eq, wideEdgeSecond_eq]
      ring)
    (by
      simp [_root_.KhovanovRozansky.resolutionOneMatrices, crossingFst, crossingSnd,
        wideEdgeFirst_eq, wideEdgeSecond_eq])
    (by
      rintro (g | g) <;> fin_cases g <;> simp [crossingGen, crossingDeg, Fin.sum_univ_two]
      ring)) (-1)

/-- The two sets of a nonzero entry of a parity preserving map have sizes of the same parity. -/
theorem localEntry_ne_zero {R : Type*} [Zero R] (U : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (L T : Finset (Fin 2)) (h : localEntry U L T ≠ 0) :
    (T.card : ZMod 2) = L.card := by
  by_cases e : (localIndex L).1 = (localIndex T).1
  · have key : ∀ L T : Finset (Fin 2), (localIndex L).1 = (localIndex T).1 →
        (T.card : ZMod 2) = L.card := by decide
    exact key L T e
  · exact absurd (if_neg e) h

/-- A map given by two matrices in the bases `(∅, ab)` and `(a, b)`, in the coordinates. -/
theorem toLin_fromBlocks_apply (U : Fin 2 → Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
    (x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) (L : Finset (Fin 2)) :
    Matrix.toLin' (Matrix.fromBlocks (U 0) 0 0 (U 1)) x (crossingGen.symm L) =
      ∑ T, localEntry U L T * x (crossingGen.symm T) := by
  obtain ⟨z, rfl⟩ := crossingGen.surjective L
  rw [Equiv.symm_apply_apply, sum_twoSets]
  rcases z with z | z <;> fin_cases z <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, crossingGen,
      localEntry, localIndex]

/-- The coordinates of a resolution of a crossing are the values at the four basis elements. -/
theorem resolution_toLin_apply (i : Fin 4 → ι) (k : ℤ)
    (y : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) (L : Finset (Fin 2)) :
    ((resolutionZeroCoord (n := n) i).gradingShift k).toLin y L = y (crossingGen.symm L) ∧
      ((resolutionOneCoord (n := n) i).gradingShift k).toLin y L = y (crossingGen.symm L) :=
  ⟨(KoszulCoord.toLin_apply _ _ L).trans ((one_mul _).trans (Pi.basisFun_repr _ _ y _)),
    (KoszulCoord.toLin_apply _ _ L).trans ((one_mul _).trans (Pi.basisFun_repr _ _ y _))⟩

/-- The map `χ₁` with parameter zero in the coordinates. -/
theorem resolution_toLin_chiOne (i : Fin 4 → ι) (k l : ℤ)
    (x : (_root_.KhovanovRozansky.resolutionOne n (i 0) (i 1) (i 2) (i 3)).carrier)
    (L : Finset (Fin 2)) :
    ((resolutionZeroCoord (n := n) i).gradingShift l).toLin
        ((_root_.KhovanovRozansky.chiOneB n 0 (i 0) (i 1) (i 2) (i 3)).1 x) L =
      ∑ T, localEntry (chiOne n (MvPolynomial.X (i 0)) (MvPolynomial.X (i 1))
          (MvPolynomial.X (i 2)) (MvPolynomial.X (i 3))) L T *
        ((resolutionOneCoord (n := n) i).gradingShift k).toLin x T := by
  refine ((resolution_toLin_apply i l _ L).1.trans ?_).trans (Finset.sum_congr rfl fun T _ =>
    congrArg (_ * ·) (resolution_toLin_apply i k x T).2.symm)
  refine Eq.trans ?_ (toLin_fromBlocks_apply _ x L)
  refine congrFun (congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ) =>
    Matrix.toLin' M (x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)) ?_) _
  simp [_root_.KhovanovRozansky.chiOneMatrices, chiOne, crossCoeff_eq]

/-- The map `χ₀` with parameter one in the coordinates. -/
theorem resolution_toLin_chiZero (i : Fin 4 → ι) (k l : ℤ)
    (x : (_root_.KhovanovRozansky.resolutionZero n (i 0) (i 1) (i 2) (i 3)).carrier)
    (L : Finset (Fin 2)) :
    ((resolutionOneCoord (n := n) i).gradingShift l).toLin
        ((_root_.KhovanovRozansky.chiZeroB n 1 (i 0) (i 1) (i 2) (i 3)).1 x) L =
      ∑ T, localEntry (chiZero n (MvPolynomial.X (i 0)) (MvPolynomial.X (i 1))
          (MvPolynomial.X (i 2)) (MvPolynomial.X (i 3))) L T *
        ((resolutionZeroCoord (n := n) i).gradingShift k).toLin x T := by
  refine ((resolution_toLin_apply i l _ L).2.trans ?_).trans (Finset.sum_congr rfl fun T _ =>
    congrArg (_ * ·) (resolution_toLin_apply i k x T).1.symm)
  refine Eq.trans ?_ (toLin_fromBlocks_apply _ x L)
  refine congrFun (congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ) =>
    Matrix.toLin' M (x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)) ?_) _
  simp [_root_.KhovanovRozansky.chiZeroMatrices, chiZero, crossCoeff_eq]
  ring_nf

/-- The set of rows of each of the two basis elements of an arc. -/
def arcGen : Fin 2 ≃ Finset (Fin 1) where
  toFun := ![∅, {0}]
  invFun S := if (0 : Fin 1) ∈ S then 1 else 0
  left_inv := by decide
  right_inv := by decide

/-- Coordinates on the factorization of an arc: one row `(π, xᵢ - xⱼ)`. -/
def arcCoord (i j : ι) :
    KoszulCoord (_root_.KhovanovRozansky.arcFactorizationB n i j)
      (fun _ : Fin 1 => arcPolynomial n (MvPolynomial.X i) (MvPolynomial.X j))
      (fun _ : Fin 1 => MvPolynomial.X i - MvPolynomial.X j) (fun _ => 1 - (n : ℤ)) 0 where
  gen := arcGen
  twist _ := 0
  parity_eq := fun (g : Fin 2) => by fin_cases g <;> rfl
  deg_eq := fun (g : Fin 2) => by
    show (if g = 0 then (0 : ℤ) else n + 1 - 2 * n) = _
    fin_cases g
    · show (0 : ℤ) = 0 + ∑ r ∈ (∅ : Finset (Fin 1)), (1 - (n : ℤ))
      simp
    · show (n : ℤ) + 1 - 2 * n = 0 + ∑ r ∈ ({0} : Finset (Fin 1)), (1 - (n : ℤ))
      simp
      ring
  d_eq x := by
    have key : ∀ (a b : MvPolynomial ι ℚ) (y : Fin 2 → MvPolynomial ι ℚ) (S : Finset (Fin 1)),
        Matrix.toLin' !![0, b; a, 0] y (if (0 : Fin 1) ∈ S then 1 else 0) =
          koszulDifferential (fun _ => a) (fun _ => b)
            (fun S : Finset (Fin 1) => y (if (0 : Fin 1) ∈ S then 1 else 0)) S := by
      intro a b y S
      rcases (show S = ∅ ∨ S = {0} by revert S; decide) with rfl | rfl <;>
        simp [koszulDifferential, koszulSign, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          show ({0} : Finset (Fin 1))ᶜ = ∅ by decide]
    have hx : ∀ (z : Fin 2 → MvPolynomial ι ℚ) (S : Finset (Fin 1)),
        (-1 : MvPolynomial ι ℚ) ^ 0 * (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).repr z
          (if (0 : Fin 1) ∈ S then 1 else 0) = z (if (0 : Fin 1) ∈ S then 1 else 0) := fun z S => by
      rw [pow_zero, one_mul, Pi.basisFun_repr]
    funext S
    have e : ∀ z : Fin 2 → MvPolynomial ι ℚ, ∀ T,
        signedCoordinates (_root_.KhovanovRozansky.arcFactorizationB n i j) arcGen (fun _ => 0)
            z T =
          z (if (0 : Fin 1) ∈ T then 1 else 0) := fun z T =>
      (signedCoordinates_apply (_root_.KhovanovRozansky.arcFactorizationB n i j) arcGen
        (fun _ => 0) z T).trans (hx z T)
    exact (e _ S).trans ((key _ _ x S).trans
      (congrFun (congrArg _ (funext fun T => (e x T).symm)) S))

end Canon.Bridge.KhovanovRozansky
