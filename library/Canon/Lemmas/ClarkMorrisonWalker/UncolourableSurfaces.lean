/-
Colourings of closed disoriented surfaces and their values at `ω = i`.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.ConnectedSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.WindingObstruction

/-!
# Surfaces without colourings vanish

Two colours on the regions, opposite across every seam, are orientations of the regions opposite
across the seams.  Over the Gaussian integers at `ω = i` an abstract surface from the empty
smoothing to circles without marks that has none is zero modulo the relations, so such surfaces
add nothing to these morphisms.

## Main results

* `ClarkMorrisonWalker.DisCob.ofSurface_eq_zero_of_isEmpty_colouring`;
* `ClarkMorrisonWalker.DisCob.exists_ofSurface_eq_pow_smul`: one closed surface, two
  disorientations.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory DisorientedSurface Twist

namespace DisCob

/-- If a closed surface is `c` times the empty surface at `ω = i`, then `c` is its twisted sum in
degree zero. -/
theorem gradedTwist_eq_of_eq_smul_id
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) {c : GaussianInt}
    (hc : (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
      c • 𝟙 _) :
    Y.gradedTwist rootHalf imaginaryUnit = GaussianInt.toComplex c := by
  let : Algebra GaussianInt ℂ := GaussianInt.toComplex.toAlgebra
  have hω : algebraMap GaussianInt ℂ (gaussianI : GaussianInt) = (imaginaryUnit : ℂ) := by
    show GaussianInt.toComplex _ = Complex.I
    simp [gaussianI, GaussianInt.toComplex_def]
  let p : Free.of GaussianInt DisorientedSmoothing.empty ⟶
      Free.of GaussianInt DisorientedSmoothing.empty :=
    Finsupp.single (DisorientedCobordism.mk Y) 1
  let e : Free.of GaussianInt DisorientedSmoothing.empty ⟶
      Free.of GaussianInt DisorientedSmoothing.empty :=
    Finsupp.single (DisorientedCobordism.mk (product DisorientedSmoothing.empty)) c
  have he : (classFunctor GaussianInt gaussianI).map e = c • 𝟙 _ :=
    (map_single _ c).trans (congrArg (c • ·) ofSurface_product)
  have h0 : combinationTwist rootHalf imaginaryUnit (p - e) = 0 :=
    combinationTwist_eq_zero imaginaryUnit_mul_self two_mul_rootHalf_sq hω
      ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel gaussianI) _ _).1
        (hc.trans he.symm))
  have hp : combinationTwist rootHalf imaginaryUnit p = Y.gradedTwist rootHalf imaginaryUnit :=
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  have hq : combinationTwist rootHalf imaginaryUnit e = GaussianInt.toComplex c := by
    refine (Finsupp.linearCombination_single _ _ _).trans ?_
    show c • (product DisorientedSmoothing.empty).gradedTwist rootHalf imaginaryUnit = _
    rw [gradedTwist_product, Algebra.smul_def, mul_one]
    rfl
  rw [map_sub, hp, hq, sub_eq_zero] at h0
  exact h0

/-- A closed surface without colourings is zero at `ω = i`. -/
theorem ofSurface_closed_eq_zero_of_isEmpty_colouring
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [IsEmpty Y.Colouring] :
    (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_id
    (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _)
  have h := (gradedTwist_eq_of_eq_smul_id Y hc).symm.trans
    (gradedTwist_of_isEmpty rootHalf imaginaryUnit Y)
  rw [hc, GaussianInt.toComplex_eq_zero.1 h, zero_smul]

/-- The fourth power of the coefficient of a closed connected surface of degree zero that has a
colouring: sixteen times an inverse power of two. -/
theorem two_pow_mul_pow_four
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] (hdeg : Y.degree = 0) (col : Y.Colouring)
    {c : GaussianInt}
    (hc : (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
      c • 𝟙 _) :
    ((2 : GaussianInt) ^ (∑ᶠ r, Y.dots r) * c) ^ 4 = 16 := by
  classical
  refine GaussianInt.toComplex_inj.1 ?_
  rw [map_pow, map_mul, map_pow, map_ofNat, map_ofNat, ← gradedTwist_eq_of_eq_smul_id Y hc,
    Y.gradedTwist_of_connected imaginaryUnit_mul_self hdeg col]
  let _ : Fintype Y.Region := Fintype.ofFinite _
  let _ : Fintype Y.Seam := Fintype.ofFinite _
  have hI : (imaginaryUnit : ℂˣ) ^ (4 : ℕ) = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two imaginaryUnit, imaginaryUnit_mul_self,
      neg_one_sq]
  have hneg : (-1 : ℂˣ) ^ (4 : ℕ) = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow]
  have hw : ∀ b χ d, (weight rootHalf imaginaryUnit b χ d) ^ 4 = (rootHalf ^ 4) ^ χ := by
    intro b χ d
    have h1 : (discUnit rootHalf imaginaryUnit b) ^ 4 = rootHalf ^ 4 := by
      cases b <;> simp [discUnit, mul_pow, hI]
    have h2 : (dotUnit b : ℂˣ) ^ 4 = 1 := by cases b <;> simp [dotUnit, hneg]
    rw [weight, mul_pow, ← pow_mul (dotUnit b : ℂˣ), mul_comm d, pow_mul, h2, one_pow, mul_one,
      ← zpow_natCast, ← zpow_mul, mul_comm χ, zpow_mul, zpow_natCast, h1]
  have hχ : ∑ r, Y.euler r = 2 * ((∑ r, Y.dots r : ℕ) : ℤ) := by
    rw [degree, eulerChar, natCard_entry,
      show Nat.card DisorientedSmoothing.empty.Sink = 0 from Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty),
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hdeg
    push_cast at hdeg ⊢
    linarith
  have hfour : (Y.regionsWeight rootHalf imaginaryUnit col.1 * Y.seamsWeight col.1) ^ 4 =
      (rootHalf ^ 4) ^ (2 * ((∑ r, Y.dots r : ℕ) : ℤ)) := by
    rw [mul_pow, regionsWeight, seamsWeight, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, ← Finset.prod_pow, ← Finset.prod_pow,
      Finset.prod_congr rfl fun r _ => hw _ _ _, Twist.prod_zpow, hχ,
      Finset.prod_eq_one fun z _ => ?_, mul_one]
    cases col.1 (Y.regionOf (Sum.inr (Sum.inr (z, true)))) <;> simp [seamSign, hneg]
  have h4 : (2 : ℂ) ^ 4 * (rootHalf : ℂ) ^ 8 = 1 := by
    linear_combination ((2 * ((rootHalf : ℂ) * rootHalf)) ^ 3 +
      (2 * ((rootHalf : ℂ) * rootHalf)) ^ 2 + 2 * ((rootHalf : ℂ) * rootHalf) + 1) *
      two_mul_rootHalf_sq
  have hval := congrArg Units.val hfour
  rw [show (2 * ((∑ r, Y.dots r : ℕ) : ℤ)) = ((2 * ∑ r, Y.dots r : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    ← pow_mul] at hval
  rw [finsum_eq_sum_of_fintype, mul_pow, mul_pow, hval,
    show 4 * (2 * ∑ r, Y.dots r) = 8 * ∑ r, Y.dots r by ring, ← pow_mul, mul_comm (Finset.sum _ _) 4,
    pow_mul, pow_mul, mul_left_comm, ← mul_pow, h4, one_pow]
  norm_num

/-- The fourth roots of sixteen among the Gaussian integers are twice the powers of `i`. -/
theorem exists_eq_two_mul_pow {x : GaussianInt} (hx : x ^ 4 = 16) :
    ∃ k : ℕ, x = 2 * (gaussianI : GaussianInt) ^ k := by
  have hi : (gaussianI : GaussianInt) ^ 2 + 1 = 0 := by decide
  have h : (x - 2) * ((x + 2) * ((x - 2 * (gaussianI : GaussianInt)) *
      (x + 2 * (gaussianI : GaussianInt)))) = 0 := by
    linear_combination hx - 4 * (x * x - 4) * hi
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨0, by linear_combination h⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨2, by linear_combination h - 2 * hi⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by linear_combination h⟩
  · exact ⟨3, by linear_combination h - 2 * (gaussianI : GaussianInt) * hi⟩

/-- **Two disorientations of one closed connected surface differ by a power of `i`** at `ω = i`:
closed connected surfaces that can be coloured and have one Euler characteristic and one number of
dots are equal up to such a factor. -/
theorem exists_ofSurface_eq_pow_smul
    (Y Y' : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] [Subsingleton Y'.Component]
    [Nonempty Y'.Component] (col : Y.Colouring) (col' : Y'.Colouring)
    (hχ : Y.eulerChar = Y'.eulerChar) (hd : ∑ᶠ r, Y.dots r = ∑ᶠ r, Y'.dots r) :
    ∃ k : ℕ, (ofSurface Y :
      (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
        (gaussianI : GaussianInt) ^ k • ofSurface Y' := by
  classical
  have hdd : Y.degree = Y'.degree := by
    let _ : Fintype Y.Region := Fintype.ofFinite _
    let _ : Fintype Y'.Region := Fintype.ofFinite _
    rw [degree, degree, hχ]
    simp only [finsum_eq_sum_of_fintype] at hd ⊢
    rw [← Nat.cast_sum, ← Nat.cast_sum, hd]
  by_cases hdeg : Y.degree = 0
  swap
  · refine ⟨0, ?_⟩
    rw [ofSurface_eq_zero_of_degree_ne_zero hdeg,
      ofSurface_eq_zero_of_degree_ne_zero (hdd ▸ hdeg), smul_zero]
  obtain ⟨c, hc⟩ := exists_eq_smul_id
    (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _)
  obtain ⟨c', hc'⟩ := exists_eq_smul_id
    (ofSurface Y' : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _)
  obtain ⟨j, hj⟩ := exists_eq_two_mul_pow (two_pow_mul_pow_four Y hdeg col hc)
  obtain ⟨j', hj'⟩ := exists_eq_two_mul_pow (two_pow_mul_pow_four Y' (hdd ▸ hdeg) col' hc')
  refine ⟨j + 3 * j', ?_⟩
  rw [hc, hc', smul_smul]
  refine congrArg (· • _) (mul_left_cancel₀ (pow_ne_zero (∑ᶠ r, Y.dots r)
    (two_ne_zero (α := GaussianInt))) ?_)
  rw [hj, mul_left_comm, hd, hj', pow_add, pow_mul]
  have : ((gaussianI : GaussianInt) ^ 3) ^ j' * (gaussianI : GaussianInt) ^ j' = 1 := by
    rw [← mul_pow, show (gaussianI : GaussianInt) ^ 3 * (gaussianI : GaussianInt) = 1 by decide,
      one_pow]
  linear_combination (-(2 * (gaussianI : GaussianInt) ^ j)) * this

/-- **A surface from the empty smoothing to circles without colourings is zero** at `ω = i`. -/
theorem ofSurface_eq_zero_of_isEmpty_colouring {S : DisorientedSmoothing} [IsEmpty S.Source]
    [IsEmpty S.Sink] (Y : DisorientedSurface DisorientedSmoothing.empty S)
    [IsEmpty Y.Colouring] :
    (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ of S) = 0 := by
  let _ : Fintype S.Circle := Fintype.ofFinite _
  refine (circlesEquiv GaussianInt gaussianI S).injective ?_
  rw [map_zero]
  refine funext fun d => ?_
  have : IsEmpty (Y.comp (DottedDiscs.caps (dotsOf fun c => !d c))).Colouring :=
    isEmpty_colouring_comp _ _
  exact (ofCobordism_comp _ _).trans (ofSurface_closed_eq_zero_of_isEmpty_colouring _)

end DisCob

end ClarkMorrisonWalker

end
