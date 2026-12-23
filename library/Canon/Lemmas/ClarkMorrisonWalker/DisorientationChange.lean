/-
Two disorientations of one connected surface between circles differ by a power of `i`.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.ColouredSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.UncolourableSurfaces

/-!
# Change of disorientation

Over the Gaussian integers at `ω = i` connected coloured surfaces between circles without marks
that take the same colours on the circles and have one Euler characteristic and one number of dots
differ by a power of `i`: closed by discs their twisted sums differ by one factor, the ratio of the
weights of their colourings, whatever the discs.  With all colours positive this is Corollary 4.3
of Clark, Morrison and Walker.  Surfaces between circles without colourings are zero.

## Main results

* `ClarkMorrisonWalker.DisCob.exists_ofSurface_eq_pow_smul_of_boundary`;
* `ClarkMorrisonWalker.DisCob.ofSurface_eq_zero_of_isEmpty_colouring_of_circles`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Twist DottedDiscs

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

variable {K : Type} [CommRing K] (μ I : Kˣ)

/-- The weight of a colouring. -/
def colourUnit (Y : DisorientedSurface S T) (col : Y.Region → Bool) : Kˣ :=
  Y.regionsWeight μ I col * Y.seamsWeight col

variable [IsEmpty T.Source] [IsEmpty T.Sink] (f : DisorientedSurface S T)
  (g : DisorientedSurface T U)

/-- Weights multiply when surfaces are glued along circles without marks. -/
theorem colourUnit_comp (col : (f.comp g).Region → Bool) :
    (f.comp g).colourUnit μ I col = f.colourUnit μ I (fun r => col (Quot.mk _ (inl r))) *
      g.colourUnit μ I (fun r => col (Quot.mk _ (inr r))) := by
  let e : f.Seam ⊕ g.Seam ≃ (f.comp g).Seam :=
    ⟨Quot.mk _, Quot.lift id fun _ _ ⟨m, _⟩ => isEmptyElim m, fun _ => rfl,
      Quot.ind fun _ => rfl⟩
  have hs : (f.comp g).seamsWeight (K := K) col =
      f.seamsWeight (fun r => col (Quot.mk _ (inl r))) *
        g.seamsWeight (fun r => col (Quot.mk _ (inr r))) := by
    have := Fintype.ofFinite f.Seam
    have := Fintype.ofFinite g.Seam
    refine (finprod_eq_of_bijective e e.bijective (fun _ => rfl)).symm.trans ?_
    unfold seamsWeight
    simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun z _ => ?_)
      (Finset.prod_congr rfl fun z _ => ?_) <;> rfl
  rw [colourUnit, colourUnit, colourUnit, hs, regionsWeight_comp, finprod_of_isEmpty, inv_one,
    mul_one]
  ac_rfl

/-- Colourings that agree on the circles glue, and their weights multiply. -/
theorem exists_colouring_comp (p : f.Colouring) (q : g.Colouring)
    (h : ∀ c, p.1 (f.regionOf (inr (inl c))) = q.1 (g.regionOf (inl c))) :
    ∃ col : (f.comp g).Colouring, (∀ r, col.1 (Quot.mk _ (inr r)) = q.1 r) ∧
      (f.comp g).colourUnit μ I col.1 = f.colourUnit μ I p.1 * g.colourUnit μ I q.1 := by
  let col : Quot (f.RegionJoined g) → Bool := Quot.lift (Sum.elim p.1 q.1) (by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
    exacts [h x, isEmptyElim m])
  have hc : (f.comp g).IsColouring col := fun z => by
    induction z using Quot.ind with
    | _ z => rcases z with z | z; exacts [p.2 z, q.2 z]
  exact ⟨⟨col, hc⟩, fun _ => rfl, colourUnit_comp μ I f g col⟩

/-- Weights with one Euler characteristic differ by fourth roots of unity. -/
theorem colourUnit_pow_four {μ I : Kˣ} (hI : I * I = -1) (Y : DisorientedSurface S U)
    (col : Y.Region → Bool) :
    (Y.colourUnit μ I col) ^ 4 = (μ ^ 4) ^ (∑ᶠ r, Y.euler r) := by
  have := Fintype.ofFinite Y.Region
  have := Fintype.ofFinite Y.Seam
  have hI4 : I ^ (4 : ℕ) = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two I, hI, neg_one_sq]
  have hneg : (-1 : Kˣ) ^ (4 : ℕ) = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow]
  have hw : ∀ b χ d, (weight μ I b χ d) ^ 4 = (μ ^ 4) ^ χ := by
    intro b χ d
    have h1 : (discUnit μ I b) ^ 4 = μ ^ 4 := by cases b <;> simp [discUnit, mul_pow, hI4]
    have h2 : (dotUnit b : Kˣ) ^ 4 = 1 := by cases b <;> simp [dotUnit, hneg]
    rw [weight, mul_pow, ← pow_mul (dotUnit b : Kˣ), mul_comm d, pow_mul, h2, one_pow, mul_one,
      ← zpow_natCast, ← zpow_mul, mul_comm χ, zpow_mul, zpow_natCast, h1]
  rw [colourUnit, mul_pow, regionsWeight, seamsWeight, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, ← Finset.prod_pow, ← Finset.prod_pow,
    Finset.prod_congr rfl fun r _ => hw _ _ _, Twist.prod_zpow, finsum_eq_sum_of_fintype,
    Finset.prod_eq_one fun z _ => ?_, mul_one]
  cases col (Y.regionOf (inr (inr (z, true)))) <;> simp [seamSign, hneg]

end DisorientedSurface

namespace DisCob

open DisorientedSurface

/-- The complex fourth roots of one are the powers of `i`. -/
theorem exists_toComplex_pow_eq {u : ℂˣ} (hu : u ^ 4 = 1) :
    ∃ k : ℕ, GaussianInt.toComplex ((gaussianI : GaussianInt) ^ k) = (u : ℂ) := by
  have hi : GaussianInt.toComplex (gaussianI : GaussianInt) = Complex.I := by
    simp [gaussianI, GaussianInt.toComplex_def]
  have h4 : (u : ℂ) ^ 4 = 1 := by simpa using congrArg Units.val hu
  have h : ((u : ℂ) - 1) * (((u : ℂ) + 1) * (((u : ℂ) - Complex.I) * ((u : ℂ) + Complex.I))) = 0 := by
    linear_combination h4 - ((u : ℂ) ^ 2 - 1) * Complex.I_mul_I
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨0, by rw [pow_zero, map_one]; linear_combination -h⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨2, by rw [map_pow, hi, Complex.I_sq]; linear_combination -h⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by rw [pow_one, hi]; linear_combination -h⟩
  · exact ⟨3, by rw [map_pow, hi, pow_succ, Complex.I_sq]; linear_combination -h⟩

variable [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink]

/-- The twisted sum of a connected coloured surface closed by discs. -/
theorem gradedTwist_closed (Y : DisorientedSurface S T) [Subsingleton Y.Component]
    [Nonempty Y.Component] (p : Y.Colouring) (a : S.Circle → Bool) (b : T.Circle → Bool)
    (ha : ∀ c, a c = p.1 (Y.regionOf (inl c))) (hb : ∀ c, p.1 (Y.regionOf (inr (inl c))) = b c)
    (d : S.Circle → ℕ) (e : T.Circle → ℕ) :
    (((cups d).comp Y).comp (caps e)).gradedTwist rootHalf imaginaryUnit =
      if (cups d).degree + Y.degree + (caps e).degree = 0 then
        2 * ((((cups d).colourUnit rootHalf imaginaryUnit a *
          Y.colourUnit rootHalf imaginaryUnit p.1 *
          (caps e).colourUnit rootHalf imaginaryUnit b : ℂˣ) : ℂ))
      else 0 := by
  obtain ⟨col, hcol, hw⟩ := exists_colouring_comp rootHalf imaginaryUnit (cups d) Y
    ⟨a, fun z => z.elim⟩ p ha
  obtain ⟨col', -, hw'⟩ := exists_colouring_comp rootHalf imaginaryUnit ((cups d).comp Y) (caps e) col
    ⟨b, fun z => z.elim⟩ fun c => (hcol _).trans (hb c)
  have := (cups d).subsingleton_component_comp_left Y (surjective_upperComp_cups _)
  have := (cups d).nonempty_component_comp' Y
  have := ((cups d).comp Y).subsingleton_component_comp_right (caps e) (surjective_lowerComp_caps _)
  have := ((cups d).comp Y).nonempty_component_comp (caps e)
  have hdeg : (((cups d).comp Y).comp (caps e)).degree =
      (cups d).degree + Y.degree + (caps e).degree :=
    (Discs.degree_comp (DisorientedCobordism.mk ((cups d).comp Y))
      (DisorientedCobordism.mk (caps e))).trans
      (congrArg (· + _) (Discs.degree_comp (DisorientedCobordism.mk (cups d))
        (DisorientedCobordism.mk Y)))
  split_ifs with h
  · rw [gradedTwist_of_connected imaginaryUnit_mul_self _ (hdeg.trans h) col']
    refine congrArg (fun u : ℂˣ => 2 * (u : ℂ)) ?_
    show (((cups d).comp Y).comp (caps e)).colourUnit rootHalf imaginaryUnit col'.1 = _
    rw [hw', hw]
  · rw [gradedTwist, if_neg (hdeg ▸ h)]

/-- **Connected surfaces between circles with the same colours on their circles differ by a power
of `i`** at `ω = i`, if they have one Euler characteristic and one number of dots. -/
theorem exists_ofSurface_eq_pow_smul_of_boundary (Y Y' : DisorientedSurface S T)
    [Subsingleton Y.Component] [Nonempty Y.Component] [Subsingleton Y'.Component]
    [Nonempty Y'.Component] (p : Y.Colouring) (p' : Y'.Colouring)
    (hlow : ∀ c, p.1 (Y.regionOf (inl c)) = p'.1 (Y'.regionOf (inl c)))
    (hup : ∀ c, p.1 (Y.regionOf (inr (inl c))) = p'.1 (Y'.regionOf (inr (inl c))))
    (hχ : Y.eulerChar = Y'.eulerChar) (hd : ∑ᶠ r, Y.dots r = ∑ᶠ r, Y'.dots r) :
    ∃ k : ℕ, (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) =
      (gaussianI : GaussianInt) ^ k • ofSurface Y' := by
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype T.Circle := Fintype.ofFinite _
  let w := Y.colourUnit rootHalf imaginaryUnit p.1
  let w' := Y'.colourUnit rootHalf imaginaryUnit p'.1
  have hsum : ∀ X : DisorientedSurface S T, X.eulerChar = ∑ᶠ r, X.euler r := fun X => by
    rw [eulerChar, natCard_entry, Nat.card_of_isEmpty, Nat.card_of_isEmpty]
    simp
  have hu : (w * w'⁻¹) ^ 4 = 1 := by
    rw [mul_pow, inv_pow, colourUnit_pow_four imaginaryUnit_mul_self,
      colourUnit_pow_four imaginaryUnit_mul_self, ← hsum, ← hsum, hχ, mul_inv_cancel]
  obtain ⟨k, hk⟩ := exists_toComplex_pow_eq hu
  refine ⟨k, ?_⟩
  have hdd : Y.degree = Y'.degree := by
    let _ : Fintype Y.Region := Fintype.ofFinite _
    let _ : Fintype Y'.Region := Fintype.ofFinite _
    rw [degree, degree, hχ]
    simp only [finsum_eq_sum_of_fintype] at hd ⊢
    rw [← Nat.cast_sum, ← Nat.cast_sum, hd]
  have key : ∀ d e,
      (ofSurface (cups d) ≫ ofSurface Y ≫ ofSurface (caps e) :
          (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
        (gaussianI : GaussianInt) ^ k • (ofSurface (cups d) ≫ ofSurface Y' ≫ ofSurface (caps e)) := by
    intro d e
    have hZ : ∀ X : DisorientedSurface S T,
        (ofSurface (cups d) ≫ ofSurface X ≫ ofSurface (caps e) :
          (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
          ofSurface (((cups d).comp X).comp (caps e)) := fun X => by
      rw [← Category.assoc, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (Y := (cups d).comp X)),
        SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (Y := ((cups d).comp X).comp (caps e)))]
    rw [hZ, hZ]
    obtain ⟨c, hc⟩ := exists_eq_smul_id (ofSurface (((cups d).comp Y).comp (caps e)) :
      (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _)
    obtain ⟨c', hc'⟩ := exists_eq_smul_id (ofSurface (((cups d).comp Y').comp (caps e)) :
      (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _)
    rw [hc, hc', smul_smul]
    refine congrArg (· • _) (GaussianInt.toComplex_inj.1 ?_)
    rw [map_mul, hk, ← gradedTwist_eq_of_eq_smul_id _ hc, ← gradedTwist_eq_of_eq_smul_id _ hc',
      gradedTwist_closed Y p (fun c => p.1 (Y.regionOf (inl c)))
        (fun c => p.1 (Y.regionOf (inr (inl c)))) (fun _ => rfl) (fun _ => rfl),
      gradedTwist_closed Y' p' (fun c => p.1 (Y.regionOf (inl c)))
        (fun c => p.1 (Y.regionOf (inr (inl c)))) hlow (fun c => (hup c).symm), hdd]
    split_ifs
    · have hw' : (w' : ℂ) ≠ 0 := w'.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
      ring
    · simp
  refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (id_eq_sum_caps_cups (S := S))).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _) (id_eq_sum_caps_cups (S := S))).symm.trans (Category.id_comp _))
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun d _ => congrArg (ofSurface (caps _) ≫ ·) ?_
  refine (circlesEquiv GaussianInt gaussianI T).injective (funext fun e => ?_)
  show (ofSurface (cups (dotsOf d)) ≫ ofSurface Y :
      (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ of T) ≫
        ofSurface (caps (dotsOf fun c => !e c)) =
    (ofSurface (cups (dotsOf d)) ≫ ((gaussianI : GaussianInt) ^ k • ofSurface Y' :
      (of S : DisCob GaussianInt gaussianI) ⟶ of T)) ≫ ofSurface (caps (dotsOf fun c => !e c))
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]
  exact key _ _

/-- **A surface between circles without marks that has no colouring is zero** at `ω = i`. -/
theorem ofSurface_eq_zero_of_isEmpty_colouring_of_circles (Y : DisorientedSurface S T)
    [IsEmpty Y.Colouring] :
    (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) = 0 := by
  let _ : Fintype S.Circle := Fintype.ofFinite _
  refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (id_eq_sum_caps_cups (S := S))).trans ?_)
  rw [Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun d _ => ?_
  have : ∀ e, IsEmpty ((cups e : DisorientedSurface _ S).comp Y).Colouring := fun e =>
    ⟨fun col => isEmptyElim (α := Y.Colouring)
      ⟨fun r => col.1 (Quot.mk _ (inr r)), fun z => col.2 (Quot.mk _ (inr z))⟩⟩
  rw [Category.assoc, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (Y := (cups _).comp Y))]
  exact (congrArg (_ ≫ ·) (ofSurface_eq_zero_of_isEmpty_colouring _)).trans Limits.comp_zero

end DisCob

end ClarkMorrisonWalker

end
