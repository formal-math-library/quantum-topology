/-
Every closed orientable surface consists of the complex points of a smooth projective curve.
-/
import Canon.Lemmas.Checks.Cases.DoubleCover
import Canon.Lemmas.Checks.Cases.HyperellipticSurface
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.Surface.DiscTheorem

/-!
# Surfaces as complex points of curves

The hyperelliptic curve of genus `g` over `ℂ` is a smooth projective curve, and its complex points
with the analytic topology form the closed orientable surface of genus `g`.

## Main results

* `Checks.HyperellipticCurve.nonempty_homeomorph`: the complex points of the hyperelliptic curve.
* `Checks.HyperellipticCurve.exists_isSmoothProjectiveCurve`: every closed orientable surface
  consists of the complex points of a smooth projective curve.
-/

open CategoryTheory Limits AlgebraicGeometry Polynomial Checks.DoubleCover
open FloerAnalysis.Diag.Hyperelliptic (root poly deriv_poly_ne_zero Curve)
open FurtherTheory.AnalyticPoints (zeros zerosHomeomorph)
open StatementNotions.SchemePoints (pointsIn basePoint mem_pointsIn_iff t2Space_analyticPoints)

noncomputable section

namespace Checks.HyperellipticCurve

variable (g : ℕ)

/-- The polynomials of the two affine pieces. -/
def branch : Fin 2 → ℂ[X]
  | 0 => -∏ j, (X - C (root g j : ℂ))
  | 1 => -∏ j, (1 - C (root g j : ℂ) * X)

/-- The number of a piece of the model. -/
def number (b : Bool) : Fin 2 := bif b then 1 else 0

/-- The polynomials are those of the model. -/
theorem eval_branch (b : Bool) (x : ℂ) : (branch g (number b)).eval x = poly g b x := by
  cases b <;>
  simp [branch, number, poly, FloerAnalysis.Diag.Hyperelliptic.form, eval_prod]

/-- The second polynomial is the first one after inversion. -/
theorem isReverse_branch : IsReverse (g + 1) (branch g 0) (branch g 1) := fun S _ _ a b hab => by
  have h : ∀ j : Fin 2 × Option (Fin g), (1 : S) - algebraMap ℂ S (root g j) * b =
      (a - algebraMap ℂ S (root g j)) * b := fun j => by rw [sub_mul, hab]
  simp only [branch, map_neg, map_prod, map_sub, map_mul, aeval_X, aeval_C, map_one, h,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option]
  ring

/-- The polynomials are separable. -/
theorem separable_branch (i : Fin 2) : (branch g i).Separable := by
  obtain ⟨b, rfl⟩ : ∃ b, number b = i := by
    fin_cases i
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun x =>
    or_iff_not_imp_left.2 fun h h' => ?_
  rw [not_not, coe_aeval_eq_eval, eval_branch] at h
  refine deriv_poly_ne_zero h ?_
  rw [← funext (eval_branch g b), Polynomial.deriv]
  exact h'

/-- The polynomials have the root `-1`. -/
theorem eval_branch_neg_one (i : Fin 2) : (branch g i).eval (-1) = 0 := by
  have h : root g (0, none) = -1 := by
    norm_num [root, FloerAnalysis.Diag.Hyperelliptic.axisPoint]
  fin_cases i
  · simp only [branch, eval_neg, eval_prod, neg_eq_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ (0, none)) ?_
    simp [h]
  · simp only [branch, eval_neg, eval_prod, neg_eq_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ (0, none)) ?_
    simp [h]

/-- The hyperelliptic curve of genus `g` as a scheme. -/
abbrev scheme : Over (Spec (CommRingCat.of ℂ)) := curve (isReverse_branch g)

/-- **The hyperelliptic curve is a smooth projective curve.** -/
theorem isSmoothProjectiveCurve_scheme : IsSmoothProjectiveCurve (scheme g).hom :=
  isSmoothProjectiveCurve _ two_ne_zero (separable_branch g) (eval_branch_neg_one g)

/-- An affine piece of the curve. -/
def pieceHom (i : Fin 2) : zeros (ideal (branch g i)) ⟶ scheme g :=
  Over.homMk (GluedCurve.piece (fun i => coordRing (branch g i)) (Common (isReverse_branch g)) i)
    (GluedCurve.piece_structureMap _ _ _ i)

/-- An affine piece is open. -/
instance (i : Fin 2) : IsOpenImmersion (pieceHom g i).left :=
  inferInstanceAs (IsOpenImmersion
    (GluedCurve.piece (fun i => coordRing (branch g i)) (Common (isReverse_branch g)) i))

/-- The equation of a piece of the model, for the polynomial of the scheme. -/
theorem sq_eq_aeval {b : Bool} {c : ℂ × ℂ} (hc : c.2 ^ 2 = poly g b c.1) :
    c.2 ^ 2 = aeval c.1 (branch g (number b)) := by
  rw [hc, ← eval_branch, coe_aeval_eq_eval]

/-- Evaluation at a solution of the equation. -/
theorem lift_mk {f : ℂ[X]} {x y : ℂ} (h : y ^ 2 = aeval x f) (q : MvPolynomial (Fin 2) ℂ) :
    lift f x y h (Ideal.Quotient.mk _ q) = MvPolynomial.eval ![x, y] q := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  rfl

/-- A solution of the equation is a zero of its ideal. -/
theorem eval_eq_zero {b : Bool} {c : ℂ × ℂ} (hc : c.2 ^ 2 = poly g b c.1)
    {q : MvPolynomial (Fin 2) ℂ} (hq : q ∈ ideal (branch g (number b))) :
    MvPolynomial.eval ![c.1, c.2] q = 0 := by
  rw [← lift_mk (sq_eq_aeval g hc), Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]

/-- **The complex points of the curve are the hyperelliptic Riemann surface.** -/
theorem nonempty_homeomorph : Nonempty (analyticPoints (scheme g) ≃ₜ Curve g) := by
  have := isSmoothProjectiveCurve_scheme g
  have : T2Space (analyticPoints (scheme g)) := t2Space_analyticPoints
  let z : ∀ b : Bool, {c : ℂ × ℂ // c.2 ^ 2 = poly g b c.1} →
      {v : Fin 2 → ℂ | ∀ q ∈ ideal (branch g (number b)), MvPolynomial.eval v q = 0} :=
    fun b c => ⟨![c.1.1, c.1.2], fun q hq => eval_eq_zero g c.2 hq⟩
  have hz : ∀ b, Continuous (z b) := fun b => by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  let a : ∀ b : Bool, {c : ℂ × ℂ // c.2 ^ 2 = poly g b c.1} → analyticPoints (scheme g) :=
    fun b c => FurtherTheory.AnalyticPoints.map (pieceHom g (number b))
      ((zerosHomeomorph (ideal (branch g (number b)))).symm (z b c))
  refine HyperellipticSurface.nonempty_homeomorph_curve a (fun b => ?_) (fun b => ?_) ?_ ?_
  · exact (FurtherTheory.AnalyticPoints.continuous_map _).comp
      ((zerosHomeomorph _).symm.continuous.comp (hz b))
  · refine (FurtherTheory.AnalyticPoints.injective_map _).comp
      ((zerosHomeomorph _).symm.injective.comp fun c d h => ?_)
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (congrFun h' 0) (congrFun h' 1))
  · intro p
    obtain ⟨i, y, hy⟩ := GluedCurve.exists_piece _ _ (basePoint p)
    obtain ⟨b, rfl⟩ : ∃ b, number b = i := by
      fin_cases i
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    have hp : p ∈ pointsIn (pieceHom g (number b)).left.opensRange :=
      mem_pointsIn_iff.2 ⟨y, hy⟩
    rw [← FurtherTheory.AnalyticPoints.range_map_eq_pointsIn] at hp
    obtain ⟨p, rfl⟩ := hp
    have hv := (zerosHomeomorph _ p).2
    set v := zerosHomeomorph _ p with hvdef
    have hc : v.1 1 ^ 2 = poly g b (v.1 0) := by
      have h := hv (equation (branch g (number b))) (Ideal.subset_span ⟨(), rfl⟩)
      rw [equation, map_sub, map_pow, MvPolynomial.eval_X, sub_eq_zero] at h
      rw [h, ← eval_branch, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe,
        ← aeval_algHom_apply, MvPolynomial.aeval_X, coe_aeval_eq_eval]
    refine ⟨b, ⟨(v.1 0, v.1 1), hc⟩,
      congrArg (FurtherTheory.AnalyticPoints.map (pieceHom g (number b))) ?_⟩
    rw [Homeomorph.symm_apply_eq, ← hvdef]
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> rfl
  · intro c d
    refine Subtype.ext_iff.trans ?_
    refine Iff.trans ?_ (specMap_piece_eq_iff (isReverse_branch g) (sq_eq_aeval g c.2)
      (sq_eq_aeval g d.2))
    have ha : ∀ b c, ((zerosHomeomorph _).symm (z b c)).1 = Spec.map (CommRingCat.ofHom
        (lift _ _ _ (sq_eq_aeval g c.2) : coordRing (branch g (number b)) →+* ℂ)) := fun b c => by
      rw [FurtherTheory.AnalyticPoints.zerosHomeomorph_symm_apply]
      exact congrArg Spec.map (congrArg CommRingCat.ofHom
        (Ideal.Quotient.ringHom_ext (RingHom.ext fun q => (lift_mk (sq_eq_aeval g c.2) q).symm)))
    have e : ∀ {x x' y y' : Spec (CommRingCat.of ℂ) ⟶ (scheme g).left}, x = x' → y = y' →
      (x = y ↔ x' = y') := by rintro _ _ _ _ rfl rfl; rfl
    exact e (congrArg (· ≫ _) (ha false c)) (congrArg (· ≫ _) (ha true d))

/-- **Every closed orientable surface consists of the complex points of a smooth projective
curve.** -/
theorem exists_isSmoothProjectiveCurve {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) :
    ∃ X : Over (Spec (CommRingCat.of ℂ)), IsSmoothProjectiveCurve X.hom ∧
      Nonempty (analyticPoints X ≃ₜ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph g
  obtain ⟨e'⟩ := Surface.nonempty_homeomorph_of_isOfType
    (FloerAnalysis.Diag.Hyperelliptic.isOfType g) hS
  exact ⟨scheme g, isSmoothProjectiveCurve_scheme g, ⟨e.trans e'⟩⟩

end Checks.HyperellipticCurve
