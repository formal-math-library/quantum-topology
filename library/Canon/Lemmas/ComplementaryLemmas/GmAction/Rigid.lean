import Canon.AlgebraicGeometry.Group.Action.Hyperbolic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Actions of the multiplicative group that are attracting and repelling

An action of `𝔾ₘ` on a separated space whose points have limits both for `t → 0` and for `t → ∞` is
trivial (`fixedPoints_eq_top`).
-/

universe w u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GmAction
open Polynomial (C X aeval mapAlgHom algHom_ext')

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {Z : CommAlgCat.{u} k ⥤ Type w} {R R' : CommAlgCat.{u} k}

/-- The value of a polynomial at `r` commutes with maps of rings. -/
theorem polyEval_comp (ψ : R ⟶ R') (r : R) :
    polyEval r ≫ ψ = polyFunctor.map ψ ≫ polyEval (ψ r) :=
  CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun _ => by simp [polyFunctor])
    (by simp [polyFunctor]))

/-- The value at `1` of the polynomial `p(r X)` is the value of `p` at `r`. -/
theorem polyScale_comp (r : R) : polyScale r ≫ polyEval 1 = polyEval r :=
  CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun x => by
    change aeval (1 : R) (aeval (C r * X) (C x)) = aeval r (C x)
    simp) (by
    change aeval (1 : R) (aeval (C r * X) (X : Polynomial R)) = aeval r (X : Polynomial R)
    simp))

/-- An equivariant map from the line of weight `n` has at `t ^ n` the value `t · z`, where `z` is
its value at `1`. -/
theorem map_eval_eq_smul (a : GmAction Z) {n : ℤ} (v : (a.weightedAttractor n).toFunctor.obj R)
    (ψ : R ⟶ R') (t : R'ˣ) :
    Z.map (polyFunctor.map ψ ≫ polyEval ((t ^ n : R'ˣ) : R')) v.1 =
      a.smul t (Z.map ψ ((a.attractorToSpace n).app R v)) := by
  have h := congrArg (Z.map (polyEval (1 : R'))) (v.2 R' ψ t)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, polyScale_comp] at h
  refine h.trans ((a.map_smul _ _ _).trans ?_)
  change a.smul _ _ = a.smul t (Z.map ψ (Z.map (polyEval (1 : R)) v.1))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, polyEval_comp, map_one]
  refine congrArg (fun u => a.smul u _) (Units.ext ?_)
  change aeval (1 : R') (C (t : R')) = t
  simp

/-- The inclusion of the polynomials into the Laurent polynomials, as a map of `k`-algebras. -/
abbrev polyToLaurent (R : CommAlgCat.{u} k) : polyFunctor.obj R ⟶ .of k (LaurentPolynomial R) :=
  CommAlgCat.ofHom (Polynomial.toLaurentAlg.restrictScalars k)

/-- Let `𝔾ₘ` act on a space `Z` that is separated, in the sense that a map from the line is
determined by its restriction to the punctured line. If every point of `Z` has limits for `t → 0`
and for `t → ∞`, then every point is fixed. -/
theorem fixedPoints_eq_top (a : GmAction Z)
    (hp : ∀ R, Function.Surjective ((a.attractorToSpace 1).app R))
    (hm : ∀ R, Function.Surjective ((a.attractorToSpace (-1)).app R))
    (hZ : ∀ R, Function.Injective (Z.map (polyToLaurent R))) : a.fixedPoints = ⊤ := by
  ext R z
  refine iff_of_true ?_ trivial
  let t : (LaurentPolynomial R)ˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; rfl, by rw [← LaurentPolynomial.T_add]; rfl⟩
  obtain ⟨v, hv⟩ := hm R z
  obtain ⟨U, hU⟩ := hp (polyFunctor.obj R) v.1
  let φ := polyToLaurent R
  let x : polyFunctor.obj R := (X : Polynomial R)
  have ht : φ x = t := Polynomial.toLaurent_X
  have h₁ : Z.map φ v.1 = a.smul t⁻¹ (Z.map (polyC R ≫ φ) z) := by
    rw [← hv, ← map_eval_eq_smul a v (polyC R ≫ φ) t⁻¹]
    refine congrArg (fun f => Z.map f v.1) (CommAlgCat.hom_ext (algHom_ext'
      (AlgHom.ext fun r => ?_) ?_))
    · change φ (C r) = aeval _ (mapAlgHom (polyC R ≫ φ).hom (C r))
      simp
      rfl
    · change φ x = aeval _ (mapAlgHom (polyC R ≫ φ).hom (X : Polynomial R))
      simpa using ht
  have h₂ : Z.map (polyEval x ≫ φ) U.1 = Z.map (polyC R ≫ φ) z := by
    rw [← a.one_smul (Z.map (polyC R ≫ φ) z), ← mul_inv_cancel t, a.mul_smul, ← h₁, ← hU,
      ← map_eval_eq_smul a U φ t, polyEval_comp, ht, zpow_one]
  have h₃ : Z.map (polyEval x) U.1 = Z.map (polyC R) z :=
    hZ R (by rw [← Functor.map_comp_apply, h₂, Functor.map_comp_apply])
  have hC : polyC R ≫ polyEval (0 : R) = 𝟙 R := CommAlgCat.hom_ext (AlgHom.ext fun r => by
    change aeval (0 : R) (C r) = r
    simp)
  have hx : polyEval (0 : polyFunctor.obj R) ≫ polyEval (0 : R) = polyEval x ≫ polyEval 0 := by
    have h : polyEval (0 : R) x = 0 := Polynomial.aeval_X (0 : R)
    rw [polyEval_comp, polyEval_comp, h, map_zero]
  have h₄ : z = Z.map (polyEval (0 : R)) (Z.map (polyEval (0 : polyFunctor.obj R)) U.1) := by
    rw [← Functor.map_comp_apply, hx, Functor.map_comp_apply, h₃, ← Functor.map_comp_apply, hC,
      Functor.map_id_apply]
  rw [h₄]
  exact a.fixedPoints.map (polyEval (0 : R)) ((a.contraction 1).app (polyFunctor.obj R) U).2

end ComplementaryLemmas
