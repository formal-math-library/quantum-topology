import Canon.Lemmas.DerivedGeometry.SupportConditions.DoubledPointFunctional
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwoPointAlgebra

/-!
# A point of the singularities over the two points of the line that is not zero

Over the doubled spectrum of `ℚ[t, ε]` with `dε = t² - t` the value at `ε` gives a point of the
singularities over either root; the class of `d/dt` has value `-1` at `1`.

## Main results

* `DerivedGeometry.Prestack.exists_twoPoint_singularityFibre_ne_zero`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

noncomputable section

namespace DerivedGeometry

namespace DG

/-- The parameter `ε` of the two points of the line. -/
abbrev twoPointParameter : twoPointAlgebra.1.obj.carrier :=
  CommDGAlgCat.oddGenerator _

theorem twoPointParameter_mem : twoPointParameter ∈ twoPointAlgebra.1.obj.deg 1 :=
  CommDGAlgCat.oddGenerator_mem _

theorem d_twoPointParameter :
    twoPointAlgebra.1.obj.d twoPointParameter =
      algebraMap (Polynomial ℚ) twoPointAlgebra.1.obj.carrier
        (Polynomial.X * Polynomial.X - Polynomial.X) :=
  (CommDGAlgCat.d_oddGenerator _).trans
    ((CommDGAlgCat.toAdjoinOdd _).hom.toAlgHom.commutes _)

/-- Cycles of degree one vanish, as `t² - t` is no zero divisor. -/
theorem homologyVanishes_twoPointAlgebra :
    (DGModule.self twoPointAlgebra.1.obj).HomologyVanishes 1 := by
  rintro (x : CommDGAlgCat.OddExtension (groundAlgebra (Polynomial ℚ))) ⟨hx, hdx⟩
  obtain ⟨h₁, h₀⟩ := CommDGAlgCat.OddExtension.mem_deg.1 hx
  have hf : x.fst = 0 := eq_zero_of_mem_groundDeg (Polynomial ℚ) (one_ne_zero (α := ℤ)) h₁
  let s : Polynomial ℚ := CommDGAlgCat.degreeSign (groundAlgebra (Polynomial ℚ)) x.snd
  have h : (0 : Polynomial ℚ) + s * (Polynomial.X * Polynomial.X - Polynomial.X) = 0 :=
    congrArg CommDGAlgCat.OddExtension.fst hdx
  have hX : (Polynomial.X * Polynomial.X - Polynomial.X : Polynomial ℚ) ≠ 0 := fun hc => by
    have := congrArg (Polynomial.eval 2) hc
    norm_num at this
  have hs : s = 0 := (mul_eq_zero.1 ((zero_add _).symm.trans h)).resolve_right hX
  have hg : x.snd = 0 :=
    (degreeSign_degreeSign x.snd).symm.trans
      ((congrArg (CommDGAlgCat.degreeSign (groundAlgebra (Polynomial ℚ))) hs).trans (map_zero _))
  have hx₀ : x = 0 := CommDGAlgCat.OddExtension.ext hf hg
  subst hx₀
  exact zero_mem ((DGModule.self twoPointAlgebra.1.obj).boundaries 1)

/-- The class of `d/dt` has value `-1` at `ε` and the point `1`. -/
theorem twoPointEval_parameterValue :
    twoPointEval 1 (by norm_num) (parameterValue twoPointAlgebra.2 twoPointParameter_mem
      d_twoPointParameter (baseClass twoPointAlgebra parameterDerivative)) = -1 := by
  refine (congrArg (twoPointEval 1 _) (parameterValue_parameterClass twoPointAlgebra.2
    twoPointParameter_mem d_twoPointParameter _ parameterDerivative)).trans ?_
  rw [map_neg, twoPointEval_algebraMap]
  show -(Polynomial.derivative (Polynomial.X * Polynomial.X - Polynomial.X :
    Polynomial ℚ)).eval 1 = -1
  simp

end DG

namespace Prestack

open DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
  {K : Type u} [CommRing K] (ev : zeroHomology R.1 →+* K) {e : R.1.obj.carrier}
  (he : e ∈ R.1.obj.deg 1) {c₀ : k} (hde : R.1.obj.d e = algebraMap k R.1.obj.carrier c₀)
  (hR : (DGModule.self R.1.obj).HomologyVanishes 1)

include he hde hR in
/-- A class with a nonzero value at a parameter gives a point that is not zero. -/
theorem exists_singularityFibre_ne_zero_of_value {ξ : DegreeTwoClass R.1}
    (hξ : ev (parameterValue R.2 he hde ξ) ≠ 0) :
    ∃ A : chartFunctionals (doubledSpec R) (doubledPoint R true) ev, A ≠ 0 := by
  refine (exists_singularityFibre_doubledPoint R true he hde hR ev).elim fun A hA =>
    ⟨A, fun h => hξ ?_⟩
  let c : SmoothChartAt (doubledSpec R) (doubledPoint R true) :=
    ⟨doubledVertex R true, Edge.id _, 𝟙 R.1, algebraEdge_id_doubledPoint R true⟩
  have e₁ := hA c e he hde ξ
  subst h
  exact ((congrArg ev (DFunLike.congr_fun zeroHomologyMap_id _)).symm).trans e₁.symm

/-- Over the doubled spectrum of the two points of the line some point is not zero. -/
theorem exists_twoPoint_singularityFibre_ne_zero :
    ∃ (R : {R : CommDGAlgCat.{0} (Polynomial ℚ) // IsSemifree R}) (ev : zeroHomology R.1 →+* ℚ)
      (A : chartFunctionals (doubledSpec R) (doubledPoint R true) ev), A ≠ 0 := by
  have h := exists_singularityFibre_ne_zero_of_value twoPointAlgebra (twoPointEval 1 (by norm_num))
    twoPointParameter_mem d_twoPointParameter homologyVanishes_twoPointAlgebra
    (twoPointEval_parameterValue.trans_ne (neg_ne_zero.2 one_ne_zero))
  exact Exists.intro twoPointAlgebra (Exists.intro _ h)

end Prestack

end DerivedGeometry

end
