/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.LineDegree
import Canon.Lemmas.Supplements.BasicLineBundle.LineExponent

/-!
# A projective line in the stack of bundles

A root element with a simple pole, multiplied by a parameter, glues bundles over an affine line.
Two such families agree over a torus and form a projective line.  The degree of a line bundle on it
is the negative of its exponent.

## Main definitions

* `Supplements.pencilWord`: the words over the affine lines.

## Main results

* `Supplements.exists_carries_pencilWord`: the families agree over the torus.
* `Supplements.HasLineExponent.hasLineDegree`: **the degree on the projective line.**
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions
open AlgebraicGeometry.Scheme.Modules (IsGenerator)
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra.CellDatum
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LaurentSeries
open scoped Polynomial

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace Supplements

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {n : ℤ}

section Units

variable {C : TwoChartCurve ℂ} {τ : D.WordCocycle C} {E : C.Disc} {i : ι}

/-- The unit of a word and itself. -/
theorem unit_self (τ : D.WordCocycle C) {R : Type} [CommRing R] [Algebra ℂ R]
    (w : List (ι × R ⊗[ℂ] C.A)) : τ.unit w w 1 1 = 1 := by
  have h := τ.unit_mul_unit (TwoChartCurve.carries_one (C := C) (rfl : D.word w = D.word w))
    (TwoChartCurve.carries_one rfl)
  rwa [one_mul, one_mul, mul_eq_left] at h

/-- The unit that joins the two ends of the family of bundles over a projective line. -/
theorem unit_eq_zpow_neg (hτ : τ.HasExponent E i n) {p z : C.A}
    (hpz : IsDualPair (fun _ : Unit => E.exp) () p z) (t : ℂˣ) {u₁ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)}
    (hu : C.Carries 1 u₁ (D.word (paramWord (1 : ℂ) [(i, (1 - t : ℂ) • p)]))
      (D.word (paramWord (1 : ℂ) [(D.opp i, z), (i, (((t⁻¹ : ℂˣ) : ℂ) - 1) • p)]))) :
    τ.unit (paramWord (1 : ℂ) [(i, (1 - t : ℂ) • p)])
      (paramWord 1 [(D.opp i, z), (i, (((t⁻¹ : ℂˣ) : ℂ) - 1) • p)]) 1 u₁ = t ^ (-n) := by
  have h1 : 1 + (t - 1 : ℂ) * 1 ≠ 0 := by simp
  obtain ⟨δ, hδ⟩ := WordCocycle.exists_carries_nil E (D := D)
    (w := paramWord (1 : ℂ) (D.poleWord i p z (t - 1) 1)) fun s => by
      rw [WordCocycle.expand_word_paramWord]
      exact isRegularWord_poleWord hpz i h1 s
  have h2 := hδ
  rw [paramWord_poleWord] at h2
  have h3 := τ.unit_append [(i, (1 - t : ℂ) • p)] _ hδ
  rw [paramWord_poleWord, hτ hpz _ _ h1 _ h2,
    show Units.mk0 _ h1 = t from Units.ext (by simp)] at h3
  have h4 : D.word (paramWord (Polynomial.X : ℂ[X])
        [(D.opp i, z), (i, (((t⁻¹ : ℂˣ) : ℂ) - 1) • p)]) =
      D.word (paramWord Polynomial.X ([(i, (1 - t : ℂ) • p)] ++ D.poleWord i p z (t - 1) 1)) := by
    have h0 : -((t - 1 : ℂ) / (1 + (t - 1))) = ((t⁻¹ : ℂˣ) : ℂ) - 1 := by
      rw [add_sub_cancel, Units.val_inv_eq_inv_val, sub_div, div_self t.ne_zero, one_div]
      ring
    simp only [word, paramWord, poleWord, h0, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Prod.map_fst, Prod.map_snd, id_eq,
      mul_one, one_smul]
    rw [← mul_assoc (D.x i _), ← D.x_add, ← TensorProduct.tmul_add, ← add_smul, sub_add_sub_cancel,
      sub_self, zero_smul, TensorProduct.tmul_zero, D.x_zero, one_mul]
  have h5 := unit_paramWord_eq_one τ h4
  have h6 : C.Carries 1 1
      (D.word (paramWord (1 : ℂ) [(D.opp i, z), (i, (((t⁻¹ : ℂˣ) : ℂ) - 1) • p)]))
      (D.word (paramWord (1 : ℂ) ([(i, (1 - t : ℂ) • p)] ++ D.poleWord i p z (t - 1) 1))) := by
    refine TwoChartCurve.carries_one ?_
    have h7 := congrArg (paramMap H C.A (Polynomial.aeval (1 : ℂ))) h4
    rw [paramMap, map_word, map_word] at h7
    change D.word (mapWord _ _ _) = D.word (mapWord _ _ _) at h7
    rwa [mapWord_paramWord, mapWord_paramWord, Polynomial.aeval_X] at h7
  have h7 : C.Carries 1 δ
      (D.word (paramWord (1 : ℂ) ([(i, (1 - t : ℂ) • p)] ++ D.poleWord i p z (t - 1) 1)))
      (D.word (paramWord (1 : ℂ) [(i, (1 - t : ℂ) • p)])) := by
    rw [TwoChartCurve.Carries, map_one, one_mul] at hδ
    rw [TwoChartCurve.Carries, paramWord_append, word_append, mul_assoc, hδ, map_one, one_mul]
    exact mul_one _
  have h8 := τ.unit_mul_unit (hu.mul h6) h7
  have h9 : u₁ * 1 * δ = 1 := by
    have h10 := (hu.mul h6).mul h7
    rw [one_mul, one_mul] at h10
    exact h10.unique (TwoChartCurve.carries_one rfl)
  rw [← τ.unit_mul_unit hu h6, h5, mul_one, h9, one_mul, one_mul, unit_self, h3] at h8
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left h8

end Units

/-! ### The family of words over a projective line -/

section Words

variable {A : Type} [CommRing A] [Algebra ℂ A] (i : ι) (p : A)

/-- The coordinate `t` of the torus. -/
abbrev pencilCoord : (TorusFunctions Unit)ˣ := TorusFunctions.coord ()

/-- The map of the torus to the first affine line, `1 - t`. -/
def pencilMap₀ : MvPolynomial Unit ℂ →ₐ[ℂ] TorusFunctions Unit :=
  MvPolynomial.aeval fun _ => 1 - (pencilCoord : TorusFunctions Unit)

/-- The map of the torus to the second affine line, `t⁻¹ - 1`. -/
def pencilMap₁ : MvPolynomial Unit ℂ →ₐ[ℂ] TorusFunctions Unit :=
  MvPolynomial.aeval fun _ => (pencilCoord⁻¹ : (TorusFunctions Unit)ˣ) - 1

/-- A word over the affine line, whose last letter is a multiple of the parameter. -/
def pencilWord (v : List (ι × A)) : List (ι × MvPolynomial Unit ℂ ⊗[ℂ] A) :=
  paramWord 1 v ++ paramWord (MvPolynomial.X ()) [(i, p)]

/-- The word over the torus. -/
def pencilTorusWord : List (ι × TorusFunctions Unit ⊗[ℂ] A) :=
  paramWord (1 - (pencilCoord : TorusFunctions Unit)) [(i, p)]

theorem mapWord_pencilMap₀ : mapWord A pencilMap₀ (pencilWord i p []) = pencilTorusWord i p := by
  rw [pencilWord, mapWord_append, mapWord_paramWord, mapWord_paramWord, pencilMap₀,
    MvPolynomial.aeval_X]
  rfl

theorem mapWord_pencilMap₁ (v : List (ι × A)) : mapWord A pencilMap₁ (pencilWord i p v) =
    paramWord 1 v ++ paramWord
      (((pencilCoord⁻¹ : (TorusFunctions Unit)ˣ) : TorusFunctions Unit) - 1) [(i, p)] := by
  rw [pencilWord, mapWord_append, mapWord_paramWord, mapWord_paramWord, map_one, pencilMap₁,
    MvPolynomial.aeval_X]

/-- The values of the word over the torus. -/
theorem mapWord_evalAt_pencilTorusWord (y : Unit → ℂˣ) :
    mapWord A (TorusFunctions.evalAt y) (pencilTorusWord i p) =
      paramWord 1 [(i, (1 - y () : ℂ) • p)] := by
  rw [pencilTorusWord, mapWord_paramWord, map_sub, map_one, TorusFunctions.evalAt_coord]
  simp [paramWord, TensorProduct.smul_tmul']

/-- The values of the word that comes from the second affine line. -/
theorem mapWord_evalAt_pencilMap₁ (v : List (ι × A)) (y : Unit → ℂˣ) :
    mapWord A (TorusFunctions.evalAt y) (mapWord A pencilMap₁ (pencilWord i p v)) =
      paramWord 1 (v ++ [(i, (((y ())⁻¹ : ℂˣ) - 1 : ℂ) • p)]) := by
  rw [mapWord_pencilMap₁, mapWord_append, mapWord_paramWord, mapWord_paramWord, map_sub, map_one,
    TorusFunctions.evalAt_coord_inv, paramWord_append]
  simp [paramWord, TensorProduct.smul_tmul']

end Words

/-- **The two families of bundles over the affine line** agree over the torus. -/
theorem exists_carries_pencilWord {C : TwoChartCurve ℂ} (E : C.Disc) {p z : C.A}
    (hpz : IsDualPair (fun _ : Unit => E.exp) () p z) (i : ι) :
    ∃ δ : Points ℂ H (TorusFunctions Unit ⊗[ℂ] C.A₁), C.Carries 1 δ
      (paramMap H C.A pencilMap₁ (D.word (pencilWord i p [(D.opp i, z)])))
      (D.word (pencilTorusWord i p)) := by
  let t : TorusFunctions Unit := (pencilCoord : TorusFunctions Unit)
  let t' : TorusFunctions Unit := ((pencilCoord⁻¹ : (TorusFunctions Unit)ˣ) : TorusFunctions Unit)
  obtain ⟨δ, hδ⟩ := WordCocycle.exists_carries_nil E (D := D) (w := paramWord (t - 1) [(i, p)] ++
    (paramWord 1 [(D.opp i, z)] ++ paramWord (t' - 1) [(i, p)])) <| isRegularWord_of_forall
      (fun r hr => TorusFunctions.eq_zero_of_forall fun y => hr _) fun y => by
    obtain ⟨y, rfl⟩ := TorusFunctions.exists_eq_evalAt y
    have h1 : 1 + ((y () : ℂ) - 1) * 1 ≠ 0 := by simp
    convert isRegularWord_poleWord hpz i h1 using 1
    simp only [paramWord, poleWord, evalParam_tmul, t, t', TorusFunctions.evalAt_coord,
      TorusFunctions.evalAt_coord_inv, List.map_cons, List.map_nil, Prod.map_apply, id_eq, map_sub,
      map_one, one_smul, List.cons_append, List.nil_append, mul_one, add_sub_cancel, sub_div,
      div_self (y ()).ne_zero, one_div, neg_sub, Units.val_inv_eq_inv_val]
  refine ⟨δ, ?_⟩
  rw [paramMap, map_word]
  change C.Carries 1 δ (D.word (mapWord _ _ _)) _
  rw [mapWord_pencilMap₁]
  rw [TwoChartCurve.Carries, map_one, one_mul] at hδ ⊢
  rw [word_append, mul_assoc] at hδ
  refine mul_left_cancel (hδ.trans ?_)
  change 1 = D.x i ((t - 1) ⊗ₜ p) * 1 * (D.x i ((1 - t) ⊗ₜ p) * 1)
  rw [mul_one, mul_one, ← D.x_add, ← TensorProduct.add_tmul, sub_add_sub_cancel, sub_self,
    TensorProduct.zero_tmul, D.x_zero]

/-- The unit of the two families over the torus is a power of the coordinate. -/
theorem unit_pencilWord {C : TwoChartCurve ℂ} {τ : D.WordCocycle C} {E : C.Disc} {i : ι}
    (hτ : τ.HasExponent E i n) {p z : C.A} (hpz : IsDualPair (fun _ : Unit => E.exp) () p z)
    {δ : Points ℂ H (TorusFunctions Unit ⊗[ℂ] C.A₁)}
    (h : C.Carries 1 δ (paramMap H C.A pencilMap₁ (D.word (pencilWord i p [(D.opp i, z)])))
      (D.word (pencilTorusWord i p))) :
    τ.unit (mapWord _ pencilMap₁ (pencilWord i p [(D.opp i, z)])) (pencilTorusWord i p) 1 δ =
      pencilCoord ^ n := by
  have h' : C.Carries 1 δ (D.word (mapWord _ pencilMap₁ (pencilWord i p [(D.opp i, z)])))
      (D.word (pencilTorusWord i p)) := by
    rwa [paramMap, map_word] at h
  refine Units.ext (sub_eq_zero.1 (TorusFunctions.eq_zero_of_forall fun y => ?_))
  have h1 := τ.map_unit (TorusFunctions.evalAt y) h'
  have h2 := h'.map (TorusFunctions.evalAt y)
  rw [paramMap, paramMap, map_one, map_word, map_word] at h2
  change C.Carries 1 _ (D.word (mapWord _ _ _)) (D.word (mapWord _ _ _)) at h2
  rw [mapWord_evalAt_pencilMap₁, mapWord_evalAt_pencilTorusWord] at h1 h2
  rw [map_one] at h1
  have h3 := h2.inv
  rw [inv_one] at h3
  have h4 := τ.unit_mul_unit h2 h3
  rw [one_mul, mul_inv_cancel, unit_self] at h4
  have h5 := unit_eq_zpow_neg hτ hpz (y ()) h3
  have h6 : Units.map (TorusFunctions.evalAt y : TorusFunctions Unit →* ℂ) pencilCoord = y () :=
    Units.ext (TorusFunctions.evalAt_coord y ())
  have h7 := congrArg Units.val (h1.trans ((eq_inv_of_mul_eq_one_left h4).trans
    ((congrArg _ h5).trans (by rw [zpow_neg, inv_inv, ← h6, ← map_zpow]))))
  rw [map_sub, sub_eq_zero]
  exact h7

variable [Algebra.FinitePresentation ℂ H] {Z : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom} {E : C.toTwoChartCurve.Disc} {i : ι}
  {M : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}

/-- The base of a glued bundle. -/
def gluedBase {R : Type} [CommRing R] [Algebra ℂ R]
    (g : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A)) :
    Bun.toBase.obj (gluedBundle C g) ≅ (Spec (.of R)).asOver (Spec (.of ℂ)) :=
  Iso.refl _

/-- Multiples by functions on the base of a glued bundle. -/
theorem functionEquiv_smul {R : Type} [CommRing R] [Algebra ℂ R]
    (g : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A)) (r : R) (x : Γ(M.obj (gluedBundle C g), ⊤)) :
    functionEquiv (gluedBase g) r • x = paramSmul r x := by
  refine congrArg (· • x) ?_
  exact ConcreteCategory.congr_hom (Scheme.Γ.map_id (Opposite.op (Spec (.of R))))
    ((Scheme.ΓSpecIso (.of R)).inv r)

/-- **The degree of a line bundle on the projective line** is the negative of its exponent. -/
theorem HasLineExponent.hasLineDegree (h : HasLineExponent D E i M n) {p z : C.toTwoChartCurve.A}
    (hpz : IsDualPair (fun _ : Unit => E.exp) () p z)
    {δ : Points ℂ H (TorusFunctions Unit ⊗[ℂ] C.toTwoChartCurve.A₁)}
    (h₀ : C.toTwoChartCurve.Carries 1 1 (paramMap H _ pencilMap₀ (D.word (pencilWord i p [])))
      (D.word (pencilTorusWord i p)))
    (h₁ : C.toTwoChartCurve.Carries 1 δ
      (paramMap H _ pencilMap₁ (D.word (pencilWord i p [(D.opp i, z)])))
      (D.word (pencilTorusWord i p))) :
    StackModule.HasLineDegree (gluedMap C _ h₀) (gluedMap C _ h₁) (gluedBase _) M (-n) := by
  obtain ⟨τ, e, he, hτ⟩ := h
  refine ⟨e _, e _, he.isGenerator _, he.isGenerator _, ?_⟩
  have a₀ : restrictSection M (gluedMap C _ h₀) (e _) = paramSmul 1 (e (pencilTorusWord i p)) := by
    refine (he.restrict_eq pencilMap₀ h₀).trans ?_
    rw [mapWord_pencilMap₀, unit_self]
    rfl
  have a₁ : restrictSection M (gluedMap C _ h₁) (e _) =
      paramSmul ((pencilCoord ^ n : (TorusFunctions Unit)ˣ) : TorusFunctions Unit)
        (e (pencilTorusWord i p)) := by
    refine (he.restrict_eq pencilMap₁ h₁).trans ?_
    rw [unit_pencilWord hτ hpz h₁]
    rfl
  refine a₀.trans (Eq.trans ?_ ((functionEquiv_smul _ _ _).trans (congrArg (paramSmul _) a₁)).symm)
  rw [← mul_paramSmul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

end Supplements
