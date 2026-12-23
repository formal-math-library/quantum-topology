import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Character
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.GLTwoSplitting
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Rational
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Valuation

/-!
# Kottwitz's homomorphism for `GL₂`

It is the valuation of the determinant: this is a homomorphism with the required values, and the
only one.
-/

open CategoryTheory HopfAlgebra

noncomputable section

namespace ComplementaryLemmas.Kottwitz.GLTwo

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (A : Type) [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] {L : Type} [Field L] [Algebra A L] [IsFractionRing A L] [Algebra F L]
  [Algebra L Ω] [IsScalarTower F L Ω]

/-- The valuation of the determinant is Kottwitz's homomorphism for `GL₂`. -/
theorem isKottwitzHom_det [Infinite Ω] : (splitting F Ω).IsKottwitzHom A
    fun g : (group F).obj (.of F L) => (valuation A L (det F _ g)).toAdd • generator F Ω :=
  isKottwitzHom_character (splitting F Ω) (det F) (det_map F) _ (det_cocharacterValue F Ω) A
    (valuation A L) (fun _ _ _ _ hϖ h => valuation_eq hϖ h)
    (LinearMap.toSpanSingleton ℤ _ (generator F Ω)) fun y => (cocharacterImage_eq F Ω y).symm

section Unique

variable {A} {κ : (group F).obj (.of F L) → (splitting F Ω).FundamentalCoinvariants}
  (hκ : (splitting F Ω).IsKottwitzHom A κ)

include hκ

/-- Kottwitz's homomorphism is zero on transvections, which are commutators. -/
theorem map_transvection {i j : Fin 2} (hij : i ≠ j) (c : L) : κ (transvectionUnit hij c) = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hinj := IsFractionRing.injective A L
  have h0 : algebraMap A L ϖ ≠ 0 := fun e => hϖ.ne_zero (hinj (e.trans (map_zero _).symm))
  have h1 : algebraMap A L ϖ - 1 ≠ 0 := fun e =>
    hϖ.not_isUnit ((hinj ((sub_eq_zero.1 e).trans (map_one _).symm)) ▸ isUnit_one)
  let τ : Lˣ := Units.mk0 _ h0
  let d : (Matrix (Fin 2) (Fin 2) L)ˣ := diagonalUnit (Function.update 1 i τ)
  let e : L := c / (algebraMap A L ϖ - 1)
  have hd : d * transvectionUnit hij e = transvectionUnit hij c * transvectionUnit hij e * d := by
    have he : algebraMap A L ϖ * e = c + e := by
      simp only [e]
      field_simp
      ring
    refine Units.ext ?_
    have hT : (transvectionUnit hij c * transvectionUnit hij e).1 =
        Matrix.transvection i j (algebraMap A L ϖ * e) := by
      rw [he]
      exact Matrix.transvection_mul_transvection_same _ _ hij _ _
    rw [Units.val_mul, Units.val_mul, hT]
    let D : Fin 2 → L := fun l => ((Function.update 1 i τ : Fin 2 → Lˣ) l : L)
    change Matrix.diagonal D * Matrix.transvection i j e =
      Matrix.transvection i j (algebraMap A L ϖ * e) * Matrix.diagonal D
    have hi : D i = algebraMap A L ϖ := by
      simp only [D, Function.update_self, τ, Units.val_mk0]
    have hj : D j = 1 := by
      simp only [D, Function.update_of_ne hij.symm, Pi.one_apply, Units.val_one]
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transvection, Matrix.transvection,
      Matrix.add_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    by_cases h : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h
      simp [hi, hj, hij]
    · rw [if_neg h, if_neg h, add_zero, Matrix.one_apply]
      split
      · next h => rw [h, mul_comm]
      · rw [mul_zero, zero_mul]
  have h2 := congrArg κ hd
  have h3 := (hκ.map_mul d (transvectionUnit hij e)).symm.trans (h2.trans ((hκ.map_mul _ _).trans
    (congrArg (· + κ d) (hκ.map_mul _ _))))
  rw [add_comm, add_left_inj, eq_comm, add_eq_right] at h3
  exact h3

/-- Kottwitz's homomorphism on diagonal matrices. -/
theorem map_diagonal (d : Fin 2 → Lˣ) : κ (diagonalUnit d) =
    (valuation A L (d 0 * d 1)).toAdd • generator F Ω := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hval (i : Fin 2) (z : Lˣ) : κ (diagonalUnit (Pi.mulSingle i z)) =
      (valuation A L z).toAdd • generator F Ω := by
    obtain ⟨n, u, hz⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := L) hϖ z.ne_zero
    have h := map_cocharacter hκ
      (fun R _ _ _ _ => diagonalUnit.comp (MonoidHom.mulSingle (fun _ : Fin 2 => Rˣ) i))
      (fun R S _ _ _ _ _ _ _ _ φ x => map_diagonalUnit φ i x)
      (y := if i = 0 then (1, 0) else (0, 1)) ?_ hϖ hz
    · rw [valuation_eq hϖ hz]
      refine h.trans (congrArg _ ((cocharacterImage_eq F Ω _).trans ?_))
      split <;> simp
    · refine ⟨1, fun z => ?_⟩
      rw [one_mul, inv_one, mul_one]
      refine Units.ext (Eq.trans ?_ (cocharacterValue_apply F Ω _ z).symm)
      refine congrArg Matrix.diagonal (funext fun j => ?_)
      fin_cases i <;> fin_cases j <;> simp
  have hd : d = Pi.mulSingle 0 (d 0) * Pi.mulSingle 1 (d 1) := by
    ext i
    fin_cases i <;> simp
  rw [hd, map_mul]
  refine (hκ.map_mul _ _).trans ?_
  rw [hval, hval, ← add_smul, ← toAdd_mul, ← map_mul, ← hd]

/-- **Kottwitz's homomorphism for `GL₂` is the valuation of the determinant.** -/
theorem eq_valuation_det (g : (group F).obj (.of F L)) :
    κ g = (valuation A L (det F _ g)).toAdd • generator F Ω := by
  suffices h : ∀ M : Matrix (Fin 2) (Fin 2) L, M.det ≠ 0 → ∀ g : (Matrix (Fin 2) (Fin 2) L)ˣ,
      g.1 = M → κ g = (valuation A L (Units.map Matrix.detMonoidHom g)).toAdd • generator F Ω from
    h _ (Matrix.det_ne_zero_of_right_inverse (Units.mul_inv g)) g rfl
  intro M hM
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun M => ∀ g :
    (Matrix (Fin 2) (Fin 2) L)ˣ, g.1 = M → κ g =
      (valuation A L (Units.map Matrix.detMonoidHom g)).toAdd • generator F Ω) M hM ?_ ?_ ?_
  · intro D hD g hg
    have hD' (i) : D i ≠ 0 := fun h => hD (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h)
    obtain rfl : g = diagonalUnit fun i => Units.mk0 (D i) (hD' i) := Units.ext hg
    rw [map_diagonal hκ]
    refine congrArg (fun z => (valuation A L z).toAdd • generator F Ω) (Units.ext ?_)
    refine Eq.trans ?_ (Matrix.det_diagonal (d := D)).symm
    exact (Fin.prod_univ_two D).symm
  · intro t g hg
    obtain rfl : g = transvectionUnit t.hij t.c := Units.ext hg
    have h : Units.map Matrix.detMonoidHom (transvectionUnit t.hij t.c) = 1 :=
      Units.ext (Matrix.det_transvection_of_ne _ _ t.hij t.c)
    rw [map_transvection hκ, h, map_one, toAdd_one, zero_smul]
  · intro M N hM hN h1 h2 g hg
    let m := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM
    let n := Matrix.GeneralLinearGroup.mkOfDetNeZero N hN
    obtain rfl : g = m * n := Units.ext hg
    refine (hκ.map_mul m n).trans ?_
    rw [h1 m rfl, h2 n rfl, ← add_smul, ← toAdd_mul, ← map_mul, ← map_mul]

end Unique

end ComplementaryLemmas.Kottwitz.GLTwo
