import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmLaw

/-!
# Base change of formal `A`-modules in several variables

The base change `φ_* F` of a formal group law `F` in several variables along a ring map `φ`, and of
a formal `A`-module along a map of `A`-algebras.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open MvFormalGroup

variable {B R : Type*} [CommRing B] [CommRing R] {m : ℕ}

/-- `F(0, 0) = 0`. -/
theorem constantCoeff_law (F : MvFormalGroup B m) (i : Fin m) : constantCoeff (F.toFun i) = 0 := by
  have h := F.truncTotal_two i
  have h0 := congrArg (MvPolynomial.coeff 0) h
  rw [coeff_truncTotal _ (by simp), coeff_truncTotal _ (by simp), map_add, coeff_zero_X,
    coeff_zero_X, add_zero] at h0
  rwa [← coeff_zero_eq_constantCoeff_apply]

/-- The base change of a formal group law. -/
def mapLaw (F : MvFormalGroup B m) (φ : B →+* R) : MvFormalGroup R m where
  toFun i := MvPowerSeries.map φ (F.toFun i)
  truncTotal_two i := by
    have h := F.truncTotal_two i
    ext e
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with he
    · have he' := congrArg (MvPolynomial.coeff e) h
      rw [coeff_truncTotal _ he, coeff_truncTotal _ he] at he'
      rw [coeff_map, he', ← coeff_map, map_add, map_X, map_X]
    · rfl
  assoc := by
    have hF := constantCoeff_law F
    have hX (c : Fin 3) (j : Fin m) :
        constantCoeff (X (c, j) : MvPowerSeries (Fin 3 × Fin m) B) = 0 := constantCoeff_X _
    funext i
    have h := congrArg (MvPowerSeries.map φ) (congrFun F.assoc i)
    rw [map_subst₂ φ _ (constantCoeff_subst₂ hF (hX 0) (hX 1)) (hX 2),
      map_subst₂ φ _ (hX 0) (constantCoeff_subst₂ hF (hX 1) (hX 2))] at h
    simp only [map_subst₂ φ _ (hX _) (hX _), map_X] at h
    exact h

/-- The base change of a formal `A`-module. -/
def mapModule {A : Type*} [CommRing A] [Algebra A B] [Algebra A R] (M : MvFormalAModule A B m)
    (φ : B →ₐ[A] R) : MvFormalAModule A R m :=
  have hF := constantCoeff_law M.law
  have hg := M.constantCoeff_smul
  have hX (c : Fin 2) (j : Fin m) :
      constantCoeff (X (c, j) : MvPowerSeries (Fin 2 × Fin m) B) = 0 := constantCoeff_X _
  have hs (c : Fin 2) := hasSubst_of_constantCoeff_zero (hX c)
  { law := mapLaw M.law φ
    comm := ⟨by
      funext i
      have h := congrArg (MvPowerSeries.map (φ : B →+* R)) (congrFun M.comm.comm i)
      rw [map_subst₂ _ _ (hX 1) (hX 0)] at h
      simp only [map_X] at h
      exact h⟩
    smul := fun a i ↦ MvPowerSeries.map (φ : B →+* R) (M.smul a i)
    constantCoeff_smul := fun a i ↦ by rw [constantCoeff_map, hg, map_zero]
    smul_map_add := fun a ↦ by
      funext i
      have h0 (c : Fin 2) (j : Fin m) : constantCoeff
          ((M.smul a j).subst fun k ↦ (X (c, k) : MvPowerSeries (Fin 2 × Fin m) B)) = 0 :=
        constantCoeff_subst_eq_zero (hs c) (hX c) (hg a j)
      have h := congrArg (MvPowerSeries.map (φ : B →+* R)) (congrFun (M.smul_map_add a) i)
      rw [map_subst₂ _ _ (h0 0) (h0 1), map_subst (hasSubst_of_constantCoeff_zero hF)] at h
      simp only [map_subst (hs _), map_X] at h
      exact h
    smul_add := fun a b ↦ by
      funext i
      rw [M.smul_add, map_subst₂ _ _ (hg a) (hg b)]
      rfl
    smul_mul := fun a b ↦ by
      funext i
      rw [M.smul_mul, map_subst (hasSubst_of_constantCoeff_zero (hg b))]
    smul_one := by
      funext i
      rw [M.smul_one, map_X]
    coeff_smul := fun a i j ↦ by
      rw [coeff_map, M.coeff_smul, apply_ite (φ : B →+* R), map_zero]
      exact if_congr Iff.rfl (φ.commutes a) rfl }

end ComplementaryLemmas.FunctionalEquation
