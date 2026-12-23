import Canon.AlgebraicTopology.EllipticCohomology.TMF
import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent.Cohomology
import Canon.AlgebraicGeometry.Stack.FormalGroups
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

noncomputable section

universe w' w v u

open CategoryTheory Limits Opposite TopPair MvPolynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- The strict change of variables `x = x' + r`, `y = y' + s x' + t`, i.e. `(u, r, s, t)` with
`u = 1`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (prose).
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
def strictChange (r s t : R) : VariableChange R := ⟨1, r, s, t⟩

/-- The target `C • W` of the arrow `(W, C)` of the Weierstrass groupoid.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (prose).
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
def strictAct (C : VariableChange R) (W : WeierstrassCurve R) : WeierstrassCurve R := C • W

/-- The Weierstrass curve with coefficients `(a₁, a₂, a₃, a₄, a₆) = (a 0, …, a 4)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (prose).
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
def ofCoeffs (a : Fin 5 → R) : WeierstrassCurve R := ⟨a 0, a 1, a 2, a 3, a 4⟩

/-- The map `A = ℤ[a₁, a₂, a₃, a₄, a₆] → R` classifying the Weierstrass curve `W` over `R`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (prose).
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
def classify (W : WeierstrassCurve R) : MvPolynomial (Fin 5) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

/-- The map `Γ = A[r, s, t] → R` classifying `(W, C)`; only `C.r, C.s, C.t` enter (`C` strict).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (prose).
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
def classifyArrow (W : WeierstrassCurve R) (C : VariableChange R) :
    MvPolynomial (Fin 5 ⊕ Fin 3) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆] ![C.r, C.s, C.t])

set_option quotPrecheck false in
/-- The universal arrow `(W, C)` over `Γ`. -/
local notation "WΓ" => ofCoeffs fun i => (X (Sum.inl i) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ)
set_option quotPrecheck false in
local notation "CΓ" => strictChange (X (Sum.inr 0) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ)
  (X (Sum.inr 1)) (X (Sum.inr 2))
set_option quotPrecheck false in
/-- The universal composable pair `(W, C₁, C₂)` over `Γ ⊗_A Γ`. -/
local notation "WT" => ofCoeffs fun i => (X (Sum.inl i) : MvPolynomial (Fin 5 ⊕ Fin 3 ⊕ Fin 3) ℤ)
set_option quotPrecheck false in
local notation "CT" j:max =>
  strictChange (X (Sum.inr (j 0)) : MvPolynomial (Fin 5 ⊕ Fin 3 ⊕ Fin 3) ℤ)
    (X (Sum.inr (j 1))) (X (Sum.inr (j 2)))
set_option quotPrecheck false in
local notation "ηl" => CommRingCat.ofHom (classify WΓ)
set_option quotPrecheck false in
local notation "ιL" => CommRingCat.ofHom (classifyArrow WT (CT Sum.inl))
set_option quotPrecheck false in
local notation "ιR" => CommRingCat.ofHom (classifyArrow (strictAct (CT Sum.inl) WT) (CT Sum.inr))
set_option quotPrecheck false in
/-- The map `Γ ⊗_A Γ → R` out of the pushout, for `F, G : Γ → R`. -/
local notation "descT" F:max G:max => CommRingCat.ofHom (eval₂Hom (Int.castRingHom _)
  (Sum.elim (fun i => CommRingCat.Hom.hom F (X (Sum.inl i)))
    (Sum.elim (fun j => CommRingCat.Hom.hom F (X (Sum.inr j)))
      fun j => CommRingCat.Hom.hom G (X (Sum.inr j)))))

/-- Two maps out of a polynomial ring over `ℤ` are equal if they agree on the variables. -/
private theorem hom_ext_X {σ : Type} {S : CommRingCat.{0}}
    {F G : CommRingCat.of (MvPolynomial σ ℤ) ⟶ S} (h : ∀ i, F.hom (X i) = G.hom (X i)) : F = G :=
  CommRingCat.hom_ext (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) h)

set_option quotPrecheck false in
local notation "Γ₀" => CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 3) ℤ)
set_option quotPrecheck false in
local notation "εΓ" =>
  CommRingCat.ofHom (classifyArrow (ofCoeffs (X : Fin 5 → MvPolynomial (Fin 5) ℤ)) 1)
set_option quotPrecheck false in
local notation "cΓ" => CommRingCat.ofHom (classifyArrow (strictAct CΓ WΓ) (CΓ)⁻¹)
set_option quotPrecheck false in
local notation "ΔΓ" => CommRingCat.ofHom (classifyArrow WT ((CT Sum.inr) * CT Sum.inl))

attribute [local simp] classifyArrow ofCoeffs classify strictAct strictChange variableChange_def
  VariableChange.one_def VariableChange.mul_def VariableChange.inv_def

private theorem counit_left_aux : ΔΓ ≫ descT (εΓ ≫ ηl) (𝟙 Γ₀) = 𝟙 Γ₀ :=
  hom_ext_X fun i => by rcases i with i | i <;> fin_cases i <;> simp

private theorem counit_right_aux :
    ΔΓ ≫ descT (𝟙 Γ₀) (εΓ ≫ CommRingCat.ofHom (classify (strictAct CΓ WΓ))) = 𝟙 Γ₀ :=
  hom_ext_X fun i => by rcases i with i | i <;> fin_cases i <;> simp

private theorem antipode_left_aux :
    ΔΓ ≫ descT cΓ (𝟙 Γ₀) = εΓ ≫ CommRingCat.ofHom (classify (strictAct CΓ WΓ)) :=
  hom_ext_X fun i => by
    rcases i with i | i <;> fin_cases i <;> simp
    ring

private theorem antipode_right_aux : ΔΓ ≫ descT (𝟙 Γ₀) cΓ = εΓ ≫ ηl :=
  hom_ext_X fun i => by
    rcases i with i | i <;> fin_cases i <;> simp
    ring

private theorem coassoc_aux {S : CommRingCat.{0}} (f g h : Γ₀ ⟶ S) :
    ΔΓ ≫ descT (ΔΓ ≫ descT f g) h = ΔΓ ≫ descT f (ΔΓ ≫ descT g h) :=
  hom_ext_X fun i => by rcases i with i | i <;> fin_cases i <;> simp <;> ring

/-- Bauer's grading of the Weierstrass Hopf algebroid: the weight of the generators
`a₁, a₂, a₃, a₄, a₆` of `A` is `2, 4, 6, 8, 12` (`|aᵢ| = 2i`) and that of `r, s, t` is `4, 2, 6`.
It records the `u`-action (`u` of weight `2`): `ηL`, `ηR`, `ε`, `c` and `Δ` send each generator
to a weighted-homogeneous polynomial of the generator's weight (on `Γ ⊗_A Γ`, `r', s', t'` have
the weights of `r, s, t`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (prose).
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
def bauerWeight : Fin 5 ⊕ Fin 3 → ℕ := Sum.elim ![2, 4, 6, 8, 12] ![4, 2, 6]

/-- The Weierstrass curve Hopf algebroid `(A, Γ)`, `A = ℤ[a₁, a₂, a₃, a₄, a₆]`, `Γ = A[r, s, t]`:
`ηL` classifies the source `W`, `ηR` the target `C • W`, `ε` the identity `C = 1`, `c` the
inverse `(C • W, C⁻¹)`, and `Δ` the composite `(W, C₂ * C₁)` of `(W, C₁)` and `(C₁ • W, C₂)`.
Ungraded, it presents Weierstrass curves up to strict isomorphism (`u = 1`: curves with a chosen
invariant differential). Only together with Bauer's grading `bauerWeight` (the `u`-action) does
it present the moduli stack of Weierstrass curves.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (prose).
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
def hopfAlgebroid : HopfAlgebroid (CommRingCat.of (MvPolynomial (Fin 5) ℤ)) :=
  have P : IsPushout (CommRingCat.ofHom (classify (strictAct CΓ WΓ))) ηl ιL ιR :=
    IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
      (hom_ext_X fun i => by fin_cases i <;> simp)
      (fun s => descT s.inl s.inr)
      (fun s => hom_ext_X fun i => by rcases i with i | i <;> fin_cases i <;> simp)
      (fun s => by
        apply CommRingCat.hom_ext
        refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => ?_
        rcases i with i | i
        · have h := congrArg (fun φ => φ.hom (X i)) s.condition
          fin_cases i <;> simp only [Fin.isValue, strictChange, ofCoeffs, strictAct,
            variableChange_def, classify, inv_one, Units.val_one, one_mul, one_pow,
            CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, comp_eval₂Hom, Fin.zero_eta,
            eval₂Hom_X', Matrix.cons_val_zero, map_add, map_mul, map_ofNat, classifyArrow,
            coe_eval₂Hom, Sum.elim_inl, eval₂_add, eval₂_X, eval₂_mul, eval₂_ofNat, Sum.elim_inr,
            Fin.mk_one, Matrix.cons_val_one, map_sub, map_pow, eval₂_sub, eval₂_pow,
            Fin.reduceFinMk, Matrix.cons_val] at h ⊢ <;> exact h
        · fin_cases i <;> simp only [Fin.isValue, strictChange, ofCoeffs, strictAct, classifyArrow,
            CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, comp_eval₂Hom, coe_eval₂Hom,
            Fin.zero_eta, eval₂Hom_X', Sum.elim_inr, Matrix.cons_val_zero, eval₂_X, Fin.mk_one,
            Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val])
      (fun s m h₁ h₂ => by
        apply CommRingCat.hom_ext
        refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => ?_
        rcases i with i | i | i
        · have h := congrArg (fun φ => φ.hom (X (Sum.inl i))) h₁
          fin_cases i <;> simpa only [Fin.isValue, ofCoeffs, Fin.zero_eta,
            ConcreteCategory.hom_ofHom, eval₂Hom_X', Sum.elim_inl, classifyArrow,
            CommRingCat.hom_comp, comp_eval₂Hom, Matrix.cons_val_zero, Fin.mk_one,
            Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] using h
        · have h := congrArg (fun φ => φ.hom (X (Sum.inr i))) h₁
          fin_cases i <;> simpa only [Fin.isValue, strictChange, Fin.zero_eta,
            ConcreteCategory.hom_ofHom, eval₂Hom_X', Sum.elim_inr, Sum.elim_inl, classifyArrow,
            CommRingCat.hom_comp, comp_eval₂Hom, Matrix.cons_val_zero, Fin.mk_one,
            Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] using h
        · have h := congrArg (fun φ => φ.hom (X (Sum.inr i))) h₂
          fin_cases i <;> simpa only [Fin.isValue, strictChange, Fin.zero_eta,
            ConcreteCategory.hom_ofHom, eval₂Hom_X', Sum.elim_inr, classifyArrow,
            CommRingCat.hom_comp, comp_eval₂Hom, Matrix.cons_val_zero, Fin.mk_one,
            Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] using h))
  have hd : ∀ (S : CommRingCat.{0}) (F G : CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) ⟶ S)
      (w : CommRingCat.ofHom (classify (strictAct CΓ WΓ)) ≫ F = ηl ≫ G), P.desc F G w = descT F G :=
    fun S F G w =>
    P.hom_ext ((P.inl_desc F G w).trans <|
      hom_ext_X fun i => by rcases i with i | i <;> fin_cases i <;> simp) (by
      rw [P.inr_desc]
      apply CommRingCat.hom_ext
      refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => ?_
      rcases i with i | i
      · have h := congrArg (fun φ => φ.hom (X i)) w
        fin_cases i <;> simp only [classify, strictAct, strictChange, Fin.isValue, ofCoeffs,
          variableChange_def, inv_one, Units.val_one, one_mul, one_pow, CommRingCat.hom_comp,
          ConcreteCategory.hom_ofHom, comp_eval₂Hom, Fin.zero_eta, eval₂Hom_X',
          Matrix.cons_val_zero, map_add, map_mul, map_ofNat, classifyArrow, coe_eval₂Hom,
          Sum.elim_inl, eval₂_add, eval₂_X, eval₂_mul, eval₂_ofNat, Sum.elim_inr, Fin.mk_one,
          Matrix.cons_val_one, map_sub, map_pow, eval₂_sub, eval₂_pow, Fin.reduceFinMk,
          Matrix.cons_val] at h ⊢ <;> exact h.symm
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, classifyArrow, strictAct,
          strictChange, ofCoeffs, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, comp_eval₂Hom,
          coe_eval₂Hom, eval₂Hom_X', Sum.elim_inr, Matrix.cons_val_zero, eval₂_X, Fin.mk_one,
          Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val])
  have classify_comp : ∀ {S σ : Type} [CommRing S] (φ : MvPolynomial σ ℤ →+* S)
      (W : WeierstrassCurve (MvPolynomial σ ℤ)), φ.comp (classify W) = classify (W.map φ) :=
    fun φ W => MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      fin_cases i <;> simp only [classify, comp_eval₂Hom, Fin.zero_eta, Fin.isValue, eval₂Hom_X',
        Matrix.cons_val_zero, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, Fin.mk_one,
        Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
  { Λ := CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 3) ℤ)
    ηL := ηl
    ηR := CommRingCat.ofHom (classify (strictAct CΓ WΓ))
    ε := CommRingCat.ofHom (classifyArrow (ofCoeffs X) 1)
    c := CommRingCat.ofHom (classifyArrow (strictAct CΓ WΓ) (CΓ)⁻¹)
    T := CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 3 ⊕ Fin 3) ℤ)
    inl := ιL
    inr := ιR
    isPushout := P
    Δ := CommRingCat.ofHom (classifyArrow WT ((CT Sum.inr) * CT Sum.inl))
    ηL_ε := hom_ext_X fun i => by fin_cases i <;> simp
    ηR_ε := hom_ext_X fun i => by fin_cases i <;> simp
    ηL_c := by
      apply CommRingCat.hom_ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
        fin_cases i <;> simp only [classifyArrow, Fin.isValue, ofCoeffs, classify, comp_eval₂Hom,
          coe_eval₂Hom, Fin.zero_eta, eval₂Hom_X', Matrix.cons_val_zero, eval₂_X, Sum.elim_inl,
          Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
    ηR_c := by
      apply CommRingCat.hom_ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      simp only [classify_comp, strictAct, ← map_variableChange]
      have h₁ : (WΓ).map (classifyArrow (CΓ • WΓ) (CΓ)⁻¹) = CΓ • WΓ := by
        ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, ofCoeffs, classifyArrow,
          eval₂Hom_X', Sum.elim_inl, Matrix.cons_val]
      have h₂ : (CΓ).map (classifyArrow (CΓ • WΓ) (CΓ)⁻¹) = (CΓ)⁻¹ := by
        ext
        · simp only [strictChange, Fin.isValue, VariableChange.inv_def, inv_one, Units.val_one,
          one_pow, mul_one, VariableChange.map_u, map_one]
        all_goals simp only [VariableChange.map_r, VariableChange.map_s, VariableChange.map_t,
          strictChange, classifyArrow, eval₂Hom_X', Sum.elim_inr, Matrix.cons_val]
      rw [h₁, h₂, inv_smul_smul]
    ηL_Δ := hom_ext_X fun i => by fin_cases i <;> simp
    ηR_Δ := by
      apply CommRingCat.hom_ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      simp only [classify_comp, strictAct, ← map_variableChange]
      have h₁ : (WΓ).map (classifyArrow WT ((CT Sum.inr) * CT Sum.inl)) = WT := by
        ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, ofCoeffs, classifyArrow,
          eval₂Hom_X', Sum.elim_inl, Matrix.cons_val]
      have h₂ : (CΓ).map (classifyArrow WT ((CT Sum.inr) * CT Sum.inl)) =
          (CT Sum.inr) * CT Sum.inl := by
        ext
        · simp only [strictChange, Fin.isValue, VariableChange.mul_def, mul_one, Units.val_one,
          one_pow, one_mul, VariableChange.map_u, map_one]
        all_goals simp only [VariableChange.map_r, VariableChange.map_s, VariableChange.map_t,
          strictChange, classifyArrow, eval₂Hom_X', Sum.elim_inr, Matrix.cons_val]
      have h₃ : (WΓ).map (classifyArrow ((CT Sum.inl) • WT) (CT Sum.inr)) =
          (CT Sum.inl) • WT := by
        ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, ofCoeffs, classifyArrow,
          eval₂Hom_X', Sum.elim_inl, Matrix.cons_val]
      have h₄ : (CΓ).map (classifyArrow ((CT Sum.inl) • WT) (CT Sum.inr)) = CT Sum.inr := by
        ext
        · simp only [strictChange, Fin.isValue, VariableChange.map_u, map_one, Units.val_one]
        all_goals simp only [VariableChange.map_r, VariableChange.map_s, VariableChange.map_t,
          strictChange, classifyArrow, eval₂Hom_X', Sum.elim_inr, Matrix.cons_val]
      rw [h₁, h₂, h₃, h₄, mul_smul]
    counit_left := by
      simp only [hd]
      exact counit_left_aux
    counit_right := by
      simp only [hd]
      exact counit_right_aux
    antipode_left := by
      simp only [hd]
      exact antipode_left_aux
    antipode_right := by
      simp only [hd]
      exact antipode_right_aux
    coassoc := fun S f g h _ _ => by
      simp only [hd]
      exact coassoc_aux f g h }

end WeierstrassCurve

namespace EInfinityModel

variable (M : EInfinityModel.{u})

/-- The underlying multiplicative theory `Ho(C) → CAlg(hSp)` of the E∞-model, descended along
the localisation (equivalences are the maps inverted by `forget`).
See more: Behrens, Topological automorphic forms, p. 13, prose.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.2, unnumbered.
Catalogue: ht-def-connective-topological-modular-forms-tmf. -/
def forgetLocalized : M.W.Localization ⥤ MultiplicativeCohomologyTheory.{u} :=
  Localization.lift (W := M.W) M.forget (fun _ _ _ hf => hf) M.W.Q

/-- The homotopy group `π_n X = X^{-n}(∗)` of an E∞-ring `X`, functorial in `Ho(C)`.
See more: Behrens, Topological automorphic forms, p. 13, prose.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.2, unnumbered.
Catalogue: ht-def-connective-topological-modular-forms-tmf. -/
def homotopyGroup (n : ℤ) : M.W.Localization ⥤ AddCommGrpCat.{u} where
  obj X := ((M.forgetLocalized.obj X).A (-n)).obj (op (incl.obj (TopCat.of PUnit)))
  map f := ((M.forgetLocalized.map f).toHom.τ (-n)).app _
  map_id X := by rw [CategoryTheory.Functor.map_id]; rfl
  map_comp f g := by rw [CategoryTheory.Functor.map_comp]; rfl

/-- A connective cover `τ≥0 X → X`: `π_n(τ≥0 X) = 0` for `n < 0`, and `π_n` is an isomorphism
for `n ≥ 0`.
See more: Behrens, Topological automorphic forms, p. 13, prose.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.2, unnumbered.
Catalogue: ht-def-connective-topological-modular-forms-tmf. -/
structure ConnectiveCover (X : M.W.Localization) where
  /-- The object `τ≥0 X`. -/
  obj : M.W.Localization
  /-- The map `τ≥0 X → X`. -/
  map : obj ⟶ X
  isZero (n : ℤ) : n < 0 → IsZero ((M.homotopyGroup n).obj obj)
  isIso (n : ℤ) : 0 ≤ n → IsIso ((M.homotopyGroup n).map map)

/-- Connective topological modular forms `tmf := τ≥0 Tmf`, for `Tmf` the non-connective spectrum
(`ht-def-tmf-non-connective-topological-modular-forms`, defined downstream; here a parameter).
See more: Behrens, Topological automorphic forms, p. 13, prose.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.2, unnumbered.
Catalogue: ht-def-connective-topological-modular-forms-tmf. -/
abbrev ConnectiveTMF (Tmf : M.W.Localization) : Type _ := M.ConnectiveCover Tmf

end EInfinityModel

namespace CategoryTheory

/-- A spectral sequence `E₂^{p,q} ⟹ H_{-(p+q)}` (Adams grading `E₂^{s,t} = E₂^{s,-t} ⟹ H_{t-s}`).
It is Mathlib's `E₂` cohomological spectral sequence with `E₂`-term `E₂`, zero for `p < 0`. Each
`H_n` has a decreasing filtration `F^s`, `F^0 = H_n`, `⋂ F^s = 0`, complete
(`H_n ≅ lim_s H_n / F^s`). At each spot the differentials vanish from a chosen page `r₀` on, and
a chosen isomorphism identifies `E_{r₀}^{s, -n-s}` with `F^s H_n / F^{s+1} H_n` (strong
convergence). `E₂` and the abutment may live in different universes.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (displayed spectral
sequence and surrounding prose).
Catalogue: ht-con-descent-spectral-sequence-for-tmf. -/
structure ConvergentSpectralSequence (E₂ : ℤ → ℤ → AddCommGrpCat.{v}) (H : ℤ → AddCommGrpCat.{u})
    where
  /-- The spectral sequence. -/
  E : E₂CohomologicalSpectralSequence AddCommGrpCat.{v}
  e₂Iso (p q : ℤ) : (E.page 2).X (p, q) ≅ E₂ p q
  isZero (p q : ℤ) : p < 0 → IsZero ((E.page 2).X (p, q))
  /-- The filtration `F^s H_n`. -/
  F (n : ℤ) : ℕ → AddSubgroup (H n)
  F_zero (n : ℤ) : F n 0 = ⊤
  F_succ_le (n : ℤ) (s : ℕ) : F n (s + 1) ≤ F n s
  iInf_F (n : ℤ) : ⨅ s, F n s = ⊥
  /-- Completeness: a compatible family `x_s mod F^s` (`x_{s+1} ≡ x_s mod F^s`) lifts to `H_n`;
  with `iInf_F`, `H_n → lim_s H_n / F^s H_n` is bijective. -/
  complete (n : ℤ) (x : ℕ → H n) : (∀ s, x (s + 1) - x s ∈ F n s) → ∃ y, ∀ s, y - x s ∈ F n s
  /-- The page from which the differentials at `(s, -n-s)` vanish. -/
  r₀ (n : ℤ) (s : ℕ) : ℤ
  two_le_r₀ (n : ℤ) (s : ℕ) : 2 ≤ r₀ n s
  d_from_eq_zero (n : ℤ) (s : ℕ) (r : ℤ) (hr : r₀ n s ≤ r) (pq : ℤ × ℤ) :
    (E.page r ((two_le_r₀ n s).trans hr)).d (s, -n - s) pq = 0
  d_to_eq_zero (n : ℤ) (s : ℕ) (r : ℤ) (hr : r₀ n s ≤ r) (pq : ℤ × ℤ) :
    (E.page r ((two_le_r₀ n s).trans hr)).d pq (s, -n - s) = 0
  /-- The identification `F^s H_n / F^{s+1} H_n ≅ E_∞^{s,-n-s} = E_{r₀}^{s,-n-s}`. -/
  eInftyIso (n : ℤ) (s : ℕ) : (F n s ⧸ (F n (s + 1)).addSubgroupOf (F n s)) ≃+
    (E.page (r₀ n s) (two_le_r₀ n s)).X (s, -n - s)

/-- The `E₂`-term `E₂^{s,2k} = H^s(ω^{⊗k})`, `E₂^{s,t} = 0` for `t` odd, in `(p, q) = (s, -t)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (displayed spectral
sequence and surrounding prose).
Catalogue: ht-con-elliptic-spectral-sequence. -/
def descentE₂ (H : ℤ → ℤ → AddCommGrpCat.{u}) (p q : ℤ) : AddCommGrpCat.{u} :=
  if q % 2 = 0 then H p (-q / 2) else AddCommGrpCat.of PUnit

end CategoryTheory

namespace EInfinityModel

variable (M : EInfinityModel.{u})

open AlgebraicGeometry.EllipticCurve in
/-- The elliptic spectral sequence `H^s(M_ell; ω^{⊗k}) ⟹ π_{2k-s}(TMF)`. Its `E₂`-term is
Mathlib's sheaf cohomology `Sheaf.H` on the étale site `etaleTopology` of `M_ell`, of a family
`ω k` of abelian sheaves standing for `ω^{⊗k}` (zero for `s < 0`). Its edge map
`π_{2k} TMF → H^0(M_ell; ω^{⊗k})` is the edge homomorphism.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (displayed spectral
sequence and surrounding prose).
Catalogue: ht-con-elliptic-spectral-sequence. -/
abbrev EllipticSpectralSequence {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P}
    {O : HomotopyPresheaf P μ} (L : O.Lift M) [M.constLocalized.IsLeftAdjoint]
    (ω : ℤ → Sheaf etaleTopology.{u} AddCommGrpCat.{w}) [HasSheafify etaleTopology.{u}
    AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf etaleTopology.{u} AddCommGrpCat.{w})] : Type _ :=
  ConvergentSpectralSequence
    (descentE₂ fun s k =>
      if 0 ≤ s then AddCommGrpCat.of (Sheaf.H (ω k) s.toNat) else AddCommGrpCat.of PUnit)
    fun n => (M.homotopyGroup n).obj L.periodicTMF

/-- A spectral sequence `H^s(ω^{⊗k}) ⟹ π_{2k-s}(X)`, with any groups `H s k` in the place of
`H^s(ω^{⊗k})`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (displayed spectral
sequence). -/
abbrev SheafSpectralSequence (X : M.W.Localization) (H : ℤ → ℤ → AddCommGrpCat.{v}) : Type _ :=
  ConvergentSpectralSequence (descentE₂ H) fun n => (M.homotopyGroup n).obj X

/-- The descent spectral sequence `H^s(M̄_ell; ω^{⊗k}) ⟹ π_{2k-s}(Tmf)` over the compactified
moduli stack, which is covered by the Weierstrass curves with `c₄` or `Δ` invertible. `Tmf` is a
parameter: that it consists of the global sections of the sheaf over `M̄_ell`, and that the spectral
sequence comes from that sheaf, is not part of this definition.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (displayed spectral
sequence).
Catalogue: ht-con-descent-spectral-sequence-for-tmf. -/
abbrev DescentSpectralSequence (Tmf : M.W.Localization) : Type _ :=
  M.SheafSpectralSequence Tmf
    (WeierstrassCurve.cohomology ![WeierstrassCurve.universal.c₄, WeierstrassCurve.universal.Δ])

/-- Bauer's spectral sequence `E₂^{s,t} = H^{s,t}(A, Γ) ⟹ π_{t-s}(tmf)`. The cohomology of the
Weierstrass curve Hopf algebroid `WeierstrassCurve.hopfAlgebroid`, with its grading, is that of the
stack of all Weierstrass curves: `H^{s,2k}(A, Γ) = H^s(ω^{⊗k})`, and `0` in odd internal degrees. As
above, `tmf` is a parameter, and the origin of the spectral sequence is not part of this definition.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered (prose).
Catalogue: ht-con-bauer-s-spectral-sequence-converging-to-tmf. -/
abbrev BauerSpectralSequence {Tmf : M.W.Localization} (tmf : M.ConnectiveTMF Tmf) : Type _ :=
  M.SheafSpectralSequence tmf.obj (WeierstrassCurve.cohomology fun _ : Fin 1 => 1)

end EInfinityModel
