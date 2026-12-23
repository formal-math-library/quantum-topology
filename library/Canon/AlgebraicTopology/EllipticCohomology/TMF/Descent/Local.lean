import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace WeierstrassCurve

variable {R S : Type} [CommRing R] [CommRing S] (free : Finset (Fin 5)) (p : ℕ) [Fact p.Prime]

set_option hygiene false in
local notation "ℤ₍ₚ₎" => Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- The coefficients `(a₁, a₂, a₃, a₄, a₆)` of `W`, indexed by `Fin 5`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def coeffs (W : WeierstrassCurve R) : Fin 5 → R := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

/-- `W` is in `free`-normal form: its coefficients outside `free` vanish.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def IsNormalForm (W : WeierstrassCurve R) : Prop := ∀ j ∉ free, W.coeffs j = 0

/-- The ring `B[r, s, t] / (coefficients of (1, r, s, t) • V outside free)` of strict changes of
`V` whose target is in `free`-normal form.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
abbrev StrictArrowRing (V : WeierstrassCurve R) : Type :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span (Set.range fun j : {j : Fin 5 // j ∉ free} =>
    (strictChange (X 0 : MvPolynomial (Fin 3) R) (X 1) (X 2) • V.map C).coeffs j.1)

/-- The base ring map `B → StrictArrowRing free V` (the source of the universal arrow).
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def strictArrowBase (V : WeierstrassCurve R) : R →+* StrictArrowRing free V :=
  (Ideal.Quotient.mk _).comp C

/-- The universal strict change `(1, r, s, t)` over `StrictArrowRing free V`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def strictArrowChange (V : WeierstrassCurve R) : VariableChange (StrictArrowRing free V) :=
  strictChange (Ideal.Quotient.mk _ (X 0)) (Ideal.Quotient.mk _ (X 1)) (Ideal.Quotient.mk _ (X 2))

/-- The map `StrictArrowRing free V → S` classifying `φ : B → S` with a strict change `D` such
that `D • V.map φ` is in `free`-normal form.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def strictArrowLift {V : WeierstrassCurve R} (φ : R →+* S) (D : VariableChange S) (hu : D.u = 1)
    (h : (D • V.map φ).IsNormalForm free) : StrictArrowRing free V →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom φ ![D.r, D.s, D.t]) fun a ha => by
    refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ ha)
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    have key : ∀ (e : MvPolynomial (Fin 3) R →+* S) (W : WeierstrassCurve _),
        e (W.coeffs j) = (W.map e).coeffs j := fun e W => by fin_cases j <;> rfl
    have hD : (strictChange (X 0 : MvPolynomial (Fin 3) R) (X 1) (X 2)).map
        (eval₂Hom φ ![D.r, D.s, D.t]) = D := by
      ext
      · simp only [strictChange, Fin.isValue, VariableChange.map_u, map_one, Units.val_one, hu]
      all_goals simp only [strictChange, Fin.isValue, VariableChange.map_r, VariableChange.map_s,
        VariableChange.map_t, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    rw [SetLike.mem_coe, RingHom.mem_ker, key, ← map_variableChange, WeierstrassCurve.map_map,
      eval₂Hom_comp_C, hD]
    exact h j hj

/-- The normal-form curve over `ℤ₍ₚ₎[a_free]`: `a_j = X j` for `j ∈ free`, `a_j = 0` otherwise.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def normalFormCurve : WeierstrassCurve (MvPolynomial free ℤ₍ₚ₎) :=
  ofCoeffs fun j => if h : j ∈ free then X ⟨j, h⟩ else 0

/-- The object ring `A = ℤ₍ₚ₎[a_free][Δ⁻¹]` (`A''` for `p = 2`, `A'` for `p = 3`).
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
abbrev NormalFormBase : Type := Localization.Away (normalFormCurve free p).Δ

/-- The universal normal-form curve over `A`, with invertible discriminant.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def normalFormBaseCurve : WeierstrassCurve (NormalFormBase free p) :=
  (normalFormCurve free p).map (algebraMap _ _)

/-- The map `A → S` classifying a `free`-normal-form curve `V` over `S` with `Δ` a unit.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def normalFormBaseLift (f : ℤ₍ₚ₎ →+* S) (V : WeierstrassCurve S) (hV : V.IsNormalForm free)
    (hΔ : IsUnit V.Δ) : NormalFormBase free p →+* S :=
  IsLocalization.Away.lift (normalFormCurve free p).Δ (g := eval₂Hom f fun i => V.coeffs i.1) (by
    have oc : ∀ (a : Fin 5 → MvPolynomial free ℤ₍ₚ₎) j, (ofCoeffs a).coeffs j = a j := fun a j => by
      fin_cases j <;> rfl
    have hj : ∀ j, eval₂Hom f (fun i => V.coeffs i.1) ((normalFormCurve free p).coeffs j) =
        V.coeffs j := fun j => by
      rw [normalFormCurve, oc]
      split_ifs with h
      · simp only [eval₂Hom_X']
      · simp only [coe_eval₂Hom, eval₂_zero, hV j h]
    have e : (normalFormCurve free p).map (eval₂Hom f fun i => V.coeffs i.1) = V := by
      ext
      exacts [hj 0, hj 1, hj 2, hj 3, hj 4]
    rw [← map_Δ, e]
    exact hΔ)

/-- The right unit `ηR : A → Γ`, classifying the target `(1, r, s, t) • W` of the universal arrow.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def normalFormRightUnit :
    NormalFormBase free p →+* StrictArrowRing free (normalFormBaseCurve free p) :=
  normalFormBaseLift free p ((strictArrowBase free _).comp
    ((algebraMap (MvPolynomial free ℤ₍ₚ₎) (NormalFormBase free p)).comp C))
    (strictArrowChange free _ • (normalFormBaseCurve free p).map (strictArrowBase free _))
    (fun j hj => by
      have key : ∀ (I : Ideal (MvPolynomial (Fin 3) (NormalFormBase free p)))
          (W : WeierstrassCurve (MvPolynomial (Fin 3) (NormalFormBase free p))),
          (W.map (Ideal.Quotient.mk I)).coeffs j = Ideal.Quotient.mk I (W.coeffs j) := fun I W => by
        fin_cases j <;> rfl
      have hs : (strictChange (X 0 : MvPolynomial (Fin 3) (NormalFormBase free p)) (X 1)
          (X 2)).map (Ideal.Quotient.mk _) = strictArrowChange free (normalFormBaseCurve free p) :=
        VariableChange.ext (map_one (Units.map _)) rfl rfl rfl
      rw [strictArrowBase, ← WeierstrassCurve.map_map, ← hs, map_variableChange, key,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩)
    (by
      rw [variableChange_Δ, map_Δ, normalFormBaseCurve, map_Δ]
      exact ((Units.isUnit _).pow 12).mul ((IsLocalization.Away.algebraMap_isUnit _).map _))

set_option quotPrecheck false
set_option hygiene false in
local notation "𝒲" => normalFormBaseCurve free p
set_option hygiene false in
local notation "ι₁" => strictArrowBase free 𝒲
set_option hygiene false in
local notation "c₁" => strictArrowChange free 𝒲
set_option hygiene false in
local notation "ηR₀" => normalFormRightUnit free p
set_option hygiene false in
local notation "ι₂" => strictArrowBase free ((𝒲).map ηR₀)
set_option hygiene false in
local notation "c₂" => strictArrowChange free ((𝒲).map ηR₀)
set_option hygiene false in
local notation "ε₀" => strictArrowLift free (RingHom.id _) 1 rfl hε
set_option hygiene false in
local notation "κ₀" => strictArrowLift free ηR₀ c₁⁻¹ hcu₁ hκ
set_option hygiene false in
local notation "inr₀" => strictArrowLift free ((ι₂).comp ηR₀) c₂ hcu₂ hr
set_option hygiene false in
local notation "Δ₀" => strictArrowLift free ((ι₂).comp ι₁) (c₂ * (c₁).map ι₂) hΔu hΔn

/-- Coefficients commute with base change, `(V.map f).coeffs j = f (V.coeffs j)`. Definition
obligation of `normalFormHopfAlgebroid` (through `nfHA_nf`, `nfHA_G1`, `nfHA_G4`, `nfHA_G5`): its
fields `ε`, `c`, `inr`, `isPushout`, `Δ`, `ηR_ε`, `ηR_c` and `ηR_Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_cm :
    ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (V : WeierstrassCurve B) j,
      (V.map f).coeffs j = f (V.coeffs j) :=
  have res : ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (V : WeierstrassCurve B) j,
      (V.map f).coeffs j = f (V.coeffs j) := fun f V j => by fin_cases j <;> rfl
  res

/-- Base change preserves `free`-normal form. Definition obligation of `normalFormHopfAlgebroid`
(through `nfHA_hW`, `nfHA_hκ`, `nfHA_hs`): its fields `ε`, `c` and `isPushout`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_nf :
    ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (V : WeierstrassCurve B),
      V.IsNormalForm free → (V.map f).IsNormalForm free :=
  have cm := @nfHA_cm
  have res : ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (V : WeierstrassCurve B),
      V.IsNormalForm free → (V.map f).IsNormalForm free := fun f V h j hj => by
    rw [cm, h j hj, map_zero]
  res

/-- The coefficients of `normalFormCurve`: `X j` for `j ∈ free`, `0` otherwise. Definition
obligation of `normalFormHopfAlgebroid` (through `nfHA_hW`, `nfHA_G4`, `nfHA_G5`): its fields `ε`,
`c`, `ηR_ε`, `ηR_c` and `ηR_Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_nfc :
    ∀ j, (normalFormCurve free p).coeffs j = if h : j ∈ free then X ⟨j, h⟩ else 0 :=
  have res : ∀ j, (normalFormCurve free p).coeffs j = if h : j ∈ free then X ⟨j, h⟩ else 0 :=
    fun j => by fin_cases j <;> rfl
  res

/-- The universal curve `𝒲` over `A` is in `free`-normal form. Definition obligation of
`normalFormHopfAlgebroid` (through `nfHA_hε`, `nfHA_hκ`, `nfHA_hs`): its fields `ε`, `c` and
`isPushout`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hW :
    (𝒲).IsNormalForm free :=
  have nf := @nfHA_nf free
  have nfc := @nfHA_nfc free p _
  have res : (𝒲).IsNormalForm free := nf _ _ fun j hj => by rw [nfc, dif_neg hj]
  res

/-- `strictChange` commutes with base change. Definition obligation of `normalFormHopfAlgebroid`
(through `nfHA_G1`, `nfHA_G2b`): its fields `inr`, `isPushout`, `Δ` and the laws that use
`nfHA_G2b`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_ms :
    ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (a b c : B),
      (strictChange a b c).map f = strictChange (f a) (f b) (f c) :=
  have res : ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (a b c : B),
      (strictChange a b c).map f = strictChange (f a) (f b) (f c) := fun f _ _ _ =>
    VariableChange.ext (map_one (Units.map f.toMonoidHom)) rfl rfl rfl
  res

/-- The target of the universal strict change is in `free`-normal form. Definition obligation of
`normalFormHopfAlgebroid`: its fields `inr` (`nfHA_hr`), `Δ` (`nfHA_hΔn`), `isPushout`
(`nfHA_hs`) and, through `nfHA_G5`, `c`, `ηR_c` and `ηR_Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G1 :
    ∀ {B : Type} [CommRing B] (V : WeierstrassCurve B),
      (strictArrowChange free V • V.map (strictArrowBase free V)).IsNormalForm free :=
  have cm := @nfHA_cm
  have ms := @nfHA_ms
  have res : ∀ {B : Type} [CommRing B] (V : WeierstrassCurve B),
      (strictArrowChange free V • V.map (strictArrowBase free V)).IsNormalForm free := by
    intro B _ V j hj
    have hs : (strictChange (X 0 : MvPolynomial (Fin 3) B) (X 1) (X 2)).map
        (Ideal.Quotient.mk _) = strictArrowChange free V := ms _ _ _ _
    rw [strictArrowBase, ← WeierstrassCurve.map_map, ← hs, map_variableChange, cm,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩
  res

/-- `strictArrowLift` restricts to `φ` along `strictArrowBase`. Definition obligation of
`normalFormHopfAlgebroid`: its fields `isPushout`, `ηL_ε`, `ηR_ε`, `ηL_c`, `ηR_c`, `ηL_Δ`,
`ηR_Δ`, `counit_left`, `counit_right`, `antipode_left` and `antipode_right`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G2a :
    ∀ {B T : Type} [CommRing B] [CommRing T] {V : WeierstrassCurve B} (φ : B →+* T) D hu
      (h : (D • V.map φ).IsNormalForm free),
      (strictArrowLift free φ D hu h).comp (strictArrowBase free V) = φ :=
  have res : ∀ {B T : Type} [CommRing B] [CommRing T] {V : WeierstrassCurve B} (φ : B →+* T) D hu
      (h : (D • V.map φ).IsNormalForm free),
      (strictArrowLift free φ D hu h).comp (strictArrowBase free V) = φ := fun φ D hu h =>
    RingHom.ext fun b => by
      simp only [strictArrowLift, Fin.isValue, strictArrowBase, RingHom.coe_comp,
        Function.comp_apply, Ideal.Quotient.lift_mk, eval₂Hom_C]
  res

/-- `strictArrowLift` sends the universal strict change to `D`. Definition obligation of
`normalFormHopfAlgebroid`: its fields `isPushout`, `ηR_ε`, `ηR_c`, `ηR_Δ`, `counit_left`,
`counit_right`, `antipode_left` and `antipode_right`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G2b :
    ∀ {B T : Type} [CommRing B] [CommRing T] {V : WeierstrassCurve B} (φ : B →+* T) D hu
      (h : (D • V.map φ).IsNormalForm free),
      (strictArrowChange free V).map (strictArrowLift free φ D hu h) = D :=
  have ms := @nfHA_ms
  have res : ∀ {B T : Type} [CommRing B] [CommRing T] {V : WeierstrassCurve B} (φ : B →+* T) D hu
      (h : (D • V.map φ).IsNormalForm free),
      (strictArrowChange free V).map (strictArrowLift free φ D hu h) = D := fun φ D hu h =>
    (ms _ _ _ _).trans (VariableChange.ext hu.symm
      (by
        simp only [strictChange, strictArrowLift]; erw [Ideal.Quotient.lift_mk]
        simp only [Fin.isValue, eval₂Hom_X', Matrix.cons_val_zero])
      (by
        simp only [strictChange, strictArrowLift]; erw [Ideal.Quotient.lift_mk]
        simp only [Fin.isValue, eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero])
      (by
        simp only [strictChange, strictArrowLift]; erw [Ideal.Quotient.lift_mk]
        simp only [Fin.isValue, eval₂Hom_X', Matrix.cons_val]))
  res

/-- A map out of `StrictArrowRing free V` is determined by its restriction to the base and its
image of the universal change. Definition obligation of `normalFormHopfAlgebroid`: its fields
`isPushout`, `counit_left`, `counit_right`, `antipode_left`, `antipode_right` and `coassoc`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G3 :
    ∀ {B T : Type} [CommRing B] [CommRing T] {V : WeierstrassCurve B}
      (f g : StrictArrowRing free V →+* T), f.comp (strictArrowBase free V) =
        g.comp (strictArrowBase free V) →
      (strictArrowChange free V).map f = (strictArrowChange free V).map g → f = g :=
  have res : ∀ {B T : Type} [CommRing B] [CommRing T] {V : WeierstrassCurve B}
      (f g : StrictArrowRing free V →+* T), f.comp (strictArrowBase free V) =
        g.comp (strictArrowBase free V) →
      (strictArrowChange free V).map f = (strictArrowChange free V).map g → f = g := by
    intro B T _ _ V f g h₁ h₂
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' ?_ fun i => ?_)
    · rw [RingHom.comp_assoc, RingHom.comp_assoc]; exact h₁
    · fin_cases i
      exacts [congrArg VariableChange.r h₂, congrArg VariableChange.s h₂,
        congrArg VariableChange.t h₂]
  res

/-- A map out of `A` is determined by its image of the universal curve `𝒲`. Definition
obligation of `normalFormHopfAlgebroid`: its fields `ηR_ε`, `ηR_c` and `ηR_Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G4 :
    ∀ {T : Type} [CommRing T] (f g : NormalFormBase free p →+* T), (𝒲).map f = (𝒲).map g →
      f = g :=
  have cm := @nfHA_cm
  have nfc := @nfHA_nfc free p _
  have res : ∀ {T : Type} [CommRing T] (f g : NormalFormBase free p →+* T), (𝒲).map f = (𝒲).map g →
      f = g := by
    intro T _ f g h
    refine IsLocalization.ringHom_ext (Submonoid.powers (normalFormCurve free p).Δ)
      (MvPolynomial.ringHom_ext' ?_ fun i => ?_)
    · exact IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl (RingHom.ext_int _ _)
    · have := congrArg (fun V => V.coeffs i.1) h
      simp only [normalFormBaseCurve, WeierstrassCurve.map_map, cm, nfc, dif_pos i.2] at this
      exact this
  res

/-- The right unit classifies the target: `𝒲.map ηR = c₁ • 𝒲.map ι₁`. Definition obligation of
`normalFormHopfAlgebroid`: its fields `c` (`nfHA_hκ`), `isPushout` (`nfHA_hs`), `Δ` (`nfHA_hΔe`),
`ηR_c` and, through `nfHA_G9`, `ηR_ε` and `ηR_Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G5 :
    (𝒲).map ηR₀ = c₁ • (𝒲).map ι₁ :=
  have cm := @nfHA_cm
  have nfc := @nfHA_nfc free p _
  have G1 := @nfHA_G1 free
  have res : (𝒲).map ηR₀ = c₁ • (𝒲).map ι₁ := by
    have hη : ∀ x : MvPolynomial free ℤ₍ₚ₎, ηR₀ (algebraMap _ _ x) =
        eval₂Hom ((ι₁).comp ((algebraMap (MvPolynomial free ℤ₍ₚ₎) (NormalFormBase free p)).comp C))
          (fun i : free => (c₁ • (𝒲).map ι₁).coeffs i.1) x := fun x => by
      unfold normalFormRightUnit normalFormBaseLift; exact IsLocalization.Away.lift_eq _ _ x
    have hc : ∀ j, ((𝒲).map ηR₀).coeffs j = (c₁ • (𝒲).map ι₁).coeffs j := fun j => by
      rw [cm, show (𝒲).coeffs j = algebraMap _ _ ((normalFormCurve free p).coeffs j) from
        cm _ _ j, hη, nfc]
      split_ifs with h
      · simp only [eval₂Hom_X']
      · rw [map_zero]; exact (G1 _ j h).symm
    ext
    exacts [hc 0, hc 1, hc 2, hc 3, hc 4]
  res

/-- `nfHA_G5` after a map `f` out of `Γ`. Definition obligation of `normalFormHopfAlgebroid`: its
fields `ηR_ε`, `ηR_c` and `ηR_Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G9 :
    ∀ {T : Type} [CommRing T] (f : StrictArrowRing free 𝒲 →+* T),
      (𝒲).map (f.comp ηR₀) = (c₁).map f • (𝒲).map (f.comp ι₁) :=
  have G5 := @nfHA_G5 free p _
  have res : ∀ {T : Type} [CommRing T] (f : StrictArrowRing free 𝒲 →+* T),
      (𝒲).map (f.comp ηR₀) = (c₁).map f • (𝒲).map (f.comp ι₁) := fun f => by
    rw [← WeierstrassCurve.map_map (𝒲) ηR₀ f, G5, ← map_variableChange, WeierstrassCurve.map_map]
  res

/-- The identity change is preserved by base change. Definition obligation of
`normalFormHopfAlgebroid`: its fields `counit_left`, `counit_right`, `antipode_left` and
`antipode_right`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G10 :
    ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T),
      (1 : VariableChange B).map f = 1 :=
  have res : ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T),
      (1 : VariableChange B).map f = 1 := fun f => map_one (VariableChange.mapHom f)
  res

/-- The normal-form hypothesis of the counit `ε` (the identity change). Definition obligation of
`normalFormHopfAlgebroid`: its field `ε`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hε :
    ((1 : VariableChange (NormalFormBase free p)) • (𝒲).map (RingHom.id _)).IsNormalForm
      free :=
  have hW := @nfHA_hW free p _
  have res : ((1 : VariableChange (NormalFormBase free p)) • (𝒲).map (RingHom.id _)).IsNormalForm
      free := by rw [one_smul, WeierstrassCurve.map_id]; exact hW
  res

/-- The normal-form hypothesis of the antipode `c` (the inverse change `c₁⁻¹`). Definition
obligation of `normalFormHopfAlgebroid`: its field `c`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hκ :
    (c₁⁻¹ • (𝒲).map ηR₀).IsNormalForm free :=
  have nf := @nfHA_nf free
  have hW := @nfHA_hW free p _
  have G5 := @nfHA_G5 free p _
  have res : (c₁⁻¹ • (𝒲).map ηR₀).IsNormalForm free := by
    rw [G5, inv_smul_smul]; exact nf _ _ hW
  res

/-- The normal-form hypothesis of `inr : Γ → Γ ⊗_A Γ`. Definition obligation of
`normalFormHopfAlgebroid`: its fields `inr` and `isPushout`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hr :
    (c₂ • (𝒲).map ((ι₂).comp ηR₀)).IsNormalForm free :=
  have G1 := @nfHA_G1 free
  have res : (c₂ • (𝒲).map ((ι₂).comp ηR₀)).IsNormalForm free := by
    rw [← WeierstrassCurve.map_map]; exact G1 _
  res

/-- The composite change `C₂ * C₁` of the coproduct is strict. Definition obligation of
`normalFormHopfAlgebroid`: its field `Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hΔu :
    (c₂ * (c₁).map ι₂).u = 1 :=
  have res : (c₂ * (c₁).map ι₂).u = 1 := (one_mul _).trans (map_one (Units.map _))
  res

/-- The composite change `C₂ * C₁` sends `𝒲` to the target of `C₂`. Definition obligation of
`normalFormHopfAlgebroid`: its fields `Δ` (`nfHA_hΔn`) and `ηR_Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hΔe :
    (c₂ * (c₁).map ι₂) • (𝒲).map ((ι₂).comp ι₁) = c₂ • ((𝒲).map ηR₀).map ι₂ :=
  have G5 := @nfHA_G5 free p _
  have res : (c₂ * (c₁).map ι₂) • (𝒲).map ((ι₂).comp ι₁) = c₂ • ((𝒲).map ηR₀).map ι₂ :=
    (mul_smul _ _ _).trans (congrArg (c₂ • ·) ((map_variableChange ((𝒲).map ι₁) c₁ ι₂).trans
      (congrArg (fun V => V.map ι₂) G5.symm)))
  res

/-- The normal-form hypothesis of the coproduct `Δ`. Definition obligation of
`normalFormHopfAlgebroid`: its field `Δ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hΔn :
    ((c₂ * (c₁).map ι₂) • (𝒲).map ((ι₂).comp ι₁)).IsNormalForm free :=
  have G1 := @nfHA_G1 free
  have hΔe := @nfHA_hΔe free p _
  have res : ((c₂ * (c₁).map ι₂) • (𝒲).map ((ι₂).comp ι₁)).IsNormalForm free :=
    (congrArg (IsNormalForm free) hΔe).mpr (G1 _)
  res

/-- The inverse change `c₁⁻¹` is strict. Definition obligation of `normalFormHopfAlgebroid`: its
field `c`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hcu₁ :
    (c₁⁻¹).u = 1 :=
  have res : (c₁⁻¹).u = 1 := inv_one
  res

/-- The second universal change `c₂` is strict. Definition obligation of
`normalFormHopfAlgebroid`: its fields `inr` and `isPushout`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hcu₂ :
    (c₂).u = 1 :=
  have res : (c₂).u = 1 := rfl
  res

/-- The commuting condition of a pushout cocone, as ring maps. Definition obligation of
`normalFormHopfAlgebroid`: its field `isPushout` (through `nfHA_hs`, `nfHA_P`).
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hcond :
    ∀ s : PushoutCocone (CommRingCat.ofHom ηR₀) (CommRingCat.ofHom ι₁),
      s.inl.hom.comp ηR₀ = s.inr.hom.comp ι₁ :=
  have res : ∀ s : PushoutCocone (CommRingCat.ofHom ηR₀) (CommRingCat.ofHom ι₁),
      s.inl.hom.comp ηR₀ = s.inr.hom.comp ι₁ := fun s => by
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using
      congrArg CommRingCat.Hom.hom s.condition
  res

/-- The normal-form hypothesis of the map out of `Γ ⊗_A Γ` induced by a pushout cocone.
Definition obligation of `normalFormHopfAlgebroid`: its field `isPushout`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hs :
    ∀ s : PushoutCocone (CommRingCat.ofHom ηR₀) (CommRingCat.ofHom ι₁),
      ((c₁).map s.inr.hom • ((𝒲).map ηR₀).map s.inl.hom).IsNormalForm free :=
  have nf := @nfHA_nf free
  have G1 := @nfHA_G1 free
  have G5 := @nfHA_G5 free p _
  have hcond := @nfHA_hcond free p _
  have res : ∀ s : PushoutCocone (CommRingCat.ofHom ηR₀) (CommRingCat.ofHom ι₁),
      ((c₁).map s.inr.hom • ((𝒲).map ηR₀).map s.inl.hom).IsNormalForm free := fun s => by
    rw [WeierstrassCurve.map_map, hcond s, ← WeierstrassCurve.map_map, map_variableChange, ← G5]
    exact nf _ _ (by rw [G5]; exact G1 _)
  res

/-- The universal change stays strict after base change. Definition obligation of
`normalFormHopfAlgebroid`: its field `isPushout`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_hu :
    ∀ {T : Type} [CommRing T] (f : StrictArrowRing free (𝒲) →+* T), ((c₁).map f).u = 1 :=
  have res : ∀ {T : Type} [CommRing T] (f : StrictArrowRing free (𝒲) →+* T), ((c₁).map f).u = 1 :=
    fun _ => map_one (Units.map _)
  res

/-- `Γ ⊗_A Γ` is the ring of strict changes of `𝒲.map ηR`: the square `(ηR, ηL, inl, inr)` is a
pushout. Definition obligation of `normalFormHopfAlgebroid`: its field `isPushout`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_P
    (hcu₂ : (c₂).u = 1)
    (hr : (c₂ • (𝒲).map ((ι₂).comp ηR₀)).IsNormalForm free) :
    IsPushout (CommRingCat.ofHom ηR₀) (CommRingCat.ofHom ι₁) (CommRingCat.ofHom ι₂)
      (CommRingCat.ofHom inr₀) :=
  have G2a := @nfHA_G2a free
  have G2b := @nfHA_G2b free
  have G3 := @nfHA_G3 free
  have hcond := @nfHA_hcond free p _
  have hs := @nfHA_hs free p _
  have hu := @nfHA_hu free p _
  have res : IsPushout (CommRingCat.ofHom ηR₀) (CommRingCat.ofHom ι₁) (CommRingCat.ofHom ι₂)
      (CommRingCat.ofHom inr₀) :=
    IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
      (CommRingCat.hom_ext (by
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]; exact (G2a _ _ _ _).symm))
      (fun s => CommRingCat.ofHom (strictArrowLift free _ _ (hu _) (hs s)))
      (fun s => CommRingCat.hom_ext (by
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]; exact G2a _ _ _ _))
      (fun s => CommRingCat.hom_ext (by
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
        refine G3 _ _ ?_ ?_
        · exact (RingHom.comp_assoc _ _ _).trans ((congrArg (fun φ => RingHom.comp _ φ)
            (G2a _ _ _ _)).trans ((RingHom.comp_assoc _ _ _).symm.trans
              ((congrArg (fun φ => RingHom.comp φ ηR₀) (G2a _ _ _ _)).trans (hcond s))))
        · exact (VariableChange.map_map c₁ inr₀ _).symm.trans
            ((congrArg (fun C => VariableChange.map C _) (G2b _ _ _ _)).trans (G2b _ _ _ _))))
      (fun s m h₁ h₂ => CommRingCat.hom_ext (by
        replace h₁ := congrArg CommRingCat.Hom.hom h₁
        replace h₂ := congrArg CommRingCat.Hom.hom h₂
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h₁ h₂ ⊢
        refine G3 _ _ ?_ ?_
        · exact h₁.trans (G2a _ _ _ _).symm
        · exact ((congrArg (fun C => VariableChange.map C m.hom)
            (G2b ((ι₂).comp ηR₀) c₂ hcu₂ hr)).symm.trans
              ((VariableChange.map_map c₁ inr₀ m.hom).trans
                (congrArg (fun φ => (c₁).map φ) h₂))).trans (G2b _ _ _ _).symm)))
  res

/-- The base component of `Δ` followed by a map out of the pushout. Definition obligation of
`normalFormHopfAlgebroid`: its fields `counit_left`, `counit_right`, `antipode_left`,
`antipode_right` and `coassoc`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G7a
    (hcu₂ : (c₂).u = 1)
    (hr : (c₂ • (𝒲).map ((ι₂).comp ηR₀)).IsNormalForm free)
    (hΔu : (c₂ * (c₁).map ι₂).u = 1)
    (hΔn : ((c₂ * (c₁).map ι₂) • (𝒲).map ((ι₂).comp ι₁)).IsNormalForm free)
    (P : IsPushout (CommRingCat.ofHom ηR₀) (CommRingCat.ofHom ι₁) (CommRingCat.ofHom ι₂)
      (CommRingCat.ofHom inr₀)) :
    ∀ {Rc : CommRingCat} {F G : CommRingCat.of (StrictArrowRing free 𝒲) ⟶ Rc}
      {w : CommRingCat.ofHom ηR₀ ≫ F = CommRingCat.ofHom ι₁ ≫ G},
      (CommRingCat.ofHom Δ₀ ≫ P.desc F G w).hom.comp ι₁ = F.hom.comp ι₁ :=
  have G2a := @nfHA_G2a free
  have res : ∀ {Rc : CommRingCat} {F G : CommRingCat.of (StrictArrowRing free 𝒲) ⟶ Rc}
      {w : CommRingCat.ofHom ηR₀ ≫ F = CommRingCat.ofHom ι₁ ≫ G},
      (CommRingCat.ofHom Δ₀ ≫ P.desc F G w).hom.comp ι₁ = F.hom.comp ι₁ := by
    intro Rc F G w
    have hl := congrArg CommRingCat.Hom.hom (P.inl_desc F G w)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hl ⊢
    rw [RingHom.comp_assoc, G2a, ← RingHom.comp_assoc, hl]
  res

/-- The change component of `Δ` followed by a map out of the pushout is the product
`C_G * C_F`. Definition obligation of `normalFormHopfAlgebroid`: its fields `counit_left`,
`counit_right`, `antipode_left`, `antipode_right` and `coassoc`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
private theorem nfHA_G7b
    (hcu₂ : (c₂).u = 1)
    (hr : (c₂ • (𝒲).map ((ι₂).comp ηR₀)).IsNormalForm free)
    (hΔu : (c₂ * (c₁).map ι₂).u = 1)
    (hΔn : ((c₂ * (c₁).map ι₂) • (𝒲).map ((ι₂).comp ι₁)).IsNormalForm free)
    (P : IsPushout (CommRingCat.ofHom ηR₀) (CommRingCat.ofHom ι₁) (CommRingCat.ofHom ι₂)
      (CommRingCat.ofHom inr₀)) :
    ∀ {Rc : CommRingCat} {F G : CommRingCat.of (StrictArrowRing free 𝒲) ⟶ Rc}
      {w : CommRingCat.ofHom ηR₀ ≫ F = CommRingCat.ofHom ι₁ ≫ G},
      (c₁).map (CommRingCat.ofHom Δ₀ ≫ P.desc F G w).hom = (c₁).map G.hom * (c₁).map F.hom :=
  have G2b := @nfHA_G2b free
  have res : ∀ {Rc : CommRingCat} {F G : CommRingCat.of (StrictArrowRing free 𝒲) ⟶ Rc}
      {w : CommRingCat.ofHom ηR₀ ≫ F = CommRingCat.ofHom ι₁ ≫ G},
      (c₁).map (CommRingCat.ofHom Δ₀ ≫ P.desc F G w).hom = (c₁).map G.hom * (c₁).map F.hom := by
    intro Rc F G w
    have eL := congrArg CommRingCat.Hom.hom (P.inl_desc F G w)
    have eR := congrArg CommRingCat.Hom.hom (P.inr_desc F G w)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at eL eR ⊢
    exact (VariableChange.map_map c₁ Δ₀ _).symm.trans <|
      (congrArg (fun C => C.map (P.desc F G w).hom) (G2b _ _ _ _)).trans <|
      ((VariableChange.mapHom (P.desc F G w).hom).map_mul _ _).trans <|
      congrArg₂ (· * ·)
        ((congrArg (fun C => C.map (P.desc F G w).hom) (G2b ((ι₂).comp ηR₀) c₂ hcu₂ hr).symm).trans
          ((VariableChange.map_map c₁ inr₀ _).trans (congrArg (fun φ => (c₁).map φ) eR)))
        ((VariableChange.map_map c₁ ι₂ _).trans (congrArg (fun φ => (c₁).map φ) eL))
  res

/-- The `p`-local Weierstrass Hopf algebroid `(A, Γ)` of `free`-normal-form curves: `ηL` is the
source `W`, `ηR` the target `(1, r, s, t) • W`, `ε` the identity `C = 1`, `c` the inverse `C⁻¹`,
and `Δ` the composite `C₂ * C₁` of `(W, C₁)` then `(C₁ • W, C₂)` into `Γ ⊗_A Γ`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def normalFormHopfAlgebroid : HopfAlgebroid (CommRingCat.of (NormalFormBase free p)) :=
  have G2a := @nfHA_G2a free
  have G2b := @nfHA_G2b free
  have G3 := @nfHA_G3 free
  have G4 := @nfHA_G4 free p _
  have G5 := @nfHA_G5 free p _
  have G9 := @nfHA_G9 free p _
  have G10 := @nfHA_G10
  have hε := @nfHA_hε free p _
  have hκ := @nfHA_hκ free p _
  have hr := @nfHA_hr free p _
  have hΔu := @nfHA_hΔu free p _
  have hΔe := @nfHA_hΔe free p _
  have hΔn := @nfHA_hΔn free p _
  have hcu₁ := @nfHA_hcu₁ free p _
  have hcu₂ := @nfHA_hcu₂ free p _
  have P := @nfHA_P free p _ hcu₂ hr
  have G7a := @nfHA_G7a free p _ hcu₂ hr hΔu hΔn P
  have G7b := @nfHA_G7b free p _ hcu₂ hr hΔu hΔn P
  { Λ := CommRingCat.of (StrictArrowRing free 𝒲)
    ηL := CommRingCat.ofHom ι₁
    ηR := CommRingCat.ofHom ηR₀
    ε := CommRingCat.ofHom ε₀
    c := CommRingCat.ofHom κ₀
    T := CommRingCat.of (StrictArrowRing free ((𝒲).map ηR₀))
    inl := CommRingCat.ofHom ι₂
    inr := CommRingCat.ofHom inr₀
    isPushout := P
    Δ := CommRingCat.ofHom Δ₀
    ηL_ε := CommRingCat.hom_ext (by
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id]
      exact G2a _ _ _ _)
    ηR_ε := CommRingCat.hom_ext (by
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id]
      exact G4 _ _ (by rw [G9, G2a, G2b, one_smul]))
    ηL_c := CommRingCat.hom_ext (by
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]; exact G2a _ _ _ _)
    ηR_c := CommRingCat.hom_ext (by
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact G4 _ _ (by rw [G9, G2a, G2b, G5, inv_smul_smul]))
    ηL_Δ := CommRingCat.hom_ext (by
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]; exact G2a _ _ _ _)
    ηR_Δ := CommRingCat.hom_ext (by
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact G4 _ _ (((G9 Δ₀).trans ((congrArg₂ (fun C V => C • V) (G2b _ _ _ _)
        (congrArg (fun φ => (𝒲).map φ) (G2a _ _ _ _))).trans hΔe)).trans
        ((congrArg (fun V => c₂ • V) (WeierstrassCurve.map_map (𝒲) ηR₀ ι₂)).trans
          ((G9 inr₀).trans (congrArg₂ (fun C V => C • V) (G2b _ _ _ _)
            (congrArg (fun φ => (𝒲).map φ) (G2a _ _ _ _)))).symm)))
    counit_left := CommRingCat.hom_ext (G3 _ _ (by
        rw [G7a]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id,
          RingHom.comp_assoc, G2a, RingHom.comp_id, RingHom.id_comp]) (by
        rw [G7b]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id,
          VariableChange.map_id]
        rw [← VariableChange.map_map, G2b, G10, mul_one]))
    counit_right := CommRingCat.hom_ext (G3 _ _ (by rw [G7a]) (by
        rw [G7b]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id,
          VariableChange.map_id]
        rw [← VariableChange.map_map, G2b, G10, one_mul]))
    antipode_left := CommRingCat.hom_ext (G3 _ _ (by
        rw [G7a]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc, G2a,
          RingHom.comp_id]) (by
        rw [G7b]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id,
          VariableChange.map_id]
        rw [G2b, ← VariableChange.map_map, G2b, G10, mul_inv_cancel]))
    antipode_right := CommRingCat.hom_ext (G3 _ _ (by
        rw [G7a]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id,
          RingHom.comp_assoc, G2a, RingHom.comp_id, RingHom.id_comp]) (by
        rw [G7b]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id,
          VariableChange.map_id]
        rw [G2b, ← VariableChange.map_map, G2b, G10, inv_mul_cancel]))
    coassoc := fun _ f g h w₁ w₂ => CommRingCat.hom_ext (G3 _ _ (by simp only [G7a])
      (by simp only [G7b, mul_assoc])) }

/-- The grading of the `p`-local Weierstrass Hopf algebroids (Behrens's, `λ` of weight `1`): the
weight of the generators `a₁, a₂, a₃, a₄, a₆` of `A` is `1, 2, 3, 4, 6` (`|aᵢ| = i`) and that of
`r, s, t` is `2, 1, 3`. The relations of `Γ` (the coefficients outside `free` of
`(1, r, s, t) • W`) are weighted-homogeneous, each of the weight of its coefficient, so `Γ` is
graded. It is not part of the carrier of `normalFormHopfAlgebroid`, as `bauerWeight` (the
topological grading `|aᵢ| = 2i`) is not part of that of `WeierstrassCurve.hopfAlgebroid`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid, ht-con-weierstrass-hopf-algebroid-2. -/
def localWeight : Fin 5 ⊕ Fin 3 → ℕ := Sum.elim ![1, 2, 3, 4, 6] ![2, 1, 3]

/-- Behrens's 2-local Weierstrass Hopf algebroid `(A'', Γ'')`: `A'' = ℤ₍₂₎[a₁, a₃][Δ⁻¹]` for the
curves `y² + a₁xy + a₃y = x³`, `Δ = a₃³(a₁³ - 27a₃)`, and `Γ''` their strict isomorphisms
`f_{1,s,t}` (`λ = 1`), `Γ'' ≅ A''[s, t]/((1.4.6), (1.4.7))` with `r = (s² + a₁s)/3`.
See more: Behrens, Notes on the construction of tmf, p. 18, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid. -/
def hopfAlgebroidTwoLocal : HopfAlgebroid (CommRingCat.of (NormalFormBase {0, 2} 2)) :=
  normalFormHopfAlgebroid {0, 2} 2

/-- Behrens's 3-local Weierstrass Hopf algebroid `(A', Γ')`: `A' = ℤ₍₃₎[a₂, a₄][Δ⁻¹]` for the
curves `y² = x³ + a₂x² + a₄x`, `Δ = a₄²(16a₂² - 64a₄)`, and `Γ'` their strict isomorphisms
`f_{1,r}` (`λ = 1`), `Γ' ≅ A'[r]/(r³ + a₂r² + a₄r)`.
See more: Behrens, Notes on the construction of tmf, p. 15, prose.
Catalogue: ht-con-weierstrass-hopf-algebroid-2. -/
def hopfAlgebroidThreeLocal :
    HopfAlgebroid (CommRingCat.of (@NormalFormBase {1, 3} 3 ⟨Nat.prime_three⟩)) :=
  @normalFormHopfAlgebroid {1, 3} 3 ⟨Nat.prime_three⟩

end WeierstrassCurve
