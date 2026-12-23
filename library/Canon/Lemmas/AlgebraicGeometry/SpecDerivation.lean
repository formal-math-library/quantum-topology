import Mathlib.AlgebraicGeometry.Spec
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Derivations of a ring on the sections over its spectrum

A derivation of a commutative ring extends uniquely to each localization, and so to the sections
of the structure sheaf over every open subset of the spectrum, one point at a time.
-/

noncomputable section

universe u v

namespace Derivation

variable {R : Type v} {A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
  [Algebra A B]

/-- The first-order thickening along a derivation: `a ↦ a + D a · ε` in the dual numbers over
`B`. -/
def thicken (D : Derivation R A A) : A →+* TrivSqZeroExt B B where
  toFun a := TrivSqZeroExt.inl (algebraMap A B a) + TrivSqZeroExt.inr (algebraMap A B (D a))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp)

variable (M : Submonoid A) [IsLocalization M B]

/-- The thickening extended to a localization. -/
def thickenLocalization (D : Derivation R A A) : B →+* TrivSqZeroExt B B :=
  IsLocalization.lift (M := M) (g := thicken (B := B) D) fun y =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simpa [thicken] using IsLocalization.map_units B y)

/-- The extension of a derivation of `A` to a localization `B` of `A`, as an additive map. -/
def localize (D : Derivation R A A) : B →+ B where
  toFun b := (thickenLocalization M D b).snd
  map_zero' := by simp
  map_add' a b := by simp

theorem fst_thickenLocalization (D : Derivation R A A) (b : B) :
    (thickenLocalization M D b).fst = b := by
  have h : ((TrivSqZeroExt.fstHom B B B).toRingHom.comp (thickenLocalization M D)) =
      RingHom.id B := IsLocalization.ringHom_ext M (RingHom.ext fun a => by
        simp [thickenLocalization, thicken])
  exact RingHom.congr_fun h b

@[simp]
theorem localize_algebraMap (D : Derivation R A A) (a : A) :
    localize (B := B) M D (algebraMap A B a) = algebraMap A B (D a) := by
  simp [localize, thickenLocalization, thicken]

theorem localize_mul (D : Derivation R A A) (a b : B) :
    localize M D (a * b) = a * localize M D b + localize M D a * b := by
  simp [localize, fst_thickenLocalization]

include M in
/-- An additive map of a localization with the Leibniz rule is determined by its values on the
ring. -/
theorem eq_of_leibniz (F G : B →+ B) (hF : ∀ a b, F (a * b) = a * F b + F a * b)
    (hG : ∀ a b, G (a * b) = a * G b + G a * b)
    (h : ∀ a, F (algebraMap A B a) = G (algebraMap A B a)) : F = G := by
  ext b
  obtain ⟨⟨a, s⟩, hb⟩ := IsLocalization.surj M b
  have := congrArg (fun x => F x - G x) hb
  simp only [hF, hG, h] at this
  have h2 : (F b - G b) * algebraMap A B s = 0 := by linear_combination this
  exact sub_eq_zero.1 ((IsLocalization.map_units B s).mul_left_eq_zero.1 h2)

/-- The quotient rule. -/
theorem localize_mk' (D : Derivation R A A) (a : A) (s : M) :
    localize M D (IsLocalization.mk' B a s) = IsLocalization.mk' B (s * D a - a * D s) (s * s) := by
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  have h0 := congrArg (localize M D) (IsLocalization.mk'_spec B a s)
  simp only [localize_mul, localize_algebraMap] at h0
  have h1 := IsLocalization.mk'_spec B a s
  simp only [map_sub, map_mul, Submonoid.coe_mul]
  linear_combination (algebraMap A B s) * h0 - (algebraMap A B (D s)) * h1

theorem localize_comm (D E : Derivation R A A) (h : ∀ a, D (E a) = E (D a)) (b : B) :
    localize M D (localize M E b) = localize M E (localize M D b) := by
  let F : B →+ B :=
    (localize M D).comp (localize M E) - (localize M E).comp (localize M D)
  have hF : ∀ a b, F (a * b) = a * F b + F a * b := fun a b => by
    simp only [F, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, localize_mul, map_add]
    ring
  have : F = 0 := eq_of_leibniz M F 0 hF (fun a b => by simp) fun a => by
      simp [F, h]
  exact sub_eq_zero.1 (DFunLike.congr_fun this b)

end Derivation

namespace AlgebraicGeometry

open TopologicalSpace Opposite CategoryTheory

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- A point of an open set of a spectrum, as a prime of the ring. -/
abbrev specPoint {U : (Spec (.of A)).Opens} (x : U) : PrimeSpectrum A := x.1

/-- The value at a point of a section over an open set of a spectrum. -/
def specValue {U : (Spec (.of A)).Opens} (x : U) :
    Γ(Spec (.of A), U) →+* Localization (specPoint x).asIdeal.primeCompl where
  toFun s := (show (structureSheafInType A A).1.obj (op U) from s).1 x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem specValue_injective {U : (Spec (.of A)).Opens} {s t : Γ(Spec (.of A), U)}
    (h : ∀ x : U, specValue x s = specValue x t) : s = t :=
  Subtype.ext (funext h)

/-- Functions on an open set of a spectrum that are locally fractions. -/
def IsSpecFraction {U : (Spec (.of A)).Opens}
    (f : ∀ x : U, Localization (specPoint x).asIdeal.primeCompl) : Prop :=
  (StructureSheaf.isLocallyFraction A A).pred (U := U) f

/-- A function that is locally a fraction, as a section over an open set of a spectrum. -/
def specSection {U : (Spec (.of A)).Opens}
    (f : ∀ x : U, Localization (specPoint x).asIdeal.primeCompl) (hf : IsSpecFraction f) :
    Γ(Spec (.of A), U) :=
  show (structureSheafInType A A).1.obj (op U) from ⟨f, hf⟩

theorem specValue_specSection {U : (Spec (.of A)).Opens}
    (f : ∀ x : U, Localization (specPoint x).asIdeal.primeCompl) (hf : IsSpecFraction f) (x : U) :
    specValue x (specSection f hf) = f x :=
  rfl

/-- The values of a derivation of a section. -/
def specDerivValue (D : Derivation R A A) {U : (Spec (.of A)).Opens} (s : Γ(Spec (.of A), U))
    (x : U) : Localization (specPoint x).asIdeal.primeCompl :=
  D.localize (specPoint x).asIdeal.primeCompl (specValue x s)

/-- A derivation takes fractions to fractions. -/
theorem isSpecFraction_specDerivValue (D : Derivation R A A) {U : (Spec (.of A)).Opens}
    (s : Γ(Spec (.of A), U)) : IsSpecFraction (specDerivValue D s) := fun x => by
  obtain ⟨V, hx, i, a, b, h⟩ := (show (structureSheafInType A A).1.obj (op U) from s).2 x
  refine ⟨V, hx, i, b * D a - a * D b, b * b, fun y => ?_⟩
  obtain ⟨hb, hy⟩ := h y
  refine ⟨fun hbb => ((specPoint (i y)).isPrime.mem_or_mem hbb).elim hb hb, ?_⟩
  exact (congrArg _ (hy.trans (Localization.mk_eq_mk'_apply a ⟨b, hb⟩))).trans
    ((D.localize_mk' _ a ⟨b, hb⟩).trans (Localization.mk_eq_mk'_apply _ _).symm)

theorem specDerivValue_zero (D : Derivation R A A) {U : (Spec (.of A)).Opens} (x : U) :
    specDerivValue D 0 x = 0 :=
  (congrArg _ (map_zero (specValue x))).trans (map_zero _)

theorem specDerivValue_add (D : Derivation R A A) {U : (Spec (.of A)).Opens}
    (s t : Γ(Spec (.of A), U)) (x : U) :
    specDerivValue D (s + t) x = specDerivValue D s x + specDerivValue D t x :=
  (congrArg _ (map_add (specValue x) s t)).trans (map_add _ _ _)

/-- A derivation of `A` on the sections over an open set of its spectrum. -/
def specDeriv (D : Derivation R A A) (U : (Spec (.of A)).Opens) :
    Γ(Spec (.of A), U) →+ Γ(Spec (.of A), U) where
  toFun s := specSection (specDerivValue D s) (isSpecFraction_specDerivValue D s)
  map_zero' := specValue_injective fun x => (specValue_specSection _ _ x).trans <|
    (specDerivValue_zero D x).trans (map_zero (specValue x)).symm
  map_add' s t := specValue_injective fun x => (specValue_specSection _ _ x).trans <|
    (specDerivValue_add D s t x).trans (map_add (specValue x)
      (specSection _ (isSpecFraction_specDerivValue D s))
      (specSection _ (isSpecFraction_specDerivValue D t))).symm

theorem specValue_specDeriv (D : Derivation R A A) {U : (Spec (.of A)).Opens} (x : U)
    (s : Γ(Spec (.of A), U)) :
    specValue x (specDeriv D U s) = D.localize (specPoint x).asIdeal.primeCompl (specValue x s) :=
  specValue_specSection (specDerivValue D s) (isSpecFraction_specDerivValue D s) x

theorem specDeriv_mul (D : Derivation R A A) {U : (Spec (.of A)).Opens}
    (s t : Γ(Spec (.of A), U)) :
    specDeriv D U (s * t) = s * specDeriv D U t + specDeriv D U s * t :=
  specValue_injective fun x => by
    simp only [specValue_specDeriv, map_add, map_mul, Derivation.localize_mul]

theorem specDeriv_comm (D E : Derivation R A A) (h : ∀ a, D (E a) = E (D a))
    {U : (Spec (.of A)).Opens} (s : Γ(Spec (.of A), U)) :
    specDeriv D U (specDeriv E U s) = specDeriv E U (specDeriv D U s) :=
  specValue_injective fun x => by
    simp only [specValue_specDeriv]
    exact Derivation.localize_comm _ D E h _

theorem specDerivValue_map (D : Derivation R A A) {U V : (Spec (.of A)).Opens} (h : V ≤ U)
    (s : Γ(Spec (.of A), U)) (x : V) :
    specDerivValue D (((Spec (.of A)).presheaf.map (homOfLE h).op).hom s) x =
      specDerivValue D s (homOfLE h x) :=
  rfl

theorem specDeriv_map (D : Derivation R A A) {U V : (Spec (.of A)).Opens} (h : V ≤ U)
    (s : Γ(Spec (.of A), U)) :
    ((Spec (.of A)).presheaf.map (homOfLE h).op).hom (specDeriv D U s) =
      specDeriv D V (((Spec (.of A)).presheaf.map (homOfLE h).op).hom s) :=
  specValue_injective fun x => (specValue_specSection (specDerivValue D s)
    (isSpecFraction_specDerivValue D s) (homOfLE h x)).trans <|
    (specDerivValue_map D h s x).symm.trans (specValue_specSection _ _ x).symm

/-- The image of an element of `A` among the sections over an open set. -/
def specConst (U : (Spec (.of A)).Opens) : A →+* Γ(Spec (.of A), U) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec (.of A)).presheaf.map (homOfLE le_top).op).hom

theorem specValue_specConst {U : (Spec (.of A)).Opens} (x : U) (a : A) :
    specValue x (specConst U a) = algebraMap A _ a :=
  rfl

theorem specDeriv_specConst (D : Derivation R A A) (U : (Spec (.of A)).Opens) (a : A) :
    specDeriv D U (specConst U a) = specConst U (D a) :=
  specValue_injective fun x => by
    rw [specValue_specDeriv, specValue_specConst, specValue_specConst,
      Derivation.localize_algebraMap]

end AlgebraicGeometry
