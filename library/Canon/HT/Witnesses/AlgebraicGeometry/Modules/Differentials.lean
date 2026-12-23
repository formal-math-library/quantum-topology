import Canon.AlgebraicGeometry.Modules.Differentials
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Polynomial.Derivation

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace HT.Witnesses.AlgebraicGeometry.Modules.Differentials

open StructureSheaf

variable {R : Type u} [CommRing R] {A : CommRingCat.{u}} [Algebra R A] (D : Derivation R A A)

/-- A point of `PrimeSpectrum.Top A` is a prime ideal. -/
local instance (P : PrimeSpectrum.Top A) : P.asIdeal.IsPrime := P.isPrime

/-- The derivation `D` at the prime `P`, on the localization `A_P`:
`D(a/s) = (s Da - a Ds)/s²`. -/
noncomputable def locDer (P : PrimeSpectrum.Top A) :
    Localizations A P → Localizations A P :=
  fun x => LocalizedModule.liftOn x
    (fun p => LocalizedModule.mk ((p.2 : A) * D p.1 - p.1 * D p.2) (p.2 * p.2))
    (by
      rintro ⟨a, s⟩ ⟨b, t⟩ ⟨u, h⟩
      simp only [Submonoid.smul_def, smul_eq_mul] at h
      have hD := congrArg D h
      simp only [Derivation.leibniz, smul_eq_mul] at hD
      refine LocalizedModule.mk_eq.mpr ⟨u * u, ?_⟩
      simp only [Submonoid.smul_def, smul_eq_mul, Submonoid.coe_mul]
      linear_combination (↑u * ↑t * ↑s) * hD
        - (↑t * ↑s * D ↑u + ↑u * ↑s * D ↑t + ↑u * ↑t * D ↑s) * h)

theorem locDer_mk (P : PrimeSpectrum.Top A) (a : A) (s : P.asIdeal.primeCompl) :
    locDer D P (LocalizedModule.mk a s) =
      LocalizedModule.mk ((s : A) * D a - a * D s) (s * s) := rfl

theorem locDer_add (P : PrimeSpectrum.Top A) (x y : Localizations A P) :
    locDer D P (x + y) = locDer D P x + locDer D P y := by
  induction x using LocalizedModule.induction_on with | h a s =>
  induction y using LocalizedModule.induction_on with | h b t =>
  rw [LocalizedModule.mk_add_mk, locDer_mk, locDer_mk, locDer_mk, LocalizedModule.mk_add_mk]
  refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
  simp only [Submonoid.smul_def, smul_eq_mul, Submonoid.coe_mul, Derivation.leibniz, map_add]
  ring

theorem locDer_mul (P : PrimeSpectrum.Top A) (x y : Localizations A P) :
    locDer D P (x * y) = x * locDer D P y + y * locDer D P x := by
  induction x using LocalizedModule.induction_on with | h a s =>
  induction y using LocalizedModule.induction_on with | h b t =>
  have hm : ∀ (a b : A) (s t : P.asIdeal.primeCompl), (LocalizedModule.mk a s *
      LocalizedModule.mk b t : Localizations A P) = LocalizedModule.mk (a * b) (s * t) :=
    fun _ _ _ _ => LocalizedModule.mk_mul_mk
  rw [hm, locDer_mk, locDer_mk, locDer_mk, hm, hm, LocalizedModule.mk_add_mk]
  refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
  simp only [Submonoid.smul_def, smul_eq_mul, Submonoid.coe_mul, Derivation.leibniz]
  ring

theorem locDer_one (P : PrimeSpectrum.Top A) : locDer D P 1 = 0 := by
  have h := locDer_mul D P 1 1
  rw [one_mul, one_mul] at h
  exact left_eq_add.mp h

/-- The derivation `D` on the sections of `O_{Spec A}` over `U`, pointwise `locDer`. -/
noncomputable def secDer (U : TopologicalSpace.Opens (PrimeSpectrum.Top A))
    (f : (Spec.structureSheaf A).1.obj (op U)) : (Spec.structureSheaf A).1.obj (op U) :=
  ⟨fun x => locDer D x.1 (f.1 x), fun x => by
    obtain ⟨V, m, i, r, g, w⟩ := f.2 x
    refine ⟨V, m, i, (g * D r - r * D g), g * g, fun y => ⟨(y.1.asIdeal.primeCompl).mul_mem
      (w y).1 (w y).1, ?_⟩⟩
    exact (congrArg (locDer D y.1) (w y).2).trans rfl⟩

theorem secDer_apply (U : TopologicalSpace.Opens (PrimeSpectrum.Top A))
    (f : (Spec.structureSheaf A).1.obj (op U)) (x : U) :
    (secDer D U f).1 x = locDer D x.1 (f.1 x) := rfl

theorem secDer_add (U : TopologicalSpace.Opens (PrimeSpectrum.Top A))
    (f g : (Spec.structureSheaf A).1.obj (op U)) :
    secDer D U (f + g) = secDer D U f + secDer D U g :=
  Subtype.ext <| funext fun x => locDer_add D x.1 (f.1 x) (g.1 x)

theorem secDer_mul (U : TopologicalSpace.Opens (PrimeSpectrum.Top A))
    (f g : (Spec.structureSheaf A).1.obj (op U)) :
    secDer D U (f * g) = f * secDer D U g + g * secDer D U f :=
  Subtype.ext <| funext fun x => locDer_mul D x.1 (f.1 x) (g.1 x)

theorem secDer_one (U : TopologicalSpace.Opens (PrimeSpectrum.Top A)) :
    secDer D U 1 = 0 :=
  Subtype.ext <| funext fun x => locDer_one D x.1

theorem secDer_zero (U : TopologicalSpace.Opens (PrimeSpectrum.Top A)) :
    secDer D U 0 = 0 := by
  have h := secDer_add D U 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

variable (A) in
/-- The structure sheaf `O_{Spec A}` as a module over itself. -/
noncomputable abbrev structureModule : (Spec A).Modules := SheafOfModules.unit _

/-- The derivation of `Spec A` with coefficients in `O_{Spec A}` induced by `D : A → A`:
`f(a) = (a, D a)`, with `D` extended to every section by the quotient rule. -/
noncomputable def specDerivation :
    (Spec A).Derivation (structureModule A) where
  toHom :=
    { app := fun U => CommRingCat.ofHom (R := (Spec A).presheaf.obj U)
        (S := (structureModule A).trivSqZeroExt.obj U)
        { toFun := fun a => (a, secDer D U.unop a)
          map_one' := TrivSqZeroExt.ext rfl (secDer_one D U.unop)
          map_mul' := fun a b => TrivSqZeroExt.ext rfl (secDer_mul D U.unop a b)
          map_zero' := TrivSqZeroExt.ext rfl (secDer_zero D U.unop)
          map_add' := fun a b => TrivSqZeroExt.ext rfl (secDer_add D U.unop a b) }
      naturality := fun _ _ _ => rfl }
  toHom_fst := rfl

/-- `D` kills the image of `R_{p ∩ R} → A_p`, as it kills `R`. -/
theorem locDer_localRingHom (P : PrimeSpectrum.Top A)
    (y : Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) P).asIdeal) :
    locDer D P (Localization.localRingHom _ P.asIdeal (algebraMap R A) rfl y) = 0 := by
  induction y using Localization.induction_on with | H p =>
  refine (congrArg (locDer D P) (Localization.localRingHom_mk _ P.asIdeal (algebraMap R A) rfl
    p.1 p.2)).trans ?_
  change locDer D P (LocalizedModule.mk _ _) = 0
  rw [locDer_mk, D.map_algebraMap, D.map_algebraMap, mul_zero, mul_zero, sub_zero,
    LocalizedModule.zero_mk]

variable (R A) in
/-- The structure morphism `Spec A → Spec R`. -/
noncomputable abbrev structureMap : Spec A ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- An `R`-derivation `D : A → A` as an `S`-derivation of `Spec A` over `S = Spec R`, with
coefficients in `O_{Spec A}`: `f(q^# s) = (q^# s, 0)` as `D` kills `R`. -/
noncomputable def specHomDerivation : (structureMap R A).Derivation (structureModule A) where
  toDerivation := specDerivation D
  over V s := TrivSqZeroExt.ext rfl <| Subtype.ext <| funext fun p =>
    (congrArg (locDer D p.1) (StructureSheaf.comap_apply (algebraMap R A) V _ le_rfl s p)).trans
      (locDer_localRingHom D p.1 _)

open Polynomial

/-- The vector field `d/dt` on the affine line `𝔸¹_ℚ = Spec ℚ[t]`: the derivation
`O → O ⋊ O`, `a ↦ (a, da/dt)`, of `Spec ℚ[t]` with coefficients in its structure sheaf.
Catalogue: ht-def-derivation-relative-with-coefficients-in-a-quasi-coherent-sh. -/
noncomputable def affineLineDerivation :
    (Spec (CommRingCat.of ℚ[X])).Derivation (structureModule (CommRingCat.of ℚ[X])) :=
  specDerivation (R := ℚ) (derivative' : Derivation ℚ ℚ[X] ℚ[X])

/-- The vector field `d/dt` on `𝔸¹_ℚ = Spec ℚ[t]` as an `S`-derivation over `S = Spec ℚ`
(`Der_ℚ(𝔸¹, O)`): `d/dt` kills the constants.
Catalogue: ht-def-derivation-relative-with-coefficients-in-a-quasi-coherent-sh. -/
noncomputable def affineLineHomDerivation :
    (structureMap ℚ (CommRingCat.of ℚ[X])).Derivation (structureModule (CommRingCat.of ℚ[X])) :=
  specHomDerivation (derivative' : Derivation ℚ ℚ[X] ℚ[X])

/-- The `S`-derivation `d/dt` over `Spec ℚ` has the derivation `d/dt` as underlying derivation. -/
theorem affineLineHomDerivation_toDerivation :
    affineLineHomDerivation.toDerivation = affineLineDerivation := rfl

/-- `d/dt` is not the zero derivation: on the global section `t` it is `1 ≠ 0` at the generic
point. -/
theorem affineLineDerivation_nonzero :
    ∃ (U : (Spec (CommRingCat.of ℚ[X])).Opens) (a : Γ(Spec (CommRingCat.of ℚ[X]), U)),
      TrivSqZeroExt.snd (R := Γ(Spec (CommRingCat.of ℚ[X]), U))
        (M := Γ(structureModule (CommRingCat.of ℚ[X]), U))
        (affineLineDerivation.toHom.app (op U) a) ≠ 0 := by
  refine ⟨⊤, StructureSheaf.const (X : ℚ[X]) 1 ⊤
    (by rw [PrimeSpectrum.basicOpen_one]; exact le_rfl), ?_⟩
  intro h
  let P : PrimeSpectrum.Top (CommRingCat.of ℚ[X]) := ⟨⊥, Ideal.isPrime_bot⟩
  have hP := congrArg (fun g : (Spec.structureSheaf (CommRingCat.of ℚ[X])).1.obj (op ⊤) =>
    g.1 ⟨P, trivial⟩) h
  change locDer (derivative' : Derivation ℚ ℚ[X] ℚ[X]) P (LocalizedModule.mk X 1) = 0 at hP
  rw [locDer_mk] at hP
  simp only [derivative'_apply, derivative_X, derivative_one, OneMemClass.coe_one, one_mul,
    mul_zero, sub_zero] at hP
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (hP.trans (LocalizedModule.zero_mk 1).symm)
  simp only [Submonoid.smul_def, smul_eq_mul, OneMemClass.coe_one,
    mul_one, mul_zero] at hu
  exact u.2 (hu ▸ (⊥ : Ideal ℚ[X]).zero_mem)

end HT.Witnesses.AlgebraicGeometry.Modules.Differentials
