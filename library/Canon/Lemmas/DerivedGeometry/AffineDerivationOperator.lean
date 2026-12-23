import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.LinearCombination

/-!
# Derivations as differential operators on an affine scheme

For a `k`-algebra `A` every derivation of `A` extends by the quotient rule to the localisations,
and so gives a global differential operator on `Spec A`.
-/

namespace DerivedGeometry.DifferentialOperatorSheafTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

attribute [local instance] sectionsAlgebra

variable (k A) in
/-- The affine scheme of a `k`-algebra, over `Spec k`. -/
abbrev specOver : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The value of a function at a point, in the local ring there. -/
def germ {U : (specOver k A).left.Opens} (f : Γ((specOver k A).left, U)) (x : U) :
    StructureSheaf.Localizations A x.1 :=
  f.1 x

theorem germ_injective {U : (specOver k A).left.Opens} {f g : Γ((specOver k A).left, U)}
    (h : ∀ x, germ f x = germ g x) : f = g :=
  Subtype.ext (funext h)

theorem germ_algebraMap {U : (specOver k A).left.Opens} (c : k) (x : U) :
    germ (algebraMap k Γ((specOver k A).left, U) c) x =
      LocalizedModule.mk (algebraMap k A c) 1 := by
  have e : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k A))).appLE ⊤ U le_top) =
      CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (CommRingCat.of A)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  change germ ((((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k A))).appLE ⊤ U le_top)).hom c) x = _
  rw [e]
  rfl

/-- The extension of a derivation of `A` to a localisation, by the quotient rule. -/
def localDerivation (D : Derivation k A A) {S : Submonoid A} (z : LocalizedModule S A) :
    LocalizedModule S A :=
  z.liftOn (fun p => LocalizedModule.mk ((p.2 : A) * D p.1 - p.1 * D p.2) (p.2 * p.2)) (by
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨u, hu⟩
    simp only [Submonoid.smul_def, smul_eq_mul] at hu
    refine LocalizedModule.mk_eq.2 ⟨u * u, ?_⟩
    have hD := congrArg D hu
    simp only [Derivation.leibniz, smul_eq_mul] at hD
    simp only [Submonoid.smul_def, Submonoid.coe_mul, smul_eq_mul]
    linear_combination ((u : A) * s * t) * hD -
      ((u : A) * (t * D s + s * D t) + (s : A) * t * D (u : A)) * hu)

theorem localDerivation_mk (D : Derivation k A A) {S : Submonoid A} (a : A) (s : S) :
    localDerivation D (LocalizedModule.mk a s) =
      LocalizedModule.mk ((s : A) * D a - a * D s) (s * s) :=
  rfl

theorem localDerivation_add (D : Derivation k A A) {S : Submonoid A}
    (y z : LocalizedModule S A) :
    localDerivation D (y + z) = localDerivation D y + localDerivation D z := by
  induction y using LocalizedModule.induction_on with | _ a s => ?_
  induction z using LocalizedModule.induction_on with | _ b t => ?_
  simp only [LocalizedModule.mk_add_mk, localDerivation_mk]
  refine LocalizedModule.mk_eq.2 ⟨1, ?_⟩
  simp only [Submonoid.smul_def, Submonoid.coe_mul, Submonoid.coe_one, smul_eq_mul, map_add,
    Derivation.leibniz]
  ring

theorem localDerivation_mul (D : Derivation k A A) {S : Submonoid A}
    (y z : LocalizedModule S A) :
    localDerivation D (y * z) = y * localDerivation D z + z * localDerivation D y := by
  induction y using LocalizedModule.induction_on with | _ a s => ?_
  induction z using LocalizedModule.induction_on with | _ b t => ?_
  have mul : ∀ (a b : A) (s t : S), (LocalizedModule.mk a s * LocalizedModule.mk b t :
      LocalizedModule S A) = LocalizedModule.mk (a * b) (s * t) := fun a b s t => by
    exact LocalizedModule.mk_mul_mk
  rw [mul, localDerivation_mk, localDerivation_mk, localDerivation_mk, mul, mul,
    LocalizedModule.mk_add_mk]
  refine LocalizedModule.mk_eq.2 ⟨1, ?_⟩
  simp only [Submonoid.smul_def, Submonoid.coe_mul, Submonoid.coe_one, smul_eq_mul,
    Derivation.leibniz]
  ring

/-- A derivation of `A` acting on the functions on an open of `Spec A`. -/
def derivationOnSections (D : Derivation k A A) (U : (specOver k A).left.Opens) :
    Module.End k Γ((specOver k A).left, U) :=
  { toFun := fun f => ⟨fun x => localDerivation D (germ f x), fun x => by
      obtain ⟨V, hxV, i, a, s, h⟩ := f.2 x
      refine ⟨V, hxV, i, s * D a - a * D s, s * s, fun y => ?_⟩
      obtain ⟨hs, e⟩ := h y
      have := y.1.isPrime
      refine ⟨y.1.asIdeal.primeCompl.mul_mem hs hs, ?_⟩
      exact congrArg (localDerivation D) e⟩
    map_add' := fun f g => germ_injective fun x => localDerivation_add D (germ f x) (germ g x)
    map_smul' := fun c f => germ_injective fun x => by
      have e : localDerivation D (LocalizedModule.mk (algebraMap k A c) 1 :
          StructureSheaf.Localizations A x.1) = 0 := by
        simp [localDerivation_mk]
      change localDerivation D
          (germ (algebraMap k Γ((specOver k A).left, U) c) x * germ f x) =
        germ (algebraMap k Γ((specOver k A).left, U) c) x * localDerivation D (germ f x)
      rw [germ_algebraMap, localDerivation_mul, e, mul_zero, add_zero] }

/-- Every derivation of `A` gives a global differential operator on `Spec A`. -/
def derivationOperator (D : Derivation k A A) : differentialOperatorsOn (specOver k A) ⊤ :=
  ⟨fun V => derivationOnSections D V.1,
    fun _ _ _ _ => rfl,
    fun _ _ => ⟨⊤, trivial, 1, fun V _ a b m => germ_injective fun x => by
      change localDerivation D (germ a x * (germ b x * germ m x)) -
            germ a x * localDerivation D (germ b x * germ m x) =
          germ b x * (localDerivation D (germ a x * germ m x) -
            germ a x * localDerivation D (germ m x))
      simp only [localDerivation_mul]
      ring⟩⟩

theorem derivationOperator_apply (D : Derivation k A A) (a : A) :
    (derivationOperator D).1 ⟨⊤, le_rfl⟩ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (D a) := by
  refine germ_injective fun x => ?_
  change localDerivation D (LocalizedModule.mk a 1) = LocalizedModule.mk (D a) 1
  simp [localDerivation_mk]

end

end DerivedGeometry.DifferentialOperatorSheafTests
