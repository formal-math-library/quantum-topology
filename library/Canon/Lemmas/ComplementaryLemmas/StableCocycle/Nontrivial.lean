/-
The stable homotopy category of symmetric spectra is not trivial.
-/
import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Injective
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Omega
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Sphere
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Derived

/-!
# The stable homotopy category of symmetric spectra is not trivial

The spectrum that represents stable rational cocycles is an injective `Ω`-spectrum, and the sphere
spectrum has a map to it that is not homotopic to the constant map. So the sphere spectrum is not
isomorphic to the trivial spectrum in the stable homotopy category.

## Main statements

* `ComplementaryLemmas.StableCocycle.exists_homotopyClass_ne`
* `ComplementaryLemmas.StableCocycle.not_nonempty_iso_trivial`
* `ComplementaryLemmas.StableCocycle.not_isZero_sphereSpectrum`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.SymmetricSpectrum ComplementaryLemmas.SymmetricSmash

noncomputable section

namespace ComplementaryLemmas.StableCocycle

variable {V : Type u} [AddCommGroup V] {A B E : SSet.SymmetricSpectrum.{u}}

/-- Homotopic morphisms to the representing spectrum have the same value on a vertex of level
zero. -/
theorem pull_eq_of_homotopy {f g : A ⟶ space V} (H : Homotopy f g) (x : (A.X 0) _⦋0⦌) :
    (pull f (univ V)).1 0 x = (pull g (univ V)).1 0 x := by
  have h := prismCochain_coboundary_zero (pullCochain (H.app 0).h ((univ V).1 0))
  rw [coboundary_pullCochain, ((univ V).2.1 0).2.1, pullCochain_zero, prismCochain_zero,
    ← pullCochain_comp, ← pullCochain_comp, (H.app 0).h₀, (H.app 0).h₁] at h
  exact (sub_eq_zero.1 (congrFun h x).symm).symm

variable (E) in
/-- Composition with a morphism, on homotopy classes. -/
def precomp (f : A ⟶ B) : HomotopyClasses B E → HomotopyClasses A E :=
  Quot.map (f ≫ ·) fun _ _ H => by
    obtain ⟨h, rfl, rfl⟩ := nonempty_homotopy_iff.1 H
    exact nonempty_homotopy_iff.2 ⟨f ≫ h, rfl, rfl⟩

variable (E) in
/-- The functor of homotopy classes of morphisms to a symmetric spectrum. -/
def classes : SSet.SymmetricSpectrum.{u} ⥤ (Type u)ᵒᵖ where
  obj A := op (HomotopyClasses A E)
  map f := (TypeCat.ofHom (precomp E f)).op
  map_id A := Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun c => by
    induction c using Quot.ind
    rfl)
  map_comp f g := Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun c => by
    induction c using Quot.ind
    rfl)

/-- Stable equivalences give bijections of homotopy classes of morphisms to an injective
`Ω`-spectrum. -/
theorem isInvertedBy_classes (hE : IsInjective E) (hE' : IsOmegaSpectrum E) :
    stableEquivalences.{u}.IsInvertedBy (classes E) := fun A B f hf => by
  have : IsIso (TypeCat.ofHom (precomp E f)) := by
    refine (isIso_iff_bijective _).2 ⟨fun b b' h => ?_, fun a => ?_⟩
    · induction b using Quot.ind
      induction b' using Quot.ind
      exact (hf E hE hE').2 _ _ h
    · induction a using Quot.ind with | mk a
      obtain ⟨b, hb⟩ := (hf E hE hE').1 a
      exact ⟨Quot.mk _ b, hb⟩
  exact isIso_op _

variable (V) in
/-- There are two homotopy classes of morphisms from the sphere spectrum to the representing
spectrum. -/
theorem exists_homotopyClass_ne [Module ℚ V] [Nontrivial V] :
    ∃ f : sphereSpectrum.{u} ⟶ space V, (Quot.mk _ f : HomotopyClasses _ _) ≠
      Quot.mk _ (SSet.SymmetricSpectrum.toTrivial _ ≫ fromTrivial _) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨classify (sphereCocycle v), fun h => hv ?_⟩
  let l : HomotopyClasses sphereSpectrum.{u} (space V) → V :=
    Quot.lift (fun f => (pull f (univ V)).1 0 spherePoint) fun _ _ ⟨H⟩ => pull_eq_of_homotopy H _
  have h' := congrArg l h
  change (pull (classify (sphereCocycle v)) (univ V)).1 0 spherePoint = _ at h'
  rw [pull_classify, sphereCocycle_spherePoint] at h'
  exact h'.trans ((univ V).2.1 0).1

/-- The stable homotopy category of symmetric spectra of simplicial sets is not trivial: the sphere
spectrum is not isomorphic to the trivial spectrum. -/
theorem not_nonempty_iso_trivial {D : Type*} [Category D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)
    [L.IsLocalization stableEquivalences.{u}] :
    ¬Nonempty (L.obj sphereSpectrum.{u} ≅ L.obj SSet.SymmetricSpectrum.trivial.{u}) := by
  rintro ⟨e⟩
  let V := ULift.{u} ℚ
  have hG := isInvertedBy_classes (isInjective_space V) (isOmegaSpectrum_space V)
  let φ := Localization.fac (classes (space V)) hG L
  let e' : HomotopyClasses SSet.SymmetricSpectrum.trivial.{u} (space V) ≅
      HomotopyClasses sphereSpectrum.{u} (space V) :=
    ((φ.app sphereSpectrum.{u}).symm ≪≫ (Localization.lift (classes (space V)) hG L).mapIso e ≪≫
      φ.app SSet.SymmetricSpectrum.trivial.{u}).unop
  have h : Subsingleton (HomotopyClasses SSet.SymmetricSpectrum.trivial.{u} (space V)) :=
    ⟨fun a b => by
      induction a using Quot.ind
      induction b using Quot.ind
      exact congrArg _ trivial_hom_ext⟩
  obtain ⟨f, hf⟩ := exists_homotopyClass_ne V
  exact hf (e'.toEquiv.symm.injective (Subsingleton.elim _ _))

/-- The sphere spectrum is not a zero object of the stable homotopy category. -/
theorem not_isZero_sphereSpectrum {D : Type*} [Category D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)
    [L.IsLocalization stableEquivalences.{u}] : ¬Limits.IsZero (L.obj sphereSpectrum.{u}) :=
  fun h => not_nonempty_iso_trivial L
    ⟨h.iso (isZero_localization L stableEquivalences.{u} isZero_trivialSpectrum)⟩

end ComplementaryLemmas.StableCocycle
