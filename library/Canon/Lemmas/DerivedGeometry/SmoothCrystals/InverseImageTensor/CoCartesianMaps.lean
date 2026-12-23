import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.HorizontalUniversal

/-!
# CoCartesian maps of tuples of complexes of D-modules

On smooth schemes over a field of characteristic zero the tuples of complexes of D-modules with
K-flat underlying complexes have coCartesian maps over all maps of schemes and of pointed finite
sets: the tensor products of inverse images with the product connection.

## Main results

* `DerivedGeometry.DModuleTuple.exists_lift_isUniversal`,
  `DerivedGeometry.DModuleTuple.isStronglyCocartesian_of_isUniversal`: the coCartesian maps.
* `DerivedGeometry.DModuleTuple.isStronglyCocartesian_forget`: these are the inverse images and
  tensor products of the underlying complexes.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme (ComplexMultilinearMap KFlatTuple)

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

namespace DModuleTuple

/-- On smooth schemes, a map of tuples of D-modules with universal components is strongly
coCartesian. -/
theorem isStronglyCocartesian_of_isUniversal (hP : ∀ X, P X → Smooth X.hom)
    {A B : DModuleTuple P} (φ : A ⟶ B) (hφ : ∀ j, (φ.1.map j).IsUniversal) :
    (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ where
  toIsHomLift := IsHomLift.map (proj.{u} (P := P)) φ
  universal_property' {C} h ψ hψ := by
    have := hP _ A.base.property
    have := hP _ B.base.property
    have := hP _ C.base.property
    have hφ' := KFlatTuple.isStronglyCocartesian_of_isUniversal φ.1 hφ
    let h' : (KFlatTuple.proj.{u} (P := P)).obj B.toKFlatTuple ⟶
        (KFlatTuple.proj.{u} (P := P)).obj C.toKFlatTuple := h
    have e : (KFlatTuple.proj.{u} (P := P)).map φ.1 ≫ h' =
        (KFlatTuple.proj.{u} (P := P)).map ψ.1 :=
      IsHomLift.eq_of_isHomLift (proj.{u} (P := P)) ((proj.{u} (P := P)).map φ ≫ h) ψ
    have : (KFlatTuple.proj.{u} (P := P)).IsHomLift
        ((KFlatTuple.proj.{u} (P := P)).map φ.1 ≫ h') ψ.1 := by
      rw [e]
      exact IsHomLift.map (KFlatTuple.proj.{u} (P := P)) ψ.1
    obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
      hφ'.universal_property' (b' := C.toKFlatTuple) h' ψ.1
    have hcomp : IsHorizontal (A := A) (B := C) (φ.1 ≫ χ) := by rw [hfac]; exact ψ.2
    let χ' : B ⟶ C := ⟨χ, fun l => isHorizontalMultilinear_of_comp
      (K := fun i : {i : Fin A.arity // (φ.1.index i).bind χ.index = some l} => (A.complex i.1).obj)
      (M := fun j : {j : Fin B.arity // χ.index j = some l} => (B.complex j.1).obj)
      (fun j => (B.complex j.1).property) (KFlatTuple.fiberEquiv φ.1.index χ.index l)
      (fun _ _ _ h => h) _ (fun j => hφ j.1) (fun j => φ.2 j.1) (χ.map l) (hcomp l)⟩
    have eh : h' = (KFlatTuple.proj.{u} (P := P)).map χ :=
      IsHomLift.eq_of_isHomLift (KFlatTuple.proj.{u} (P := P)) h' χ
    refine ⟨χ', ⟨?_, Subtype.ext hfac⟩, fun χ'' hχ'' => Subtype.ext (huniq χ''.1 ⟨?_, ?_⟩)⟩
    · rw [show h = (proj.{u} (P := P)).map χ' from eh]
      exact IsHomLift.map (proj.{u} (P := P)) χ'
    · have := hχ''.1
      rw [show h' = (KFlatTuple.proj.{u} (P := P)).map χ''.1 from
        IsHomLift.eq_of_isHomLift (proj.{u} (P := P)) h χ'']
      exact IsHomLift.map (KFlatTuple.proj.{u} (P := P)) χ''.1
    · exact congrArg Subtype.val hχ''.2

/-- Over every map of schemes and of pointed finite sets there is a map of tuples of D-modules
with universal components. -/
theorem exists_lift_isUniversal (hP : ∀ X, P X → Smooth X.hom) (A : DModuleTuple P)
    {b : P.FullSubcategoryᵒᵖ × InfinityCat.FinPtd.{u + 1}}
    (g : (proj.{u} (P := P)).obj A ⟶ b) :
    ∃ (L : Fin b.2.card → (isKFlatDModuleComplex b.1.unop.obj).FullSubcategory)
      (φ : A ⟶ ⟨b.1.unop, b.2.card, L⟩),
      (proj.{u} (P := P)).map φ = g ∧ ∀ j, (φ.1.map j).IsUniversal := by
  have := hP _ A.base.property
  have := hP _ b.1.unop.property
  let α : Fin A.arity → Option (Fin b.2.card) := g.2
  choose L u hL hu hu' using fun j => exists_isUniversal_horizontal
    (X := A.base.obj) (Y := b.1.unop.obj) g.1.unop.hom
    (fun a : {a : Fin A.arity // α a = some j} => (A.complex a.1).obj)
    fun a => (A.complex a.1).property
  exact ⟨fun j => ⟨L j, hL j⟩, ⟨⟨g.1.unop.hom, α, u⟩, hu'⟩, rfl, hu⟩

omit [CharZero k] in
/-- A strongly coCartesian map of tuples of D-modules has a strongly coCartesian underlying map if
another one over the same map has universal components. -/
private theorem isStronglyCocartesian_of_universal {A B B₀ : DModuleTuple P} (φ : A ⟶ B)
    [(proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ] {φ₁ : A ⟶ B₀}
    (hu : ∀ j, (φ₁.1.map j).IsUniversal)
    (h₁ : (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ₁) :
    (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((KFlatTuple.proj.{u} (P := P)).map φ.1) φ.1 := by
  let p := proj.{u} (P := P)
  let χ := Functor.IsCocartesian.codomainUniqueUpToIso p (p.map φ) φ₁ φ
  have hfac : φ₁ ≫ χ.hom = φ := Functor.IsCocartesian.fac p (p.map φ) φ₁ φ
  have := KFlatTuple.isStronglyCocartesian_of_isUniversal φ₁.1 hu
  let χ₁ : B₀.toKFlatTuple ⟶ B.toKFlatTuple := χ.hom.1
  have : IsIso χ₁ := (forget.mapIso χ).isIso_hom
  have e : φ.1 = φ₁.1 ≫ χ₁ := (congrArg Subtype.val hfac).symm
  rw [e, Functor.map_comp]
  have : (KFlatTuple.proj.{u} (P := P)).IsHomLift
      ((KFlatTuple.proj.{u} (P := P)).map χ₁) χ₁ := IsHomLift.map _ _
  infer_instance

/-- On smooth schemes, strongly coCartesian maps of tuples of D-modules have strongly coCartesian
underlying maps: inverse images and tensor products of D-modules are those of the underlying
complexes. -/
theorem isStronglyCocartesian_forget (hP : ∀ X, P X → Smooth X.hom) {A B : DModuleTuple P}
    (φ : A ⟶ B)
    [(proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ] :
    (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((KFlatTuple.proj.{u} (P := P)).map φ.1) φ.1 := by
  obtain ⟨_, φ₀, hφ₀, hu⟩ := exists_lift_isUniversal hP A ((proj.{u} (P := P)).map φ)
  exact isStronglyCocartesian_of_universal φ hu
    ((congrArg (fun g => (proj.{u} (P := P)).IsStronglyCocartesian g φ₀) hφ₀).mp
      (isStronglyCocartesian_of_isUniversal hP φ₀ hu))

end DModuleTuple

end DerivedGeometry
