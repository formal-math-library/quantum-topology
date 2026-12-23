/-
Homotopy initial extensions of open theories are their derived push-forwards.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenExtension

/-!
# Homotopy initial extensions are derived push-forwards

Two theories that are homotopy initial under the same theory are isomorphic in one way only.  As
the derived push-forward of an open theory is homotopy initial under it, the open–closed theories
homotopy initial under an open theory are the derived push-forwards of that theory.

* `ChainFactorization.IsHomotopyInitial.existsUnique_extensionIso`: uniqueness.
* `ChainFactorization.isHomotopyInitial_iff_isDerivedPushforward`: the comparison.
-/

universe w v₁ v₂ v₃ u₁ u₂ u

namespace ChainFactorization

open CategoryTheory

section General

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {hf : f.IsHSplit}
  {X : HomotopyCategory.{w, v₁, v₃, u₁} R A} {Y Y' : HomotopyCategory.{w, v₂, v₃, u₂} R B}
  {i : X ⟶ (homotopyRestrict f hf).obj Y} {i' : X ⟶ (homotopyRestrict f hf).obj Y'}

/-- Two theories that are homotopy initial under `X` are isomorphic under `X` in one way only. -/
theorem IsHomotopyInitial.existsUnique_extensionIso (h : IsHomotopyInitial i)
    (h' : IsHomotopyInitial i') :
    ∃! e : Y ≅ Y', i ≫ (homotopyRestrict f hf).map e.hom = i' := by
  obtain ⟨a, ha⟩ := (h Y').2 i'
  obtain ⟨b, hb⟩ := (h' Y).2 i
  dsimp only at ha hb
  refine ⟨⟨a, b, (h Y).1 ?_, (h' Y').1 ?_⟩, ha, fun e he => Iso.ext ((h Y').1 (he.trans ha.symm))⟩
  · dsimp only
    rw [Functor.map_comp, reassoc_of% ha, hb, CategoryTheory.Functor.map_id, Category.comp_id]
  · dsimp only
    rw [Functor.map_comp, reassoc_of% hb, ha, CategoryTheory.Functor.map_id, Category.comp_id]

/-- A theory isomorphic under `X` to a homotopy initial one is homotopy initial. -/
theorem IsHomotopyInitial.of_extensionIso (h : IsHomotopyInitial i) (e : Y ≅ Y')
    (he : i ≫ (homotopyRestrict f hf).map e.hom = i') : IsHomotopyInitial i' := fun Z => by
  have := (h Z).comp (e.homFromEquiv (Z := Z)).symm.bijective
  convert this using 2 with g
  simp [← he, Iso.homFromEquiv]

/-- A composite after the inverse of a localised morphism. -/
theorem isoOfHom_inv_comp_comp_eq_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F : C ⥤ D} {W : MorphismProperty C} [F.IsLocalization W] {P Φ : C}
    (p : P ⟶ Φ) (hp : W p) {Z T : D} (a : F.obj P ⟶ Z) (b : Z ⟶ T) (i : F.obj Φ ⟶ T) :
    ((Localization.isoOfHom F W p hp).inv ≫ a) ≫ b = i ↔ F.map p ≫ i = a ≫ b := by
  rw [Category.assoc, Iso.inv_comp_eq, Localization.isoOfHom_hom]
  exact eq_comm

end General

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- **The homotopy initial extension of an open theory is its derived push-forward.**  A morphism
`i` from an open theory to the restriction of an open–closed theory `Y` is homotopy initial if and
only if `Y` is the left derived push-forward of the open theory, and `i` its unit. -/
theorem isHomotopyInitial_iff_isDerivedPushforward {Φ : FieldTheory.{u, u, u, u} K (Open K d L)}
    {Y : HomotopyCategory.{u, u, u, u} K (OpenClosed K d L)}
    (i : (theoryQuasiIso K (Open K d L)).Q.obj Φ ⟶
      (homotopyRestrict (openInclusion K d L) (isHSplit_openInclusion K d L)).obj Y) :
    IsHomotopyInitial i ↔
      ∃ (P : FieldTheory.{u, u, u, u} K (Open K d L)) (p : P ⟶ Φ)
        (E : FieldTheory.{u, u, u, u} K (OpenClosed K d L))
        (η : P ⟶ (restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).obj E)
        (e : (theoryQuasiIso K (OpenClosed K d L)).Q.obj E ≅ Y),
        IsDerivedPushforward (openInclusion K d L) p.hom E.obj η.hom ∧
          (theoryQuasiIso K (Open K d L)).Q.map p ≫ i =
            (theoryQuasiIso K (Open K d L)).Q.map η ≫
              (homotopyRestrict _ (isHSplit_openInclusion K d L)).map e.hom := by
  obtain ⟨⟨P, p, E, η, h⟩, hder⟩ := DerivedExtension.exists_isHomotopyInitial_openInclusion Φ
  constructor
  · intro hi
    obtain ⟨hP, hE, hp, -, hu⟩ := hder P p E η h
    obtain ⟨e, he, -⟩ := hu.existsUnique_extensionIso hi
    exact ⟨⟨P, hP⟩, ObjectProperty.homMk p, ⟨E, hE⟩, ObjectProperty.homMk η, e, h,
      (isoOfHom_inv_comp_comp_eq_iff _ _ _ _ _).1 he⟩
  · rintro ⟨P', p', E', η', e, h', he⟩
    obtain ⟨hP, hE, hp, -, hu⟩ := hder P'.obj p'.hom E'.obj η'.hom h'
    exact hu.of_extensionIso e ((isoOfHom_inv_comp_comp_eq_iff _ _ _ _ _).2 he)

end ChainFactorization
