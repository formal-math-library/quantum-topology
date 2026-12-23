/-
Symmetry, unit and zero law of a derived smash product.
-/
import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Functor

/-!
# The derived smash product: symmetry, unit and zero law

A total left derived functor of a smash product inherits the symmetry of the smash product. Where
the comparison `γ(A) ∧ᴸ γ(B) ⟶ γ(A ∧ B)` is an isomorphism for a fixed `A` and all `B`, smashing
with `γ(A)` is induced by smashing with `A`.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.derivedBraiding`: `X ∧ᴸ Y ≅ Y ∧ᴸ X`.
* `ComplementaryLemmas.SymmetricSmash.derivedIso`: `γ(A) ∧ᴸ γ(B) ≅ γ(A ∧ B)`, naturally in `B`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {W : MorphismProperty C}
  [W.ContainsIdentities] [L.IsLocalization W] {smash : C ⥤ C ⥤ C}
  (P : HomotopicalAlgebra.DerivedSmashProduct L W smash)

/-- The symmetry of a smash product commutes with maps in both entries. -/
theorem symmetry_naturality (s : smash ≅ smash.flip) {X Y : C × C} (f : X ⟶ Y) :
    (smash.map f.2).app X.1 ≫ (smash.obj Y.2).map f.1 ≫ (s.hom.app Y.2).app Y.1 =
      (s.hom.app X.2).app X.1 ≫ (smash.map f.1).app X.2 ≫ (smash.obj Y.1).map f.2 := by
  have h₁ := (s.hom.app Y.2).naturality f.1
  have h₂ := NatTrans.congr_app (s.hom.naturality f.2) X.1
  simp only [Functor.flip_obj_map, NatTrans.comp_app, Functor.flip_map_app] at h₁ h₂
  rw [h₁, reassoc_of% h₂, (smash.map f.1).naturality]

/-- The comparison `Y ∧ᴸ X ⟶ Y ∧ X ⟶ X ∧ Y`. -/
def swapCounit (s : smash ≅ smash.flip) :
    L.prod L ⋙ CategoryTheory.Prod.swap D D ⋙ P.functor ⟶ Functor.uncurry.obj smash ⋙ L where
  app X := P.counit.app (X.2, X.1) ≫ L.map ((s.hom.app X.2).app X.1)
  naturality X Y f := by
    have h := P.counit.naturality (X := (X.2, X.1)) (Y := (Y.2, Y.1)) (f.2, f.1)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    simp only [Functor.comp_map, Functor.uncurry_obj_map, Category.assoc, ← L.map_comp,
      symmetry_naturality]

/-- The map `Y ∧ᴸ X ⟶ X ∧ᴸ Y`. -/
def swapHom (s : smash ≅ smash.flip) :
    CategoryTheory.Prod.swap D D ⋙ P.functor ⟶ P.functor :=
  have := P.isLeftDerivedFunctor
  P.functor.leftDerivedLift P.counit (W.prod W) _ (swapCounit P s)

theorem swapHom_counit (s : smash ≅ smash.flip) (A B : C) :
    (swapHom P s).app (L.obj A, L.obj B) ≫ P.counit.app (A, B) =
      P.counit.app (B, A) ≫ L.map ((s.hom.app B).app A) :=
  have := P.isLeftDerivedFunctor
  P.functor.leftDerived_fac_app P.counit (W.prod W) _ (swapCounit P s) (A, B)

/-- If the symmetry of the smash product squares to the identity, so does the one of the derived
smash product. -/
theorem swapHom_swapHom (s : smash ≅ smash.flip)
    (hs : ∀ A B, (s.hom.app A).app B ≫ (s.hom.app B).app A = 𝟙 _) (X Y : D) :
    (swapHom P s).app (X, Y) ≫ (swapHom P s).app (Y, X) = 𝟙 (P.functor.obj (Y, X)) := by
  have := P.isLeftDerivedFunctor
  have h : Functor.whiskerLeft (CategoryTheory.Prod.swap D D) (swapHom P s) ≫ swapHom P s =
      𝟙 P.functor := by
    refine P.functor.leftDerived_ext P.counit (W.prod W) _ _ _ ?_
    ext ⟨A, B⟩
    have h₁ := swapHom_counit P s A B
    have h₂ := swapHom_counit P s B A
    change ((swapHom P s).app (L.obj B, L.obj A) ≫ (swapHom P s).app (L.obj A, L.obj B)) ≫
      P.counit.app (A, B) = 𝟙 _ ≫ P.counit.app (A, B)
    rw [Category.assoc, h₁, reassoc_of% h₂, ← L.map_comp, hs]
    exact (congrArg (P.counit.app (A, B) ≫ ·) (L.map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact NatTrans.congr_app h (Y, X)

/-- **A derived smash product is symmetric**: `X ∧ᴸ Y ≅ Y ∧ᴸ X`, naturally in both entries. -/
def derivedBraiding (s : smash ≅ smash.flip)
    (hs : ∀ A B, (s.hom.app A).app B ≫ (s.hom.app B).app A = 𝟙 _) :
    Functor.curry.obj P.functor ≅ (Functor.curry.obj P.functor).flip :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun Y => ⟨(swapHom P s).app (Y, X), (swapHom P s).app (X, Y), swapHom_swapHom P s hs Y X,
      swapHom_swapHom P s hs X Y⟩)
    (fun {Y Y'} g => (swapHom P s).naturality (X := (Y, X)) (Y := (Y', X)) (g, 𝟙 X)))
    (fun {X X'} f => NatTrans.ext (funext fun Y =>
      (swapHom P s).naturality (X := (Y, X)) (Y := (Y, X')) (𝟙 Y, f)))

/-- If the comparison `γ(A) ∧ᴸ γ(B) ⟶ γ(A ∧ B)` is an isomorphism for all `B`, then
`γ(A) ∧ᴸ γ(B) ≅ γ(A ∧ B)`, naturally in `B`. -/
def derivedIso (A : C) (h : ∀ B, IsIso (P.counit.app (A, B))) :
    L ⋙ (Functor.curry.obj P.functor).obj (L.obj A) ≅ smash.obj A ⋙ L :=
  NatIso.ofComponents (fun B => have := h B; asIso (P.counit.app (A, B)))
    (fun {B B'} f => by
      have e := P.counit.naturality (X := (A, B)) (Y := (A, B')) (𝟙 A, f)
      simp only [Functor.comp_map, Functor.prod_map, Functor.uncurry_obj_map,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e
      exact e)

/-- If `A ∧ B ≅ F(B)` naturally in `B` and `γ(A) ∧ᴸ γ(B) ≅ γ(A ∧ B)`, then smashing with `γ(A)` is
the functor induced by `F`. -/
def derivedObjIso (A : C) (h : ∀ B, IsIso (P.counit.app (A, B))) (F : C ⥤ C) (F' : D ⥤ D)
    [Localization.Lifting L W (F ⋙ L) F'] (e : smash.obj A ≅ F) :
    (Functor.curry.obj P.functor).obj (L.obj A) ≅ F' :=
  letI : Localization.Lifting L W (F ⋙ L) ((Functor.curry.obj P.functor).obj (L.obj A)) :=
    ⟨derivedIso P A h ≪≫ Functor.isoWhiskerRight e L⟩
  Localization.liftNatIso L W (F ⋙ L) (F ⋙ L) _ F' (Iso.refl _)

/-! ### Zero objects of a localization -/

/-- A localization functor sends a zero object to an initial object. -/
theorem nonempty_unique_localization {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    (W : MorphismProperty C) [L.IsLocalization W] {Z : C} (hZ : IsZero Z) (Y : D) :
    Nonempty (Unique (L.obj Z ⟶ Y)) := by
  let : Localization.Lifting L W ((Functor.const C).obj (L.obj Z))
      ((Functor.const D).obj (L.obj Z)) := ⟨Iso.refl _⟩
  let τ : (Functor.const C).obj (L.obj Z) ⟶ L :=
    { app X := L.map (hZ.to_ X)
      naturality X Y f := (Category.id_comp _).trans
        ((congrArg L.map (hZ.eq_of_src _ _)).trans (L.map_comp _ _)) }
  let t : (Functor.const D).obj (L.obj Z) ⟶ 𝟭 D := Localization.liftNatTrans L W _ L _ _ τ
  have ht : t.app (L.obj Z) = 𝟙 _ := by
    refine (Localization.liftNatTrans_app L W _ L _ (𝟭 D) τ Z).trans ?_
    have h : L.map (hZ.to_ Z) = 𝟙 _ := (congrArg L.map (hZ.eq_of_src _ _)).trans (L.map_id Z)
    exact (Category.id_comp _).trans ((Category.comp_id _).trans h)
  exact ⟨⟨⟨t.app Y⟩, fun f => (Category.id_comp f).symm.trans
    ((congrArg (· ≫ f) ht.symm).trans ((t.naturality f).symm.trans (Category.id_comp _)))⟩⟩

/-- A localization functor sends a zero object to a zero object. -/
theorem isZero_localization (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] {Z : C}
    (hZ : IsZero Z) : IsZero (L.obj Z) :=
  ⟨nonempty_unique_localization L W hZ, fun Y =>
    (nonempty_unique_localization L.op W.op hZ.op (Opposite.op Y)).map fun u =>
      ⟨⟨u.default.unop⟩, fun f => congrArg Quiver.Hom.unop (u.uniq f.op)⟩⟩

/-! ### The stable equivalences of symmetric spectra -/

/-- Identities are stable equivalences. -/
instance containsIdentities_stableEquivalences :
    (SSet.SymmetricSpectrum.stableEquivalences.{u}).ContainsIdentities where
  id_mem X := fun E _ _ => ⟨fun a => ⟨a, congrArg _ (Category.id_comp a)⟩, fun b b' h => by
    rwa [Category.id_comp, Category.id_comp] at h⟩

/-- The trivial spectrum is a zero object of symmetric spectra. -/
theorem isZero_trivialSpectrum : IsZero SSet.SymmetricSpectrum.trivial.{u} :=
  ⟨fun X => ⟨⟨⟨SSet.SymmetricSpectrum.fromTrivial X⟩, fun _ => trivial_hom_ext⟩⟩,
    fun X => ⟨⟨⟨toTrivial X⟩, fun _ => SSet.SymmetricSpectrum.Hom.ext (funext fun _ =>
      SemiCartesianMonoidalCategory.toUnit_unique _ _)⟩⟩⟩

end ComplementaryLemmas.SymmetricSmash
