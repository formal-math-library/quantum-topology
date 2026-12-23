/-
Strict symmetric monoidal functors induce maps of K-theory spectra.
-/
import Canon.AlgebraicTopology.Spectrum.Symmetric.Permutative

/-!
# K-theory of permutative categories is functorial

A functor between permutative categories that keeps the sum, the unit and the symmetry on the nose
induces a map of their K-theory spectra, compatibly with composition.

## Main results

All names are in `ComplementaryLemmas.StrictKTheory`.

* `IsStrict`: the functors considered.
* `sumFunctor`: the induced functor on sum diagrams; `sumFunctor_comp`, `sumFunctor_id`.
* `spectrumMap`: the induced map of K-theory spectra; `spectrumMap_comp`, `spectrumMap_id`.
-/

universe v v' v'' u u' u''

open CategoryTheory MonoidalCategory PermutativeCategory

noncomputable section

namespace ComplementaryLemmas.StrictKTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]

/-- A functor that keeps the sum, the unit and the symmetry on the nose. -/
structure IsStrict (F : C ⥤ D) : Prop where
  /-- The unit goes to the unit. -/
  unit : F.obj (𝟙_ C) = 𝟙_ D
  /-- A sum goes to the sum. -/
  tensor (X Y : C) : F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y
  /-- A sum of morphisms goes to the sum. -/
  map_tensor {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') : F.map (f ⊗ₘ g) =
    eqToHom (tensor X Y) ≫ (F.map f ⊗ₘ F.map g) ≫ eqToHom (tensor X' Y').symm
  /-- The symmetry goes to the symmetry. -/
  map_braiding (X Y : C) : F.map (β_ X Y).hom =
    eqToHom (tensor X Y) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ eqToHom (tensor Y X).symm

namespace IsStrict

variable {F : C ⥤ D} (hF : IsStrict F)

include hF

/-- Left whiskering goes to left whiskering. -/
theorem map_whiskerLeft (X : C) {Y Y' : C} (g : Y ⟶ Y') : F.map (X ◁ g) =
    eqToHom (hF.tensor X Y) ≫ (F.obj X ◁ F.map g) ≫ eqToHom (hF.tensor X Y').symm := by
  rw [← id_tensorHom, hF.map_tensor, F.map_id, id_tensorHom]

/-- Right whiskering goes to right whiskering. -/
theorem map_whiskerRight {X X' : C} (f : X ⟶ X') (Y : C) : F.map (f ▷ Y) =
    eqToHom (hF.tensor X Y) ≫ (F.map f ▷ F.obj Y) ≫ eqToHom (hF.tensor X' Y).symm := by
  rw [← tensorHom_id, hF.map_tensor, F.map_id, tensorHom_id]

end IsStrict

/-- The identity is strict. -/
theorem IsStrict.id : IsStrict (𝟭 C) where
  unit := rfl
  tensor _ _ := rfl
  map_tensor _ _ := by simp only [Functor.id_map, eqToHom_refl, Category.comp_id, Category.id_comp]
  map_braiding _ _ := by
    simp only [Functor.id_map, eqToHom_refl, Category.comp_id, Category.id_comp, Functor.id_obj]

/-- A composite of strict functors is strict. -/
theorem IsStrict.comp {E : Type u''} [Category.{v''} E] [MonoidalCategory E] [SymmetricCategory E]
    {F : C ⥤ D} {G : D ⥤ E} (hF : IsStrict F) (hG : IsStrict G) : IsStrict (F ⋙ G) where
  unit := (congrArg G.obj hF.unit).trans hG.unit
  tensor X Y := (congrArg G.obj (hF.tensor X Y)).trans (hG.tensor _ _)
  map_tensor f g := by
    rw [Functor.comp_map, hF.map_tensor, G.map_comp, G.map_comp, hG.map_tensor, eqToHom_map,
      eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl
  map_braiding X Y := by
    rw [Functor.comp_map, hF.map_braiding, G.map_comp, G.map_comp, hG.map_braiding, eqToHom_map,
      eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl

section SumDiagram

variable [PermutativeCategory C] [PermutativeCategory D] {F : C ⥤ D} (hF : IsStrict F)

/-- The image of a sum diagram under a strict functor. -/
def sumObj {A : FinBasedSet} (X : SumDiagram C A) : SumDiagram D A where
  X S := F.obj (X.X S)
  ρ S T h := eqToIso (hF.tensor _ _).symm ≪≫ F.mapIso (X.ρ S T h)
  X_empty := (congrArg F.obj X.X_empty).trans hF.unit
  ρ_empty S h := by
    rw [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, X.ρ_empty]
    simp only [PermutativeCategory.rightUnitor_hom, whiskerLeft_eqToHom, eqToHom_trans,
      eqToHom_map]
  ρ_comm S T h := by
    have h1 := congrArg F.map (X.ρ_comm S T h)
    rw [F.map_comp, F.map_comp, hF.map_braiding, eqToHom_map] at h1
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc] at h1 ⊢
    rw [← h1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  ρ_assoc S T U h₁ h₂ h₃ h₄ := by
    have h1 := congrArg F.map (X.ρ_assoc S T U h₁ h₂ h₃ h₄)
    rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, hF.map_whiskerRight, hF.map_whiskerLeft,
      eqToHom_map, PermutativeCategory.associator_hom, eqToHom_map] at h1
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, PermutativeCategory.associator_hom, eqToHom_trans_assoc] at h1 ⊢
    have h2 := congrArg (eqToHom (((hF.tensor _ _).trans
      (congrArg (· ⊗ F.obj (X.X U)) (hF.tensor (X.X S) (X.X T)))).symm) ≫ ·) h1
    simpa only [eqToHom_trans_assoc] using h2

/-- The image of a morphism of sum diagrams under a strict functor. -/
def sumMap {A : FinBasedSet} {X Y : SumDiagram C A} (f : SumDiagram.Hom X Y) :
    SumDiagram.Hom (sumObj hF X) (sumObj hF Y) where
  f S := F.map (f.f S)
  f_empty := by rw [f.f_empty, eqToHom_map]; rfl
  comm S T h := by
    have h1 := congrArg F.map (f.comm S T h)
    rw [F.map_comp, F.map_comp, hF.map_tensor] at h1
    simp only [sumObj, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc] at h1 ⊢
    rw [h1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The functor on sum diagrams induced by a strict functor**. -/
def sumFunctor (A : FinBasedSet) : SumDiagram C A ⥤ SumDiagram D A where
  obj := sumObj hF
  map := sumMap hF
  map_id X := SumDiagram.Hom.ext (funext fun S => F.map_id (X.X S))
  map_comp f g := SumDiagram.Hom.ext (funext fun S => F.map_comp (f.f S) (g.f S))

omit [PermutativeCategory C] in
/-- Two sum diagrams with the same objects and the same isomorphisms agree. -/
theorem sumDiagram_mk_congr {A : FinBasedSet} {X : Index A → C}
    {ρ ρ' : ∀ S T : Index A, Disjoint S.1 T.1 → (X S ⊗ X T ≅ X (S.union T))} (h : ρ = ρ')
    {h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'} :
    (⟨X, ρ, h₁, h₂, h₃, h₄⟩ : SumDiagram C A) = ⟨X, ρ', h₁', h₂', h₃', h₄'⟩ := by
  subst h; rfl

omit [PermutativeCategory C] in
/-- The components of the morphism of an equality of sum diagrams. -/
theorem eqToHom_f {A : FinBasedSet} {X Y : SumDiagram C A} (h : X = Y) (S : Index A) :
    SumDiagram.Hom.f (eqToHom h) S = eqToHom (congrArg (fun Z => Z.X S) h) := by
  subst h; rfl

omit [PermutativeCategory C] in
/-- Two functors to sum diagrams agree if their values have the same objects and isomorphisms and
their morphisms have the same components. -/
theorem functor_ext {B : Type*} [Category* B] {A : FinBasedSet} {P Q : B ⥤ SumDiagram C A}
    (h : ∀ X, P.obj X = Q.obj X) (h' : ∀ {X Y : B} (f : X ⟶ Y) (S : Index A),
      SumDiagram.Hom.f (P.map f) S = eqToHom (congrArg (fun Z => Z.X S) (h X)) ≫
        SumDiagram.Hom.f (Q.map f) S ≫ eqToHom (congrArg (fun Z => Z.X S) (h Y).symm)) : P = Q :=
  CategoryTheory.Functor.ext h fun X Y f => SumDiagram.Hom.ext (funext fun S => by
    rw [h' f S, ← eqToHom_f, ← eqToHom_f]
    rfl)

/-- The identity induces the identity. -/
theorem sumFunctor_id (A : FinBasedSet) : sumFunctor (IsStrict.id (C := C)) A = 𝟭 _ :=
  functor_ext (fun _ => sumDiagram_mk_congr (funext fun _ => funext fun _ => funext fun _ =>
    Iso.ext (Category.id_comp _))) fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {E : Type u''} [Category.{v''} E] [MonoidalCategory E] [SymmetricCategory E]
  [PermutativeCategory E] {G : D ⥤ E} (hG : IsStrict G)

/-- A composite induces the composite. -/
theorem sumFunctor_comp (A : FinBasedSet) :
    sumFunctor (hF.comp hG) A = sumFunctor hF A ⋙ sumFunctor hG A :=
  functor_ext (fun X => sumDiagram_mk_congr (funext fun S => funext fun T => funext fun h =>
    Iso.ext (by
      change eqToHom ((hF.comp hG).tensor _ _).symm ≫ G.map (F.map (X.ρ S T h).hom) =
        eqToHom (hG.tensor _ _).symm ≫
          G.map (eqToHom (hF.tensor _ _).symm ≫ F.map (X.ρ S T h).hom)
      rw [G.map_comp, eqToHom_map, eqToHom_trans_assoc]))) fun _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm

end SumDiagram

section Spectrum

variable {C : Type} [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [PermutativeCategory C] {D : Type} [SmallCategory D] [MonoidalCategory D] [SymmetricCategory D]
  [PermutativeCategory D] {F : C ⥤ D} (hF : IsStrict F)

/-- The induced map of the `Γ`-spaces. -/
def gammaMap : gammaCategory C ⋙ nerveFunctor ⟶ gammaCategory D ⋙ nerveFunctor where
  app A := nerveFunctor.map (sumFunctor hF A).toCatHom
  naturality _ _ _ := rfl

/-- The induced map of the levels of the K-theory spectra. -/
def levelMap (n : ℕ) : kTheoryLevel C n ⟶ kTheoryLevel D n where
  app k := ((gammaMap hF).app ((SSet.SymmetricSpectrum.sphereFinBased n).obj k)).app k
  naturality _ _ _ := rfl

/-- **The map of K-theory spectra induced by a strict functor**. -/
def spectrumMap : kTheory C ⟶ kTheory D where
  app n := levelMap hF n
  base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg (((gammaCategory D ⋙ nerveFunctor).map (ObjectProperty.homMk
      ⟨fun _ => ((SSet.SymmetricSpectrum.sphereFinBased n).obj k).obj.point, rfl⟩ :
        FinBasedSet.plus 0 ⟶ (SSet.SymmetricSpectrum.sphereFinBased n).obj k)).app k)
      (Subsingleton.elim (α := (nerve (SumDiagram D (FinBasedSet.plus 0))).obj k)
        (((gammaMap hF).app (FinBasedSet.plus 0)).app k
          (default : (nerve (SumDiagram C (FinBasedSet.plus 0))).obj k)) default))
  act _ _ := rfl
  σ _ := rfl

/-- The identity induces the identity of the K-theory spectrum. -/
theorem spectrumMap_id : spectrumMap (IsStrict.id (C := C)) = 𝟙 (kTheory C) :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ fun x => by
      change (nerveFunctor.map (sumFunctor IsStrict.id _).toCatHom).app k x = x
      rw [sumFunctor_id]
      rfl))

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [SymmetricCategory E]
  [PermutativeCategory E] {G : D ⥤ E} (hG : IsStrict G)

/-- A composite induces the composite of the maps of K-theory spectra. -/
theorem spectrumMap_comp : spectrumMap (hF.comp hG) = spectrumMap hF ≫ spectrumMap hG :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ fun x => by
      change (nerveFunctor.map (sumFunctor (hF.comp hG) _).toCatHom).app k x = _
      rw [sumFunctor_comp]
      rfl))

end Spectrum

end ComplementaryLemmas.StrictKTheory
