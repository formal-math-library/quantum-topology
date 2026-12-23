import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalClasses
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalEvaluation
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Maps out of the operators in the localisation and in the crystals

A map from a localisation of complexes of modules over the operators to the coCartesian sections
that extends the crystals is bijective on the morphisms out of each shift of the operators, if
the crystals corepresent evaluation at the universal point.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.bijective_map_hoObj_operatorsComplex`;
* `DerivedGeometry.SmoothCrystals.PointModels.exists_d_eq_of_subsingleton`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat CobordismGeneral.Localisation
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace CategoryTheory.Functor

/-- A functor is bijective on the morphisms out of an object once it is so on those to an
isomorphic object. -/
theorem bijective_map_of_iso {B C : Type*} [Category B] [Category C] (L : B ⥤ C) {S X Y : B}
    (e : X ≅ Y) (h : Function.Bijective (L.map : (S ⟶ X) → _)) :
    Function.Bijective (L.map : (S ⟶ Y) → _) := by
  refine ⟨fun g g' hg => (cancel_mono e.inv).1 (h.1 (by simp [hg])), fun η => ?_⟩
  obtain ⟨g, hg⟩ := h.2 (η ≫ L.map e.inv)
  exact ⟨g ≫ e.hom, by rw [L.map_comp, hg, Category.assoc, ← L.map_comp, e.inv_hom_id, L.map_id,
    Category.comp_id]⟩

/-- A functor is bijective on morphisms between two objects if, after an embedding by classes out
of a third object, the classes of representatives are all the classes and determine them. -/
theorem bijective_map_of_representatives {B C D T : Type*} [Category B] [Category C] [Category D]
    (L : B ⥤ C) (q : C ⥤ D) {S X : B} {S' X' : C} (εS : L.obj S ≅ S') (εX : L.obj X ≅ X')
    {M : D} (f : M ⟶ q.obj S') (I : T → (S ⟶ X)) (J : T → (S' ⟶ X'))
    (hnat : ∀ t, L.map (I t) ≫ εX.hom = εS.hom ≫ J t) (hI : Function.Surjective I)
    (hq : Function.Injective fun g : S' ⟶ X' => f ≫ q.map g)
    (hsurj : ∀ ξ : M ⟶ q.obj X', ∃ t, f ≫ q.map (J t) = ξ)
    (hinj : ∀ t t', f ≫ q.map (J t) = f ≫ q.map (J t') → I t = I t') :
    Function.Bijective (L.map : (S ⟶ X) → _) := by
  have hJ : ∀ t, εS.inv ≫ L.map (I t) ≫ εX.hom = J t := fun t => by
    rw [hnat, Iso.inv_hom_id_assoc]
  refine ⟨fun g g' hg => ?_, fun η => ?_⟩
  · obtain ⟨t, rfl⟩ := hI g
    obtain ⟨t', rfl⟩ := hI g'
    exact hinj t t' (by rw [← hJ, ← hJ, hg])
  · obtain ⟨t, ht⟩ := hsurj (f ≫ q.map (εS.inv ≫ η ≫ εX.hom))
    have h : J t = εS.inv ≫ η ≫ εX.hom := hq ht
    exact ⟨I t, (cancel_mono εX.hom).1 ((hnat t).trans (by rw [h, Iso.hom_inv_id_assoc]))⟩

end CategoryTheory.Functor

namespace CategoryTheory

/-- Identifications cancel in the middle of a composite. -/
theorem comp_eqToHom_comp_conj {C : Type*} [Category C] {X Y Y' Z Z' : C} (a : X ⟶ Y)
    (p : Y = Y') (b : Y ⟶ Z) (q : Z = Z') :
    (a ≫ eqToHom p) ≫ eqToHom p.symm ≫ b ≫ eqToHom q = (a ≫ b) ≫ eqToHom q := by
  subst p q
  simp

/-- Identifications cancel around composites that are equal. -/
theorem comp_eq_of_comp_eqToHom_conj {C : Type*} [Category C] {X Y Y' Z Z' : C} {a : X ⟶ Y}
    {p : Y = Y'} {b b' : Y ⟶ Z} {q : Z = Z'}
    (h : (a ≫ eqToHom p) ≫ eqToHom p.symm ≫ b ≫ eqToHom q =
      (a ≫ eqToHom p) ≫ eqToHom p.symm ≫ b' ≫ eqToHom q) : a ≫ b = a ≫ b' := by
  subst p q
  simpa using h

end CategoryTheory

namespace InfinityCat

/-- Homotopic edges have one class in the homotopy category. -/
theorem homMk_eq_of_homotopicL {X : SSet.{u}} {x y : X _⦋0⦌} {e e' : Edge x y}
    (h : Truncated.HomotopicL e.toTruncated e'.toTruncated) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨t⟩ := h
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm).trans
      (HomotopyCategory.homMk_comp_homMk t))

end InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] {Q : PointModels k R}

attribute [local instance] functionsModule

/-- The crystal of a map at the universal point is the class of the map of modules there. -/
theorem classesMap_evalUniversal_crystalSections (hQ : Q.IsResolved)
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (φ : L ⟶ L') :
    InfinityCat.classesMap Q.evalUniversal
        (HomotopyCategory.homMk ((nerve.edgeMk φ).map (crystalSections hQ)).toTruncated) =
      eqToHom (congrArg LeftClass.hoObj (Q.evalUniversal_crystalSections hQ L)) ≫
        moduleClass (R := Q.universalAlg) (Q.universalModules.map φ).hom ≫
          eqToHom (congrArg LeftClass.hoObj (Q.evalUniversal_crystalSections hQ L').symm) := by
  refine (TwoCells.eqToHom_homMk_eqToHom _ _ ?_ _ _).symm
  refine (toModuleCategory_edge (R := Q.universalAlg) (Q.universalModules.map φ).hom).symm.trans ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (crystalSections_evalUniversal hQ)
    (op ⦋1⦌)) (ComposableArrows.mk₁ φ)
  refine Eq.trans ?_ h.symm
  refine congrArg ((toModuleCategory Q.universalAlg).app (op ⦋1⦌))
    (congrArg ((CoherentNerve.ofNerve (semifreeModules Q.universalAlg).Obj).app (op ⦋1⦌)) ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A map out of a localisation that extends the crystals is bijective on the morphisms out of
the shifts of the operators. -/
theorem bijective_map_hoObj_operatorsComplex (hQ : Q.IsResolved)
    (hC : CorepresentsEvaluation hQ) [Quasicategory Q.sections] {LA : SSet.{u + 1}}
    [Quasicategory LA]
    {i : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶ LA}
    (hi : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) i)
    {F : LA ⟶ Q.sections} (hF : NatEquiv (i ≫ F) (crystalSections hQ)) (n : ℤ)
    (Y : ((truncation 2).obj LA).HomotopyCategory) :
    Function.Bijective ((mapHomotopyCategory ((truncation 2).map F)).map :
      (LeftClass.hoObj (i.app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n))) ⟶ Y) → _) := by
  have := quasicategory_moduleCategory Q.universalAlg
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
  obtain ⟨a, ⟨ey⟩⟩ := exists_vertexIso_of_isLocalizationAt hi y
  obtain ⟨L, rfl⟩ : ∃ L, ComposableArrows.mk₀ L = a := ⟨a.obj 0, ComposableArrows.ext₀ rfl⟩
  refine Functor.bijective_map_of_iso _ ey ?_
  obtain ⟨ε⟩ := (areNaturallyEquivalent_of_natEquiv hF).nonempty_iso_hoFunctor
  obtain ⟨f, hf⟩ := Q.exists_isUnitCycle n
  refine Functor.bijective_map_of_representatives _
    (mapHomotopyCategory ((truncation 2).map Q.evalUniversal))
    (ε.app (LeftClass.hoObj (ComposableArrows.mk₀ (operatorsComplex n))))
    (ε.app (LeftClass.hoObj (ComposableArrows.mk₀ L)))
    (moduleClass (R := Q.universalAlg) f ≫ eqToHom (congrArg LeftClass.hoObj
      (Q.evalUniversal_crystalSections hQ (operatorsComplex n)).symm))
    (fun φ : operatorsComplex n ⟶ L => HomotopyCategory.homMk ((nerve.edgeMk φ).map i).toTruncated)
    (fun φ => HomotopyCategory.homMk ((nerve.edgeMk φ).map (crystalSections hQ)).toTruncated)
    (fun φ => ε.hom.naturality (HomotopyCategory.homMk (nerve.edgeMk φ).toTruncated)) ?_ ?_ ?_ ?_
  · intro g
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨φ, hφ⟩ := exists_homotopicL_of_surjective hi
      (fun ψ => ModuleCat.exists_Q_map_eq_of_singleRing ψ) e
    exact ⟨φ, homMk_eq_of_homotopicL hφ⟩
  · intro g g' h
    exact (hC n f hf _).1 (((Category.assoc _ _ _).symm.trans h).trans (Category.assoc _ _ _))
  · intro ξ
    obtain ⟨φ, hφ⟩ := exists_moduleClass_comp_eq hf
      (ξ ≫ eqToHom (congrArg LeftClass.hoObj (Q.evalUniversal_crystalSections hQ L)))
    refine ⟨φ, (congrArg (_ ≫ ·) (classesMap_evalUniversal_crystalSections hQ φ)).trans
      ((comp_eqToHom_comp_conj _ _ _ _).trans ?_)⟩
    refine (congrArg (· ≫ _) ((moduleClass_comp _ _).trans hφ)).trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (ξ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))
  · intro φ ψ h
    refine homMk_eq_of_homotopicL (homotopicL_of_Q_map_eq hi
      (Q_map_eq_of_moduleClass_comp_eq hf ?_))
    exact (moduleClass_comp _ _).symm.trans ((comp_eq_of_comp_eqToHom_conj
      ((congrArg (_ ≫ ·) (classesMap_evalUniversal_crystalSections hQ φ)).symm.trans
        (h.trans (congrArg (_ ≫ ·) (classesMap_evalUniversal_crystalSections hQ ψ))))).trans
      (moduleClass_comp _ _))

/-- When the shift of the operators has one class of maps to a complex in a localisation with a
map that extends the crystals, every cycle of the complex in that degree is a boundary. -/
theorem exists_d_eq_of_subsingleton (hQ : Q.IsResolved) [Quasicategory Q.sections]
    {LA : SSet.{u + 1}} [Quasicategory LA]
    {i : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶ LA}
    {F : LA ⟶ Q.sections} (hF : NatEquiv (i ≫ F) (crystalSections hQ)) (n : ℤ)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    [hS : Subsingleton (LeftClass.hoObj (i.app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))
      ⟶ LeftClass.hoObj (i.app (op ⦋0⦌) (ComposableArrows.mk₀ L)))]
    (c : L.X (-n)) (hc : (L.d (-n) (-n + 1)).hom c = 0) :
    ∃ b : L.X (-n - 1), (L.d (-n - 1) (-n)).hom b = c := by
  have := quasicategory_moduleCategory Q.universalAlg
  obtain ⟨φ, rfl⟩ := ModuleCat.exists_singleRing_hom c hc
  obtain ⟨ε⟩ := (areNaturallyEquivalent_of_natEquiv hF).nonempty_iso_hoFunctor
  obtain ⟨f, hf⟩ := Q.exists_isUnitCycle n
  let cl : (operatorsComplex n ⟶ L) →
      (LeftClass.hoObj (i.app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n))) ⟶
        LeftClass.hoObj (i.app (op ⦋0⦌) (ComposableArrows.mk₀ L))) := fun ψ =>
    HomotopyCategory.homMk ((nerve.edgeMk ψ).map i).toTruncated
  have hcs : HomotopyCategory.homMk ((nerve.edgeMk φ).map (crystalSections hQ)).toTruncated =
      HomotopyCategory.homMk ((nerve.edgeMk 0).map (crystalSections hQ)).toTruncated :=
    (cancel_epi (ε.app (LeftClass.hoObj (ComposableArrows.mk₀ (operatorsComplex n)))).hom).1
      (((ε.hom.naturality (HomotopyCategory.homMk (nerve.edgeMk φ).toTruncated)).symm.trans
        (congrArg (fun g => (mapHomotopyCategory ((truncation 2).map F)).map g ≫
          ε.hom.app (LeftClass.hoObj (ComposableArrows.mk₀ L)))
            (Subsingleton.elim (cl φ) (cl 0)))).trans
        (ε.hom.naturality (HomotopyCategory.homMk (nerve.edgeMk 0).toTruncated)))
  have h := congrArg (fun g => (moduleClass (R := Q.universalAlg) f ≫ eqToHom (congrArg
    LeftClass.hoObj (Q.evalUniversal_crystalSections hQ (operatorsComplex n)).symm)) ≫
      InfinityCat.classesMap Q.evalUniversal g) hcs
  obtain ⟨b, hb⟩ := exists_d_eq_of_moduleClass_comp_eq hf (φ := φ) (ψ := 0)
    ((moduleClass_comp _ _).symm.trans ((comp_eq_of_comp_eqToHom_conj
      ((congrArg (_ ≫ ·) (classesMap_evalUniversal_crystalSections hQ φ)).symm.trans
        (h.trans (congrArg (_ ≫ ·) (classesMap_evalUniversal_crystalSections hQ 0))))).trans
      (moduleClass_comp _ _)))
  exact ⟨b, hb.trans (sub_zero _)⟩

end DerivedGeometry.SmoothCrystals.PointModels

end
