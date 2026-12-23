import Canon.Lemmas.AffineGroup.Cohomological.Dimension
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Localisation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Underlying
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.StableCriterion
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# The homotopy categories of complexes of representations and of sections

A map from the derived category of representations to the sections over the trivial torsors that
restricts on complexes to the comparison induces an equivalence of homotopy categories, as soon
as the sections are stable and complexes have the adjunction and exactness properties of the
criterion `Comod.isEquivalence_of_isStableCategory`.

## Main results

* `DerivedGeometry.ComoduleTuple.exists_derivedCategory_iso_toSectionsHo`: the induced functor;
* `DerivedGeometry.ComoduleTuple.isEquivalence_mapHomotopyCategory`.
-/

universe w u

open CategoryTheory Limits Pretriangulated Opposite Simplicial SSet InfinityCat
  InfinityFoundations

noncomputable section

namespace DerivedGeometry.ComoduleTuple

open TrivialTorsors SSet.Truncated

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [HasDerivedCategory.{w} (Comod.{u, u, u} k H)] [HasDerivedCategory.{w} (ModuleCat.{u} k)]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

omit [Algebra.FiniteType k H] [HasDerivedCategory.{w} (ModuleCat.{u} k)] in
/-- A map from the derived category of representations to the sections that restricts on
complexes to the comparison is, on homotopy categories, a functor from the derived category of
comodules that gives the sections of complexes. -/
theorem exists_derivedCategory_iso_toSectionsHo (h : IsDerivedRepresentationCategory k H p l)
    (l₀ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1}))
    (h₀ : l₀ ≫ (underlying p).ι = (underlying (ComoduleTuple.proj k H)).ι ≫ l)
    [Quasicategory (underlying p : SSet.{u + 1})]
    (g : (underlying p : SSet.{u + 1}) ⟶ (underlying (sectionsProj k H) : SSet.{u + 1}))
    [Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1})]
    (hg : AreNaturallyEquivalent (((underlyingIso k H).hom ≫ l₀) ≫ g) (toSectionsUnderlying k H)) :
    ∃ e : ((truncation 2).obj (underlying p : SSet.{u + 1})).HomotopyCategory ≌
        DerivedCategory (Comod.{u, u, u} k H),
      Nonempty (toCochainFunctor k H ⋙ DerivedCategory.Q ⋙
        e.inverse ⋙ mapHomotopyCategory ((truncation 2).map g) ≅ toSectionsHo k H) := by
  obtain ⟨G, e, hG, ⟨i⟩⟩ := h.exists_equivalence_derivedCategory l₀ h₀
  let ι : Point k H ⥤ ((truncation 2).obj (nerve (Point k H))).HomotopyCategory :=
    { obj := fun X => HomotopyCategory.mk (nerveEquiv.symm X)
      map := fun f => HomotopyCategory.homMk (nerve.edgeMk f).toTruncated
      map_id := fun X => (congrArg (fun e : SSet.Edge _ _ => HomotopyCategory.homMk e.toTruncated)
        (nerve.edgeMk_id X)).trans (HomotopyCategory.homMk_id _)
      map_comp := fun f g => (HomotopyCategory.homMk_comp_homMk
        ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some.toTruncated).symm }
  have hl : G = ι ⋙ mapHomotopyCategory ((truncation 2).map ((underlyingIso k H).hom ≫ l₀)) :=
    CategoryTheory.Functor.ext (fun X => congrArg Arrow.leftFunc.obj (hG (𝟙 X))) fun X Y f => by
      obtain ⟨_, _, e₃⟩ := Arrow.mk_eq_mk_iff _ _ |>.1 (hG f)
      exact e₃
  obtain ⟨θ⟩ := hg.nonempty_iso_hoFunctor
  let Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
      hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}) :=
    e.inverse ⋙ mapHomotopyCategory ((truncation 2).map g)
  exact ⟨e,
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i.symm Φ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm _ ≪≫
          Functor.leftUnitor _) ≪≫
      eqToIso (congrArg (· ⋙ mapHomotopyCategory ((truncation 2).map g)) hl) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ι
        (eqToIso (show mapHomotopyCategory ((truncation 2).map ((underlyingIso k H).hom ≫ l₀)) ⋙
            mapHomotopyCategory ((truncation 2).map g) =
            (hoFunctor.map (((underlyingIso k H).hom ≫ l₀) ≫ g)).toFunctor from
          (congrArg Cat.Hom.toFunctor
            (hoFunctor.map_comp ((underlyingIso k H).hom ≫ l₀) g)).symm) ≪≫ θ) ≪≫
      eqToIso rfl⟩⟩

/-- **A comparison that restricts to the sections of complexes is an equivalence of homotopy
categories.** -/
theorem isEquivalence_mapHomotopyCategory (h : IsDerivedRepresentationCategory k H p l)
    (l₀ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1}))
    (h₀ : l₀ ≫ (underlying p).ι = (underlying (ComoduleTuple.proj k H)).ι ≫ l)
    [Quasicategory (underlying p : SSet.{u + 1})]
    (g : (underlying p : SSet.{u + 1}) ⟶ (underlying (sectionsProj k H) : SSet.{u + 1}))
    (hg : AreNaturallyEquivalent (((underlyingIso k H).hom ≫ l₀) ≫ g) (toSectionsUnderlying k H))
    (hC : IsStableCategory (underlying (sectionsProj k H) : SSet.{u + 1}))
    {U : hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}) ⥤
      DerivedCategory (ModuleCat.{u} k)}
    (hcons : ∀ {X Y} (f : X ⟶ Y), IsIso (U.map f) → IsIso f)
    (hU : ∀ (Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
        hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})),
      Nonempty (toCochainFunctor k H ⋙ DerivedCategory.Q ⋙ Φ ≅ toSectionsHo k H) →
      ∃ α : Φ ⋙ U ≅ Comod.forgetDerived k H, ∀ X W, Function.Bijective
        (Comod.valueAtCofree Φ α : (X ⟶ Φ.obj ((Comod.cofreeDerived k H).obj W)) → _))
    (hsum : ∀ (Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
        hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})),
      Nonempty (toCochainFunctor k H ⋙ DerivedCategory.Q ⋙ Φ ≅ toSectionsHo k H) →
      ∀ [Preadditive (hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}))]
        [HasShift (hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})) ℤ]
        (_ : SuspensionIso (underlying (sectionsProj k H) : SSet.{u + 1})
          (shiftFunctor (hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})) (1 : ℤ))),
        Φ.Additive ∧
        (∀ T : Triangle (DerivedCategory (Comod.{u, u, u} k H)), T ∈ distTriang _ →
          ∀ (X : hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}))
            (f : X ⟶ Φ.obj T.obj₂), f ≫ Φ.map T.mor₂ = 0 → ∃ g, g ≫ Φ.map T.mor₁ = f) ∧
        ∀ Y : DerivedCategory (Comod.{u, u, u} k H),
          Nonempty ((Φ.obj (Y⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ≅ Φ.obj Y)) :
    (mapHomotopyCategory ((truncation 2).map g)).IsEquivalence := by
  have := hC.quasicategory
  obtain ⟨e, hΦ⟩ := exists_derivedCategory_iso_toSectionsHo h l₀ h₀ g hg
  let Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
      hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}) :=
    e.inverse ⋙ mapHomotopyCategory ((truncation 2).map g)
  obtain ⟨α, hP⟩ := hU Φ hΦ
  have : Φ.IsEquivalence := Comod.isEquivalence_of_isStableCategory hC Φ α hP hcons
    (AffineGroup.exists_hasInjectiveDimensionLT k H) (hsum Φ hΦ)
  have : (e.inverse ⋙ mapHomotopyCategory ((truncation 2).map g)).IsEquivalence := this
  exact Functor.isEquivalence_of_comp_left e.inverse _

end DerivedGeometry.ComoduleTuple
