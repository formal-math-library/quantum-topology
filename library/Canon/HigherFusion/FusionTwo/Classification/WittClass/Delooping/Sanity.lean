import Canon.HigherFusion.FusionTwo.Classification.WittClass.Delooping
import Canon.HigherFusion.FusionTwo.Classification.NondegenerateSpace.Sanity
import Canon.HigherFusion.FusionTwo.Classification.Witt.Sanity
import Canon.Lemmas.FurtherNotions.CubicLines
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tests for the one-object delooping

* The delooping of `A` has one object, and `A` is naturally equivalent, as a braided category
  over `sVect`, to the endomorphisms of the unit of its delooping, which is universal with this.
* Deloopings are equivalent exactly when the categories are, and the functor is fully faithful in
  the sense of homotopy theory.  Super vector spaces and their product with the toric code have
  inequivalent deloopings, as have some category and its reverse, with the inverse braiding.
-/

namespace HigherFusion.DeloopingSanity

open CategoryTheory ShortProofs.HigherFusion.WittVertices FurtherNotions.ReverseBraiding

universe u

section Delooping

variable {k : Type u} [Field k]

/-- A functor with a universal map from each `A` to the endomorphisms of the unit of its value is
left adjoint to taking endomorphisms of the unit. -/
noncomputable def adjunctionOf {F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0}
    (η : 𝟭 (SVectNondegenerate k) ⟶ F ⋙ WittContext.endUnitFunctor)
    (h : ∀ A X (f : A ⟶ WittContext.endUnitFunctor.obj X),
      ∃! Φ : F.obj A ⟶ X, η.app A ≫ WittContext.endUnitFunctor.map Φ = f) :
    F ⊣ WittContext.endUnitFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X => Equiv.ofBijective (fun Φ => η.app A ≫ WittContext.endUnitFunctor.map Φ)
        (Function.bijective_iff_existsUnique _ |>.2 (h A X))
      homEquiv_naturality_left_symm := fun {A' A X} f g => by
        refine (Equiv.symm_apply_eq _).2 ?_
        change f ≫ g = η.app A' ≫ WittContext.endUnitFunctor.map (F.map f ≫ _)
        rw [Functor.map_comp, ← Category.assoc, ← Functor.comp_map, ← η.naturality, Category.assoc]
        exact congrArg (f ≫ ·) (Equiv.apply_symm_apply (Equiv.ofBijective _
          (Function.bijective_iff_existsUnique _ |>.2 (h A X))) g).symm
      homEquiv_naturality_right := fun {A X Y} f g => by
        change η.app A ≫ WittContext.endUnitFunctor.map (f ≫ g) = (η.app A ≫ _) ≫ _
        rw [Functor.map_comp, Category.assoc] }

variable (k) in
/-- The delooping is left adjoint to taking endomorphisms of the unit. -/
noncomputable def adjunction : delooping k ⊣ WittContext.endUnitFunctor :=
  adjunctionOf (exists_delooping k).choose_spec.choose fun A =>
    ((exists_delooping k).choose_spec.choose_spec A).2

/-- The delooping has one object, the unit. -/
theorem delooping_object_eq_unit (A : SVectNondegenerate k)
    (x : ((delooping k).obj A).1.toGrayCat.hom 0 0) :
    x = ((delooping k).obj A).1.toGrayCat.unit 0 :=
  ((exists_delooping k).choose_spec.choose_spec A).1 _ _

variable (k) in
/-- A category is the endomorphisms of the unit of its delooping, naturally: the components are
braided equivalences compatible with the maps from `sVect`. -/
theorem nonempty_natTrans_endUnit_delooping :
    Nonempty (𝟭 (SVectNondegenerate k) ⟶ delooping k ⋙ WittContext.endUnitFunctor) :=
  ⟨(adjunction k).unit⟩

/-- The delooping of `A` is the universal context with `A` as endomorphisms of its unit. -/
theorem existsUnique_delooping_hom {A : SVectNondegenerate k} {X : WittContext.{u, u} k 0}
    (f : A ⟶ WittContext.endUnitFunctor.obj X) :
    ∃! Φ : (delooping k).obj A ⟶ X,
      (adjunction k).unit.app A ≫ WittContext.endUnitFunctor.map Φ = f := by
  refine ⟨((adjunction k).homEquiv A X).symm f, ?_, fun Φ h => ?_⟩
  · exact ((adjunction k).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ f)
  · exact (Equiv.eq_symm_apply _).2 (((adjunction k).homEquiv_unit _ _ _).trans h)

/-- **No choice.** Every functor with the universal property of the delooping is isomorphic to
it. -/
theorem nonempty_iso_delooping {F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0}
    (η : 𝟭 (SVectNondegenerate k) ⟶ F ⋙ WittContext.endUnitFunctor)
    (h : ∀ A X (f : A ⟶ WittContext.endUnitFunctor.obj X),
      ∃! Φ : F.obj A ⟶ X, η.app A ≫ WittContext.endUnitFunctor.map Φ = f) :
    Nonempty (F ≅ delooping k) :=
  ⟨(adjunctionOf η h).leftAdjointUniq (adjunction k)⟩

/-- **An explicit model.** The delooping of `A` is the linear Gray monoid whose 1-morphisms are the
words of objects of `A`, composed by concatenation, with the braiding as interchange. -/
theorem nonempty_iso_positiveContext (A : SVectNondegenerate k) :
    Nonempty ((delooping k).obj A ≅ positiveContext A) := by
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_delooping_hom (toPositiveUnit A)
  let Ψ : positiveContext A ⟶ (delooping k).obj A := positiveExtendHom ((adjunction k).unit.app A)
  have hΨ : toPositiveUnit A ≫ WittContext.endUnitFunctor.map Ψ = (adjunction k).unit.app A :=
    compPositive_positiveExtendHom _
  refine ⟨⟨Φ, Ψ, (existsUnique_delooping_hom ((adjunction k).unit.app A)).unique ?_ ?_,
    compPositive_injective ?_⟩⟩
  · rw [Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) hΦ).trans hΨ
  · exact (congrArg (_ ≫ ·) (WittContext.endUnitFunctor.map_id _)).trans (Category.comp_id _)
  · refine (compPositive_comp _ _).trans (Eq.trans ?_ (compPositive_id A).symm)
    exact (congrArg (· ≫ _) hΨ).trans hΦ

/-- The delooping carries the parity to the parity. -/
theorem delooping_map_parity (A : SVectNondegenerate k) :
    (delooping k).map (SVectNondegenerate.parityAction.app A) =
      (WittContext.parityAction 0).app ((delooping k).obj A) := by
  have h (X : WittContext.{u, u} k 0) :
      WittContext.endUnitFunctor.map ((WittContext.parityAction 0).app X) =
        SVectNondegenerate.parityAction.app (WittContext.endUnitFunctor.obj X) :=
    SVectNondegenerate.Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun _ => HEq.rfl
  refine (existsUnique_delooping_hom _).unique ((adjunction k).unit.naturality _).symm
    ((congrArg ((adjunction k).unit.app A ≫ ·) (h _)).trans
      (SVectNondegenerate.parityAction.naturality ((adjunction k).unit.app A)))

/-- Two deloopings are equivalent exactly when the categories are. -/
theorem nonempty_delooping_hom_iff (A B : SVectNondegenerate k) :
    Nonempty ((delooping k).obj A ⟶ (delooping k).obj B) ↔ Nonempty (A ⟶ B) := by
  refine ⟨fun ⟨Φ⟩ => ?_, fun ⟨f⟩ => ⟨(delooping k).map f⟩⟩
  obtain ⟨g⟩ := SVectNondegenerateSanity.nonempty_hom_symm ⟨(adjunction k).unit.app B⟩
  exact ⟨(adjunction k).unit.app A ≫ WittContext.endUnitFunctor.map Φ ≫ g⟩

variable (k) in
/-- **Full faithfulness.** The delooping is an equivalence from the space of compatible braided
equivalences to the space of equivalences between contexts on one object. -/
theorem isWeakEquivalence_nerveMap_delooping :
    HigherCat.IsWeakEquivalence (nerveMap (delooping k)) :=
  HigherCat.isWeakEquivalence_nerveMap_of_adjunction (adjunction k)

end Delooping

/-- Outside characteristic two super vector spaces and their product with the toric code have
inequivalent deloopings. -/
theorem isEmpty_delooping_hom {k : Type 1} [Field k] (h2 : (2 : k) ≠ 0) :
    IsEmpty ((delooping k).obj (SVectNondegenerateSanity.superObj k) ⟶
      (delooping k).obj (SVectNondegenerateSanity.toricObj k h2)) := by
  rw [← not_nonempty_iff, nonempty_delooping_hom_iff, not_nonempty_iff]
  exact SVectNondegenerateSanity.isEmpty_superObj_toricObj h2

/-- The direction of the braiding matters: some category and its reverse, with the inverse braiding,
have inequivalent deloopings. -/
theorem exists_isEmpty_delooping_hom_reverse :
    ∃ (k : Type 1) (_ : Field k) (A : SVectNondegenerate k),
      IsEmpty ((delooping k).obj A ⟶ (delooping k).obj ((reverse k).obj A)) := by
  obtain ⟨χ, hχ⟩ := exists_character
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨ULift.{1} (ZMod 7), inferInstance, cubic hχ, ?_⟩
  rw [← not_nonempty_iff, nonempty_delooping_hom_iff]
  exact fun ⟨f⟩ => not_nonempty_hom_of_reverse hχ _ f (𝟙 _)

end HigherFusion.DeloopingSanity
