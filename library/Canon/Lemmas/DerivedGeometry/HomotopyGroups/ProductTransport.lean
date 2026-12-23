import Canon.DerivedGeometry.HomotopyClasses
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Products of a functor to spaces along isomorphisms of the index

For Kan complexes the classes of maps from all simplicial sets detect homotopy equivalences, and
a functor to spaces acts functorially on them; so whether a pair of morphisms goes to a product
decomposition depends on it only up to isomorphism.

## Main results

* `DerivedGeometry.takesToProduct_of_iso`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet

namespace DerivedGeometry

/-- Maps into a Kan complex of one class are homotopic. -/
theorem nonempty_homotopy_of_classOf_eq {K X : SSet.{u}} [KanComplex X] {g g' : K ⟶ X}
    (h : classOf K g = classOf K g') : Nonempty (SSet.Homotopy g g') := by
  suffices ∀ v w, Relation.EqvGen π₀Rel v w →
      Nonempty (SSet.Homotopy ((homEquiv' K X).symm v) ((homEquiv' K X).symm w)) by
    simpa using this _ _ ((π₀.mk_eq_mk_iff _ _).1 h)
  intro v w hvw
  induction hvw with
  | rel v w hvw =>
    obtain ⟨E⟩ := hvw
    obtain ⟨H, hH⟩ := exists_mapEdge E.edge
    exact ⟨{ h := H
             h₀ := (homEquiv' K X).eq_symm_apply.2
               ((δ_one_mapEdge H).symm.trans ((congrArg _ hH).trans E.src_eq))
             h₁ := (homEquiv' K X).eq_symm_apply.2
               ((δ_zero_mapEdge H).symm.trans ((congrArg _ hH).trans E.tgt_eq))
             rel := by ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩; exact hx.elim }⟩
  | refl v => exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  | symm v w _ ih => exact SSet.KanHomotopy.homotopy_symm ih
  | trans v w z _ _ ih ih' => exact SSet.KanHomotopy.homotopy_trans ih ih'

/-- A pair of maps of Kan complexes that induces bijections to pairs of classes of maps from every
simplicial set is a homotopy equivalence to the product. -/
theorem isHomotopyEquivalence_lift {X Y Z : SSet.{u}} [KanComplex X] [KanComplex Y] [KanComplex Z]
    {f : Z ⟶ X} {g : Z ⟶ Y}
    (h : ∀ K : SSet.{u}, Function.Bijective fun c : π₀ (sHom K Z) =>
      (classMap K f c, classMap K g c)) :
    InfinityCat.IsHomotopyEquivalence (lift f g) := by
  obtain ⟨c, hc⟩ := (h (X ⊗ Y)).2 (classOf _ (fst X Y), classOf _ (snd X Y))
  obtain ⟨r, rfl⟩ := classOf_surjective _ c
  simp only [classMap_classOf, Prod.mk.injEq] at hc
  obtain ⟨H₁⟩ := nonempty_homotopy_of_classOf_eq hc.1
  obtain ⟨H₂⟩ := nonempty_homotopy_of_classOf_eq hc.2
  refine ⟨r, ?_, ⟨{ h := lift H₁.h H₂.h, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
  · refine nonempty_homotopy_of_classOf_eq ((h Z).1 ?_)
    simp only [classMap_classOf, Prod.mk.injEq, Category.id_comp, Category.assoc]
    constructor
    · exact (classOf_comp_eq_of_homotopy Z (lift f g) H₁).trans (congrArg _ (lift_fst f g))
    · exact (classOf_comp_eq_of_homotopy Z (lift f g) H₂).trans (congrArg _ (lift_snd f g))
  · rw [comp_lift, H₁.h₀, H₂.h₀, comp_lift]; rfl
  · rw [comp_lift, H₁.h₁, H₂.h₁]; exact lift_fst_snd
  · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩ <;> exact hx.elim

variable {C : Type} [Category.{u} C] (p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u})

/-- A functor to spaces takes `i` and `j` to a product as soon as it takes their composites with
an isomorphism to a product. -/
theorem takesToProduct_of_iso {a b c c' : C} {i : a ⟶ c} {j : b ⟶ c} {i' : a ⟶ c'}
    {j' : b ⟶ c'} (σ : c ≅ c') (hi : i ≫ σ.hom = i') (hj : j ≫ σ.hom = j')
    (h : TakesToProduct p i' j') : TakesToProduct p i j := by
  have : SSet.KanComplex (spaceAt p a) := (kanObj p (op a)).property
  have : SSet.KanComplex (spaceAt p b) := (kanObj p (op b)).property
  have : SSet.KanComplex (spaceAt p c) := (kanObj p (op c)).property
  refine isHomotopyEquivalence_lift fun K => ?_
  let F := valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K) p
  have hm : ∀ {x y : C} (f : x ⟶ y) (t : π₀ (sHom K (spaceAt p y))),
      classMap K (spaceMap p f) t = F.map f.op t := fun {x y} f t =>
    (ConcreteCategory.congr_hom
      (valuesFunctor_map_op (isConstantOnEdges_homotopyClassesFunctor K) p f) t).symm
  have hi' : i = i' ≫ σ.inv := by rw [← hi, Category.assoc, σ.hom_inv_id, Category.comp_id]
  have hj' : j = j' ≫ σ.inv := by rw [← hj, Category.assoc, σ.hom_inv_id, Category.comp_id]
  have e : (fun t => (classMap K (spaceMap p i) t, classMap K (spaceMap p j) t)) =
      (fun t => (classMap K (spaceMap p i') t, classMap K (spaceMap p j') t)) ∘
        F.map σ.inv.op := by
    funext t
    simp only [hm]
    rw [hi', hj', op_comp, op_comp]
    exact Prod.ext (Functor.map_comp_apply F _ _ t) (Functor.map_comp_apply F _ _ t)
  rw [e]
  exact (bijective_classesOfProduct K h).comp
    ((isIso_iff_bijective (F.map σ.inv.op)).1 inferInstance)

end DerivedGeometry
