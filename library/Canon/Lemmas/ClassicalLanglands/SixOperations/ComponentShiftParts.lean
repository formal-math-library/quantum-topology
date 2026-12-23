import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties

/-!
# The parts of a componentwise shift

The componentwise shift of a module has, for each member `W i` of the cover, the extension of the
module from `W i`, shifted, as a retract, and every map between such a retract and the componentwise
shift of a module by other numbers factors through the retract there.

## Main results

* `ClassicalLanglands.exists_componentShift_retract`
* `ClassicalLanglands.PartRetract.comp_proj_incl`, `ClassicalLanglands.PartRetract.proj_incl_comp`
-/

noncomputable section

universe w w' u t

open CategoryTheory Limits TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X]
  {ι : Type t} {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
  (hcov : ⨆ i, W i = ⊤) [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (W i) R))]

/-- An object living on the member `i`, seen as a retract of another on that member. -/
structure PartRetract (i : ι) (A a : DerivedCategory (SheafOfModules.{u} R)) where
  /-- The inclusion. -/
  incl : a ⟶ A
  /-- The projection. -/
  proj : A ⟶ a
  incl_proj : incl ≫ proj = 𝟙 a
  isZero_restrict (l : ι) (h : l ≠ i) :
    IsZero ((restrictModules (W l) R).mapDerivedCategory.obj a)
  map_proj_incl : (restrictModules (W i) R).mapDerivedCategory.map (proj ≫ incl) = 𝟙 _

namespace PartRetract

variable {i : ι} {A a B b : DerivedCategory (SheafOfModules.{u} R)}
  (r : PartRetract (W := W) i A a) (s : PartRetract (W := W) i B b)

include hdisj hcov r in
/-- Maps out of a retract living on one member only see that member of the target. -/
theorem comp_proj_incl (z : a ⟶ B) : z ≫ s.proj ≫ s.incl = z := by
  have := finite_nonempty_of_cover hdisj hcov
  refine (nonemptyPartsSplitFamily (R := R) hdisj hcov).hom_ext fun l => ?_
  by_cases h : l.1 = i
  · obtain ⟨l, hl⟩ := l
    subst h
    rw [Functor.map_comp, s.map_proj_incl, Category.comp_id]
  · exact (r.isZero_restrict l.1 h).eq_of_src _ _

include hdisj hcov s in
/-- Maps into a retract living on one member only see that member of the source. -/
theorem proj_incl_comp (z : A ⟶ b) : r.proj ≫ r.incl ≫ z = z := by
  have := finite_nonempty_of_cover hdisj hcov
  refine (nonemptyPartsSplitFamily (R := R) hdisj hcov).hom_ext fun l => ?_
  by_cases h : l.1 = i
  · obtain ⟨l, hl⟩ := l
    subst h
    rw [← Category.assoc, Functor.map_comp, r.map_proj_incl, Category.id_comp]
  · exact (s.isZero_restrict l.1 h).eq_of_tgt _ _

/-- A retract carried along isomorphisms. -/
def ofIso {A' a' : DerivedCategory (SheafOfModules.{u} R)} (e : A ≅ A') (e' : a ≅ a') :
    PartRetract (W := W) i A' a' where
  incl := e'.inv ≫ r.incl ≫ e.hom
  proj := e.inv ≫ r.proj ≫ e'.hom
  incl_proj := by simp [reassoc_of% r.incl_proj]
  isZero_restrict l h := (r.isZero_restrict l h).of_iso (Functor.mapIso _ e'.symm)
  map_proj_incl := by
    have : (e.inv ≫ r.proj ≫ e'.hom) ≫ e'.inv ≫ r.incl ≫ e.hom =
        e.inv ≫ (r.proj ≫ r.incl) ≫ e.hom := by simp
    rw [this, Functor.map_comp, Functor.map_comp, r.map_proj_incl, Category.id_comp,
      ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]

end PartRetract

/-- The shifted part on a non-empty member is a retract of the componentwise shift. -/
def shiftedPartRetract (d : ι → ℤ) (i : {i // W i ≠ ⊥})
    (A : DerivedCategory (SheafOfModules.{u} R)) :
    PartRetract (W := W) i.1 ((componentShift R hdisj hcov d).obj A)
      ((shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)).obj A) :=
  haveI := finite_nonempty_of_cover hdisj hcov
  let f : {i // W i ≠ ⊥} → DerivedCategory (SheafOfModules.{u} R) := fun j =>
    (shiftedPart R (isClosed_of_cover hdisj hcov j.1) (d j.1)).obj A
  { incl := biproduct.ι f i
    proj := (componentShiftπ (R := R) hdisj hcov d i).app A
    incl_proj := biproduct.ι_π_self f i
    isZero_restrict := fun l h =>
      isZero_restrict_shiftedPart (isClosed_of_cover hdisj hcov i.1) (hdisj h) (d i.1) A
    map_proj_incl := by
      let F := (restrictModules (W i.1) R).mapDerivedCategory
      have hi := isIso_restrict_componentShiftπ (R := R) hdisj hcov d i le_rfl
      have : IsIso (F.map ((componentShiftπ (R := R) hdisj hcov d i).app A)) :=
        inferInstanceAs (IsIso ((Functor.whiskerRight (componentShiftπ (R := R) hdisj hcov d i)
          F).app A))
      refine (cancel_mono (F.map ((componentShiftπ (R := R) hdisj hcov d i).app A))).1 ?_
      refine ((F.map_comp _ _).symm.trans (congrArg F.map ?_)).trans (Category.id_comp _).symm
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (biproduct.ι_π_self f i)).trans (Category.comp_id _)) }

/-- On an empty member the zero object is a retract. -/
def zeroRetract {i : ι} (hi : W i = ⊥) (A : DerivedCategory (SheafOfModules.{u} R))
    {a : DerivedCategory (SheafOfModules.{u} R)} (ha : IsZero a) :
    PartRetract (W := W) i A a where
  incl := 0
  proj := 0
  incl_proj := ha.eq_of_src _ _
  isZero_restrict _ _ := Functor.map_isZero _ ha
  map_proj_incl := (isZero_derived_restrictSheafRing_of_eq_bot hi _).eq_of_src _ _

/-- A module isomorphic to the extension from `W i` of `M`, shifted by `d i`, is the part on
`W i` of the componentwise shift of `M`. -/
theorem exists_componentShift_retract (d : ι → ℤ) (i : ι) {M N : SheafOfModules.{u} R}
    (e : (extendFromOpen (W i) R).obj M ≅ N) :
    Nonempty (PartRetract (W := W) i
      ((componentShift R hdisj hcov d).obj ((DerivedCategory.singleFunctor _ 0).obj M))
      (((DerivedCategory.singleFunctor _ 0).obj N)⟦d i⟧)) := by
  by_cases hi : W i = ⊥
  · refine ⟨zeroRetract hi _
      (Functor.map_isZero _ (Functor.map_isZero _ (IsZero.of_iso ?_ e.symm)))⟩
    refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_)))
    exact (subsingleton_sections_of_le_bot M (inf_le_left.trans hi.le)).elim _ _
  · have := preservesHomology_extendFromOpen R (isClosed_of_cover hdisj hcov i)
    have := (extendFromOpen (W i) R).preservesFiniteLimits_of_preservesHomology
    have := (extendFromOpen (W i) R).preservesFiniteColimits_of_preservesHomology
    exact ⟨(shiftedPartRetract hdisj hcov d ⟨i, hi⟩ _).ofIso (Iso.refl _)
      ((shiftFunctor _ (d i)).mapIso
        (((extendFromOpen (W i) R).mapDerivedCategorySingleFunctor 0).app M ≪≫
          (DerivedCategory.singleFunctor _ 0).mapIso e))⟩

end ClassicalLanglands
