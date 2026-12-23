import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.FreeSequence
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.InfinityCat.RepresentableColimitRetract
import Canon.Lemmas.SSet.NerveSmall
import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve

/-!
# Modules as presheaves on a part of the modules

A module over `R` gives the presheaf of the maps into it, on any full part of the modules.  This is
representable for the modules of the part.  When the part has the free modules on finitely many
generators, and each of its modules has no homology in some degree, it also has Ind-objects that are
not representable, such as the free module on one generator in each degree.

## Main definitions and results

* `DerivedGeometry.partPresheaves R P`: the functor from modules to presheaves.
* `DerivedGeometry.isRepresentable_partPresheaves`: the modules of the part.
* `DerivedGeometry.exists_isColimitCocone_sequence`: the colimits of sequences of modules.
* `DerivedGeometry.exists_isColimitCocone_not_subsingleton`: the other Ind-objects.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open SemifreeModule

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
  (P : Set ((moduleCategory R) _⦋0⦌))

/-- The modules of a set of objects, as a part of the coherent nerve of all modules. -/
abbrev partInclusion : (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet.{u + 1}) ⟶
    SimplicialNerve (semifreeModules R).Obj :=
  (InfinityCat.fullSubcomplex (moduleCategory R) P).ι ≫ (moduleNerveIso R).inv

theorem isFullInclusion_partInclusion : IsFullInclusion (partInclusion R P) where
  mono := inferInstance
  exists_lift f hf := by
    obtain ⟨g, hg⟩ := (isFullInclusion_infinityCat_fullSubcomplex P).exists_lift
      (f ≫ (moduleNerveIso R).hom) fun t => by
        obtain ⟨s, hs⟩ := hf t
        exact ⟨s, (congrArg ((moduleNerveIso R).hom.app _) hs.symm |>.trans
          (Iso.inv_hom_id_app_apply _ _ _)).symm⟩
    exact ⟨g, by rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

theorem quasicategory_part :
    Quasicategory (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet) :=
  have := quasicategory_moduleCategory R
  quasicategory_fullSubcomplex _

/-- The maps from the modules of a part to all modules, as presheaves on the part. -/
def partPresheaves : moduleCategory R ⟶
    SSet.presheaves.{u} (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet.{u + 1}) :=
  (moduleNerveIso R).inv ≫ CoherentNerve.restrictedYoneda (partInclusion R P)

variable {R P}

/-- A module, as an object of the coherent nerve. -/
theorem moduleNerveIso_inv_app_moduleObject (M : SemifreeModule R.1.obj) :
    (moduleNerveIso R).inv.app (op ⦋0⦌) (moduleObject R M) =
      CoherentNerve.vertexOf (C := (semifreeModules R).Obj) M := by
  rw [← toModuleCategory_vertexOf]
  exact Iso.hom_inv_id_app_apply (moduleNerveIso R) _ _

/-- A module of the part represents the maps into it. -/
theorem isRepresentable_partPresheaves {x : (moduleCategory R) _⦋0⦌} (hx : x ∈ P) :
    SSet.presheaves.IsRepresentable ((partPresheaves R P).app _ x) := by
  have := quasicategory_part R P
  exact CoherentNerve.isRepresentable_restrictedYoneda (isFullInclusion_partInclusion R P)
    ⟨x, (SSet.vertex_mem_fullSubcomplex_iff_pred _ x).2 hx⟩

attribute [local instance] uliftCategory in
variable (P) in
/-- **The colimit of a sequence of modules, as a presheaf on a part of the modules.**  Modules that
the sequence maps to, with a section, are retracts of it. -/
theorem exists_isColimitCocone_sequence (S : ℕ ⥤ SemifreeModuleCat R.1.obj) :
    ∃ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (p : K ⟶ SSet.presheaves.{u} (InfinityCat.fullSubcomplex (moduleCategory R) P))
      (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered Cardinal.aleph0.{u} K ∧
        SSet.IsColimitCocone c ∧
        (∀ k, ∃ n, p.app _ k = (partPresheaves R P).app _ (moduleObject R (S.obj n))) ∧
        ∀ (M : SemifreeModuleCat R.1.obj) (α : S ⟶ (Functor.const ℕ).obj M) (n : ℕ)
          (s : M ⟶ S.obj n), s ≫ α.app n = 𝟙 M → Nonempty (Retract
            (hoObj ((partPresheaves R P).app _ (moduleObject R M))) (hoObj (coconeApex c))) := by
  have : IsFiltered (ULift.{u + 1} ℕ) := IsFiltered.of_equivalence ULift.equivalence
  have hs : ∀ n, Small.{u} ((nerve (ULift.{u + 1} ℕ) : SSet.{u + 1}).obj n) := fun n =>
    small_nerve_obj_of_locallySmall _ n
  have e (M : SemifreeModule R.1.obj) : (partPresheaves R P).app _ (moduleObject R M) =
      (CoherentNerve.restrictedYoneda (partInclusion R P)).app _
        (CoherentNerve.vertexOf (C := (semifreeModules R).Obj) M) :=
    congrArg ((CoherentNerve.restrictedYoneda (partInclusion R P)).app _)
      (moduleNerveIso_inv_app_moduleObject M)
  obtain ⟨p, c, hc, hp, h⟩ := CoherentNerve.exists_isColimitCocone_retract (partInclusion R P)
    (ULift.downFunctor ⋙ S ⋙ moduleFunctor R)
  refine ⟨_, hs, p, c, SatakeTheory.IndCompletion.isCardinalFiltered_nerve, hc,
    fun k => ⟨(nerveEquiv k).down, (hp k).trans (e _).symm⟩, fun M α n s hsα => ?_⟩
  rw [e]
  refine h _ { app := fun j => (moduleFunctor R).map (α.app j.down)
               naturality := fun i j f => ?_ } ⟨n⟩ ((moduleFunctor R).map s) ?_
  · exact ((moduleFunctor R).map_comp _ _).symm.trans ((congrArg (moduleFunctor R).map
      (α.naturality (ULift.downFunctor.map f))).trans
        ((moduleFunctor R).map_comp _ _ |>.trans (congrArg _ ((moduleFunctor R).map_id _))))
  · exact ((moduleFunctor R).map_comp _ _).symm.trans
      ((congrArg (moduleFunctor R).map hsα).trans ((moduleFunctor R).map_id _))

variable [Algebra ℚ k]

/-- There is at most one class of maps from the shift by `n` of the algebra to `M` exactly when the
homology of `M` vanishes in degree `n`. -/
theorem subsingleton_hom_unitShift_iff (n : ℤ) (M : SemifreeModule R.1.obj) :
    Subsingleton ((SSet.hoObj (moduleObject R ((unit R.1.obj).shift n)) :
      SSet.hoFunctor.obj (moduleCategory R)) ⟶ SSet.hoObj (moduleObject R M)) ↔
        M.toDGModule.HomologyVanishes n := by
  rw [← (Equiv.ofBijective _ hoClass_bijective).subsingleton_congr,
    (Equiv.ofBijective _ (unitEvaluation_bijective n M)).subsingleton_congr,
    QuotientAddGroup.subsingleton_iff, AddSubgroup.addSubgroupOf_eq_top]
  rfl

/-- Objects have at most one morphism, if their images under a full inclusion do. -/
theorem subsingleton_hom_of_isFullInclusion {S X : SSet.{u + 1}} [Quasicategory S] [Quasicategory X]
    {i : S ⟶ X} (hi : IsFullInclusion i) {x y : S _⦋0⦌}
    (h : Subsingleton (hoObj (i.app _ x) ⟶ hoObj (i.app _ y))) :
    Subsingleton (hoObj x ⟶ hoObj y) :=
  ⟨fun p q => by
    obtain ⟨f, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq p
    obtain ⟨g, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq q
    exact hi.homMk_eq_of_map (h.elim _ _)⟩

/-- The value of a representable presheaf at a shift of the algebra has at most one component, when
each module of the part has no homology in some degree. -/
theorem exists_subsingleton_components_unitShift
    {b : ℕ → (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet.{u + 1}) _⦋0⦌}
    (hb : ∀ n, (b n).1 = moduleObject R ((unit R.1.obj).shift n))
    (hP : ∀ M, moduleObject R M ∈ P → ∃ n : ℕ, M.toDGModule.HomologyVanishes n)
    {F : (SSet.presheaves.{u} (InfinityCat.fullSubcomplex (moduleCategory R) P)) _⦋0⦌}
    (hF : SSet.presheaves.IsRepresentable F) :
    ∃ n, Subsingleton (SSet.presheaves.components F (b n)) := by
  have := quasicategory_part R P
  have := quasicategory_moduleCategory R
  obtain ⟨⟨a, ha⟩, h⟩ := SSet.presheaves.exists_subsingleton_components hF
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject a
  obtain ⟨n, hn⟩ := hP M ((SSet.vertex_mem_fullSubcomplex_iff_pred _ _).1 ha)
  have key := (subsingleton_hom_unitShift_iff (R := R) n M).2 hn
  rw [← hb] at key
  exact ⟨n, h _ (subsingleton_hom_of_isFullInclusion
    (isFullInclusion_infinityCat_fullSubcomplex P) (x := b n) (y := ⟨_, ha⟩) key)⟩

/-- **The free module on one generator in each degree, as a presheaf on a part of the modules.**  It
is a filtered colimit of representable presheaves, and its values at the shifts of the algebra have
more than one component. -/
theorem exists_isColimitCocone_not_subsingleton
    {b : ℕ → (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet.{u + 1}) _⦋0⦌}
    (hb : ∀ n, (b n).1 = moduleObject R ((unit R.1.obj).shift n))
    (hP : ∀ n, moduleObject R (freeUpTo R.1.obj n) ∈ P)
    (hR : ∀ n : ℕ, ¬ (freeAt R.1.obj n).toDGModule.HomologyVanishes n) :
    ∃ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (p : K ⟶ SSet.presheaves.{u} (InfinityCat.fullSubcomplex (moduleCategory R) P))
      (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered Cardinal.aleph0.{u} K ∧
        SSet.IsColimitCocone c ∧ (∀ k, SSet.presheaves.IsRepresentable (p.app _ k)) ∧
          ∀ n, ¬ Subsingleton (SSet.presheaves.components (coconeApex c) (b n)) := by
  obtain ⟨K, hK, p, c, hf, hc, hp, h⟩ := exists_isColimitCocone_sequence P (freeSequence R.1.obj)
  refine ⟨K, hK, p, c, hf, hc, fun k => ?_, fun n hn => ?_⟩
  · obtain ⟨n, hn⟩ := hp k
    rw [hn]
    exact isRepresentable_partPresheaves (hP n)
  obtain ⟨r⟩ := h (freeAt R.1.obj n : SemifreeModule R.1.obj) (freeCocone R.1.obj n) n
    ⟨freeSection n⟩ (InducedCategory.Hom.ext (freeSection_comp_freeProjection n))
  have := quasicategory_moduleCategory R
  have hi : IsFullInclusion (moduleNerveIso R).inv :=
    ⟨inferInstance, fun f _ => ⟨f ≫ (moduleNerveIso R).hom, by simp⟩⟩
  have key := CoherentNerve.subsingleton_hom_of_components (b := b n) r hn
  rw [show (partInclusion R P).app _ (b n) =
    (moduleNerveIso R).inv.app _ (moduleObject R ((unit R.1.obj).shift n)) from
      congrArg ((moduleNerveIso R).inv.app _) (hb n)] at key
  exact hR n ((subsingleton_hom_unitShift_iff (R := R) n _).1
    (subsingleton_hom_of_isFullInclusion hi key))

end DerivedGeometry
