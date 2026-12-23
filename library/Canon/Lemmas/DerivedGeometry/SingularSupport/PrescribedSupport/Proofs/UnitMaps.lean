import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ModuleInputs
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.SupportedClosure
import Canon.Lemmas.InfinityCat.Proofs.IndCompletionGenerators
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.UnitShiftsDetect

/-!
# Maps out of the unit in an Ind-completion of coherent modules

Let `j` be an Ind-completion of the coherent modules and `Ψ` an extension of the inclusion that
preserves small colimits, with `a` the image of the unit.  Then `Ψ` is bijective on maps out of
the shifts of `a`, the images of these detect zero modules, and an object without maps from the
shifts of `a` has none from coherent modules with singular support in the zero section.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Section 4.4.

## Main results

* `DerivedGeometry.bijective_map_unit`, `DerivedGeometry.isZero_of_forall_map_unit_eq_zero`.
* `DerivedGeometry.eq_zero_of_zeroSection`: orthogonality to the zero section.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated Triangulated SSet InfinityCat
  InfinityFoundations
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace DerivedGeometry

/-- The algebras of the subtype are semifree. -/
private local instance {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    Fact (IsSemifree R.1) :=
  ⟨R.2⟩

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]

/-- The objects without nonzero maps to the shifts of `Y`. -/
abbrev shiftOrthogonal {𝒞 : Type*} [Category 𝒞] [HasShift 𝒞 ℤ] [HasZeroMorphisms 𝒞] (Y : 𝒞) :
    ObjectProperty 𝒞 :=
  ((ObjectProperty.singleton Y).shiftClosure ℤ).leftOrthogonal

theorem isStableUnderRetracts_shiftOrthogonal {𝒞 : Type*} [Category 𝒞] [HasShift 𝒞 ℤ]
    [HasZeroMorphisms 𝒞] (Y : 𝒞) : (shiftOrthogonal Y).IsStableUnderRetracts :=
  ⟨fun {X X'} r h Z f hZ => by
    rw [← Category.id_comp f, ← r.retract, Category.assoc, h (r.r ≫ f) hZ, comp_zero]⟩

/-- Membership from the vanishing of the maps from the shifts to `Y`. -/
theorem shiftOrthogonal_of_forall {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] {X Y : 𝒞}
    (h : ∀ (n : ℤ) (f : X⟦n⟧ ⟶ Y), f = 0) : shiftOrthogonal Y X := by
  rintro Z f ⟨W, m, e, hW⟩
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hW
  have h₁ : (shiftFunctor 𝒞 (-m)).map (f ≫ e.hom) = 0 :=
    (cancel_mono ((shiftFunctorCompIsoId 𝒞 m (-m) (add_neg_cancel m)).hom.app _)).1
      ((h (-m) _).trans zero_comp.symm)
  have h₂ : f ≫ e.hom = 0 :=
    (shiftFunctor 𝒞 (-m)).map_injective (h₁.trans (Functor.map_zero _ _ _).symm)
  rwa [← cancel_mono e.hom, zero_comp]

variable {C : SSet.{u + 1}} {j : coherentModules R ⟶ C} (hj : InfinityCat.IsIndCompletion.{u} j)
  {Ψ : C ⟶ moduleCategory R} (hΨ : SSet.PreservesSmallColimits.{u} Ψ)
  (hψ : AreNaturallyEquivalent (j ≫ Ψ) (coherentModulesIncl R))
  [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]
  [HasZeroObject (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)] [CategoryTheory.IsTriangulated (hoFunctor.obj C)]
  [HasCoproducts.{u} (hoFunctor.obj C)] [LocallySmall.{u} (hoFunctor.obj C)]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  (hC : IsStableCategory C) (hcC : SSet.IsCocomplete.{u} C)
  (ψ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  (hdist' : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
    T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)

include hΨ hψ φ hdist hC hcC ψ hdist'

omit [CategoryTheory.IsTriangulated (hoFunctor.obj C)] [HasCoproducts.{u} (hoFunctor.obj C)]
  [LocallySmall.{u} (hoFunctor.obj C)] in
/-- **The images of the shifts of the unit detect zero modules.** -/
theorem isZero_of_forall_map_unit_eq_zero
    (hu : (SemifreeModule.unit R.1.obj).toDGModule.IsCoherent)
    (Z : hoFunctor.obj (moduleCategory R))
    (hZ : ∀ (n : ℤ) (f : (hoFunctor.map Ψ).toFunctor.obj
      ((hoObj (j.app _ (coherentVertex (SemifreeModule.unit R.1.obj) hu)) :
        hoFunctor.obj C)⟦n⟧) ⟶ Z), f = 0) : IsZero Z := by
  have := quasicategory_moduleCategory R
  have := hC.quasicategory
  obtain ⟨_, -⟩ := exists_isTriangulated_of_preservesSmallColimits hΨ
    (isStableCategory_moduleCategory (R := R)).exists_zero φ ψ hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance) hdist hdist'
  obtain ⟨γ, -⟩ := exists_valueIso hψ
  let a : hoFunctor.obj C := hoObj (j.app _ (coherentVertex (SemifreeModule.unit R.1.obj) hu))
  let T := (hoFunctor.map Ψ).toFunctor
  let e : ∀ n : ℤ, T.obj (a⟦n⟧) ≅
      (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) :
        hoFunctor.obj (moduleCategory R))⟦n⟧ := fun n =>
    (T.commShiftIso n).app a ≪≫
      (shiftFunctor _ n).mapIso (γ (coherentVertex (SemifreeModule.unit R.1.obj) hu))
  have := isStableUnderRetracts_shiftOrthogonal Z
  have hu' : shiftOrthogonal Z (hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) :=
    shiftOrthogonal_of_forall fun n f => (cancel_epi (e n).hom).1 ((hZ n _).trans comp_zero.symm)
  refine isZero_of_forall_unitShift_hom_eq_zero fun n f => ?_
  have : Finite ((SemifreeModule.unit R.1.obj).shift n).basis :=
    inferInstanceAs (Finite PUnit.{u + 1})
  exact prop_moduleObject_of_finite ψ hdist' (shiftOrthogonal Z) hu' _ f
    (ObjectProperty.le_shiftClosure _ _ ((ObjectProperty.singleton_iff _ _).2 rfl))

variable {ι : Type u} (g : ι → (coherentModules R : SSet.{u + 1}) _⦋0⦌)
  (hg : ∀ x, ∃ i, Nonempty
    (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (coherentModules R : SSet.{u + 1}))
      (g i) ≅ Truncated.HomotopyCategory.mk x))

include hj hg in
/-- **`Ψ` is bijective on maps out of the shifts of the unit.** -/
theorem bijective_map_unit (hu : (SemifreeModule.unit R.1.obj).toDGModule.IsCoherent) (n : ℤ)
    (X : hoFunctor.obj C) :
    Function.Bijective ((hoFunctor.map Ψ).toFunctor.map :
      ((hoObj (j.app _ (coherentVertex (SemifreeModule.unit R.1.obj) hu)) :
        hoFunctor.obj C)⟦n⟧ ⟶ X) → _) := by
  have := quasicategory_moduleCategory R
  obtain ⟨_, _, -, hff, hval, -⟩ := id hj
  obtain ⟨hcs, hTr⟩ := exists_isTriangulated_of_preservesSmallColimits hΨ
    (isStableCategory_moduleCategory (R := R)).exists_zero φ ψ hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance) hdist hdist'
  have hcD : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have : HasCoproducts.{u} (hoFunctor.obj (moduleCategory R)) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (C := moduleCategory R) hcD
  have hpc : ∀ J : Type u,
      Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map Ψ).toFunctor :=
    DiscreteDiagram.preservesCoproducts Ψ hcC fun S hS =>
      (preservesSmallColimits_iff Ψ).1 hΨ _ fun _ => hS
  obtain ⟨γ, -⟩ := exists_valueIso hψ
  let a : hoFunctor.obj C := hoObj (j.app _ (coherentVertex (SemifreeModule.unit R.1.obj) hu))
  let K : ObjectProperty (hoFunctor.obj C) := fun X =>
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 X.as.as
  obtain ⟨-, hK⟩ := isTriangulated_of_iff_isCardinalCompact φ hdist hC
    (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance)
    ⟨_, hval (coherentVertex _ hu)⟩ K fun _ => Iff.rfl
  let Ψ' : (⟨C, hC.quasicategory⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨moduleCategory R, quasicategory_moduleCategory R⟩ := ObjectProperty.homMk Ψ
  let : (hoFunctor.map Ψ'.hom).toFunctor.CommShift ℤ :=
    hcs
  have : (hoFunctor.map Ψ'.hom).toFunctor.IsTriangulated := hTr
  have : ∀ J : Type u,
      Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map Ψ'.hom).toFunctor :=
    hpc
  refine bijective_map_of_compact (C := ⟨C, hC.quasicategory⟩)
    (D := ⟨moduleCategory R, quasicategory_moduleCategory R⟩) φ hdist hC hcC hj
    Ψ'
    (CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent hψ)
    ⟨_, (vertex_mem_fullSubcomplex_iff _).1 (coherentVertex (SemifreeModule.unit R.1.obj) hu).2⟩
    g (fun s hs => ?_) (K.le_shift n a (hval _)) ?_ X
  · obtain ⟨i, ⟨e⟩⟩ := hg ⟨s, (vertex_mem_fullSubcomplex_iff _).2 hs⟩
    exact ⟨i, ⟨(Truncated.mapHomotopyCategory
      ((truncation 2).map (coherentModulesIncl R))).mapIso e⟩⟩
  · refine (factorsFiniteSums.{u} (hoFunctor.obj (moduleCategory R))).prop_of_iso
      (((hoFunctor.map Ψ).toFunctor.commShiftIso n).app a ≪≫ (shiftFunctor _ n).mapIso
        (γ (coherentVertex (SemifreeModule.unit R.1.obj) hu))).symm
      ((factorsFiniteSums.{u} (hoFunctor.obj (moduleCategory R))).le_shift n _ ?_)
    exact @StableGeneration.factorsFiniteSums_of_isCardinalCompact (moduleCategory R) _ _
      (inferInstanceAs (Preadditive (hoFunctor.obj (moduleCategory R))))
      (inferInstanceAs (HasZeroObject (hoFunctor.obj (moduleCategory R)))) hcD _
      (isCardinalCompact_unitObject R)

variable
  (hcpt : ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
    ∃ a, Nonempty (hoObj (j.app (op ⦋0⦌) a) ≅ hoObj x))
  [Algebra.FiniteType k R.1.zeroHomology]
  (hA : (DG.differentials R.1).IsPerfectOfTorAmplitude 0 1)

omit [CategoryTheory.IsTriangulated (hoFunctor.obj C)] [HasCoproducts.{u} (hoFunctor.obj C)]
  [LocallySmall.{u} (hoFunctor.obj C)] in
include hj hcpt hA in
/-- **Orthogonality to the shifts of the unit is orthogonality to the zero section.** -/
theorem eq_zero_of_zeroSection {X : hoFunctor.obj C}
    (hX : ∀ (n : ℤ) (f : (hoObj (j.app _ (coherentVertex (SemifreeModule.unit R.1.obj)
      (isCoherent_unit R hA))) : hoFunctor.obj C)⟦n⟧ ⟶ X), f = 0)
    {P : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent)
    (hsupp : DG.mapSupport P ⊆ DG.zeroSectionLocus R.1)
    (y : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶ X) : y = 0 := by
  have := quasicategory_moduleCategory R
  obtain ⟨_, _, -, hff, -, -⟩ := id hj
  have := isTriangulated_valueObjects hj φ hdist hC hcC hcpt
  obtain ⟨_, hTr⟩ := exists_isTriangulated_of_preservesSmallColimits hΨ
    (isStableCategory_moduleCategory (R := R)).exists_zero φ ψ hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance) hdist hdist'
  obtain ⟨c, hbij⟩ :=
    bijective_map_of_natEquiv hff
      (CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent hψ)
  let T := (hoFunctor.map Ψ).toFunctor
  have hval : ∀ {A B : hoFunctor.obj C}, valueObjects j A → valueObjects j B →
      Function.Bijective (T.map : (A ⟶ B) → _) := fun {A B} ⟨x, ⟨p⟩⟩ ⟨x', ⟨q⟩⟩ =>
    bijective_map_of_retract T (Retract.ofIso p.symm) (Retract.ofIso q.symm) (hbij x x')
  let S : ObjectProperty (hoFunctor.obj C) := valueObjects j ⊓ shiftOrthogonal X
  have : S.IsTriangulated := inferInstance
  have : (S.ι ⋙ T).Full := ⟨fun {A B} f => by
    obtain ⟨h, hh⟩ := (hval A.property.1 B.property.1).2 f
    exact ⟨ObjectProperty.homMk h, hh⟩⟩
  let Q : ObjectProperty (hoFunctor.obj (moduleCategory R)) := (S.ι ⋙ T).essImage
  have : Q.IsStableUnderRetracts := ⟨fun {A B} r ⟨W, ⟨e⟩⟩ => by
    obtain ⟨w, ⟨p⟩⟩ := W.property.1
    let r' : Retract A (hoObj w.1) := r.trans (Retract.ofIso (e.symm ≪≫ T.mapIso p.symm ≪≫ c w))
    obtain ⟨v, hv⟩ : ∃ v : (coherentModules R : SSet.{u + 1}) _⦋0⦌, hoObj v.1 = A :=
      ⟨⟨A.as.as, (vertex_mem_fullSubcomplex_iff _).2
        (mem_coherentModuleObjects_of_retract r' ((vertex_mem_fullSubcomplex_iff _).1 w.2))⟩, rfl⟩
    subst hv
    let r'' : Retract (T.obj (hoObj (j.app _ v))) (T.obj W.obj) :=
      (Retract.ofIso (c v)).trans (r.trans (Retract.ofIso e.symm))
    obtain ⟨i, hi⟩ := (hval ⟨v, ⟨Iso.refl _⟩⟩ W.property.1).2 r''.i
    obtain ⟨q, hq⟩ := (hval W.property.1 ⟨v, ⟨Iso.refl _⟩⟩).2 r''.r
    have hr : i ≫ q = 𝟙 _ := (hval ⟨v, ⟨Iso.refl _⟩⟩ ⟨v, ⟨Iso.refl _⟩⟩).1
      (by rw [T.map_comp, hi, hq, r''.retract, T.map_id])
    have := isStableUnderRetracts_shiftOrthogonal X
    exact ⟨⟨hoObj (j.app _ v), ⟨v, ⟨Iso.refl _⟩⟩,
      (shiftOrthogonal X).prop_of_retract ⟨i, q, hr⟩ W.property.2⟩, ⟨c v⟩⟩⟩
  have hQ : Q (hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) :=
    ⟨⟨_, ⟨coherentVertex _ (isCoherent_unit R hA), ⟨Iso.refl _⟩⟩, shiftOrthogonal_of_forall hX⟩,
      ⟨c (coherentVertex _ (isCoherent_unit R hA))⟩⟩
  have : IsNoetherianRing R.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨W, ⟨e⟩⟩ :=
    prop_moduleObject_of_mapSupport_subset_zeroSection hA ψ hdist' Q hQ hP
      (DG.isCoherent_and_singularSupport_subset_iff.2 ⟨hP, hsupp⟩).2
  obtain ⟨i, hi⟩ := (hval ⟨coherentVertex P hP, ⟨Iso.refl _⟩⟩ W.property.1).2
    (c (coherentVertex P hP) ≪≫ e.symm).hom
  obtain ⟨q, hq⟩ := (hval W.property.1 ⟨coherentVertex P hP, ⟨Iso.refl _⟩⟩).2
    (c (coherentVertex P hP) ≪≫ e.symm).inv
  have hiq : i ≫ q = 𝟙 _ := (hval ⟨coherentVertex P hP, ⟨Iso.refl _⟩⟩
    ⟨coherentVertex P hP, ⟨Iso.refl _⟩⟩).1 (by rw [T.map_comp, hi, hq, Iso.hom_inv_id, T.map_id])
  rw [← Category.id_comp y, ← hiq, Category.assoc,
    W.property.2 (q ≫ y) (ObjectProperty.le_shiftClosure _ _
      ((ObjectProperty.singleton_iff _ _).2 rfl)), comp_zero]

end DerivedGeometry

end
