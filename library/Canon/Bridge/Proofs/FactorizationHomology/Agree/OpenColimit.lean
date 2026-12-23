import Canon.Bridge.Proofs.FactorizationHomology.Agree.Slices
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.Colimit
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ExtensionAdapter

/-!
# The cocone of an extension at one open subset

The discs in an open subset are the active discs over its member, hence right anodyne among all
discs over it. So topological chiral homology has a colimit cocone on that whole slice.

## Main definitions

* `Canon.DiscsAndOpens.discsInSlice`

## Main results

* `Canon.DiscAlgebra.IsChiralHomologyExtension.isColimitCylinder_sliceCocone`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.DiscsAndOpens

open RelativeExtension

variable {n N : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))
  (U : TopologicalSpace.Opens M.carrier)

/-- An open subset alone, in the universe of the values. -/
noncomputable abbrev openPoint : (SSet.uliftFunctor.{u, 0}.obj (nerve M)) _⦋0⦌ :=
  ⟨openVertex M U⟩

omit M U in
/-- A composite of maps of simplicial sets, evaluated. -/
theorem app_eq_of_comp_eq {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C} (e : f ≫ g = k)
    {m : SimplexCategoryᵒᵖ} (σ : A.obj m) : g.app m (f.app m σ) = k.app m σ := by
  subst e
  rfl

/-- The discs in an open subset as active discs over its member. -/
noncomputable def discsToActive :
    discsOver (M.restrictOpen U) ⟶
      (DiscsAndFamilies.activeSlice (OpenTuple.one U).familyTuple : SSet.{0}) :=
  SSet.Subcomplex.lift (discsToMember M U) (DiscsAndFamilies.range_discsToMember U).le

instance : IsIso (discsToActive M U) := by
  have : ∀ m, IsIso ((discsToActive M U).app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun σ σ' h ↦ (mono_iff_injective ((discsToMember M U).app m)).1 inferInstance
      (congrArg Subtype.val h), fun τ ↦ by
      obtain ⟨σ, hσ⟩ := (DiscsAndFamilies.range_discsToMember U).ge m τ.2
      exact ⟨σ, Subtype.ext hσ⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The discs in an open subset in the slice over its member. -/
noncomputable def discsInFamiliesSlice :
    SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U)) ⟶
      slice DiscsAndFamilies.IsDiscVertex.{u}
        ⟨(toFamilies M).app _ (openPoint.{u} M U).down⟩ :=
  SSet.uliftFunctor.{u, 0}.map (discsToActive M U) ≫
    DiscsAndFamilies.activeIncl (OpenTuple.one U).familyTuple

theorem rightAnodyne_discsInFamiliesSlice :
    SSet.rightAnodyne (discsInFamiliesSlice.{u} M U) :=
  SSet.rightAnodyne.comp_mem _ _ (SSet.rightAnodyne.of_isIso _)
    (DiscsAndFamilies.rightAnodyne_activeIncl _)

/-- The discs in an open subset in the slice over it. -/
noncomputable def discsInSlice :
    SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U)) ⟶
      slice (IsDiscVertex M) (openPoint.{u} M U) :=
  discsInFamiliesSlice M U ≫ inv (toFamiliesSlice M (openPoint M U))

theorem rightAnodyne_discsInSlice : SSet.rightAnodyne (discsInSlice.{u} M U) :=
  SSet.rightAnodyne.comp_mem _ _ (rightAnodyne_discsInFamiliesSlice M U)
    (SSet.rightAnodyne.of_isIso _)

theorem discsInSlice_toFamiliesSlice :
    discsInSlice.{u} M U ≫ toFamiliesSlice M (openPoint M U) = discsInFamiliesSlice M U := by
  rw [discsInSlice, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem discsInSlice_val {m : SimplexCategoryᵒᵖ}
    (σ : (SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U))).obj m) :
    ((discsInSlice M U).app m σ).1.1.down = ((discsToSlice M U).app m σ.down).1 := by
  have h : (toFamiliesSlice M (openPoint.{u} M U)).app m ((discsInSlice M U).app m σ) =
      (discsInFamiliesSlice M U).app m σ :=
    app_eq_of_comp_eq (discsInSlice_toFamiliesSlice M U) σ
  refine toFamilies_injective _ ?_
  exact congrArg (fun τ : (slice DiscsAndFamilies.IsDiscVertex.{u}
    (⟨(toFamilies M).app _ (openPoint.{u} M U).down⟩) : SSet.{u}).obj m ↦ τ.1.1.down) h

variable {S : SymmetricMonoidalQuasicategory.{u + 1}}

/-- The total section of a section, at a simplex ending at one point, is its pushed value. -/
theorem map_eq_pushedValue (H : NerveSection (toGamma M).toNerve S.diagram)
    {m : SimplexCategoryᵒᵖ} (z w : (nerve M).obj m) (hzw : z = w)
    (φ : (NerveSection.chain (toGamma M).toNerve z).right ⟶ SegalGamma.mk 1)
    (hφ : ∃ e, φ = eqToHom e) : (S.diagram.map φ).app m (H.app z) = pushedValue H w := by
  subst hzw
  obtain ⟨e, rfl⟩ := hφ
  have key : ∀ {X Y : SegalGamma} (e : X = Y), Y = SegalGamma.mk 1 →
      eqToHom e ≍ SegalGamma.sumMap X.card := by
    rintro X _ rfl rfl
    exact heq_of_eq (SegalGamma.hom_ext fun i ↦
      congrArg some (Subsingleton.elim (α := Fin 1) i 0))
  exact congrArg (fun f ↦ (S.diagram.map f).app m (H.app z)) (eq_of_heq (key e rfl))

/-- On the discs in an open subset the cocone of a section is its values over them. -/
theorem discsInSlice_sliceCocone (H : NerveSection (toGamma M).toNerve S.diagram) :
    discsInSlice.{u + 1} M U ▷ Δ[1] ≫
        sliceCocone (upMap.{u + 1} (toGamma M).toNerve) (P := IsDiscVertex M)
          (PartialSection.ofSection H) (openPoint M U) (c := SegalGamma.mk 1) (𝟙 _) =
      discsCylinder H U := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_)
  obtain ⟨σ, t⟩ := q
  refine ((PartialSection.ofSection H).val_map _ _ trivial trivial).trans ?_
  refine Eq.trans ?_ (pushedValue_map H
    (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv t)).op
    ((discsToSlice M U).app m σ.down).1
    fun h a ↦ ((range_discsToSlice (M := M) (U := U)).le _ ⟨σ.down, rfl⟩).2 h a).symm
  refine congrArg _ ((PartialSection.ofSection_val H _).trans ?_)
  exact map_eq_pushedValue M H _ _ (discsInSlice_val M U σ) _
    ⟨_, (lastHom_mk _ _).trans (Category.comp_id _)⟩

end Canon.DiscsAndOpens

namespace Canon.DiscAlgebra

open RelativeExtension DiscsAndOpens

variable {n N : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
  {S : SymmetricMonoidalQuasicategory.{u + 1}} {A : DiscAlgebra n S}
  {H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram}

/-- Topological chiral homology has a colimit cocone on the discs over an open subset. -/
theorem IsChiralHomologyExtension.isColimitCylinder_sliceCocone
    (hH : A.IsChiralHomologyExtension M H) (U : TopologicalSpace.Opens M.carrier) :
    SSet.IsColimitCylinder
      (sliceCocone (upMap.{u + 1} (toGamma M).toNerve) (P := IsDiscVertex M)
        (PartialSection.ofSection H) (openPoint M U) (𝟙 _))
      (vertexValue (upMap.{u + 1} (toGamma M).toNerve)
        (PartialSection.ofSection H) (openPoint M U) (𝟙 _)) := by
  have : SSet.Quasicategory (S.diagram.obj (SegalGamma.mk 1)) := S.isQuasicategory _
  have : Mono (discsInSlice.{u + 1} M U) :=
    SSet.rightAnodyne_le_monomorphisms _ (rightAnodyne_discsInSlice M U)
  refine (SSet.IsColimitCylinder.precomp_iff_rightAnodyne
    (ι₁_comp_sliceCocone (P := IsDiscVertex M) (PartialSection.ofSection H) (openPoint.{u + 1} M U)
      (c := SegalGamma.mk 1) (𝟙 _))
    (discsInSlice.{u + 1} M U) (rightAnodyne_discsInSlice.{u + 1} M U)).1 ?_
  refine (congrArg₂ SSet.IsColimitCylinder (discsInSlice_sliceCocone M U H) ?_).mpr
    (isColimitCylinder_discsCylinder H hH.restrict (hH.isColimitCocone_openCocone U))
  refine (PartialSection.ofSection_val H _).trans ?_
  exact (congrArg (fun f ↦ (S.diagram.map f).app (op ⦋0⦌) (H.app (openVertex M U)))
    (lastHom_mk _ _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_id _) _) _)

end Canon.DiscAlgebra
