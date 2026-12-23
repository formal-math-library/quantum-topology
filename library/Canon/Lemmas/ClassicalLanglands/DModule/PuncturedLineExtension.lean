import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth

/-!
# The extension of functions from the punctured line

For the affine line and the complement `W` of the origin, `j_* O_W` is holonomic, receives only
zero from modules on the origin, is `O` on `W`, and maps non-trivially to a module on the origin.

## Main results

* `ClassicalLanglands.exists_ne_zero_map_extendFromOpen`
* `ClassicalLanglands.eq_zero_to_extendFromOpen`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable (k : Type u) [Field k]

/-- The complement of the origin of the affine line. -/
abbrev puncturedLine : (affineLineOver k).left.Opens :=
  (affineLineOver k).left.basicOpen ((affineLineCoordinate k).coord 0)

/-- Restriction to an equal open and back is the identity. -/
theorem resHom_resHom_eq_self {X : Over (Spec (CommRingCat.of k))}
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {A B : X.left.Opens} (h : A ≤ B)
    (h' : B ≤ A) (z : M.val.obj (op B)) : resHom M h' (resHom M h z) = z := by
  obtain rfl := le_antisymm h h'
  refine (resHom_resHom M h' h z).trans ?_
  change M.val.presheaf.map (homOfLE le_rfl).op z = z
  rw [Subsingleton.elim ((homOfLE (le_refl A)).op) (𝟙 (op A)), CategoryTheory.Functor.map_id]
  rfl

/-- `j_* O` for the punctured line. -/
abbrev puncturedLineExtension : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)) :=
  (extendFromOpen (puncturedLine k) (differentialOperatorSheaf (affineLineOver k))).obj
    (structureModule (affineLineOver k))

/-- The affine line is smooth. -/
theorem smooth_affineLineOver : Smooth (affineLineOver k).hom := by
  have : SmoothOfRelativeDimension 1 (affineLineOver k).hom := by
    change SmoothOfRelativeDimension 1 (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin 1)
  exact SmoothOfRelativeDimension.smooth 1 _

/-- `j_* O` is holonomic. -/
theorem isHolonomicDModule_puncturedLineExtension [CharZero k] :
    IsHolonomicDModule (puncturedLineExtension k) := by
  have := smooth_affineLineOver k
  have : IsAffine (affineLineOver k).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  have hW : IsAffineOpen (puncturedLine k) := (isAffineOpen_top _).basicOpen _
  have : IsAffine (puncturedLine k).toScheme := hW
  have : QuasiCompact (puncturedLine k).ι := inferInstance
  exact isHolonomicDModule_extendFromOpen _ isHolonomicDModule_structureModule

/-- Maps to `j_* O` from a module that is zero on the punctured line vanish. -/
theorem eq_zero_to_extendFromOpen
    {N : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k))}
    (hN : IsZeroOn N (puncturedLine k)) (f : N ⟶ puncturedLineExtension k) : f = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ => ModuleCat.hom_ext
    (LinearMap.ext fun s => ?_))
  let M := structureModule (affineLineOver k)
  have hle : puncturedLine k ⊓ V ≤ puncturedLine k ⊓ (puncturedLine k ⊓ V) :=
    le_inf inf_le_left le_rfl
  have e := PresheafOfModules.naturality_apply f.val
    (homOfLE (inf_le_right : puncturedLine k ⊓ V ≤ V)).op s
  have h0 : resHom M (inf_le_inf_left (puncturedLine k) inf_le_right :
      puncturedLine k ⊓ (puncturedLine k ⊓ V) ≤ puncturedLine k ⊓ V)
      ((f.val.app (op V)).hom s) = 0 :=
    e.symm.trans ((congrArg _ ((hN _ inf_le_left).elim _ 0)).trans (map_zero _))
  exact (resHom_resHom_eq_self k M (inf_le_inf_left _ inf_le_right) hle _).symm.trans
    ((congrArg (resHom M hle) h0).trans (map_zero _))

/-- On an affine open in the punctured line `j_* O` has the functions as sections. -/
theorem nonempty_equiv_functions [CharZero k] {U : (affineLineOver k).left.Opens}
    (hU : U ≤ puncturedLine k) :
    Nonempty (dSections (structureModule (affineLineOver k)) U
      ≃ₗ[differentialOperatorsOn (affineLineOver k) U]
        dSections (puncturedLineExtension k) U) := by
  let X := affineLineOver k
  let M := structureModule X
  let f : dSections M U →ₗ[differentialOperatorsOn X U] dSections (puncturedLineExtension k) U :=
    { restrictModule X M (inf_le_right : puncturedLine k ⊓ U ≤ U) with
      map_smul' := fun P s =>
        restrictModule_smul X M (inf_le_right : puncturedLine k ⊓ U ≤ U) P s }
  have hinv : ∀ {A B : X.left.Opens} (h : A ≤ B) (h' : B ≤ A) (z : M.val.obj (op B)),
      resHom M h' (resHom M h z) = z := fun h h' z => resHom_resHom_eq_self k M h h' z
  refine ⟨LinearEquiv.ofBijective f ⟨fun a b hab => ?_, fun z =>
    ⟨resHom M (le_inf hU le_rfl) z, hinv (le_inf hU le_rfl) inf_le_right z⟩⟩⟩
  exact (hinv inf_le_right (le_inf hU le_rfl) a).symm.trans
    ((congrArg (resHom M (le_inf hU le_rfl)) hab).trans (hinv inf_le_right (le_inf hU le_rfl) b))

/-- The coordinate is not invertible on the affine line, so `O → j_* O` is no isomorphism. -/
theorem not_bijective_unit_app :
    ¬ Function.Bijective (((extendFromOpenUnit (puncturedLine k)
      (differentialOperatorSheaf (affineLineOver k))).app
        (structureModule (affineLineOver k))).val.app (op ⊤)) := by
  intro h
  let X := affineLineOver k
  let t : Γ(X.left, ⊤) := (affineLineCoordinate k).coord 0
  have : IsAffine X.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  have ht : IsUnit (restrictSections X (inf_le_right : puncturedLine k ⊓ ⊤ ≤ ⊤) t) :=
    (X.left.toRingedSpace.isUnit_res_basicOpen t).map
      (X.left.presheaf.map (homOfLE (inf_le_left : puncturedLine k ⊓ ⊤ ≤ puncturedLine k)).op).hom
      |> fun hu => by
        convert hu using 1
        exact (restrictSections_restrictSections X _ _ t).symm
  obtain ⟨v, hv⟩ := ht.exists_right_inv
  obtain ⟨w₀, hw⟩ := h.2 v
  let w : Γ(X.left, ⊤) := w₀
  change restrictSections X (inf_le_right : puncturedLine k ⊓ ⊤ ≤ ⊤) w = v at hw
  have h1 : t * w = 1 := by
    refine h.1 ?_
    change restrictSections X (inf_le_right : puncturedLine k ⊓ ⊤ ≤ ⊤) (t * w) =
      restrictSections X (inf_le_right : puncturedLine k ⊓ ⊤ ≤ ⊤) 1
    rw [map_mul, map_one, hw, hv]
  let e : MvPolynomial (Fin 1) k ≃+* Γ(X.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).symm.commRingCatIsoToRingEquiv
  have hX : IsUnit (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) :=
    (MulEquiv.isUnit_map e).1 (IsUnit.of_mul_eq_one (b := w) h1)
  simpa using hX.map (MvPolynomial.eval fun _ => (0 : k))

/-- `j_* O` maps non-trivially to a quasi-coherent module that is zero on the punctured line. -/
theorem exists_ne_zero_map_extendFromOpen [CharZero k] :
    ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)))
      (g : puncturedLineExtension k ⟶ N),
      isQuasicoherentDModule _ N ∧ IsZeroOn N (puncturedLine k) ∧ g ≠ 0 := by
  have := smooth_affineLineOver k
  have : IsIntegral (affineLineOver k).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  let u := (extendFromOpenUnit (puncturedLine k)
    (differentialOperatorSheaf (affineLineOver k))).app (structureModule (affineLineOver k))
  have hiso : ∀ V ≤ puncturedLine k, Function.Bijective (u.val.app (op V)) := fun V hV => by
    obtain ⟨e⟩ := nonempty_equiv_functions k hV
    have hinv : ∀ z, resHom (structureModule (affineLineOver k)) (le_inf hV le_rfl)
        ((u.val.app (op V)).hom z) = z := fun z =>
      resHom_resHom_eq_self k _ inf_le_right (le_inf hV le_rfl) z
    refine ⟨Function.LeftInverse.injective hinv,
      fun z => ⟨resHom (structureModule (affineLineOver k)) (le_inf hV le_rfl) z, ?_⟩⟩
    exact resHom_resHom_eq_self k _ (le_inf hV le_rfl) inf_le_right z
  refine ⟨cokernel u, cokernel.π u,
    (isHolonomicDModule_cokernel u isHolonomicDModule_structureModule
      (isHolonomicDModule_puncturedLineExtension k)).1.1, ?_, fun h0 => ?_⟩
  · refine (SheafOfModules.isZero_over_iff (W := puncturedLine k) _).1 ?_
    let F := SheafOfModules.overFunctor (differentialOperatorSheaf (affineLineOver k))
      (puncturedLine k)
    let G := SheafOfModules.forget ((differentialOperatorSheaf (affineLineOver k)).over
      (puncturedLine k)) ⋙ PresheafOfModules.toPresheaf _
    have : ∀ T, IsIso ((G.map (F.map u)).app T) := fun T =>
      (ConcreteCategory.isIso_iff_bijective _).2
        (hiso T.unop.left (leOfHom T.unop.hom))
    have : IsIso (G.map (F.map u)) := NatIso.isIso_of_isIso_app _
    have : IsIso (F.map u) := isIso_of_reflects_iso _ G
    exact (isZero_cokernel_of_epi (F.map u)).of_iso (PreservesCokernel.iso F u)
  · have : Epi u := Abelian.epi_of_cokernel_π_eq_zero u h0
    have hinj : ∀ V, Function.Injective (u.val.app (op V)) := fun V a b hab => by
      rcases eq_or_ne V ⊥ with rfl | hV
      · exact @Subsingleton.elim Γ((affineLineOver k).left, ⊥) _ _ _
      rcases eq_or_ne (puncturedLine k) ⊥ with hW | hW
      · exact ((affineLineCoordinate k).basis.ne_zero 0 (by
          rw [(affineLineCoordinate k).basis_apply, (basicOpen_eq_bot_iff _).1 hW, map_zero])).elim
      obtain ⟨y, hy⟩ := nonempty_preirreducible_inter (X := (affineLineOver k).left)
        (puncturedLine k).2 V.2 ((Opens.ne_bot_iff_nonempty _).1 hW)
        ((Opens.ne_bot_iff_nonempty V).1 hV)
      have : Nonempty (puncturedLine k ⊓ V : (affineLineOver k).left.Opens) := ⟨⟨y, hy⟩⟩
      exact map_injective_of_isIntegral (affineLineOver k).left
        (homOfLE (inf_le_right : puncturedLine k ⊓ V ≤ V)) hab
    have : Mono u := by
      refine ⟨fun {Z} g h e => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ =>
        ModuleCat.hom_ext (LinearMap.ext fun s => hinj V ?_))⟩
      exact congr(($e).val.app (op V) s)
    have : IsIso u := isIso_of_mono_of_epi u
    refine not_bijective_unit_app k ?_
    have : IsIso (u.val.app (op ⊤)) :=
      inferInstanceAs (IsIso ((SheafOfModules.evaluation _ (op ⊤)).map u))
    exact ConcreteCategory.bijective_of_isIso (u.val.app (op ⊤))

end ClassicalLanglands

end
