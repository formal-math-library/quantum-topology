/-
Symmetric monoidal functors on the category of admissible decorated cobordisms.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Universal.Category

/-!
# Functors on the category of admissible decorated cobordisms

The laws of `DGGPR.IsAdmissibleTQFT` are those of a symmetric monoidal functor on the category
whose morphisms are the diffeomorphism classes of admissible decorated cobordisms.

## Main results

* `DGGPR.isAdmissibleTQFT_iff_exists_braided`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v u w' w

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : Type w}
  [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V] {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {m : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {i : 𝟙_ V ≅ obj DecoratedSurface.empty}

namespace IsAdmissibleTQFT

/-- The functor given by data with the laws. -/
def functor (h : IsAdmissibleTQFT obj map m i) : Cob (cobordismLaws C) ⥤ V where
  obj S := obj S.surface
  map {S T} := Quotient.lift (fun M : {M : DecoratedCobordism S.surface T.surface //
    M.IsAdmissible} => map M.1 M.2) fun M N e => h.map_congr M.1 N.1 M.2 N.2 e
  map_id S := h.map_id _ _ _ (Cob.isMappingCylinder_cylinder (SurfaceIso.refl S.surface))
  map_comp := by
    rintro R S T ⟨M⟩ ⟨N⟩
    exact h.map_comp _ _ _ M.2 N.2 _ (Cob.isGluing_glue M N)

theorem functor_map_tensor (h : IsAdmissibleTQFT obj map m i) {S T S' T' : Cob (cobordismLaws C)}
    (f : S ⟶ T) (g : S' ⟶ T') : (h.functor.map f ⊗ₘ h.functor.map g) ≫
      (m T.surface T'.surface).hom =
        (m S.surface S'.surface).hom ≫ h.functor.map (f ⊗ₘ g) := by
  obtain ⟨M⟩ := f
  obtain ⟨N⟩ := g
  exact h.μ_natural _ _ _ M.2 N.2 _ (Cob.isDisjointUnion_union M N)

/-- It is monoidal. -/
def coreMonoidal (h : IsAdmissibleTQFT obj map m i) : h.functor.CoreMonoidal where
  εIso := i
  μIso S T := m S.surface T.surface
  μIso_hom_natural_left f S := by
    have := h.functor_map_tensor f (𝟙 S)
    rwa [h.functor.map_id, tensorHom_id, tensorHom_id] at this
  μIso_hom_natural_right S f := by
    have := h.functor_map_tensor (𝟙 S) f
    rwa [h.functor.map_id, id_tensorHom, id_tensorHom] at this
  associativity S T U := h.associativity _ _ _ _ _
    (Cob.isMappingCylinder_cylinder (SurfaceIso.sumAssoc S.surface T.surface U.surface))
  left_unitality S := h.left_unitality _ _ _
    (Cob.isMappingCylinder_cylinder (SurfaceIso.emptySum S.surface))
  right_unitality S := h.right_unitality _ _ _
    (Cob.isMappingCylinder_cylinder (SurfaceIso.sumEmpty S.surface))

end IsAdmissibleTQFT

/-- The values of a symmetric monoidal functor satisfy the laws. -/
theorem isAdmissibleTQFT_of_braided (F : Cob (cobordismLaws C) ⥤ V) [F.Braided] :
    IsAdmissibleTQFT (fun S => F.obj ⟨S⟩) (fun M hM => F.map (Cob.homMk M hM))
      (fun S T => Functor.Monoidal.μIso F ⟨S⟩ ⟨T⟩) (Functor.Monoidal.εIso F) where
  map_comp _ _ _ h₁ h₂ h hX := by
    rw [← F.map_comp, Cob.homMk_comp h₁ h₂ h hX]
  μ_natural _ _ _ hM hM' hX h := by
    have := μ_natural F (Cob.homMk _ hM) (Cob.homMk _ hM')
    rwa [Cob.homMk_tensor hM hM' hX h] at this
  map_congr _ _ h h' e := congrArg F.map (Cob.homMk_congr h h' e)
  map_id S I h hI := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨S⟩) (T := ⟨S⟩) (SurfaceIso.refl S) h hI]
    exact F.map_id _
  associativity S T U A h hA := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩)
      (SurfaceIso.sumAssoc S T U) h hA]
    exact Functor.LaxMonoidal.associativity F ⟨S⟩ ⟨T⟩ ⟨U⟩
  left_unitality S L h hL := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨DecoratedSurface.empty.sum S⟩) (T := ⟨S⟩)
      (SurfaceIso.emptySum S) h hL]
    exact Functor.LaxMonoidal.left_unitality F ⟨S⟩
  right_unitality S R h hR := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨S.sum DecoratedSurface.empty⟩) (T := ⟨S⟩)
      (SurfaceIso.sumEmpty S) h hR]
    exact Functor.LaxMonoidal.right_unitality F ⟨S⟩
  braided S T B h hB := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩) (SurfaceIso.sumComm S T) h hB]
    exact Functor.LaxBraided.braided (F := F) ⟨S⟩ ⟨T⟩

/-- **The laws are those of a symmetric monoidal functor** on the category of admissible decorated
cobordisms up to diffeomorphism: data satisfy them exactly when they are the values of such a
functor `F`, up to isomorphisms `F S ≅ obj S`. -/
theorem isAdmissibleTQFT_iff_exists_braided : IsAdmissibleTQFT obj map m i ↔
    ∃ (F : Cob (cobordismLaws C) ⥤ V) (_ : F.Braided) (e : ∀ S, F.obj S ≅ obj S.surface),
      (∀ S T (M : DecoratedCobordism S.surface T.surface) (hM : M.IsAdmissible),
        F.map (Cob.homMk M hM) ≫ (e T).hom = (e S).hom ≫ map M hM) ∧
      (∀ S T, μ F S T ≫ (e (S ⊗ T)).hom =
        ((e S).hom ⊗ₘ (e T).hom) ≫ (m S.surface T.surface).hom) ∧
      ε F ≫ (e (𝟙_ _)).hom = i.hom := by
  constructor
  · intro h
    let _ := h.coreMonoidal.toMonoidal
    have hb : ∀ S T : Cob (cobordismLaws C), μ h.functor S T ≫ h.functor.map (β_ S T).hom =
        (β_ (h.functor.obj S) (h.functor.obj T)).hom ≫ μ h.functor T S := fun S T =>
      h.braided _ _ _ _ (Cob.isMappingCylinder_cylinder (SurfaceIso.sumComm S.surface T.surface))
    refine ⟨h.functor, { braided := hb }, fun S => Iso.refl _, fun S T M hM => ?_, fun S T => ?_,
      Category.comp_id _⟩
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans ((congrArg (· ≫ (m S.surface T.surface).hom)
        (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
  · rintro ⟨F, _, e, hmap, hm, hi⟩
    let G := F.copyObj (fun S => obj S.surface) e
    let _ : G.Monoidal := Functor.Monoidal.transport (F.isoCopyObj _ e)
    have := Functor.Monoidal.natTransIsMonoidal_of_transport (F.isoCopyObj _ e)
    let _ : G.LaxBraided := Functor.LaxBraided.ofNatIso (F.isoCopyObj _ e)
    let _ : G.Braided := { braided := Functor.LaxBraided.braided }
    have h₁ : @map = fun S T M hM => G.map (X := ⟨S⟩) (Y := ⟨T⟩) (Cob.homMk M hM) := by
      funext S T M hM
      exact (Iso.eq_inv_comp _).2 (hmap ⟨S⟩ ⟨T⟩ M hM).symm
    have h₂ : m = fun S T => Functor.Monoidal.μIso G ⟨S⟩ ⟨T⟩ := by
      funext S T
      ext
      refine Eq.symm ((congrArg (((e ⟨S⟩).inv ⊗ₘ (e ⟨T⟩).inv) ≫ ·) (hm ⟨S⟩ ⟨T⟩)).trans ?_)
      simp [tensorHom_comp_tensorHom_assoc]
    have h₃ : i = Functor.Monoidal.εIso G := by
      ext
      exact hi.symm
    subst h₁ h₂ h₃
    exact isAdmissibleTQFT_of_braided G

end DGGPR
