/-
Turned classes of fillings give actions on the model of coupons.
-/
import Canon.DGGPR.StateSpace.Proofs.Handle.CapSquare
import Canon.DGGPR.StateSpace.Proofs.Handle.Curves
import Canon.DGGPR.StateSpace.Proofs.Handle.Model

/-!
# Actions from turned fillings

A diffeomorphism of the standard surface that fixes the plane of the first site acts on the model
as `A` when its mapping cylinder carries the class of each filling of the surface under the finger
of the generator to a multiple, always the same, of the class of a filling that reads as the
reading followed by `A`.  Tests that see fillings through the trace tell such classes apart.

## Main definitions

* `FieldTheoryResults.DGGPR.TurnsClasses`: turned classes.

## Main results

* `FieldTheoryResults.DGGPR.turnsClasses_of_closings`: turned classes from turned values on closings.
* `FieldTheoryResults.DGGPR.turnActs_handleSiteModel`: the action.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory TensorCat Canon Canon.SpinTQFT DGGPR DGGPR.Spanning
  DGGPR.StateSpace

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

/-- Mapping cylinders on surfaces with equal sets of marked points agree through the identity. -/
theorem exists_cylinder_marks_eq {C : Type (v + 1)} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {L : CobordismLaws C} {S : DecoratedSurface C}
    {m m' : Set (MarkedPoint C S.surface)} (hm : m.Finite) (hi : Set.InjOn MarkedPoint.pt m)
    (hm' : m'.Finite) (hi' : Set.InjOn MarkedPoint.pt m') (h : m = m')
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (N : DecoratedCobordism (⟨S.toExtendedSurface, m', hm', hi'⟩ : DecoratedSurface C)
      ⟨S.toExtendedSurface, m', hm', hi'⟩) (hN : N.IsAdmissible)
    (hNf : DecoratedCobordism.IsMappingCylinder (S := ⟨S.toExtendedSurface, m', hm', hi'⟩)
      (S' := ⟨S.toExtendedSurface, m', hm', hi'⟩) f N) :
    ∃ (N₀ : DecoratedCobordism (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface C)
        ⟨S.toExtendedSurface, m, hm, hi⟩) (h₀ : N₀.IsAdmissible),
      DecoratedCobordism.IsMappingCylinder (S := ⟨S.toExtendedSurface, m, hm, hi⟩)
        (S' := ⟨S.toExtendedSurface, m, hm, hi⟩) f N₀ ∧
      Cob.homMk (S := (⟨⟨S.toExtendedSurface, m, hm, hi⟩⟩ : Cob L))
          (T := ⟨⟨S.toExtendedSurface, m, hm, hi⟩⟩) N₀ h₀ =
        Cob.ofIso (L := L) (S := ⟨⟨S.toExtendedSurface, m, hm, hi⟩⟩)
            (T := ⟨⟨S.toExtendedSurface, m', hm', hi'⟩⟩) (marksIso h) ≫
          Cob.homMk N hN ≫ Cob.ofIso (L := L) (S := ⟨⟨S.toExtendedSurface, m', hm', hi'⟩⟩)
            (T := ⟨⟨S.toExtendedSurface, m, hm, hi⟩⟩) (marksIso h.symm) := by
  subst h
  refine ⟨N, hN, hNf, ?_⟩
  rw [show (marksIso (S := S) (hm := hm) (hi := hi) (hm' := hm') (hi' := hi') rfl) =
    SurfaceIso.refl _ from SurfaceIso.ext_apply fun _ => rfl, Cob.ofIso_refl]
  simp

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {L : CobordismLaws C} {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k} {g : ℕ} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

variable (i) in
/-- A morphism of the surface with the row of two of the colour `G` in the right half carries the
class of each filling to a multiple, always the same, of that of one reading as the reading
followed by `A`. -/
def TurnsClasses (G : (isProjective C).FullSubcategory)
    (m : (⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩ : Cob L) ⟶
      ⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩)
    (A : BraidRep.tensorPow F (g + 1) ⟶ BraidRep.tensorPow F (g + 1)) : Prop :=
  ∃ d : k, d ≠ 0 ∧ ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow G.obj) X)),
    ∃ (X' : Fin (g + 1) → C) (φ' : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow G.obj) X')),
      couponReading k i g (fingerRow G.obj) X' φ' = couponReading k i g (fingerRow G.obj) X φ ≫ A ∧
        FillingKernel.map m
            (rowClass L τ g (Shrink.half true) (exists_projective_fingerRow G.property) X φ) =
          d • rowClass L τ g (Shrink.half true) (exists_projective_fingerRow G.property) X' φ'

variable {w : F ⊗ F ⟶ 𝟙_ C} [IsAlgClosed k] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
  {G : C} (hG : Epi (toRightCoendLeg i G)) (hw : IsNondegeneratePairing w)
  (hone : ∀ (b : Bool) (A : (isProjective C).FullSubcategory),
    HasClosings (L := L) τ (Shrink.half b) i w t (P := modelBundle A)
      (couponReading k i g (fingerRow A.obj)) (exists_projective_fingerRow A.property))
  (hbound : HasRowBounds τ g F)
  [∀ T : Cob L, FiniteDimensional k ((pointedKernel τ).Space T)] (hG₀ : Projective G)

include hC h1 hu ht ht0 hG hw hone hbound in
/-- **Turned classes from turned values.** When a family of tests sees the fillings through the
trace and has on the turned class of each filling the value of its reading followed by `A`, up to
one factor, the morphism turns classes. -/
theorem turnsClasses_of_closings
    {m : (⟨rowSurface g (Shrink.half true) (fingerRow G)⟩ : Cob L) ⟶
      ⟨rowSurface g (Shrink.half true) (fingerRow G)⟩}
    {A : BraidRep.tensorPow F (g + 1) ⟶ BraidRep.tensorPow F (g + 1)} {c c' : k} (hc : c ≠ 0)
    (hc' : c' ≠ 0)
    (h : ∀ (Y : Fin (g + 1) → C)
        (q : 𝟙_ C ⟶ RibbonDiagramB.obj (loopRow (g + 1) Y) ⊗ (modelBundle ⟨G, hG₀⟩).obj),
      ∃ N : (⟨rowSurface g (Shrink.half true) (fingerRow G)⟩ : Cob L) ⟶ 𝟙_ (Cob L),
        ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow G) X)),
          testValue N (rowClass L τ g (Shrink.half true) (exists_projective_fingerRow hG₀) X φ) =
            c * t (modelBundle ⟨G, hG₀⟩)
              (couponReading k i g (fingerRow G) X φ ≫ closingForm i w (g + 1) Y q) ∧
          testValue N (FillingKernel.map m
              (rowClass L τ g (Shrink.half true) (exists_projective_fingerRow hG₀) X φ)) =
            c' * t (modelBundle ⟨G, hG₀⟩)
              ((couponReading k i g (fingerRow G) X φ ≫ A) ≫ closingForm i w (g + 1) Y q)) :
    TurnsClasses (τ := τ) i ⟨G, hG₀⟩ m A := by
  let R := fingerReading hG hw hone hbound true ⟨G, hG₀⟩
  refine ⟨c⁻¹ * c', mul_ne_zero (inv_ne_zero hc) hc', fun X φ => ?_⟩
  obtain ⟨⟨X', φ'⟩, hφ'⟩ := R.surjective_rd (couponReading k i g (fingerRow G) X φ ≫ A)
  refine ⟨X', φ', hφ', ?_⟩
  obtain ⟨f, hf⟩ := (R.equiv hC h1 hu ht ht0).surjective (FillingKernel.map m
    (rowClass L τ g (Shrink.half true) (exists_projective_fingerRow hG₀) X φ))
  obtain ⟨⟨X₁, φ₁⟩, rfl⟩ := R.surjective_rd f
  replace hf := (R.equiv_rd hC h1 hu ht ht0 ⟨X₁, φ₁⟩).symm.trans hf
  have e : R.rd ⟨X₁, φ₁⟩ = (c⁻¹ * c') • R.rd ⟨X', φ'⟩ := by
    refine sub_eq_zero.1 ((trace_comp_nondegenerate hC h1 hu ht ht0 _ _).2 _ fun b => ?_)
    obtain ⟨⟨Y, q⟩, rfl⟩ := R.surjective_form b
    obtain ⟨N, hN⟩ := h Y q
    have e₁ := (hN X₁ φ₁).1
    rw [show rowClass L τ g (Shrink.half true) (exists_projective_fingerRow hG₀) X₁ φ₁ =
      R.vec ⟨X₁, φ₁⟩ from rfl, hf, (hN X φ).2, ← hφ'] at e₁
    rw [Preadditive.sub_comp, map_sub, Linear.smul_comp, map_smul, smul_eq_mul, mul_assoc]
    exact sub_eq_zero.2 (mul_left_cancel₀ hc (by rw [mul_inv_cancel_left₀ hc]; exact e₁.symm))
  have e₂ := congrArg (R.equiv hC h1 hu ht ht0) e
  exact hf.symm.trans ((R.equiv_rd hC h1 hu ht ht0 ⟨X₁, φ₁⟩).symm.trans (e₂.trans
    ((map_smul _ _ _).trans (congrArg ((c⁻¹ * c') • ·) (R.equiv_rd hC h1 hu ht ht0 ⟨X', φ'⟩)))))

variable (htwo : ∀ A B : (isProjective C).FullSubcategory,
    HasClosings (L := L) τ Shrink.id i w t
      (P := ⟨(modelBundle A).obj ⊗ (modelBundle B).obj,
        (ht.2.1.2 _ (modelBundle B).obj (modelBundle A).property).1⟩)
      (pairReading k i g (fingerRow B.obj) (fingerRow A.obj))
      (exists_projective_pairFingerRow A.obj B.property))
  (hG1 : 𝟙 G ≠ 0) (hcap : HasRowCaps τ g θ)
  {obj : DecoratedSurface C → FGModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (htq : IsAdmissibleTQFT obj map μ u)
  (e : ∀ T : DecoratedSurface C, (pointedKernel τ).Space (⟨T⟩ : Cob L) ≃ₗ[k] obj T)
  (hnat : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (h : M.IsAdmissible) x,
    map M h (e S x) = e T (FillingKernel.map (Cob.homMk (S := (⟨S⟩ : Cob L)) (T := ⟨T⟩) M h) x))

include htq e hnat in
/-- **Actions on the model from turned classes.** -/
theorem turnActs_handleSiteModel {γ : Set (baseSurface (C := C) g).surface.carrier}
    {A : BraidRep.tensorPow F (g + 1) ≅ BraidRep.tensorPow F (g + 1)}
    (f : (baseSurface (C := C) g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (baseSurface (C := C) g).surface.carrier)
    (hf : (baseSurface (C := C) g).surface.orientation.Preserves
      (baseSurface (C := C) g).surface.orientation f)
    (hcls : ∀ s, Surface.IsDehnTwist (baseSurface (C := C) g).surface.orientation ∅ γ s →
      ∃ F : Surface.diffeoGroup (baseSurface (C := C) g).surface.orientation
          (∅ : Set (baseSurface (C := C) g).surface.carrier),
        QuotientGroup.mk F = s ∧ (F : _ ≃ₜ _) = f.toHomeomorph)
    (hfix : ∀ a, f (((rowSitePair (C := C) g).site false G).plane a) =
      ((rowSitePair (C := C) g).site false G).plane a)
    {N : DecoratedCobordism (rowSurface g (Shrink.half true) (fingerRow G))
      (rowSurface g (Shrink.half true) (fingerRow G))} (hN : N.IsAdmissible)
    (hNf : DecoratedCobordism.IsMappingCylinder (S := rowSurface g (Shrink.half true) (fingerRow G))
      (S' := rowSurface g (Shrink.half true) (fingerRow G)) f N)
    (hturn : TurnsClasses (τ := τ) i ⟨G, hG₀⟩
      (Cob.homMk (L := L) (S := ⟨rowSurface g (Shrink.half true) (fingerRow G)⟩)
        (T := ⟨rowSurface g (Shrink.half true) (fingerRow G)⟩) N hN) A.hom) :
    (handleSiteModel hC h1 hu ht ht0 hG hw hone htwo hbound hG₀ hG1 hcap).TurnActs γ A := by
  obtain ⟨B, hBa, hB⟩ := DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty
    (S := baseSurface (C := C) g) (T := baseSurface (C := C) g) rfl rfl f hf
  obtain ⟨N₀, hN₀, hN₀f, heq⟩ := exists_cylinder_marks_eq (L := L) (S := baseSurface (C := C) g)
    ((rowSitePair (C := C) g).site false G).surface.finite_marks
    ((rowSitePair (C := C) g).site false G).surface.injOn_pt
    (rowSurface g (Shrink.half true) (fingerRow G)).finite_marks
    (rowSurface g (Shrink.half true) (fingerRow G)).injOn_pt
    (marks_surface_rowSite g true G) N hN hNf
  obtain ⟨d₀, hd₀, hsq⟩ := exists_smul_cap_square htq e hnat
    ((rowSitePair (C := C) g).site false G) rfl hf hfix hN₀f hN₀ hB hBa
  refine ⟨f, B, hBa, hcls, hB, ?_⟩
  obtain ⟨d, hd, hcl⟩ := hturn
  let R := memberReading hG hw hone hbound (false, ⟨G, hG₀⟩)
  have hlift : ∀ x, FillingKernel.map
      (Cob.homMk (S := (rowSitePair g).under (L := L) (false, ⟨G, hG₀⟩))
        (T := (rowSitePair g).under (L := L) (false, ⟨G, hG₀⟩)) N₀ hN₀)
      (R.equiv hC h1 hu ht ht0 x) =
      d • R.equiv hC h1 hu ht ht0 (x ≫ A.hom) := fun x => by
    obtain ⟨a, rfl⟩ := R.surjective_rd x
    obtain ⟨X', φ', hr, hm⟩ := hcl a.1 a.2
    have hr' : R.rd ⟨X', φ'⟩ = R.rd a ≫ A.hom := hr
    rw [← hr']
    refine ((congrArg _ (R.equiv_rd hC h1 hu ht ht0 a)).trans ?_).trans
      (congrArg (d • ·) (R.equiv_rd hC h1 hu ht ht0 ⟨X', φ'⟩)).symm
    show FillingKernel.map _ (FillingKernel.map (underRowIso g L (false, ⟨G, hG₀⟩)).inv _) =
      d • FillingKernel.map (underRowIso g L (false, ⟨G, hG₀⟩)).inv _
    rw [← map_smul]
    refine Eq.trans ?_ (congrArg (FillingKernel.map _) hm)
    rw [FillingKernel.map_map, FillingKernel.map_map]
    refine congrArg (fun q => FillingKernel.map q _) ?_
    refine (congrArg ((underRowIso g L (false, ⟨G, hG₀⟩)).inv ≫ ·) heq).trans ?_
    exact Iso.inv_hom_id_assoc (underRowIso g L (false, ⟨G, hG₀⟩)) _
  refine ⟨d₀⁻¹ * d, mul_ne_zero (inv_ne_zero hd₀) hd, ?_⟩
  intro x
  simp only [handleSiteModel, SiteModel.ofReadings, SiteModel.vector]
  have e₁ := hsq (R.equiv hC h1 hu ht ht0 x)
  erw [hlift x, map_smul] at e₁
  rw [mul_smul]
  exact (inv_smul_smul₀ hd₀ _).symm.trans (congrArg (d₀⁻¹ • ·) e₁.symm)

end FieldTheoryResults.DGGPR

end
