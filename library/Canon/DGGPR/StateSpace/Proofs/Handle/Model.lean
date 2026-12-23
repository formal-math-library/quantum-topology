/-
The model of coupons on the standard surface.
-/
import Canon.DGGPR.StateSpace.Proofs.Handle.Readings
import Canon.DGGPR.StateSpace.Proofs.Handle.Surfaces

/-!
# The model of coupons on the standard surface

At the two halves of the segment for marks the fillings by the handlebody with a coupon on the
loops read as the morphisms from the bundle of a finger to the power of the coend, those of both
fingers as the morphisms from the product of the bundles, and a cap on a pair puts its vector into
the factor of that pair.  With the closings and the bounds this is a model of coupons.

## Main definitions

* `FieldTheoryResults.DGGPR.modelUnit`: the vector of a capped pair.
* `FieldTheoryResults.DGGPR.HasRowBounds`, `FieldTheoryResults.DGGPR.HasRowCaps`: the bounds and the caps.
* `FieldTheoryResults.DGGPR.fingerReading`, `FieldTheoryResults.DGGPR.handleSiteModel`.
-/

open CategoryTheory MonoidalCategory TensorCat Canon Canon.SpinTQFT DGGPR DGGPR.Spanning
  DGGPR.StateSpace

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {L : CobordismLaws C} (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) (g : ℕ)

/-- The vector of a capped pair of points in its bundle. -/
def modelUnit (θ : 𝟭 C ≅ 𝟭 C) (A : (isProjective C).FullSubcategory) :
    𝟙_ C ⟶ (modelBundle A).obj :=
  capVector (Q' := ((rowObj (fingerRow A.obj))ᘁ : C)) (fingerCap θ A.obj)

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RigidCategory C] in
/-- A row under a finger has a projective colour. -/
theorem exists_projective_fingerRow {A : C} (hA : Projective A) :
    ∃ j, Projective ((fingerRow A).get j).1 :=
  ⟨⟨0, by simp⟩, hA⟩

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RigidCategory C] in
/-- A row under two fingers has a projective colour. -/
theorem exists_projective_pairFingerRow (A : C) {B : C} (hB : Projective B) :
    ∃ j, Projective ((pairFingerRow A B).get j).1 :=
  ⟨⟨0, by simp⟩, hB⟩

variable (F : C)

/-- The spaces of the surfaces with rows are bounded by the invariants of the row beside the
power of `F`. -/
def HasRowBounds : Prop :=
  ∀ (s : Shrink) (row : List (C × Bool)), (∃ j, Projective (row.get j).1) →
    Module.finrank k (Space τ (⟨rowSurface g s row⟩ : Cob L)) ≤
      Module.finrank k (𝟙_ C ⟶ rowObj row ⊗ BraidRep.tensorPow F (g + 1))

/-- The caps of the two sites act on the fillings of the row of four as the caps of its parts on
the coupons. -/
def HasRowCaps (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  ∀ (p : ColourPair C) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g (pairFingerRow p.1.obj p.2.obj) X)),
    FillingKernel.map ((doubleRowIso g L p).inv ≫ (rowSitePair g).capSecond p)
        (rowClass L τ g Shrink.id (exists_projective_pairFingerRow _ p.2.property) X φ) =
      FillingKernel.map (underRowIso g L (firstMember p)).inv
        (rowClass L τ g (Shrink.half true) (exists_projective_fingerRow p.1.property) X
          (capLeftCoupon (fingerCap θ p.2.obj) φ)) ∧
    FillingKernel.map ((doubleRowIso g L p).inv ≫ (rowSitePair g).capFirst p)
        (rowClass L τ g Shrink.id (exists_projective_pairFingerRow _ p.2.property) X φ) =
      FillingKernel.map (underRowIso g L (secondMember p)).inv
        (rowClass L τ g (Shrink.half false) (exists_projective_fingerRow p.2.property) X
          (capRightCoupon (fingerCap θ p.1.obj) φ))

variable {τ g F} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  [IsAlgClosed k] (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  {θ : 𝟭 C ≅ 𝟭 C} (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
  {G : C} (hG : Epi (toRightCoendLeg i G)) (hw : IsNondegeneratePairing w)
  (hone : ∀ (b : Bool) (A : (isProjective C).FullSubcategory),
    HasClosings (L := L) τ (Shrink.half b) i w t (P := modelBundle A)
      (couponReading k i g (fingerRow A.obj)) (exists_projective_fingerRow A.property))
  (htwo : ∀ A B : (isProjective C).FullSubcategory,
    HasClosings (L := L) τ Shrink.id i w t
      (P := ⟨(modelBundle A).obj ⊗ (modelBundle B).obj,
        (ht.2.1.2 _ (modelBundle B).obj (modelBundle A).property).1⟩)
      (pairReading k i g (fingerRow B.obj) (fingerRow A.obj))
      (exists_projective_pairFingerRow A.obj B.property))
  (hbound : HasRowBounds τ g F)

omit [BraidedCategory C] [IsAlgClosed k] in
/-- The invariants of a row of two parts are the morphisms from the product of their duals. -/
theorem finrank_pairHom (r r' : List (C × Bool)) (X : C) :
    Module.finrank k (𝟙_ C ⟶ rowObj (r ++ r') ⊗ X) =
      Module.finrank k (((rowObj r')ᘁ : C) ⊗ ((rowObj r)ᘁ : C) ⟶ X) :=
  ((Linear.homCongr k (Iso.refl (𝟙_ C))
    (whiskerRightIso (DefectTQFT.HandlebodyModel.rowAppendIso r r').symm X)).trans
    (bendPair (rowObj r) (rowObj r') X)).finrank_eq

/-- The reading of the surface with a row of two in a half. -/
def fingerReading (b : Bool) (A : (isProjective C).FullSubcategory) :
    Reading t ((pointedKernel τ).Space (⟨rowSurface g (Shrink.half b) (fingerRow A.obj)⟩ : Cob L))
      (modelBundle A) (BraidRep.tensorPow F (g + 1)) :=
  rowReading (exists_projective_fingerRow A.property) hG hw
    (surjective_couponReading i (fun _ => hG) (modelBundle A).property) (hone b A)
    (finrank_pointed_le (hasProjectivePoints_rowSurface (exists_projective_fingerRow A.property))
      (hbound _ _ (exists_projective_fingerRow A.property)))

/-- The reading of the surface with the row of four. -/
def twoFingerReading (A B : (isProjective C).FullSubcategory) :
    Reading t
      ((pointedKernel τ).Space (⟨rowSurface g Shrink.id (pairFingerRow A.obj B.obj)⟩ : Cob L))
      ⟨(modelBundle A).obj ⊗ (modelBundle B).obj,
        (ht.2.1.2 _ (modelBundle B).obj (modelBundle A).property).1⟩
      (BraidRep.tensorPow F (g + 1)) :=
  rowReading (exists_projective_pairFingerRow A.obj B.property) hG hw
    (surjective_pairReading i (fun _ => hG)
      (ht.2.1.2 _ (modelBundle B).obj (modelBundle A).property).1) (htwo A B)
    ((finrank_pointed_le
      (hasProjectivePoints_rowSurface (exists_projective_pairFingerRow A.obj B.property))
      (hbound _ _ (exists_projective_pairFingerRow A.obj B.property))).trans_eq
        ((bend (k := k) _ _).finrank_eq.symm.trans (finrank_pairHom _ _ _)))

variable [∀ T : Cob L, FiniteDimensional k ((pointedKernel τ).Space T)]
  (hG₀ : Projective G) (hG1 : 𝟙 G ≠ 0) (hcap : HasRowCaps τ g θ)

/-- The reading of the surface under a finger of the model. -/
def memberReading (a : Member C) :
    Reading t ((pointedKernel τ).Space ((rowSitePair g).under (L := L) a)) (modelBundle a.2)
      (BraidRep.tensorPow F (g + 1)) :=
  (fingerReading hG hw hone hbound (!a.1) a.2).map
    (spaceEquiv (underRowIso g L a).symm)

/-- The reading of the surface under both fingers of the model. -/
def colourPairReading (p : ColourPair C) :
    Reading t
      ((pointedKernel τ).Space (⟨(rowSitePair g).double false p.1.obj p.2.obj⟩ : Cob L))
      ⟨(modelBundle p.1).obj ⊗ (modelBundle p.2).obj,
        (ht.2.1.2 _ (modelBundle p.2).obj (modelBundle p.1).property).1⟩
      (BraidRep.tensorPow F (g + 1)) :=
  (twoFingerReading ht hG hw htwo hbound p.1 p.2).map
    (spaceEquiv (doubleRowIso g L p).symm)

/-- **The model of coupons on the standard surface.** -/
def handleSiteModel : SiteModel τ (rowSitePair g) (BraidRep.tensorPow F (g + 1)) :=
  SiteModel.ofReadings hC h1 hu ht ht0 modelBundle (modelUnit θ) ⟨G, hG₀⟩
    (capVector_fingerCap_ne_zero θ hG1) (memberReading hG hw hone hbound)
    (colourPairReading ht hG hw htwo hbound)
    (fun p a => ⟨⟨a.1, capLeftCoupon (fingerCap θ p.2.obj) a.2⟩,
      (FillingKernel.map_map _ _ _).trans (hcap p a.1 a.2).1, couponReading_capLeft i _ a.2⟩)
    (fun p a => ⟨⟨a.1, capRightCoupon (fingerCap θ p.1.obj) a.2⟩,
      (FillingKernel.map_map _ _ _).trans (hcap p a.1 a.2).2, couponReading_capRight i _ a.2⟩)

end FieldTheoryResults.DGGPR

end
