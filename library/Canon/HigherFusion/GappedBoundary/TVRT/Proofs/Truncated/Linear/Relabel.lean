/-
A fully faithful functor from the endomorphisms of the unit of Fus to Cat_C is linear for one choice
of labels of Cat_C.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.UnitArrowModel
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Linear.CatC
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Linear.Lift
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.SameArrows
import Canon.Lemmas.HigherFusion.GappedBoundary.ConjugateLabels

/-!
# The endomorphisms of the unit of `Fus` act linearly

A fully faithful functor from the endomorphisms of the unit of `Fus` to `Cat_ℂ` need not be linear:
it acts on the complex numbers, which are the endomorphisms of the identity of the identity of the
unit, by an automorphism of the field. When `Cat_ℂ` is labelled anew by this automorphism, the same
functor is linear.

* `FurtherProofs.TVRT.exists_isLinearAlong_relabel`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion FusionFieldTheory
open TensorCat
open BraidedDualizability.Invertible (isEquivalentObj_unit_iff)

noncomputable section

namespace FurtherProofs.TVRT

section Fus

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The image of a unit of the model of `Fus` is a unit. -/
theorem isUnitObj_incl (b : (E.model.obj (0 : ℕ)).Obj) :
    IsUnitObj E.part (objMap (E.incl.app (1 : ℕ)) (gammaBase E.model b (1 : ℕ))) :=
  ⟨E.part_complete.1, objMap (E.incl.app (0 : ℕ)) b, by
    rw [objMap_app_gammaBase E.incl b (1 : ℕ)]
    exact IsEquivalentObj.refl _ _⟩

/-- Among the endomorphisms of the identity of the identity of a unit of the model of `Fus` the
numbers are those of an object of a linear category. -/
theorem exists_linked_fus (b : (E.model.obj (0 : ℕ)).Obj) :
    ∃ (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)) (m : M.carrier) (R : _),
      Linked m (hoCat.mk (((E.model.obj (1 : ℕ)).homSpace _ _).idHom
        ((E.model.obj (1 : ℕ)).idHom (gammaBase E.model b (1 : ℕ))))) R ∧
      ∀ (z : ℂ) (ℓ : (endId ((E.model.obj (1 : ℕ)).homSpace _ _)
        ((E.model.obj (1 : ℕ)).idHom (gammaBase E.model b (1 : ℕ)))).Obj),
        E.IsNumber z ℓ → R (z • 𝟙 m) (hoCat.homMk ℓ) := by
  let v := gammaBase E.model b (1 : ℕ)
  let u := objMap (E.incl.app (1 : ℕ)) v
  obtain ⟨M, -, G, hG, hl⟩ := E.exists_linearComparison_unitArrow (isUnitObj_incl E b)
    ((E.part.obj (1 : ℕ)).idHom u)
  have h := linked_of_map (homSpaceMap (E.incl.app (1 : ℕ)) v v)
    (objMap_homSpaceMap_idHom (E.incl.app (1 : ℕ)) v) (isEquivalence_map_of_isDwyerKanEquivalence _
      ((E.model_complete.2 (1 : ℕ)).1.homSpace _ _) ((E.part_complete.2 (1 : ℕ)).1.homSpace _ _) _
        ((E.fullyFaithful v v).2 _ _))
  refine ⟨M, _, _, (h.trans (Linked.of_functor G (Iso.refl _))).symm, fun z ℓ hz => ?_⟩
  refine ⟨_, ⟨ℓ, rfl, rfl⟩, (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)⟩
  exact (hl z (𝟙 _) _ hz).trans (congrArg (z • ·) (G.map_id _))

end Fus

/-- Two unit objects of a complete symmetric monoidal object are equivalent. -/
theorem isEquivalentObj_of_isUnitObj {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)}
    (hD : IsSymmetricMonoidal D) (hc : IsCompleteNFoldSegal (D.obj (1 : ℕ)))
    {x y : (D.obj (1 : ℕ)).Obj} (hx : IsUnitObj D x) (hy : IsUnitObj D y) :
    IsEquivalentObj (D.obj (1 : ℕ)) x y := by
  obtain ⟨-, e, he⟩ := hx
  exact isEquivalentObj_trans_of_isCompleteNFoldSegal hc (isEquivalentObj_symm he)
    ((isEquivalentObj_unit_iff hD hc hy e _).1 (IsEquivalentObj.refl _ _))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{1} (2 + 1)} (hD : IsSymmetricMonoidal D)
  (hc : IsCompleteNFoldSegal (D.obj (1 : ℕ))) {e : (D.obj (0 : ℕ)).Obj}
  (η : CobordismLurie.liftGamma.{1} E.model ⟶ D)
  (hη : ∀ M, IsWeakEquivalence ((η.app (1 : ℕ)).app M)) (b : (E.model.obj (0 : ℕ)).Obj)
  {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K) (f : loopGamma 1 D e ⟶ K)
  (hf : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (f.app (1 : ℕ)) x y))
include hD hc hη hf

/-- A fully faithful functor from the endomorphisms of the unit of `Fus` to `Cat_ℂ` is ℂ-linear when
`Cat_ℂ` is labelled anew by an automorphism of the field of complex numbers. -/
theorem exists_isLinearAlong_relabel :
    ∃ σ : ℂ ≃+* ℂ,
      IsLinearAlong (η.app (1 : ℕ)) b (AdditionalLemmas.ConjugateLabels.relabel σ P) f := by
  let A := E.model.obj (1 : ℕ)
  let X := D.obj (1 : ℕ)
  let v : A.Obj := gammaBase E.model b (1 : ℕ)
  have hu : IsUnitObj D (objMap (η.app (1 : ℕ)) (ULift.up v)) :=
    ⟨hD, objMap (η.app (0 : ℕ)) (ULift.up b),
      objMap_app_gammaBase η (ULift.up b) (1 : ℕ) ▸ IsEquivalentObj.refl _ _⟩
  obtain ⟨γ, h₀, h₁⟩ := Core.exists_pathUple_obj hc (isEquivalentObj_of_isUnitObj hD hc hu
    ⟨hD, e, IsEquivalentObj.refl _ (gammaBase D e (1 : ℕ))⟩)
  have hX := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hc) γ γ
  have k (i : Fin 2) {x : X.Obj} (h : objMap (pathUple.ev X i) γ = x) :=
    Core.isEquivalence_map_homSpaceMapOfEq hX (isCompleteNFoldSegal_homSpace hc x x)
      (Core.isWeakEquivalence_homSpaceMapOfEq_ev hc i h h) (objMap_homSpaceMapOfEq_idHom _ h)
        (objMap_homSpaceMapOfEq_idHom _ h)
  obtain ⟨M, m, R₀, l₀, r₀⟩ := exists_linked_fus E b
  have l₁ := linked_of_lift (E.model_complete.2 (1 : ℕ)) hc (η.app (1 : ℕ)) hη v
  have l₂ := linked_of_corresponds _ _ (k 0 h₀) (k 1 h₁)
  obtain ⟨R₃, l₃, r₃⟩ := exists_linked_number P (hc.1.homSpace _ _) (f.app (1 : ℕ)) (hf _ _)
    (isEquivalentObj_of_isUnitObj P.monoidal.1 (P.monoidal.2 (1 : ℕ))
      (isUnitObj_map f P.monoidal.1 (Supplements.isUnitObj_loopUnit hD e))
        P.isCatC.product.2.1)
  have : IsLocallyFinite ℂ M.carrier := M.isFiniteAbelian.toIsLocallyFinite
  have := IsLocallyFinite.hasFiniteBiproducts ℂ M.carrier
  have := IsLocallyFinite.finite_hom (k := ℂ) m m
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_of_linked (((l₀.trans l₁).trans l₂).trans l₃)
    bijective_algebraMap_line
  refine ⟨τ.symm, γ, h₀, h₁, fun z ℓ ℓ' hz t => ?_⟩
  obtain ⟨w, hw, hn⟩ := r₃ ℓ'
  have h := AdditionalLemmas.ConjugateLabels.isNumber_relabel τ.symm hn
  rwa [hτ z w ⟨_, ⟨_, ⟨_, r₀ z ℓ hz, ℓ, rfl, rfl⟩, _, ℓ', t, rfl, rfl⟩, hw⟩,
    RingEquiv.symm_apply_apply] at h

end FurtherProofs.TVRT
