/-
Separability from an exact pairing of labelled objects.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ProductClass
import Canon.Lemmas.FusionFieldTheory.Converse.FreeRankOne
import Canon.Lemmas.FusionFieldTheory.Converse.PairingMates
import Canon.Lemmas.FusionFieldTheory.Converse.Regular
import Canon.Lemmas.FusionFieldTheory.Converse.Semisimple
import Canon.Lemmas.FusionFieldTheory.Converse.SemisimpleFactor
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.Dual.ProductRigid
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Separability from an exact pairing of labelled objects

For a presentation `P`, let an exact pairing of the classes of `D` and `C` in the homotopy
category have as evaluation and coevaluation the classes of bimodule categories `ev` and `coev`
that are semisimple, `ev` a retract of `C ⊠ D` as a left module category.  Every pairing with `C`
is then `ev` after a morphism to `D`, so `C` is semisimple and `C` as a bimodule category factors
through `ev`: `C` is separable.

* `FusionFieldTheory.isSeparable_of_exactPairing`: the statement.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat

namespace FusionFieldTheory

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

/-- An invertible bimodule category from `Vect` to itself is semisimple. -/
theorem isSemisimple_vect_of_isIso_oneClass
    (J : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k))
    [IsIso (oneClass P J)] : IsSemisimple J.carrier := by
  obtain ⟨N, hN, -⟩ := (isIso_oneClass_iff P J).1 ‹_›
  obtain ⟨Z, ⟨c⟩⟩ := exists_composite J N
  obtain ⟨Φ⟩ := hN Z c
  have : IsSemisimple (regular (FinTensorCat.vect k)).carrier := fgModuleCat_isSemisimple
  have : Φ.hom.toFunctor.IsEquivalence := FinBimodCat.isEquivalence_of_equivalence Φ
  have : IsSemisimple Z.carrier := IsSemisimple.of_isEquivalence Φ.hom.toFunctor.inv
  let one : (regular (FinTensorCat.vect k)).carrier := 𝟙_ (FinTensorCat.vect k).carrier
  refine isSemisimple_of_composite_vect c (Φ.hom.toFunctor.objPreimage one) fun h => ?_
  have h' : IsZero (𝟙_ (FGModuleCat.{w} k)) :=
    (Φ.hom.toFunctor.map_isZero h).of_iso (Φ.hom.toFunctor.objObjPreimageIso one).symm
  exact one_ne_zero (α := k)
    (LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (h'.eq_of_src (𝟙 _) 0)) (1 : k))

/-- An exact pairing of labelled objects by semisimple bimodule categories, of which the
evaluation is a retract as a left module category, makes the tensor category separable. -/
theorem isSeparable_of_exactPairing :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
      (segalDiagram_hoDiagram P.monoidal).monoidalCategory
    ∀ (c : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        ((hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⊗ hoCat.mk (P.obj D) ≅
          hoCat.mk (P.obj E))),
      (∀ {C C' D D' E E' : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C C'}
        {N : FinBimodCat k D D'} {Q : FinTensorCat.Product C D E}
        {Q' : FinTensorCat.Product C' D' E'} {R : FinBimodCat k E E'},
        ExternalProduct M N Q Q' R →
          (c Q).hom ≫ oneClass P R = (oneClass P M ⊗ₘ oneClass P N) ≫ (c Q').hom) →
      (∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D)
        {U : FinTensorCat.Product C (FinTensorCat.vect k) C}
        {U' : FinTensorCat.Product D (FinTensorCat.vect k) D},
        U.IsRightUnit → U'.IsRightUnit →
          (c U).hom ≫ oneClass P M =
            oneClass P M ▷ hoCat.mk (P.obj (FinTensorCat.vect k)) ≫ (c U').hom) →
      ∀ (u : 𝟙_ (hoCat (A.obj (1 : ℕ))) ≅ hoCat.mk (P.obj (FinTensorCat.vect k)))
        {C D E E' : FinTensorCat.{w, w, w + 1} k} (Q : FinTensorCat.Product C D E)
        (Q' : FinTensorCat.Product D C E') {ev : FinBimodCat k E (FinTensorCat.vect k)}
        {coev : FinBimodCat k (FinTensorCat.vect k) E'} [IsSemisimple ev.carrier]
        [IsSemisimple coev.carrier] (R : LeftModuleRetract E.carrier ev.carrier),
        IsRightExactLinear k R.functor →
        ∀ p : ExactPairing (hoCat.mk (P.obj D) : hoCat (A.obj (1 : ℕ))) (hoCat.mk (P.obj C)),
          p.evaluation' = (c Q).hom ≫ oneClass P ev ≫ u.inv →
          p.coevaluation' = u.hom ≫ oneClass P coev ≫ (c Q').inv →
            IsSeparable k C.carrier := by
  let _ : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram P.monoidal).monoidalCategory
  intro c hc hU u C D E E' Q Q' ev coev _ _ R hR p hev hcoev
  let _ := p
  have hε : ExactPairing.evaluation (hoCat.mk (P.obj D)) (hoCat.mk (P.obj C)) =
      (c Q).hom ≫ oneClass P ev ≫ u.inv := hev
  have hη : ExactPairing.coevaluation (hoCat.mk (P.obj D)) (hoCat.mk (P.obj C)) =
      u.hom ≫ oneClass P coev ≫ (c Q').inv := hcoev
  -- a morphism to `Vect` inserted on the right is natural
  have nat : ∀ {X Y : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k X Y)
      {U : FinTensorCat.Product X (FinTensorCat.vect k) X}
      {U' : FinTensorCat.Product Y (FinTensorCat.vect k) Y},
      U.IsRightUnit → U'.IsRightUnit →
      ∀ w : hoCat.mk (P.obj (FinTensorCat.vect k)) ⟶ 𝟙_ (hoCat (A.obj (1 : ℕ))),
        ((c U).inv ≫ _ ◁ w ≫ (ρ_ _).hom) ≫ oneClass P M =
          oneClass P M ≫ (c U').inv ≫ _ ◁ w ≫ (ρ_ _).hom := by
    intro X Y M U U' h h' w
    rw [← cancel_epi (c U).hom, reassoc_of% (hU M h h')]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  obtain ⟨U, hUC⟩ := C.exists_product_isRightUnit
  obtain ⟨V, hUV⟩ := (FinTensorCat.vect k).exists_product_isRightUnit
  obtain ⟨W, hUD⟩ := D.exists_product_isRightUnit
  -- the mate of `C` as a bimodule category to `Vect`
  let θ : (hoCat.mk (P.obj (FinTensorCat.vect k)) : hoCat (A.obj (1 : ℕ))) ⟶
      hoCat.mk (P.obj (FinTensorCat.vect k)) :=
    (c V).inv ≫ _ ◁ u.inv ≫ (ρ_ _).hom
  have : IsIso θ := by dsimp only [θ]; infer_instance
  let w := inv θ ≫ u.inv
  let h := oneClass P (regularVect C) ≫ w
  obtain ⟨K, ⟨eK⟩⟩ := exists_externalProduct (regular D) (regularVect C) Q' W
  obtain ⟨Z₀, ⟨c₀⟩⟩ := exists_composite coev K
  have := isSemisimple_composite_regular_regularVect eK c₀
  obtain ⟨J, hJ⟩ := exists_oneClass_eq P ((c V).inv ≫ _ ◁ w ≫ (ρ_ _).hom)
  have : IsIso (oneClass P J) := by rw [hJ]; dsimp only [w]; infer_instance
  have := isSemisimple_vect_of_isIso_oneClass P J
  obtain ⟨g, ⟨cg⟩⟩ := exists_composite J Z₀
  have : IsSemisimple g.carrier := cg.isDeligneTensorProduct_vect.isSemisimple
  have hK : (c Q').hom ≫ oneClass P K = _ ◁ oneClass P (regularVect C) ≫ (c W).hom := by
    rw [hc eK, oneClass_regular, id_tensorHom]
  have hg : ExactPairing.coevaluation (hoCat.mk (P.obj D)) (hoCat.mk (P.obj C)) ≫
      _ ◁ h ≫ (ρ_ (hoCat.mk (P.obj D))).hom = u.hom ≫ oneClass P g := by
    have hK' : (c Q').inv ≫ _ ◁ oneClass P (regularVect C) =
        oneClass P K ≫ (c W).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hK, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [oneClass_comp P cg, hJ, nat Z₀ hUV hUD, oneClass_comp P c₀, hη]
    simp only [h, whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hK']
  obtain ⟨I, ⟨eI⟩⟩ := exists_externalProduct (regular C) g U Q
  obtain ⟨Z, ⟨cZ⟩⟩ := exists_composite I ev
  have hZ : oneClass P Z = oneClass P (regularVect C) := by
    have h₁ := whiskerLeft_coevaluation_comp_evaluation (d := hoCat.mk (P.obj D)) h
    rw [hg, hε, whiskerLeft_comp, Category.assoc] at h₁
    have h₂ : _ ◁ oneClass P g ≫ (c Q).hom = (c U).hom ≫ oneClass P I := by
      rw [hc eI, oneClass_regular, id_tensorHom]
    rw [reassoc_of% h₂, ← reassoc_of% (oneClass_comp P cZ)] at h₁
    have h₃ : oneClass P Z = ((c U).inv ≫ _ ◁ u.inv ≫ (ρ_ _).hom) ≫
        oneClass P (regularVect C) ≫ inv θ := by
      rw [← cancel_mono u.inv]
      simp only [h, w] at h₁
      simp only [Category.assoc]
      rw [← h₁, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
        Iso.inv_hom_id_assoc]
    rw [h₃, ← Category.assoc, nat (regularVect C) hUC hUV u.inv, Category.assoc]
    exact (congrArg _ (IsIso.hom_inv_id θ)).trans (Category.comp_id _)
  obtain ⟨Φ⟩ := (oneClass_eq_iff P).1 hZ
  have : IsSemisimple C.carrier :=
    @isSemisimple_of_pairing_composite _ _ _ _ _ Q _ _ _ U _ _ R hR hUC _ eI _ cZ Φ.hom.toFunctor
      (isEquivalence_of_equivalence Φ)
      Φ.hom.leftLinear
  -- the mate of `C` as a bimodule category over itself
  obtain ⟨E₀, ⟨P₀⟩⟩ := FinTensorCat.exists_product C C.mop
  obtain ⟨f, hf, -⟩ := existsUnique_whiskerLeft_comp_evaluation (d := hoCat.mk (P.obj D))
    ((c P₀).hom ≫ oneClass P P₀.evaluation ≫ u.inv)
  obtain ⟨g', rfl⟩ := exists_oneClass_eq P f
  obtain ⟨I', ⟨eI'⟩⟩ := exists_externalProduct (regular C) g' P₀ Q
  obtain ⟨Z', ⟨cZ'⟩⟩ := exists_composite I' ev
  obtain ⟨Φ'⟩ : Nonempty (Bicategory.Equivalence Z' P₀.evaluation) := by
    refine (oneClass_eq_iff P).1 ?_
    have h₂ : _ ◁ oneClass P g' ≫ (c Q).hom = (c P₀).hom ≫ oneClass P I' := by
      rw [hc eI', oneClass_regular, id_tensorHom]
    rw [hε, reassoc_of% h₂, cancel_epi, ← Category.assoc, cancel_mono] at hf
    rw [oneClass_comp P cZ', hf]
  exact isSeparable_of_pairing_composite R eI' cZ' Φ'

end FusionFieldTheory
