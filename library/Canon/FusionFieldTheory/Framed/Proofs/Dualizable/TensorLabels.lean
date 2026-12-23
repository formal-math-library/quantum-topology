import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.FirstDirection
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LabelEdges
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.FusionFieldTheory.Dualizable.MonoidalZigzag
import Canon.Lemmas.TensorCat.Dual.UnitProduct

/-!
# Labels and the tensor product of the truncation to one direction

For a presentation `P` the bimodule categories give morphisms of the homotopy category of the
truncation to one direction between the objects of their tensor categories, with the classes of
1-morphisms of their labels. They compose by relative Deligne products, and in every symmetric
monoidal structure read off the truncation they multiply by external products along one family of
isomorphisms at the Deligne products, with the object of `Vect` as the unit. So they form a
monoidal reading.

## Main definitions and results

* `FusionFieldTheory.Dualizable.labelObj`, `FusionFieldTheory.Dualizable.labelMor`, with
  `truncArrowClass_labelMor`, `labelMor_eq_iff`, `labelMor_regular`, `labelMor_comp` and
  `exists_labelMor_eq`.
* `FusionFieldTheory.Dualizable.exists_monoidalReading`: the reading of a presentation.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace TensorCat CobordismLow.DualLink

namespace FusionFieldTheory.Dualizable

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

variable {C D E : FinTensorCat.{0, 0, 1} k}

/-- The object of a tensor category in the truncation to one direction. -/
noncomputable def labelObj (C : FinTensorCat.{0, 0, 1} k) :
    hoCat ((truncOne A).obj (1 : ℕ)) :=
  levelObj (hoCat.mk (P.obj C))

/-- Its object of the space is that of the tensor category. -/
noncomputable def labelObjIso (C : FinTensorCat.{0, 0, 1} k) :
    (toLevel A (1 : ℕ)).obj (labelObj P C) ≅ hoCat.mk (P.obj C) :=
  levelObjIso (A := A) (m := (1 : ℕ)) (hoCat.mk (P.obj C))

/-- Its class is that of the object of the tensor category. -/
theorem objClass_labelObj (C : FinTensorCat.{0, 0, 1} k) :
    objClass (labelObj P C) = SSet.π₀.mk (P.obj C) :=
  (objClass_eq (A := A) (labelObj P C)).trans
    (congrArg (fun p : hoCat (A.obj (1 : ℕ)) => SSet.π₀.mk p.as)
      (toSpace_truncObject (A.obj (1 : ℕ)) (P.obj C)))

/-- The morphism of a bimodule category in the truncation to one direction. -/
noncomputable def labelMor (M : FinBimodCat k C D) : labelObj P C ⟶ labelObj P D :=
  haveI := full_toSpace P.complete
  (toLevel A (1 : ℕ)).preimage ((labelObjIso P C).hom ≫ oneClass P M ≫ (labelObjIso P D).inv)

/-- Its morphism of the space is the class of the bimodule category. -/
theorem map_labelMor (M : FinBimodCat k C D) :
    (toLevel A (1 : ℕ)).map (labelMor P M) =
      (labelObjIso P C).hom ≫ oneClass P M ≫ (labelObjIso P D).inv :=
  haveI := full_toSpace P.complete
  (toLevel A (1 : ℕ)).map_preimage _

/-- The class of 1-morphisms of a bimodule category's morphism is that of its label. -/
theorem truncArrowClass_labelMor (hA : IsSymmetricMonoidalComplete A) (M : FinBimodCat k C D) :
    truncArrowClass hA (labelMor P M) = labelEdge P M := by
  refine (truncArrowClass_eq_edgeClassOf hA (labelMor P M)).trans ?_
  refine (congrArg (edgeClassOf P.complete) (map_labelMor P M)).trans ?_
  exact (@edgeClassOf_comp_left _ P.complete _ _ _ (labelObjIso P C).hom (Iso.isIso_hom _) _).trans
    (@edgeClassOf_comp_right _ P.complete _ _ _ (oneClass P M) (labelObjIso P D).inv
      (Iso.isIso_inv _))

/-- The morphism of a tensor category as a bimodule category over itself is the identity. -/
theorem labelMor_regular (C : FinTensorCat.{0, 0, 1} k) :
    labelMor P (FinBimodCat.regular C) = 𝟙 (labelObj P C) :=
  haveI := faithful_toSpace P.complete
  (toLevel A (1 : ℕ)).map_injective (by
    rw [map_labelMor, oneClass_regular, Category.id_comp]
    exact (labelObjIso P C).hom_inv_id.trans ((toLevel A (1 : ℕ)).map_id _).symm)

/-- Relative Deligne products compose. -/
theorem labelMor_comp {M : FinBimodCat k C D} {N : FinBimodCat k D E} {Q : FinBimodCat k C E}
    (c : FinBimodCat.Composite M N Q) : labelMor P Q = labelMor P M ≫ labelMor P N :=
  haveI := faithful_toSpace P.complete
  (toLevel A (1 : ℕ)).map_injective (by
    rw [Functor.map_comp, map_labelMor, map_labelMor, map_labelMor, oneClass_comp P c]
    simp)

/-- Every morphism between objects of tensor categories is that of a bimodule category. -/
theorem exists_labelMor_eq (φ : labelObj P C ⟶ labelObj P D) :
    ∃ M : FinBimodCat k C D, labelMor P M = φ := by
  have := faithful_toSpace P.complete
  obtain ⟨M, hM⟩ := exists_oneClass_eq P
    ((labelObjIso P C).inv ≫ (toLevel A (1 : ℕ)).map φ ≫ (labelObjIso P D).hom)
  refine ⟨M, (toLevel A (1 : ℕ)).map_injective ?_⟩
  rw [map_labelMor, hM]
  simp

/-- Two bimodule categories have one morphism exactly when they are equivalent. -/
theorem labelMor_eq_iff {M N : FinBimodCat k C D} :
    labelMor P M = labelMor P N ↔ Nonempty (Bicategory.Equivalence M N) := by
  have := faithful_toSpace P.complete
  rw [← oneClass_eq_iff P, ← (toLevel A (1 : ℕ)).map_injective.eq_iff, map_labelMor, map_labelMor,
    cancel_epi, cancel_mono]

section Tensor

/-- An isomorphism from an image of an object of a level to the object of a tensor category
gives one in the truncation. -/
noncomputable def pullIso {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {t : hoCat (A.obj m)}
    (a : (hoCat.map (A.map g)).obj t ≅ hoCat.mk (P.obj C)) :
    (hoCat.map ((truncOne A).map g)).obj (levelObj t) ≅ labelObj P C :=
  haveI := full_toSpace P.complete
  haveI := faithful_toSpace P.complete
  (toLevel A (1 : ℕ)).preimageIso ((levelMapIso g).app (levelObj t) ≪≫
    (hoCat.map (A.map g)).mapIso (levelObjIso t) ≪≫ a ≪≫ (labelObjIso P C).symm)

/-- A square over a morphism of a level gives one in the truncation. -/
theorem pullIso_comm {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {t t' : hoCat (A.obj m)} {u : t ⟶ t'}
    {u' : levelObj t ⟶ levelObj t'}
    (hu : (toLevel A m).map u' = (levelObjIso t).hom ≫ u ≫ (levelObjIso t').inv)
    {a : (hoCat.map (A.map g)).obj t ≅ hoCat.mk (P.obj C)}
    {a' : (hoCat.map (A.map g)).obj t' ≅ hoCat.mk (P.obj D)} {M : FinBimodCat k C D}
    (h : (hoCat.map (A.map g)).map u ≫ a'.hom = a.hom ≫ oneClass P M) :
    (hoCat.map ((truncOne A).map g)).map u' ≫ (pullIso P g a').hom =
      (pullIso P g a).hom ≫ labelMor P M := by
  have := full_toSpace P.complete
  have := faithful_toSpace P.complete
  refine (toLevel A (1 : ℕ)).map_injective ?_
  have n : (toLevel A (1 : ℕ)).map ((hoCat.map ((truncOne A).map g)).map u') ≫
      (levelMapIso g).hom.app (levelObj t') = (levelMapIso g).hom.app (levelObj t) ≫
        (hoCat.map (A.map g)).map ((toLevel A m).map u') :=
    (levelMapIso (A := A) g).hom.naturality u'
  simp only [Functor.map_comp, pullIso, Functor.preimageIso_hom, Functor.map_preimage,
    map_labelMor, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
    Iso.symm_hom, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, n, Category.assoc, hu, ← Functor.map_comp_assoc,
    Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Functor.map_comp, Category.assoc, reassoc_of% h]

variable [MonoidalCategory (hoCat ((truncOne A).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((truncOne A).obj (1 : ℕ)))]

/-- In a symmetric monoidal structure read off the truncation, the object of `Vect` is the unit
and the morphisms of bimodule categories multiply by external products, along one family of
isomorphisms at the Deligne products. -/
theorem exists_tensorLabels (hI : Nonempty (InducedComparisons (truncOne A))) :
    Nonempty (𝟙_ (hoCat ((truncOne A).obj (1 : ℕ))) ≅ labelObj P (FinTensorCat.vect k)) ∧
    ∃ χ : ∀ {C D E : FinTensorCat.{0, 0, 1} k}, FinTensorCat.Product C D E →
        (labelObj P C ⊗ labelObj P D ≅ labelObj P E),
      ∀ {C C' D D' E E' : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C C'}
        {N : FinBimodCat k D D'} {TA : FinTensorCat.Product C D E}
        {TB : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'},
        FinBimodCat.ExternalProduct M N TA TB Q →
          (labelMor P M ⊗ₘ labelMor P N) ≫ (χ TB).hom = (χ TA).hom ≫ labelMor P Q := by
  obtain ⟨hI⟩ := hI
  refine ⟨?_, ?_⟩
  · obtain ⟨-, e, he⟩ := P.obj_vect
    obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj he
    exact ⟨hI.unitIso.app (levelObj (A := A) (m := (0 : ℕ)) (hoCat.mk e)) ≪≫
      pullIso P (SegalGamma.unitHom (1 : ℕ)) i⟩
  · obtain ⟨p, a, b, c, hS, -⟩ := P.symmetry.2
    have hg : (foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) =
        SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
    generalize (foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) = g at hg c hS
    subst hg
    let g₀ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.segalMorphism 2 0
    let g₁ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.segalMorphism 2 1
    let g₂ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1]
    refine ⟨fun {C D E} T => ((pullIso P g₀ (a ⟨C, D, E, T⟩)).symm ⊗ᵢ
        (pullIso P g₁ (b ⟨C, D, E, T⟩)).symm) ≪≫
      hI.tensorIso.app (levelObj (p ⟨C, D, E, T⟩)) ≪≫ pullIso P g₂ (c ⟨C, D, E, T⟩), ?_⟩
    intro C C' D D' E E' M N TA TB Q e
    obtain ⟨u, h₀, h₁, h₂⟩ := @hS ⟨C, D, E, TA⟩ ⟨C', D', E', TB⟩ ⟨M, N, Q, e⟩
    have := full_toSpace (P.monoidal.2 (2 : ℕ))
    obtain ⟨u', hu⟩ := (toLevel A (2 : ℕ)).map_surjective
      ((levelObjIso (p ⟨C, D, E, TA⟩)).hom ≫ u ≫ (levelObjIso (p ⟨C', D', E', TB⟩)).inv)
    have q₀ : labelMor P M ≫ (pullIso P g₀ (a ⟨C', D', E', TB⟩)).inv =
        (pullIso P g₀ (a ⟨C, D, E, TA⟩)).inv ≫ (hoCat.map ((truncOne A).map g₀)).map u' := by
      rw [Iso.comp_inv_eq, Category.assoc, pullIso_comm P g₀ hu h₀, Iso.inv_hom_id_assoc]
    have q₁ : labelMor P N ≫ (pullIso P g₁ (b ⟨C', D', E', TB⟩)).inv =
        (pullIso P g₁ (b ⟨C, D, E, TA⟩)).inv ≫ (hoCat.map ((truncOne A).map g₁)).map u' := by
      rw [Iso.comp_inv_eq, Category.assoc, pullIso_comm P g₁ hu h₁, Iso.inv_hom_id_assoc]
    have q₂ : (hoCat.map ((truncOne A).map g₂)).map u' ≫ (pullIso P g₂ (c ⟨C', D', E', TB⟩)).hom =
        (pullIso P g₂ (c ⟨C, D, E, TA⟩)).hom ≫ labelMor P Q := pullIso_comm P g₂ hu h₂
    have n : ((hoCat.map ((truncOne A).map g₀)).map u' ⊗ₘ
          (hoCat.map ((truncOne A).map g₁)).map u') ≫ hI.tensorIso.hom.app _ =
        hI.tensorIso.hom.app _ ≫ (hoCat.map ((truncOne A).map g₂)).map u' :=
      hI.tensorIso.hom.naturality u'
    simp only [Iso.trans_hom, Iso.app_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, q₀, q₁, ← tensorHom_comp_tensorHom_assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) q₂))))

/-- A presentation gives a monoidal reading of bimodule categories on its truncation to one
direction, with the classes of 1-morphisms of the labels. -/
theorem exists_monoidalReading (hA : IsSymmetricMonoidalComplete A)
    (hI : Nonempty (InducedComparisons (truncOne A))) :
    ∃ R : MonoidalReading k (hoCat ((truncOne A).obj (1 : ℕ))),
      (∀ C, objClass (R.pt C) = SSet.π₀.mk (P.obj C)) ∧
        ∀ {C D} (M : FinBimodCat k C D), truncArrowClass hA (R.one M) = labelEdge P M := by
  obtain ⟨⟨ι⟩, χ, hχ⟩ := exists_tensorLabels P hI
  obtain ⟨T, -⟩ :=
    FinTensorCat.exists_product_isRightUnit (C := FinTensorCat.vect.{0} k)
  obtain ⟨ι', hι'⟩ := exists_unit_prod ι (χ T)
  exact ⟨{ pt := labelObj P
           one := labelMor P
           one_eq_iff := labelMor_eq_iff P
           exists_one := exists_labelMor_eq P
           one_regular := labelMor_regular P
           one_comp := labelMor_comp P
           unit := ι'
           prod := χ
           prod_natural := hχ
           unit_prod := ⟨T, hι'⟩ },
    objClass_labelObj P, truncArrowClass_labelMor P hA⟩

end Tensor

end FusionFieldTheory.Dualizable
