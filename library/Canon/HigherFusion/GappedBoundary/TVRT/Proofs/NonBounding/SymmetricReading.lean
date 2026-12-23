/-
The reading of a presentation exchanges factors by the braiding.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorLabels

/-!
# The symmetric monoidal reading of a presentation

The reading of bimodule categories of a presentation, on the truncation to one direction, takes
the exchange of the factors of a Deligne product to the braiding.

* `FurtherProofs.TVRT.exists_symmetricReading`: the reading.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory.Dualizable

namespace FurtherProofs.TVRT

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C : FinTensorCat.{0, 0, 1} k}

/-- A morphism out of an exchanged object of a level gives a square in the truncation. -/
theorem pullIso_exchange {m l : SegalGamma} (s : m ⟶ l) (g : l ⟶ (1 : ℕ)) {g' : m ⟶ (1 : ℕ)}
    (h : s ≫ g = g') {t : hoCat (A.obj m)} {t' : hoCat (A.obj l)}
    {e : (hoCat.map (A.map s)).obj t ⟶ t'}
    {e' : (hoCat.map ((truncOne A).map s)).obj (levelObj t) ⟶ levelObj t'}
    (he : (toLevel A l).map e' = (levelMapIso s).hom.app (levelObj t) ≫
      (hoCat.map (A.map s)).map (levelObjIso t).hom ≫ e ≫ (levelObjIso t').inv)
    {a : (hoCat.map (A.map g)).obj t' ≅ hoCat.mk (P.obj C)}
    {b : (hoCat.map (A.map g')).obj t ≅ hoCat.mk (P.obj C)}
    (h₀ : (hoCat.map (A.map g)).obj ((hoCat.map (A.map s)).obj t) = (hoCat.map (A.map g')).obj t)
    (hab : (hoCat.map (A.map g)).map e ≫ a.hom = eqToHom h₀ ≫ b.hom) :
    (hoCat.map ((truncOne A).map g)).map e' ≫ (pullIso P g a).hom =
      (hoGammaCompIso (truncOne A) s g h (levelObj t)).inv ≫ (pullIso P g' b).hom := by
  have := full_toSpace P.complete
  have := faithful_toSpace P.complete
  refine (toLevel A (1 : ℕ)).map_injective ?_
  have n : (toLevel A (1 : ℕ)).map ((hoCat.map ((truncOne A).map g)).map e') ≫
      (levelMapIso g).hom.app (levelObj t') = (levelMapIso g).hom.app _ ≫
        (hoCat.map (A.map g)).map ((toLevel A l).map e') :=
    (levelMapIso (A := A) g).hom.naturality e'
  have hc : (hoCat.map (A.map g)).map (levelObjIso t').inv ≫
      (hoCat.map (A.map g)).map (levelObjIso t').hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  simp only [Functor.map_comp, pullIso, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, n, Category.assoc, he]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hc, reassoc_of% hab]
  have hl : (levelObjIso t).hom = eqToHom (show (toLevel A m).obj (levelObj t) = t from
    toSpace_truncObject (A.obj m) t.as) := rfl
  simp only [levelMapIso, hl, hoGammaCompIso, eqToIso.hom, eqToIso.inv, eqToHom_app,
    eqToHom_map, eqToHom_trans_assoc]

variable [MonoidalCategory (hoCat ((truncOne A).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((truncOne A).obj (1 : ℕ)))]

/-- The morphisms of bimodule categories multiply by external products, along one family of
isomorphisms at the Deligne products that exchanges factors by the braiding. -/
theorem exists_symmetricLabels (hI : Nonempty (InducedComparisons (truncOne A))) :
    ∃ χ : ∀ {C D E : FinTensorCat.{0, 0, 1} k}, FinTensorCat.Product C D E →
        (labelObj P C ⊗ labelObj P D ≅ labelObj P E),
      (∀ {C C' D D' E E' : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C C'}
        {N : FinBimodCat k D D'} {TA : FinTensorCat.Product C D E}
        {TB : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'},
        FinBimodCat.ExternalProduct M N TA TB Q →
          (labelMor P M ⊗ₘ labelMor P N) ≫ (χ TB).hom = (χ TA).hom ≫ labelMor P Q) ∧
      ∀ {C D E : FinTensorCat.{0, 0, 1} k} {T : FinTensorCat.Product C D E}
        {T' : FinTensorCat.Product D C E}, T.IsFlip T' →
          (β_ (labelObj P C) (labelObj P D)).hom ≫ (χ T').hom = (χ T).hom := by
  obtain ⟨hI⟩ := hI
  obtain ⟨p, a, b, c, hS, hB⟩ := P.symmetry.2
  have hB' : ∀ {C D E : FinTensorCat.{0, 0, 1} k} (T : FinTensorCat.Product C D E)
      (T' : FinTensorCat.Product D C E), T.IsFlip T' →
        ∃ e : (hoCat.map (A.map swapMorphism)).obj (p ⟨C, D, E, T⟩) ⟶ p ⟨D, C, E, T'⟩,
          (∃ h, (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map e ≫
            (a ⟨D, C, E, T'⟩).hom = eqToHom h ≫ (b ⟨C, D, E, T⟩).hom) ∧
          (∃ h, (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map e ≫
            (b ⟨D, C, E, T'⟩).hom = eqToHom h ≫ (a ⟨C, D, E, T⟩).hom) ∧
          ∃ h, (hoCat.map (A.map foldMorphism)).map e ≫
            (c ⟨D, C, E, T'⟩).hom = eqToHom h ≫ (c ⟨C, D, E, T⟩).hom := by
    intro C D E T T' hT
    obtain ⟨e, h₀, h₁, h₂⟩ := hB ⟨C, D, E, T, T', ⟨hT⟩⟩
    dsimp only at e h₀ h₁ h₂
    rw [hoCat.homMk_idHom, Category.comp_id] at h₀ h₁ h₂
    exact ⟨e, ⟨_, h₀⟩, ⟨_, h₁⟩, _, h₂⟩
  clear hB
  have hg : (foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) =
      SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  have hs : (swapMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ)) =
      SegalGamma.ofFun ![2, 1] := SegalGamma.hom_ext (by decide)
  generalize (foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) = g at hg c hS hB'
  generalize (swapMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ)) = s at hs hB'
  subst hg hs
  let g₀ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.segalMorphism 2 0
  let g₁ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.segalMorphism 2 1
  let g₂ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1]
  let s : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![2, 1]
  refine ⟨fun {C D E} T => ((pullIso P g₀ (a ⟨C, D, E, T⟩)).symm ⊗ᵢ
      (pullIso P g₁ (b ⟨C, D, E, T⟩)).symm) ≪≫
    hI.tensorIso.app (levelObj (p ⟨C, D, E, T⟩)) ≪≫ pullIso P g₂ (c ⟨C, D, E, T⟩), ?_, ?_⟩
  · intro C C' D D' E E' M N TA TB Q e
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
    have q₂ : (hoCat.map ((truncOne A).map g₂)).map u' ≫
        (pullIso P g₂ (c ⟨C', D', E', TB⟩)).hom =
          (pullIso P g₂ (c ⟨C, D, E, TA⟩)).hom ≫ labelMor P Q := pullIso_comm P g₂ hu h₂
    have n : ((hoCat.map ((truncOne A).map g₀)).map u' ⊗ₘ
          (hoCat.map ((truncOne A).map g₁)).map u') ≫ hI.tensorIso.hom.app _ =
        hI.tensorIso.hom.app _ ≫ (hoCat.map ((truncOne A).map g₂)).map u' :=
      hI.tensorIso.hom.naturality u'
    simp only [Iso.trans_hom, Iso.app_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, q₀, q₁, ← tensorHom_comp_tensorHom_assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) q₂))))
  · intro C D E T T' hT
    obtain ⟨e, ⟨e₀, h₀⟩, ⟨e₁, h₁⟩, e₂, h₂⟩ := hB' T T' hT
    have := full_toSpace (P.monoidal.2 (2 : ℕ))
    obtain ⟨e', he⟩ := (toLevel A (2 : ℕ)).map_surjective
      ((levelMapIso s).hom.app (levelObj (p ⟨C, D, E, T⟩)) ≫
        (hoCat.map (A.map s)).map (levelObjIso (p ⟨C, D, E, T⟩)).hom ≫ e ≫
          (levelObjIso (p ⟨D, C, E, T'⟩)).inv)
    have q₀ := pullIso_exchange P s g₀ (g' := g₁) (SegalGamma.hom_ext (by decide)) he e₀ h₀
    have q₁ := pullIso_exchange P s g₁ (g' := g₀) (SegalGamma.hom_ext (by decide)) he e₁ h₁
    have q₂ := pullIso_exchange P s g₂ (g' := g₂) (SegalGamma.hom_ext (by decide)) he e₂ h₂
    have n : ((hoCat.map ((truncOne A).map g₀)).map e' ⊗ₘ
          (hoCat.map ((truncOne A).map g₁)).map e') ≫ hI.tensorIso.hom.app _ =
        hI.tensorIso.hom.app _ ≫ (hoCat.map ((truncOne A).map g₂)).map e' :=
      hI.tensorIso.hom.naturality e'
    have hβ := hI.braiding_eq (levelObj (p ⟨C, D, E, T⟩))
    have r₀ : (pullIso P g₀ (a ⟨D, C, E, T'⟩)).inv = (pullIso P g₁ (b ⟨C, D, E, T⟩)).inv ≫
        (hoGammaCompIso (truncOne A) s g₀ (SegalGamma.hom_ext (by decide)) _).hom ≫
          (hoCat.map ((truncOne A).map g₀)).map e' := by
      rw [Iso.eq_inv_comp, ← Iso.inv_comp_eq, ← Category.assoc, Iso.comp_inv_eq]
      exact q₀.symm
    have r₁ : (pullIso P g₁ (b ⟨D, C, E, T'⟩)).inv = (pullIso P g₀ (a ⟨C, D, E, T⟩)).inv ≫
        (hoGammaCompIso (truncOne A) s g₁ (SegalGamma.hom_ext (by decide)) _).hom ≫
          (hoCat.map ((truncOne A).map g₁)).map e' := by
      rw [Iso.eq_inv_comp, ← Iso.inv_comp_eq, ← Category.assoc, Iso.comp_inv_eq]
      exact q₁.symm
    simp only [Iso.trans_hom, Iso.app_hom, tensorIso_hom, Iso.symm_hom]
    rw [r₀, r₁, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [← BraidedCategory.braiding_naturality_assoc]
    refine congrArg (_ ≫ ·) ?_
    simp only [tensorIsoAt, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom] at hβ
    refine (congrArg (fun t => _ ≫ _ ≫ t) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) n).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) q₂))))).trans ?_
    rw [← hβ]
    simp only [Category.assoc]
    rfl

/-- **The symmetric monoidal reading of a presentation** on its truncation to one direction, with
the classes of 1-morphisms of the labels; it exchanges factors by the braiding. -/
theorem exists_symmetricReading (hA : IsSymmetricMonoidalComplete A)
    (hI : Nonempty (InducedComparisons (truncOne A))) :
    ∃ R : MonoidalReading k (hoCat ((truncOne A).obj (1 : ℕ))),
      (∀ C, objClass (R.pt C) = SSet.π₀.mk (P.obj C)) ∧
      (∀ {C D} (M : FinBimodCat k C D), truncArrowClass hA (R.one M) = labelEdge P M) ∧
      ∀ {C D E : FinTensorCat.{0, 0, 1} k} {T : FinTensorCat.Product C D E}
        {T' : FinTensorCat.Product D C E}, T.IsFlip T' →
          (β_ (R.pt C) (R.pt D)).hom ≫ (R.prod T').hom = (R.prod T).hom := by
  obtain ⟨⟨ι⟩, -⟩ := exists_tensorLabels P hI
  obtain ⟨χ, hχ, hβ⟩ := exists_symmetricLabels P hI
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
    objClass_labelObj P, truncArrowClass_labelMor P hA, hβ⟩

end FurtherProofs.TVRT
