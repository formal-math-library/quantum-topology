/-
Transposition on the right with its effect on classes.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TransposeClasses

/-!
# Transposition on the right on classes

For `f ⊣ g`, the 2-morphisms from `y` to a composite of `o` and `g` are those from a composite of
`y` and `f` to `o`, by a functor acting on classes as the transposition of the homotopy
bicategory.

* `HigherFusion.exists_transposeRight_classes`: the functor.
* `HigherFusion.exists_transposeRight_keeps`: in a theory it keeps products.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherCat.Bridge FusionFieldTheory.Dualizable TensorCat
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {a b c : X.Obj}

/-- A functor acting on classes as transposition along `adj` at composites read by `J` and `ψ`. -/
def IsRightTransposition {f : (X.homSpace a b).Obj} {g : (X.homSpace b a).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    {y w : (X.homSpace c a).Obj} {p o : (X.homSpace c b).Obj}
    (J : (arrowHom hX c a).obj (hoCat.mk y) ≫ (arrowHom hX a b).obj (hoCat.mk f) ≅
      (arrowHom hX c b).obj (hoCat.mk p))
    (ψ : (arrowHom hX c a).obj (hoCat.mk w) ≅
      (arrowHom hX c b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g))
    (Q : hoCat ((X.homSpace c a).homSpace y w) ⥤ hoCat ((X.homSpace c b).homSpace p o)) : Prop :=
  ∀ Y, (arrowHom hX c b).map (hoCat.homMk (Q.obj Y).as) =
    J.inv ≫ adj.homEquiv₂.symm ((arrowHom hX c a).map (hoCat.homMk Y.as) ≫ ψ.hom)

/-- **Transposition on the right on classes**, as a composite of whiskering at witnesses and
compositions with invertible arrows. -/
theorem exists_transposeRight_classes {f : (X.homSpace a b).Obj} {g : (X.homSpace b a).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    {y : (X.homSpace c a).Obj} {p : (X.homSpace c b).Obj}
    (J : (arrowHom hX c a).obj (hoCat.mk y) ≫ (arrowHom hX a b).obj (hoCat.mk f) ≅
      (arrowHom hX c b).obj (hoCat.mk p)) (o : (X.homSpace c b).Obj) :
    ∃ (w : (X.homSpace c a).Obj) (f₁ f' : (X.homSpace a b).Obj) (y₁ : (X.homSpace c a).Obj)
      (p₁ p' : (X.homSpace c b).Obj) (τ : (arrowSpan hX c a b).Point y₁ f₁ p₁)
      (τ' : (arrowSpan hX c a b).Point w f' p') (l : hoCat ((X.homSpace a b).homSpace f₁ f'))
      (e₀ : hoCat ((X.homSpace c b).homSpace p' o))
      (k : hoCat ((X.homSpace c a).homSpace y₁ y)) (k' : hoCat ((X.homSpace c b).homSpace p p₁))
      (ψ : (arrowHom hX c a).obj (hoCat.mk w) ≅
        (arrowHom hX c b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g)),
      (compLeft (isCompleteNFoldSegal_homSpace hX c a) w k ⋙
        ((arrowSpan hX c a b).swap.whiskerFst τ.swap τ'.swap l ⋙
          compRight (isCompleteNFoldSegal_homSpace hX c b) p₁ e₀) ⋙
            compLeft (isCompleteNFoldSegal_homSpace hX c b) o k').IsEquivalence ∧
      IsRightTransposition hX adj J ψ
        (compLeft (isCompleteNFoldSegal_homSpace hX c a) w k ⋙
          ((arrowSpan hX c a b).swap.whiskerFst τ.swap τ'.swap l ⋙
            compRight (isCompleteNFoldSegal_homSpace hX c b) p₁ e₀) ⋙
              compLeft (isCompleteNFoldSegal_homSpace hX c b) o k') := by
  have hA := isCompleteNFoldSegal_homSpace hX c a
  have hY := isCompleteNFoldSegal_homSpace hX c b
  have hB := isCompleteNFoldSegal_homSpace hX a b
  obtain ⟨w₀, ⟨ψ₀⟩⟩ := exists_arrowHom_iso hX
    ((arrowHom hX c b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g))
  obtain ⟨y₁, f₁, p₁, τ, ⟨iy⟩, ⟨i₁⟩⟩ := (arrowSpan hX c a b).exists_point y f
  obtain ⟨w, f', p', τ', ⟨iw⟩, ⟨i'⟩⟩ := (arrowSpan hX c a b).exists_point w₀ f
  obtain ⟨l, hl⟩ := exists_isIso_homMk hB.1 (i₁ ≪≫ i'.symm)
  let adj₁ := Canon.BicatAdjunction.ofIsoLeft adj ((arrowHom hX a b).mapIso i₁).symm
  let ψ : (arrowHom hX c a).obj (hoCat.mk w) ≅
      (arrowHom hX c b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g) :=
    (arrowHom hX c a).mapIso iw ≪≫ ψ₀.symm
  obtain ⟨e₀, he₀⟩ := exists_map_homMk_eq (arrowHom hX c b) hY.1
    (((arrowFrame hX c a b).iso τ').hom ≫
      (arrowHom hX c a).obj (hoCat.mk w) ◁
          @CategoryTheory.inv _ _ _ _ ((arrowHom hX a b).map (hoCat.homMk (hoCat.mk l).as))
            (@Functor.map_isIso _ _ _ _ _ _ (arrowHom hX a b) _ hl) ≫
        ψ.hom ▷ (arrowHom hX a b).obj (hoCat.mk f₁) ≫ (α_ _ _ _).hom ≫
          (arrowHom hX c b).obj (hoCat.mk o) ◁ adj₁.counit ≫ (ρ_ _).hom)
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice iy.hom
  let c₀ := (arrowHom hX c b).preimageIso (J.symm ≪≫
    Bicategory.whiskerRightIso ((arrowHom hX c a).mapIso iy).symm _ ≪≫
      Bicategory.whiskerLeftIso _ ((arrowHom hX a b).mapIso i₁).symm ≪≫
        ((arrowFrame hX c a b).iso τ).symm)
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice c₀.hom
  have hk₀ : IsIso (hoCat.homMk k) := hk ▸ inferInstance
  have hk₀' : IsIso (hoCat.homMk k') := hk' ▸ inferInstance
  refine ⟨w, f₁, f', y₁, p₁, p', τ, τ', hoCat.mk l, e₀, hoCat.mk k, hoCat.mk k', ψ, ?_,
    fun Y => ?_⟩
  · have := isEquivalence_compLeft hA (c := w) k
    have := @isEquivalence_whiskerSnd_arrows _ _ hX _ _ _ _ _ _ _ _ _ _ _
      τ τ' (hoCat.mk l) hl adj₁ ψ e₀ he₀
    have := isEquivalence_compLeft hY (c := o) k'
    infer_instance
  · let Y' := (compLeft hA w (hoCat.mk k)).obj Y
    let Z := ((arrowSpan hX c a b).swap.whiskerFst τ.swap τ'.swap
      (hoCat.mk l) ⋙ compRight hY p₁ e₀).obj Y'
    have e₁ : hoCat.homMk Y'.as = iy.hom ≫ hoCat.homMk Y.as :=
      (homMk_compFunctor_obj hA (hoCat.mk k) Y).trans (congrArg (· ≫ _) hk)
    have : IsIso (hoCat.homMk (hoCat.mk l).as) := hl
    have e₂ := map_transpose_class hX τ τ' (hoCat.mk l) adj₁ ψ e₀ he₀ Y'
    change (arrowHom hX c b).map
      (hoCat.homMk ((compFunctor hY p p₁ o).obj (hoCat.mk k', Z)).as) = _
    rw [e₁] at e₂
    refine ((congrArg (arrowHom hX c b).map (homMk_compFunctor_obj hY _ Z)).trans
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        (congrArg (arrowHom hX c b).map hk') e₂))).trans ?_
    simp [c₀, adj₁, Bicategory.Adjunction.homEquiv₂_symm_apply, Bicategory.whisker_exchange_assoc,
      Canon.BicatAdjunction.ofIsoLeft]

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

-- The implicit arguments of `arrowSpan` at `n := 0` are slow to unify with the literal `3`.
set_option maxHeartbeats 800000 in
/-- In a theory the transposition on the right keeps products. -/
theorem exists_transposeRight_keeps (hC : IsSymmetricMonoidalComplete D)
    {a b c : (D.obj (1 : ℕ)).Obj}
    {f : ((D.obj (1 : ℕ)).homSpace a b).Obj} {g : ((D.obj (1 : ℕ)).homSpace b a).Obj}
    (adj : Bicategory.Adjunction ((arrowHom (n := 0) (hC.2 (1 : ℕ)) a b).obj (hoCat.mk f))
      ((arrowHom (n := 0) (hC.2 (1 : ℕ)) b a).obj (hoCat.mk g)))
    {y : ((D.obj (1 : ℕ)).homSpace c a).Obj} {p : ((D.obj (1 : ℕ)).homSpace c b).Obj}
    (J : (arrowHom (n := 0) (hC.2 (1 : ℕ)) c a).obj (hoCat.mk y) ≫
      (arrowHom (n := 0) (hC.2 (1 : ℕ)) a b).obj (hoCat.mk f) ≅
      (arrowHom (n := 0) (hC.2 (1 : ℕ)) c b).obj (hoCat.mk p))
    (o : ((D.obj (1 : ℕ)).homSpace c b).Obj) :
    ∃ (w : ((D.obj (1 : ℕ)).homSpace c a).Obj)
      (ψ : (arrowHom (n := 0) (hC.2 (1 : ℕ)) c a).obj (hoCat.mk w) ≅
        (arrowHom (n := 0) (hC.2 (1 : ℕ)) c b).obj (hoCat.mk o) ≫
          (arrowHom (n := 0) (hC.2 (1 : ℕ)) b a).obj (hoCat.mk g))
      (Q : hoCat (((D.obj (1 : ℕ)).homSpace c a).homSpace y w) ⥤
        hoCat (((D.obj (1 : ℕ)).homSpace c b).homSpace p o)),
      Q.IsEquivalence ∧
      (∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := D) φ η θ →
        IsUnitMultiple (C := D) φ (Q.map η) (Q.map θ)) ∧
      IsRightTransposition (n := 0) (hC.2 (1 : ℕ)) adj J ψ Q := by
  obtain ⟨w, f₁, f', y₁, p₁, p', τ, τ', l, e₀, k, k', ψ, hQ, hQf⟩ :=
    exists_transposeRight_classes (n := 0) (hC.2 (1 : ℕ)) adj J o
  have hY := isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) c b
  have hA := isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) c a
  let T := (arrowSpan (n := 0) (hC.2 (1 : ℕ)) c a b).swap.whiskerFst τ.swap τ'.swap l ⋙
    compRight hY p₁ e₀
  refine ⟨w, ψ, compLeft hA w k ⋙ T ⋙ compLeft hY o k', hQ, ?_, ?_⟩
  · intro a' φ g h η θ H
    exact isUnitMultiple_compLeft_comp hC hA hY k k' T
      (@fun a' φ g h η θ H => isUnitMultiple_transposeMap hC τ.swap τ'.swap l hY e₀ H) H
  · exact hQf

end HigherFusion

end
