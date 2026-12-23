/-
Transposition to the source with its effect on classes.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.EndFusionValue
import Canon.HigherFusion.GappedBoundary.Proofs.HomSemisimple
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.Partners

/-!
# Transposition to the source on classes

For a 1-morphism `f : a ⟶ b` with right adjoint `g`, the transposition of the 2-morphisms from the
identity of `a` to a composite of `o` and `g` into those from `f` to `o` is, with suitable
corrections by invertible 2-morphisms, the transposition of the homotopy bicategory on classes.

* `HigherFusion.IsTransposition`: acting on classes as transposition.
* `HigherFusion.exists_transpose_classes`: the functor and its classes.
* `HigherFusion.exists_transpose_keeps`: in a theory it keeps products.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable BraidedDualizability.ThreeCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}

/-- Whiskering at witnesses followed by the counit, on classes. -/
theorem map_transpose_class {c : X.Obj} {f f' : (X.homSpace a b).Obj} {g : (X.homSpace b a).Obj}
    {y w : (X.homSpace c a).Obj} {p p' o : (X.homSpace c b).Obj}
    (τ : (arrowSpan hX c a b).Point y f p) (τ' : (arrowSpan hX c a b).Point w f' p')
    (l : hoCat ((X.homSpace a b).homSpace f f')) [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    (ψ : (arrowHom hX c a).obj (hoCat.mk w) ≅
      (arrowHom hX c b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g))
    (e₀ : hoCat ((X.homSpace c b).homSpace p' o))
    (he₀ : (arrowHom hX c b).map (hoCat.homMk e₀.as) = ((arrowFrame hX c a b).iso τ').hom ≫
      (arrowHom hX c a).obj (hoCat.mk w) ◁ inv ((arrowHom hX a b).map (hoCat.homMk l.as)) ≫
        ψ.hom ▷ (arrowHom hX a b).obj (hoCat.mk f) ≫ (α_ _ _ _).hom ≫
          (arrowHom hX c b).obj (hoCat.mk o) ◁ adj.counit ≫ (ρ_ _).hom)
    (Y : hoCat ((X.homSpace c a).homSpace y w)) :
    (arrowHom hX c b).map (hoCat.homMk
        (((arrowSpan hX c a b).swap.whiskerFst τ.swap τ'.swap l ⋙
          compRight (isCompleteNFoldSegal_homSpace hX c b) p e₀).obj Y).as) =
      ((arrowFrame hX c a b).iso τ).hom ≫
        ((arrowHom hX c a).map (hoCat.homMk Y.as) ≫ ψ.hom) ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ adj.counit ≫ (ρ_ _).hom := by
  obtain ⟨I⟩ := (arrowSpan hX c a b).nonempty_comp_swap τ τ'
  have hY := isCompleteNFoldSegal_homSpace hX c b
  have h := (arrowFrame hX c a b).map_comp τ τ' Y l
  have h' := (congrArg ((arrowHom hX c b).map) (homMk_eq_of_iso hY (I.app (l, Y)))).trans h
  change (arrowHom hX c b).map (hoCat.homMk ((compFunctor hY p p' o).obj
    (((arrowSpan hX c a b).swap.comp τ.swap τ'.swap).obj (l, Y), e₀)).as) = _
  refine ((congrArg (arrowHom hX c b).map (homMk_compFunctor_obj hY _ e₀)).trans
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) h' he₀))).trans ?_
  simp [← Bicategory.whiskerLeft_comp_assoc]

/-- A functor that acts on classes as transposition along `adj` of the 2-morphisms out of the
identity. -/
def IsTransposition {f o : (X.homSpace a b).Obj} {g : (X.homSpace b a).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g))) {w : (X.homSpace a a).Obj}
    (i : (arrowHom hX a a).obj (hoCat.mk (X.idHom a)) ≅ 𝟙 _)
    (ψ : (arrowHom hX a a).obj (hoCat.mk w) ≅
      (arrowHom hX a b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g))
    (Q : hoCat ((X.homSpace a a).homSpace (X.idHom a) w) ⥤
      hoCat ((X.homSpace a b).homSpace f o)) : Prop :=
  ∀ Y, (arrowHom hX a b).map (hoCat.homMk (Q.obj Y).as) = (λ_ _).inv ≫ adj.homEquiv₂.symm
    (i.inv ≫ (arrowHom hX a a).map (hoCat.homMk Y.as) ≫ ψ.hom)

/-- **Transposition to the source on classes.** -/
theorem exists_transpose_classes {f : (X.homSpace a b).Obj} {g : (X.homSpace b a).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    (i : (arrowHom hX a a).obj (hoCat.mk (X.idHom a)) ≅ 𝟙 _) (o : (X.homSpace a b).Obj) :
    ∃ (w : (X.homSpace a a).Obj) (f' p' : (X.homSpace a b).Obj)
      (τ' : (arrowSpan hX a a b).Point w f' p') (l : hoCat ((X.homSpace a b).homSpace f f'))
      (e₀ : hoCat ((X.homSpace a b).homSpace p' o))
      (k : hoCat ((X.homSpace a a).homSpace
        (objMap (pathArrow X a) (objMap (startPath X a b) f)) (X.idHom a)))
      (c : hoCat ((X.homSpace a b).homSpace f f))
      (ψ : (arrowHom hX a a).obj (hoCat.mk w) ≅
        (arrowHom hX a b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g)),
      (compLeft (isCompleteNFoldSegal_homSpace hX a a) w k ⋙
        ((arrowSpan hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap l ⋙
          compRight (isCompleteNFoldSegal_homSpace hX a b) f e₀) ⋙
            compLeft (isCompleteNFoldSegal_homSpace hX a b) o c).IsEquivalence ∧
      IsTransposition hX adj i ψ
        (compLeft (isCompleteNFoldSegal_homSpace hX a a) w k ⋙
          ((arrowSpan hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap l ⋙
            compRight (isCompleteNFoldSegal_homSpace hX a b) f e₀) ⋙
              compLeft (isCompleteNFoldSegal_homSpace hX a b) o c) := by
  have hU := isCompleteNFoldSegal_homSpace hX a a
  have hY := isCompleteNFoldSegal_homSpace hX a b
  obtain ⟨w₀, ⟨ψ₀⟩⟩ := exists_arrowHom_iso hX
    ((arrowHom hX a b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g))
  obtain ⟨w, f', p', τ', ⟨iw⟩, ⟨jf⟩⟩ := (arrowSpan hX a a b).exists_point w₀ f
  obtain ⟨l, hl⟩ := exists_isIso_homMk hY.1 jf.symm
  let ψ : (arrowHom hX a a).obj (hoCat.mk w) ≅
      (arrowHom hX a b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g) :=
    (arrowHom hX a a).mapIso iw ≪≫ ψ₀.symm
  obtain ⟨e₀, he₀⟩ := exists_map_homMk_eq (arrowHom hX a b) hY.1
    (((arrowFrame hX a a b).iso τ').hom ≫
      (arrowHom hX a a).obj (hoCat.mk w) ◁
          @CategoryTheory.inv _ _ _ _ ((arrowHom hX a b).map (hoCat.homMk (hoCat.mk l).as))
            (@Functor.map_isIso _ _ _ _ _ _ (arrowHom hX a b) _ hl) ≫
        ψ.hom ▷ (arrowHom hX a b).obj (hoCat.mk f) ≫ (α_ _ _ _).hom ≫
          (arrowHom hX a b).obj (hoCat.mk o) ◁ adj.counit ≫ (ρ_ _).hom)
  obtain ⟨j⟩ := nonempty_idHom_iso_pathArrow hX a (objMap (startPath X a b) f)
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice j.inv
  let iy : (arrowHom hX a a).obj (hoCat.mk (objMap (pathArrow X a) (objMap (startPath X a b) f))) ≅
      𝟙 _ := (arrowHom hX a a).mapIso j.symm ≪≫ i
  let c₀ := (arrowHom hX a b).preimageIso
    ((arrowFrame hX a a b).iso (leftUnitPoint hX a b f) ≪≫ Bicategory.whiskerRightIso iy _ ≪≫ λ_ _)
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice c₀.inv
  have hk' : IsIso (hoCat.homMk k) := hk ▸ inferInstance
  have hc' : IsIso (hoCat.homMk c) := hc ▸ inferInstance
  refine ⟨w, f', p', τ', hoCat.mk l, e₀, hoCat.mk k, hoCat.mk c, ψ, ?_, fun Y => ?_⟩
  · have := isEquivalence_compLeft hU (c := w) k
    have := @isEquivalence_whiskerSnd_arrows _ _ hX _ _ _ _ _ _ _ _ _ _ _
      (leftUnitPoint hX a b f) τ' (hoCat.mk l) hl adj ψ e₀ he₀
    have := isEquivalence_compLeft hY (c := o) c
    infer_instance
  · let Y' := (compLeft hU w (hoCat.mk k)).obj Y
    let Z := ((arrowSpan hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap
      (hoCat.mk l) ⋙ compRight hY f e₀).obj Y'
    have e₁ : hoCat.homMk Y'.as = j.inv ≫ hoCat.homMk Y.as :=
      (homMk_compFunctor_obj hU (hoCat.mk k) Y).trans (congrArg (· ≫ _) hk)
    have : IsIso (hoCat.homMk (hoCat.mk l).as) := hl
    have e₂ := map_transpose_class hX (leftUnitPoint hX a b f) τ' (hoCat.mk l) adj ψ e₀ he₀ Y'
    change (arrowHom hX a b).map (hoCat.homMk ((compFunctor hY f f o).obj (hoCat.mk c, Z)).as) = _
    rw [e₁] at e₂
    refine ((congrArg (arrowHom hX a b).map (homMk_compFunctor_obj hY _ Z)).trans
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        (congrArg (arrowHom hX a b).map hc) e₂))).trans ?_
    simp [c₀, iy, Bicategory.Adjunction.homEquiv₂_symm_apply]

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Composition with fixed cells first, around a functor that keeps products, keeps them. -/
theorem isUnitMultiple_compLeft_comp (hC : IsSymmetricMonoidalComplete D)
    {x y x' y' : (D.obj (1 : ℕ)).Obj} {k₁ k₂ k₃ : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {l₁ l₂ l₃ : ((D.obj (1 : ℕ)).homSpace x' y').Obj}
    (hY : IsCompleteNFoldSegal ((D.obj (1 : ℕ)).homSpace x y))
    (hY' : IsCompleteNFoldSegal ((D.obj (1 : ℕ)).homSpace x' y'))
    (k : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k₁ k₂))
    (c : hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace l₁ l₂))
    (T : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k₁ k₃) ⥤
      hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace l₂ l₃))
    (hT : ∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := D) φ η θ →
      IsUnitMultiple (C := D) φ (T.map η) (T.map θ))
    {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {g h : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k₂ k₃)} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ
      ((compLeft (n := 0) hY k₃ k ⋙ T ⋙ compLeft (n := 0) hY' l₃ c).map η)
      ((compLeft (n := 0) hY k₃ k ⋙ T ⋙ compLeft (n := 0) hY' l₃ c).map θ) := by
  simp only [Functor.comp_map]
  exact (hT (H.compLeft hC hY k)).compLeft hC hY' c

-- The implicit arguments of `arrowSpan` at `n := 0` are slow to unify with the literal `3`.
set_option maxHeartbeats 800000 in
/-- In a theory the transposition to the source keeps products. -/
theorem exists_transpose_keeps (hC : IsSymmetricMonoidalComplete D) {a b : (D.obj (1 : ℕ)).Obj}
    {f : ((D.obj (1 : ℕ)).homSpace a b).Obj} {g : ((D.obj (1 : ℕ)).homSpace b a).Obj}
    (adj : Bicategory.Adjunction ((arrowHom (n := 0) (hC.2 (1 : ℕ)) a b).obj (hoCat.mk f))
      ((arrowHom (n := 0) (hC.2 (1 : ℕ)) b a).obj (hoCat.mk g)))
    (i : (arrowHom (n := 0) (hC.2 (1 : ℕ)) a a).obj (hoCat.mk ((D.obj (1 : ℕ)).idHom a)) ≅ 𝟙 _)
    (o : ((D.obj (1 : ℕ)).homSpace a b).Obj) :
    ∃ (w : ((D.obj (1 : ℕ)).homSpace a a).Obj)
      (ψ : (arrowHom (n := 0) (hC.2 (1 : ℕ)) a a).obj (hoCat.mk w) ≅
        (arrowHom (n := 0) (hC.2 (1 : ℕ)) a b).obj (hoCat.mk o) ≫
          (arrowHom (n := 0) (hC.2 (1 : ℕ)) b a).obj (hoCat.mk g))
      (Q : hoCat (((D.obj (1 : ℕ)).homSpace a a).homSpace ((D.obj (1 : ℕ)).idHom a) w) ⥤
        hoCat (((D.obj (1 : ℕ)).homSpace a b).homSpace f o)),
      Q.IsEquivalence ∧
      (∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := D) φ η θ →
        IsUnitMultiple (C := D) φ (Q.map η) (Q.map θ)) ∧
      IsTransposition (n := 0) (hC.2 (1 : ℕ)) adj i ψ Q := by
  obtain ⟨w, f', p', τ', l, e₀, k, c, ψ, hQ, hQf⟩ :=
    exists_transpose_classes (n := 0) (hC.2 (1 : ℕ)) adj i o
  have hY := isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) a b
  have hU := isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) a a
  let T := (arrowSpan (n := 0) (hC.2 (1 : ℕ)) a a b).swap.whiskerFst
    (leftUnitPoint (hC.2 (1 : ℕ)) a b f).swap τ'.swap l ⋙ compRight hY f e₀
  refine ⟨w, ψ, compLeft hU w k ⋙ T ⋙ compLeft hY o c, hQ, ?_, ?_⟩
  · intro a' φ g h η θ H
    exact isUnitMultiple_compLeft_comp hC hU hY k c T
      (@fun a' φ g h η θ H => isUnitMultiple_transposeMap hC
        (leftUnitPoint (hC.2 (1 : ℕ)) a b f).swap τ'.swap l hY e₀ H) H
  · exact hQf

end HigherFusion

end
