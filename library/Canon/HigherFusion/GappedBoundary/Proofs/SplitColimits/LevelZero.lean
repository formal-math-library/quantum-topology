/-
The leg at level zero of the split diagram, read in the homotopy bicategory.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionArrows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StrictReading

/-!
# The leg at level zero

For a map out of the walking adjunction `l ⊣ g` into a complete 3-fold Segal space the counit
followed by `g` is natural for the endomorphisms of `g`: a 2-morphism of `g l g` which is `g`
followed by the endomorphism that `E : g ⟶ g` gives of the letter `l g` goes over to a conjugate
of `E`.

## Main results

* `HigherFusion.SplitColimits.comp_eq_of_triple`: a 2-morphism through a composable triple.
* `HigherFusion.SplitColimits.exists_conj_of_witnesses`: the naturality of the leg.
* `HigherFusion.SplitColimits.exists_rightTriple`, `exists_rightCounit_arrow`: the cells of the
  walking adjunction that it is applied to.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion.SplitColimits

section Bicategory

variable {B : Type*} [Bicategory B] {x y z w : B}

/-- Through two bracketings of three 1-morphisms, an endomorphism of the last is an endomorphism
of the composite of the last two. -/
theorem comp_eq_of_bracketings {A : x ⟶ y} {b : y ⟶ z} {c : z ⟶ w} {D : x ⟶ z} {S : y ⟶ w}
    {N : x ⟶ w} (θ₁ : N ≅ D ≫ c) (θ₃ : D ≅ A ≫ b) (θ₂ : N ≅ A ≫ S) (θ₀ : S ≅ b ≫ c)
    (h : θ₁.hom ≫ θ₃.hom ▷ c ≫ (α_ A b c).hom = θ₂.hom ≫ A ◁ θ₀.hom) (e : c ⟶ c) :
    θ₁.hom ≫ D ◁ e ≫ θ₁.inv = θ₂.hom ≫ A ◁ (θ₀.hom ≫ b ◁ e ≫ θ₀.inv) ≫ θ₂.inv := by
  have hi : θ₁ = θ₂ ≪≫ Bicategory.whiskerLeftIso A θ₀ ≪≫ (α_ A b c).symm ≪≫
      Bicategory.whiskerRightIso θ₃.symm c := by
    refine Iso.ext ?_
    simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
      Bicategory.whiskerRightIso_hom]
    rw [← reassoc_of% h]
    simp
  subst hi
  simp [← Bicategory.whisker_exchange_assoc, Bicategory.comp_whiskerLeft]

/-- The counit followed by the right adjoint carries an endomorphism of the composite of the right
adjoint with the letter to a conjugate. -/
theorem comp_leg_eq {g : z ⟶ x} {l : x ⟶ z} {T : x ⟶ x} {c J : z ⟶ z} {W : z ⟶ x}
    (φ₁ : W ≅ c ≫ g) (φc : c ≅ g ≫ l) (φ₂ : W ≅ g ≫ T) (φ₀ : T ≅ l ≫ g)
    (h : φ₁.hom ≫ φc.hom ▷ g ≫ (α_ g l g).hom = φ₂.hom ≫ g ◁ φ₀.hom) (φJ : g ≅ J ≫ g)
    (j : J ≅ 𝟙 z) (ε : c ⟶ J) (a : W ⟶ g) (ha : a ≫ φJ.hom = φ₁.hom ≫ ε ▷ g) (E : g ⟶ g) :
    (φ₂.hom ≫ g ◁ (φ₀.hom ≫ l ◁ E ≫ φ₀.inv) ≫ φ₂.inv) ≫ a =
      a ≫ (φJ ≪≫ Bicategory.whiskerRightIso j g ≪≫ λ_ g).hom ≫ E ≫
        (φJ ≪≫ Bicategory.whiskerRightIso j g ≪≫ λ_ g).inv := by
  rw [← comp_eq_of_bracketings φ₁ φc φ₂ φ₀ h E]
  have ha' : a = φ₁.hom ≫ ε ▷ g ≫ φJ.inv := by
    rw [← reassoc_of% ha, Iso.hom_inv_id, Category.comp_id]
  subst ha'
  have hE : j.hom ▷ g ≫ (λ_ g).hom ≫ E ≫ (λ_ g).inv ≫ j.inv ▷ g = J ◁ E := by
    rw [← Bicategory.id_whiskerLeft_assoc, ← Bicategory.whisker_exchange_assoc]
    simp
  simp only [Iso.trans_hom, Iso.trans_inv, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hE, ← Bicategory.whisker_exchange_assoc]

end Bicategory

section Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {x y z w : X.Obj}

/-- **An endomorphism through a composable triple.** A composite with an endomorphism of the last
arrow is the composite with the endomorphism that it gives of the composite of the last two. -/
theorem comp_eq_of_triple (σ : (X.tripleSpace x y z w).Obj) {t₃ : (X.compSpace x y z).Obj}
    {t₂ : (X.compSpace x y w).Obj} {t₁ : (X.compSpace x z w).Obj} {t₀ : (X.compSpace y z w).Obj}
    (k₃ : objMap (X.tripleFace₃ x y z w) σ = t₃) (k₂ : objMap (X.tripleFace₂ x y z w) σ = t₂)
    (k₁ : objMap (X.tripleFace₁ x y z w) σ = t₁) (k₀ : objMap (X.tripleFace₀ x y z w) σ = t₀)
    {A : (X.homSpace x y).Obj} {B : (X.homSpace y z).Obj} {C : (X.homSpace z w).Obj}
    {D : (X.homSpace x z).Obj} {S : (X.homSpace y w).Obj} {N : (X.homSpace x w).Obj}
    (h₃a : objMap (X.compFirst x y z) t₃ = A) (h₃b : objMap (X.compSecond x y z) t₃ = B)
    (h₃d : objMap (X.compComposite x y z) t₃ = D)
    (h₂a : objMap (X.compFirst x y w) t₂ = A) (h₂s : objMap (X.compSecond x y w) t₂ = S)
    (h₂n : objMap (X.compComposite x y w) t₂ = N)
    (h₁d : objMap (X.compFirst x z w) t₁ = D) (h₁c : objMap (X.compSecond x z w) t₁ = C)
    (h₁n : objMap (X.compComposite x z w) t₁ = N)
    (h₀b : objMap (X.compFirst y z w) t₀ = B) (h₀c : objMap (X.compSecond y z w) t₀ = C)
    (h₀s : objMap (X.compComposite y z w) t₀ = S)
    (e : (readHom hX (𝟙 X) z w).obj (hoCat.mk C) ⟶ (readHom hX (𝟙 X) z w).obj (hoCat.mk C)) :
    (readIso hX (𝟙 X) t₁ h₁d h₁c h₁n).hom ≫ _ ◁ e ≫ (readIso hX (𝟙 X) t₁ h₁d h₁c h₁n).inv =
      (readIso hX (𝟙 X) t₂ h₂a h₂s h₂n).hom ≫ (readHom hX (𝟙 X) x y).obj (hoCat.mk A) ◁
        ((readIso hX (𝟙 X) t₀ h₀b h₀c h₀s).hom ≫ _ ◁ e ≫
          (readIso hX (𝟙 X) t₀ h₀b h₀c h₀s).inv) ≫
            (readIso hX (𝟙 X) t₂ h₂a h₂s h₂n).inv :=
  comp_eq_of_bracketings _ (readIso hX (𝟙 X) t₃ h₃a h₃b h₃d) _ _
    (readIso_assoc hX (𝟙 X) σ k₃ k₂ k₁ k₀ h₃a h₃b h₃d h₂a h₂s h₂n h₁d h₁c h₁n h₀b h₀c h₀s) e

variable {S : NUpleSimplicialSpace.{v} (n + 3)} (ρ : S ⟶ X)

/-- An endomorphism `E` of `g : o ⟶ i` gives one of `g T`, `T` a composite of `l` and `g`; the
leg of an arrow from a composite of `g` and `l` to the identity carries it to a conjugate of
`E`. -/
theorem exists_conj_of_witnesses {o i : S.Obj} {g W : (S.homSpace o i).Obj}
    {l : (S.homSpace i o).Obj} {T : (S.homSpace i i).Obj} {c : (S.homSpace o o).Obj}
    (σ : (S.tripleSpace o i o i).Obj) {tc : (S.compSpace o i o).Obj}
    {t₂ : (S.compSpace o i i).Obj} {t₁ tJ : (S.compSpace o o i).Obj}
    {t₀ : (S.compSpace i o i).Obj}
    (k₃ : objMap (S.tripleFace₃ o i o i) σ = tc) (k₂ : objMap (S.tripleFace₂ o i o i) σ = t₂)
    (k₁ : objMap (S.tripleFace₁ o i o i) σ = t₁) (k₀ : objMap (S.tripleFace₀ o i o i) σ = t₀)
    (hca : objMap (S.compFirst o i o) tc = g) (hcb : objMap (S.compSecond o i o) tc = l)
    (hcd : objMap (S.compComposite o i o) tc = c)
    (h₂a : objMap (S.compFirst o i i) t₂ = g) (h₂b : objMap (S.compSecond o i i) t₂ = T)
    (h₂d : objMap (S.compComposite o i i) t₂ = W)
    (h₁a : objMap (S.compFirst o o i) t₁ = c) (h₁b : objMap (S.compSecond o o i) t₁ = g)
    (h₁d : objMap (S.compComposite o o i) t₁ = W)
    (h₀a : objMap (S.compFirst i o i) t₀ = l) (h₀b : objMap (S.compSecond i o i) t₀ = g)
    (h₀d : objMap (S.compComposite i o i) t₀ = T)
    (hJa : objMap (S.compFirst o o i) tJ = S.idHom o) (hJb : objMap (S.compSecond o o i) tJ = g)
    (hJd : objMap (S.compComposite o o i) tJ = g)
    {ε : ((S.homSpace o o).homSpace c (S.idHom o)).Obj}
    {a : ((S.homSpace o i).homSpace W g).Obj} (u : ((S.compSpace o o i).homSpace t₁ tJ).Obj)
    (hu₁ : objMap (homSpaceMapOfEq (S.compFirst o o i) h₁a hJa) u = ε)
    (hu₂ : objMap (homSpaceMapOfEq (S.compSecond o o i) h₁b hJb) u = (S.homSpace o i).idHom g)
    (hu₃ : objMap (homSpaceMapOfEq (S.compComposite o o i) h₁d hJd) u = a) :
    ∃ θ : (readHom hX ρ o i).obj (hoCat.mk g) ≅ (readHom hX ρ o i).obj (hoCat.mk g),
      ∀ E : (readHom hX ρ o i).obj (hoCat.mk g) ⟶ (readHom hX ρ o i).obj (hoCat.mk g),
        ((readIso hX ρ t₂ h₂a h₂b h₂d).hom ≫
            _ ◁ ((readIso hX ρ t₀ h₀a h₀b h₀d).hom ≫ _ ◁ E ≫
              (readIso hX ρ t₀ h₀a h₀b h₀d).inv) ≫
            (readIso hX ρ t₂ h₂a h₂b h₂d).inv) ≫
          (readHom hX ρ o i).map (hoCat.homMk a) =
        (readHom hX ρ o i).map (hoCat.homMk a) ≫ θ.hom ≫ E ≫ θ.inv := by
  have h := readIso_assoc hX ρ σ k₃ k₂ k₁ k₀ hca hcb hcd h₂a h₂b h₂d h₁a h₁b h₁d h₀a h₀b h₀d
  have ha := readHom_map_named hX ρ h₁a h₁b h₁d hJa hJb hJd u
  rw [hu₁, hu₂, hu₃, hoCat.homMk_idHom, CategoryTheory.Functor.map_id, Bicategory.whiskerLeft_id,
    Category.comp_id] at ha
  obtain ⟨j⟩ := nonempty_readHom_idHom_iso hX ρ o
  exact ⟨_, fun E => comp_leg_eq (readIso hX ρ t₁ h₁a h₁b h₁d) (readIso hX ρ tc hca hcb hcd)
    (readIso hX ρ t₂ h₂a h₂b h₂d) (readIso hX ρ t₀ h₀a h₀b h₀d) h
    (readIso hX ρ tJ hJa hJb hJd) j _ _ ha E⟩


end Reading

section Leg

open AdjunctionCells (one two left right letter rightWord rightCounit counitWord)

/-- The composable triple of the right adjoint, the left one and the right one. -/
theorem exists_rightTriple {tc : (adjunctionShape.compSpace two one two).Obj}
    (htc : witnessCell (K := op (zeroIndex 2)) tc =
      AdjunctionCells.triCell 1 2 3 (by decide) (by decide))
    {t₂ : (adjunctionShape.compSpace two one one).Obj}
    (ht₂ : witnessCell (K := op (zeroIndex 2)) t₂ =
      AdjunctionCells.triCell 1 2 4 (by decide) (by decide))
    {t₁ : (adjunctionShape.compSpace two two one).Obj}
    (ht₁ : witnessCell (K := op (zeroIndex 2)) t₁ =
      AdjunctionCells.triCell 1 3 4 (by decide) (by decide))
    {t₀ : (adjunctionShape.compSpace one two one).Obj}
    (ht₀ : witnessCell (K := op (zeroIndex 2)) t₀ =
      AdjunctionCells.triCell 0 1 2 (by decide) (by decide)) :
    ∃ σ : (adjunctionShape.tripleSpace two one two one).Obj,
      objMap (adjunctionShape.tripleFace₃ two one two one) σ = tc ∧
      objMap (adjunctionShape.tripleFace₂ two one two one) σ = t₂ ∧
      objMap (adjunctionShape.tripleFace₁ two one two one) σ = t₁ ∧
      objMap (adjunctionShape.tripleFace₀ two one two one) σ = t₀ := by
  obtain ⟨σ, hσ⟩ := exists_tripleCell_eq (S := adjunctionShape) (K := op (zeroIndex 2))
    (x := two) (y := one) (z := two) (w := one)
    (FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌) (SimplexCategory.δ (0 : Fin 5)) (𝟙 _)
      AdjunctionCells.letters)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  refine ⟨σ, witnessCell_injective AdjunctionCells.hasConstantPaths ?_,
    witnessCell_injective AdjunctionCells.hasConstantPaths ?_,
    witnessCell_injective AdjunctionCells.hasConstantPaths ?_,
    witnessCell_injective AdjunctionCells.hasConstantPaths ?_⟩
  · exact (witnessCell_tripleFace₃ σ).trans ((congrArg _ hσ).trans (Eq.trans
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)) htc.symm))
  · exact (witnessCell_tripleFace₂ σ).trans ((congrArg _ hσ).trans (Eq.trans
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)) ht₂.symm))
  · exact (witnessCell_tripleFace₁ σ).trans ((congrArg _ hσ).trans (Eq.trans
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)) ht₁.symm))
  · exact (witnessCell_tripleFace₀ σ).trans ((congrArg _ hσ).trans (Eq.trans
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)) ht₀.symm))

/-- The counit and an identity, between the witnesses before and after the counit. -/
theorem exists_rightCounit_arrow {t₁ tJ : (adjunctionShape.compSpace two two one).Obj}
    (ht₁ : witnessCell (K := op (zeroIndex 2)) t₁ =
      AdjunctionCells.triCell 1 3 4 (by decide) (by decide))
    (htJ : witnessCell (K := op (zeroIndex 2)) tJ =
      AdjunctionCells.rowCell AdjunctionCells.counitRight 1)
    (h₁a : objMap (adjunctionShape.compFirst two two one) t₁ = counitWord)
    (hJa : objMap (adjunctionShape.compFirst two two one) tJ = adjunctionShape.idHom two)
    (h₁b : objMap (adjunctionShape.compSecond two two one) t₁ = right)
    (hJb : objMap (adjunctionShape.compSecond two two one) tJ = right)
    (h₁d : objMap (adjunctionShape.compComposite two two one) t₁ = rightWord)
    (hJd : objMap (adjunctionShape.compComposite two two one) tJ = right) :
    ∃ u : ((adjunctionShape.compSpace two two one).homSpace t₁ tJ).Obj,
      objMap (homSpaceMapOfEq (adjunctionShape.compFirst two two one) h₁a hJa) u =
        AdjunctionCells.counit ∧
      objMap (homSpaceMapOfEq (adjunctionShape.compSecond two two one) h₁b hJb) u =
        (adjunctionShape.homSpace two one).idHom right ∧
      objMap (homSpaceMapOfEq (adjunctionShape.compComposite two two one) h₁d hJd) u =
        rightCounit :=
  AdjunctionCells.exists_witnessArrow AdjunctionCells.counitRight
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ht₁]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [htJ]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    h₁a hJa h₁b hJb h₁d hJd
    (by rw [AdjunctionCells.twoCell_counit]
        exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [twoCell_idHom, AdjunctionCells.homCell_right]
        exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [AdjunctionCells.twoCell_rightCounit]
        exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

end Leg

end HigherFusion.SplitColimits

end
