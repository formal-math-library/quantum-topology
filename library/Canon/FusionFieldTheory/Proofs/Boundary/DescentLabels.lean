/-
The transfer of bimodule functors to arrows in a space with an equivalence to that of 1-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoReading
import Canon.FusionFieldTheory.Proofs.Boundary.CellsImages
import Canon.FusionFieldTheory.Proofs.Boundary.TransferImage

/-!
# Labels of arrows over a space of 1-morphisms

A transfer to the arrows between objects of a space `Y` is read in a space `X` with a map to `Y`
which is an equivalence on arrows between objects whose images are isomorphic to those of `Y`.
For `Y` the space of 1-morphisms between two finite tensor categories in a presentation, the
bimodule functors are so transferred to arrows of `X`: a functor goes to the arrows whose images
have its class moved by the isomorphisms.

* `FusionFieldTheory.Boundary.exists_transfer_arrows`: the transfer in general.
* `FusionFieldTheory.Boundary.exists_transfer_labels`: **the transfer**, at labels.
-/

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe w w₁ v₁ u₁

section General

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 2)} (hX : IsCompleteNFoldSegal X)
  (hY : IsCompleteNFoldSegal Y) (ψ : X ⟶ Y) {T : Type u₁} [Bicategory.{w₁, v₁} T] {ι : Type}
  {q : ι → T} {x : ι → X.Obj} {y : ι → Y.Obj}
  (e : ∀ i, hoCat.mk (objMap ψ (x i)) ≅ hoCat.mk (y i))

/-- Arrows whose classes compose to an identity compose to the identity 1-morphism. -/
theorem nonempty_comp_arr_iso_id {p r : Y.Obj} (a : (Y.homSpace p r).Obj)
    (b : (Y.homSpace r p).Obj) (h : hoCat.homMk a ≫ hoCat.homMk b = 𝟙 _) :
    Nonempty (arr hY a ≫ arr hY b ≅ 𝟙 (pt hY p)) := by
  obtain ⟨c, hc, ⟨i⟩⟩ := exists_comp_arr_iso hY a b
  obtain ⟨j⟩ := nonempty_arr_iso hY (hc.trans (h.trans (hoCat.homMk_idHom p).symm))
  exact ⟨i ≪≫ j ≪≫ arrIdIso hY p⟩

variable [∀ i j, (hoCat.map (homSpaceMapOfEq ψ (x := x i) (y := x j) rfl rfl)).IsEquivalence]

include e in
/-- **A transfer read along a map.** Whatever goes to an arrow `a` of `Y` goes to the arrows of
`X` whose images have the class of `a` moved by the isomorphisms. -/
theorem exists_transfer_arrows (Φ₀ : HomTransfer q fun i => pt hY (y i)) :
    ∃ Φ : HomTransfer q (fun i => pt hX (x i)), ∀ {i j : ι} (u : q i ⟶ q j)
      (a : (Y.homSpace (y i) (y j)).Obj) (b : (X.homSpace (x i) (x j)).Obj),
      Nonempty (Φ₀.obj u ≅ arr hY a) →
      hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) b) ≫ (e j).hom =
          (e i).hom ≫ hoCat.homMk a →
        Nonempty (Φ.obj u ≅ arr hX b) := by
  choose f hf using fun i => exists_homMk_eq hY (e i).inv
  choose g hg using fun i => exists_homMk_eq hY (e i).hom
  let E : ∀ i, Bicategory.Equivalence (pt hY (y i)) (pt hY (objMap ψ (x i))) := fun i =>
    Bicategory.Equivalence.mkOfAdjointifyCounit
      (nonempty_comp_arr_iso_id hY (f i) (g i) (by rw [hf, hg, Iso.inv_hom_id])).some.symm
      (nonempty_comp_arr_iso_id hY (g i) (f i) (by rw [hf, hg, Iso.hom_inv_id])).some
  let hp : ∀ i, (cellsMarkMap hX hY ψ).pseudofunctor.obj (pt hX (x i)) = pt hY (objMap ψ (x i)) :=
    fun i => obj_cellsMarkMap hX hY ψ rfl
  have : ∀ i j, (Extension.homImage (cellsMarkMap hX hY ψ).pseudofunctor (hp i)
      (hp j)).IsEquivalence := fun i j => isEquivalence_homImage_cells hX hY ψ rfl rfl
  refine ⟨(Φ₀.conj E).comapPseudofunctor _ hp, fun {i j} u a b ha h => ?_⟩
  let G := Extension.homImage (cellsMarkMap hX hY ψ).pseudofunctor (hp i) (hp j)
  let b' := objMap (homSpaceMapOfEq ψ rfl rfl) b
  obtain ⟨c, hc, ⟨iso₁⟩⟩ := exists_comp_arr_iso hY a (f j)
  obtain ⟨c', hc', ⟨iso₂⟩⟩ := exists_comp_arr_iso hY (g i) c
  obtain ⟨iso₃⟩ : Nonempty (arr hY c' ≅ arr hY b') := nonempty_arr_iso hY (by
    rw [hc', hc, hg, hf, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id])
  exact ⟨G.inv.mapIso ((Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso ha.some _ ≪≫
    iso₁) ≪≫ iso₂ ≪≫ iso₃) ≪≫ eqToIso (cellsHom_obj_arr hX hY ψ rfl rfl b).symm) ≪≫
      (G.asEquivalence.unitIso.app (arr hX b)).symm⟩

end General

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k} {ι : Type}
  {q : ι → FinBimodCat k C D} {X : NUpleSimplicialSpace.{w} 2} (hX : IsCompleteNFoldSegal X)
  (ψ : X ⟶ oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) {x : ι → X.Obj}
  (e : ∀ i, hoCat.mk (objMap ψ (x i)) ≅ hoCat.mk (P.one (q i)))

variable [∀ i j, (hoCat.map (homSpaceMapOfEq ψ (x := x i) (y := x j) rfl rfl)).IsEquivalence]

include e in
/-- **The transfer.** Bimodule functors go to the arrows whose images have their classes, moved
by the isomorphisms. -/
theorem exists_transfer_labels :
    ∃ Φ : HomTransfer q (fun i => pt hX (x i)), ∀ {i j : ι} (u : q i ⟶ q j)
      (b : (X.homSpace (x i) (x j)).Obj),
      hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) b) ≫ (e j).hom =
          (e i).hom ≫ hoCat.homMk (P.two u) →
        Nonempty (Φ.obj u ≅ arr hX b) := by
  obtain ⟨Φ, hΦ⟩ := exists_transfer_arrows (n := 0) hX (isCompleteNFoldSegal_oneHom P C D) ψ e
    (twoTransfer P q)
  dsimp only [Nat.reduceAdd] at hΦ
  exact ⟨Φ, fun {i j} u b h => hΦ u (P.two u) b ⟨Iso.refl _⟩ h⟩

end FusionFieldTheory.Boundary
