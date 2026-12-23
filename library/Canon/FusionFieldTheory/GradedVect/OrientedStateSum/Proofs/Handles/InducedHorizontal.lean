/-
Composition along objects of bimodule functors, read as composition along the first direction.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Conjugates
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HorizontalArrows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Conjugation
import Canon.FusionFieldTheory.Proofs.Boundary.TransferImage

/-!
# Induced bimodule functors as values of composition along the first direction

The witnesses of a presentation over composites of bimodule categories have short and long sides
equivalent to the labels, so their homotopy bicategories receive bimodule functors. Composition
along the first direction takes the 1-morphisms of two bimodule functors to that of a functor they
induce on the composites.

* `FusionFieldTheory.Handles.exists_conjTransfer`: a transfer moved along invertible arrows.
* `FusionFieldTheory.Handles.exists_inducedHorizontal`: **the values at induced functors.**
-/

universe w u

open CategoryTheory Bicategory Simplicial Opposite

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat NUpleSimplicialSpace TensorCat Dualizable Colour
open CobordismLow.DimensionTwo.DualPart

/-- A transfer moved along invertible arrows: a bimodule functor goes to the arrows whose classes
are conjugate to that of its label. -/
theorem exists_conjTransfer {T : Type*} [Bicategory T] {κ : Type} {q : κ → T}
    {Y : NUpleSimplicialSpace.{u} 2} (hY : IsCompleteNFoldSegal Y) {y w : κ → Y.Obj}
    (Φ : HomTransfer q fun i => pt hY (y i)) (a : ∀ i, (Y.homSpace (w i) (y i)).Obj)
    (ha : ∀ i, IsIso (hoCat.homMk (a i))) :
    ∃ Ψ : HomTransfer q fun i => pt hY (w i),
      (∀ (i j : κ) (F : q i ⟶ q j) (f : (Y.homSpace (y i) (y j)).Obj)
        (u : (Y.homSpace (w i) (w j)).Obj),
        Nonempty ((Φ.equiv i j).functor.obj F ≅ arr hY f) →
        hoCat.homMk u ≫ hoCat.homMk (a j) = hoCat.homMk (a i) ≫ hoCat.homMk f →
          Nonempty ((Ψ.equiv i j).functor.obj F ≅ arr hY u)) ∧
      ∀ i j (F : q i ⟶ q j),
        IsConjugate ((Ψ.equiv i j).functor.obj F) ((Φ.equiv i j).functor.obj F) := by
  have hS := (isCompleteSegalSpace_zeroSlice hY).1
  choose b hb using fun i => hoCat.exists_homMk_eq hS (@CategoryTheory.inv _ _ _ _ _ (ha i))
  have e₁ : ∀ i, Nonempty (𝟙 (pt hY (y i)) ≅ arr hY (b i) ≫ arr hY (a i)) := fun i => by
    obtain ⟨e⟩ := nonempty_arr_comp_iso hY (a := b i) (b := a i) (c := Y.idHom (y i))
      (by rw [hb, IsIso.inv_hom_id, hoCat.homMk_idHom])
    exact ⟨(e ≪≫ arrIdIso hY (y i)).symm⟩
  have e₂ : ∀ i, Nonempty (arr hY (a i) ≫ arr hY (b i) ≅ 𝟙 (pt hY (w i))) := fun i => by
    obtain ⟨e⟩ := nonempty_arr_comp_iso hY (a := a i) (b := b i) (c := Y.idHom (w i))
      (by rw [hb, IsIso.hom_inv_id, hoCat.homMk_idHom])
    exact ⟨e ≪≫ arrIdIso hY (w i)⟩
  let U := fun i => Bicategory.Equivalence.mkOfAdjointifyCounit (e₁ i).some (e₂ i).some
  refine ⟨Φ.conj U, fun i j F f u hf h => ?_, fun i j F => ⟨(U i).inv, (U j).hom,
    ⟨(U i).hom, ⟨(U i).counit.symm⟩, ⟨(U i).unit.symm⟩⟩,
    ⟨(U j).inv, ⟨(U j).unit⟩, ⟨(U j).counit⟩⟩, ⟨Iso.refl _⟩⟩⟩
  obtain ⟨φ⟩ := hf
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hS (hoCat.homMk f ≫ hoCat.homMk (b j))
  obtain ⟨p⟩ := nonempty_arr_comp_iso hY hc.symm
  obtain ⟨r⟩ := nonempty_arr_comp_iso hY (a := a i) (b := c) (c := u)
    (by rw [hc, ← Category.assoc, ← h, Category.assoc, hb, IsIso.hom_inv_id, Category.comp_id])
  exact ⟨whiskerLeftIso (arr hY (a i)) (whiskerRightIso φ (arr hY (b j)) ≪≫ p) ≪≫ r⟩

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {B C D : FinTensorCat.{w, w, w + 1} k}

/-- **The values of composition along the first direction at induced functors.** Over composites
there are witnesses whose sides receive the bimodule functors of the factors and of the
composite, so that composition along the first direction takes those of two functors to that of
a functor they induce. -/
theorem exists_inducedHorizontal {κ : Type} {M : κ → FinBimodCat k B C}
    {N : κ → FinBimodCat k C D} {R : κ → FinBimodCat k B D}
    (c : ∀ i, FinBimodCat.Composite (M i) (N i) (R i)) :
    ∃ (w : κ → ((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).Obj)
      (Φ₁ : HomTransfer M fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D)) (w i)))
      (Φ₂ : HomTransfer N fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D)) (w i)))
      (Φ₃ : HomTransfer R fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap ((A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D)) (w i))),
      (∀ i, Nonempty (hoCat.mk (P.one (M i)) ≅
        hoCat.mk (objMap ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D)) (w i)))) ∧
      (∀ i, Nonempty (hoCat.mk (P.one (N i)) ≅
        hoCat.mk (objMap ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D)) (w i)))) ∧
      (∀ (i j : κ) (F : M i ⟶ M j), IsConjugate ((Φ₁.equiv i j).functor.obj F)
        ((twoLabelFunctor P (M i) (M j)).obj F)) ∧
      (∀ (i j : κ) (F : N i ⟶ N j), IsConjugate ((Φ₂.equiv i j).functor.obj F)
        ((twoLabelFunctor P (N i) (N j)).obj F)) ∧
      ∀ (i j : κ) (F : M i ⟶ M j) (G : N i ⟶ N j) (H : R i ⟶ R j),
        (c i).IsInduced (c j) F G H →
          Nonempty ((horizontalArr P.complete (w i) (w j)).obj
              ((Φ₁.equiv i j).functor.obj F, (Φ₂.equiv i j).functor.obj G) ≅
            (Φ₃.equiv i j).functor.obj H) := by
  obtain ⟨t, ⟨a, b, e, hinv, hnat⟩, -⟩ := P.composition B C D
  let τ : κ → (Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (R : FinBimodCat k B D),
    FinBimodCat.Composite M N R) := fun i => ⟨M i, N i, R i, c i⟩
  obtain ⟨Φ₁, h₁, c₁⟩ := exists_conjTransfer (isCompleteNFoldSegal_homSpace P.complete _ _)
    (twoTransfer P M) (fun i => a (τ i))
    fun i => isIso_hoCat_homMk_of_isInvertibleArrow (hinv (τ i)).1
  obtain ⟨Φ₂, h₂, c₂⟩ := exists_conjTransfer (isCompleteNFoldSegal_homSpace P.complete _ _)
    (twoTransfer P N) (fun i => b (τ i))
    fun i => isIso_hoCat_homMk_of_isInvertibleArrow (hinv (τ i)).2.1
  obtain ⟨Φ₃, h₃, -⟩ := exists_conjTransfer (isCompleteNFoldSegal_homSpace P.complete _ _)
    (twoTransfer P R) (fun i => e (τ i))
    fun i => isIso_hoCat_homMk_of_isInvertibleArrow (hinv (τ i)).2.2
  have iso₁ := fun i => isIso_hoCat_homMk_of_isInvertibleArrow (hinv (τ i)).1
  have iso₂ := fun i => isIso_hoCat_homMk_of_isInvertibleArrow (hinv (τ i)).2.1
  refine ⟨fun i => t (τ i), Φ₁, Φ₂, Φ₃, fun i => ⟨(@asIso _ _ _ _ _ (iso₁ i)).symm⟩,
    fun i => ⟨(@asIso _ _ _ _ _ (iso₂ i)).symm⟩, c₁, c₂, fun i j F G H hFGH => ?_⟩
  obtain ⟨u, s₁, s₂, s₃⟩ := hnat (τ := τ i) (τ' := τ j) ⟨(F, G, H), hFGH⟩
  obtain ⟨i₁⟩ := h₁ i j F (P.two F) _ ⟨Iso.refl _⟩
    (hoCat_homMk_comp_eq_of_isCommutingSquare s₁)
  obtain ⟨i₂⟩ := h₂ i j G (P.two G) _ ⟨Iso.refl _⟩
    (hoCat_homMk_comp_eq_of_isCommutingSquare s₂)
  obtain ⟨i₃⟩ := h₃ i j H (P.two H) _ ⟨Iso.refl _⟩
    (hoCat_homMk_comp_eq_of_isCommutingSquare s₃)
  obtain ⟨v⟩ := nonempty_horizontalArr_iso P.complete (t (τ i)) (t (τ j))
  exact ⟨(horizontalArr P.complete (t (τ i)) (t (τ j))).mapIso (Iso.prod i₁ i₂) ≪≫
    v.app (hoCat.mk u) ≪≫ i₃.symm⟩

end FusionFieldTheory.Handles
