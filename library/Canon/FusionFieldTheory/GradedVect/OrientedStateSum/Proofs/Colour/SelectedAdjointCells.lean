/-
The cells of the selected point which close a circle are adjoint 2-morphisms of the part.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CapHalvesAdjoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.PartAdjoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# The halves of the selected circle in the part

At the selected point the cap followed by the first half of the circle and the second half, as
2-morphisms between the endomorphisms of the unit, are over the conjugates of adjoint bimodule
functors, so they are the cells of adjoint 2-morphisms of the part.

## Main results

* `FusionFieldTheory.Colour.exists_conjugate_cells`: cells over conjugates of composites.
* `FusionFieldTheory.SelectedPointData.exists_adjunction_cells`: **adjoint halves in the part.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism CobordismLow TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (partPoint modelLabels labelArrow)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

section Conjugate

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)
  {a b : B} {p q : C} (e₀ : Bicategory.Equivalence (F.obj a) p)
  (e₁ : Bicategory.Equivalence (F.obj b) q) {c c' : p ⟶ q} {d : q ⟶ p} {f f' : a ⟶ b}
  {g : b ⟶ a} (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (i' : F.map f' ≅ (e₀.hom ≫ c') ≫ e₁.inv)
  (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) {n₀ n₁ : p ⟶ p} (u : n₀ ≅ 𝟙 p) (ρ : c' ≫ d ≅ n₁)

/-- A unit followed by a cell of the first factor, and a cell into the identity, over conjugates,
are over the conjugates of the composites. -/
theorem Colour.exists_conjugate_cells {η : 𝟙 a ⟶ f ≫ g} {η' : 𝟙 p ⟶ c ≫ d}
    (hη : F.map₂ η ≫ (conjugateMapCompIso F e₀ e₁ i j).hom =
      (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ η' ▷ e₀.inv))
    {τ : f ⟶ f'} {σ : c ⟶ c'} (hτ : F.map₂ τ ≫ i'.hom = i.hom ≫ (e₀.hom ◁ σ) ▷ e₁.inv)
    {ψ : f' ≫ g ⟶ 𝟙 a} {κ : c' ≫ d ⟶ 𝟙 p}
    (hψ : F.map₂ ψ ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
      (conjugateMapCompIso F e₀ e₁ i' j).hom ≫ e₀.hom ◁ (κ ▷ e₀.inv))
    {s : n₀ ⟶ n₁} {t : n₁ ⟶ n₀} (hs : s = u.hom ≫ η' ≫ σ ▷ d ≫ ρ.hom)
    (ht : κ = ρ.hom ≫ t ≫ u.hom) :
    ∃ (j₀ : F.map (𝟙 a) ≅ (e₀.hom ≫ n₀) ≫ e₀.inv)
      (j₁ : F.map (f' ≫ g) ≅ (e₀.hom ≫ n₁) ≫ e₀.inv),
      F.map₂ (η ≫ τ ▷ g) ≫ j₁.hom = j₀.hom ≫ (e₀.hom ◁ s) ▷ e₀.inv ∧
      F.map₂ ψ ≫ j₀.hom = j₁.hom ≫ (e₀.hom ◁ t) ▷ e₀.inv := by
  refine ⟨F.mapId a ≪≫ e₀.unit ≪≫ Bicategory.whiskerLeftIso e₀.hom
      ((λ_ e₀.inv).symm ≪≫ Bicategory.whiskerRightIso u.symm e₀.inv) ≪≫ (α_ _ _ _).symm,
    conjugateMapCompIso F e₀ e₁ i' j ≪≫ Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerRightIso ρ e₀.inv) ≪≫ (α_ _ _ _).symm, ?_, ?_⟩
  · have hn : F.map₂ (τ ▷ g) ≫ (conjugateMapCompIso F e₀ e₁ i' j).hom =
        (conjugateMapCompIso F e₀ e₁ i j).hom ≫ e₀.hom ◁ ((σ ▷ d) ▷ e₀.inv) := by
      simp only [conjugateMapCompIso, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, Pseudofunctor.map₂_whisker_right, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [← Bicategory.comp_whiskerRight_assoc, hτ, Bicategory.comp_whiskerRight_assoc,
        ← Bicategory.whisker_exchange_assoc, conjugateCompIso_hom_naturality e₀ e₁ σ]
    simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Iso.symm_hom, PrelaxFunctor.map₂_comp, Category.assoc]
    rw [reassoc_of% hn, reassoc_of% hη, hs]
    simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc,
      Bicategory.associator_inv_naturality_middle]
    simp
  · subst ht
    rw [← cancel_mono (α_ _ _ _).hom]
    simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Bicategory.whiskerLeft_comp, reassoc_of% hψ]
    simp [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight]

end Conjugate

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {Fc : Set (Dualizable.EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}

include hι in
/-- **Adjoint halves in the part.** Cells over the first half and over the second half followed
by the counit, as at the short arcs of the selected cap, make the unit followed by the first and
the second itself the cells of adjoint 2-morphisms of the part. -/
theorem SelectedPointData.exists_adjunction_cells
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    {R₁ : a ⟶ b} {cf : f₁ ⟶ R₁} {cg : R₁ ≫ f₂ ⟶ 𝟙 a}
    (m : (partLabels hN hC ι).map R₁ ≅ (S.e₀.hom ≫ S.cap.reading.one (vectRegular E)) ≫ S.e₁.inv)
    (hcf : (partLabels hN hC ι).map₂ cf ≫ m.hom =
      S.j₁.hom ≫ (S.e₀.hom ◁ S.cap.reading.two S.halves.left) ▷ S.e₁.inv)
    (hcg : (partLabels hN hC ι).map₂ cg ≫ ((partLabels hN hC ι).mapId a).hom ≫ S.e₀.unit.hom ≫
        S.e₀.hom ◁ (λ_ S.e₀.inv).inv =
      (conjugateMapCompIso (partLabels hN hC ι) S.e₀ S.e₁ m S.j₂).hom ≫ S.e₀.hom ◁
        ((S.cap.reading.two S.halves.right ▷ S.cap.reading.one T.evaluation ≫
          S.halves.adj'.counit) ▷ S.e₀.inv)) :
    ∃ (x y : (D.obj oneLabel).Obj)
      (Q₀ : a ⟶ partPoint hC (Local.isSymmetricMonoidalComplete_curry_model hC) x)
      (Q₁ : partPoint hC (Local.isSymmetricMonoidalComplete_curry_model hC) y ⟶ a)
      (Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤
        (partPoint hC (Local.isSymmetricMonoidalComplete_curry_model hC) x ⟶
          partPoint hC (Local.isSymmetricMonoidalComplete_curry_model hC) y))
      (u v : ((D.obj oneLabel).homSpace x y).Obj)
      (i : (Q₀ ≫ Ψ.obj (hoCat.mk u)) ≫ Q₁ ≅ 𝟙 a)
      (j : (Q₀ ≫ Ψ.obj (hoCat.mk v)) ≫ Q₁ ≅ R₁ ≫ f₂)
      (d : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj)
      (e : (((D.obj oneLabel).homSpace x y).homSpace v u).Obj),
      IsInvertible Q₀ ∧ IsInvertible Q₁ ∧
      (∀ {u v} (q : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
        cellArrowOf (Local.isSymmetricMonoidalComplete_curry_model hC) (Ψ.map (hoCat.homMk q)) =
          (labelArrow D (appendObj ⦋0⦌ _ q)).map (modelLabels D)) ∧
      (Q₀ ◁ Ψ.map (hoCat.homMk d)) ▷ Q₁ ≫ j.hom = i.hom ≫ S.adjU.unit ≫ cf ▷ f₂ ∧
      (Q₀ ◁ Ψ.map (hoCat.homMk e)) ▷ Q₁ ≫ i.hom = j.hom ≫ cg ∧
      Extension.HasRightAdjointArr (isCompleteNFoldSegal_homSpace (hD₃.2 oneLabel) x y) d e := by
  obtain ⟨p, hp, ⟨adj⟩⟩ := Colour.exists_capClass_adjunction S.selection
  obtain ⟨j₀, j₁, hP, hR⟩ := Colour.exists_conjugate_cells (partLabels hN hC ι) S.e₀ S.e₁ S.j₁ m
    S.j₂ (S.cap.reading.unit _) (S.cap.reading.comp S.halves.composite) S.adjU_unit hcf hcg hp
    S.halves.counit_right
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have : IsSemisimple T.evaluation.carrier := ‹IsSemisimple (VecG.finTensorCat k ω).carrier›
  have hs := FinTensorCat.isSeparable_vect (k := k)
  have : IsSemisimple (FinBimodCat.regular (FinTensorCat.vect k)).carrier := hs.2.1.toIsSemisimple
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product T hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have : IsSemisimple (vectRegular E).carrier := hE.2.1.toIsSemisimple
  have : IsSemisimple S.halves.middle.carrier :=
    Separable.isSemisimple_composite hE S.halves.composite
  exact Colour.exists_adjunction_arrows_conj P hι hD₃ hC hs hs adj _ _ S.cap.e S.e₀ S.e₀ j₀ j₁
    hP hR

end FusionFieldTheory
