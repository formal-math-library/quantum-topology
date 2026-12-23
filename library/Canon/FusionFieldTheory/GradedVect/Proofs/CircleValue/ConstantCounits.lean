/-
Cells closed by a counit at constant families, read at the halves of a cut boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HalvesSelection
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel
import Canon.FusionFieldTheory.Proofs.Extension.RowComposite

/-!
# Cells closed by a counit under maps

A map of marked spaces carries the comparison of the long side of a triangle with the composite
of its short sides to that of the image triangle, and a pseudofunctor a cell closed by a counit
to one closed by the counit of the image. So at an invertible boundary over constant families of
adjoint edges two different arrows after restriction from such a constant cell to the value on
the long edge are two different arrows from its endomorphism to the composite of the halves.

## Main results

* `FusionFieldTheory.Extension.map_rowComp`: the image of the comparison.
* `FusionFieldTheory.Extension.map₂_counit_closed`: the image of a closed cell.
* `FusionFieldTheory.CircleValue.exists_constantHalves`: **the halves at constant families.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {σ' : W' _⦋0⦌ ⟶ Bridge.discreteSpace S'}
  {h : IsMarked σ} {h' : IsMarked σ'} (Φ : MarkMap h h') {a b c : MarkedBicat h}
  {f : a ⟶ b} {g : b ⟶ c} {l : a ⟶ c} {P : levelPoint W 2}

/-- **The image of the comparison.** A map of marked spaces carries the comparison of the long
side of a triangle to that of the image triangle, after the comparison of composites. -/
theorem map_rowComp (hf : edgeOf W P 0 1 = f.edge) (hg : edgeOf W P 1 2 = g.edge)
    (hl : edgeOf W P 0 2 = l.edge)
    (hf' : edgeOf W' (mapPoint Φ.space P) 0 1 = (Φ.mapHom f).edge)
    (hg' : edgeOf W' (mapPoint Φ.space P) 1 2 = (Φ.mapHom g).edge)
    (hl' : edgeOf W' (mapPoint Φ.space P) 0 2 = (Φ.mapHom l).edge) :
    Φ.pseudofunctor.map₂ (isoOfCell (rowComp hf hg hl)).hom ≫
        (Φ.pseudofunctor.mapComp f g).hom =
      (isoOfCell (rowComp hf' hg' hl')).hom := by
  show Φ.cell (rowComp hf hg hl).hom ≫ Φ.compCell f g = (rowComp hf' hg' hl').hom
  simp only [rowComp, Iso.trans_hom, eqToIso.hom, asIso_hom]
  refine (congrArg (· ≫ Φ.compCell f g) (h.isPinned.mapCell_comp h'.isPinned Φ.space
    (hy := IsPinned.mapPoint_edgeOf Φ.space P 0 2) _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg₂ (fun x y ↦ x ≫ y)
    (mapCell_eqToHom _ _ _ hl.symm) ?_)
  exact (Φ.toArr_bracket (by decide) (by decide) _ _).trans (congrArg₂ (bracket _ _)
    (mapCell_eqToHom _ _ _ hf) (mapCell_eqToHom _ _ _ hg))

universe w₁ v₁ u₁ w₂ v₂ u₂

/-- **The image of a closed cell.** A pseudofunctor carries an endomorphism closed by a counit to
its image closed by the counit of the image adjunction. -/
theorem map₂_counit_closed {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂}
    [Bicategory.{w₂, v₂} B'] (F : Pseudofunctor B B') {x y : B} {f : x ⟶ y} {g : y ⟶ x}
    (adj : g ⊣ f) {l : x ⟶ x} (ι : l ≅ f ≫ g) (k : f ⟶ f) :
    F.map₂ (ι.hom ≫ k ▷ g ≫ adj.counit) ≫ (F.mapId x).hom =
      (F.map₂ ι.hom ≫ (F.mapComp f g).hom) ≫ F.map₂ k ▷ F.map g ≫
        (F.mapAdjunction adj).counit := by
  simp

end FusionFieldTheory.Extension

namespace FusionFieldTheory.CircleValue

open FusionFieldTheory.Extension HigherCat.NUpleSimplicialSpace

variable {C₀ C₁ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {h₀ : IsSymmetricMonoidalComplete C₀}
  {h₁ : IsSymmetricMonoidalComplete C₁} (F : C₀ ⟶ C₁) {a b : LabelBicat h₀ oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a} {l : a ⟶ a} {L : levelPoint (pinned ((C₀.obj oneLabel).cells 1)) 2}

/-- **The halves at constant families.** At an invertible boundary with values on the images of
adjoint edges, some cells `u`, `u'` and the value `v` on the image of the long edge are such
that, after every further map of targets, two different arrows from the image of an endomorphism
closed by the counit to `v` are two different arrows from its image to `u ≫ u'`. -/
theorem exists_constantHalves (adj : f₂ ⊣ f₁) (h₀₁ : edgeOf _ L 0 1 = f₁.edge)
    (h₁₂ : edgeOf _ L 1 2 = f₂.edge) (h₀₂ : edgeOf _ L 0 2 = l.edge)
    {e : LabelBicat h₁ oneLabel} {P : e ⟶ (targetMap h₀ h₁ F oneLabel).obj a}
    {Q : e ⟶ (targetMap h₀ h₁ F oneLabel).obj b} (hP : IsInvertible P)
    (hf : edgeOf _ (mapPoint (targetMarkMap h₀ h₁ F oneLabel).space L) 0 1 =
      ((targetMap h₀ h₁ F oneLabel).map f₁).edge)
    (hg : edgeOf _ (mapPoint (targetMarkMap h₀ h₁ F oneLabel).space L) 1 2 =
      ((targetMap h₀ h₁ F oneLabel).map f₂).edge)
    (hh : edgeOf _ (mapPoint (targetMarkMap h₀ h₁ F oneLabel).space L) 0 2 =
      ((targetMap h₀ h₁ F oneLabel).map l).edge)
    (Vf : P ≫ (targetMap h₀ h₁ F oneLabel).map f₁ ⟶ Q)
    (Vg : Q ≫ (targetMap h₀ h₁ F oneLabel).map f₂ ⟶ P) :
    let Φ := targetMap h₀ h₁ F oneLabel
    ∃ (R : Φ.obj a ⟶ Φ.obj b) (w : P ≫ R ≅ Q) (u : Φ.map f₁ ⟶ R)
      (ε : R ≫ Φ.map f₂ ⟶ 𝟙 (Φ.obj a)) (u' : R ⟶ Φ.map f₁) (v : Φ.map l ⟶ 𝟙 (Φ.obj a)),
      P ◁ u ≫ w.hom = Vf ∧
      (w.inv ▷ Φ.map f₂ ≫ (α_ P R (Φ.map f₂)).hom ≫ P ◁ ε ≫ (ρ_ P).hom = Vg ∧
        u' = (Φ.mapAdjunction adj).homEquiv₂ ε ≫ (λ_ (Φ.map f₁)).hom) ∧
      P ◁ v ≫ (ρ_ P).hom = Bicategory.whiskerLeft (c := Φ.obj a) P
        (isoOfCell (rowComp hf hg hh)).hom ≫
          (α_ P (Φ.map f₁) (Φ.map f₂)).inv ≫ Vf ▷ Φ.map f₂ ≫ Vg ∧
      ∀ {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
        {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
        (ht : i ≫ t = 𝟙 C) (T : C₁ ⟶ C) {a' b' : LabelBicat hC oneLabel}
        (ha : (targetMap h₁ hC T oneLabel).obj (Φ.obj a) = a')
        (hb : (targetMap h₁ hC T oneLabel).obj (Φ.obj b) = b') (k : f₁ ⟶ f₁),
        HasTwoCells hA hs ht ((targetHom T ha ha).map (Φ.map₂ ((isoOfCell (rowComp h₀₁ h₁₂
              h₀₂)).hom ≫ k ▷ f₂ ≫ adj.counit) ≫ (Φ.mapId a).hom)) ((targetHom T ha ha).map v) ↔
          HasTwoCells hA hs ht ((targetHom T ha hb).map (Φ.map₂ k))
            ((targetHom T ha hb).map (u ≫ u')) := by
  intro Φ
  have e₀ : Φ.map₂ (isoOfCell (rowComp h₀₁ h₁₂ h₀₂)).hom ≫ (Φ.mapComp f₁ f₂).hom =
      (isoOfCell (rowComp hf hg hh)).hom :=
    map_rowComp (targetMarkMap h₀ h₁ F oneLabel) h₀₁ h₁₂ h₀₂ hf hg hh
  obtain ⟨R, w, u, ε, u', v, hu, hε, hv, hiff⟩ := exists_halves_hasTwoCells_iff hP
    (Φ.mapAdjunction adj) (isoOfCell (rowComp hf hg hh)) Vf Vg
  refine ⟨R, w, u, ε, u', v, hu, hε, hv, ?_⟩
  intro C AR hC hA i s t hs ht T a' b' ha hb k
  rw [map₂_counit_closed Φ adj (isoOfCell (rowComp h₀₁ h₁₂ h₀₂)) k, e₀]
  exact hiff hs ht T ha hb (Φ.map₂ k)

end FusionFieldTheory.CircleValue
